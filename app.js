'use strict';

const COLUMNS = 25;
const ROWS = 19;
const ROOM_COUNT = 3;
const FIELD_OF_VIEW = Math.PI / 2.8;
const PLAYER_SPEED = 3.25;
const PLAYER_TURN_SPEED = 2.8;
const PLAYER_RADIUS = 0.19;
const WALL_THICKNESS = 0.3;
const NANNY_HEAD_START = 15000;
const PROGRESS_KEY = 'oppasInHuisUnlockedStage';
const FINALE_KEY = 'oppasInHuisFinaleComplete';
const DIRECTIONS = [
  { row: -1, column: 0, opposite: 2 },
  { row: 0, column: 1, opposite: 3 },
  { row: 1, column: 0, opposite: 0 },
  { row: 0, column: -1, opposite: 1 }
];
const KEY_DIRECTIONS = {
  KeyW: 'forward', ArrowUp: 'forward',
  KeyS: 'backward', ArrowDown: 'backward',
  KeyA: 'strafeLeft', ArrowLeft: 'left',
  KeyD: 'strafeRight', ArrowRight: 'right'
};
const STAGES = [
  { name: 'Level 1', rooms: ['De gang', 'De keuken', 'De voordeur'] },
  { name: 'Level 2', rooms: ['De woonkamer', 'De voorraadkast', 'De achterdeur'] },
  { name: 'Level 3', rooms: ['De bibliotheek', 'De zoldertrap', 'De zolder'] },
  { name: 'Level 4', rooms: ['De speelkamer', 'De lange gang', 'De serre'] },
  { name: 'Level 5', rooms: ['De slaapkamer', 'De geheime kamer', 'De laatste gang'] },
  { name: 'Eindspel', rooms: ['De donkere gang', 'De hal', 'Naar buiten!'] }
];

const menuScreen = document.querySelector('#menu-screen');
const gameScreen = document.querySelector('#game-screen');
const levelList = document.querySelector('#level-list');
const menuMessage = document.querySelector('#menu-message');
const canvas = document.querySelector('#maze');
const context = canvas.getContext('2d');
const stageLabel = document.querySelector('#stage-label');
const roomLabel = document.querySelector('#room-label');
const keyStatus = document.querySelector('.key-status');
const keyLabel = document.querySelector('#key-label');
const gameHint = document.querySelector('#game-hint');
const roomProgress = document.querySelector('#room-progress');
const resultPanel = document.querySelector('#result-panel');
const resultKicker = document.querySelector('#result-kicker');
const resultTitle = document.querySelector('#result-title');
const resultCopy = document.querySelector('#result-copy');
const resultButton = document.querySelector('#result-button');
const nannyWarning = document.querySelector('#nanny-warning');
const joystick = document.querySelector('#mobile-joystick');
const joystickThumb = document.querySelector('#joystick-thumb');
const lookJoystick = document.querySelector('#mobile-look-joystick');
const lookJoystickThumb = document.querySelector('#look-joystick-thumb');

const savedStage = Number(window.localStorage.getItem(PROGRESS_KEY));
let unlockedStage = Number.isInteger(savedStage) && savedStage >= 1 && savedStage <= STAGES.length
  ? savedStage
  : 1;
let finaleComplete = window.localStorage.getItem(FINALE_KEY) === 'true';
let currentStage = 1;
let currentRoom = 0;
let maze = null;
let player = { x: .5, y: .5, angle: 0 };
let caretaker = { x: .5, y: .5 };
let caretakerStep = null;
let hasKey = false;
let gameOver = false;
let enemyTimer = null;
let animationFrame = null;
let lastFrameTime = 0;
let roomStartedAt = 0;
let pressedKeys = new Set();
let movementPointerId = null;
let lookPointerId = null;
let touchForward = 0;
let touchStrafe = 0;
let touchTurn = 0;
let touchPitch = 0;
let lastMouseX = null;
let lastMouseY = null;
let currentMenuMessage = 'Speel op je eigen tempo. Maar blijf uit haar buurt…';
let depthBuffer = [];
const wallTexture = new Image();
const floorTexture = new Image();
let floorMipmaps = [];
const floorBuffer = document.createElement('canvas');
const floorBufferContext = floorBuffer.getContext('2d');
const miniMap = document.querySelector('#mini-map');
const miniMapContext = miniMap.getContext('2d');

function randomItem(items) {
  return items[Math.floor(Math.random() * items.length)];
}

function cellIndex(row, column) {
  return row * COLUMNS + column;
}

function cellPosition(index) {
  return { row: Math.floor(index / COLUMNS), column: index % COLUMNS };
}

function getNeighbors(index) {
  const { row, column } = cellPosition(index);
  return DIRECTIONS.flatMap((direction, number) => {
    const nextRow = row + direction.row;
    const nextColumn = column + direction.column;
    if (nextRow < 0 || nextRow >= ROWS || nextColumn < 0 || nextColumn >= COLUMNS) return [];
    return [{ index: cellIndex(nextRow, nextColumn), direction: number }];
  });
}

function createMaze() {
  const cells = Array.from({ length: ROWS * COLUMNS }, () => ({
    walls: [true, true, true, true],
    crawl: [false, false, false, false],
    visited: false
  }));
  const stack = [0];
  cells[0].visited = true;

  while (stack.length > 0) {
    const current = stack[stack.length - 1];
    const options = getNeighbors(current).filter((neighbor) => !cells[neighbor.index].visited);
    if (options.length === 0) {
      stack.pop();
      continue;
    }

    const next = randomItem(options);
    cells[current].walls[next.direction] = false;
    cells[next.index].walls[DIRECTIONS[next.direction].opposite] = false;
    cells[next.index].visited = true;
    stack.push(next.index);
  }

  cells.forEach((cell) => delete cell.visited);

  const extraPassages = Math.floor(cells.length * .13);
  let opened = 0;
  for (let attempt = 0; attempt < extraPassages * 12 && opened < extraPassages; attempt += 1) {
    const index = Math.floor(Math.random() * cells.length);
    const options = getNeighbors(index).filter(({ index: neighbor, direction }) =>
      direction % 2 === 1 && cells[index].walls[direction] && neighbor !== 0 && neighbor !== cells.length - 1);
    if (options.length === 0) continue;
    const next = randomItem(options);
    cells[index].walls[next.direction] = false;
    cells[next.index].walls[DIRECTIONS[next.direction].opposite] = false;
    opened += 1;
  }

  for (let column = 0; column < Math.min(4, COLUMNS - 1); column += 1) {
    cells[cellIndex(0, column)].walls[1] = false;
    cells[cellIndex(0, column + 1)].walls[3] = false;
  }

  const distances = getDistances(cells, 0, false);
  const exit = cells.length - 1;
  const exitDistance = distances.distance[exit];
  const keyChoices = distances.distance
    .map((distance, index) => ({ distance, index }))
    .filter(({ distance, index }) => index !== 0 && index !== exit
      && distance >= Math.max(12, Math.floor(exitDistance * .42))
      && distance <= Math.floor(exitDistance * .78));
  const key = keyChoices.length > 0
    ? randomItem(keyChoices).index
    : distances.distance
      .map((distance, index) => ({ distance, index }))
      .filter(({ index }) => index !== 0 && index !== exit)
      .sort((a, b) => Math.abs(a.distance - exitDistance * .6) - Math.abs(b.distance - exitDistance * .6))[0].index;

  const crawlCandidates = [];
  cells.forEach((cell, index) => {
    getNeighbors(index).forEach(({ index: neighbor, direction }) => {
      if (direction % 2 !== 1 || cell.walls[direction]) return;
      if (distances.distance[index] < 8 || distances.distance[neighbor] < 8) return;
      if (index === key || neighbor === key || index === exit || neighbor === exit) return;
      crawlCandidates.push({ index, neighbor, direction });
    });
  });
  const crawlCount = Math.max(18, Math.floor(crawlCandidates.length * .035));
  for (let count = 0; count < crawlCount && crawlCandidates.length > 0; count += 1) {
    const [passage] = crawlCandidates.splice(Math.floor(Math.random() * crawlCandidates.length), 1);
    cells[passage.index].crawl[passage.direction] = true;
    cells[passage.neighbor].crawl[DIRECTIONS[passage.direction].opposite] = true;
  }

  const nannyDistances = getDistances(cells, 0, true).distance;
  const caretakerChoices = nannyDistances
    .map((distance, index) => ({ distance, index }))
    .filter(({ distance, index }) => {
      const { row, column } = cellPosition(index);
      return distance >= 0 && index !== 0 && index !== key && index !== exit
        && distance > exitDistance * .48 && row + column > 15;
    });
  const caretakerCell = caretakerChoices.length > 0
    ? randomItem(caretakerChoices).index
    : nannyDistances.indexOf(Math.max(...nannyDistances));
  return { cells, key, exit, caretaker: caretakerCell, startDirection: 1 };
}

function getDistances(cells, start, nannyOnly = true) {
  const distance = Array(cells.length).fill(-1);
  const previous = Array(cells.length).fill(-1);
  const queue = [start];
  distance[start] = 0;
  previous[start] = start;

  for (let cursor = 0; cursor < queue.length; cursor += 1) {
    const current = queue[cursor];
    cells[current].walls.forEach((isWall, direction) => {
      if (isWall || (nannyOnly && cells[current].crawl[direction])) return;
      const neighbor = getNeighbors(current).find((candidate) => candidate.direction === direction);
      if (!neighbor || distance[neighbor.index] !== -1) return;
      distance[neighbor.index] = distance[current] + 1;
      previous[neighbor.index] = current;
      queue.push(neighbor.index);
    });
  }
  return { distance, previous };
}

function findNannyStep(start, target) {
  const fromStart = getDistances(maze.cells, start, true);
  let destination = target;
  if (fromStart.distance[target] === -1) {
    const unrestrictedFromPlayer = getDistances(maze.cells, target, false).distance;
    destination = fromStart.distance
      .map((distance, index) => ({ distance, index, playerDistance: unrestrictedFromPlayer[index] }))
      .filter(({ distance, playerDistance }) => distance >= 0 && playerDistance >= 0)
      .sort((a, b) => a.playerDistance - b.playerDistance || b.distance - a.distance)[0];
    if (!destination) return start;
    destination = destination.index;
  }
  if (destination === start) return start;
  while (fromStart.previous[destination] !== start) {
    const previous = fromStart.previous[destination];
    if (previous === -1 || previous === destination) return start;
    destination = previous;
  }
  return destination;
}

function buildMenu(message = currentMenuMessage) {
  currentMenuMessage = message;
  menuMessage.textContent = message;
  levelList.replaceChildren();

  STAGES.forEach((stage, index) => {
    const stageNumber = index + 1;
    const isFinale = stageNumber === STAGES.length;
    const unlocked = stageNumber <= unlockedStage;
    const complete = isFinale ? finaleComplete : stageNumber < unlockedStage;
    const button = document.createElement('button');
    button.type = 'button';
    button.className = `level-button${isFinale ? ' is-finale' : ''}`;
    button.disabled = !unlocked;
    button.setAttribute('aria-label', `${stage.name}${unlocked ? '' : ', nog vergrendeld'}`);

    const name = document.createElement('span');
    name.className = 'level-name';
    name.textContent = stage.name;
    const subtitle = document.createElement('span');
    subtitle.className = 'level-subtitle';
    subtitle.textContent = isFinale ? 'De laatste ontsnapping' : `${stage.rooms.length} doolhoven`;
    const icon = document.createElement('span');
    icon.className = 'level-icon';
    icon.setAttribute('aria-hidden', 'true');
    icon.textContent = !unlocked ? '×' : complete ? '✓' : '↗';

    button.append(name, subtitle, icon);
    if (unlocked) button.addEventListener('click', () => startStage(stageNumber));
    levelList.appendChild(button);
  });
}

function startStage(stageNumber) {
  if (stageNumber > unlockedStage || stageNumber < 1 || stageNumber > STAGES.length) return;
  currentStage = stageNumber;
  currentRoom = 0;
  document.body.classList.add('is-playing');
  menuScreen.hidden = true;
  gameScreen.hidden = false;
  startRoom();
}

function startRoom() {
  clearEnemyTimer();
  stopGameLoop();
  resetControls();
  maze = createMaze();
  player.x = .5;
  player.y = .5;
  player.pitch = 0;
  player.angle = maze.startDirection === 0 ? -Math.PI / 2
    : maze.startDirection === 1 ? 0
      : maze.startDirection === 2 ? Math.PI / 2 : Math.PI;
  caretaker = { x: maze.caretaker % COLUMNS + .5, y: Math.floor(maze.caretaker / COLUMNS) + .5 };
  caretakerStep = null;
  hasKey = false;
  gameOver = false;
  resultPanel.hidden = true;

  const stage = STAGES[currentStage - 1];
  stageLabel.textContent = stage.name;
  roomLabel.textContent = stage.rooms[currentRoom];
  roomProgress.textContent = `Doolhof ${currentRoom + 1} van ${ROOM_COUNT}`;
  document.querySelectorAll('.progress-dots i').forEach((dot, index) => {
    dot.classList.toggle('is-active', index <= currentRoom);
  });
  updateKeyStatus();
  gameHint.textContent = 'W/S lopen, A/D zijwaarts, muis links/rechts draaien en omhoog/omlaag kijken. Zoek de sleutel!';
  lastFrameTime = 0;
  roomStartedAt = performance.now();
  drawMaze();
  startGameLoop();
  startEnemyTimer();
}

function updateKeyStatus() {
  keyStatus.classList.toggle('has-key', hasKey);
  keyLabel.textContent = hasKey ? 'Sleutel gevonden!' : 'Zoek de sleutel';
  document.querySelector('#key-icon').textContent = hasKey ? '⚿' : '⌁';
}

function finishRoom() {
  clearEnemyTimer();
  stopGameLoop();
  if (currentRoom + 1 < ROOM_COUNT) {
    currentRoom += 1;
    startRoom();
    gameHint.textContent = 'Goed gedaan! Maar ze heeft je gehoord…';
    return;
  }

  if (currentStage < STAGES.length) {
    unlockedStage = Math.max(unlockedStage, currentStage + 1);
    window.localStorage.setItem(PROGRESS_KEY, String(unlockedStage));
    document.body.classList.remove('is-playing');
    gameScreen.hidden = true;
    menuScreen.hidden = false;
    buildMenu(`${STAGES[currentStage - 1].name} uitgespeeld! Het volgende avontuur is ontgrendeld.`);
    return;
  }

  finaleComplete = true;
  window.localStorage.setItem(FINALE_KEY, 'true');
  document.body.classList.remove('is-playing');
  gameScreen.hidden = true;
  menuScreen.hidden = false;
  buildMenu('Je bent ontsnapt! De oppas kan je niet meer pakken. ✨');
}

function catchPlayer() {
  if (gameOver) return;
  gameOver = true;
  clearEnemyTimer();
  resetControls();
  gameHint.textContent = 'O nee… de oppas heeft je gepakt!';
  resultKicker.textContent = 'Gevonden!';
  resultTitle.textContent = 'De oppas heeft je gezien!';
  resultCopy.textContent = 'Probeer het level opnieuw. Je begint weer bij het eerste doolhof.';
  resultButton.textContent = 'Opnieuw proberen';
  resultPanel.hidden = false;
  drawMaze();
  resultButton.focus();
}

function retryStage() {
  startStage(currentStage);
}

function clearEnemyTimer() {
  if (enemyTimer !== null) {
    window.clearInterval(enemyTimer);
    enemyTimer = null;
  }
}

function startEnemyTimer() {
  const interval = Math.max(4300, 5200 - currentStage * 150);
  enemyTimer = window.setInterval(() => {
    if (gameScreen.hidden || gameOver || !maze || caretakerStep) return;
    if (performance.now() - roomStartedAt < NANNY_HEAD_START) return;
    const start = cellIndex(Math.floor(caretaker.y), Math.floor(caretaker.x));
    const target = cellIndex(Math.floor(player.y), Math.floor(player.x));
    const next = findNannyStep(start, target);
    if (next === start) return;
    const position = cellPosition(next);
    caretakerStep = {
      fromX: caretaker.x,
      fromY: caretaker.y,
      toX: position.column + .5,
      toY: position.row + .5,
      startTime: performance.now(),
      duration: Math.max(2600, 3200 - currentStage * 100)
    };
    startGameLoop();
  }, interval);
}

function stopGameLoop() {
  if (animationFrame !== null) {
    window.cancelAnimationFrame(animationFrame);
    animationFrame = null;
  }
}

function startGameLoop() {
  if (animationFrame === null && !gameScreen.hidden && !gameOver) {
    animationFrame = window.requestAnimationFrame(gameLoop);
  }
}

function gameLoop(timestamp) {
  animationFrame = null;
  if (gameScreen.hidden || gameOver || !maze) return;
  const elapsed = lastFrameTime ? Math.min((timestamp - lastFrameTime) / 1000, .04) : 0;
  lastFrameTime = timestamp;

  const forward = getForwardInput();
  const turn = getTurnInput();
  player.angle += turn * PLAYER_TURN_SPEED * elapsed;
  player.pitch = Math.max(-1, Math.min(1, player.pitch + getPitchInput() * elapsed * 1.6));

  const strafeInput = getStrafeInput();
  if (forward !== 0 || strafeInput !== 0) {
    const movementScale = Math.hypot(forward, strafeInput) > 1 ? Math.SQRT1_2 : 1;
    const distance = forward * PLAYER_SPEED * elapsed * movementScale;
    const strafe = strafeInput * PLAYER_SPEED * elapsed * movementScale;
    const nextX = player.x + Math.cos(player.angle) * distance - Math.sin(player.angle) * strafe;
    const nextY = player.y + Math.sin(player.angle) * distance + Math.cos(player.angle) * strafe;
    if (canOccupy(nextX, player.y)) player.x = nextX;
    if (canOccupy(player.x, nextY)) player.y = nextY;
    collectOrEscape();
  }

  updateCaretaker(timestamp);
  if (!gameOver) {
    drawMaze(timestamp);
    if (getForwardInput() !== 0 || getStrafeInput() !== 0 || getTurnInput() !== 0 || getPitchInput() !== 0 || caretakerStep) {
      animationFrame = window.requestAnimationFrame(gameLoop);
    }
  }
}

function getForwardInput() {
  const forward = (pressedKeys.has('forward') ? 1 : 0) - (pressedKeys.has('backward') ? 1 : 0);
  return Math.abs(touchForward) > Math.abs(forward) ? touchForward : forward;
}

function getTurnInput() {
  const turn = (pressedKeys.has('right') ? 1 : 0) - (pressedKeys.has('left') ? 1 : 0);
  return Math.abs(touchTurn) > Math.abs(turn) ? touchTurn : turn;
}

function getStrafeInput() {
  const keyboard = (pressedKeys.has('strafeRight') ? 1 : 0) - (pressedKeys.has('strafeLeft') ? 1 : 0);
  return Math.abs(touchStrafe) > Math.abs(keyboard) ? touchStrafe : keyboard;
}

function getPitchInput() {
  return touchPitch;
}

function canOccupy(x, y) {
  const column = Math.floor(x);
  const row = Math.floor(y);
  if (column < 0 || column >= COLUMNS || row < 0 || row >= ROWS) return false;
  const cell = maze.cells[cellIndex(row, column)];
  const localX = x - column;
  const localY = y - row;
  const wallClearance = PLAYER_RADIUS + WALL_THICKNESS / 2;
  if (localX < wallClearance && cell.walls[3]) return false;
  if (1 - localX < wallClearance && cell.walls[1]) return false;
  if (localY < wallClearance && cell.walls[0]) return false;
  if (1 - localY < wallClearance && cell.walls[2]) return false;
  return true;
}

function collectOrEscape() {
  const currentCell = cellIndex(Math.floor(player.y), Math.floor(player.x));
  if (!hasKey && currentCell === maze.key) {
    hasKey = true;
    updateKeyStatus();
    gameHint.textContent = 'Je hebt de sleutel. Zoek de uitgang!';
  }
  if (currentCell === maze.exit) {
    if (hasKey) finishRoom();
    else gameHint.textContent = 'De deur zit op slot. Zoek eerst de sleutel!';
  }
  if (Math.hypot(player.x - caretaker.x, player.y - caretaker.y) < .42) catchPlayer();
}

function updateCaretaker(timestamp) {
  if (!caretakerStep) return;
  const progress = Math.min(1, (timestamp - caretakerStep.startTime) / caretakerStep.duration);
  caretaker.x = caretakerStep.fromX + (caretakerStep.toX - caretakerStep.fromX) * progress;
  caretaker.y = caretakerStep.fromY + (caretakerStep.toY - caretakerStep.fromY) * progress;
  if (progress === 1) caretakerStep = null;
  if (Math.hypot(player.x - caretaker.x, player.y - caretaker.y) < .42) catchPlayer();
}

function drawMaze() {
  if (gameScreen.hidden || !maze) return;
  const bounds = canvas.getBoundingClientRect();
  if (!bounds.width || !bounds.height) return;
  const ratio = Math.min(window.devicePixelRatio || 1, 2);
  const width = bounds.width;
  const height = bounds.height;
  const horizon = height * (.48 + player.pitch * .22);
  if (canvas.width !== Math.round(width * ratio) || canvas.height !== Math.round(height * ratio)) {
    canvas.width = Math.round(width * ratio);
    canvas.height = Math.round(height * ratio);
  }
  context.setTransform(ratio, 0, 0, ratio, 0, 0);
  context.clearRect(0, 0, width, height);
  drawPencilRoom(width, height, horizon);
  castWalls(width, height, horizon);
  drawVisibleObjects(width, height);
  const nannyDistance = getNannyPathDistance();
  updateNannyWarning(nannyDistance);
  drawVignette(width, height, nannyDistance);
  drawMiniMap();
}

function getNannyPathDistance() {
  const playerCell = cellIndex(Math.floor(player.y), Math.floor(player.x));
  const nannyCell = cellIndex(Math.floor(caretaker.y), Math.floor(caretaker.x));
  const nannyDistance = getDistances(maze.cells, playerCell, true).distance[nannyCell];
  return nannyDistance >= 0 ? nannyDistance : getDistances(maze.cells, playerCell, false).distance[nannyCell];
}

function updateNannyWarning(distance) {
  const level = distance >= 0 && distance <= 2 ? 'imminent'
    : distance >= 0 && distance <= 5 ? 'near'
      : 'clear';
  const warningText = level === 'imminent' ? 'Ze is vlakbij!' : level === 'near' ? 'Je hoort voetstappen…' : '';
  if (nannyWarning.dataset.level === level) return;
  nannyWarning.dataset.level = level;
  nannyWarning.classList.toggle('is-imminent', level === 'imminent');
  nannyWarning.hidden = level === 'clear';
  nannyWarning.textContent = warningText;
}

function drawMiniMap() {
  const width = miniMap.clientWidth;
  const height = miniMap.clientHeight;
  if (!width || !height || !maze) return;
  const ratio = Math.min(window.devicePixelRatio || 1, 2);
  if (miniMap.width !== Math.round(width * ratio) || miniMap.height !== Math.round(height * ratio)) {
    miniMap.width = Math.round(width * ratio);
    miniMap.height = Math.round(height * ratio);
  }
  miniMapContext.setTransform(ratio, 0, 0, ratio, 0, 0);
  miniMapContext.clearRect(0, 0, width, height);
  miniMapContext.fillStyle = '#f8f2e3';
  miniMapContext.fillRect(0, 0, width, height);

  const padding = 7;
  const cellSize = Math.min((width - padding * 2) / COLUMNS, (height - padding * 2) / ROWS);
  const mapWidth = COLUMNS * cellSize;
  const mapHeight = ROWS * cellSize;
  const offsetX = (width - mapWidth) / 2;
  const offsetY = (height - mapHeight) / 2;
  miniMapContext.strokeStyle = '#66604f';
  miniMapContext.lineWidth = Math.max(.65, cellSize * .12);
  miniMapContext.lineCap = 'square';
  miniMapContext.beginPath();

  maze.cells.forEach((cell, index) => {
    const row = Math.floor(index / COLUMNS);
    const column = index % COLUMNS;
    const x = offsetX + column * cellSize;
    const y = offsetY + row * cellSize;
    if (cell.walls[0]) { miniMapContext.moveTo(x, y); miniMapContext.lineTo(x + cellSize, y); }
    if (cell.walls[3]) { miniMapContext.moveTo(x, y); miniMapContext.lineTo(x, y + cellSize); }
    if (row === ROWS - 1 && cell.walls[2]) { miniMapContext.moveTo(x, y + cellSize); miniMapContext.lineTo(x + cellSize, y + cellSize); }
    if (column === COLUMNS - 1 && cell.walls[1]) { miniMapContext.moveTo(x + cellSize, y); miniMapContext.lineTo(x + cellSize, y + cellSize); }
  });
  miniMapContext.stroke();

  miniMapContext.fillStyle = '#6f8e98';
  maze.cells.forEach((cell, index) => {
    if (!cell.crawl.some(Boolean)) return;
    const row = Math.floor(index / COLUMNS);
    const column = index % COLUMNS;
    miniMapContext.fillRect(offsetX + column * cellSize + cellSize * .25, offsetY + row * cellSize + cellSize * .25, cellSize * .5, cellSize * .5);
  });

  drawMiniMapDot(maze.exit % COLUMNS + .5, Math.floor(maze.exit / COLUMNS) + .5, offsetX, offsetY, cellSize, '#71845b', 2.4);
  if (!hasKey) drawMiniMapDot(maze.key % COLUMNS + .5, Math.floor(maze.key / COLUMNS) + .5, offsetX, offsetY, cellSize, '#cf9d43', 2.1);
  drawMiniMapDot(caretaker.x, caretaker.y, offsetX, offsetY, cellSize, '#c94f43', 3.2);

  const playerX = offsetX + player.x * cellSize;
  const playerY = offsetY + player.y * cellSize;
  miniMapContext.save();
  miniMapContext.translate(playerX, playerY);
  miniMapContext.rotate(player.angle);
  miniMapContext.fillStyle = '#477f91';
  miniMapContext.beginPath();
  miniMapContext.moveTo(cellSize * .5, 0);
  miniMapContext.lineTo(-cellSize * .35, -cellSize * .3);
  miniMapContext.lineTo(-cellSize * .35, cellSize * .3);
  miniMapContext.closePath();
  miniMapContext.fill();
  miniMapContext.restore();
}

function drawMiniMapDot(column, row, offsetX, offsetY, cellSize, color, radius) {
  miniMapContext.fillStyle = color;
  miniMapContext.beginPath();
  miniMapContext.arc(offsetX + column * cellSize, offsetY + row * cellSize, Math.max(radius, cellSize * .37), 0, Math.PI * 2);
  miniMapContext.fill();
}

function drawPencilRoom(width, height, horizon) {
  context.fillStyle = '#e9e1d0';
  context.fillRect(0, 0, width, horizon);
  context.fillStyle = '#d7cdb7';
  context.fillRect(0, horizon, width, height - horizon);

  if (floorMipmaps.length) drawTexturedFloor(width, height, horizon);
  else {
    context.save();
    context.globalAlpha = .2;
    context.strokeStyle = '#897d66';
    context.lineWidth = 1;
    for (let y = horizon + 16; y < height; y += 15) {
      const spread = (y - horizon) / Math.max(1, height - horizon);
      context.beginPath();
      context.moveTo(width * (.5 - spread * .62), y);
      context.lineTo(width * (.5 + spread * .62), y + Math.sin(y) * 2);
      context.stroke();
    }
    context.restore();
  }

  context.strokeStyle = 'rgba(63, 58, 46, .22)';
  context.lineWidth = 2;
  context.beginPath();
  context.moveTo(0, horizon);
  context.lineTo(width, horizon + 1);
  context.stroke();
}

function drawTexturedFloor(width, height, horizon) {
  const renderScale = .75;
  const bufferWidth = Math.max(1, Math.ceil(width * renderScale));
  const bufferHeight = Math.max(1, Math.ceil((height - horizon) * renderScale));
  if (floorBuffer.width !== bufferWidth || floorBuffer.height !== bufferHeight) {
    floorBuffer.width = bufferWidth;
    floorBuffer.height = bufferHeight;
  }

  const imageData = floorBufferContext.createImageData(bufferWidth, bufferHeight);
  const pixels = imageData.data;
  const directionX = Math.cos(player.angle);
  const directionY = Math.sin(player.angle);
  const planeX = -directionY * Math.tan(FIELD_OF_VIEW / 2);
  const planeY = directionX * Math.tan(FIELD_OF_VIEW / 2);
  const textureScale = .1 * floorTexture.naturalWidth;
  const coarseColor = [0, 0, 0];
  const fineColor = [0, 0, 0];

  for (let y = 0; y < bufferHeight; y += 1) {
    const screenY = horizon + (y + .5) / renderScale;
    const distance = Math.min(24, height * .5 / Math.max(1, screenY - horizon));
    const horizontalFootprint = 2 * Math.tan(FIELD_OF_VIEW / 2) * distance / bufferWidth;
    const verticalFootprint = distance / Math.max(1, screenY - horizon) / renderScale;
    const mipLevel = Math.min(floorMipmaps.length - 1, Math.log2(Math.max(1, textureScale * Math.max(horizontalFootprint, verticalFootprint))));
    const mipLowerIndex = Math.floor(mipLevel);
    const texture = floorMipmaps[mipLowerIndex];
    const nextTexture = floorMipmaps[Math.min(floorMipmaps.length - 1, mipLowerIndex + 1)];
    const mipBlend = mipLevel - mipLowerIndex;
    const cameraLeft = -1;
    const cameraStep = 2 / bufferWidth;
    const rayLeftX = directionX + planeX * cameraLeft;
    const rayLeftY = directionY + planeY * cameraLeft;
    const rayStepX = planeX * cameraStep;
    const rayStepY = planeY * cameraStep;
    const worldStepX = distance * rayStepX;
    const worldStepY = distance * rayStepY;
    let worldX = player.x + distance * rayLeftX + worldStepX * .5;
    let worldY = player.y + distance * rayLeftY + worldStepY * .5;
    const shade = .66 + Math.min(.34, distance * .045);
    for (let x = 0; x < bufferWidth; x += 1) {
      sampleTextureColor(texture, worldX, worldY, coarseColor);
      if (nextTexture !== texture) sampleTextureColor(nextTexture, worldX, worldY, fineColor);
      else {
        fineColor[0] = coarseColor[0];
        fineColor[1] = coarseColor[1];
        fineColor[2] = coarseColor[2];
      }
      const targetIndex = (y * bufferWidth + x) * 4;
      for (let channel = 0; channel < 3; channel += 1) {
        pixels[targetIndex + channel] = Math.min(255, (coarseColor[channel] * (1 - mipBlend) + fineColor[channel] * mipBlend) * shade);
      }
      pixels[targetIndex + 3] = 255;
      worldX += worldStepX;
      worldY += worldStepY;
    }
  }

  floorBufferContext.putImageData(imageData, 0, 0);
  context.save();
  context.imageSmoothingEnabled = true;
  context.drawImage(floorBuffer, 0, horizon, width, height - horizon);
  context.restore();
}

function sampleTextureColor(texture, worldX, worldY, color) {
  const sampleX = ((worldX * .1 - Math.floor(worldX * .1)) * texture.width - .5 + texture.width) % texture.width;
  const sampleY = ((worldY * .1 - Math.floor(worldY * .1)) * texture.height - .5 + texture.height) % texture.height;
  const x0 = Math.floor(sampleX);
  const y0 = Math.floor(sampleY);
  const x1 = (x0 + 1) % texture.width;
  const y1 = (y0 + 1) % texture.height;
  const mixX = sampleX - x0;
  const mixY = sampleY - y0;
  const topLeft = (y0 * texture.width + x0) * 4;
  const topRight = (y0 * texture.width + x1) * 4;
  const bottomLeft = (y1 * texture.width + x0) * 4;
  const bottomRight = (y1 * texture.width + x1) * 4;
  for (let channel = 0; channel < 3; channel += 1) {
    const topValue = texture.data[topLeft + channel] * (1 - mixX) + texture.data[topRight + channel] * mixX;
    const bottomValue = texture.data[bottomLeft + channel] * (1 - mixX) + texture.data[bottomRight + channel] * mixX;
    color[channel] = topValue * (1 - mixY) + bottomValue * mixY;
  }
}

function castWalls(width, height, horizon) {
  const directionX = Math.cos(player.angle);
  const directionY = Math.sin(player.angle);
  const planeX = -directionY * Math.tan(FIELD_OF_VIEW / 2);
  const planeY = directionX * Math.tan(FIELD_OF_VIEW / 2);
  const rayStep = 1;
  depthBuffer = Array(width).fill(Infinity);

  for (let screenX = 0; screenX < width; screenX += rayStep) {
    const cameraX = 2 * screenX / width - 1;
    const rayX = directionX + planeX * cameraX;
    const rayY = directionY + planeY * cameraX;
    const mapX = Math.floor(player.x);
    const mapY = Math.floor(player.y);
    const deltaX = Math.abs(1 / (rayX || .000001));
    const deltaY = Math.abs(1 / (rayY || .000001));
    const stepX = rayX < 0 ? -1 : 1;
    const stepY = rayY < 0 ? -1 : 1;
    let sideX = (rayX < 0 ? player.x - mapX : mapX + 1 - player.x) * deltaX;
    let sideY = (rayY < 0 ? player.y - mapY : mapY + 1 - player.y) * deltaY;
    let mapColumn = mapX;
    let mapRow = mapY;
    let side = 0;
    let hit = false;
    let endCap = null;
    let distance = 24;

    for (let step = 0; step < 72; step += 1) {
      let crossingDistance;
      let crossingRow = mapRow;
      let crossingColumn = mapColumn;
      if (sideX < sideY) {
        crossingDistance = sideX;
        sideX += deltaX;
        mapColumn += stepX;
        side = 0;
      } else {
        crossingDistance = sideY;
        sideY += deltaY;
        mapRow += stepY;
        side = 1;
      }

      endCap = findWallEndCapAtCrossing(
        side,
        crossingDistance,
        crossingRow,
        crossingColumn,
        stepX,
        stepY,
        rayX,
        rayY
      );
      if (endCap) {
        distance = crossingDistance;
        side = endCap.side;
        hit = true;
        break;
      }

      if (mapColumn < 0 || mapColumn >= COLUMNS || mapRow < 0 || mapRow >= ROWS) {
        distance = side === 0 ? sideX - deltaX : sideY - deltaY;
        hit = true;
        break;
      }
      const direction = side === 0 ? (stepX > 0 ? 3 : 1) : (stepY > 0 ? 0 : 2);
      const cell = maze.cells[cellIndex(mapRow, mapColumn)];
      if (cell.walls[direction]) {
        distance = side === 0 ? sideX - deltaX : sideY - deltaY;
        hit = true;
        break;
      }
    }

    if (!hit) continue;
    if (endCap) {
      distance = endCap.distance;
    } else {
      const rayNormal = Math.abs(side === 0 ? rayX : rayY);
      distance = Math.max(.08, distance - WALL_THICKNESS / (2 * rayNormal));
    }
    const wallPosition = endCap
      ? endCap.texturePosition
      : side === 0
        ? player.y + distance * rayY
        : player.x + distance * rayX;
    const wallTextureX = Math.floor((wallPosition * .5 - Math.floor(wallPosition * .5)) * wallTexture.naturalWidth);
    const textureX = (side === 0 && rayX > 0) || (side === 1 && rayY < 0)
      ? wallTexture.naturalWidth - wallTextureX - 1
      : wallTextureX;
    distance = Math.max(.08, distance * Math.cos(Math.atan(cameraX * Math.tan(FIELD_OF_VIEW / 2))));
    for (let pixel = screenX; pixel < Math.min(width, screenX + rayStep); pixel += 1) depthBuffer[pixel] = distance;
    const wallHeight = Math.min(height * 2, height / distance);
    const top = horizon - wallHeight / 2;
    if (wallTexture.complete && wallTexture.naturalWidth) {
      context.drawImage(wallTexture, textureX, 0, 1, wallTexture.naturalHeight / 2, screenX, top, rayStep + 1, wallHeight);
      context.fillStyle = `rgba(40, 37, 31, ${Math.max(.025, .24 - distance * .028) + (side === 1 ? .07 : 0)})`;
      context.fillRect(screenX, top, rayStep + 1, wallHeight);
    } else {
      const base = side === 1 ? 111 : 132;
      const shade = Math.max(.35, 1 - distance * .055);
      const gray = Math.round(base * shade);
      context.fillStyle = `rgb(${gray + 30}, ${gray + 23}, ${gray + 8})`;
      context.fillRect(screenX, top, rayStep + 1, wallHeight);
    }
  }
}

function findWallEndCapAtCrossing(side, distance, row, column, stepX, stepY, rayX, rayY) {
  if (side === 1) {
    const boundaryRow = stepY > 0 ? row + 1 : row;
    const hitX = player.x + distance * rayX;
    const wallColumn = Math.round(hitX);
    if (Math.abs(hitX - wallColumn) > WALL_THICKNESS / 2) return null;
    const wallBelow = hasVerticalWall(boundaryRow - 1, wallColumn);
    const wallAbove = hasVerticalWall(boundaryRow, wallColumn);
    const exposedTowardRay = (wallBelow && !wallAbove && stepY > 0)
      || (wallAbove && !wallBelow && stepY < 0);
    return exposedTowardRay ? { distance, side: 1, texturePosition: hitX } : null;
  }

  const boundaryColumn = stepX > 0 ? column + 1 : column;
  const hitY = player.y + distance * rayY;
  const wallRow = Math.round(hitY);
  if (Math.abs(hitY - wallRow) > WALL_THICKNESS / 2) return null;
  const wallLeft = hasHorizontalWall(wallRow, boundaryColumn - 1);
  const wallRight = hasHorizontalWall(wallRow, boundaryColumn);
  const exposedTowardRay = (wallLeft && !wallRight && stepX > 0)
    || (wallRight && !wallLeft && stepX < 0);
  return exposedTowardRay ? { distance, side: 0, texturePosition: hitY } : null;
}

function hasVerticalWall(row, boundaryColumn) {
  if (row < 0 || row >= ROWS || boundaryColumn < 0 || boundaryColumn > COLUMNS) return false;
  return (boundaryColumn > 0 && maze.cells[cellIndex(row, boundaryColumn - 1)].walls[1])
    || (boundaryColumn < COLUMNS && maze.cells[cellIndex(row, boundaryColumn)].walls[3]);
}

function hasHorizontalWall(boundaryRow, column) {
  if (column < 0 || column >= COLUMNS || boundaryRow < 0 || boundaryRow > ROWS) return false;
  return (boundaryRow > 0 && maze.cells[cellIndex(boundaryRow - 1, column)].walls[2])
    || (boundaryRow < ROWS && maze.cells[cellIndex(boundaryRow, column)].walls[0]);
}

function drawVisibleObjects(width, height) {
  const objects = [
    { type: 'nanny', x: caretaker.x, y: caretaker.y },
    ...(!hasKey ? [{ type: 'key', x: maze.key % COLUMNS + .5, y: Math.floor(maze.key / COLUMNS) + .5 }] : []),
    { type: 'exit', x: maze.exit % COLUMNS + .5, y: Math.floor(maze.exit / COLUMNS) + .5 },
    ...getCrawlMarkers()
  ];
  const directionX = Math.cos(player.angle);
  const directionY = Math.sin(player.angle);
  const rightX = -directionY;
  const rightY = directionX;
  const focal = width / (2 * Math.tan(FIELD_OF_VIEW / 2));
  objects
    .map((object) => {
      const dx = object.x - player.x;
      const dy = object.y - player.y;
      return {
        ...object,
        forward: dx * directionX + dy * directionY,
        side: dx * rightX + dy * rightY
      };
    })
    .filter((object) => object.forward > .2 && object.forward < 20)
    .sort((a, b) => b.forward - a.forward)
    .forEach((object) => {
      const screenX = width / 2 + object.side * focal / object.forward;
      if (screenX < -60 || screenX > width + 60) return;
      if (depthBuffer[Math.max(0, Math.min(width - 1, Math.floor(screenX)))] < object.forward - .2) return;
      const size = Math.min(height * .85, height * .72 / object.forward);
      const ground = height * (.48 + player.pitch * .22) + size * .5;
      if (object.type === 'crawl') drawCrawlMark(screenX, height * (.48 + player.pitch * .22) + focal / object.forward * .9, size);
      else if (object.type === 'nanny') drawNannySketch(screenX, ground, size);
      else if (object.type === 'key') drawKeySketch(screenX, ground - size * .32, size);
      else drawDoorSketch(screenX, ground - size * .45, size, hasKey);
    });
}

function getCrawlMarkers() {
  const markers = [];
  maze.cells.forEach((cell, index) => {
    const row = Math.floor(index / COLUMNS);
    const column = index % COLUMNS;
    if (cell.crawl[1]) markers.push({ type: 'crawl', x: column + 1, y: row + .5 });
    if (cell.crawl[2]) markers.push({ type: 'crawl', x: column + .5, y: row + 1 });
  });
  return markers;
}

function drawCrawlMark(x, y, size) {
  const width = Math.min(20, size * .2);
  context.save();
  context.strokeStyle = '#467b85';
  context.lineWidth = Math.max(1.3, size * .025);
  context.lineCap = 'round';
  context.beginPath();
  context.moveTo(x - width, y);
  context.lineTo(x - width * .35, y - width * .55);
  context.lineTo(x + width * .2, y + width * .1);
  context.lineTo(x + width, y - width * .45);
  context.stroke();
  context.restore();
}

function drawNannySketch(x, ground, size) {
  context.save();
  context.translate(x, ground);
  context.strokeStyle = '#563a34';
  context.fillStyle = '#b95b4d';
  context.lineWidth = Math.max(1.3, size * .025);
  context.lineCap = 'round';
  context.beginPath();
  context.moveTo(-size * .25, 0);
  context.lineTo(-size * .18, -size * .42);
  context.quadraticCurveTo(0, -size * .59, size * .18, -size * .42);
  context.lineTo(size * .25, 0);
  context.closePath();
  context.fill();
  context.stroke();
  context.fillStyle = '#d6a77f';
  context.beginPath();
  context.arc(0, -size * .59, size * .13, 0, Math.PI * 2);
  context.fill();
  context.stroke();
  context.fillStyle = '#44322f';
  context.beginPath();
  context.arc(0, -size * .67, size * .13, Math.PI, Math.PI * 2);
  context.fill();
  context.stroke();
  context.beginPath();
  context.arc(-size * .045, -size * .59, Math.max(1, size * .015), 0, Math.PI * 2);
  context.arc(size * .045, -size * .59, Math.max(1, size * .015), 0, Math.PI * 2);
  context.fill();
  context.restore();
}

function drawKeySketch(x, y, size) {
  context.save();
  context.translate(x, y);
  const scale = Math.max(13, size * .23);
  context.strokeStyle = '#98712f';
  context.fillStyle = '#d9ae58';
  context.lineWidth = Math.max(2, scale * .09);
  context.beginPath();
  context.arc(-scale * .17, -scale * .1, scale * .17, 0, Math.PI * 2);
  context.fill();
  context.stroke();
  context.beginPath();
  context.moveTo(-scale * .03, scale * .03);
  context.lineTo(scale * .3, scale * .34);
  context.lineTo(scale * .4, scale * .23);
  context.moveTo(scale * .15, scale * .18);
  context.lineTo(scale * .25, scale * .08);
  context.stroke();
  context.restore();
}

function drawDoorSketch(x, y, size, unlocked) {
  const doorWidth = Math.max(12, size * .32);
  const doorHeight = Math.max(20, size * .55);
  context.save();
  context.fillStyle = unlocked ? 'rgba(185, 196, 158, .6)' : 'rgba(165, 133, 87, .35)';
  context.strokeStyle = unlocked ? '#5d704c' : '#82683f';
  context.lineWidth = Math.max(1.4, size * .025);
  context.beginPath();
  context.moveTo(x - doorWidth / 2, y);
  context.lineTo(x - doorWidth / 2, y - doorHeight * .78);
  context.quadraticCurveTo(x - doorWidth / 2, y - doorHeight, x, y - doorHeight);
  context.quadraticCurveTo(x + doorWidth / 2, y - doorHeight, x + doorWidth / 2, y - doorHeight * .78);
  context.lineTo(x + doorWidth / 2, y);
  context.closePath();
  context.fill();
  context.stroke();
  context.beginPath();
  context.moveTo(x + doorWidth * .12, y - doorHeight * .84);
  context.lineTo(x + doorWidth * .12, y);
  context.stroke();
  context.restore();
}

function drawVignette(width, height, nannyDistance) {
  const gradient = context.createRadialGradient(width / 2, height * .48, height * .18, width / 2, height * .48, width * .72);
  gradient.addColorStop(0, 'rgba(43, 38, 29, 0)');
  gradient.addColorStop(1, 'rgba(43, 38, 29, .22)');
  context.fillStyle = gradient;
  context.fillRect(0, 0, width, height);
  if (nannyDistance >= 0 && nannyDistance <= 5) {
    const danger = Math.min(1, (6 - nannyDistance) / 5);
    const warning = context.createRadialGradient(width / 2, height / 2, height * .18, width / 2, height / 2, width * .72);
    warning.addColorStop(0, 'rgba(173, 45, 35, 0)');
    warning.addColorStop(1, `rgba(173, 45, 35, ${.34 * danger})`);
    context.fillStyle = warning;
    context.fillRect(0, 0, width, height);
  }
  context.strokeStyle = 'rgba(61, 58, 46, .32)';
  context.lineWidth = 2;
  context.strokeRect(1, 1, width - 2, height - 2);
}

function resetJoystick() {
  movementPointerId = null;
  touchForward = 0;
  touchStrafe = 0;
  joystickThumb.style.setProperty('--stick-x', '0px');
  joystickThumb.style.setProperty('--stick-y', '0px');
  joystick.classList.remove('is-active');
}

function resetLookJoystick() {
  lookPointerId = null;
  touchTurn = 0;
  touchPitch = 0;
  lookJoystickThumb.style.setProperty('--stick-x', '0px');
  lookJoystickThumb.style.setProperty('--stick-y', '0px');
  lookJoystick.classList.remove('is-active');
}

function resetControls() {
  pressedKeys.clear();
  touchForward = 0;
  touchStrafe = 0;
  touchTurn = 0;
  touchPitch = 0;
  resetJoystick();
  resetLookJoystick();
  nannyWarning.dataset.level = 'clear';
  nannyWarning.classList.remove('is-imminent');
  nannyWarning.hidden = true;
  nannyWarning.textContent = '';
}

function updateJoystick(event, stick, thumb, isLooking) {
  const bounds = stick.getBoundingClientRect();
  const centerX = bounds.left + bounds.width / 2;
  const centerY = bounds.top + bounds.height / 2;
  const maxTravel = bounds.width * .28;
  const deltaX = event.clientX - centerX;
  const deltaY = event.clientY - centerY;
  const distance = Math.hypot(deltaX, deltaY);
  const scale = distance > maxTravel ? maxTravel / distance : 1;
  const offsetX = deltaX * scale;
  const offsetY = deltaY * scale;
  thumb.style.setProperty('--stick-x', `${offsetX}px`);
  thumb.style.setProperty('--stick-y', `${offsetY}px`);
  if (isLooking) {
    touchTurn = Math.max(-1, Math.min(1, deltaX / maxTravel));
    touchPitch = -Math.max(-1, Math.min(1, deltaY / maxTravel));
  } else {
    touchStrafe = Math.max(-1, Math.min(1, deltaX / maxTravel));
    touchForward = -Math.max(-1, Math.min(1, deltaY / maxTravel));
  }
  startGameLoop();
}

function connectJoystick(stick, thumb, isLooking) {
  stick.addEventListener('pointerdown', (event) => {
    event.preventDefault();
    if (isLooking) lookPointerId = event.pointerId;
    else movementPointerId = event.pointerId;
    stick.setPointerCapture(event.pointerId);
    stick.classList.add('is-active');
    updateJoystick(event, stick, thumb, isLooking);
  });
  stick.addEventListener('pointermove', (event) => {
    const pointerId = isLooking ? lookPointerId : movementPointerId;
    if (event.pointerId === pointerId) updateJoystick(event, stick, thumb, isLooking);
  });
  stick.addEventListener('pointerup', (event) => {
    const pointerId = isLooking ? lookPointerId : movementPointerId;
    if (event.pointerId !== pointerId) return;
    if (isLooking) resetLookJoystick();
    else resetJoystick();
  });
  stick.addEventListener('pointercancel', isLooking ? resetLookJoystick : resetJoystick);
  stick.addEventListener('lostpointercapture', isLooking ? resetLookJoystick : resetJoystick);
}

connectJoystick(joystick, joystickThumb, false);
connectJoystick(lookJoystick, lookJoystickThumb, true);

window.addEventListener('blur', resetControls);
window.addEventListener('keydown', (event) => {
  const action = KEY_DIRECTIONS[event.code];
  if (!action || gameScreen.hidden || gameOver) return;
  event.preventDefault();
  pressedKeys.add(action);
  startGameLoop();
});
window.addEventListener('keyup', (event) => {
  const action = KEY_DIRECTIONS[event.code];
  if (!action) return;
  pressedKeys.delete(action);
});

canvas.addEventListener('mousemove', (event) => {
  if (gameScreen.hidden || gameOver) return;
  const movement = document.pointerLockElement === canvas
    ? event.movementX
    : lastMouseX === null ? 0 : event.clientX - lastMouseX;
  const verticalMovement = document.pointerLockElement === canvas
    ? event.movementY
    : lastMouseY === null ? 0 : event.clientY - lastMouseY;
  lastMouseX = document.pointerLockElement === canvas ? null : event.clientX;
  lastMouseY = document.pointerLockElement === canvas ? null : event.clientY;
  if (movement === 0 && verticalMovement === 0) return;
  player.angle += movement * .0032;
  player.pitch = Math.max(-1, Math.min(1, player.pitch - verticalMovement * .003));
  startGameLoop();
});
canvas.addEventListener('mouseenter', (event) => {
  lastMouseX = event.clientX;
  lastMouseY = event.clientY;
});
canvas.addEventListener('mouseleave', () => {
  lastMouseX = null;
  lastMouseY = null;
});
canvas.addEventListener('click', () => {
  if (window.matchMedia('(pointer: coarse)').matches || !canvas.requestPointerLock) return;
  canvas.requestPointerLock();
});
document.addEventListener('pointerlockchange', () => {
  lastMouseX = null;
  if (document.pointerLockElement === canvas) {
    gameHint.textContent = 'Muis links/rechts draaien en omhoog/omlaag kijken. Escape maakt de muis los.';
  }
});
document.addEventListener('pointerlockerror', () => {
  gameHint.textContent = 'Muisbesturing niet beschikbaar. Gebruik de pijltjestoetsen om te draaien.';
});
window.addEventListener('resize', drawMaze);

wallTexture.addEventListener('load', drawMaze);
wallTexture.addEventListener('error', () => {
  console.error('De potloodmuurtextuur kon niet worden geladen.');
  gameHint.textContent = 'De muurtextuur kon niet worden geladen. Controleer de spelbestanden.';
});
floorTexture.addEventListener('load', () => {
  let textureCanvas = document.createElement('canvas');
  textureCanvas.width = floorTexture.naturalWidth;
  textureCanvas.height = floorTexture.naturalHeight;
  let textureContext = textureCanvas.getContext('2d');
  textureContext.drawImage(floorTexture, 0, 0);
  floorMipmaps = [];
  while (true) {
    floorMipmaps.push({
      width: textureCanvas.width,
      height: textureCanvas.height,
      data: textureContext.getImageData(0, 0, textureCanvas.width, textureCanvas.height).data
    });
    if (textureCanvas.width === 1 && textureCanvas.height === 1) break;
    const nextCanvas = document.createElement('canvas');
    nextCanvas.width = Math.max(1, Math.floor(textureCanvas.width / 2));
    nextCanvas.height = Math.max(1, Math.floor(textureCanvas.height / 2));
    const nextContext = nextCanvas.getContext('2d');
    nextContext.imageSmoothingEnabled = true;
    nextContext.drawImage(textureCanvas, 0, 0, nextCanvas.width, nextCanvas.height);
    textureCanvas = nextCanvas;
    textureContext = nextContext;
  }
  drawMaze();
});
floorTexture.addEventListener('error', () => {
  console.error('De potloodvloertekstuur kon niet worden geladen.');
  gameHint.textContent = 'De vloertekstuur kon niet worden geladen. Controleer de spelbestanden.';
});
wallTexture.src = 'assets/wall-brick-pencil.jpg';
floorTexture.src = 'assets/floor-flagstone-pencil.jpg';

document.querySelector('#back-to-menu').addEventListener('click', () => {
  if (document.pointerLockElement === canvas) document.exitPointerLock();
  clearEnemyTimer();
  stopGameLoop();
  resetControls();
  document.body.classList.remove('is-playing');
  gameScreen.hidden = true;
  menuScreen.hidden = false;
  buildMenu();
});
document.querySelector('.brand').addEventListener('click', (event) => {
  event.preventDefault();
  if (!gameScreen.hidden) {
    if (document.pointerLockElement === canvas) document.exitPointerLock();
    clearEnemyTimer();
    stopGameLoop();
    resetControls();
    document.body.classList.remove('is-playing');
    gameScreen.hidden = true;
    menuScreen.hidden = false;
    buildMenu();
  }
});
resultButton.addEventListener('click', retryStage);

buildMenu();
