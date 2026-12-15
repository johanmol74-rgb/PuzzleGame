'use strict';

const COLUMNS = 41;
const ROWS = 31;
const ROOM_COUNT = 3;
const FIELD_OF_VIEW = Math.PI / 2.8;
const PLAYER_SPEED = 3.25;
const PLAYER_TURN_SPEED = 2.8;
const PLAYER_RADIUS = 0.19;
const NANNY_HEAD_START = 9000;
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
  KeyA: 'left', ArrowLeft: 'left',
  KeyD: 'right', ArrowRight: 'right'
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
const joystick = document.querySelector('#mobile-joystick');
const joystickThumb = document.querySelector('#joystick-thumb');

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
let lastCaretakerTime = 0;
let pressedKeys = new Set();
let joystickPointerId = null;
let touchForward = 0;
let touchTurn = 0;
let currentMenuMessage = 'Speel op je eigen tempo. Maar blijf uit haar buurt…';
let depthBuffer = [];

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

  for (let column = 0; column < 4; column += 1) {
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

  const caretakerChoices = distances.distance
    .map((distance, index) => ({ distance, index }))
    .filter(({ distance, index }) => {
      const { row, column } = cellPosition(index);
      return index !== 0 && index !== key && index !== exit
        && distance > exitDistance * .48 && row + column > 15;
    });
  const caretakerCell = caretakerChoices.length > 0
    ? randomItem(caretakerChoices).index
    : distances.distance.indexOf(Math.max(...distances.distance));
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
  const { previous } = getDistances(maze.cells, target, true);
  if (previous[start] === -1) return start;
  let step = start;
  while (previous[step] !== target) {
    if (previous[step] === step) return start;
    step = previous[step];
  }
  return step;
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
  gameHint.textContent = 'W/S lopen, A/D kijken. Zoek de sleutel; blauwe strepen wijzen op kruiproutes.';
  lastFrameTime = 0;
  roomStartedAt = performance.now();
  lastCaretakerTime = performance.now();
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
    gameScreen.hidden = true;
    menuScreen.hidden = false;
    buildMenu(`${STAGES[currentStage - 1].name} uitgespeeld! Het volgende avontuur is ontgrendeld.`);
    return;
  }

  finaleComplete = true;
  window.localStorage.setItem(FINALE_KEY, 'true');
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
  const interval = Math.max(1050, 1550 - currentStage * 70);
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
      duration: Math.max(850, 1250 - currentStage * 50)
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

  if (forward !== 0) {
    const distance = forward * PLAYER_SPEED * elapsed;
    const nextX = player.x + Math.cos(player.angle) * distance;
    const nextY = player.y + Math.sin(player.angle) * distance;
    if (canOccupy(nextX, player.y)) player.x = nextX;
    if (canOccupy(player.x, nextY)) player.y = nextY;
    collectOrEscape();
  }

  updateCaretaker(timestamp);
  if (!gameOver) {
    drawMaze(timestamp);
    if (animationFrame === null) animationFrame = window.requestAnimationFrame(gameLoop);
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

function canOccupy(x, y) {
  const column = Math.floor(x);
  const row = Math.floor(y);
  if (column < 0 || column >= COLUMNS || row < 0 || row >= ROWS) return false;
  const cell = maze.cells[cellIndex(row, column)];
  const localX = x - column;
  const localY = y - row;
  if (localX < PLAYER_RADIUS && cell.walls[3]) return false;
  if (1 - localX < PLAYER_RADIUS && cell.walls[1]) return false;
  if (localY < PLAYER_RADIUS && cell.walls[0]) return false;
  if (1 - localY < PLAYER_RADIUS && cell.walls[2]) return false;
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
  if (canvas.width !== Math.round(width * ratio) || canvas.height !== Math.round(height * ratio)) {
    canvas.width = Math.round(width * ratio);
    canvas.height = Math.round(height * ratio);
  }
  context.setTransform(ratio, 0, 0, ratio, 0, 0);
  context.clearRect(0, 0, width, height);
  drawPencilRoom(width, height);
  castWalls(width, height);
  drawVisibleObjects(width, height);
  drawVignette(width, height);
}

function drawPencilRoom(width, height) {
  const horizon = height * .48;
  context.fillStyle = '#e9e1d0';
  context.fillRect(0, 0, width, horizon);
  context.fillStyle = '#d7cdb7';
  context.fillRect(0, horizon, width, height - horizon);

  context.save();
  context.globalAlpha = .2;
  context.strokeStyle = '#897d66';
  context.lineWidth = 1;
  for (let y = 9; y < horizon; y += 14) {
    context.beginPath();
    context.moveTo(0, y);
    context.lineTo(width, y + Math.sin(y) * 2);
    context.stroke();
  }
  for (let y = horizon + 16; y < height; y += 15) {
    const spread = (y - horizon) / Math.max(1, height - horizon);
    context.beginPath();
    context.moveTo(width * (.5 - spread * .62), y);
    context.lineTo(width * (.5 + spread * .62), y + Math.sin(y) * 2);
    context.stroke();
  }
  context.restore();

  context.strokeStyle = 'rgba(63, 58, 46, .22)';
  context.lineWidth = 2;
  context.beginPath();
  context.moveTo(0, horizon);
  context.lineTo(width, horizon + 1);
  context.stroke();
}

function castWalls(width, height) {
  const horizon = height * .48;
  const directionX = Math.cos(player.angle);
  const directionY = Math.sin(player.angle);
  const planeX = -directionY * Math.tan(FIELD_OF_VIEW / 2);
  const planeY = directionX * Math.tan(FIELD_OF_VIEW / 2);
  const rayStep = width > 650 ? 2 : 1;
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
    let distance = 24;

    for (let step = 0; step < 72; step += 1) {
      if (sideX < sideY) {
        sideX += deltaX;
        mapColumn += stepX;
        side = 0;
      } else {
        sideY += deltaY;
        mapRow += stepY;
        side = 1;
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
    distance = Math.max(.08, distance * Math.cos(Math.atan(cameraX * Math.tan(FIELD_OF_VIEW / 2))));
    for (let pixel = screenX; pixel < Math.min(width, screenX + rayStep); pixel += 1) depthBuffer[pixel] = distance;
    const wallHeight = Math.min(height * 2, height / distance);
    const top = horizon - wallHeight / 2;
    const base = side === 1 ? 111 : 132;
    const shade = Math.max(.35, 1 - distance * .055);
    const gray = Math.round(base * shade);

    context.fillStyle = `rgb(${gray + 30}, ${gray + 23}, ${gray + 8})`;
    context.fillRect(screenX, top, rayStep + 1, wallHeight);
    if (screenX % 8 < rayStep) {
      context.strokeStyle = `rgba(59, 54, 43, ${Math.max(.12, .4 - distance * .018)})`;
      context.lineWidth = 1.15;
      context.beginPath();
      context.moveTo(screenX, top + Math.sin(screenX * .09) * 1.8);
      context.lineTo(screenX + 1.4, top + wallHeight + Math.cos(screenX * .11) * 1.8);
      context.stroke();
    }
    if (screenX % 13 < rayStep) drawWallHatch(screenX, top, wallHeight, distance);
  }
}

function drawWallHatch(x, top, wallHeight, distance) {
  if (distance > 8) return;
  const hatchHeight = Math.min(28, wallHeight * .13);
  context.strokeStyle = `rgba(73, 65, 50, ${.14 + (8 - distance) * .014})`;
  context.lineWidth = 1;
  context.beginPath();
  for (let y = top + wallHeight * .2; y < top + wallHeight * .84; y += 24) {
    const wobble = Math.sin(x * 1.31 + y * .21) * 2;
    context.moveTo(x, y + wobble);
    context.lineTo(x + 7, y - hatchHeight * .45 + wobble);
    context.moveTo(x + 2, y + 7 + wobble);
    context.lineTo(x + 8, y + 7 - hatchHeight * .35 + wobble);
  }
  context.stroke();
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
      const ground = height * .48 + size * .5;
      if (object.type === 'crawl') drawCrawlMark(screenX, height * .48 + focal / object.forward * .9, size);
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

function drawVignette(width, height) {
  const gradient = context.createRadialGradient(width / 2, height * .48, height * .18, width / 2, height * .48, width * .72);
  gradient.addColorStop(0, 'rgba(43, 38, 29, 0)');
  gradient.addColorStop(1, 'rgba(43, 38, 29, .22)');
  context.fillStyle = gradient;
  context.fillRect(0, 0, width, height);
  context.strokeStyle = 'rgba(61, 58, 46, .32)';
  context.lineWidth = 2;
  context.strokeRect(1, 1, width - 2, height - 2);
}

function resetJoystick() {
  joystickPointerId = null;
  touchForward = 0;
  touchTurn = 0;
  joystickThumb.style.setProperty('--stick-x', '0px');
  joystickThumb.style.setProperty('--stick-y', '0px');
  joystick.classList.remove('is-active');
}

function resetControls() {
  pressedKeys.clear();
  touchForward = 0;
  touchTurn = 0;
  resetJoystick();
}

function updateJoystick(event) {
  const bounds = joystick.getBoundingClientRect();
  const centerX = bounds.left + bounds.width / 2;
  const centerY = bounds.top + bounds.height / 2;
  const maxTravel = bounds.width * .28;
  const deltaX = event.clientX - centerX;
  const deltaY = event.clientY - centerY;
  const distance = Math.hypot(deltaX, deltaY);
  const scale = distance > maxTravel ? maxTravel / distance : 1;
  const offsetX = deltaX * scale;
  const offsetY = deltaY * scale;
  joystickThumb.style.setProperty('--stick-x', `${offsetX}px`);
  joystickThumb.style.setProperty('--stick-y', `${offsetY}px`);
  touchTurn = Math.max(-1, Math.min(1, deltaX / maxTravel));
  touchForward = -Math.max(-1, Math.min(1, deltaY / maxTravel));
  startGameLoop();
}

joystick.addEventListener('pointerdown', (event) => {
  event.preventDefault();
  joystickPointerId = event.pointerId;
  joystick.setPointerCapture(event.pointerId);
  joystick.classList.add('is-active');
  updateJoystick(event);
});
joystick.addEventListener('pointermove', (event) => {
  if (event.pointerId === joystickPointerId) updateJoystick(event);
});
joystick.addEventListener('pointerup', (event) => {
  if (event.pointerId === joystickPointerId) resetJoystick();
});
joystick.addEventListener('pointercancel', resetJoystick);
joystick.addEventListener('lostpointercapture', resetJoystick);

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
window.addEventListener('resize', drawMaze);

document.querySelector('#back-to-menu').addEventListener('click', () => {
  clearEnemyTimer();
  stopGameLoop();
  resetControls();
  gameScreen.hidden = true;
  menuScreen.hidden = false;
  buildMenu();
});
document.querySelector('.brand').addEventListener('click', (event) => {
  event.preventDefault();
  if (!gameScreen.hidden) {
    clearEnemyTimer();
    stopGameLoop();
    resetControls();
    gameScreen.hidden = true;
    menuScreen.hidden = false;
    buildMenu();
  }
});
resultButton.addEventListener('click', retryStage);

buildMenu();
