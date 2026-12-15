const boardElement = document.querySelector('#board');
const movesElement = document.querySelector('#moves');
const timerElement = document.querySelector('#timer');
const statusElement = document.querySelector('#status');
const shuffleButton = document.querySelector('#shuffle');

let tiles = [];
let moves = 0;
let seconds = 0;
let timerId = null;
let started = false;

function formatTime(value) {
  const minutes = Math.floor(value / 60);
  const remainder = String(value % 60).padStart(2, '0');
  return `${minutes}:${remainder}`;
}

function isSolved() {
  return tiles.every((tile, index) => tile === index + 1 || (index === 15 && tile === 0));
}

function canMove(index) {
  const emptyIndex = tiles.indexOf(0);
  const row = Math.floor(index / 4);
  const column = index % 4;
  const emptyRow = Math.floor(emptyIndex / 4);
  const emptyColumn = emptyIndex % 4;
  return Math.abs(row - emptyRow) + Math.abs(column - emptyColumn) === 1;
}

function startTimer() {
  if (started) return;
  started = true;
  timerId = window.setInterval(() => {
    seconds += 1;
    timerElement.textContent = formatTime(seconds);
  }, 1000);
}

function moveTile(index) {
  if (!canMove(index)) return;

  startTimer();
  const emptyIndex = tiles.indexOf(0);
  [tiles[emptyIndex], tiles[index]] = [tiles[index], tiles[emptyIndex]];
  moves += 1;
  movesElement.textContent = moves;
  render();

  if (isSolved()) {
    window.clearInterval(timerId);
    statusElement.textContent = `Klaar in ${moves} zetten en ${formatTime(seconds)}!`;
  }
}

function render() {
  boardElement.replaceChildren();

  tiles.forEach((tile, index) => {
    const element = document.createElement('button');
    element.type = 'button';

    if (tile === 0) {
      element.className = 'tile empty';
      element.disabled = true;
      element.setAttribute('aria-label', 'Leeg vak');
    } else {
      element.className = 'tile';
      element.textContent = tile;
      element.setAttribute('aria-label', `Tegel ${tile}`);
      element.addEventListener('click', () => moveTile(index));
    }

    boardElement.appendChild(element);
  });
}

function shuffle() {
  tiles = Array.from({ length: 16 }, (_, index) => (index + 1) % 16);

  for (let step = 0; step < 180; step += 1) {
    const emptyIndex = tiles.indexOf(0);
    const options = [];

    for (let index = 0; index < tiles.length; index += 1) {
      const row = Math.floor(index / 4);
      const column = index % 4;
      const emptyRow = Math.floor(emptyIndex / 4);
      const emptyColumn = emptyIndex % 4;
      if (Math.abs(row - emptyRow) + Math.abs(column - emptyColumn) === 1) options.push(index);
    }

    const nextIndex = options[Math.floor(Math.random() * options.length)];
    [tiles[emptyIndex], tiles[nextIndex]] = [tiles[nextIndex], tiles[emptyIndex]];
  }

  window.clearInterval(timerId);
  moves = 0;
  seconds = 0;
  started = false;
  movesElement.textContent = '0';
  timerElement.textContent = '0:00';
  statusElement.textContent = 'Schuif een tegel naar het lege vak.';
  render();
}

shuffleButton.addEventListener('click', shuffle);
shuffle();
