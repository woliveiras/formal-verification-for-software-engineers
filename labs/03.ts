import assert from "node:assert/strict"

function transfer(a: number, b: number, x: number) {
  if (x <= 0 || x > a) return [a, b]
  return [a - x, b + x]
}

for (const [x, debitSide, creditSide] of [
  [10, 90, 10], [0, 100, 0], [100, 0, 100], [101, 100, 0]
]) {
  assert.deepEqual(transfer(100, 0, x), [debitSide, creditSide])
}
assert.deepEqual(transfer(100, 7, 10), [90, 17])
