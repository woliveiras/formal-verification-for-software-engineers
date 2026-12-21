import assert from "node:assert/strict"

const histories = [
  [[100, 0], [90, 10], [80, 20]],
  [[100, 0], [100, 0], [100, 0]],
  [[100, 0], [90, 0], [80, 20]]
]

for (const states of histories) {
  const sums = states.map(([a, b]) => a + b)
  console.log(sums, sums.every(total => total === 100))
}
assert.deepEqual(histories[0].at(-1), histories[2].at(-1))
