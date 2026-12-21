import assert from "node:assert/strict"

const histories = [
  [[100, 0], [90, 10], [80, 20]],
  [[100, 0], [100, 0], [100, 0]],
  [[100, 0], [90, 0], [80, 20]]
]

const checks = histories.map(states => {
  const sums = states.map(([a, b]) => a + b)
  const preserved = sums.every(total => total === 100)
  console.log(sums, preserved)
  return preserved
})
assert.deepEqual(checks, [true, true, false])
assert.deepEqual(histories[0].at(-1), histories[2].at(-1))
