import assert from "node:assert/strict"

type Input = [number, number, number]
function transfer(a: number, b: number, x: number) {
  return [a, b]
}

function* valid(limit: number): Generator<Input> {
  for (let a = limit; a > 0; a--)
    for (let b = limit; b >= 0; b--)
      for (let x = a; x > 0; x--)
        yield [a, b, x]
}

function fails([a, b, x]: Input) {
  const [, after] = transfer(a, b, x)
  return after !== b + x
}

function shrink([a, b, x]: Input): Input {
  const smaller: Input[] = [[a, b, 1], [a, 0, 1], [1, 0, 1]]
  let best: Input = [a, b, x]
  for (const candidate of smaller)
    if (fails(candidate)) best = candidate
  return best
}

const inputs = [...valid(20)]
assert.equal(inputs.length, 4410)
assert.ok(inputs.every(([a, b, x]) =>
  [a, b, x].every(Number.isInteger) &&
  a <= 20 && b >= 0 && b <= 20 && x > 0 && x <= a))
assert.equal(new Set(inputs.map(input => JSON.stringify(input))).size, 4410)
const first = inputs.find(fails)
if (first) {
  const minimal = shrink(first)
  console.log(first, minimal)
  assert.deepEqual(minimal, [1, 0, 1])
}
assert.equal(fails([1, 0, 1]), true)

function creditOnly([a, b, x]: Input) {
  return [a, b + x]
}

const wrongDebit = inputs.find(input => {
  const [a, , x] = input
  return creditOnly(input)[0] !== a - x
})
const wrongTotal = inputs.find(input => {
  const [a, b] = input
  const [afterA, afterB] = creditOnly(input)
  return afterA + afterB !== a + b
})
assert.ok(inputs.every(input => creditOnly(input)[1] === input[1] + input[2]))
assert.deepEqual(wrongDebit, [20, 20, 20])
assert.deepEqual(wrongTotal, [20, 20, 20])
