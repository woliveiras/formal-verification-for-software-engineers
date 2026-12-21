import assert from "node:assert/strict"

function transfer(a: number, b: number, amount: number) {
  return [a, b]
}

const a = 100
const b = 0
const amount = 10
const [alice, bob] = transfer(a, b, amount)
assert.equal(alice + bob, a + b)
console.log("Total preserved", { alice, bob })
assert.notEqual(bob, b + amount, "Remove this regression witness after the fix")
