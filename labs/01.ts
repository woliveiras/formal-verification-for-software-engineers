import assert from "node:assert/strict"

function transfer(a: number, b: number, amount: number) {
  return [a, b]
}

const [alice, bob] = transfer(100, 0, 10)
assert.equal(alice + bob, 100)
console.log("Total preserved", { alice, bob })
assert.notEqual(bob, 10, "Remove this regression witness after the fix")
