import assert from "node:assert/strict"

type Request = { key: string, amount: number }

function retry(saved: Request): Request {
  return { ...saved }
}

function accepts(balance: number, request: Request) {
  return Number.isSafeInteger(request.amount)
    && request.amount > 0 && request.amount <= balance
}

const saved = { key: "A", amount: 10 }
const again = retry(saved)
assert.deepEqual(again, saved)
assert.equal(accepts(100, again), true)
assert.equal(accepts(100, { ...again, amount: 101 }), false)
assert.equal(accepts(100, { ...again, key: "B" }), true)
