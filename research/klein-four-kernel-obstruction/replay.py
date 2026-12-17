from functools import reduce
from operator import xor


H = range(4)
zero = (0, 0, 0, 0)
constant_one = (1, 1, 1, 1)
one_Q = (zero, 0)


def permute_mask(h, mask):
    return sum(1 << (i ^ h) for i in H if mask & (1 << i))


def point_image(q, p):
    u, h = q
    return tuple((u[i] + p[i ^ h]) % 3 for i in H)


def translate(q, vector):
    return {point_image(q, p): permute_mask(q[1], w) for p, w in vector.items()}


def product(left, right):
    v, q = left
    w, r = right
    result = dict(v)
    for p, value in translate(q, w).items():
        result[p] = result.get(p, 0) ^ value
    q_times_r = (point_image(q, r[0]), q[1] ^ r[1])
    return {p: value for p, value in result.items() if value}, q_times_r


def j(h):
    word = (1 << h) ^ 1
    return ({zero: word} if word else {}, (zero, h))


witness = ({zero: 15, constant_one: 15}, one_Q)
assert witness[0]
assert reduce(xor, witness[0].values()) == 0
assert witness not in [j(h) for h in H]
for h in H:
    assert product(witness, j(h)) == product(j(h), witness)
print("Verified the nonidentity kernel witness commutes with all four embedded elements.")
