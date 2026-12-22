"""Verify the eight HFT rows over F_101 by exact construction and long division."""
from collections import Counter
from itertools import combinations
from math import prod

from trees import cuts, order, require, tag, trees

PRIME = 101
VALUES = (0, 2, 5, 11, 0)  # last entry unused after removing the top variable

# degree, leading coefficient, selected pair, two coefficient vectors.
# These are regression targets only. Neither construction nor pair selection
# uses them. The new rows are also checked against the LaTeX table by run.py
# when the article is present.
EXPECTED = {
    "()": (0, 1, (0, 0), [1], [1]),
    "(())": (2, 2, (0, 1), [4, 2], [2]),
    "(()())": (6, 95, (0, 1), [57, 18, 95], [57, 2]),
    "((()))": (6, 6, (0, 1), [99, 52, 6], [22, 31]),
    "(()()())": (20, 37, (0, 2), [70, 70, 47, 36, 62, 37], [2, 90, 62, 36, 44]),
    "(()(()))": (19, 43, (0, 1), [79, 77, 37, 48, 28], [29, 0, 70, 91, 69]),
    "((()()))": (19, 58, (0, 1), [88, 69, 59, 98, 77], [66, 6, 65, 70, 24]),
    "(((())))": (20, 64, (0, 1), [14, 2, 88, 28, 23, 64], [11, 82, 17, 0, 88]),
}


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def mul(a, b):
    if not a or not b:
        return []
    ans = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            ans[i+j] = (ans[i+j] + x*y) % PRIME
    return trim(ans)


def divide(a, b):
    require(b and b[-1], "invalid divisor")
    a = a.copy()
    quotient = [0] * max(0, len(a) - len(b) + 1)
    inverse = pow(b[-1], -1, PRIME)
    while len(a) >= len(b):
        j = len(a) - len(b)
        c = a[-1] * inverse % PRIME
        quotient[j] = c
        for i, x in enumerate(b):
            a[i+j] = (a[i+j] - c*x) % PRIME
        trim(a)
    return quotient, a


def gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return mul(a, [pow(a[-1], -1, PRIME)]) if a else []


def symbolic(tree, complete=True):
    n = order(tree)
    omitted, full = cuts(tree)
    coefficients = [Counter() for _ in range(n+1)]
    for parts, count in (omitted + full if complete else omitted).items():
        coefficients[n - sum(parts)][parts] += count
    return coefficients


def specialize(rows):
    return [sum(c * prod(VALUES[i] for i in parts) for parts, c in row.items())
            % PRIME for row in rows]


def difference(y, x):
    """Determine both endpoints over Z[p] BEFORE reducing or evaluating."""
    rows = symbolic(y)
    for row, sub in zip(rows, symbolic(x)):
        row.subtract(sub)  # Counter subtraction by '-' would lose negatives
    support = [i for i, row in enumerate(rows) if any(row.values())]
    require(support, "identical symbolic difference")
    require(all(order(x) not in m for row in rows for m, c in row.items() if c),
            "top variable failed to cancel")
    lo, hi = min(support), max(support)
    coeffs = specialize(rows[lo:hi+1])
    require(coeffs[-1] != 0, "degree lost on specialization")
    return coeffs


def compute(tree):
    r = order(tree)
    core = specialize(symbolic(tree, complete=False))
    require(core[-1] == 1 and core[0] == 0, "wrong monic core")
    row = [(i * core[i]) % PRIME for i in range(1, r+1)]
    for n in range(1, r):
        for smaller in trees(n):
            row = mul(row, specialize(symbolic(smaller)))
    for y in trees(r):
        if y != tree:
            row = mul(row, difference(y, tree))
    require(row and row[-1], "zero leading coefficient")
    degree, lead = len(row)-1, row[-1]
    columns = [[] for _ in range(r)]
    while row:
        row, remainder = divide(row, core)
        for i in range(r):
            columns[i].append(remainder[i] if i < len(remainder) else 0)
    for col in columns:
        trim(col)
    pairs = [(0, 0)] if r == 1 else combinations(range(r), 2)
    for i, j in pairs:
        if gcd(columns[i], columns[j]) == [1]:
            return degree, lead, (i, j), columns[i], columns[j]
    raise ArithmeticError("no coprime column pair for " + tag(tree))


def verify():
    rows = {tag(x): compute(x) for r in range(1, 5) for x in trees(r)}
    require(rows == EXPECTED, f"certificate mismatch: {rows}")
    for tree, row in rows.items():
        print(f"{tree:9} degree={row[0]:2} lc={row[1]:2} pair={row[2]} "
              f"{row[3]} {row[4]} gcd=1")
    print("HFT: all eight certificates verified")
    return rows


if __name__ == "__main__":
    verify()
