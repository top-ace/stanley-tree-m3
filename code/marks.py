"""Exact tests for the two-mark recursion against an edge-mask oracle."""
from collections import Counter
from math import factorial

from paths import attached, below, complete, derivative, homogeneous, multiply, omitted
from trees import order, require


def star(n):
    require(n >= 1, "empty star")
    return ((),) * (n - 1)


def graft(side, child):
    return side + (child,)


def coefficient(poly, first, second, i, j):
    """The other named variable is set to zero even for a pure square."""
    result = Counter()
    for monomial, count in poly.items():
        if monomial.count(first) == i and monomial.count(second) == j:
            result[tuple(h for h in monomial if h not in (first, second))] += count
    return result


def lift(quadratic, linear, budget, side):
    """One host. Positions, component sizes and degrees are integers."""
    inside = multiply(side, quadratic)
    if budget < 0:
        require(not inside, "negative budget with nonzero input")
        return Counter()
    # Complete the already quadratic part. Making a mark from a
    # linear term is a separate operation, once per distinct size.
    result = inside + complete(inside, budget)
    for col in linear:
        result.update(homogeneous(multiply(side, col), budget))
    return result


def reconstruct(side_trees, inner, r, offset):
    y = r + offset
    host = inner
    columns = [Counter(), Counter(), Counter()]
    require(2*r > order(host), "marks not exclusive inside bottom host")
    histories = []
    for side_tree in reversed(side_trees):
        side = omitted(side_tree)
        child_poly = attached(host)
        av = coefficient(child_poly, r, y, 1, 0)
        ay = coefficient(child_poly, r, y, 0, 1)
        host = graft(side_tree, host)
        require(order(side_tree) < r, "mark in side factor")
        poly = attached(host)
        g = order(host) - 2*r
        for z, (i, j, inputs) in enumerate(((2, 0, (av,)), (1, 1, (av, ay)),
                                            (0, 2, (ay,)))):
            budget = g - j*offset
            ans = lift(columns[z], inputs, budget, side)
            actual = coefficient(poly, r, y, i, j)
            require(ans == actual, f"host {order(host)}, r={r}, L={offset}, {i,j}")
            require(all(sum(m) <= budget for m in ans), "budget exceeded")
            dp = poly
            for variable in (r,)*i + (y,)*j:
                dp = derivative(dp, variable)
            at_zero = coefficient(dp, r, y, 0, 0)
            require(at_zero == Counter({m: factorial(i)*factorial(j)*v
                                        for m, v in ans.items()}), "derivative factor")
            histories.append((budget, bool(ans), i, j))
            columns[z] = ans
    return host, columns, histories


def signed_diff(a, b):
    out = a.copy()
    out.subtract(b)
    return Counter({m: v for m, v in out.items() if v})


def triangular_response(side_trees, m, q, delta):
    """Predict the difference at budget q from top linear layers only.

    Divide by the product of the common side units through degree q.
    Propagate this linear column back up, retaining signed coefficients.
    At the top the newest slice is used once with multiplier 1.
    """
    unit = Counter({(): 1})
    side_polys = [omitted(s) for s in side_trees]
    for s in side_polys:
        unit = below(multiply(unit, s), q+1)
    bottom = Counter()
    for i in range(q+1):
        bottom.update(homogeneous(signed_diff(delta, multiply(unit, bottom)), i))
    col, result = bottom, Counter()
    remaining = m - sum(map(order, side_trees))
    for tree, side in reversed(list(zip(side_trees, side_polys))):
        remaining += order(tree)
        residual = q - (m-remaining)
        inside = multiply(side, result)
        result = inside.copy()
        if residual >= 0:
            result.update(complete(inside, residual))
            result.update(homogeneous(multiply(side, col), residual))
        col = below(multiply(side, col), q+1)
    return Counter({m: v for m, v in result.items() if v})


def verify():
    counts = Counter()
    # Each row specifies a chain of off-path rooted orders, the next
    # upper order e, and the new marked size r. Swap two different
    # e-trees below the old path to preserve the earlier linear heads.
    for sizes, e, r in (((1, 4), 3, 8), ((1, 4), 3, 7),
                        ((1, 5), 4, 8), ((2, 5), 4, 8), ((1, 6), 4, 8)):
        sides = tuple(map(star, sizes))
        b = sum(sizes)
        n = b + e + r
        g = n - 2*r
        require(0 <= g < e and r > b and 3*r > n and 2*r > n-b, "local range")
        pair = star(e), (star(e-1),)
        matrices = []
        for t0, t1 in (pair, pair[::-1]):
            inner = graft(t0, graft(t1, star(r-e)))
            counts["trees"] += 1
            mixed = {}
            for offset in range(1, e):
                tree, (vv, vy, yy), history = reconstruct(sides, inner, r, offset)
                require(order(tree) == n, "test order")
                counts["hosts"] += len(history)
                for budget, nonzero, i, j in history:
                    counts["negative"] += int(budget < 0)
                    counts["mixed"] += int(i == j == 1 and nonzero)
                    counts["double"] += int(i != j and nonzero)
                    counts["positive_lower"] += int(j == 2 and nonzero)
                mixed[offset] = vy
                mixed[0] = vv
            head = below(derivative(attached(tree), r), g+1)
            earlier = [below(derivative(attached(tree), r+i), g+1) for i in range(1, e)]
            matrices.append((head, earlier, mixed))
        left, right = matrices
        require(left[1] == right[1], "earlier linear heads are not common")
        difference = signed_diff(left[0], right[0])
        for q in range(g+1):
            val = signed_diff(left[2][g-q], right[2][g-q])
            want = triangular_response(sides, n, q, difference)
            require(want == val, f"triangular comparison at {n,q}")
            lower = triangular_response(sides, n, q, below(difference, q))
            diagonal = homogeneous(difference, q)
            require(signed_diff(val, lower) == diagonal, f"triangular diagonal at {n,q}")
            counts["triangular"] += 1
            counts["nonzero_diagonal"] += bool(diagonal)
            counts["lower_terms"] += bool(lower)
    # A separate host with a genuine earlier descendant of size r+1
    # exercises a nonzero Y^2 term. No variation hypothesis is needed
    # for this single-tree recursion.
    inner = graft(star(3), star(9))
    _, cols, history = reconstruct((star(1), star(5)), inner, 8, 1)
    require(cols[2] == Counter({(): 1}), "pure square at residual zero")
    counts["trees"] += 1
    counts["hosts"] += len(history)
    for budget, nonzero, i, j in history:
        counts["negative"] += int(budget < 0)
        counts["mixed"] += int(i == j == 1 and nonzero)
        counts["double"] += int(i != j and nonzero)
        counts["positive_lower"] += int(j == 2 and nonzero)
    for key in ("negative", "mixed", "double", "positive_lower", "nonzero_diagonal",
                "lower_terms"):
        require(counts[key] > 0, f"untested case {key}")
    print(f"Two marks: {counts['trees']} rooted trees, {counts['hosts']} host comparisons, "
          f"{counts['negative']} negative budgets, {counts['mixed']} nonzero mixed, "
          f"{counts['double']} nonzero pure squares")
    print(f"Triangular identity: {counts['triangular']} slices, "
          f"{counts['nonzero_diagonal']} nonzero diagonals, "
          f"{counts['lower_terms']} with nonzero lower corrections")


if __name__ == "__main__":
    verify()
