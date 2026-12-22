"""Check upper path products and component derivatives against explicit cuts."""
from collections import Counter
from functools import cache

from trees import cuts, order, require, tag, trees


def multiply(left, right):
    out = Counter()
    for m, a in left.items():
        for n, b in right.items():
            out[tuple(sorted(m + n))] += a*b
    return out


def add_part(poly, j):
    return Counter({tuple(sorted(m + (j,))): a for m, a in poly.items()})


def homogeneous(poly, degree):
    return Counter({m: a for m, a in poly.items() if sum(m) == degree})


def below(poly, cutoff):
    return Counter({m: a for m, a in poly.items() if sum(m) < cutoff})


@cache
def enumerated(tree):
    return cuts(tree)


def omitted(tree):
    return enumerated(tree)[0]


def attached(tree):
    small, full = enumerated(tree)
    return small + full


def complete(poly, n):
    result = Counter()
    for m, a in poly.items():
        j = n - sum(m)
        require(j > 0, "nonpositive part in completion")
        result[tuple(sorted(m + (j,)))] += a
    return result


def derivative(poly, j):
    result = Counter()
    for m, a in poly.items():
        if j in m:
            k = m.index(j)
            result[m[:k] + m[k+1:]] += a * m.count(j)
    return result


def rebuild(segments):
    """The last segment has no attached path child."""
    node = segments[-1]
    for off_path in reversed(segments[:-1]):
        node = tuple(sorted(off_path + (node,), key=lambda x: (order(x), x)))
    return node


def positions(tree):
    """List the consecutive descendants larger than half the full order."""
    n = order(tree)
    node = tree
    segments = []
    path = Counter({(): 1})
    b = 0
    while True:
        big = [i for i, t in enumerate(node) if 2*order(t) > n]
        if not big:
            return
        require(len(big) == 1, "multiple large children")
        i = big[0]
        child = node[i]
        segment = node[:i] + node[i+1:]
        j = n - order(child)
        previous = rebuild(segments) if segments else None
        segments.append(segment)
        upper = rebuild(segments)
        yield b, j, previous, segment, upper, path, child
        path = multiply(path, omitted(segment))
        b, node = j, child


def verify(limit=9):
    tested = instances = exceptions = slopes = 0
    primes = (2, 3, 5, 7)
    for n in range(1, limit+1):
        seen = {prime: set() for prime in primes}
        for tree in trees(n):
            tested += 1
            p, full = enumerated(tree)
            require(complete(p, n) == full, f"completion at {tag(tree)}")
            # T^n Q_X(z/T^j) is indexed by (T exponent, z exponent).
            # Check the Eisenstein data and uniqueness among all rooted
            # types of a fixed order separately for each prime.
            barred = Counter()
            for parts, count in (p + full).items():
                barred[n-sum(parts), len(parts)] += count
            require(barred[n, 0] == barred[0, 1] == 1 and
                    all(j or i == n for i, j in barred), "Eisenstein data")
            for prime, profiles in seen.items():
                vector = frozenset((i, j, count % prime)
                                   for (i, j), count in barred.items() if count % prime)
                require(vector not in profiles, f"barred collision at {n} modulo {prime}")
                profiles.add(vector)
            product = Counter({(): 1})
            for child in tree:
                product = multiply(product, attached(child))
            require(p == product, f"attachment at {tag(tree)}")
            chain = list(positions(tree))
            for b, j, previous, segment, upper, path, _ in chain:
                d = j - b
                actual = below(omitted(upper), d)
                predicted = below(multiply(path, omitted(segment)), d)
                require(predicted == actual, f"path at {(tag(tree), b, j)}")
                instances += 1
                if previous is not None:
                    obsolete = below(multiply(omitted(previous), omitted(segment)), d)
                    exceptions += int(obsolete != actual)
            for j in range(1, (n+1)//2):
                slope = homogeneous(p, j)
                for _, d, _, _, upper, _, child in chain:
                    if d <= j:
                        slope += multiply(attached(upper), homogeneous(omitted(child), j-d))
                require(slope == derivative(p + full, n-j),
                        f"marked component at {(tag(tree), j)}")
                slopes += 1
    # A chain of two ancestors, then a parent with one side leaf and
    # one five-vertex child. Positions 2 and 4 are consecutive.
    bottom = ((), (), (), ())
    witness = ((((), bottom),),)
    row = next(row for row in positions(witness) if row[:2] == (2, 4))
    _, _, previous, segment, upper, path, _ = row
    actual = omitted(upper)[(1,)]
    old = multiply(omitted(previous), omitted(segment))[(1,)]
    new = multiply(path, omitted(segment))[(1,)]
    require((actual, old, new) == (1, 2, 1), "wrong path regression")
    require(exceptions > 0, "path test failed to exercise the old error")
    print(f"Paths: {tested} rooted trees, {instances} segment checks, "
          f"{slopes} marked derivatives, {exceptions} mismatches for the obsolete rule")
    print(f"Path witness {tag(witness)}, (b,j)=(2,4): actual={actual}, "
          f"obsolete={old}, corrected={new}")
    print(f"Barred attachment polynomials: {tested} distinct rooted profiles "
          f"through order {limit} in each characteristic {primes}")
    check_examples()


def check_examples():
    """Rooted examples and a full unrooted comparison in the article."""
    leaf = ()
    path2 = (leaf,)
    path3 = (path2,)
    x, y = (leaf, leaf, path3), (path2, (leaf, leaf))
    delta = omitted(x).copy()
    delta.subtract(omitted(y))
    u3 = enumerated(path3)[1]
    expected = add_part(u3, 1)
    expected.subtract(add_part(u3, 2))
    require(delta == expected, "six-vertex homogeneous factor")
    for tree in (x, y):
        require({m[0]: c for m, c in omitted(tree).items() if len(m) == 1}
                == {1: 3, 2: 1, 3: 1}, "six-vertex one-cut data")
    left, right = (x, x, x), (y, y, y)
    delta_u = enumerated(left)[1].copy()
    delta_u.subtract(enumerated(right)[1])
    require(not any(c for m, c in delta_u.items() if len(m) == 2), "single-edge splits")
    require(delta_u[(1, 3, 15)] == 3, "unrooted distinguishing coefficient")

    a, b = (leaf, leaf, (leaf, path2)), (path2, (leaf, leaf, leaf))
    diff = omitted(a).copy()
    diff.subtract(omitted(b))
    require(not any(c for m, c in diff.items() if sum(m) < 4), "early original difference")
    # homogeneous() preserves signed coefficients.
    require(homogeneous(diff, 4) == Counter({(2, 2): 1, (1, 3): -1}),
            "weight-four difference")
    geo = Counter()
    for parts, c in diff.items():
        geo[(sum(parts), len(parts))] += c
    target = Counter({(w, j): sign*value for w, sign in ((5, 1), (6, -1))
                      for j, value in enumerate((1, 3, 3, 1), 2)})
    require(geo == target, "seven-vertex specialization")
    print("Worked examples: orders 6, 7 and 19 verified by cut masks")


if __name__ == "__main__":
    verify()
