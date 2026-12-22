"""Integer consistency checks for the affine orbits and the completion bounds."""
from collections import Counter
from itertools import product
from math import comb, gcd

from trees import require


def units(m):
    return tuple(i for i in range(1, m) if gcd(m, i) == 1)


def affine_graphs(m):
    """All subgroups whose projection to the unit group is injective.

    Such a subgroup is abelian. Adjoin one commuting generator and
    enumerate its cosets until the first repeated multiplier. This is
    a graph again exactly when the lifted map also repeats there.
    """
    def compose(f, g):
        a, b = f
        c, d = g
        return a*c % m, (a*d+b) % m

    identity = frozenset({(1, 0)})
    pending, seen = [identity], {identity}
    maps = tuple(product(units(m), range(m)))
    while pending:
        group = pending.pop()
        yield group
        multipliers = {a for a, b in group}
        for f in maps:
            if f[0] in multipliers:
                continue
            if any(compose(f, h) != compose(h, f) for h in group):
                continue
            extension = set(group)
            power = f
            while power[0] not in multipliers:
                extension.update(compose(power, h) for h in group)
                power = compose(power, f)
            if power not in group:
                continue
            enlarged = frozenset(extension)
            if enlarged not in seen:
                seen.add(enlarged)
                pending.append(enlarged)


def directions():
    total, exceptions = 0, Counter()
    for m in range(2, 25):
        for group in affine_graphs(m):
            total += 1
            require(len({a for a, b in group}) == len(group), "nontrivial translation")
            largest = max(len({(a*x+b) % m for a, b in group}) for x in range(m))
            require(largest * (2 if m % 8 == 0 else 1) >= len(group),
                    f"short orbit modulo {m}")
            if largest < len(group):
                exceptions[m] += 1
    require(exceptions[8] > 0, "modulo-eight exception not exercised")
    print(f"Affine orbits: {total} translation-free groups for moduli 2..24, "
          f"no full orbit in {dict(sorted(exceptions.items()))}")

    # Recompute the short list by a totient sieve, independently of
    # the prime-power estimate in the article.
    bound = 10000
    phi = list(range(bound+1))
    for prime in range(2, bound+1):
        if phi[prime] == prime:
            for m in range(prime, bound+1, prime):
                phi[m] -= phi[m] // prime
    candidates = [m for m in range(2, bound+1)
                  if phi[m]**2 < (4 if m % 8 == 0 else 1)*m]
    require(candidates == [2, 6, 8, 24], "unexpected modulus")
    rows = []
    for m in candidates:
        if m == 2:  # p >= r/2 > j-1
            continue
        loss = 2 if m % 8 == 0 else 1
        for d in range(phi[m]//loss, m):
            for q in range(1, 1+(m-1)//(d*d)):
                for k in range(q*d, 1+(m-1)//d):
                    require(q == 1 and m <= 2*d*d, "direction reduction")
                    rows.append((m, d, k))
    require(rows == [(6, 2, 2), (8, 2, 2), (8, 2, 3), (24, 4, 4), (24, 4, 5)],
            f"unexpected directions {rows}")
    tested = Counter()
    for m, d, k in rows:
        for p in range(1, 301):
            r = m*p
            for j in range(d*p+1, 1+(r-1)//k):
                h = r-k*j
                degree = 2 if m in (6, 8) else k
                b = max(2*p+h-1, p+j, 3*p) if m == 6 else k*p+j
                require(degree**2*p+d*(b-r) < 0 and k < 2*d, "resultant bound")
                tested[m] += 1
    print(f"Directions (M,D,k): {rows}")
    print(f"Resultant bounds (1 <= p <= 300): {dict(tested)}, total {sum(tested.values())}")


def complements():
    # The hypothetical last mismatch is at j and the current cut at b.
    # I is zeroed before j. A repeated variable creates only one
    # contribution for that index, not one for each copy in a monomial.
    tested = fixed = 0
    j = 3
    for length in range(1, 11):
        b = j + length
        for middle in product((0, 1), repeat=length-1):
            present = [0]*j + [1, *middle, 1]
            for q in range(1, length+3):
                digit = [v-(present[i-q] if i >= q else 0) for i, v in enumerate(present)]
                require(sum(digit) == sum(present[max(j, b-q+1):]) > 0,
                        "telescoping failed")
                last = max(i for i, v in enumerate(digit) if v)
                for target in range(last, j+b+1):
                    coefficients = Counter()
                    for i, v in enumerate(digit):
                        if not v:
                            continue
                        other = target-i
                        require(0 <= other <= b, "complement out of range")
                        fixed += int(i == other)
                        coefficients[tuple(sorted((b, b, i, other)))] += v
                    require(any(coefficients.values()), "all completions cancel")
                    tested += 1
    print(f"Complementary positions: {tested} sums, {fixed} fixed-point contributions")


def interpolation():
    """Evaluate both sides of the node-variation formula at all nodes.

    The second test multiplies the signed linear factors through V^2
    directly. No interpolation formula is used for its left side.
    """
    from fractions import Fraction
    from math import prod

    node_tests = quadratic_tests = 0
    for m in range(3, 11):
        n = m-1
        for step in (1, 2, 5):
            nodes = [step*i*(i+1)//2 for i in range(m)]
            d = [(-1)**i*(2*i+1) for i in range(m)]
            for r in range(n+1):
                values = [a**r for a in nodes]
                for h, y in enumerate(nodes):
                    # At a node only products omitting h can survive.
                    r_value = d[h]*prod(a-y for j, a in enumerate(nodes) if j != h)
                    r_prime = direct = divided = 0
                    for i, a in enumerate(nodes):
                        if i == h:
                            continue
                        others = prod(z-y for j, z in enumerate(nodes) if j not in (i, h))
                        direct += (d[h]*values[i] + d[i]*values[h])*others
                        r_prime -= (d[h]+d[i])*others
                        divided += Fraction(values[i]-values[h], a-y)
                    require(direct == -values[h]*r_prime + r_value*divided,
                            f"node variation at {m,step,r,h}")
                    node_tests += 1

            lam = Fraction(step-4, step+2)
            delta = Fraction(2*m+1, 3)
            c = -n*delta*lam
            weights = [-a*c/prod(z-a for j, z in enumerate(nodes) if j != i)
                       for i, a in enumerate(nodes)]
            for x in range(m):
                sides = []
                for sign in (1, -1):
                    v0, v1, v2 = 1, 0, 0
                    for a, b in zip(nodes, weights):
                        term = x+a
                        direction = lam*a + sign*b/2
                        v0, v1, v2 = (v0*term, v1*term+v0*direction,
                                      v2*term+v1*direction)
                    sides.append((v1, v2))
                first, second = (a-b for a, b in zip(*sides))
                require(first == c*x, "linear boundary coefficient")
                required = -comb(n, 2)*delta*lam**2*x
                require(second == 2*required, "quadratic boundary coefficient")
                if x:
                    require(second != required, "missing factor of two")
                quadratic_tests += 1
    print(f"Node variation: {node_tests} node evaluations, "
          f"{quadratic_tests} paired-product evaluations")


def first_layer():
    # Normalize by delta = 1. Compare the entire row at X = -1
    # and re-expand X = B + z before taking either completion.
    for m in range(3, 21):
        n = m-1
        row = [(-1)**(n-i)*comb(m, i) for i in range(n+1)]
        for i, a in enumerate(row):
            require(a*(-1)**(n-i) == comb(m, i), "first-layer sign")
        shifted = [sum(row[i]*comb(n-i, h-i) for i in range(h+1))
                   for h in range(n+1)]
        require(shifted == [(-1)**(n-i) for i in range(n+1)], "present mark")
        require((row[n]+row[n-1] == 0) == (m == 3), "absent mark")
    print("First-layer normalization: all coefficients for 3 <= m <= 20")


def verify():
    first_layer()
    interpolation()
    directions()
    complements()


if __name__ == "__main__":
    verify()
