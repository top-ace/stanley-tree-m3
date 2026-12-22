"""Unlabelled rooted trees and a direct edge-subset oracle. Standard library only."""
from collections import Counter
from functools import cache


@cache
def order(tree):
    return 1 + sum(map(order, tree))


def tag(tree):
    return "(" + "".join(map(tag, tree)) + ")"


@cache
def trees(n):
    """Canonical nested tuples. A child forest is a nondecreasing multiset."""
    if n < 1:
        raise ValueError("positive order required")
    smaller = [t for k in range(1, n) for t in trees(k)]

    def forests(total, start):
        if total == 0:
            yield ()
            return
        for i in range(start, len(smaller)):
            t = smaller[i]
            size = order(t)
            if size > total:
                break
            for tail in forests(total - size, i):
                yield (t,) + tail

    return tuple(forests(n - 1, 0))


def parents(tree):
    """Preorder vertex numbers. The root is vertex zero."""
    result = []

    def visit(node, parent):
        here = len(result)
        result.append(parent)
        for child in node:
            visit(child, here)

    visit(tree, -1)
    return result


def cuts(tree):
    """Return exact P and U with sorted tuples of part sizes as monomials.

    Enumerate all cut masks explicitly, independently of the attachment
    recurrence. A set bit on vertex v deletes its edge to its parent.
    """
    parent = parents(tree)
    n = len(parent)
    omitted, full = Counter(), Counter()
    for mask in range(1 << (n - 1)):
        sizes = [1] * n
        outside = []
        for v in range(n - 1, 0, -1):
            if mask & (1 << (v - 1)):
                outside.append(sizes[v])
            else:
                sizes[parent[v]] += sizes[v]
        omitted[tuple(sorted(outside))] += 1
        full[tuple(sorted(outside + [sizes[0]]))] += 1
    return omitted, full


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)
