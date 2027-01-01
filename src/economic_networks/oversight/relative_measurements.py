"""Exact recovery of endpoint differences on a finite comparison multigraph.

An edge (u, v, w) measures potential[v] - potential[u] with absolute error
at most w, unless its index belongs to the unknown fault set. Edge indices
distinguish parallel observations. All arithmetic is rational.
"""

from fractions import Fraction
from itertools import combinations_with_replacement


def _rational(x):
    if not isinstance(x, (int, Fraction)):
        raise TypeError("use integers or fractions.Fraction for exact data")
    return Fraction(x)


def _inputs(n, edges, fault_sets, a, b):
    if not (0 <= a < n and 0 <= b < n):
        raise ValueError("endpoint outside vertex range")
    graph = tuple((u, v, _rational(w)) for u, v, w in edges)
    if any(not (0 <= u < n and 0 <= v < n) or w < 0 for u, v, w in graph):
        raise ValueError("invalid endpoints or negative error allowance")
    faults = tuple(frozenset(f) for f in fault_sets)
    if any(not 0 <= e < len(graph) for f in faults for e in f):
        raise ValueError("invalid fault edge index")
    return graph, faults


def _closure(n, graph, omitted, readings):
    """All-pairs upper bounds for x[v] - x[u], with None for unreachable pairs."""
    dist = [[None] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = Fraction(0)
    for e, (u, v, w) in enumerate(graph):
        if e in omitted:
            continue
        y = readings[e]
        for i, j, upper in ((u, v, y + w), (v, u, w - y)):
            if dist[i][j] is None or upper < dist[i][j]:
                dist[i][j] = upper
    for k in range(n):
        for i in range(n):
            if dist[i][k] is None:
                continue
            for j in range(n):
                if dist[k][j] is None:
                    continue
                bound = dist[i][k] + dist[k][j]
                if dist[i][j] is None or bound < dist[i][j]:
                    dist[i][j] = bound
    return dist


def worst_case_radius(n, edges, fault_sets, a, b):
    """Optimal error; None means unbounded. An empty hypothesis family is vacuous."""
    graph, faults = _inputs(n, edges, fault_sets, a, b)
    zeros = (0,) * len(graph)
    radius = Fraction(0)
    for first, second in combinations_with_replacement(faults, 2):
        distance = _closure(n, graph, first | second, zeros)[a][b]
        if distance is None:
            return None
        radius = max(radius, distance)
    return radius


def feasible_hull(n, edges, fault_sets, a, b, readings):
    """Extrema of compatible contrasts; (None,None) means any value is possible.

    Returns None if the readings refute all fault hypotheses. The hull can
    contain gaps. Its midpoint attains the least conditional absolute error.
    """
    graph, faults = _inputs(n, edges, fault_sets, a, b)
    readings = tuple(map(_rational, readings))
    if len(readings) != len(graph):
        raise ValueError("one reading per edge is required")
    lower, upper = [], []
    for fault in faults:
        bounds = _closure(n, graph, fault, readings)
        if any(bounds[i][i] < 0 for i in range(n)):
            continue
        if bounds[a][b] is None:
            return None, None
        lower.append(-bounds[b][a])
        upper.append(bounds[a][b])
    return (min(lower), max(upper)) if lower else None
