"""A minimax common score vector for finitely many possible score assignments."""

from fractions import Fraction
from numbers import Rational


def comparison_center(worlds, targets):
    """Return (least nonnegative radius, scores) for directed one-sided errors.

    The error on u -> v is (scores[v] - scores[u]) - (world[v] - world[u]).
    Include both orientations to bound absolute errors. Values must be rational.
    """
    worlds = tuple(tuple(world) for world in worlds)
    if not worlds:
        raise ValueError("at least one world is required")
    n = len(worlds[0])
    if any(len(world) != n for world in worlds):
        raise ValueError("worlds must use the same vertex set")
    if any(not isinstance(x, Rational) for world in worlds for x in world):
        raise TypeError("integer or rational scores required")
    constraints = []
    for u, v in targets:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("target endpoint outside the vertex set")
        minimum = min(Fraction(world[v]) - Fraction(world[u]) for world in worlds)
        constraints.append((u, v, minimum))

    # Karp's maximum cycle mean on the negated edge minima. Starting from all
    # vertices includes every weak component. None marks unreachable lengths.
    walks = [[Fraction(0)] * n]
    for _ in range(n):
        row = [None] * n
        for u, v, minimum in constraints:
            source = walks[-1][u]
            if source is not None:
                weight = source - minimum
                if row[v] is None or row[v] < weight:
                    row[v] = weight
        walks.append(row)
    radius = Fraction(0)
    for v, final in enumerate(walks[n]):
        if final is not None:
            slope = min((final - walks[k][v]) / (n - k)
                        for k in range(n) if walks[k][v] is not None)
            radius = max(radius, slope)

    # Replay the feasible difference constraints at that radius.
    scores = [Fraction(0)] * n
    for _ in range(n):
        updated = False
        for u, v, minimum in constraints:
            cap = scores[u] + radius + minimum
            if cap < scores[v]:
                scores[v] = cap
                updated = True
        if not updated:
            break
    if any(scores[v] - scores[u] > radius + minimum for u, v, minimum in constraints):
        raise ArithmeticError("computed radius failed its feasibility certificate")
    return radius, tuple(scores)
