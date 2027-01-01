"""Fit measured action margins by a task effect plus a cue effect on observed rows."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Row:
    """One observed margin, with task and cue from separate rosters."""

    task: str
    cue: str
    margin: Fraction
    error: Fraction = Fraction(0)
    key: str | None = None

    def __post_init__(self):
        if type(self.margin) not in (Fraction, int) or type(self.error) not in (Fraction, int):
            raise TypeError("supply an exact rational margin and error")
        if self.error < 0:
            raise ValueError("row errors must be nonnegative")


@dataclass(frozen=True)
class Fit:
    radius: Fraction
    tasks: dict
    cues: dict
    # Each step is the original observation index and orientation.
    cycle: tuple


def _arcs(rows):
    vertices = {}
    arcs = []
    for i, row in enumerate(rows):
        t = vertices.setdefault(("task", row.task), len(vertices))
        c = vertices.setdefault(("cue", row.cue), len(vertices))
        arcs.append((t, c, row.error + row.margin, i, 1))
        arcs.append((c, t, row.error - row.margin, i, -1))
    return vertices, arcs


def _solve_at(arcs, count, radius):
    distance = [Fraction(0)] * count
    parent = [None] * count
    for _ in range(count):
        changed = None
        for arc in arcs:
            u, v, w, _, _ = arc
            cap = distance[u] + w + radius
            if cap < distance[v]:
                distance[v] = cap
                parent[v] = arc
                changed = v
        if changed is None:
            return distance, ()
    if not count:
        return distance, ()
    # Enter a predecessor cycle and extract its actual original arcs.
    start = changed
    for _ in range(count):
        start = parent[start][0]
    cycle = []
    v = start
    while True:
        arc = parent[v]
        cycle.append(arc)
        v = arc[0]
        if v == start:
            return distance, tuple(reversed(cycle))


def check_fit(rows, fit):
    """Replay both the upper (potentials) and lower (original rows) certificates."""
    if fit.radius < 0:
        raise ValueError("negative extra radius")
    for row in rows:
        if abs(row.margin - (fit.tasks[row.task] + fit.cues[row.cue])) > row.error + fit.radius:
            raise ValueError("task and cue effects fail a measured row")
    if not fit.cycle:
        if fit.radius:
            raise ValueError("a positive radius requires its attaining cycle")
        return
    path = []
    cost = Fraction(0)
    for i, sign in fit.cycle:
        if type(i) is not int or not 0 <= i < len(rows) or sign not in (-1,1):
            raise ValueError("cycle must name original observations and orientations")
        row = rows[i]
        step = (("task", row.task), ("cue", row.cue))
        path.append(step if sign == 1 else step[::-1])
        cost += row.error + sign * row.margin
    if any(a[1] != b[0] for a, b in zip(path, path[1:] + path[:1])):
        raise ValueError("the named rows do not give a closed walk")
    if cost + len(path) * fit.radius != 0:
        raise ValueError("the row cycle and the reported radius disagree")


def matched_fit(rows):
    """Find the attained least extra uniform error. Empty and forest designs admit zero.

    Each unsuccessful Bellman–Ford pass returns a simple negative cycle, whose
    exact required radius strictly exceeds the previous one. There are finitely
    many such cycles. The final pass produces a simultaneous additive fit.
    """
    rows = tuple(rows)
    vertices, arcs = _arcs(rows)
    radius = Fraction(0)
    witness = ()
    while True:
        d, cycle = _solve_at(arcs, len(vertices), radius)
        if not cycle:
            tasks = {key: -d[v] for (kind, key), v in vertices.items() if kind == "task"}
            cues = {key: d[v] for (kind, key), v in vertices.items() if kind == "cue"}
            result = Fit(radius, tasks, cues, witness)
            check_fit(rows, result)
            return result
        new_radius = -sum((arc[2] for arc in cycle), Fraction(0)) / len(cycle)
        if new_radius <= radius:
            raise ArithmeticError("extracted cycle failed to separate the candidate radius")
        radius = new_radius
        witness = tuple((i, sign) for _, _, _, i, sign in cycle)


def witness_scope(rows, fit):
    """Identify a single-cell replicate conflict before interpreting a crossed effect."""
    check_fit(rows, fit)
    if not fit.radius:
        return "admits additive fit at stated errors"
    tasks = {rows[i].task for i, _ in fit.cycle}
    cues = {rows[i].cue for i, _ in fit.cycle}
    if len(tasks) == 1 and len(cues) == 1:
        return "replicate disagreement within one cell"
    if min(len(tasks), len(cues)) < 2:
        return "replicate disagreement without a crossed comparison"
    return "crossed task and cue observations"


def paired_change(before, after):
    """Require identically ordered matched observations and sum the two error budgets."""
    result = []
    seen = set()
    for b, a in zip(before, after, strict=True):
        identity = (b.task, b.cue, b.key)
        if identity != (a.task, a.cue, a.key) or identity in seen:
            raise ValueError("pair each distinct observation on task, cue and replicate key")
        seen.add(identity)
        result.append(Row(b.task,b.cue,b.margin-a.margin,b.error+a.error,b.key))
    return result
