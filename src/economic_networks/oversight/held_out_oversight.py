"""Exact projection of a feasible matched additive model onto one unmeasured cell."""

from dataclasses import dataclass
from fractions import Fraction

from .matched_oversight import Row, _arcs, matched_fit


@dataclass(frozen=True)
class Prediction:
    lower: Fraction | None
    upper: Fraction | None
    lower_path: tuple
    upper_path: tuple


def _shortest(arcs, count, radius, start, end):
    d = {start: (Fraction(0), ())}
    for _ in range(count-1):
        changed = False
        previous = d.copy()
        for u,v,w,i,sign in arcs:
            if u not in previous:
                continue
            cost = previous[u][0]+w+radius
            if v not in d or cost < d[v][0]:
                d[v] = (cost, previous[u][1]+((i,sign),))
                changed = True
        if not changed:
            break
    return d.get(end,(None,()))


def held_out_range(rows, task, cue, radius=0):
    """Return attainable endpoints and row-ID paths. An unbounded endpoint is None."""
    rows = tuple(rows)
    if type(radius) not in (int,Fraction) or radius < 0:
        raise ValueError("use a nonnegative rational extra error")
    if matched_fit(rows).radius > radius:
        raise ValueError("observations admit no additive fit at the specified tolerance")
    vertices,arcs = _arcs(rows)
    u = vertices.setdefault(("task",task),len(vertices))
    v = vertices.setdefault(("cue",cue),len(vertices))
    upper,upath = _shortest(arcs,len(vertices),radius,u,v)
    reverse,lpath = _shortest(arcs,len(vertices),radius,v,u)
    lower = None if reverse is None else -reverse
    return Prediction(lower,upper,lpath,upath)


def endpoint_fit(rows, task, cue, radius, prediction):
    """Produce simultaneous fits attaining a chosen endpoint or proposed value."""
    observations = [Row(row.task,row.cue,row.margin,row.error+radius,row.key) for row in rows]
    observations.append(Row(task,cue,prediction))
    fit = matched_fit(observations)
    if fit.radius:
        raise ValueError("proposed held-out value is inconsistent with the observed rows")
    return fit
