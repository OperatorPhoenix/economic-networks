"""Pure-Python augmenting-path maximum bipartite matching (Kuhn / Regin AllDifferent)."""


def _augment(var, adj, match_v, seen):
    """The augmenting-path TRACE (Hungarian): from `var`, follow an unmatched edge to a value; if it is free OR its matched
    variable can be re-augmented (alternating reachability), FLIP it onto `var`. This IS reachability over the oriented
    residual graph + a flip -- MATCHING composes, it is not a new global op."""
    for v in adj[var]:
        if v not in seen:
            seen.add(v)
            if v not in match_v or _augment(match_v[v], adj, match_v, seen):
                match_v[v] = var
                return True
    return False


def max_bipartite_matching(adj, varnames):
    """The maximum bipartite matching (value -> variable) by iterating the augmenting-path TRACE+flip. Pure -- no substrate.
    len(matching) == len(varnames) -> the AllDifferent is satisfiable; < -> a Hall infeasibility (which arc-consistency misses)."""
    match_v = {}
    for var in varnames:
        _augment(var, adj, match_v, set())
    return match_v
