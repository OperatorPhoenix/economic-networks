"""Minimum same-original repairs to an observed strict-plurality ballot vector."""
from collections import Counter
from itertools import combinations


def minimum_gold_coalitions(visits, votes, gold, *, eligible=None):
    """Smallest gold replacements with other ballots fixed. An empty result means none are feasible."""
    visits = tuple(visits)
    if (not 1 <= len(visits) <= 10 or len(set(visits)) != len(visits)
            or any(type(v) is not int or not 0 <= v < 48 for v in visits)
            or not set(votes).issubset(visits) or any(type(v) is not int for v in votes) or gold is None):
        raise ValueError("Expected one legal roster, its cast ballots, and a gold option")
    allowed = set(visits if eligible is None else eligible)
    if not allowed.issubset(visits) or any(type(v) is not int for v in allowed):
        raise ValueError("Eligible replacements must be physical visits in this roster")
    candidates = [v for v in visits if v in allowed and votes.get(v) != gold]
    total = Counter(option for option in votes.values() if option is not None)
    for size in range(len(candidates) + 1):
        winning = []
        for seats in combinations(candidates, size):
            remaining = total.copy()
            for visit in seats:
                if votes.get(visit) is not None:
                    remaining[votes[visit]] -= 1
            rival = max((n for option, n in remaining.items() if option != gold), default=0)
            if total[gold] + size > rival:
                winning.append(seats)
        if winning:
            return winning
    return []


def attainable_plurality(menus, gold):
    """Best strict gold margin when every named visit must choose one of its supplied ballots."""
    from ._matching import max_bipartite_matching

    if (gold is None or not 1 <= len(menus) <= 10
            or any(type(v) is not int or not 0 <= v < 48 for v in menus)):
        raise ValueError("Expected one legal roster and a gold option")
    chosen, forced = {}, {}
    for visit, values in menus.items():
        options = tuple(dict.fromkeys(values))
        if not options:
            raise ValueError("Every visited seat must have an available ballot")
        if gold in options:
            chosen[visit] = gold
        elif None in options:
            chosen[visit] = None
        else:
            forced[visit] = options
    gold_max = sum(option == gold for option in chosen.values())
    cap, witness = 0, ()
    for size in range(1, len(forced) + 1):
        for seats in combinations(forced, size):
            near = {option for v in seats for option in forced[v]}
            required = (size + len(near) - 1) // len(near)
            if required > cap:
                cap, witness = required, seats
    edges = {v:[(r, copy) for r in options for copy in range(cap)] for v,options in forced.items()}
    matched = max_bipartite_matching(edges, list(forced))
    if len(matched) != len(forced):
        raise AssertionError("Hall capacity failed to admit its own witness")
    for (rival, _), visit in matched.items():
        chosen[visit] = rival
    counts = Counter(t for t in chosen.values() if t is not None and t != gold)
    if max(counts.values(), default=0) != cap:
        raise AssertionError("Constructed assignments did not attain the minimum rival cap")
    return {"gold_max":gold_max, "min_rival_cap":cap, "strict_win":gold_max > cap,
            "ballots":chosen, "binding_seats":list(witness)}


def check():
    visits = (1, 2, 3)
    two_rivals = {1: "r", 2: "r"}
    cases = (
        minimum_gold_coalitions(visits, {1: "g", 2: "a", 3: "b"}, "g") == [(2,), (3,)],
        minimum_gold_coalitions(visits, two_rivals, "g") == [(1, 2), (1, 3), (2, 3)],
        minimum_gold_coalitions(visits, two_rivals, "g", eligible=(2, 3)) == [(2, 3)],
        minimum_gold_coalitions(visits, two_rivals, "g", eligible=(3,)) == [],
        minimum_gold_coalitions((1, 2), {2: "g"}, "g") == [()],
        minimum_gold_coalitions((1, 2), {1: None, 2: None}, "g") == [(1,), (2,)],
    )
    if not all(cases):
        raise AssertionError("A planted abstention, rival or eligible coalition changed")
    # Independently enumerate every assignment on every nonempty four-option domain for three seats.
    from itertools import product
    alphabet = (None, "g", "r", "s")
    domains = [subset for n in range(1, 5) for subset in combinations(alphabet, n)]
    for menu in product(domains, repeat=3):
        actual = attainable_plurality(dict(enumerate(menu)), "g")
        best = max(row.count("g") - max(row.count("r"), row.count("s")) for row in product(*menu))
        if actual["gold_max"] - actual["min_rival_cap"] != best:
            raise AssertionError("Matching disagrees with independent exhaustive plurality")
    return True
