"""Exact power and attainable witnesses for a finite adaptive audit menu."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache


@dataclass(frozen=True)
class ReadPlan:
    """A deterministic tree with children in the declared observation order."""

    action: object
    children: tuple


@dataclass(frozen=True)
class Optimum:
    value: Fraction
    rates: tuple
    plan: object
    weights: tuple


def best_audit(actions, observations, mechanisms, channel, successor, start, depth, weights):
    """Maximize a signed sum of per-mechanism flag rates over one shared plan.

    channel(h, state, action) returns exact masses in observation order. Leaf
    decisions use the signed masses after the observed history. State values
    must be hashable and fully determine the next channel. Branches of zero
    signed weight may use any decision, but their actual rates are still replayed.
    """
    actions, observations, mechanisms = map(tuple, (actions, observations, mechanisms))
    weights = tuple(map(Fraction, weights))
    if not isinstance(depth, int) or depth < 0 or not actions or not observations or not mechanisms:
        raise ValueError("require finite nonempty rosters and a nonnegative integer horizon")
    if any(len(set(roster)) != len(roster) for roster in (actions, observations, mechanisms)):
        raise ValueError("each named roster must have distinct entries")
    if len(weights) != len(mechanisms):
        raise ValueError("one signed objective coefficient per mechanism")

    @lru_cache(maxsize=None)
    def rows(state, action):
        result = []
        for hypothesis in mechanisms:
            row = tuple(map(Fraction, channel(hypothesis, state, action)))
            if len(row) != len(observations) or any(x < 0 for x in row) or sum(row) != 1:
                raise ValueError("every observation law must be a normalized nonnegative row")
            result.append(row)
        return tuple(result)

    @lru_cache(maxsize=None)
    def solve(state, remaining, mass):
        if remaining == 0:
            flag = sum(mass) > 0
            return Optimum(max(Fraction(0), sum(mass)),
                           (Fraction(int(flag)),) * len(mass), flag, mass)
        best = None
        for action in actions:
            law = rows(state, action)
            children = []
            for j, observation in enumerate(observations):
                posterior_mass = tuple(m * row[j] for m, row in zip(mass, law))
                children.append(solve(successor(state, action, observation), remaining - 1,
                                      posterior_mass))
            rates = tuple(sum(row[j] * child.rates[i] for j, child in enumerate(children))
                          for i, row in enumerate(law))
            value = sum(m * r for m, r in zip(mass, rates))
            if value != sum(child.value for child in children):
                raise ArithmeticError("attaining tree disagrees with backward score")
            if best is None or value > best.value:
                best = Optimum(value, rates, ReadPlan(action, tuple(child.plan for child in children)), mass)
        return best

    return solve(start, depth, weights)


def box_violation(optimum, weights, centers, radii):
    """A positive result certifies no mixture fits the proposed rate box."""
    weights, centers, radii = (tuple(map(Fraction, v)) for v in (weights, centers, radii))
    if not (len(weights) == len(centers) == len(radii) == len(optimum.rates)) or any(r < 0 for r in radii):
        raise ValueError("supply one center and nonnegative radius per mechanism")
    if weights != optimum.weights:
        raise ValueError("the supplied objective differs from the attaining score")
    return sum(w * b - abs(w) * r for w, b, r in zip(weights, centers, radii)) - optimum.value

