# Two lemmas on disagreement costs

Christian Rolando, Independent researcher, France · [ORCID 0009-0008-6423-5366](https://orcid.org/0009-0008-6423-5366)

This Lean 4 project accompanies *Equal runs and the min-entropy of balanced
negative binary autoregressive sources*. The question comes from
[Conjecture 22 of Blanco-Romero and Almenares Mendoza](https://arxiv.org/abs/2612.24304v1).

The formalization covers two steps of the argument. The passage to periodic
words, the logarithmic application and the computer-assisted check for
orders 6 through 25 are outside its scope. The unrestricted conjecture
for all orders remains open in this work.

## Hinge decomposition

For a binary source with memory p the number m of disagreements lies
between 0 and p. A nonincreasing discretely convex cost on this interval is
its terminal value plus a sum of nonnegative multiples of max(k−m,0).
`C22.decomposition` proves this by induction using repeated addition
(`copies`) and explicit additive and order assumptions. The successive
drops telescope.

## Threshold inequality

Consider a run of length b preceded by one of length a. Suppose that the
two runs immediately before b cover the memory. At a threshold k between
1 and p, write L = p−k+1. The number of positions in b reaching k
disagreements equals min(b,L) if a ≥ k and zero otherwise.
`C22.threshold` bounds this quantity by the corresponding count for b = a
plus the difference of a potential. The potential terms cancel when
summed around a period.

## Verification

With Lean 4.37.1 and Lake, run

```sh
lake build
lake env leanchecker Solution
```

No Mathlib dependency is needed. `Challenge.lean` gives the statements
with two deliberate placeholders for Comparator. `Solution.lean` proves
both statements without placeholders and reports their axioms.
The expected axioms are `propext`, `Quot.sound` and `Classical.choice`.

The code is licensed under Apache 2.0. See `formalization.yaml` for the
scope, provenance and use of AI.
