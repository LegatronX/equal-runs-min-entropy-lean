# Equal runs and the min-entropy of balanced negative binary autoregressive sources

Author: **Christian Rolando** (Independent researcher, France, ORCID: [`0009-0008-6423-5366`](https://orcid.org/0009-0008-6423-5366))

Lean 4 proofs (`leanprover/lean4:v4.37.1`, no Mathlib, no `sorry` in the proofs) accompanying the paper of the same title: [10.5281/zenodo.25510755](https://doi.org/10.5281/zenodo.25510755) (this DOI always leads to the latest version).

Palomar registry entry: [PALOMAR-2026-12-23-000104](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000104&version=1), registered at commit [`2314017`](https://github.com/LegatronX/equal-runs-min-entropy-lean/tree/2314017ec1f6652ae97091f239401e890baffeaf). Its review of the statements is automated and is not peer review.

## What is proved

Take a periodic binary word. At each position count the disagreements with the preceding `p` bits, and charge a cost `c m` when the count is `m`. [Conjecture 22 of Blanco-Romero and Almenares Mendoza](https://arxiv.org/abs/2612.24304v1) says that for the cost `-log₂((1-α)/2 + αm/p)`, `0 < α < 1`, the smallest mean cost is attained by two alternating runs of equal length `R`, with `p/2 < R ≤ p`. This minimum is the min-entropy rate of their source of order `p`. The cost is nonincreasing and convex in `m`.

| Statement | Lean theorem (namespace `C22`) |
| --- | --- |
| Every order `p`, every nonincreasing cost, nonconstant words in which two consecutive runs always have total length at least `p` | `equal_runs_optimal` |
| Orders `2 ≤ p ≤ 14`, every nonincreasing convex cost, all periodic words | `equal_runs_optimal_of_le_14` |

The costs take values in any linearly ordered field. The second theorem gives Conjecture 22 for these orders once the logarithmic cost is known to be nonincreasing and convex. That elementary fact is not formalized here. Neither is the passage from the min-entropy rate to periodic words, which the authors of the conjecture formalized with Mathlib in [their own repository](https://github.com/perlab-uc3m/binary-context-min-entropy).

The authors proved the conjecture for `p ≤ 5`, with Lean proofs for `p = 3, 4, 5`. The paper checks the orders 6 to 25 with programs outside Lean; the orders 15 to 25 are not covered here.

**Later work.** On 23 December 2026, after version 1 of the paper (22 December), James Ide posted [a proof for every nonincreasing cost at every order](https://doi.org/10.5281/zenodo.25547838), with [Lean code](https://github.com/expo/equal-runs). That theorem implies both theorems above and settles Conjecture 22 for all `p`. The proofs in this repository do not use it. The comment in `Challenge.lean` and the abstract of the registry entry, which say that the conjecture is open for general `p`, predate that posting.

## Files

- `Challenge.lean` contains only the definitions and the statements (its proofs are deliberately left as `sorry`). It is the file to read to know what is claimed.
- `Solution.lean` contains the complete proofs of both theorems, with an outline at the top of the file. For the second theorem it proves that a Boolean check suffices at a given order, then evaluates this check in the Lean kernel (`decide +kernel`, no `native_decide`).
- `EqualRuns/Cert/` contains the numerical data used by these checks, one certificate per order, and `EqualRuns/Step.lean` their format.
- `comparator.json` lets [Comparator](https://github.com/leanprover/comparator) check that these proofs establish exactly the statements of `Challenge.lean`.
- `scripts/certificates.py` recreates the certificates. It does not have to be trusted.

## How the second theorem is checked

At a fixed order the proof uses finitely many linear inequalities between the averages of `max(k-m, 0)`. Each one is proved for all periodic words by a potential on the `2^(p-1)` binary contexts, stored in one large integer. A list of rays with integer certificates then shows that these inequalities suffice: the mean cost of every periodic word is at least that of the best equal-run word, for all nonincreasing convex costs at once. In other words, the best equal-run cost is a lower bound for the mean cost of every periodic word.

## Build and check

```sh
lake build                              # compiles statements and proofs, prints the axioms used
lake env leanchecker Solution EqualRuns # replays all the proofs in the Lean kernel
python3 scripts/certificates.py --check # optional, recreates the certificates (needs numpy)
```

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The build takes about one minute.

Version 2 of the article describes these proofs in its Section 5, and its archive contains a copy of them, divided into several files. Version 1 cited [commit `7c0666d`](https://github.com/LegatronX/equal-runs-min-entropy-lean/tree/7c0666da1c9fa42abd6c3caa4048cc10aefe51f0), which contained only two auxiliary lemmas.

The Lean code was written by Claude (Opus 5.6, Anthropic) in a project directed by the author. See `formalization.yaml` for the scope, provenance and use of AI. The code is licensed under Apache 2.0.
