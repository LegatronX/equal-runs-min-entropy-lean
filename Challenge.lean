module

/-!
# Equal runs and the min-entropy of balanced negative binary autoregressive sources

Author: Christian Rolando (Independent researcher, ORCID: 0009-0008-6423-5366)
Paper: https://doi.org/10.5281/zenodo.25510756 (version 1)

Let `y` be a two-sided periodic binary word. At each position `t` count the indices `1 ≤ i ≤ p` with
`y (t - i) ≠ y t`, and charge the cost `c m` when this count is `m`. Conjecture 22 of Blanco-Romero
and Almenares Mendoza (arXiv:2612.24304v1) says that, for the cost
`c m = -log₂ ((1 - α)/2 + α m / p)` with `0 < α < 1`, the smallest mean cost over a period is
attained by a word made of two alternating runs of equal length `R`, with `p/2 < R ≤ p`. This
smallest mean is the min-entropy rate of their autoregressive source of order `p`.

That cost is nonincreasing and convex in `m`. The statements below hold for all costs of these
kinds, with values in any linearly ordered field. That the logarithmic cost is of this kind, and
the link between the min-entropy rate and periodic words, are not formalized here.

* `equal_runs_optimal`: every order `p` and every nonincreasing cost, for the nonconstant words in
  which two consecutive runs always have total length at least `p`.
* `equal_runs_optimal_of_le_14`: every periodic word, for the orders `2 ≤ p ≤ 14` and every
  nonincreasing convex cost. With the logarithmic cost this is Conjecture 22 for these orders. The
  authors of the conjecture proved it for `p ≤ 5`, with Lean proofs for `p = 3, 4, 5`. It remains
  open for general `p`.

In both statements the length `R` depends only on `p` and `c`. To avoid divisions, the
comparison of the means `cost c (equalRuns R) p (2*R) / (2*R) ≤ cost c y p n / n` is multiplied by
`2*R*n`.

This file contains only definitions and statements. The proofs are in the directory `EqualRuns`.
-/

@[expose] public section
open Lean.Grind
namespace C22
attribute [local instance] Semiring.natCast

/-- Number of indices `1 ≤ i ≤ p` with `y (t - i) ≠ y t`. -/
def diffs (y : Int → Bool) (t : Int) : Nat → Nat
  | 0 => 0
  | p+1 => diffs y t p + if y (t - ((p+1 : Nat) : Int)) ≠ y t then 1 else 0

/-- `f 0 + f 1 + ... + f (n-1)`. -/
def total {A : Type} [Add A] [Zero A] (f : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => total f n + f n

/-- Sum of the costs `c (diffs y t p)` over the positions `0 ≤ t < n`. -/
def cost {A : Type} [Add A] [Zero A] (c : Nat → A) (y : Int → Bool) (p n : Nat) : A :=
  total (fun t => c (diffs y (t : Int) p)) n

/-- The periodic word made of `R` equal bits followed by `R` opposite bits. -/
def equalRuns (R : Nat) (t : Int) : Bool := decide (t % (2 * (R : Int)) < R)

/-- A run of `y` starts at position `s`. -/
def RunStart (y : Int → Bool) (s : Int) : Prop := y (s - 1) ≠ y s

variable {A : Type} [Field A] [LE A] [LT A] [Std.IsLinearOrder A] [Std.LawfulOrderLT A]
  [OrderedRing A]

/-- **Theorem 1.** For a nonincreasing cost, some word made of two equal alternating runs of length
`R`, with `p/2 < R ≤ p`, has the smallest mean cost among all nonconstant periodic words in which
any two consecutive runs have total length at least `p`. -/
theorem equal_runs_optimal (p : Nat) (hp : 1 ≤ p)
    (c : Nat → A) (dec : ∀ m, m < p → c (m+1) ≤ c m) :
    ∃ R, p/2 < R ∧ R ≤ p ∧ ∀ (n : Nat) (y : Int → Bool), 1 ≤ n → (∀ t, y (t + n) = y t) →
      (∃ t, y t ≠ y 0) →
      (∀ s m u, RunStart y s → RunStart y m → RunStart y u → s < m → m < u → (p : Int) ≤ u - s) →
      (n : A) * cost c (equalRuns R) p (2*R) ≤ ((2*R : Nat) : A) * cost c y p n := by
  sorry

/-- **Theorem 2, orders 2 to 14.** For a nonincreasing convex cost, some word made of two equal
alternating runs of length `R`, with `p/2 < R ≤ p`, has the smallest mean cost among all periodic
words, without any condition on the runs. -/
theorem equal_runs_optimal_of_le_14 (p : Nat) (hp : 2 ≤ p) (hp' : p ≤ 14)
    (c : Nat → A) (dec : ∀ m, m < p → c (m+1) ≤ c m)
    (conv : ∀ m, m+2 ≤ p → 2 * c (m+1) ≤ c m + c (m+2)) :
    ∃ R, p/2 < R ∧ R ≤ p ∧ ∀ (n : Nat) (y : Int → Bool), 1 ≤ n → (∀ t, y (t + n) = y t) →
      (n : A) * cost c (equalRuns R) p (2*R) ≤ ((2*R : Nat) : A) * cost c y p n := by
  sorry

end C22
