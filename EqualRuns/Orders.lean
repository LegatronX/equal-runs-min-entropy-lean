module
public import EqualRuns.Cert.P2
public import EqualRuns.Cert.P3
public import EqualRuns.Cert.P4
public import EqualRuns.Cert.P5
public import EqualRuns.Cert.P6
public import EqualRuns.Cert.P7
public import EqualRuns.Cert.P8
public import EqualRuns.Cert.P9
public import EqualRuns.Cert.P10
public import EqualRuns.Cert.P11
public import EqualRuns.Cert.P12
public import EqualRuns.Cert.P13
public import EqualRuns.Cert.P14

/-!
# The conjecture for the orders 2 to 14
-/

@[expose] public section
open Lean.Grind
namespace C22
attribute [local instance] Semiring.natCast

variable {A : Type} [Field A] [LE A] [LT A] [Std.IsLinearOrder A] [Std.LawfulOrderLT A]
  [OrderedRing A]

/-- **Theorem 2, orders 2 to 14.** For a nonincreasing convex cost, some word made of two equal
alternating runs of length `R`, with `p/2 < R ≤ p`, has the smallest mean cost among all periodic
words, without any condition on the runs. -/
theorem equal_runs_optimal_of_le_14 (p : Nat) (hp : 2 ≤ p) (hp' : p ≤ 14)
    (c : Nat → A) (dec : ∀ m, m < p → c (m+1) ≤ c m)
    (conv : ∀ m, m+2 ≤ p → 2 * c (m+1) ≤ c m + c (m+2)) :
    ∃ R, p/2 < R ∧ R ≤ p ∧ ∀ (n : Nat) (y : Int → Bool), 1 ≤ n → (∀ t, y (t + n) = y t) →
      (n : A) * cost c (equalRuns R) p (2*R) ≤ ((2*R : Nat) : A) * cost c y p n := by
  have h : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact optimal_of_check 2 2 cert2 check2 hp c dec conv
  · exact optimal_of_check 3 3 cert3 check3 hp c dec conv
  · exact optimal_of_check 4 3 cert4 check4 hp c dec conv
  · exact optimal_of_check 5 4 cert5 check5 hp c dec conv
  · exact optimal_of_check 6 5 cert6 check6 hp c dec conv
  · exact optimal_of_check 7 5 cert7 check7 hp c dec conv
  · exact optimal_of_check 8 6 cert8 check8 hp c dec conv
  · exact optimal_of_check 9 7 cert9 check9 hp c dec conv
  · exact optimal_of_check 10 7 cert10 check10 hp c dec conv
  · exact optimal_of_check 11 8 cert11 check11 hp c dec conv
  · exact optimal_of_check 12 9 cert12 check12 hp c dec conv
  · exact optimal_of_check 13 10 cert13 check13 hp c dec conv
  · exact optimal_of_check 14 10 cert14 check14 hp c dec conv
end C22
