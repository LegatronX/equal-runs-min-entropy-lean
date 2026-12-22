module

public import EqualRuns

/-!
# Equal runs and mean costs: complete proofs

This file contains the proofs of the two theorems stated in `Challenge.lean`. They concern
Conjecture 22 of Blanco-Romero and Almenares Mendoza, arXiv:2612.24304v1. The imported files
`EqualRuns/Cert/P2.lean` to `P14.lean` contain only numerical data, the certificates. Every
property of these data that is used is checked in this file by the Lean kernel (`check2` to
`check14`), and nothing about them is assumed.

Theorem 1, `equal_runs_optimal`, holds for every order `p` and concerns words in which two
consecutive runs have total length at least `p`:

1. `Reading.diffs`: in such a word, the number of disagreements at a position depends only on the
   length of the previous run and on the position in the current run.
2. `best` chooses the length `R`; `gain_local` and `gain_diag` bound the gains along a run, by means
   of a potential.
3. `walk` adds these bounds along the word. Over one period the potentials cancel, so the
   mean cost of the word is at least that of the best equal-run word.

Theorem 2, `equal_runs_optimal_of_le_14`, concerns all periodic words, for the orders 2 to 14:

1. A potential on binary contexts, stored in one natural number, proves a lower bound valid for
   every periodic word.
2. The cone cut out by these inequalities is described by finitely many rays; each cut is certified.
3. `optimal_of_check`: if the Boolean check `allOK` succeeds at an order, equal runs are optimal at
   that order, for every nonincreasing convex cost.
4. `check2` to `check14` evaluate this check on the certificates.
-/

@[expose] public section
open Lean.Grind

/-!
# Words whose consecutive runs are long

Definitions (disagreement counts, cost of a word, equal runs) and proof of Theorem 1.
-/

namespace C22
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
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

theorem diffs_le (y : Int → Bool) (t : Int) (p : Nat) : diffs y t p ≤ p := by
  induction p with
  | zero => simp [diffs]
  | succ p ih => rw [diffs]; split <;> omega

theorem diffs_eq (y : Int → Bool) (t : Int) (a j p : Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ p → (y (t - (i:Int)) ≠ y t ↔ j < i ∧ i ≤ j + a)) :
    diffs y t p = min a (p - j) := by
  induction p with
  | zero => simp [diffs]
  | succ p ih =>
    rw [diffs, ih (fun i h1 h2 => h i h1 (by omega))]
    have := h (p+1) (by omega) (by omega)
    split
    · rename_i hh; have := this.1 hh; omega
    · rename_i hh
      have : ¬ (j < p+1 ∧ p+1 ≤ j+a) := fun q => hh (this.2 q)
      omega

section
variable {A : Type} [Field A] [LE A] [LT A] [Std.IsLinearOrder A] [Std.LawfulOrderLT A]
  [OrderedRing A]

theorem total_congr (f g : Nat → A) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Gains of a run read up to length `x` after a run of length `a`. -/
def gain (e : Nat → A) (p a x : Nat) : A := total (fun j => e (min a (p - j))) x
/-- The potential. -/
def pot (e : Nat → A) (p x : Nat) : A := total (fun j => e (min j (p - j))) x

theorem gain_up (e : Nat → A) (p a : Nat) (mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j) (d : Nat) :
    gain e p a (a+d) + pot e p a ≤ gain e p a a + pot e p (a+d) := by
  induction d with
  | zero => simp only [Nat.add_zero]; grind
  | succ d ih =>
    have h := mono (min a (p-(a+d))) (min (a+d) (p-(a+d))) (by omega) (by omega)
    simp only [gain, pot, ← Nat.add_assoc, total] at ih ⊢
    grind

theorem gain_down (e : Nat → A) (p a : Nat) (mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j) (b d : Nat)
    (h : b + d ≤ a) :
    gain e p a b + pot e p (b+d) ≤ gain e p a (b+d) + pot e p b := by
  induction d with
  | zero => simp only [Nat.add_zero]; grind
  | succ d ih =>
    have ih := ih (by omega)
    have h := mono (min (b+d) (p-(b+d))) (min a (p-(b+d))) (by omega) (by omega)
    simp only [gain, pot, ← Nat.add_assoc, total] at ih ⊢
    grind

theorem gain_local (e : Nat → A) (p a b : Nat) (mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j) :
    gain e p a b + pot e p a ≤ gain e p a a + pot e p b := by
  rcases Nat.le_total a b with h | h
  · have := gain_up e p a mono (b-a)
    rwa [show a + (b-a) = b by omega] at this
  · have := gain_down e p a mono b (a-b) (by omega)
    rwa [show b + (a-b) = a by omega] at this

theorem cast_succ (n : Nat) : ((n+1 : Nat) : A) = (n : A) + 1 := by
  exact Semiring.natCast_succ n

theorem total_le (f : Nat → A) (v : A) (n : Nat) (h : ∀ i, i < n → f i ≤ v) :
    total f n ≤ (n : A) * v := by
  induction n with
  | zero => rw [total, Semiring.natCast_zero]; grind
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    rw [total, cast_succ]; grind

theorem le_total (f : Nat → A) (v : A) (n : Nat) (h : ∀ i, i < n → v ≤ f i) :
    (n : A) * v ≤ total f n := by
  induction n with
  | zero => rw [total, Semiring.natCast_zero]; grind
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    rw [total, cast_succ]; grind

/-- A best candidate among the lengths `l < R ≤ l + d`. -/
theorem best (g : Nat → A) (l d : Nat) :
    ∃ R v, l < R ∧ R ≤ l+d+1 ∧ (R : A) * v = g R ∧
      ∀ R', l < R' → R' ≤ l+d+1 → g R' ≤ (R' : A) * v := by
  have key : ∀ R : Nat, 0 < R → ∃ v : A, (R : A) * v = g R := by
    intro R hR
    have h : (0:A) < (R:A) := OrderedRing.pos_natCast_of_pos R hR
    refine ⟨g R * (R:A)⁻¹, ?_⟩
    have : (R:A) * (R:A)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    grind
  induction d with
  | zero =>
    obtain ⟨v, hv⟩ := key (l+1) (by omega)
    refine ⟨l+1, v, by omega, by omega, hv, fun R' h1 h2 => ?_⟩
    obtain rfl : R' = l+1 := by omega
    grind
  | succ d ih =>
    obtain ⟨R, v, h1, h2, h3, h4⟩ := ih
    obtain ⟨w, hw⟩ := key (l+d+2) (by omega)
    rcases Std.le_total (a := w) (b := v) with h | h
    · refine ⟨R, v, h1, by omega, h3, fun R' a b => ?_⟩
      by_cases hh : R' ≤ l+d+1
      · exact h4 R' a hh
      · obtain rfl : R' = l+d+2 := by omega
        rw [← hw]
        exact OrderedRing.mul_le_mul_of_nonneg_left h OrderedRing.natCast_nonneg
    · refine ⟨l+d+2, w, by omega, by omega, hw, fun R' a b => ?_⟩
      by_cases hh : R' ≤ l+d+1
      · have := h4 R' a hh
        have := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.natCast_nonneg (R := A) (a := R'))
        grind
      · obtain rfl : R' = l+d+2 := by omega
        grind

theorem gain_diag (e : Nat → A) (p : Nat) (v : A) (hp : 1 ≤ p)
    (mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j) (e0 : e 0 = 0)
    (hv : ∀ R, p/2 < R → R ≤ p → gain e p R R ≤ (R : A) * v) (a : Nat) :
    gain e p a a ≤ (a : A) * v := by
  by_cases h1 : a ≤ p/2
  · have hR := hv (p/2+1) (by omega) (by omega)
    have h2 : ((p/2+1 : Nat) : A) * e a ≤ gain e p (p/2+1) (p/2+1) :=
      le_total _ _ _ (fun i hi => mono _ _ (by omega) (by omega))
    have h3 : (0:A) < ((p/2+1 : Nat) : A) := OrderedRing.pos_natCast_of_pos _ (by omega)
    have h4 : e a ≤ v := (Field.IsOrdered.mul_le_mul_iff_of_pos_left h3).1 (Std.le_trans h2 hR)
    exact total_le _ _ _ (fun i hi => Std.le_trans (mono _ _ (by omega) (by omega)) h4)
  · by_cases h2 : a ≤ p
    · exact hv a (by omega) h2
    · have hP := hv p (by omega) (by omega)
      have v0 : 0 ≤ v := by
        have h3 : (0:A) < (p : A) := OrderedRing.pos_natCast_of_pos _ (by omega)
        have h5 : (p:A) * 0 ≤ gain e p p p :=
          le_total _ _ _ (fun i hi => by rw [← e0]; exact mono _ _ (by omega) (by omega))
        exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left h3).1 (Std.le_trans h5 hP)
      have : ∀ d, gain e p (p+d) (p+d) ≤ ((p+d : Nat) : A) * v := by
        intro d
        have h6 : ∀ x, gain e p (p+d) (p+x) ≤ ((p+x : Nat) : A) * v := by
          intro x
          induction x with
          | zero =>
            have : gain e p (p+d) p = gain e p p p :=
              total_congr _ _ _ (fun i hi => by
                have : min (p+d) (p-i) = min p (p-i) := by omega
                rw [this])
            simp only [Nat.add_zero, this]; exact hP
          | succ x ih =>
            have : min (p+d) (p-(p+x)) = 0 := by omega
            simp only [gain, ← Nat.add_assoc, total, this, e0, cast_succ] at ih ⊢
            grind
        exact h6 d
      have := this (a-p)
      rwa [show p + (a-p) = a by omega] at this

theorem exists_least (P : Nat → Prop) (k : Nat) (h : P k) :
    ∃ m, m ≤ k ∧ P m ∧ ∀ i, i < m → ¬ P i := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hh : ∃ i, i < k ∧ P i
    · obtain ⟨i, h1, h2⟩ := hh
      obtain ⟨m, a, b, c⟩ := ih i h1 h2
      exact ⟨m, by omega, b, c⟩
    · exact ⟨k, Nat.le_refl _, h, fun i hi hp => hh ⟨i, hi, hp⟩⟩

theorem constant (y : Int → Bool) (l : Int) (d : Nat)
    (h : ∀ u, l < u → u ≤ l + d → ¬ RunStart y u) : y (l + d) = y l := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (fun u a b => h u a (by omega))
    have h2 := h (l + ((d+1:Nat):Int)) (by omega) (by omega)
    rw [RunStart, show l + ((d+1:Nat):Int) - 1 = l + d by omega] at h2
    rw [← h1]
    exact (Decidable.not_not.1 h2).symm

theorem constant' (y : Int → Bool) (l u : Int) (hu : l ≤ u)
    (h : ∀ z, l < z → z ≤ u → ¬ RunStart y z) : y u = y l := by
  have := constant y l (u-l).toNat (fun z a b => h z a (by omega))
  rwa [show l + ((u-l).toNat : Int) = u by omega] at this

/-- The current run starts at `s`, has been read up to `s + x`, and follows a run of length `a`. -/
structure Reading (y : Int → Bool) (s : Int) (a x : Nat) : Prop where
  start : RunStart y s
  pos : 1 ≤ a
  prev : RunStart y (s - a)
  before : ∀ u, s - a < u → u < s → ¬ RunStart y u
  inside : ∀ u, s < u → u ≤ s + x → ¬ RunStart y u

theorem Reading.diffs {y : Int → Bool} {s : Int} {a x p : Nat} (r : Reading y s a x)
    (runs : ∀ s m u, RunStart y s → RunStart y m → RunStart y u → s < m → m < u →
      (p : Int) ≤ u - s) :
    diffs y (s + x) p = min a (p - x) := by
  have hp := r.pos
  apply diffs_eq
  intro i h1 h2
  have ht : y (s + x) = y s := constant' y s _ (by omega) r.inside
  have hs := r.start
  have hq := r.prev
  have hb : y (s-1) = y (s-a) :=
    constant' y _ _ (by omega) (fun z a b => r.before z a (by omega))
  rw [ht]
  rcases Nat.lt_or_ge x i with h | h
  · rcases Nat.lt_or_ge (x+a) i with h' | h'
    · have hc : y (s-a-1) = y (s+x-i) := constant' y _ _ (by omega) (fun z k1 k2 hz => by
        have := runs z (s-a) s hz r.prev r.start (by omega) (by omega)
        omega)
      rw [← hc]
      simp only [RunStart] at hs hq
      rw [hb] at hs
      constructor
      · intro h3
        exfalso
        revert hs hq h3
        cases y (s-a-1) <;> cases y (s-a) <;> cases y s <;> simp
      · omega
    · have hc : y (s+x-i) = y (s-a) :=
        constant' y _ _ (by omega) (fun z k1 k2 => r.before z k1 (by omega))
      rw [hc, ← hb]
      exact ⟨fun _ => ⟨h, h'⟩, fun _ => hs⟩
  · have hc : y (s+x-i) = y s :=
      constant' y _ _ (by omega) (fun z k1 k2 => r.inside z k1 (by omega))
    rw [hc]
    constructor
    · intro h; exact absurd rfl h
    · omega

theorem walk (y : Int → Bool) (e : Nat → A) (p : Nat) (v : A)
    (mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j)
    (diag : ∀ a, gain e p a a ≤ (a : A) * v)
    (runs : ∀ s m u, RunStart y s → RunStart y m → RunStart y u → s < m → m < u →
      (p : Int) ≤ u - s)
    (s0 : Int) (a0 : Nat) (r0 : Reading y s0 a0 0) (k : Nat) :
    ∃ (s : Int) (a x K : Nat), s + x = s0 + k ∧ (s - a) - (s0 - a0) = K ∧ Reading y s a x ∧
      total (fun i => e (C22.diffs y (s0 + (i:Int)) p)) k + pot e p a0
        ≤ (K : A) * v + pot e p a + gain e p a x := by
  induction k with
  | zero =>
    refine ⟨s0, a0, 0, 0, by simp, by simp, r0, ?_⟩
    rw [total, gain, total, Semiring.natCast_zero]; grind
  | succ k ih =>
    obtain ⟨s, a, x, K, h1, h2, r, h3⟩ := ih
    have hd := r.diffs runs
    rw [h1] at hd
    have h4 : total (fun i => e (C22.diffs y (s0 + (i:Int)) p)) (k+1) + pot e p a0
        ≤ (K : A) * v + pot e p a + gain e p a (x+1) := by
      simp only [gain, total, hd] at h3 ⊢
      grind
    by_cases hs : RunStart y (s + ((x+1 : Nat) : Int))
    · refine ⟨s + ((x+1 : Nat) : Int), x+1, 0, K+a, by omega, by omega,
        ⟨hs, by omega, ?_, ?_, fun u _ _ => by omega⟩, ?_⟩
      · rw [show s + ((x+1 : Nat) : Int) - ((x+1 : Nat) : Int) = s by omega]; exact r.start
      · exact fun u a b => r.inside u (by omega) (by omega)
      · have h5 := gain_local e p a (x+1) mono
        have h6 := diag a
        have h7 : gain e p (x+1) 0 = 0 := rfl
        rw [h7, Semiring.natCast_add]
        grind
    · refine ⟨s, a, x+1, K, by omega, h2, ⟨r.start, r.pos, r.prev, r.before, ?_⟩, h4⟩
      intro u a b
      by_cases hu : u = s + ((x+1 : Nat) : Int)
      · rw [hu]; exact hs
      · exact r.inside u a (by omega)

theorem periodic_total (f : Int → A) (n : Nat) (per : ∀ t, f (t + n) = f t) (d : Nat) :
    total (fun i => f ((d:Int) + (i:Int))) n = total (fun i => f (i:Int)) n := by
  have shift : ∀ (g : Int → A) (m : Nat),
      total (fun i => g (1 + (i:Int))) m + g 0 = total (fun i => g (i:Int)) m + g m := by
    intro g m
    induction m with
    | zero => simp [total]
    | succ m ih =>
      simp only [total]
      rw [show (((m+1 : Nat)) : Int) = 1 + (m:Int) by omega]
      grind
  induction d with
  | zero => simp
  | succ d ih =>
    have h := shift (fun t => f ((d:Int) + t)) n
    have h' := per d
    simp only [Int.add_zero] at h
    rw [h', ih] at h
    have : total (fun i => f (((d+1:Nat):Int) + (i:Int))) n
        = total (fun i => f ((d:Int) + (1 + (i:Int)))) n :=
      total_congr _ _ _ (fun i _ => by congr 1; omega)
    rw [this]; grind

theorem total_sub (c : Nat → A) (a : A) (f : Nat → Nat) (n : Nat) :
    total (fun i => a - c (f i)) n = (n : A) * a - total (fun i => c (f i)) n := by
  induction n with
  | zero => simp only [total, Semiring.natCast_zero]; grind
  | succ n ih => simp only [total, ih, cast_succ]; grind

theorem equalRuns_eval (R : Nat) (z : Int) (h1 : -(2*(R:Int)) ≤ z) (h2 : z < 2*R) :
    equalRuns R z = (decide (0 ≤ z ∧ z < R) || decide (z < -(R:Int))) := by
  unfold equalRuns
  by_cases h : 0 ≤ z
  · rw [Int.emod_eq_of_lt h h2]
    have : ¬ z < -(R:Int) := by omega
    simp [h, this]
  · have : z % (2*(R:Int)) = z + 2*R := by
      rw [← Int.add_emod_right z, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]
    have h' : ¬ (0 ≤ z ∧ z < (R:Int)) := by omega
    simp only [h', decide_false, Bool.false_or]
    congr 1
    exact propext ⟨fun _ => by omega, fun _ => by omega⟩

theorem equalRuns_diffs (p R j : Nat) (h1 : p/2 < R) (_h2 : R ≤ p) (hj : j < R) (b : Bool) :
    diffs (equalRuns R) ((if b then (R:Int) else 0) + j) p = min R (p - j) := by
  apply diffs_eq
  intro i h3 h4
  rw [equalRuns_eval R _ (by split <;> omega) (by split <;> omega),
    equalRuns_eval R _ (by split <;> omega) (by split <;> omega)]
  rw [ne_eq, Bool.eq_iff_iff]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true,
    decide_eq_true_eq] <;> omega

theorem total_add (f : Nat → A) (m n : Nat) :
    total f (m+n) = total f m + total (fun i => f (m+i)) n := by
  induction n with
  | zero => simp only [Nat.add_zero, total]; grind
  | succ n ih => rw [← Nat.add_assoc, total, ih, total]; grind

theorem equalRuns_cost (c : Nat → A) (p R : Nat) (h1 : p/2 < R) (h2 : R ≤ p) :
    cost c (equalRuns R) p (2*R)
      = ((2*R : Nat) : A) * c 0 - 2 * gain (fun m => c 0 - c m) p R R := by
  have h : ∀ b : Bool, total (fun i => c (diffs (equalRuns R)
      ((if b then (R:Int) else 0) + (i:Int)) p)) R = (R : A) * c 0 - gain (fun m => c 0 - c m) p R R := by
    intro b
    rw [gain, total_sub]
    rw [total_congr _ (fun j => c (min R (p-j))) R
      (fun i hi => by simp only [equalRuns_diffs p R i h1 h2 hi b])]
    grind
  have ha := h false
  have hb := h true
  simp only [Bool.false_eq_true, ite_false, ite_true, Int.zero_add] at ha hb
  rw [cost, Nat.two_mul, total_add, ha]
  rw [total_congr _ (fun i => c (diffs (equalRuns R) ((R:Int) + (i:Int)) p)) R
    (fun i _ => by simp only [Int.natCast_add]), hb, Semiring.natCast_add]
  grind

/-- **Theorem 1.** For a nonincreasing cost, some word made of two equal alternating runs of length
`R`, with `p/2 < R ≤ p`, has the smallest mean cost among all nonconstant periodic words in which
any two consecutive runs have total length at least `p`. -/
theorem equal_runs_optimal (p : Nat) (hp : 1 ≤ p)
    (c : Nat → A) (dec : ∀ m, m < p → c (m+1) ≤ c m) :
    ∃ R, p/2 < R ∧ R ≤ p ∧ ∀ (n : Nat) (y : Int → Bool), 1 ≤ n → (∀ t, y (t + n) = y t) →
      (∃ t, y t ≠ y 0) →
      (∀ s m u, RunStart y s → RunStart y m → RunStart y u → s < m → m < u → (p : Int) ≤ u - s) →
      (n : A) * cost c (equalRuns R) p (2*R) ≤ ((2*R : Nat) : A) * cost c y p n := by
  let e : Nat → A := fun m => c 0 - c m
  have mono' : ∀ i d, i + d ≤ p → c (i+d) ≤ c i := by
    intro i d
    induction d with
    | zero => intro _; exact Std.le_refl _
    | succ d ih => intro h; exact Std.le_trans (dec (i+d) (by omega)) (ih (by omega))
  have mono : ∀ i j, i ≤ j → j ≤ p → e i ≤ e j := by
    intro i j h1 h2
    have := mono' i (j-i) (by omega)
    rw [show i + (j-i) = j by omega] at this
    simp only [e]; grind
  obtain ⟨R, v, hR1, hR2, hR3, hR4⟩ := best (fun R => gain e p R R) (p/2) (p - p/2 - 1)
  have diag := gain_diag e p v hp mono (by simp only [e]; grind)
    (fun R h1 h2 => hR4 R h1 (by omega))
  refine ⟨R, hR1, by omega, fun n y hn per nonconst runs => ?_⟩
  -- a run start
  have perR : ∀ t, RunStart y (t + n) ↔ RunStart y t := by
    intro t
    rw [RunStart, RunStart, per, show t + (n:Int) - 1 = (t-1) + n by omega, per]
  have ex : ∃ s, RunStart y s := by
    obtain ⟨t, ht⟩ := nonconst
    refine Classical.byContradiction (fun hno => ht ?_)
    rcases Int.le_total 0 t with h | h
    · exact constant' y 0 t h (fun z _ _ hz => hno ⟨z, hz⟩)
    · exact (constant' y t 0 h (fun z _ _ hz => hno ⟨z, hz⟩)).symm
  obtain ⟨s1, hs1⟩ := ex
  have perN : ∀ (k : Nat) t, RunStart y (t + (n:Int) * k) ↔ RunStart y t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [show t + (n:Int) * ((k+1:Nat):Int) = (t + (n:Int)*k) + n by
        rw [Int.natCast_succ, Int.mul_add]; omega, perR, ih]
  obtain ⟨d, hd⟩ : ∃ d : Nat, RunStart y (d : Int) := by
    have h := (perN s1.natAbs s1).2 hs1
    have h2 : (s1.natAbs : Int) ≤ (n:Int) * (s1.natAbs : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ n by omega)
        (show (0:Int) ≤ (s1.natAbs:Int) by omega)
      omega
    refine ⟨(s1 + (n:Int) * (s1.natAbs:Int)).toNat, ?_⟩
    rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨a0, _, ⟨ha1, ha2⟩, ha3⟩ := exists_least (fun a => 1 ≤ a ∧ RunStart y ((d:Int) - a)) n
    ⟨hn, by rw [← perR]; simpa using hd⟩
  have r0 : Reading y d a0 0 := ⟨hd, ha1, ha2, by
    intro u h1 h2 h3
    refine ha3 ((d:Int) - u).toNat (by omega) ⟨by omega, ?_⟩
    rwa [show (d:Int) - (((d:Int) - u).toNat : Int) = u by omega], fun u _ _ => by omega⟩
  obtain ⟨s, a, x, K, h1, h2, r, h3⟩ := walk y e p v mono diag runs d a0 r0 n
  have hend : RunStart y ((d:Int) + n) := (perR d).2 hd
  have hx : x = 0 := by
    refine Classical.byContradiction (fun hx => r.inside (s+x) (by omega) (by omega) ?_)
    rw [h1]; exact hend
  subst hx
  obtain rfl : s = (d:Int) + n := by omega
  have ha : a = a0 := by
    rcases Nat.lt_trichotomy a a0 with h | h | h
    · exfalso
      refine r0.before ((d:Int) - a) (by omega) (by have := r.pos; omega) ?_
      rw [← perR, show (d:Int) - a + n = (d:Int) + n - a by omega]; exact r.prev
    · exact h
    · exfalso
      refine r.before ((d:Int) + n - a0) (by omega) (by omega) ?_
      rw [show (d:Int) + n - a0 = ((d:Int) - a0) + n by omega, perR]; exact ha2
  subst ha
  obtain rfl : K = n := by omega
  have perD : ∀ (q : Nat) t, diffs y (t + (K:Int)) q = diffs y t q := by
    intro q t
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [diffs, diffs, ih, per,
        show t + (K:Int) - ((q+1:Nat):Int) = (t - ((q+1:Nat):Int)) + K by omega, per]
  rw [periodic_total (fun t => e (diffs y t p)) K (fun t => by simp only [perD])] at h3
  have h4 : gain e p a 0 = 0 := rfl
  have h5 : total (fun i : Nat => e (diffs y (i:Int) p)) K = (K:A) * c 0 - cost c y p K :=
    total_sub c (c 0) (fun i => diffs y (i:Int) p) K
  rw [h4, h5] at h3
  rw [equalRuns_cost c p R hR1 (by omega), show gain (fun m => c 0 - c m) p R R = (R:A) * v from hR3.symm]
  have h6 : (K:A) * c 0 - cost c y p K ≤ (K:A) * v := by grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left h6
    (OrderedRing.natCast_nonneg (R := A) (a := 2*R))
  have h8 : ((2*R : Nat) : A) = 2 * (R:A) := by rw [Nat.two_mul, Semiring.natCast_add]; grind
  rw [h8] at h7 ⊢
  grind
end
end C22

/-!
# Contexts and packed potentials

A potential on the binary contexts of length `p`, stored in one natural number, proves a lower
bound on the mean of a function of the disagreement count, for every periodic word.
-/

namespace C22
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
attribute [local instance] Semiring.natCast Ring.intCast

/-! ### Contexts and potentials -/

/-- Field number `s` of width `w` in the packed number `W`. -/
def lab (W w s : Nat) : Nat := (W >>> (w*s)) % 2^w

/-- `F u q` for all numbers `u` obtained by appending `d` bits, `q` counting the ones. -/
def all (F : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, u, q => F u q
  | d+1, u, q => all F d (2*u) q && all F d (2*u+1) (q+1)

/-- Both transitions out of the context `s`, whose low bits are `u` and which has `q` ones. -/
def edge (p A G w W : Nat) (u q s : Nat) : Bool :=
  Nat.ble (lab W w (2*u) + A) (lab W w s + lab G 16 q) &&
  Nat.ble (lab W w (2^(p-1)-1-2*u) + A) (lab W w s + lab G 16 (p-q))

/-- The packed potential `W` satisfies every edge inequality of order `p`. -/
def potOK (p A G w W : Nat) : Bool :=
  all (fun u q => edge p A G w W u q u && edge p A G w W u (q+1) (u+2^(p-2))) (p-2) 0 0

def code (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => code g d + if g d then 2^d else 0

def ones (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => ones g d + if g d then 1 else 0

theorem all_spec (F : Nat → Nat → Bool) (g : Nat → Bool) (d u q : Nat) (h : all F d u q = true) :
    F (u * 2^d + code g d) (q + ones g d) = true := by
  induction d generalizing u q with
  | zero => simpa [all, code, ones] using h
  | succ d ih =>
    rw [all, Bool.and_eq_true] at h
    cases hg : g d
    · have := ih _ _ h.1
      rw [show 2*u*2^d = u*2^(d+1) by rw [Nat.pow_succ, Nat.mul_comm 2 u, Nat.mul_assoc, Nat.mul_comm 2]] at this
      simpa [code, ones, hg] using this
    · have := ih _ _ h.2
      rw [show (2*u+1)*2^d + code g d = u*2^(d+1) + (code g d + 2^d) by
        rw [Nat.pow_succ, Nat.add_mul, Nat.mul_comm 2 u, Nat.mul_assoc, Nat.mul_comm 2]; omega,
        show q+1+ones g d = q + (ones g d + 1) by omega] at this
      simpa [code, ones, hg] using this

theorem code_succ (g : Nat → Bool) (d : Nat) :
    code g (d+1) = 2 * code (fun i => g (i+1)) d + if g 0 then 1 else 0 := by
  induction d with
  | zero => simp [code]
  | succ d ih =>
    rw [code, ih, code, Nat.pow_succ]
    split <;> split <;> omega

theorem code_not (g : Nat → Bool) (d : Nat) : code g d + code (fun i => !g i) d + 1 = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [code, code, Nat.pow_succ]
    cases g d <;> simp <;> omega

/-- Older bits compared with the last one. -/
def ctx (y : Int → Bool) (t : Int) (i : Nat) : Bool := y (t - 1 - ((i+1:Nat):Int)) != y (t - 1)

theorem ones_le (g : Nat → Bool) (d : Nat) : ones g d ≤ d := by
  induction d with
  | zero => simp [ones]
  | succ d ih => rw [ones]; split <;> omega

theorem diffs_ctx (y : Int → Bool) (t : Int) (d : Nat) :
    diffs y t (d+1) = if y (t-1) = y t then ones (ctx y t) d else d + 1 - ones (ctx y t) d := by
  induction d with
  | zero => by_cases h : y (t-1) = y t <;> simp [diffs, ones, h]
  | succ d ih =>
    have := ones_le (ctx y t) d
    rw [diffs, ih, ones, ctx, show t - 1 - ((d+1:Nat):Int) = t - ((d+1+1:Nat):Int) by omega]
    cases y (t-1) <;> cases y t <;> cases y (t - ((d+1+1:Nat):Int)) <;> simp <;> omega

theorem ctx_next (y : Int → Bool) (t : Int) (d : Nat) :
    code (ctx y (t+1)) (d+1) =
      if y (t-1) = y t then 2 * code (ctx y t) d else 2^(d+1) - 1 - 2 * code (ctx y t) d := by
  have e0 : ctx y (t+1) 0 = (y (t-1) != y t) := by
    rw [ctx, show t + 1 - 1 - ((0+1:Nat):Int) = t - 1 by omega, show t+1-1 = t by omega]
  have e : ∀ i, ctx y (t+1) (i+1) = (ctx y t i != (y (t-1) != y t)) := by
    intro i
    rw [ctx, ctx, show t + 1 - 1 - ((i+1+1:Nat):Int) = t - 1 - ((i+1:Nat):Int) by omega,
      show t+1-1 = t by omega]
    cases y (t-1) <;> cases y t <;> cases y (t - 1 - ((i+1:Nat):Int)) <;> rfl
  rw [code_succ, e0]
  by_cases h : y (t-1) = y t
  · have : (fun i => ctx y (t+1) (i+1)) = ctx y t := by
      funext i; rw [e, h]; simp
    rw [this]; simp [h]
  · have h' : (y (t-1) != y t) = true := by simpa using h
    have : (fun i => ctx y (t+1) (i+1)) = fun i => !ctx y t i := by
      funext i; rw [e, h']; simp
    rw [this, h']
    have := code_not (ctx y t) d
    rw [ite_eq_right h, Nat.pow_succ]; simp; omega

theorem edge_word (p A G w W : Nat) (hp : 2 ≤ p) (h : potOK p A G w W = true)
    (y : Int → Bool) (t : Int) :
    lab W w (code (ctx y (t+1)) (p-1)) + A
      ≤ lab W w (code (ctx y t) (p-1)) + lab G 16 (diffs y t p) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d+2 := ⟨p-2, by omega⟩
  have := all_spec _ (ctx y t) _ _ _ h
  simp only [edge, Bool.and_eq_true, Nat.ble_eq, Nat.add_sub_cancel, Nat.zero_mul, Nat.zero_add,
    show d+2-1 = d+1 by omega] at this ⊢
  rw [ctx_next, diffs_ctx, code, ones]
  cases hg : ctx y t d
  · have := this.1
    by_cases hy : y (t-1) = y t
    · simpa [hy] using this.1
    · simpa [hy] using this.2
  · have := this.2
    by_cases hy : y (t-1) = y t
    · simpa [hy] using this.1
    · simpa [hy] using this.2

theorem ctx_period (y : Int → Bool) (n : Nat) (per : ∀ t, y (t + n) = y t) (t : Int) :
    ctx y (t+n) = ctx y t := by
  funext i
  rw [ctx, ctx, show t + n - 1 - ((i+1:Nat):Int) = (t - 1 - ((i+1:Nat):Int)) + n by omega, per,
    show t + n - 1 = (t-1) + n by omega, per]

/-- The inequality on the mean certified by a potential. -/
theorem mean_bound (p A G w W n : Nat) (hp : 2 ≤ p) (h : potOK p A G w W = true)
    (y : Int → Bool) (per : ∀ t, y (t + n) = y t) :
    n * A ≤ total (fun t => lab G 16 (diffs y (t:Int) p)) n := by
  have key : ∀ k : Nat, lab W w (code (ctx y (k:Int)) (p-1)) + k * A
      ≤ lab W w (code (ctx y 0) (p-1)) + total (fun t => lab G 16 (diffs y (t:Int) p)) k := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have := edge_word p A G w W hp h y k
      rw [total, Nat.add_mul, Nat.one_mul, show ((k+1:Nat):Int) = (k:Int)+1 by omega]
      omega
  have := key n
  rw [show (n:Int) = 0 + n by omega, ctx_period y n per] at this
  omega
end C22

/-!
# Cones given by inequalities and by rays

The rays of a cone cut out by integer inequalities are computed outside Lean. Here each cut is
checked: every ray that is dropped is replaced by certified combinations of the listed rays.
-/

namespace C22
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
attribute [local instance] Semiring.natCast Ring.intCast

theorem getD_get {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, h]

/-! ### Certified descriptions of a cone by its rays -/

/-- `P k` for all `k < n`. -/
def allLt (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allLt P n && P n

theorem allLt_spec {P : Nat → Bool} {n : Nat} (h : allLt P n = true) : ∀ k, k < n → P k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [allLt, Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n
    · rw [e]; exact h.2
    · exact ih h.1 k (by omega)

/-- Scalar product of two integer vectors, first `d` coordinates. -/
def ipair (d : Nat) (l r : List Int) : Int := total (fun k => l.getD k 0 * r.getD k 0) d

/-- `m • x` is the combination of `S` with the natural coefficients `cs`. -/
def coneOK (d : Nat) (S : List (List Int)) (x : Nat → Int) (m : Nat) (cs : List Nat) : Bool :=
  Nat.blt 0 m && allLt (fun k => decide ((m : Int) * x k =
    total (fun i => ((cs.getD i 0 : Nat) : Int) * (S.getD i []).getD k 0) S.length)) d

def stepOK (d : Nat) (S : List (List Int)) (st : Step) : Bool :=
  (S.all fun r => decide (ipair d st.row r < 0) || st.rays.contains r) &&
  (S.all fun r => S.all fun s =>
    !(decide (0 < ipair d st.row r) && decide (ipair d st.row s < 0)) ||
      st.certs.any fun c => coneOK d st.rays
        (fun k => ipair d st.row r * s.getD k 0 - ipair d st.row s * r.getD k 0) c.1 c.2)

def chainOK (d : Nat) (f : List (List Int) → Bool) : List (List Int) → List Step → Bool
  | S, [] => f S
  | S, st :: rest => stepOK d S st && chainOK d f st.rays rest

/-- The coordinate vectors. -/
def axes (d : Nat) : List (List Int) :=
  (List.range d).map fun i => (List.range d).map fun j => if j = i then 1 else 0

section
variable {A : Type} [Field A] [LE A] [LT A] [Std.IsLinearOrder A] [Std.LawfulOrderLT A]
  [OrderedRing A]

theorem total_zero (n : Nat) : total (fun _ => (0:A)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih]; grind

theorem total_plus (f g : Nat → A) (n : Nat) :
    total (fun k => f k + g k) n = total f n + total g n := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

theorem total_mul (a : A) (f : Nat → A) (n : Nat) :
    total (fun k => a * f k) n = a * total f n := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

theorem total_swap (f : Nat → Nat → A) (m n : Nat) :
    total (fun i => total (fun j => f i j) m) n = total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => simp only [total, total_zero]
  | succ n ih => simp only [total, ih, total_plus]

theorem total_nonneg (f : Nat → A) (n : Nat) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ total f n := by
  induction n with
  | zero => simp only [total]; exact Std.le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    rw [total]; grind

theorem total_mono (f g : Nat → A) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    rw [total, total]; grind

theorem total_int (f : Nat → Int) (n : Nat) :
    ((total f n : Int) : A) = total (fun k => ((f k : Int) : A)) n := by
  induction n with
  | zero => exact Ring.intCast_zero
  | succ n ih => rw [total, total, Ring.intCast_add, ih]

theorem total_nat (f : Nat → Nat) (n : Nat) :
    ((total f n : Nat) : A) = total (fun k => ((f k : Nat) : A)) n := by
  induction n with
  | zero => exact Semiring.natCast_zero
  | succ n ih => rw [total, total, Semiring.natCast_add, ih]

/-- Scalar product of a functional with an integer vector. -/
def pair (d : Nat) (φ : Nat → A) (r : List Int) : A :=
  total (fun k => φ k * ((r.getD k 0 : Int) : A)) d

theorem pair_ipair (d : Nat) (l r : List Int) :
    pair (A := A) d (fun k => ((l.getD k 0 : Int) : A)) r = ((ipair d l r : Int) : A) := by
  rw [ipair, total_int, pair]
  exact total_congr _ _ _ (fun k _ => by rw [Ring.intCast_mul])

theorem coneOK_spec {d : Nat} {S : List (List Int)} {x : Nat → Int} {m : Nat} {cs : List Nat}
    (h : coneOK d S x m cs = true) (φ : Nat → A) (hS : ∀ r ∈ S, 0 ≤ pair d φ r) :
    0 ≤ total (fun k => φ k * ((x k : Int) : A)) d := by
  rw [coneOK, Bool.and_eq_true] at h
  have hm : 0 < m := by simpa [Nat.blt_eq] using h.1
  have hk := allLt_spec h.2
  have e : (m : A) * total (fun k => φ k * ((x k : Int) : A)) d
      = total (fun i => ((cs.getD i 0 : Nat) : A) * pair d φ (S.getD i [])) S.length := by
    rw [← total_mul]
    have : ∀ k, k < d → (m : A) * (φ k * ((x k : Int) : A))
        = total (fun i => ((cs.getD i 0 : Nat) : A) * (φ k * (((S.getD i []).getD k 0 : Int) : A)))
            S.length := by
      intro k hkd
      have h1 := _root_.of_decide_eq_true (hk k hkd)
      have h2 : (((m : Int) * x k : Int) : A) = _ := congrArg (fun z : Int => (z : A)) h1
      rw [Ring.intCast_mul, total_int, Ring.intCast_natCast] at h2
      rw [show (m : A) * (φ k * ((x k : Int) : A)) = φ k * ((m : A) * ((x k : Int) : A)) by grind,
        h2, ← total_mul]
      refine total_congr _ _ _ (fun i _ => ?_)
      rw [Ring.intCast_mul, Ring.intCast_natCast]; grind
    rw [total_congr _ _ _ this, total_swap]
    refine total_congr _ _ _ (fun i _ => ?_)
    rw [total_mul, pair]
  have p : 0 ≤ (m : A) * total (fun k => φ k * ((x k : Int) : A)) d := by
    rw [e]
    refine total_nonneg _ _ (fun i hi => ?_)
    refine OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (hS _ ?_)
    rw [getD_get _ _ hi]; exact List.getElem_mem hi
  have m0 : (0:A) < (m : A) := OrderedRing.pos_natCast_of_pos m hm
  refine (Field.IsOrdered.mul_le_mul_iff_of_pos_left m0).1 ?_
  rw [show (m:A) * 0 = 0 by grind]; exact p

/-- `X` is nonnegative against every functional that is nonnegative on the rays `S`. -/
def Dual (d : Nat) (X : Nat → A) (S : List (List Int)) : Prop :=
  ∀ φ : Nat → A, (∀ r ∈ S, 0 ≤ pair d φ r) → 0 ≤ total (fun k => φ k * X k) d

theorem dual_axes (d : Nat) (X : Nat → A) (hX : ∀ k, k < d → 0 ≤ X k) : Dual d X (axes d) := by
  intro φ h
  refine total_nonneg _ _ (fun i hi => OrderedRing.mul_nonneg ?_ (hX i hi))
  have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have e : ∀ n, n ≤ d → total (fun k => φ k *
      (((((List.range d).map fun j => if j = i then (1:Int) else 0).getD k 0 : Int)) : A)) n
      = if i < n then φ i else 0 := by
    intro n hn
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, ih (by omega), getD_get _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rcases Nat.lt_trichotomy i n with q | q | q
      · rw [ite_eq_left q, ite_eq_right (by omega), ite_eq_left (by omega), Ring.intCast_zero]; grind
      · subst q
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Ring.intCast_one]; grind
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Ring.intCast_zero]; grind
  rw [pair, e d (Nat.le_refl d), ite_eq_left hi] at this
  exact this

/-- The largest slope at which a functional can be tilted. -/
theorem tilt (S : List (List Int)) (a b : List Int → A) :
    ∃ μ : A, 0 ≤ μ ∧ (∀ s ∈ S, b s < 0 → μ * b s ≤ a s) ∧
      (μ = 0 ∨ ∃ s ∈ S, b s < 0 ∧ a s = μ * b s) := by
  induction S with
  | nil => exact ⟨0, Std.le_refl _, by simp, Or.inl rfl⟩
  | cons s S ih =>
    obtain ⟨μ, h0, h1, h2⟩ := ih
    by_cases hb : b s < 0 ∧ a s < μ * b s
    · obtain ⟨hb, hc⟩ := hb
      have hq : (a s * (b s)⁻¹) * b s = a s := by
        have : b s * (b s)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
        grind
      have hle : μ ≤ a s * (b s)⁻¹ := by
        refine Classical.byContradiction (fun hn => ?_)
        have hn : a s * (b s)⁻¹ < μ := by grind
        have := OrderedRing.mul_lt_mul_of_neg_right hn hb
        grind
      refine ⟨a s * (b s)⁻¹, Std.le_trans h0 hle, ?_, Or.inr ⟨s, by simp, hb, hq.symm⟩⟩
      intro t ht hbt
      rcases List.mem_cons.1 ht with rfl | ht
      · rw [hq]; exact Std.le_refl _
      · refine Std.le_trans ?_ (h1 t ht hbt)
        exact OrderedRing.mul_le_mul_of_nonpos_right hle (by grind)
    · refine ⟨μ, h0, ?_, ?_⟩
      · intro t ht hbt
        rcases List.mem_cons.1 ht with rfl | ht
        · grind
        · exact h1 t ht hbt
      · rcases h2 with h2 | ⟨t, ht, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h2⟩

theorem dual_step (d : Nat) (X : Nat → A) (S : List (List Int)) (st : Step)
    (h : stepOK d S st = true) (hS : Dual d X S)
    (hl : 0 ≤ total (fun k => ((st.row.getD k 0 : Int) : A) * X k) d) : Dual d X st.rays := by
  intro φ hφ
  rw [stepOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨keep, comb⟩ := h
  let L : List Int → A := fun r => ((ipair d st.row r : Int) : A)
  have hkeep : ∀ r ∈ S, 0 ≤ ipair d st.row r → 0 ≤ pair d φ r := by
    intro r hr h0
    have := keep r hr
    rw [Bool.or_eq_true] at this
    rcases this with h | h
    · have := _root_.of_decide_eq_true h; omega
    · exact hφ r (by simpa using h)
  have hcomb : ∀ r ∈ S, ∀ s ∈ S, 0 < ipair d st.row r → ipair d st.row s < 0 →
      0 ≤ L r * pair d φ s - L s * pair d φ r := by
    intro r hr s hs h1 h2
    have := List.all_eq_true.1 (comb r hr) s hs
    simp only [h1, h2, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at this
    obtain ⟨c, _, hc⟩ := this
    have := coneOK_spec hc φ hφ
    have e : total (fun k => φ k * (((ipair d st.row r * s.getD k 0 - ipair d st.row s * r.getD k 0 : Int)) : A)) d
        = L r * pair d φ s + (- L s) * pair d φ r := by
      rw [pair, pair, ← total_mul, ← total_mul, ← total_plus]
      refine total_congr _ _ _ (fun k _ => ?_)
      rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul]; grind
    rw [e] at this
    grind
  obtain ⟨μ, h0, h1, h2⟩ := tilt S (pair d φ) L
  have neg : ∀ r, L r < 0 → ipair d st.row r < 0 := by
    intro r h
    refine Classical.byContradiction (fun hn => ?_)
    have := OrderedRing.nonneg_intCast_of_nonneg (R := A) (ipair d st.row r) (by omega)
    simp only [L] at h
    grind
  have key := hS (fun k => φ k + (-μ) * ((st.row.getD k 0 : Int) : A)) (by
    intro r hr
    have e : pair d (fun k => φ k + (-μ) * ((st.row.getD k 0 : Int) : A)) r
        = pair d φ r + (-μ) * L r := by
      simp only [L]
      rw [← pair_ipair, pair, pair, pair, ← total_mul, ← total_plus]
      exact total_congr _ _ _ (fun k _ => by grind)
    rw [e]
    rcases Int.lt_trichotomy (ipair d st.row r) 0 with q | q | q
    · have : L r < 0 := by
        have := OrderedRing.pos_intCast_of_pos (R := A) (-(ipair d st.row r)) (by omega)
        rw [Ring.intCast_neg] at this
        simp only [L]; grind
      have := h1 r hr this
      grind
    · have := hkeep r hr (by omega)
      have e : L r = 0 := by simp only [L, q]; exact Ring.intCast_zero
      rw [e]; grind
    · have p1 := hkeep r hr (by omega)
      have p2 : 0 < L r := OrderedRing.pos_intCast_of_pos (R := A) _ q
      rcases h2 with h2 | ⟨s, hs, h3, h4⟩
      · rw [h2]; grind
      · have p3 := hcomb r hr s hs q (neg s h3)
        rw [h4] at p3
        have p4 : 0 ≤ (- L s) * (pair d φ r + (-μ) * L r) := by grind
        refine (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < - L s by grind)).1 ?_
        rw [show (- L s) * 0 = 0 by grind]; exact p4)
  have e : total (fun k => (φ k + (-μ) * ((st.row.getD k 0 : Int) : A)) * X k) d
      = total (fun k => φ k * X k) d
        + (-μ) * total (fun k => ((st.row.getD k 0 : Int) : A) * X k) d := by
    rw [← total_mul, ← total_plus]
    exact total_congr _ _ _ (fun k _ => by grind)
  rw [e] at key
  have := OrderedRing.mul_nonneg h0 hl
  grind

theorem dual_chain (d : Nat) (X : Nat → A) (f : List (List Int) → Bool) (steps : List Step)
    (S : List (List Int)) (h : chainOK d f S steps = true) (hS : Dual d X S)
    (hl : ∀ st ∈ steps, 0 ≤ total (fun k => ((st.row.getD k 0 : Int) : A) * X k) d) :
    ∃ T, f T = true ∧ Dual d X T := by
  induction steps generalizing S with
  | nil => exact ⟨S, h, hS⟩
  | cons st rest ih =>
    rw [chainOK, Bool.and_eq_true] at h
    exact ih _ h.2 (dual_step d X S st h.1 hS (hl st (by simp)))
      (fun t ht => hl t (List.mem_cons_of_mem _ ht))
end
end C22

/-!
# From the certificates to the conjecture at a fixed order

`optimal_of_check`: if the Boolean check `allOK p b steps` succeeds, equal runs are optimal at
order `p` for every nonincreasing convex cost.
-/

namespace C22
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
attribute [local instance] Semiring.natCast Ring.intCast

/-! ### From the certificates to the costs -/

/-- The retained thresholds: `p-b+2, ..., b-1` and `p`. -/
def thr (p b j : Nat) : Nat := if j < 2*b-p-2 then p-b+2+j else p

/-- The vector of the word `equalRuns R`: its length and its hinge sums over one run. -/
def ray (p b R : Nat) : List Int :=
  (R : Int) :: (List.range (2*b-p-1)).map fun j =>
    ((total (fun t => thr p b j - min R (p-t)) R : Nat) : Int)

def finOK (p b : Nat) (T : List (List Int)) : Bool :=
  T.all fun r =>
    (decide (r.getD 0 0 = 0) && allLt (fun k => decide (0 ≤ r.getD k 0)) (2*b-p-1+1)) ||
    (decide (0 ≤ r.getD 0 0) && (List.range (b+1)).any fun R => Nat.blt (p/2) R &&
      allLt (fun k => decide ((R:Int) * r.getD k 0 = r.getD 0 0 * (ray p b R).getD k 0)) (2*b-p-1+1))

def rowOK (p b : Nat) (st : Step) : Bool :=
  decide (st.row.getD 0 0 = -(st.A : Int)) &&
  allLt (fun m => decide ((lab st.G 16 m : Int) =
    total (fun j => st.row.getD (j+1) 0 * ((thr p b j - m : Nat) : Int)) (2*b-p-1))) (p+1) &&
  potOK p st.A st.G st.w st.W

/-- The complete check for the order `p`. -/
def allOK (p b : Nat) (steps : List Step) : Bool :=
  Nat.ble (p+2) (2*b) && Nat.ble b p && steps.all (rowOK p b) &&
  chainOK (2*b-p-1+1) (finOK p b) (axes (2*b-p-1+1)) steps

section
variable {A : Type} [Field A] [LE A] [LT A] [Std.IsLinearOrder A] [Std.LawfulOrderLT A]
  [OrderedRing A]

theorem total_front (f : Nat → A) (n : Nat) : total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => rw [total, ih, total]; grind

/-- The cost with coefficients `φ`, at the count `m`. -/
def val (p b : Nat) (φ : Nat → A) (m : Nat) : A :=
  φ 0 + total (fun j => φ (j+1) * ((thr p b j - m : Nat) : A)) (2*b-p-1)

/-- Length and hinge sums of a list of `n` counts. -/
def vec (p b : Nat) (m : Nat → Nat) (n : Nat) : Nat → A
  | 0 => (n : A)
  | j+1 => total (fun t => ((thr p b j - m t : Nat) : A)) n

theorem total_const (a : A) (n : Nat) : total (fun _ => a) n = a * (n : A) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; simp only [total]; grind
  | succ n ih => rw [total, ih, cast_succ]; grind

theorem pair_vec (p b : Nat) (φ : Nat → A) (m : Nat → Nat) (n : Nat) :
    total (fun k => φ k * vec p b m n k) (2*b-p-1+1) = total (fun t => val p b φ (m t)) n := by
  rw [total_front]
  simp only [val, vec, total_plus, total_const, ← total_mul]
  rw [total_swap]

theorem ray_vec (p b R : Nat) (k : Nat) (hk : k < 2*b-p-1+1) :
    (((ray p b R).getD k 0 : Int) : A) = vec p b (fun t => min R (p-t)) R k := by
  cases k with
  | zero => simp only [ray, List.getD_cons_zero, vec, Ring.intCast_natCast]
  | succ j =>
    rw [ray, List.getD_cons_succ, getD_get _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, vec, Ring.intCast_natCast, total_nat]

theorem fin_spec (p b : Nat) (T : List (List Int)) (h : finOK p b T = true) (φ : Nat → A)
    (pos : ∀ j, j < 2*b-p-1 → 0 ≤ φ (j+1))
    (cand : ∀ R, p/2 < R → R ≤ b → 0 ≤ total (fun t => val p b φ (min R (p-t))) R) :
    ∀ r ∈ T, 0 ≤ pair (2*b-p-1+1) φ r := by
  intro r hr
  have h := List.all_eq_true.1 h r hr
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨h0, h1⟩ | ⟨h0, R, hR, h1⟩
  · have h0 := _root_.of_decide_eq_true h0
    have h1 := allLt_spec h1
    rw [pair, total_front, h0, Ring.intCast_zero]
    have : 0 ≤ total (fun k => φ (k+1) * ((r.getD (k+1) 0 : Int) : A)) (2*b-p-1) :=
      total_nonneg _ _ (fun i hi => OrderedRing.mul_nonneg (pos i hi)
        (OrderedRing.nonneg_intCast_of_nonneg _ (_root_.of_decide_eq_true (h1 (i+1) (by omega)))))
    grind
  · have h0 := _root_.of_decide_eq_true h0
    rw [Bool.and_eq_true] at h1
    have hb : p/2 < R := by simpa [Nat.blt_eq] using h1.1
    have hR : R ≤ b := by have := List.mem_range.1 hR; omega
    have h1 := allLt_spec h1.2
    have e : (R:A) * pair (2*b-p-1+1) φ r
        = ((r.getD 0 0 : Int) : A) * total (fun t => val p b φ (min R (p-t))) R := by
      rw [← pair_vec, pair, ← total_mul, ← total_mul]
      refine total_congr _ _ _ (fun k hk => ?_)
      have := congrArg (fun z : Int => (z : A)) (_root_.of_decide_eq_true (h1 k hk))
      simp only [Ring.intCast_mul, Ring.intCast_natCast, ray_vec p b R k hk] at this
      rw [show (R:A) * (φ k * ((r.getD k 0 : Int) : A)) = φ k * ((R:A) * ((r.getD k 0 : Int) : A)) by
        grind, this]
      grind
    have q : 0 ≤ (R:A) * pair (2*b-p-1+1) φ r := by
      rw [e]; exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg _ h0) (cand R hb hR)
    refine (Field.IsOrdered.mul_le_mul_iff_of_pos_left
      (OrderedRing.pos_natCast_of_pos (R := A) R (by omega))).1 ?_
    rw [show (R:A) * 0 = 0 by grind]; exact q

theorem row_spec (p b n : Nat) (st : Step) (h : rowOK p b st = true) (hp : 2 ≤ p)
    (y : Int → Bool) (per : ∀ t, y (t + n) = y t) :
    0 ≤ total (fun k => ((st.row.getD k 0 : Int) : A) *
      vec p b (fun t => diffs y (t:Int) p) n k) (2*b-p-1+1) := by
  rw [rowOK, Bool.and_eq_true, Bool.and_eq_true] at h
  have h0 := _root_.of_decide_eq_true h.1.1
  have h1 := allLt_spec h.1.2
  have h2 := mean_bound p st.A st.G st.w st.W n hp h.2 y per
  have h3 : ((n * st.A : Nat) : A) ≤ _ := OrderedRing.natCast_le_natCast_of_le _ _ h2
  rw [Semiring.natCast_mul, total_nat] at h3
  rw [pair_vec p b (fun k => ((st.row.getD k 0 : Int) : A))]
  have e : ∀ t, t < n → val p b (fun k => ((st.row.getD k 0 : Int) : A)) (diffs y (t:Int) p)
      = -(st.A : A) + ((lab st.G 16 (diffs y (t:Int) p) : Nat) : A) := by
    intro t _
    have := diffs_le y t p
    have := congrArg (fun z : Int => (z : A)) (_root_.of_decide_eq_true (h1 (diffs y t p) (by omega)))
    simp only [Ring.intCast_natCast, total_int, Ring.intCast_mul] at this
    rw [val, h0, Ring.intCast_neg, Ring.intCast_natCast, this]
  rw [total_congr _ _ _ e, total_plus, total_const]
  grind

/-! ### The tangent cost -/

section
variable (c : Nat → A) (p : Nat) (dec : ∀ m, m < p → c (m+1) ≤ c m)
  (conv : ∀ m, m+2 ≤ p → 2 * c (m+1) ≤ c m + c (m+2))

include conv in
theorem slope (i d : Nat) (h : i+d+1 ≤ p) : c (i+d) - c (i+d+1) ≤ c i - c (i+1) := by
  induction d with
  | zero => exact Std.le_refl _
  | succ d ih =>
    have := ih (by omega); have := conv (i+d) (by omega)
    rw [show i+(d+1) = i+d+1 by omega]
    rw [show i+d+1+1 = i+d+2 by omega]
    grind

include conv in
theorem left_line (m d : Nat) (h : m+d+1 ≤ p) :
    c (m+d) + (d : A) * (c (m+d) - c (m+d+1)) ≤ c m := by
  have : ∀ e, e ≤ d → c (m+d) + (e : A) * (c (m+d) - c (m+d+1)) ≤ c (m+d-e) := by
    intro e
    induction e with
    | zero => intro _; rw [Semiring.natCast_zero, Nat.sub_zero]; grind
    | succ e ih =>
      intro he
      have h1 := ih (by omega)
      have h2 := slope c p conv (m+d-(e+1)) (e+1) (by omega)
      rw [show m+d-(e+1)+(e+1) = m+d by omega, show m+d-(e+1)+1 = m+d-e by omega] at h2
      rw [cast_succ]; grind
  have := this d (Nat.le_refl d)
  rwa [show m+d-d = m by omega] at this

include conv in
theorem right_line (a d : Nat) (h : a+1+d ≤ p) :
    c (a+1) - (d : A) * (c a - c (a+1)) ≤ c (a+1+d) := by
  induction d with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := slope c p conv a (d+1) (by omega)
    rw [show a+(d+1) = a+1+d by omega] at h2
    rw [cast_succ, show a+1+(d+1) = a+1+d+1 by omega]; grind

/-- Partial sums of hinges with the second differences of `c` as weights. -/
def bend (a m M : Nat) : A :=
  total (fun j => (c (a+j) - 2 * c (a+j+1) + c (a+j+2)) * ((a+1+j - m : Nat) : A)) M

theorem bend_zero (a m M : Nat) (h : a+M ≤ m) : bend c a m M = 0 := by
  rw [bend, ← total_zero (A := A) M]
  refine total_congr _ _ _ (fun j hj => ?_)
  rw [show a+1+j-m = 0 by omega, Semiring.natCast_zero]; grind

theorem bend_step (a m M x : Nat) (h : m + x = a+M) :
    bend c a m (M+1) = bend c a m M
      + (c (m+x) - 2 * c (m+x+1) + c (m+x+2)) * ((x:A)+1) := by
  rw [bend, total, ← bend, ← h, show a+1+M-m = x+1 by omega, cast_succ]

theorem bend_eq (a M : Nat) (x : Nat) (hx : x ≤ M) :
    bend c a (a+M-x) M = c (a+M-x) - c (a+M) - (x:A) * (c (a+M) - c (a+M+1)) := by
  induction M generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rw [Semiring.natCast_zero, bend, total]; simp only [Nat.add_zero, Nat.sub_zero]; grind
  | succ M ih =>
    cases x with
    | zero => rw [bend_zero c a _ _ (by omega), Semiring.natCast_zero, Nat.sub_zero]; grind
    | succ x =>
      have h := ih x (by omega)
      rw [show a+(M+1)-(x+1) = a+M-x by omega, bend_step c a (a+M-x) M x (by omega), h, cast_succ,
        show a+M-x+x = a+M by omega, show a+(M+1) = a+M+1 by omega]
      grind

include conv in
theorem bend_le (a M m x : Nat) (hm : m + x = a + M) (hp : a+M+1 ≤ p) :
    bend c a m M ≤ c m - c (a+M) - (x:A) * (c (a+M) - c (a+M+1)) := by
  by_cases h : a ≤ m
  · have := bend_eq c a M x (by omega)
    rw [show a+M-x = m by omega] at this
    rw [this]; exact Std.le_refl _
  · obtain ⟨d, hd⟩ : ∃ d, m + d = a := ⟨a-m, by omega⟩
    have key : ∀ N, N ≤ M → bend c a m N
        ≤ c m - c (a+N) - ((d+N : Nat):A) * (c (a+N) - c (a+N+1)) := by
      intro N
      induction N with
      | zero =>
        intro _
        have := left_line c p conv m d (by omega)
        rw [hd] at this
        rw [bend, total]; simp only [Nat.add_zero]; grind
      | succ N ih =>
        intro hN
        have := ih (by omega)
        rw [bend_step c a m N (d+N) (by omega), show m+(d+N) = a+N by omega,
          show d+(N+1) = d+N+1 by omega, cast_succ, show a+(N+1) = a+N+1 by omega]
        rw [show a+N+1+1 = a+N+2 by omega]
        grind
    have := key M (Nat.le_refl M)
    rwa [show d+M = x by omega] at this
end

/-- The functional attached to the cost `c` and the level `τ`. -/
def func (c : Nat → A) (p b : Nat) (τ : A) : Nat → A
  | 0 => c b - ((p-b : Nat) : A) * (c (b-1) - c b) - τ
  | j+1 => if j < 2*b-p-2 then
      c (p-b+1+j) - 2 * c (p-b+1+j+1) + c (p-b+1+j+2) else c (b-1) - c b

theorem val_func (c : Nat → A) (p b : Nat) (τ : A) (h1 : p+2 ≤ 2*b) (_h2 : b ≤ p) (m : Nat) :
    val p b (func c p b τ) m = c b - ((p-b : Nat) : A) * (c (b-1) - c b) - τ
      + bend c (p-b+1) m (2*b-p-2) + (c (b-1) - c b) * ((p-m : Nat) : A) := by
  rw [val, show 2*b-p-1 = 2*b-p-2+1 by omega, total]
  have : total (fun j => func c p b τ (j+1) * ((thr p b j - m : Nat) : A)) (2*b-p-2)
      = bend c (p-b+1) m (2*b-p-2) := by
    refine total_congr _ _ _ (fun j hj => ?_)
    rw [func, thr, ite_eq_left hj, ite_eq_left hj, show p-b+2+j = p-b+1+1+j by omega]
  rw [this, func, func, thr, ite_eq_right (by omega), ite_eq_right (by omega)]
  grind

theorem val_le (c : Nat → A) (p b : Nat) (τ : A) (h1 : p+2 ≤ 2*b) (h2 : b ≤ p)
    (conv : ∀ m, m+2 ≤ p → 2 * c (m+1) ≤ c m + c (m+2)) (m : Nat) (hm : m ≤ p) :
    val p b (func c p b τ) m ≤ c m - τ := by
  rw [val_func c p b τ h1 h2]
  by_cases h : m ≤ b-1
  · have := bend_le c p conv (p-b+1) (2*b-p-2) m (b-1-m) (by omega) (by omega)
    rw [show p-b+1+(2*b-p-2) = b-1 by omega, show b-1+1 = b by omega] at this
    rw [show p-m = (p-b) + (b-1-m) + 1 by omega, cast_succ, Semiring.natCast_add]
    grind
  · have := right_line c p conv (b-1) (m-b) (by omega)
    rw [show b-1+1 = b by omega, show b+(m-b) = m by omega] at this
    rw [bend_zero c _ _ _ (by omega), show p-b = (p-m)+(m-b) by omega, Semiring.natCast_add]
    grind

theorem val_eq (c : Nat → A) (p b : Nat) (τ : A) (h1 : p+2 ≤ 2*b) (h2 : b ≤ p)
    (m : Nat) (hm : p-b+1 ≤ m) (hb : m ≤ b) :
    val p b (func c p b τ) m = c m - τ := by
  rw [val_func c p b τ h1 h2]
  by_cases h : m ≤ b-1
  · have := bend_eq c (p-b+1) (2*b-p-2) (b-1-m) (by omega)
    rw [show p-b+1+(2*b-p-2) = b-1 by omega, show b-1+1 = b by omega,
      show b-1-(b-1-m) = m by omega] at this
    rw [this, show p-m = (p-b) + (b-1-m) + 1 by omega, cast_succ, Semiring.natCast_add]
    grind
  · obtain rfl : m = b := by omega
    rw [bend_zero c _ _ _ (by omega)]
    grind

/-- A successful check proves the conjecture for the order `p` and every convex cost. -/
theorem optimal_of_check (p b : Nat) (steps : List Step) (h : allOK p b steps = true) (hp : 2 ≤ p)
    (c : Nat → A) (dec : ∀ m, m < p → c (m+1) ≤ c m)
    (conv : ∀ m, m+2 ≤ p → 2 * c (m+1) ≤ c m + c (m+2)) :
    ∃ R, p/2 < R ∧ R ≤ p ∧ ∀ (n : Nat) (y : Int → Bool), 1 ≤ n → (∀ t, y (t + n) = y t) →
      (n : A) * cost c (equalRuns R) p (2*R) ≤ ((2*R : Nat) : A) * cost c y p n := by
  rw [allOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨R, v, hR1, hR2, hR3, hR4⟩ :=
    best (fun R => gain (fun m => c 0 - c m) p R R) (p/2) (p - p/2 - 1)
  refine ⟨R, hR1, by omega, fun n y _ per => ?_⟩
  let φ := func c p b (c 0 - v)
  obtain ⟨T, hT, hD⟩ := dual_chain (2*b-p-1+1) (vec (A := A) p b (fun t => diffs y (t:Int) p) n)
    (finOK p b) steps _ h4
    (dual_axes _ _ (fun k _ => by
      cases k with
      | zero => exact OrderedRing.natCast_nonneg
      | succ j => exact total_nonneg _ _ (fun _ _ => OrderedRing.natCast_nonneg)))
    (fun st hst => row_spec p b n st (List.all_eq_true.1 h3 st hst) hp y per)
  have key := hD φ (fin_spec p b T hT φ (by
    intro j hj
    simp only [φ, func]
    split
    · have := conv (p-b+1+j) (by omega); grind
    · have := dec (b-1) (by omega)
      rw [show b-1+1 = b by omega] at this; grind) (by
    intro R' a1 a2
    have e : total (fun t => val p b φ (min R' (p-t))) R'
        = total (fun t => v - (c 0 - c (min R' (p-t)))) R' :=
      total_congr _ _ _ (fun t ht => by
        rw [val_eq c p b _ h1 h2 _ (by omega) (by omega)]; grind)
    have g := hR4 R' a1 (by omega)
    have e2 : total (fun t => v - (c 0 - c (min R' (p-t)))) R'
        = (R':A) * v - gain (fun m => c 0 - c m) p R' R' := by
      have : ∀ N, total (fun t => v - (c 0 - c (min R' (p-t)))) N
          = (N:A) * v - gain (fun m => c 0 - c m) p R' N := by
        intro N
        induction N with
        | zero => rw [Semiring.natCast_zero, gain, total, total]; grind
        | succ N ih => rw [total, ih, cast_succ, gain, gain, total]; grind
      exact this R'
    rw [e, e2]; grind))
  rw [pair_vec] at key
  have k2 : total (fun t : Nat => val p b φ (diffs y (t:Int) p)) n
      ≤ total (fun t : Nat => c (diffs y (t:Int) p) + -(c 0 - v)) n :=
    total_mono _ _ _ (fun t _ => by
      have := val_le c p b (c 0 - v) h1 h2 conv (diffs y (t:Int) p) (diffs_le _ _ _)
      simp only [φ]; grind)
  rw [total_plus, total_const] at k2
  have k3 : (n:A) * (c 0 - v) ≤ cost c y p n := by rw [cost]; grind
  rw [equalRuns_cost c p R hR1 (by omega),
    show gain (fun m => c 0 - c m) p R R = (R:A) * v from hR3.symm]
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left k3
    (OrderedRing.natCast_nonneg (R := A) (a := 2*R))
  have h8 : ((2*R : Nat) : A) = 2 * (R:A) := by rw [Nat.two_mul, Semiring.natCast_add]; grind
  rw [h8] at h7 ⊢
  grind
end
end C22

/-!
# The conjecture for the orders 2 to 14
-/

namespace C22

/-! ### Kernel evaluation of the checks -/

theorem check2 : allOK 2 2 cert2 = true := by decide +kernel
theorem check3 : allOK 3 3 cert3 = true := by decide +kernel
theorem check4 : allOK 4 3 cert4 = true := by decide +kernel
theorem check5 : allOK 5 4 cert5 = true := by decide +kernel
theorem check6 : allOK 6 5 cert6 = true := by decide +kernel
theorem check7 : allOK 7 5 cert7 = true := by decide +kernel
theorem check8 : allOK 8 6 cert8 = true := by decide +kernel
theorem check9 : allOK 9 7 cert9 = true := by decide +kernel
theorem check10 : allOK 10 7 cert10 = true := by decide +kernel
theorem check11 : allOK 11 8 cert11 = true := by decide +kernel
theorem check12 : allOK 12 9 cert12 = true := by decide +kernel
theorem check13 : allOK 13 10 cert13 = true := by decide +kernel
theorem check14 : allOK 14 10 cert14 = true := by decide +kernel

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

#print axioms C22.equal_runs_optimal
#print axioms C22.equal_runs_optimal_of_le_14
