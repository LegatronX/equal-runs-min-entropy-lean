module

/-!
# Words whose consecutive runs are long

Definitions (disagreement counts, cost of a word, equal runs) and proof of Theorem 1.
-/

@[expose] public section
open Lean.Grind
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
