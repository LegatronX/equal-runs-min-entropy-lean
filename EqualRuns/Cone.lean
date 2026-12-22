module
public import EqualRuns.Context

/-!
# Cones given by inequalities and by rays

The rays of a cone cut out by integer inequalities are computed outside Lean. Here each cut is
checked: every ray that is dropped is replaced by certified combinations of the listed rays.
-/

@[expose] public section
open Lean.Grind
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

/-- One half-space: the inequality `row`, the rays after the cut, the certificates that combined
rays belong to the cone of the listed rays, and the packed potential proving the inequality. -/
structure Step where
  row : List Int
  rays : List (List Int)
  certs : List (Nat × List Nat)
  A : Nat
  G : Nat
  w : Nat
  W : Nat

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
