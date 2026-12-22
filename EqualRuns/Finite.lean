module
public import EqualRuns.Cone

/-!
# From the certificates to the conjecture at a fixed order

`optimal_of_check`: if the Boolean check `allOK p b steps` succeeds, equal runs are optimal at
order `p` for every nonincreasing convex cost.
-/

@[expose] public section
open Lean.Grind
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
