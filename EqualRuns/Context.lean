module
public import EqualRuns.Runs

/-!
# Contexts and packed potentials

A potential on the binary contexts of length `p`, stored in one natural number, proves a lower
bound on the mean of a function of the disagreement count, for every periodic word.
-/

@[expose] public section
open Lean.Grind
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
