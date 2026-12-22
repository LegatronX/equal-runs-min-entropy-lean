module
public import Std
@[expose] public section
namespace C22

-- Use only the additive identities needed for the real-valued formula.
variable {A : Type} [Add A] [Sub A] [Zero A] [LE A]

def copies (a : A) : Nat → A
  | 0 => 0
  | n+1 => copies a n + a

def hinges (w : Nat → A) (m : Nat) : Nat → A
  | 0 => 0
  | p+1 => hinges w m p + copies (w (p+1)) (p+1-m)

theorem decomposition
    (az : ∀ a : A, a + 0 = a)
    (assoc : ∀ a b c : A, a + b + c = a + (b + c))
    (swap : ∀ a b : A, a + b = b + a)
    (cancel : ∀ a b : A, a - b + b = a)
    (pos : ∀ a b : A, b ≤ a → 0 ≤ a - b)
    (p : Nat) (c : Nat → A)
    (dec : ∀ i, i < p → c (i+1) ≤ c i)
    (conv : ∀ i, i+1 < p → c (i+1) - c (i+2) ≤ c i - c (i+1)) :
    ∃ w : Nat → A, (∀ k, 1 ≤ k → k ≤ p → 0 ≤ w k) ∧
      ∀ m, m ≤ p → c m = c p + hinges w m p := by
  let d := fun i => if i < p then c i - c (i+1) else 0
  let w := fun k => d (k-1) - d k
  refine ⟨w, ?_, ?_⟩
  · intro k hk hp
    apply pos
    dsimp [d]
    rw [ite_eq_left (show k-1 < p by omega), Nat.sub_add_cancel hk]
    split
    · simpa [Nat.sub_add_cancel hk, show k-1+2=k+1 by omega] using conv (k-1) (by omega)
    · exact pos _ _ (by simpa [Nat.sub_add_cancel hk] using dec (k-1) (by omega))
  have cz : ∀ n, copies (0:A) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [copies, ih, az]
  have aux : ∀ n, n ≤ p → ∀ m, m ≤ n →
      c m = c n + (hinges w m n + copies (d n) (n-m)) := by
    intro n
    induction n with
    | zero =>
      intro _ m hm
      simp [show m=0 by omega, hinges, copies, az]
    | succ n ih =>
      intro hn m hm
      by_cases h : m = n+1
      · subst m
        have empty : ∀ i, i ≤ n+1 → hinges w (n+1) i = 0 := by
          intro i
          induction i with
          | zero => intro; rfl
          | succ i hi =>
            intro hi'
            rw [hinges, hi (by omega), Nat.sub_eq_zero_of_le hi', copies, az]
        rw [empty _ hm, Nat.sub_self, copies, az, az]
      have merge : ∀ t, copies (w (n+1)) t + copies (d (n+1)) t = copies (d n) t := by
        intro t
        induction t with
        | zero => exact az 0
        | succ t ht =>
          simp only [copies]
          rw [assoc, ← assoc (w _), swap (w _) (copies _ _), assoc (copies (d (n+1)) _),
              ← assoc, ht, show w (n+1) + d (n+1) = d n from cancel _ _]
      rw [hinges, assoc (hinges _ _ _), merge, show n+1-m=n-m+1 by omega, copies,
          ← assoc (hinges _ _ _), swap _ (d n), ← assoc (c (n+1)), swap (c (n+1)),
          show d n = c n - c (n+1) by simp [d, show n < p by omega], cancel]
      simpa only [show d n = c n - c (n+1) by simp [d, show n < p by omega]] using ih (by omega) m (by omega)
  intro m hm
  simpa only [show d p = 0 by simp [d], cz, az] using aux p (by omega) m hm

theorem threshold (a b k L : Nat) :
    (if k ≤ a then min b L else 0) + (min a L - min k L) ≤
    (if k ≤ a then min a L else 0) + (min b L - min k L) := by
  split <;> omega
#print axioms decomposition
#print axioms threshold
end C22
