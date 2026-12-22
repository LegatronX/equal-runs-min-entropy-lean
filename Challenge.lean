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
  sorry

theorem threshold (a b k L : Nat) :
    (if k ≤ a then min b L else 0) + (min a L - min k L) ≤
    (if k ≤ a then min a L else 0) + (min b L - min k L) := by
  sorry
end C22
