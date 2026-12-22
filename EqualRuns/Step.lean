module

/-!
# Format of the certificates

Data only. The checks of these data, and the proof that they suffice, are in `Solution.lean`.
-/

@[expose] public section
namespace C22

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

end C22
