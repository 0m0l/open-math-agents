import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Defs

/-!
Source: https://mathoverflow.net/questions/105798
Credit: @Kay0k1

Why the bound 2k-2? We work at the cohomological stage of the argument
for an oriented closed n-manifold. In degree q the pair sequence reads
H^q(X,Y) -> H^q(X) -> H^q(Y) -> H^(q+1)(X,Y) -> H^(q+1)(X).
Relative groups in degrees at most n are identified by complement duality
with H_(n-q)(X minus Y). We take the exact sequence and duality as inputs.

The theorem gives an iff for the whole vanishing range (degrees through n):
restriction is bijective below n-2k+1 and injective at that endpoint.
At the next homology degree, 2k-2, it gives the precise two possible
obstructions to further vanishing. This explains the shift from Wilking
connectivity without asserting manifold duality on singular Alexandrov spaces.
-/

namespace OMA.S_mo_105798

structure PairData (n : ℕ) where
  X : ℕ → Type
  Y : ℕ → Type
  R : ℕ → Type
  H : ℕ → Type
  [xg : ∀ q, AddCommGroup (X q)]
  [yg : ∀ q, AddCommGroup (Y q)]
  [rg : ∀ q, AddCommGroup (R q)]
  i : ∀ q, R q →+ X q
  r : ∀ q, X q →+ Y q
  d : ∀ q, Y q →+ R (q+1)
  start : Function.Injective (i 0)
  exX : ∀ q x, r q x = 0 ↔ ∃ z, i q z = x
  exY : ∀ q y, d q y = 0 ↔ ∃ x, r q x = y
  exR : ∀ q z, i (q+1) z = 0 ↔ ∃ y, d q y = z
  dual : ∀ q, q ≤ n → R q ≃ H (n-q)

theorem main :
    ∀ n k : ℕ, 1 ≤ k → 2*k ≤ n+1 → ∀ P : PairData n,
    let b := n+1-2*k
    ((∀ j, 2*k-2 < j → j ≤ n → Subsingleton (P.H j)) ↔
      (∀ q, q < b → Function.Bijective (P.r q)) ∧ Function.Injective (P.r b)) ∧
    (Subsingleton (P.H (2*k-2)) ↔
      Function.Surjective (P.r b) ∧ Function.Injective (P.r (b+1))) := by
  sorry

end OMA.S_mo_105798
