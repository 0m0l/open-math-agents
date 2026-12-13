import Mathlib

/-!
# Algorithmic test for reducibility of a complex representation of a finite group
Source: https://mathoverflow.net/questions/99910
The asker wants an algorithm deciding whether a finite dimensional complex representation of a
finite group is reducible. Claim: if the group is given by a finite generating set S and the
representation by the matrices rho(s), then the representation is irreducible if and only if the
space of matrices commuting with every rho(s), s in S (the solution space of a finite homogeneous
linear system over the complex numbers) is one dimensional. Hence reducibility is decided by
Gaussian elimination, a polynomial time computation in the matrix size and |S|. This is the
classical Schur lemma together with Maschke's theorem.
-/

namespace OMA.S_mo_99910

/-- The matrices commuting with `rho s` for all `s` in `S`. -/
def commutantOf {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | ∀ s ∈ S, M * rho s = rho s * M}
  add_mem' := by
    intro a b ha hb s hs
    rw [Matrix.add_mul, Matrix.mul_add, ha s hs, hb s hs]
  zero_mem' := by
    intro s _
    simp
  smul_mem' := by
    intro c a ha s hs
    rw [Matrix.smul_mul, Matrix.mul_smul, ha s hs]

theorem main : ∀ (G : Type) [Group G] [Fintype G] (n : ℕ)
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G), Subgroup.closure S = ⊤ →
    ((0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) →
        W = ⊥ ∨ W = ⊤) ↔
      Module.finrank ℂ (commutantOf rho S) = 1) := by
  sorry

end OMA.S_mo_99910
