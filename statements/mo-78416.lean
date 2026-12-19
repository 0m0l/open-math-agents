import Mathlib

/-!
# Orbit of rank-one projection under compact group action

Source: https://mathoverflow.net/questions/78416
Credit: @marcusbuffett

In an orthonormal basis, the orbit spans the endomorphism algebra exactly
when some n² translates have an invertible Hilbert–Schmidt Gram matrix.
This gives a finite determinant witness even for an infinite compact group.
-/

namespace OMA.S_mo_78416

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def coordinates (n : ℕ) :
    Square n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  (Matrix.stdBasis ℂ (Fin n) (Fin n)).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

def orbit {n : ℕ} {G : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (P : Square n) (g : G) : Square n :=
  (ρ g : Square n) * P * (ρ g : Square n).conjTranspose

theorem main : ∀ (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (_ : Continuous ρ)
    (_ : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ g v, v ∈ W → (ρ g : Square n).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (P : Square n) (_ : P.conjTranspose = P) (_ : P * P = P) (_ : P.rank = 1),
    Submodule.span ℂ (Set.range (orbit ρ P)) = ⊤ ↔
      ∃ g : Fin (n * n) → G,
        (Matrix.gram ℂ (fun i => coordinates n (orbit ρ P (g i)))).det ≠ 0 := by
  sorry

end OMA.S_mo_78416
