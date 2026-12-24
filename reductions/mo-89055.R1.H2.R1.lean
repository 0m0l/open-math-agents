import OMAReductions.R_mo_89055_R1

namespace OMA.R_mo_89055_R1_H2_R1

open OMA.S_mo_89055

/-- Low-dimensional closed manifolds (`d = 1` or `d = 2`). -/
def H1 : Prop :=
  ∀ (d v₀ : ℕ) (K₀ : Faces v₀), 0 < d → d ≤ 2 → IsSimplicialComplex K₀ →
    IsLocallyEuclidean d (Realization K₀) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N

/-- Higher-dimensional closed manifolds (`3 ≤ d`). -/
def H2 : Prop :=
  ∀ (d v₀ : ℕ) (K₀ : Faces v₀), 3 ≤ d → IsSimplicialComplex K₀ →
    IsLocallyEuclidean d (Realization K₀) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N

theorem main : H1 → H2 → OMA.R_mo_89055_R1.H2 := by
  intro h1 h2 d v₀ K₀ hd hK₀ hloc
  by_cases h2d : d ≤ 2
  · exact h1 d v₀ K₀ hd h2d hK₀ hloc
  · exact h2 d v₀ K₀ (by omega) hK₀ hloc

end OMA.R_mo_89055_R1_H2_R1
