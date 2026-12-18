import OMAStatements.S_mo_421334

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_421334_R2

open OMA.S_mo_421334 (M₁ M₂)

/-- The top eigenvalue strictly increases in the periodic kernel. -/
def H1 : Prop :=
  ∀ (j n : ℕ), 1 < j → j < n →
    ∀ (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian),
      ∀ k : Fin (Fintype.card (Fin (2 ^ j))),
        k.val = 0 → h₁.eigenvalues₀ k < h₂.eigenvalues₀ k

/-- The open remainder: all nonleading eigenvalues strictly decrease. -/
def H2 : Prop :=
  ∀ (j n : ℕ), 1 < j → j < n →
    ∀ (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian),
      ∀ k : Fin (Fintype.card (Fin (2 ^ j))),
        0 < k.val → h₂.eigenvalues₀ k < h₁.eigenvalues₀ k

theorem main : H1 → H2 → type_of% @OMA.S_mo_421334.main := by
  intro top tail j n hj hn h₁ h₂ k
  exact ⟨top j n hj hn h₁ h₂ k, tail j n hj hn h₁ h₂ k⟩

end OMA.R_mo_421334_R2
