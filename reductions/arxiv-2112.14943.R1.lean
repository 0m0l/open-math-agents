import OMAStatements.S_arxiv_2112_14943

/-! Credit: @bigdegenenergy.
The forbidden pair of triples is `012, 013` on four vertices. -/

namespace OMA.R_arxiv_2112_14943_R1

open S_arxiv_2112_14943 (Family FamilyFree exEdges turanDensity IsJumpFor)
open scoped Classical

def H1 : Prop :=
  ∀ F : Family, ⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ ∈ F → turanDensity 3 F = 0

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F : Family, ⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ ∉ F →
    turanDensity 3 F ∉ Set.Ioo (2 / 9 : ℝ) (2 / 9 + c)

def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ F : Family,
    turanDensity r F ∉ Set.Ioo ((r.factorial : ℝ) / ((r ^ r : ℕ) : ℝ))
      ((r.factorial : ℝ) / ((r ^ r : ℕ) : ℝ) + c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2112_14943.main := by
  intro h1 h2 h3 r hr
  by_cases h : r = 3
  · subst r
    have ha : ((Nat.factorial 3 : ℕ) : ℝ) / (((3 : ℕ) ^ 3 : ℕ) : ℝ) = 2 / 9 := by
      norm_num [Nat.factorial]
    rw [ha]
    unfold IsJumpFor
    obtain ⟨c, hc, hgap⟩ := h2
    refine ⟨c, hc, fun F ↦ ?_⟩
    by_cases hF : (⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ : Σ m : ℕ, Finset (Finset (Fin m))) ∈ F
    · rw [h1 F hF]
      intro hz
      have hz' := hz.1
      norm_num at hz'
    · exact hgap F hF
  · exact h3 r (by omega)

end OMA.R_arxiv_2112_14943_R1
