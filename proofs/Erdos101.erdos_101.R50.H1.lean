import OMAReductions.R_Erdos101_erdos_101_R50

private lemma r50_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50.H1 := by
  intro S B _ A B₀ C P hΔ _ _ _ L₁ _ L₂ _ L₃ _ r₁ r₂ r₃ u₁ u₂ u₃
    _ _ _ _ _ _ hP1 hP2 hP3
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) / Δ
  let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) / Δ
  have hβ1 : β P = u₁ * (1 - r₁) := by
    rw [← hP1]; dsimp only [β]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hγ1 : γ P = u₁ * r₁ := by
    rw [← hP1]; dsimp only [γ]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hβ2 : β P = 1 - u₂ := by
    rw [← hP2]; dsimp only [β]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hγ2 : γ P = u₂ * (1 - r₂) := by
    rw [← hP2]; dsimp only [γ]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hβ3 : β P = u₃ * r₃ := by
    rw [← hP3]; dsimp only [β]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hγ3 : γ P = 1 - u₃ := by
    rw [← hP3]; dsimp only [γ]; simp only [r50_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hα : 1 - u₁ = u₂ * r₂ ∧ 1 - u₁ = u₃ * (1 - r₃) := by
    have hs : β P + γ P = u₁ := by rw [hβ1, hγ1]; ring
    constructor <;> linarith
  have hsum : u₁ + u₂ + u₃ = 2 := by
    have hs : β P + γ P = u₁ := by rw [hβ1, hγ1]; ring
    linarith
  have e1 : u₁ = u₃ * r₃ + u₂ * (1 - r₂) := by linarith
  have e2 : u₂ = u₁ * r₁ + u₃ * (1 - r₃) := by linarith
  have e3 : u₃ = u₂ * r₂ + u₁ * (1 - r₁) := by linarith
  refine ⟨hsum, ?_, ?_, ?_⟩
  · linear_combination (r₂ * (1 - r₃)) * e1 - (r₂ * r₃) * hα.2 - ((1 - r₂) * (1 - r₃)) * hα.1
  · have hβ_eq1 : 1 - u₂ = u₁ * (1 - r₁) := by linarith
    have hβ_eq2 : 1 - u₂ = u₃ * r₃ := by linarith
    linear_combination (r₃ * (1 - r₁)) * e2 - (r₃ * r₁) * hβ_eq1 - ((1 - r₃) * (1 - r₁)) * hβ_eq2
  · have hγ_eq1 : 1 - u₃ = u₂ * (1 - r₂) := by linarith
    have hγ_eq2 : 1 - u₃ = u₁ * r₁ := by linarith
    linear_combination (r₁ * (1 - r₂)) * e3 - (r₁ * r₂) * hγ_eq1 - ((1 - r₁) * (1 - r₂)) * hγ_eq2
