import OMAReductions.R_Erdos101_erdos_101_R49

private lemma r49_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r49_collinear_det_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A U V : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ L) (hU : U ∈ L) (hV : V ∈ L) :
    (U 0 - A 0) * (V 1 - A 1) - (U 1 - A 1) * (V 0 - A 0) = 0 := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sA, hsA⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨sU, hsU⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
  obtain ⟨sV, hsV⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hV
  rw [← hsA, ← hsU, ← hsV]
  simp only [r49_lineMap_coord]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R49.H1 := by
  intro S B hB A B₀ C P₁ P₂ P₃ hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ r₁ r₂ r₃
    hd12 hd23 hd31 hA1 hD1 hB2 hD2 hC3 hD3 hP12 hP13 hP23 hP21 hP31 hP32
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) / Δ
  let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Q =>
    ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) / Δ
  have hline1 : ∀ Q ∈ L₁, r₁ * β Q = (1 - r₁) * γ Q := by
    intro Q hQ
    have hd := r49_collinear_det_zero (hB L₁ hL₁) hA1 hD1 hQ
    simp only [r49_lineMap_coord] at hd
    have hrel : Δ * (r₁ * β Q - (1 - r₁) * γ Q) =
        -(((1 - r₁) * B₀ 0 + r₁ * C 0 - A 0) * (Q 1 - A 1) -
          ((1 - r₁) * B₀ 1 + r₁ * C 1 - A 1) * (Q 0 - A 0)) := by
      dsimp only [β, γ]; field_simp [hΔ]; ring
    rw [hd, neg_zero] at hrel
    linarith [(mul_eq_zero.mp hrel).resolve_left hΔ]
  have hline2 : ∀ Q ∈ L₂, r₂ * γ Q = (1 - r₂) * (1 - β Q - γ Q) := by
    intro Q hQ
    have hd := r49_collinear_det_zero (hB L₂ hL₂) hB2 hD2 hQ
    simp only [r49_lineMap_coord] at hd
    have hrel : Δ * (r₂ * γ Q - (1 - r₂) * (1 - β Q - γ Q)) =
        -(((1 - r₂) * C 0 + r₂ * A 0 - B₀ 0) * (Q 1 - B₀ 1) -
          ((1 - r₂) * C 1 + r₂ * A 1 - B₀ 1) * (Q 0 - B₀ 0)) := by
      dsimp only [β, γ]; field_simp [hΔ]; dsimp only [Δ]; ring
    rw [hd, neg_zero] at hrel
    linarith [(mul_eq_zero.mp hrel).resolve_left hΔ]
  have hline3 : ∀ Q ∈ L₃, r₃ * (1 - β Q - γ Q) = (1 - r₃) * β Q := by
    intro Q hQ
    have hd := r49_collinear_det_zero (hB L₃ hL₃) hC3 hD3 hQ
    simp only [r49_lineMap_coord] at hd
    have hrel : Δ * (r₃ * (1 - β Q - γ Q) - (1 - r₃) * β Q) =
        -(((1 - r₃) * A 0 + r₃ * B₀ 0 - C 0) * (Q 1 - C 1) -
          ((1 - r₃) * A 1 + r₃ * B₀ 1 - C 1) * (Q 0 - C 0)) := by
      dsimp only [β, γ]; field_simp [hΔ]; dsimp only [Δ]; ring
    rw [hd, neg_zero] at hrel
    linarith [(mul_eq_zero.mp hrel).resolve_left hΔ]
  set d12 := 1 - r₂ + r₁ * r₂
  set d23 := 1 - r₃ + r₂ * r₃
  set d31 := 1 - r₁ + r₃ * r₁
  have hP3_β : β P₃ = (1 - r₁) * (1 - r₂) / d12 := by
    have e1 := hline1 P₃ hP31; have e2 := hline2 P₃ hP32
    field_simp [hd12]; dsimp only [d12]; linear_combination e1 + (1 - r₁) * e2
  have hP3_γ : γ P₃ = r₁ * (1 - r₂) / d12 := by
    have e1 := hline1 P₃ hP31; have e2 := hline2 P₃ hP32
    field_simp [hd12]; dsimp only [d12]; linear_combination r₁ * e2 - (1 - r₂) * e1
  have hP1_β : β P₁ = r₂ * r₃ / d23 := by
    have e2 := hline2 P₁ hP12; have e3 := hline3 P₁ hP13
    field_simp [hd23]; dsimp only [d23]; linear_combination -e3 - r₃ * e2
  have hP1_γ : γ P₁ = (1 - r₂) * (1 - r₃) / d23 := by
    have e2 := hline2 P₁ hP12; have e3 := hline3 P₁ hP13
    field_simp [hd23]; dsimp only [d23]; linear_combination (1 - r₂) * e3 + e2
  have hP2_β : β P₂ = (1 - r₁) * r₃ / d31 := by
    have e3 := hline3 P₂ hP23; have e1 := hline1 P₂ hP21
    field_simp [hd31]; dsimp only [d31]; linear_combination r₃ * e1 - (1 - r₁) * e3
  have hP2_γ : γ P₂ = r₁ * r₃ / d31 := by
    have e3 := hline3 P₂ hP23; have e1 := hline1 P₂ hP21
    field_simp [hd31]; dsimp only [d31]; linear_combination -e1 - r₁ * e3
  have hdet_rel : (P₂ 0 - P₁ 0) * (P₃ 1 - P₁ 1) - (P₂ 1 - P₁ 1) * (P₃ 0 - P₁ 0) =
      Δ * ((β P₂ - β P₁) * (γ P₃ - γ P₁) - (γ P₂ - γ P₁) * (β P₃ - β P₁)) := by
    dsimp only [β, γ]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hmain : d12 * d23 * d31 *
      ((P₂ 0 - P₁ 0) * (P₃ 1 - P₁ 1) - (P₂ 1 - P₁ 1) * (P₃ 0 - P₁ 0)) =
      (r₁ * r₂ * r₃ - (1 - r₁) * (1 - r₂) * (1 - r₃)) ^ 2 * Δ := by
    rw [hdet_rel, hP1_β, hP1_γ, hP2_β, hP2_γ, hP3_β, hP3_γ]
    field_simp [hd12, hd23, hd31]
    dsimp only [d12, d23, d31]
    ring
  refine ⟨hmain, fun hr1 hr2 hr3 => ?_⟩
  rw [hr1, hr2, hr3] at hmain
  dsimp only [d12, d23, d31] at hmain
  rw [hr1, hr2, hr3] at hmain
  linarith
