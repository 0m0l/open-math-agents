import OMAStatements.S_mo_345139

-- Credit: @mjkang-estrella

namespace OMA.S_mo_345139

theorem prod_isQuasiIsometry {X Y Z W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] [PseudoMetricSpace W] {f : X → Y} {g : Z → W}
    (hf : IsQuasiIsometry f) (hg : IsQuasiIsometry g) : IsQuasiIsometry (Prod.map f g) := by
  obtain ⟨L₁, C₁, hL₁, hC₁, hd₁, hs₁⟩ := hf
  obtain ⟨L₂, C₂, hL₂, hC₂, hd₂, hs₂⟩ := hg
  refine ⟨max L₁ L₂, max C₁ C₂, le_max_of_le_left hL₁, le_max_of_le_left hC₁, ?_, ?_⟩
  · intro p q
    obtain ⟨x, z⟩ := p
    obtain ⟨x', z'⟩ := q
    simp only [Prod.map, Prod.dist_eq]
    have hL : 0 < max L₁ L₂ := lt_of_lt_of_le one_pos (le_max_of_le_left hL₁)
    have hL₁0 : 0 < L₁ := lt_of_lt_of_le one_pos hL₁
    have hL₂0 : 0 < L₂ := lt_of_lt_of_le one_pos hL₂
    obtain ⟨a₁, b₁⟩ := hd₁ x x'
    obtain ⟨a₂, b₂⟩ := hd₂ z z'
    have d1 := dist_nonneg (x := x) (y := x')
    have d2 := dist_nonneg (x := z) (y := z')
    constructor
    · rcases le_total (dist x x') (dist z z') with h | h
      · rw [max_eq_right h]
        have : dist z z' / max L₁ L₂ ≤ dist z z' / L₂ :=
          div_le_div_of_nonneg_left d2 hL₂0 (le_max_right _ _)
        have : C₂ ≤ max C₁ C₂ := le_max_right _ _
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left h]
        have : dist x x' / max L₁ L₂ ≤ dist x x' / L₁ :=
          div_le_div_of_nonneg_left d1 hL₁0 (le_max_left _ _)
        have : C₁ ≤ max C₁ C₂ := le_max_left _ _
        exact le_trans (by linarith) (le_max_left _ _)
    · apply max_le
      · have h1 : L₁ * dist x x' ≤ max L₁ L₂ * max (dist x x') (dist z z') :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) d1 hL.le
        have : C₁ ≤ max C₁ C₂ := le_max_left _ _
        linarith
      · have h1 : L₂ * dist z z' ≤ max L₁ L₂ * max (dist x x') (dist z z') :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) d2 hL.le
        have : C₂ ≤ max C₁ C₂ := le_max_right _ _
        linarith
  · rintro ⟨y, w⟩
    obtain ⟨x, hx⟩ := hs₁ y
    obtain ⟨z, hz⟩ := hs₂ w
    refine ⟨(x, z), ?_⟩
    simp only [Prod.map, Prod.dist_eq]
    exact max_le_max hx hz

end OMA.S_mo_345139

theorem OMA.solution : type_of% @OMA.S_mo_345139.main := by
  intro X Y Z W _ _ _ _ hXY hZW
  obtain ⟨f, hf⟩ := hXY
  obtain ⟨g, hg⟩ := hZW
  exact ⟨Prod.map f g, OMA.S_mo_345139.prod_isQuasiIsometry hf hg⟩
