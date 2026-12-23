import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1

-- Credit: @LordMike

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1.H2 := by
  intro E Y _ _ _ _ f hf s₀ H h0 h1
  let G := hf.liftHomotopy H s₀ h0
  let sec : C(Y, E) := ⟨fun y => G (1, y), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hsec (y) : f (sec y) = y := (congr_fun (hf.liftHomotopy_lifts H s₀ h0) (1, y)).trans (h1 y)
  obtain ⟨y0⟩ := ‹Nonempty Y›
  have heq : (id : E → E) = sec ∘ f := hf.eq_of_comp_eq (g₁ := id) (g₂ := sec ∘ f) continuous_id
    (sec.continuous.comp hf.isLocalHomeomorph.continuous) (by grind) (sec y0) (by grind)
  exact ⟨fun x x' e => (congrFun heq x).trans ((congrArg (sec ·) e).trans (congrFun heq x').symm), fun y => ⟨sec y, hsec y⟩⟩
