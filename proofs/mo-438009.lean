import OMAStatements.S_mo_438009

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_438009.main := by
  intro p hp N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : ∀ (τ : UpperHalfPlane) (a b a' b' : ℤ),
      OMA.S_mo_438009.torsionPoint N a b τ = OMA.S_mo_438009.torsionPoint N a' b' τ →
        a = a' ∧ b = b' := by
    intro τ a b a' b' h
    unfold OMA.S_mo_438009.torsionPoint at h
    field_simp at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    have h1 : ((a : ℝ) - a') * τ.im = 0 := by linarith
    have ha : (a : ℝ) = a' := by
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 τ.im_pos.ne'
    have ha' : a = a' := by exact_mod_cast ha
    subst ha'
    refine ⟨rfl, ?_⟩
    have hb : (b : ℝ) = b' := by linarith
    exact_mod_cast hb
  refine ⟨fun τ z =>
    if h : ∃ a b : ℤ, OMA.S_mo_438009.torsionPoint N a b τ = z then
      OMA.S_mo_438009.heckeValue p hp.pos N h.choose h.choose_spec.choose τ else 0, ?_⟩
  intro a b τ _
  have h : ∃ a' b' : ℤ, OMA.S_mo_438009.torsionPoint N a' b' τ =
      OMA.S_mo_438009.torsionPoint N a b τ := ⟨a, b, rfl⟩
  simp only [h, dite_true]
  obtain ⟨h1, h2⟩ := hinj τ _ _ a b h.choose_spec.choose_spec
  have key : ∀ a1 b1 a2 b2 : ℤ, a1 = a2 → b1 = b2 →
      OMA.S_mo_438009.heckeValue p hp.pos N a1 b1 τ =
        OMA.S_mo_438009.heckeValue p hp.pos N a2 b2 τ := by
    intro a1 b1 a2 b2 e1 e2
    subst e1 e2
    rfl
  exact key _ _ _ _ h1 h2
