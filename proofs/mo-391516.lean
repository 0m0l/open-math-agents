import OMAStatements.S_mo_391516

open scoped Manifold

open OMA.S_mo_391516 in
theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ hex hloc hh hg hcov
  obtain ⟨v, hv⟩ := hJ.exists_eq_const_of_compactSpace
  obtain ⟨x0, hx0⟩ := hex
  have hJall : ∀ x, J x ≠ 0 := by
    intro x
    rw [hv] at hx0 ⊢
    exact hx0
  have hlh : IsLocalHomeomorph f := fun x => hloc x (hJall x)
  have hcm : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hlh
  refine ⟨hcm, ?_⟩
  obtain ⟨c, l, hc, hl, he⟩ := hcov hcm
  have hli : ∀ i, l i = c i * d := fun i => by
    have := Fintype.card_congr (he i).some
    simpa using this
  have e1 : alt l = (d : ℤ) * alt c := by
    simp only [alt, hli]
    push_cast
    ring
  subst hg
  have hb : bettiEuler h 0 = 2 * (h : ℤ) := by
    unfold bettiEuler
    push_cast
    ring
  rw [hl, hc, hb] at e1
  have hpos : (0 : ℤ) < 2 * (h : ℤ) := by
    have : (0 : ℤ) < h := by exact_mod_cast hh
    linarith
  have hd : (d : ℤ) = 1 := mul_right_cancel₀ hpos.ne' (e1.symm.trans (one_mul _).symm)
  exact_mod_cast hd
