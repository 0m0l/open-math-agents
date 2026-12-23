import OMAStatements.S_mo_491364

open OMA.S_mo_491364

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491364.main) := by
  intro h
  let S : (ℂ → ℂ) → (ℂ → ℂ) := fun f z => (deriv f z)^2 - 1
  obtain ⟨c, hc⟩ := h S (by
    intro U V f lam hU hV hlam hf hm hdl hdf z hz
    have hd := deriv_comp z (hf (lam z) (hm hz)).differentiableAt
      (hlam z hz).differentiableAt
    dsimp [S]
    rw [hd]
    ring)
  let f : ℂ → ℂ := fun z => 2 * z
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hd : deriv f = fun _ => 2 := deriv_const_mul_id' 2
  have hn : ∀ z ∈ (Set.univ : Set ℂ), deriv f z ≠ 0 := by
    intro z hz
    rw [hd]
    norm_num
  have he := hc Set.univ f isOpen_univ ha hn 0 (Set.mem_univ 0)
  dsimp [S, schwarzian] at he
  rw [hd] at he
  simp only [deriv_const, zero_div, pow_two, mul_zero, sub_zero] at he
  norm_num at he
