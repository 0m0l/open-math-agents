import OMAStatements.S_mo_323762

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, _, _, x, d, A, _, w, hcomm, hx, hd, hw⟩
  have hdx : d * x ∈ A w := by
    simpa only [add_zero] using SetLike.GradedMul.mul_mem hd hx
  have hxd : x * d ∈ A w := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem hx hd
  have h1w : (1 : W) ∈ A w := by
    rw [← hcomm]
    exact sub_mem hdx hxd
  have h10 : (1 : W) ∈ A 0 := SetLike.GradedOne.one_mem
  have h0 : (1 : W) = 0 := by
    rw [← DirectSum.decompose_of_mem_same A h10]
    exact DirectSum.decompose_of_mem_ne A h1w hw
  exact one_ne_zero h0
