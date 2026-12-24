import OMAStatements.S_mo_323762

open OMA.S_mo_323762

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
  have hdecomp0 : DirectSum.decompose A (1 : W) = DirectSum.of (fun i => A i) 0 ⟨1, h10⟩ :=
    DirectSum.decompose_of_mem A h10
  have hdecompw : DirectSum.decompose A (1 : W) = DirectSum.of (fun i => A i) w ⟨1, h1w⟩ :=
    DirectSum.decompose_of_mem A h1w
  have heq := congrArg (fun f : DirectSum ℤ (fun i => A i) => (f 0 : W))
    (hdecomp0.symm.trans hdecompw)
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne w 0 _ hw.symm, ZeroMemClass.coe_zero] at heq
  exact one_ne_zero heq
