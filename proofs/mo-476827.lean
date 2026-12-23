import OMAStatements.S_mo_476827
open OMA.S_mo_476827

-- tau = I, a = 1/2: C-injectivity forces b = 1/2, and 2 * re gives 1 = 2m; second part via codRestrict.
theorem OMA.solution : type_of% @OMA.S_mo_476827.main :=
  ⟨⟨.I, 1/2, by simp, fun _ _ => mul_add _ _ _, fun ⟨b, hb, he⟩ => by
    have ⟨m, n, h⟩ := hb 1 ⟨1, 0, by simp⟩
    simp [series] at he
    have := congrArg (2 * ·.re) (PowerSeries.C_injective he ▸ h)
    norm_num at this
    norm_cast at this
    omega⟩,
  fun _ _ _ _ _ _ _ _ r s => ⟨fun f g he => ⟨(f.comp r.ker.subtype).codRestrict _ fun x => by simpa [r.mem_ker.1 x.2] using DFunLike.congr_fun he x.1, fun _ => rfl⟩, 0, 0, 0, rfl, rfl, by simp, fun _ => rfl⟩⟩
