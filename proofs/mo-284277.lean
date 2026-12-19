import OMAStatements.S_mo_284277

open OMA.S_mo_284277

theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n r u v
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]
    · dsimp only
      rw [inner_smul_left, inner_smul_right, v.2.2 hij, mul_zero, mul_zero]
  · intro n r hr u v huv
    let i0 : Fin r := ⟨0, hr⟩
    have h0 : (u : ℂ) • v.1 i0 = v.1 i0 := congr_fun huv i0
    have hsub : ((u : ℂ) - 1) • v.1 i0 = 0 := by
      rw [sub_smul, one_smul, h0, sub_self]
    have hv0 : v.1 i0 ≠ 0 := by
      intro hz
      have hnorm := v.2.1 i0
      rw [hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hu : (u : ℂ) - 1 = 0 := (smul_eq_zero.1 hsub).resolve_right hv0
    exact Subtype.ext (sub_eq_zero.1 hu)
  · intro n
    refine ⟨{
      toFun := fun v => ⟨v.1 0, by simp [Metric.mem_sphere, v.2.1 0]⟩
      invFun := fun x => ⟨fun _ => x.1,
        ⟨fun _ => by simpa [Metric.mem_sphere] using x.2,
          fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩
      left_inv := fun v => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
      right_inv := fun x => Subtype.ext rfl
    }, fun u v => rfl⟩
