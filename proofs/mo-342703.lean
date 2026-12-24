import OMAStatements.S_mo_342703
import Mathlib

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_342703.main := by
  have hc : ℵ₀ ≤ 𝔠 := aleph0_le_continuum
  -- the additive maps
  have hadd : #(ℝ →+ ℝ) = 𝔠 ^ 𝔠 := by
    apply le_antisymm
    · calc #(ℝ →+ ℝ) ≤ #(ℝ → ℝ) := Cardinal.mk_le_of_injective DFunLike.coe_injective
        _ = 𝔠 ^ 𝔠 := by rw [← Cardinal.power_def, Cardinal.mk_real]
    · let b := Module.Basis.ofVectorSpace ℚ ℝ
      have hrank : Module.rank ℚ ℝ = #ℝ := by
        apply Module.Free.rank_eq_mk_of_infinite_lt
        simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mkRat]
        exact Cardinal.aleph0_lt_continuum
      have hι : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = 𝔠 := by
        rw [b.mk_eq_rank'', hrank, Cardinal.mk_real]
      have hinj : Function.Injective
          (fun g : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ => (b.constr ℚ g).toAddMonoidHom) := by
        intro g g' h
        exact (b.constr ℚ).injective (LinearMap.toAddMonoidHom_injective h)
      calc 𝔠 ^ 𝔠 = #(Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) := by
            rw [← Cardinal.power_def, Cardinal.mk_real, hι]
        _ ≤ #(ℝ →+ ℝ) := Cardinal.mk_le_of_injective hinj
  refine ⟨hadd, ?_, Cardinal.power_self_eq hc, ?_⟩
  · rw [Cardinal.mk_perm_eq_self_power, Cardinal.mk_real]
  · have e : {f : ℝ →+ ℝ // Continuous f} ≃ ℝ :=
      { toFun := fun f => f.1 1
        invFun := fun c => ⟨AddMonoidHom.mulLeft c, continuous_const.mul continuous_id⟩
        left_inv := fun f => by
          apply Subtype.ext
          ext x
          have h := (AddMonoidHom.toRealLinearMap f.1 f.2).map_smul x 1
          simp only [AddMonoidHom.coe_toRealLinearMap, smul_eq_mul, mul_one] at h
          simp only [AddMonoidHom.coe_mulLeft]
          rw [h, mul_comm]
        right_inv := fun c => by simp }
    rw [Cardinal.mk_congr e, Cardinal.mk_real]
