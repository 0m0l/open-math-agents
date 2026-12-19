import OMAStatements.S_mo_173389

open OMA.S_mo_173389

theorem OMA.solution : type_of% @OMA.S_mo_173389.main := by
  intro n d k act keep ι _ _ b L
  have hmul : ∀ g h (v : H d k), L (g * h) v = L g (L h v) := by
    intro g h v
    apply Subtype.ext
    show act (g * h) v.val = act g (act h v.val)
    rw [map_mul]
    rfl
  set S : H d k →ₗ[ℂ] H d k := ∑ g, L g with hS
  have hS_apply : ∀ v, S v = ∑ g, L g v := fun v => by rw [hS, LinearMap.sum_apply]
  have hsum : (∑ g, LinearMap.toMatrix b b (L g)) = LinearMap.toMatrix b b S := by
    rw [hS, map_sum]
  have hrange : LinearMap.range S = ⨅ g, LinearMap.ker (L g - LinearMap.id) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [hS_apply, map_sum]
      simp_rw [← hmul]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    · intro hv
      refine ⟨((Fintype.card (G n) : ℂ)⁻¹) • v, ?_⟩
      rw [map_smul, hS_apply]
      simp only [hv, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  rw [hsum, Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix, hrange]
