import OMAStatements.S_mo_461691

open OMA.S_mo_461691
open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  intro V _ _ h
  let e : V →ₗᵢ[ℝ] Completion V := Completion.toComplₗᵢ
  apply ((Completion.isUniformInducing_coe V).completeSpace_congr ?_).mpr inferInstance
  intro z
  by_contra hz
  have hz0 : z ≠ 0 := by
    intro h0
    apply hz
    exact ⟨0, by simp [h0]⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' ℝ z
  change g z = ‖z‖ at hgz
  have hg_le (w : Completion V) : g w ≤ ‖w‖ := by
    calc
      g w ≤ ‖g w‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖g‖ * ‖w‖ := g.le_opNorm w
      _ ≤ ‖w‖ := by nlinarith [mul_le_mul_of_nonneg_right hg (norm_nonneg w)]
  let K : Set V := {v | ‖e v - z‖ ≤ 2 * (g (e v) - ‖z‖)}
  have hd : DenseRange e := Completion.denseRange_coe
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ K, ‖v‖ < ‖z‖ + ε := by
    let U : Set (Completion V) :=
      {w | ‖w - z‖ < 2 * (g w - ‖z‖)} ∩ {w | ‖w‖ < ‖z‖ + ε}
    have hU : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
    let t : ℝ := ε / (2 * ‖z‖)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t * ‖z‖ = ε / 2 := by
      dsimp [t]
      field_simp [ne_of_gt hn] <;> ring
    let w : Completion V := z + t • z
    have hw : w ∈ U := by
      change ‖w - z‖ < 2 * (g w - ‖z‖) ∧ ‖w‖ < ‖z‖ + ε
      have hsub : w - z = t • z := by dsimp [w]; abel
      constructor
      · rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        change t * ‖z‖ < 2 * (g (z + t • z) - ‖z‖)
        rw [map_add, map_smul, smul_eq_mul, hgz]
        rw [ht']
        linarith
      · calc
          ‖w‖ ≤ ‖z‖ + ‖t • z‖ := norm_add_le _ _
          _ < ‖z‖ + ε := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht']
            linarith
    obtain ⟨v, hv⟩ := hd.exists_mem_open hU ⟨w, hw⟩
    change ‖e v - z‖ < 2 * (g (e v) - ‖z‖) ∧ ‖e v‖ < ‖z‖ + ε at hv
    exact ⟨v, hv.1.le, by simpa only [e.norm_map] using hv.2⟩
  have hclosed : IsClosed K := isClosed_le
    (continuous_norm.comp (e.continuous.sub continuous_const))
    (continuous_const.mul ((g.continuous.comp e.continuous).sub continuous_const))
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change ‖e x - z‖ ≤ 2 * (g (e x) - ‖z‖) at hx
    change ‖e y - z‖ ≤ 2 * (g (e y) - ‖z‖) at hy
    change ‖e (a • x + b • y) - z‖ ≤ 2 * (g (e (a • x + b • y)) - ‖z‖)
    simp only [map_add, map_smul, smul_eq_mul]
    have heq : a • e x + b • e y - z = a • (e x - z) + b • (e y - z) := by
      rw [smul_sub, smul_sub]
      have hf : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
      calc
        a • e x + b • e y - z = a • e x + b • e y - (a • z + b • z) := by rw [hf]
        _ = _ := by abel
    rw [heq]
    calc
      _ ≤ ‖a • (e x - z)‖ + ‖b • (e y - z)‖ := norm_add_le _ _
      _ = a * ‖e x - z‖ + b * ‖e y - z‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
          congrArg (fun r : ℝ => r * ‖z‖) hab]
  obtain ⟨v, hv, _⟩ := hnear 1 zero_lt_one
  obtain ⟨x, hx, _⟩ := h K ⟨v, hv⟩ hclosed hconv
  have hxnorm : ‖x‖ ≤ ‖z‖ := by
    by_contra hn'
    obtain ⟨y, hy, hyl⟩ := hnear (‖x‖ - ‖z‖) (by linarith)
    linarith [hx.2 y hy]
  have hbound := hg_le (e x)
  rw [e.norm_map] at hbound
  have hxK : ‖e x - z‖ ≤ 2 * (g (e x) - ‖z‖) := hx.1
  have he : ‖e x - z‖ = 0 := by
    linarith [norm_nonneg (e x - z)]
  apply hz
  exact ⟨x, sub_eq_zero.mp (norm_eq_zero.mp he)⟩
