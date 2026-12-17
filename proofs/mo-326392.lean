import OMAStatements.S_mo_326392
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hsa heig hne q hq
  have hpow : ∀ n : ℕ, ∀ x y, inner 𝕜 ((T ^ n) x) y = inner 𝕜 x ((T ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, ContinuousLinearMap.mul_apply, ih, hsa, ← ContinuousLinearMap.mul_apply,
        ← pow_succ, pow_succ', ContinuousLinearMap.mul_apply]
  have hb : ∀ n : ℕ, ∀ i, (T ^ n) (b i) = eig i ^ n • b i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [pow_succ, ContinuousLinearMap.mul_apply, heig, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hc : ∀ i, inner 𝕜 (b i) q = 0 := by
    intro i
    by_contra hci
    set c : ℝ := ‖inner 𝕜 (b i) q‖ with hcdef
    have hc0 : 0 < c := norm_pos_iff.mpr hci
    set e : ℝ := ‖eig i‖ with hedef
    have he0 : 0 < e := norm_pos_iff.mpr (hne i)
    have hle : ∀ n : ℕ, e ^ n * c ≤ ‖(T ^ n) q‖ := by
      intro n
      have h1 : inner 𝕜 (b i) ((T ^ n) q) = (starRingEnd 𝕜) (eig i ^ n) * inner 𝕜 (b i) q := by
        rw [← hpow, hb, inner_smul_left]
      have h2 : ‖inner 𝕜 (b i) ((T ^ n) q)‖ ≤ ‖(T ^ n) q‖ := by
        have := norm_inner_le_norm (𝕜 := 𝕜) (b i) ((T ^ n) q)
        rwa [b.orthonormal.1 i, one_mul] at this
      rw [h1, norm_mul, RCLike.norm_conj, norm_pow] at h2
      exact h2
    have hlow : Tendsto (fun n : ℕ => e * c ^ (1 / (n : ℝ))) atTop (𝓝 (e * 1)) := by
      apply Tendsto.const_mul
      have h3 := ((continuous_const.rpow continuous_id (fun _ => Or.inl hc0.ne')).tendsto 0).comp
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [Function.comp_def] using h3
    have hev : ∀ᶠ n : ℕ in atTop, e * c ^ (1 / (n : ℝ)) ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h4 := Real.rpow_le_rpow (by positivity) (hle n) (by positivity : (0:ℝ) ≤ 1 / (n:ℝ))
      rw [Real.mul_rpow (by positivity) hc0.le, one_div,
        Real.pow_rpow_inv_natCast he0.le (by omega)] at h4
      rw [one_div]
      exact h4
    have := le_of_tendsto_of_tendsto hlow hq hev
    linarith
  apply b.repr.injective
  rw [map_zero]
  ext i
  rw [b.repr_apply_apply, hc i]
  rfl
