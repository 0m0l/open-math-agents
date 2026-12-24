import OMAStatements.S_mo_391226

open OMA.S_mo_391226
open Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace

namespace OMA.P_mo_391226

lemma clip_bound (R x y : ℝ) (hR : 0 ≤ R) (hy : |y| ≤ R) (p : ℕ) :
    |clip R x ^ p - y ^ p| ≤ (p : ℝ) * R ^ (p - 1) * |x-y| := by
  have hcx : |clip R x| ≤ R := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcy : clip R y = y := by
    have hy' := abs_le.mp hy
    unfold clip
    rw [min_eq_left hy'.2, max_eq_right hy'.1]
  have hd : |clip R x - y| ≤ |x-y| := by
    calc
      _ = |clip R x - clip R y| := by rw [hcy]
      _ ≤ |min x R - min y R| := by
        unfold clip
        simpa using abs_max_sub_max_le_max (-R) (min x R) (-R) (min y R)
      _ ≤ |x-y| := by simpa using abs_min_sub_min_le_max x R y R
  calc
    _ ≤ |clip R x - y| * (p : ℝ) * max |clip R x| |y| ^ (p - 1) :=
      abs_pow_sub_pow_le _ _ _
    _ ≤ |x-y| * (p : ℝ) * R ^ (p - 1) := by
      gcongr
      exact max_le hcx hy
    _ = _ := by ring

lemma coeff_inner {d : ℕ} (f y : C(Sphere d, ℝ)) :
    coefficient f y =
      ⟪ContinuousMap.toLp 2 (surface d) ℝ y, ContinuousMap.toLp 2 (surface d) ℝ f⟫_ℝ := by
  rw [ContinuousMap.inner_toLp]
  simp [coefficient]

end OMA.P_mo_391226

open OMA.P_mo_391226

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_391226.main := by
  classical
  intro d ι Y basis hb f p hp k
  let L : C(Sphere d, ℝ) →L[ℝ] SphereL2 d := ContinuousMap.toLp 2 (surface d) ℝ
  let a : ι → ℝ := fun i => coefficient f (Y i)
  let g : Finset ι → C(Sphere d, ℝ) := fun s => ∑ i ∈ s, a i • Y i
  have ha (i : ι) : a i = ⟪basis i, L f⟫_ℝ := by
    change coefficient f (Y i) = _
    rw [hb i, coeff_inner]
  have hg (s : Finset ι) : L (g s) = ∑ i ∈ s, a i • basis i := by
    simp [g, L, hb]
  have hga (s : Finset ι) (x : Sphere d) : g s x = ∑ i ∈ s, a i * Y i x := by
    simp [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply]
  have hconv : Tendsto (fun s => L (g s)) atTop (𝓝 (L f)) := by
    have h := basis.hasSum_repr (L f)
    simpa only [HasSum, SummationFilter.unconditional_filter, HilbertBasis.repr_apply_apply, hg, ← ha] using h
  have htail (s : Finset ι) : tailNorm a s = ‖L (g s) - L f‖ := by
    let v := L (g s) - L f
    have hv (i : ι) : ⟪basis i, v⟫_ℝ = if i ∈ s then 0 else -(a i) := by
      have ho := orthonormal_iff_ite.mp basis.orthonormal
      dsimp [v]
      rw [inner_sub_right, hg, ← ha]
      simp [inner_sum, inner_smul_right, ho]
      split_ifs <;> simp_all
    have h := basis.tsum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at h
    have hs : (∑' i, (if i ∈ s then 0 else a i ^ 2)) = ‖v‖ ^ 2 := by
      rw [← h]
      congr 1
      funext i
      rw [real_inner_comm (basis i) v, hv]
      split_ifs <;> ring
    unfold tailNorm
    rw [hs, Real.sqrt_sq (norm_nonneg v)]
  have herr (R : ℕ) (hR : ‖f‖ ≤ R) (s : Finset ι) :
      |approximation Y a p k R s - coefficient (f ^ p) (Y k)| ≤
        (p : ℝ) * (R : ℝ) ^ (p - 1) * tailNorm a s := by
    let u : C(Sphere d, ℝ) :=
      ⟨fun x => clip R (g s x) ^ p,
        ((continuous_const.max ((g s).continuous.min continuous_const))).pow p⟩
    have hu : approximation Y a p k R s = coefficient u (Y k) := by
      unfold approximation coefficient
      congr 1
      funext x
      change _ = clip R (g s x) ^ p * Y k x
      rw [hga]
    rw [hu, coeff_inner, coeff_inner, ← inner_sub_right, ← map_sub, ← hb, htail]
    have hn : ‖L (u - f ^ p)‖ ≤
        (p : ℝ) * (R : ℝ) ^ (p - 1) * ‖L (g s) - L f‖ := by
      rw [← map_sub]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(u - f ^ p).coeFn_toLp (p := 2) (surface d) (𝕜 := ℝ),
        (g s - f).coeFn_toLp (p := 2) (surface d) (𝕜 := ℝ)] with x hx hy
      change (L (u - f ^ p)) x = _ at hx
      change (L (g s - f)) x = _ at hy
      rw [hx, hy]
      change |clip R (g s x) ^ p - f x ^ p| ≤ _ * |g s x - f x|
      exact clip_bound _ _ _ (by positivity) ((f.norm_coe_le_norm x).trans hR) _
    calc
      _ ≤ ‖basis k‖ * ‖L (u - f ^ p)‖ := abs_real_inner_le_norm _ _
      _ = ‖L (u - f ^ p)‖ := by rw [basis.orthonormal.norm_eq_one, one_mul]
      _ ≤ _ := hn
  have hlim (R : ℕ) (hR : ‖f‖ ≤ R) :
      Tendsto (approximation Y a p k R) atTop (𝓝 (coefficient (f ^ p) (Y k))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hzero : Tendsto (fun s => ‖L (g s) - L f‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hconv)
    have hbnd : Tendsto (fun s => (p : ℝ) * (R : ℝ) ^ (p - 1) * ‖L (g s) - L f‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hzero
    refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hbnd
    simpa only [Real.dist_eq, htail] using herr R hR s
  constructor
  · intro R hR
    exact ⟨hlim R hR, herr R hR⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖f‖
    apply (tendsto_const_nhds (x := coefficient (f ^ p) (Y k))).congr'
    filter_upwards [eventually_ge_atTop N] with R hNR
    exact (hlim R (hN.trans (by exact_mod_cast hNR))).limUnder_eq.symm
