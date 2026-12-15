import OMAStatements.S_mo_391226
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.Compact

open Filter MeasureTheory OMA.S_mo_391226
open scoped BigOperators ENNReal NNReal Topology

namespace OMA.S_mo_391226

private theorem clip_bounds {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clip R x| ≤ R := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_right _ _)⟩

private theorem clip_eq {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  rw [clip, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private theorem clippedPower_lipschitz (R : ℝ≥0) (p : ℕ) :
    LipschitzWith ((p : ℝ≥0) * R ^ (p - 1)) (fun x : ℝ => (clip R x) ^ p) := by
  have hclip : LipschitzWith 1 (clip (R : ℝ)) := by
    change LipschitzWith 1 (fun x : ℝ => max (-(R : ℝ)) (min x (R : ℝ)))
    exact (LipschitzWith.id.min_const (R : ℝ)).const_max (-(R : ℝ))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
  calc
    |clip R x ^ p - clip R y ^ p| ≤
        |clip R x - clip R y| * p * max |clip R x| |clip R y| ^ (p - 1) :=
      abs_pow_sub_pow_le (clip R x) (clip R y) p
    _ ≤ |x - y| * p * (R : ℝ) ^ (p - 1) := by
      have hd := hclip.dist_le_mul x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
      gcongr
      exact max_le (clip_bounds R.coe_nonneg x) (clip_bounds R.coe_nonneg y)
    _ = (p * (R : ℝ) ^ (p - 1)) * |x - y| := by ring

private theorem coefficient_eq_inner {d : ℕ} (f y : C(Sphere d, ℝ)) :
    coefficient f y =
      inner ℝ (ContinuousMap.toLp 2 (surface d) ℝ y) (ContinuousMap.toLp 2 (surface d) ℝ f) := by
  simpa [coefficient] using (ContinuousMap.inner_toLp (surface d) y f).symm

end OMA.S_mo_391226

theorem OMA.solution : type_of% @OMA.S_mo_391226.main := by
  classical
  intro d ι Y basis hY f p hp k
  let L : C(Sphere d, ℝ) →L[ℝ] SphereL2 d := ContinuousMap.toLp 2 (surface d) ℝ
  let a : ι → ℝ := fun i => coefficient f (Y i)
  let partialSum (s : Finset ι) : C(Sphere d, ℝ) := ∑ i ∈ s, a i • Y i
  have hLY (i : ι) : L (Y i) = basis i := (hY i).symm
  have ha (i : ι) : basis.repr (L f) i = a i := by
    rw [basis.repr_apply_apply, hY]
    exact (coefficient_eq_inner f (Y i)).symm
  have hs : Tendsto (fun s => L (partialSum s)) atTop (𝓝 (L f)) := by
    have h := basis.hasSum_repr (L f)
    change Tendsto (fun s : Finset ι => ∑ i ∈ s, basis.repr (L f) i • basis i)
      atTop (𝓝 (L f)) at h
    simpa only [partialSum, map_sum, map_smul, ha, hY] using h
  have tail_eq (s : Finset ι) : ‖L (partialSum s) - L f‖ = tailNorm a s := by
    let w := basis.repr (L (partialSum s) - L f)
    have hw (i : ι) : w i = (if i ∈ s then a i else 0) - a i := by
      change basis.repr (L (partialSum s) - L f) i = _
      simp only [partialSum, map_sub, map_sum, map_smul, lp.coeFn_sub, Pi.sub_apply,
        ha, hLY, basis.repr_self, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hw_sq : ‖w‖ ^ 2 = ∑' i, if i ∈ s then 0 else a i ^ 2 := by
      calc
        ‖w‖ ^ 2 = ∑' i, ‖w i‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
        _ = ∑' i, if i ∈ s then 0 else a i ^ 2 := by
          congr 1
          funext i
          by_cases hi : i ∈ s <;> simp [hw, hi]
    rw [tailNorm, ← hw_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (basis.repr.norm_map _).symm
  have converges (R : ℕ) (hR : ‖f‖ ≤ R) :
      Tendsto (approximation Y a p k R) atTop (𝓝 (coefficient (f ^ p) (Y k))) ∧
      ∀ s : Finset ι, |approximation Y a p k R s - coefficient (f ^ p) (Y k)| ≤
        (p : ℝ) * (R : ℝ) ^ (p - 1) * tailNorm a s := by
    let Q : C(ℝ, ℝ) := ⟨fun x => (clip R x) ^ p,
      (clippedPower_lipschitz (R : ℝ≥0) p).continuous⟩
    have hQ : LipschitzWith ((p : ℝ≥0) * (R : ℝ≥0) ^ (p - 1)) Q :=
      clippedPower_lipschitz (R : ℝ≥0) p
    have hQ0 : Q 0 = 0 := by
      change (clip (R : ℝ) 0) ^ p = 0
      rw [clip_eq (by simp), zero_pow hp.ne']
    have hcomp (g : C(Sphere d, ℝ)) : L (Q.comp g) = hQ.compLp hQ0 (L g) := by
      apply Lp.ext
      filter_upwards [(Q.comp g).coeFn_toLp (p := 2) (𝕜 := ℝ) (surface d),
        g.coeFn_toLp (p := 2) (𝕜 := ℝ) (surface d),
        hQ.coeFn_compLp hQ0 (L g)] with x hleft hx hright
      exact hleft.trans (hright.trans (congrArg Q hx)).symm
    have hpow : Q.comp f = f ^ p := by
      ext x
      change (clip R (f x)) ^ p = (f ^ p) x
      rw [clip_eq ((Real.norm_eq_abs (f x)) ▸ (f.norm_coe_le_norm x).trans hR)]
      simp
    have hsQ : Tendsto (fun s => L (Q.comp (partialSum s))) atTop
        (𝓝 (L (f ^ p))) := by
      have ht := ((hQ.continuous_compLp hQ0).tendsto (L f)).comp hs
      change Tendsto (fun s => hQ.compLp hQ0 (L (partialSum s))) atTop
        (𝓝 (hQ.compLp hQ0 (L f))) at ht
      simpa only [← hcomp, hpow] using ht
    have hcoeff (s : Finset ι) :
        coefficient (Q.comp (partialSum s)) (Y k) = approximation Y a p k R s := by
      simp [coefficient, approximation, Q, partialSum, smul_eq_mul]
      rfl
    have hc : Continuous (fun v : SphereL2 d => inner ℝ (L (Y k)) v) :=
      continuous_const.inner continuous_id
    constructor
    · rw [coefficient_eq_inner]
      apply ((hc.tendsto (L (f ^ p))).comp hsQ).congr'
      exact Eventually.of_forall fun s =>
        (coefficient_eq_inner (Q.comp (partialSum s)) (Y k)).symm.trans (hcoeff s)
    · intro s
      have hk : ‖L (Y k)‖ = 1 := by
        change ‖ContinuousMap.toLp 2 (surface d) ℝ (Y k)‖ = 1
        rw [← hY]
        exact basis.orthonormal.norm_eq_one k
      rw [← hcoeff s, coefficient_eq_inner, coefficient_eq_inner, ← inner_sub_right]
      calc
        _ ≤ ‖L (Q.comp (partialSum s)) - L (f ^ p)‖ := by
          simpa only [Real.norm_eq_abs, hk, one_mul] using
            (norm_inner_le_norm (𝕜 := ℝ) (L (Y k)) (L (Q.comp (partialSum s)) - L (f ^ p)))
        _ ≤ _ := by
          rw [← hpow, hcomp, hcomp, ← tail_eq s]
          simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow] using
            hQ.norm_compLp_sub_le hQ0 (L (partialSum s)) (L f)
  refine ⟨converges, ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖f‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR
  exact (converges R (hR₀.le.trans (Nat.cast_le.mpr hR))).1.limUnder_eq.symm
