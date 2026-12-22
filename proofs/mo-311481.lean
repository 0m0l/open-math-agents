import OMAStatements.S_mo_311481
import Mathlib

open OMA.S_mo_311481 Filter MeasureTheory Set
open scoped ContDiff Topology Pointwise

namespace OMA.Splitting
abbrev RN (n : ℕ) := Fin n → ℝ
noncomputable abbrev L (n : ℕ) (E : Type) [NormedAddCommGroup E] := Lp E 2 (volume : Measure (RN n))

def HasWeakPartial {n : ℕ} (u v : L n ℝ) (i : Fin n) : Prop :=
  ∀ φ : RN n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = - ∫ x, v x * φ x

abbrev H1 (n : ℕ) := {u : L n ℝ × (Fin n → L n ℝ) // ∀ i, HasWeakPartial u.1 (u.2 i) i}
def Nonnegative {n : ℕ} (u : H1 n) : Prop := ∀ᵐ x ∂volume, 0 ≤ u.1.1 x

noncomputable def shift {n : ℕ} {E : Type} [NormedAddCommGroup E] (a : RN n) (u : L n E) : L n E :=
  Lp.compMeasurePreserving (fun x => x + a) (measurePreserving_add_right volume a) u

lemma shift_ae {n : ℕ} {E : Type} [NormedAddCommGroup E] (a : RN n) (u : L n E) :
    (shift a u : RN n → E) =ᵐ[volume] fun x => u (x + a) := Lp.coeFn_compMeasurePreserving _ _

lemma shift_zero {n : ℕ} {E : Type} [NormedAddCommGroup E] (u : L n E) : shift 0 u = u := by
  apply Lp.ext
  simpa using shift_ae 0 u

lemma shift_cont {n : ℕ} {E : Type} [NormedAddCommGroup E] (u : L n E) : Continuous fun a => shift a u := by
  rw [continuous_iff_continuousAt]
  intro a
  let move (b : RN n) : C(RN n, RN n) := ⟨fun x => x + b, continuous_id.add continuous_const⟩
  have hm : Continuous move := ContinuousMap.continuous_of_continuous_uncurry move (continuous_snd.add continuous_fst)
  exact tendsto_const_nhds.compMeasurePreservingLp hm.continuousAt (measurePreserving_add_right volume) (measurePreserving_add_right volume a) (by norm_num)

noncomputable def pair {n : ℕ} (v : L n ℝ) : L n ℝ →L[ℝ] ℝ := innerSL ℝ v

lemma pair_test {n : ℕ} (u : L n ℝ) {φ : RN n → ℝ} (hm : MemLp φ 2 volume) :
    pair (hm.toLp φ) u = ∫ x, u x * φ x := by
  simp only [pair, innerSL_apply_apply, L2.inner_def, Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx, mul_comm]

lemma pair_shift {n : ℕ} (u : L n ℝ) (a : RN n) {φ : RN n → ℝ} (hm : MemLp φ 2 volume) :
    pair (hm.toLp φ) (shift a u) = ∫ x, u x * φ (x - a) := by
  rw [pair_test]
  calc
    _ = ∫ x, u (x + a) * φ x := by
      apply integral_congr_ae
      filter_upwards [shift_ae a u] with x hx
      rw [hx]
    _ = _ := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x => u x * φ (x - a)) a)

lemma shift_test_deriv {n : ℕ} (u : L n ℝ) (e : RN n) {φ : RN n → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u x * φ (x - s • e))
      (∫ x, u x * (-(fderiv ℝ φ (x - t • e) e))) t := by
  have hd (x : RN n) (s : ℝ) : HasDerivAt (fun r : ℝ => u x * φ (x - r • e))
      (u x * (-(fderiv ℝ φ (x - s • e) e))) s := by
    have h1 : HasDerivAt (fun r : ℝ => x - r • e) (-e) s := by
      change HasDerivAt ((fun _ : ℝ => x) - fun r : ℝ => r • e) (-e) s
      simpa only [zero_sub, id_eq, one_smul] using (hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const e)
    simpa only [Function.comp_apply, map_neg] using (((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).const_mul (u x))
  have hfd : Continuous (fderiv ℝ φ) := hc.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ φ x‖) := (hs.fderiv ℝ).norm
  obtain ⟨z, hb⟩ := hfd.norm.exists_forall_ge_of_hasCompactSupport hcs
  let S := tsupport φ + (fun s : ℝ => s • e) '' Metric.closedBall t 1
  have hS : IsCompact S := IsCompact.add (show IsCompact (tsupport φ) from hs)
    ((isCompact_closedBall t 1).image (continuous_id.smul continuous_const))
  have hi : Integrable (S.indicator (fun x => ‖u x‖ * (‖fderiv ℝ φ z‖ * ‖e‖))) := by
    rw [integrable_indicator_iff hS.measurableSet]
    exact ((((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hS).norm).mul_const _
  have hmeas (s : ℝ) : AEStronglyMeasurable (fun x => u x * φ (x - s • e)) volume :=
    (Lp.aestronglyMeasurable u).mul ((hc.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
  have hmeas' : AEStronglyMeasurable (fun x => u x * (-(fderiv ℝ φ (x - t • e) e))) volume :=
    (Lp.aestronglyMeasurable u).mul ((hfd.clm_apply continuous_const |>.comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable)
  have hint : Integrable (fun x => u x * φ (x - t • e)) := by
    have h := (hc.continuous.memLp_of_hasCompactSupport (p := (2 : ENNReal)) (μ := volume) hs).comp_measurePreserving (measurePreserving_sub_right volume (t • e))
    exact (Lp.memLp u).integrable_mul h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s x => u x * (-(fderiv ℝ φ (x - s • e) e))) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall hmeas) hint hmeas' ?_ hi (Eventually.of_forall fun x s _ => hd x s)).2
  refine Eventually.of_forall fun x s hst => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) (norm_nonneg _)
  · have hxs : x - s • e ∉ tsupport φ := by
      intro hm
      apply hx
      exact ⟨x - s • e, hm, s • e, ⟨s, Metric.ball_subset_closedBall hst, rfl⟩, sub_add_cancel _ _⟩
    simp [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hxs]

lemma shift_deriv {n : ℕ} (u v : L n ℝ) (i : Fin n) (hw : HasWeakPartial u v i) :
    HasDerivAt (fun t : ℝ => shift (t • Pi.single i 1) u) v 0 := by
  let e : RN n := Pi.single i 1
  let A (t : ℝ) := shift (t • e) u
  let B (t : ℝ) := shift (t • e) v
  have hBc : Continuous B := (shift_cont v).comp (continuous_id.smul continuous_const)
  have hA (t : ℝ) : A t = u + ∫ s in (0 : ℝ)..t, B s := by
    have htest (φ : RN n → ℝ) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
        pair ((hc.continuous.memLp_of_hasCompactSupport hs : MemLp φ 2 volume).toLp φ) (A t) =
        pair ((hc.continuous.memLp_of_hasCompactSupport hs : MemLp φ 2 volume).toLp φ) (u + ∫ s in (0 : ℝ)..t, B s) := by
      let hm : MemLp φ 2 volume := hc.continuous.memLp_of_hasCompactSupport hs
      let P := pair (hm.toLp φ)
      have hder (s : ℝ) : HasDerivAt (fun r => P (A r)) (P (B s)) s := by
        have heq (x : RN n) : (fderiv ℝ (fun y => φ (y - s • e)) x) e = (fderiv ℝ φ (x - s • e)) e := by
          have hi : HasFDerivAt (fun y : RN n => y - s • e) (ContinuousLinearMap.id ℝ (RN n)) x := (hasFDerivAt_id x).sub_const _
          exact congrArg (fun D : RN n →L[ℝ] ℝ => D e) (((hc.differentiable (by simp) _).hasFDerivAt.comp x hi).fderiv)
        have hcs : HasCompactSupport (fun x => φ (x - s • e)) := by
          simp only [sub_eq_add_neg]
          exact hs.comp_homeomorph (Homeomorph.addRight (-(s • e)))
        have hw' := hw (fun x => φ (x - s • e)) (hc.comp (contDiff_id.sub contDiff_const)) hcs
        change (∫ x, u x * (fderiv ℝ (fun y => φ (y - s • e)) x) e) = -(∫ x, v x * φ (x - s • e)) at hw'
        simp only [heq] at hw'
        have hform (r : ℝ) : P (A r) = ∫ x, u x * φ (x - r • e) := pair_shift u _ hm
        simp only [hform, show P (B s) = ∫ x, v x * φ (x - s • e) from pair_shift v _ hm]
        simpa only [mul_neg, integral_neg, hw', neg_neg] using shift_test_deriv u e hc hs s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
        ((P.continuous.comp hBc).intervalIntegrable 0 t)
      change P (A t) = P (u + ∫ s in (0 : ℝ)..t, B s)
      rw [map_add, ← P.intervalIntegral_comp_comm (hBc.intervalIntegrable 0 t), hftc]
      have hzero : A 0 = u := by simp [A, shift_zero]
      rw [hzero]
      ring
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro φ hc hs
    simpa only [pair_test, smul_eq_mul, mul_comm] using htest φ hc hs
  change HasDerivAt A v 0
  rw [show A = (fun t => u + ∫ s in (0 : ℝ)..t, B s) from funext hA]
  have hi := intervalIntegral.integral_hasDerivAt_right (hBc.intervalIntegrable 0 0)
    hBc.stronglyMeasurable.stronglyMeasurableAtFilter hBc.continuousAt
  have hbzero : B 0 = v := by simp [B, shift_zero]
  simpa only [hbzero] using hi.const_add u

lemma deriv_shift {n : ℕ} (u v : L n ℝ) (i : Fin n)
    (hw : HasDerivAt (fun t : ℝ => shift (t • Pi.single i 1) u) v 0) :
    HasWeakPartial u v i := by
  intro φ hc hs
  let e : RN n := Pi.single i 1
  have hm : MemLp φ 2 volume := hc.continuous.memLp_of_hasCompactSupport hs
  let P := pair (hm.toLp φ)
  have h₁ := P.hasFDerivAt.comp_hasDerivAt 0 hw
  have heq (t : ℝ) : P (shift (t • e) u) = ∫ x, u x * φ (x - t • e) := pair_shift u _ hm
  have h₂ := shift_test_deriv u e hc hs 0
  have h₃ : HasDerivAt (fun t : ℝ => ∫ x, u x * φ (x - t • e)) (P v) 0 := by
    change HasDerivAt (fun t : ℝ => P (shift (t • e) u)) (P v) 0 at h₁
    simpa only [heq] using h₁
  have he := h₂.unique h₃
  have hp : P v = ∫ x, v x * φ x := pair_test v hm
  simp only [zero_smul, sub_zero, mul_neg, integral_neg, hp] at he
  exact neg_eq_iff_eq_neg.mp he

lemma ext_H1 {n : ℕ} (u v : H1 n) (h : u.1.1 = v.1.1) : u = v := by
  apply Subtype.ext
  apply Prod.ext h
  funext i
  exact (shift_deriv _ _ i (u.2 i)).unique (shift_deriv _ _ i (h ▸ v.2 i))

lemma slp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    slope f 0 = fun t => t⁻¹ • (f t - f 0) := by
  funext t
  change (t - 0)⁻¹ • (f t - f 0) = t⁻¹ • (f t - f 0)
  rw [sub_zero]

lemma vanish {n : ℕ} (e : RN n) (u v : L n ℝ) (hu : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hd : HasDerivAt (fun t : ℝ => shift (t • e) u) v 0) : ∀ᵐ x ∂volume, u x = 0 → v x = 0 := by
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (shift (t • e) u - u)) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [slp, zero_smul, shift_zero] using hd.tendsto_slope
  have oneSide (s : ℝ) (hs : s ≠ 0) : ∀ᵐ x ∂volume, u x = 0 → 0 ≤ s * v x := by
    let a (k : ℕ) : ℝ := s * (1 / ((k : ℝ) + 1))
    have ha (k : ℕ) : a k ≠ 0 := by
      have hp : 0 < (1 / ((k : ℝ) + 1)) := by positivity
      exact mul_ne_zero hs hp.ne'
    have hat : Tendsto a atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa [a, one_div] using (tendsto_const_nhds (x := s)).mul (tendsto_inv_atTop_zero.comp h)
      · exact Eventually.of_forall ha
    obtain ⟨m, _, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp (hlim.comp hat)).exists_seq_tendsto_ae
    have hq (k : ℕ) : ∀ᵐ x ∂volume, u x = 0 → 0 ≤ s * ((a k)⁻¹ • (shift (a k • e) u - u) : L n ℝ) x := by
      have hsh := (measurePreserving_add_right volume (a k • e)).quasiMeasurePreserving.ae hu
      filter_upwards [Lp.coeFn_smul (a k)⁻¹ (shift (a k • e) u - u),
        Lp.coeFn_sub (shift (a k • e) u) u, shift_ae (a k • e) u, hsh] with x h1 h2 h3 h4 hx
      simp only [h1, h2, h3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hx, sub_zero]
      rw [← mul_assoc]
      have hs' : s * (a k)⁻¹ = (k : ℝ) + 1 := by
        simp only [a, one_div, mul_inv_rev, inv_inv]
        rw [mul_comm ((k : ℝ) + 1) s⁻¹, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      rw [hs']
      exact mul_nonneg (by positivity) h4
    filter_upwards [ae_all_iff.mpr hq, hm'] with x hx hx' hzero
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((tendsto_const_nhds (x := s)).mul hx') (fun k => hx (m k) hzero)
  filter_upwards [oneSide 1 one_ne_zero, oneSide (-1) (by norm_num)] with x hx hy h0
  have h1 := hx h0
  have h2 := hy h0
  linarith

lemma norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  simpa only [L2.inner_def, Real.inner_apply, pow_two] using (real_inner_self_eq_norm_sq u).symm

lemma dom_zero {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → Lp ℝ 2 μ) {F : ι → α → ℝ} (hF : ∀ i, (f i : α → ℝ) =ᵐ[μ] F i)
    {b : α → ℝ} (hb : MemLp b 2 μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖b x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hint : Integrable (fun x => ‖b x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have haux : Tendsto (fun i => ∫ x, F i x ^ 2 ∂μ) l (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖b x‖ ^ 2) ?_ ?_ hint ?_
    · exact Eventually.of_forall fun i => ((Lp.aestronglyMeasurable (f i)).congr (hF i)).pow 2
    · filter_upwards [hbound] with i hi
      filter_upwards [hi] with x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · filter_upwards [ht] with x hx
      simpa using hx.pow 2
  have he (i : ι) : (∫ x, F i x ^ 2 ∂μ) = ‖f i‖ ^ 2 := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hF i] with x hx
    rw [hx]
  simp only [he, integral_zero] at haux
  have hn := (Real.continuous_sqrt.tendsto 0).comp haux
  have hs (i : ι) : √(‖f i‖ ^ 2) = ‖f i‖ := Real.sqrt_sq (norm_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, hs, Real.sqrt_zero] using hn

lemma quotient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : NNReal} {P : E → ℝ} (hl : LipschitzWith K P) (a b : E) {t : ℝ} (hn : t ≠ 0) :
    ‖t⁻¹ • (P (a + t • b) - P a)‖ ≤ (K : ℝ) * ‖b‖ := by
  have hd := hl.dist_le_mul (a + t • b) a
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at hd
  rw [norm_smul, norm_inv]
  calc
    _ ≤ ‖t‖⁻¹ * ((K : ℝ) * (‖t‖ * ‖b‖)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by field_simp [norm_ne_zero_iff.mpr hn]

lemma point_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : NNReal} {P : E → ℝ} (hl : LipschitzWith K P) {a b : E} {c : ℝ}
    (hc : HasDerivAt (fun t : ℝ => P (a + t • b)) c 0) : ‖c‖ ≤ (K : ℝ) * ‖b‖ := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (P (a + t • b) - P a)) (𝓝[≠] 0) (𝓝 c) := by
    simpa only [slp, zero_smul, add_zero] using hc.tendsto_slope
  apply le_of_tendsto hs.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact quotient_bound hl a b ht

set_option maxHeartbeats 1000000 in
lemma chain_path {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : NNReal} {P : E → ℝ} (hl : LipschitzWith K P) (h0 : P 0 = 0)
    {A : ℝ → Lp E 2 μ} {v : Lp E 2 μ} (hA : HasDerivAt A v 0)
    {w : α → ℝ} (hw : MemLp w 2 μ)
    (hpoint : ∀ᵐ x ∂μ, HasDerivAt (fun t : ℝ => P (A 0 x + t • v x)) (w x) 0) :
    HasDerivAt (fun t => hl.compLp h0 (A t)) (hw.toLp w) 0 := by
  let B (t : ℝ) := A 0 + t • v
  let N : Lp E 2 μ → Lp ℝ 2 μ := hl.compLp h0
  have hB : HasDerivAt B v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (A 0)
  have hB0 : B 0 = A 0 := by simp [B]
  have hLin : HasDerivAt (fun t => N (B t)) (hw.toLp w) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    simp only [slp, hB0]
    refine tendsto_of_sub_tendsto_zero (hw.toLp w) (tendsto_const_nhds (x := hw.toLp w)) ?_
    let F (t : ℝ) (x : α) := t⁻¹ • (P (A 0 x + t • v x) - P (A 0 x)) - w x
    have hF (t : ℝ) : ((t⁻¹ • (N (B t) - N (A 0)) - hw.toLp w : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] F t := by
      filter_upwards [Lp.coeFn_sub (t⁻¹ • (N (B t) - N (A 0))) (hw.toLp w),
        Lp.coeFn_smul t⁻¹ (N (B t) - N (A 0)), Lp.coeFn_sub (N (B t)) (N (A 0)),
        hl.coeFn_compLp h0 (B t), hl.coeFn_compLp h0 (A 0), Lp.coeFn_add (A 0) (t • v),
        Lp.coeFn_smul t v, hw.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8
      change (N (B t)) x = (P ∘ (B t : α → E)) x at h4
      change (N (A 0)) x = (P ∘ (A 0 : α → E)) x at h5
      change (B t) x = _ at h6
      simp only [F, h1, h2, h3, h4, h5, h6, h7, h8, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    refine dom_zero _ hF (((Lp.memLp v).norm).const_mul (2 * (K : ℝ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hpoint] with x hx
      have hnon : 0 ≤ 2 * (K : ℝ) * ‖v x‖ := by positivity
      change ‖t⁻¹ • (P (A 0 x + t • v x) - P (A 0 x)) - w x‖ ≤ ‖2 * (K : ℝ) * ‖v x‖‖
      rw [Real.norm_of_nonneg hnon]
      calc
        _ ≤ ‖t⁻¹ • (P (A 0 x + t • v x) - P (A 0 x))‖ + ‖w x‖ := norm_sub_le _ _
        _ ≤ (K : ℝ) * ‖v x‖ + (K : ℝ) * ‖v x‖ := add_le_add (quotient_bound hl (A 0 x) (v x) ht) (point_deriv_bound hl hx)
        _ = _ := by ring
    · filter_upwards [hpoint] with x hx
      have hs := hx.tendsto_slope.sub (tendsto_const_nhds (x := w x))
      simpa only [F, slp, zero_smul, add_zero, sub_self] using hs
  have hdiff := hA.sub hB
  have hdiff' : Tendsto (fun t : ℝ => t⁻¹ • (A t - B t)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [slp, hB0, sub_self, Pi.sub_apply, sub_zero] using hdiff.tendsto_slope
  have herr : Tendsto (fun t : ℝ => t⁻¹ • (N (A t) - N (B t))) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => (K : ℝ) * ‖t⁻¹ • (A t - B t)‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := (K : ℝ))).mul hdiff'.norm
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
    simpa only [norm_smul, mul_left_comm] using mul_le_mul_of_nonneg_left (hl.norm_compLp_sub_le h0 (A t) (B t)) (norm_nonneg t⁻¹)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hl' := herr.add hLin.tendsto_slope
  simp only [slp, hB0, zero_add] at hl' ⊢
  convert hl' using 1
  funext t
  rw [← smul_add, sub_add_sub_cancel]

abbrev T := ℝ × ℝ × ℝ

def C : Set T := {x | ‖x‖ ≤ 2 * (x.1 + x.2.1 + x.2.2)}
def D : Set T := C \ {0}
def Pos : Set T := {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}

@[local simp] theorem proj₁s (c : ℝ) (x : T) : (c • x).1 = c * x.1 := rfl
@[local simp] theorem proj₂s (c : ℝ) (x : T) : (c • x).2.1 = c * x.2.1 := rfl
@[local simp] theorem proj₃s (c : ℝ) (x : T) : (c • x).2.2 = c * x.2.2 := rfl
@[local simp] theorem proj₁a (x y : T) : (x + y).1 = x.1 + y.1 := rfl
@[local simp] theorem proj₂a (x y : T) : (x + y).2.1 = x.2.1 + y.2.1 := rfl
@[local simp] theorem proj₃a (x y : T) : (x + y).2.2 = x.2.2 + y.2.2 := rfl

lemma pos_mem_C {x : T} (hx : x ∈ Pos) : ‖x‖ ≤ x.1 + x.2.1 + x.2.2 := by
  obtain ⟨h1, h2, h3⟩ := hx
  simp only [Prod.norm_def, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, Real.norm_of_nonneg h3, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma pos_subset : Pos ⊆ C := by
  intro x hx
  exact le_trans (pos_mem_C hx) (by linarith [pos_mem_C hx, norm_nonneg x])

lemma pos_nhds {x : T} (hx : x ∈ Pos) (h0 : x ≠ 0) : C ∈ 𝓝 x := by
  have hopen : IsOpen {x : T | ‖x‖ < 2 * (x.1 + x.2.1 + x.2.2)} :=
    isOpen_lt continuous_norm (continuous_const.mul ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd))
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · change ‖x‖ < 2 * (x.1 + x.2.1 + x.2.2)
    linarith [pos_mem_C hx, norm_pos_iff.mpr h0]
  · intro y hy
    exact le_of_lt (show ‖y‖ < 2 * (y.1 + y.2.1 + y.2.2) from hy)

lemma closed_C : IsClosed C := isClosed_le continuous_norm
  (continuous_const.mul ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd))

lemma convex_D : Convex ℝ D := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx, hx0⟩ := hx
  obtain ⟨hy, hy0⟩ := hy
  change ‖x‖ ≤ 2 * (x.1 + x.2.1 + x.2.2) at hx
  change ‖y‖ ≤ 2 * (y.1 + y.2.1 + y.2.2) at hy
  have hxp : 0 < x.1 + x.2.1 + x.2.2 := by linarith [norm_pos_iff.mpr (show x ≠ 0 from hx0)]
  have hyp : 0 < y.1 + y.2.1 + y.2.2 := by linarith [norm_pos_iff.mpr (show y ≠ 0 from hy0)]
  constructor
  · change ‖a • x + b • y‖ ≤ 2 * (_ + _ + _)
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, proj₁s, proj₂s, proj₃s, proj₁a, proj₂a, proj₃a]
    nlinarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · change a • x + b • y ≠ 0
    intro h
    have h' := congrArg (fun z : T => z.1 + z.2.1 + z.2.2) h
    simp only [proj₁s, proj₂s, proj₃s, proj₁a, proj₂a, proj₃a, Prod.fst_zero, Prod.snd_zero, add_zero] at h'
    have he : a * (x.1 + x.2.1 + x.2.2) + b * (y.1 + y.2.1 + y.2.2) = 0 := by linarith only [h']
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      simp [this] at he
      linarith
    · exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha' hxp) (mul_nonneg hb hyp.le))) he

lemma smul_D {x : T} (hx : x ∈ D) {c : ℝ} (hc : 0 < c) : c • x ∈ D := by
  rcases hx with ⟨hx, hx0⟩
  change ‖x‖ ≤ 2 * (x.1 + x.2.1 + x.2.2) at hx
  constructor
  · change ‖c • x‖ ≤ 2 * ((c • x).1 + (c • x).2.1 + (c • x).2.2)
    simp only [norm_smul, Real.norm_of_nonneg hc.le, proj₁s, proj₂s, proj₃s]
    nlinarith only [mul_le_mul_of_nonneg_left hx hc.le]
  · exact smul_ne_zero hc.ne' hx0

noncomputable def num (b : Bool) (x : T) : ℝ :=
  let r := x.1 + x.2.1 + x.2.2
  if b then x.2.2 * r^3 else x.2.1 * r^3 + (x.1^2 - x.2.1^2 - x.2.2^2)^2
noncomputable def den (x : T) : ℝ := (num false x)^2 + (num true x)^2
noncomputable def lift (b : Bool) (x : T) : ℝ := x.1 * num b x / √(den x)

lemma lift_zero (b : Bool) : lift b 0 = 0 := by simp [lift]

lemma den_pos {x : T} (hx : x ∈ D) : 0 < den x := by
  have hc : ‖x‖ ≤ 2 * (x.1 + x.2.1 + x.2.2) := hx.1
  have hr : 0 < x.1 + x.2.1 + x.2.2 := by linarith [norm_pos_iff.mpr (show x ≠ 0 from hx.2)]
  by_cases h : x.2.2 = 0
  · have hp : 0 < num false x := by
      simp only [num, Bool.false_eq_true, if_false, h, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      have hr' : 0 < x.1 + x.2.1 := by simpa [h] using hr
      rw [show x.2.1 * (x.1 + x.2.1)^3 + (x.1^2 - x.2.1^2)^2 =
          (x.1 + x.2.1)^2 * ((x.1 + x.2.1 - 2*x.2.1)^2 + (x.1 + x.2.1)*x.2.1) by ring]
      apply mul_pos (sq_pos_of_pos hr')
      nlinarith [sq_nonneg (x.1 + x.2.1 - (3/2:ℝ)*x.2.1), sq_pos_of_pos hr', sq_nonneg x.2.1]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
  · have ht : num true x ≠ 0 := mul_ne_zero h (pow_ne_zero _ hr.ne')
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)

lemma contDiff_num (b : Bool) : ContDiff ℝ 1 (num b) := by
  change ContDiff ℝ 1 (fun x => num b x)
  cases b <;> simp only [num, Bool.false_eq_true, if_false, if_true] <;> fun_prop

lemma contDiff_den : ContDiff ℝ 1 den := ((contDiff_num false).pow 2).add ((contDiff_num true).pow 2)

lemma contDiff_lift (b : Bool) : ContDiffOn ℝ 1 (lift b) {x | 0 < den x} := by
  have hnum : ContDiff ℝ 1 (fun x : T => x.1 * num b x) := contDiff_fst.mul (contDiff_num b)
  have hd : ContDiffOn ℝ 1 (fun x => √(den x)) {x | 0 < den x} :=
    contDiff_den.contDiffOn.sqrt (fun _ h => ne_of_gt h)
  exact hnum.contDiffOn.div hd (fun _ h => Real.sqrt_ne_zero'.mpr h)

lemma open_den : IsOpen {x | 0 < den x} := isOpen_lt continuous_const contDiff_den.continuous

lemma diff_lift (b : Bool) {x : T} (hx : x ∈ D) : DifferentiableAt ℝ (lift b) x :=
  (contDiff_lift b).differentiableOn (by norm_num) x (den_pos hx) |>.differentiableAt (open_den.mem_nhds (den_pos hx))

lemma num_smul (b : Bool) (c : ℝ) (x : T) : num b (c • x) = c^4 * num b x := by
  cases b <;> simp only [num, Bool.false_eq_true, if_false, if_true, proj₁s, proj₂s, proj₃s] <;> ring

lemma lift_homog (b : Bool) {c : ℝ} (hc : 0 < c) (x : T) : lift b (c • x) = c * lift b x := by
  have hden : den (c • x) = (c^4)^2 * den x := by simp only [den, num_smul]; ring
  rw [lift, lift, hden, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), proj₁s, num_smul]
  by_cases h : √(den x) = 0
  · simp [h]
  · field_simp [hc.ne']

lemma lift_dhomog (b : Bool) {x : T} (hx : x ∈ D) {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (lift b) (c • x) = fderiv ℝ (lift b) x := by
  let A : T →L[ℝ] T := c • ContinuousLinearMap.id ℝ T
  have h1 : HasFDerivAt (fun y => lift b (c • y)) ((fderiv ℝ (lift b) (c • x)).comp A) x :=
    (diff_lift b (smul_D hx hc)).hasFDerivAt.comp x A.hasFDerivAt
  have h2 : HasFDerivAt (fun y => lift b (c • y)) (c • fderiv ℝ (lift b) x) x := by
    rw [show (fun y => lift b (c • y)) = c • lift b from funext (lift_homog b hc)]
    exact (diff_lift b hx).hasFDerivAt.const_smul c
  apply ContinuousLinearMap.ext
  intro y
  have hh := congrArg (fun B : T →L[ℝ] ℝ => B y) (h1.unique h2)
  simpa [A, smul_eq_mul, hc.ne'] using hh

lemma lift_split {x : T} (h : x ∈ C) : x.1^2 = (lift false x)^2 + (lift true x)^2 := by
  by_cases hx : x = 0
  · simp [hx, lift_zero]
  have hd := den_pos (show x ∈ D from ⟨h,hx⟩)
  simp only [lift, div_pow, mul_pow, Real.sq_sqrt hd.le, ← add_div, ← mul_add]
  rw [← den, mul_div_cancel_right₀ _ hd.ne']

lemma lift_nonneg (b : Bool) {x : T} (hx : x ∈ Pos) : 0 ≤ lift b x := by
  obtain ⟨h1, h2, h3⟩ := hx
  cases b <;> simp only [lift, num, Bool.false_eq_true, if_false, if_true] <;> positivity

lemma lift_eq (t g h : ℝ) (ht : 0 ≤ t) (hg : 0 ≤ g) (hh : 0 ≤ h) (he : t^2 = g^2 + h^2) :
    lift false (t,g,h) = g ∧ lift true (t,g,h) = h := by
  by_cases hz : t = 0
  · have h1 : g = 0 := by nlinarith [sq_nonneg g, sq_nonneg h]
    have h2 : h = 0 := by nlinarith [sq_nonneg g, sq_nonneg h]
    simp [hz,h1,h2,lift]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  have hr : 0 < t + g + h := by linarith
  have he' : t^2 - g^2 - h^2 = 0 := by linarith
  have hn : num false (t,g,h) = g * (t+g+h)^3 := by change _ + (t^2 - g^2 - h^2)^2 = _; simp [he']
  have hm : num true (t,g,h) = h * (t+g+h)^3 := rfl
  have hden : den (t,g,h) = (t * (t+g+h)^3)^2 := by
    simp only [den, hn, hm, mul_pow, ← add_mul, ← he]
  constructor <;> simp only [lift, hden, hn, hm, Real.sqrt_sq (by positivity : 0 ≤ t * (t+g+h)^3)] <;>
    field_simp [ht'.ne', hr.ne']

lemma geom_lip (b : Bool) : ∃ K : NNReal, LipschitzOnWith K (lift b) C := by
  let R : Set T := Metric.sphere 0 1 ∩ C
  have hR : IsCompact R := (isCompact_sphere _ _).inter_right closed_C
  have hRD : R ⊆ D := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    intro h
    have hs : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
    simp [show x = 0 from h] at hs
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ (lift b) x‖) R := by
    apply ((contDiff_lift b).continuousOn_fderiv_of_isOpen open_den (by norm_num)).norm.mono
    exact fun x hx => den_pos (hRD hx)
  obtain ⟨M, hM⟩ := hR.bddAbove_image hcont
  have hbd (x : T) (hx : x ∈ D) : ‖fderiv ℝ (lift b) x‖ ≤ M := by
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    let c := ‖x‖⁻¹
    have hc : 0 < c := inv_pos.mpr hp
    have hcx : c • x ∈ R := by
      refine ⟨?_, (smul_D hx hc).1⟩
      simp [norm_smul, Real.norm_of_nonneg hc.le, c, hp.ne']
    rw [← lift_dhomog b hx hc]
    exact hM ⟨c • x, hcx, rfl⟩
  let K : NNReal := ⟨max 1 M, le_trans zero_le_one (le_max_left _ _)⟩
  have hL : LipschitzOnWith K (lift b) D := by
    apply convex_D.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => diff_lift b hx)
    intro x hx
    exact (hbd x hx).trans (le_max_right _ _)
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  have hab (z : T) (hz : z ∈ C) : ‖lift b z‖ ≤ ‖z‖ := by
    apply le_trans _ (norm_fst_le z)
    simp only [Real.norm_eq_abs, ← sq_le_sq]
    have he := lift_split hz
    cases b <;> nlinarith only [he, sq_nonneg (lift false z), sq_nonneg (lift true z)]
  by_cases h0 : x = 0
  · subst x
    rw [dist_comm (lift b 0), dist_comm (0 : T), lift_zero, dist_zero_right, dist_zero_right]
    exact (hab y hy).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  by_cases h1 : y = 0
  · subst y
    rw [lift_zero, dist_zero_right, dist_zero_right]
    exact (hab x hx).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  exact lipschitzOnWith_iff_dist_le_mul.mp hL x ⟨hx,h0⟩ y ⟨hy,h1⟩

lemma extend_lift (b : Bool) : ∃ (P : T → ℝ) (K : NNReal), LipschitzWith K P ∧ P 0 = 0 ∧
    EqOn (lift b) P C ∧ ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ P x ∧ ContinuousAt (fderiv ℝ P) x := by
  obtain ⟨K, hK⟩ := geom_lip b
  obtain ⟨P, hP, hEq⟩ := hK.extend_real
  refine ⟨P, K, hP, (hEq (pos_subset (by simp [Pos]))).symm.trans (lift_zero b), hEq, ?_⟩
  intro x hx h0
  let S := interior C ∩ {y | 0 < den y}
  have hS : IsOpen S := isOpen_interior.inter open_den
  have hxS : x ∈ S := ⟨mem_interior_iff_mem_nhds.mpr (pos_nhds hx h0), den_pos ⟨pos_subset hx,h0⟩⟩
  have hPc : ContDiffOn ℝ 1 P S := ((contDiff_lift b).mono inter_subset_right).congr (fun y hy => (hEq (interior_subset hy.1)).symm)
  exact ⟨(hPc.contDiffAt (hS.mem_nhds hxS)).differentiableAt (by norm_num),
    (hPc.continuousOn_fderiv_of_isOpen hS (by norm_num)).continuousAt (hS.mem_nhds hxS)⟩

noncomputable def pack {n : ℕ} : (L n ℝ × L n ℝ × L n ℝ) →L[ℝ] L n T :=
  ((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).compLpL 2 volume).comp (ContinuousLinearMap.fst ℝ _ _) +
  (((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).compLpL 2 volume).comp
    ((((ContinuousLinearMap.inl ℝ ℝ ℝ).compLpL 2 volume).comp (ContinuousLinearMap.fst ℝ _ _) +
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).compLpL 2 volume).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)))

lemma pack_ae {n : ℕ} (u v w : L n ℝ) : (pack (u,v,w) : RN n → T) =ᵐ[volume] fun x => (u x,v x,w x) := by
  let l := (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).compLpL 2 (volume : Measure (RN n))
  let r := (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).compLpL 2 (volume : Measure (RN n))
  let l' := (ContinuousLinearMap.inl ℝ ℝ ℝ).compLpL 2 (volume : Measure (RN n))
  let r' := (ContinuousLinearMap.inr ℝ ℝ ℝ).compLpL 2 (volume : Measure (RN n))
  change ((l u + r (l' v + r' w) : L n T) : RN n → T) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (l u) (r (l' v + r' w)), Lp.coeFn_add (l' v) (r' w),
    (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).coeFn_compLpL u,
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).coeFn_compLpL (l' v + r' w),
    (ContinuousLinearMap.inl ℝ ℝ ℝ).coeFn_compLpL v,
    (ContinuousLinearMap.inr ℝ ℝ ℝ).coeFn_compLpL w] with x h1 h2 h3 h4 h5 h6
  change (l u) x = _ at h3
  change (r (l' v + r' w)) x = _ at h4
  change (l' v) x = _ at h5
  change (r' w) x = _ at h6
  simp only [h1, h2, h3, h4, h5, h6, Pi.add_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add]

lemma shift_comp_pack {n : ℕ} (a : RN n) (u v w : L n ℝ) :
    shift a (pack (u,v,w)) = pack (shift a u, shift a v, shift a w) := by
  apply Lp.ext
  have hm := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (pack_ae u v w)
  filter_upwards [shift_ae a (pack (u,v,w)), pack_ae (shift a u) (shift a v) (shift a w),
    shift_ae a u, shift_ae a v, shift_ae a w, hm] with x h1 h2 h3 h4 h5 h6
  exact h1.trans (h6.trans (by rw [h2,h3,h4,h5]))

lemma shift_comp_nonlinear {n : ℕ} {P : T → ℝ} {K : NNReal} (hl : LipschitzWith K P) (h0 : P 0 = 0)
    (a : RN n) (u : L n T) : shift a (hl.compLp h0 u) = hl.compLp h0 (shift a u) := by
  apply Lp.ext
  have hm := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (hl.coeFn_compLp h0 u)
  filter_upwards [shift_ae a (hl.compLp h0 u), hl.coeFn_compLp h0 (shift a u), shift_ae a u, hm] with x h1 h2 h3 h4
  exact h1.trans (h4.trans (by rw [h2]; exact congrArg P h3.symm))

lemma pack_pos {n : ℕ} (u v w : H1 n) (hu : Nonnegative u) (hv : Nonnegative v) (hw : Nonnegative w) :
    ∀ᵐ x ∂volume, pack (u.1.1,v.1.1,w.1.1) x ∈ Pos := by
  filter_upwards [pack_ae u.1.1 v.1.1 w.1.1, hu, hv, hw] with x hx h1 h2 h3
  rw [hx]
  exact ⟨h1,h2,h3⟩

lemma pack_vanish {n : ℕ} (u v w : H1 n) (hu : Nonnegative u) (hv : Nonnegative v) (hw : Nonnegative w) (i : Fin n) :
    ∀ᵐ x ∂volume, pack (u.1.1,v.1.1,w.1.1) x = 0 → pack (u.1.2 i,v.1.2 i,w.1.2 i) x = 0 := by
  filter_upwards [pack_ae u.1.1 v.1.1 w.1.1, pack_ae (u.1.2 i) (v.1.2 i) (w.1.2 i),
    vanish _ _ _ hu (shift_deriv _ _ i (u.2 i)), vanish _ _ _ hv (shift_deriv _ _ i (v.2 i)),
    vanish _ _ _ hw (shift_deriv _ _ i (w.2 i))] with x h1 h2 h3 h4 h5 h0
  rw [h1] at h0
  rw [h2, h3 (congrArg Prod.fst h0), h4 (congrArg (fun z : T => z.2.1) h0), h5 (congrArg (fun z : T => z.2.2) h0)]
  rfl

lemma fderiv_bound {P : T → ℝ} {K : NNReal} (hl : LipschitzWith K P) (x : T) : ‖fderiv ℝ P x‖ ≤ (K : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro y
  by_cases hx : DifferentiableAt ℝ P x
  · have he : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have hd : HasFDerivAt P (fderiv ℝ P x) (x + (0 : ℝ) • y) := by simpa using hx.hasFDerivAt
    exact point_deriv_bound hl (hd.comp_hasDerivAt 0 he)
  · rw [fderiv_zero_of_not_differentiableAt hx, zero_apply, norm_zero]
    positivity

lemma eval_mem {n : ℕ} (J : T → T →L[ℝ] ℝ) (hm : Measurable J) (u v : L n T) {K : ℝ} (h : ∀ x, ‖J x‖ ≤ K) :
    MemLp (fun x => J (u x) (v x)) 2 volume := by
  refine MemLp.mono' ((Lp.memLp v).norm.const_mul K) ?_ ?_
  · exact (ContinuousLinearMap.measurable_apply₂.comp ((hm.comp (Lp.stronglyMeasurable u).measurable).prodMk (Lp.stronglyMeasurable v).measurable)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

noncomputable def evalLp {n : ℕ} (J : T → T →L[ℝ] ℝ) (hm : Measurable J) {K : ℝ} (h : ∀ x, ‖J x‖ ≤ K)
    (u v : L n T) : L n ℝ := (eval_mem J hm u v h).toLp _

lemma eval_ae {n : ℕ} (J : T → T →L[ℝ] ℝ) (hm : Measurable J) {K : ℝ} (h : ∀ x, ‖J x‖ ≤ K)
    (u v : L n T) : (evalLp J hm h u v : RN n → ℝ) =ᵐ[volume] fun x => J (u x) (v x) :=
  (eval_mem J hm u v h).coeFn_toLp

lemma eval_norm {n : ℕ} (J : T → T →L[ℝ] ℝ) (hm : Measurable J) {K : ℝ} (h : ∀ x, ‖J x‖ ≤ K)
    (u v w : L n T) : ‖evalLp J hm h u v - evalLp J hm h u w‖ ≤ K * ‖v - w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [eval_ae J hm h u v, eval_ae J hm h u w,
    Lp.coeFn_sub (evalLp J hm h u v) (evalLp J hm h u w), Lp.coeFn_sub v w] with x h1 h2 h3 h4
  simp only [h3, h1, h2, h4, Pi.sub_apply, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
lemma eval_tendsto {n : ℕ} (J : T → T →L[ℝ] ℝ) (hm : Measurable J) {K : ℝ} (h : ∀ x, ‖J x‖ ≤ K)
    {U V : ℕ → L n T} {u v : L n T} (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v))
    (hc : ∀ᵐ x ∂volume, ContinuousAt J (u x) ∨ v x = 0) :
    Tendsto (fun k => evalLp J hm h (U k) (V k)) atTop (𝓝 (evalLp J hm h u v)) := by
  let Q := evalLp (n := n) J hm h
  have hfix : Tendsto (fun k => Q (U k) v - Q u v) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hU.comp hns)).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    let F (i : ℕ) (x : RN n) := J (U (ns (ms i)) x) (v x) - J (u x) (v x)
    refine dom_zero _ (F := F) ?_ ((Lp.memLp v).norm.const_mul (2 * K)) ?_ ?_
    · intro i
      filter_upwards [Lp.coeFn_sub (Q (U (ns (ms i))) v) (Q u v),
        eval_ae J hm h (U (ns (ms i))) v, eval_ae J hm h u v] with x h1 h2 h3
      change (Q (U (ns (ms i))) v) x = _ at h2
      change (Q u v) x = _ at h3
      simp only [F, h1, h2, h3, Pi.sub_apply]
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
      have hnon : 0 ≤ 2 * K * ‖v x‖ := by positivity
      change ‖J (U (ns (ms i)) x) (v x) - J (u x) (v x)‖ ≤ ‖2 * K * ‖v x‖‖
      rw [Real.norm_of_nonneg hnon]
      have h1 := (ContinuousLinearMap.le_opNorm (J (U (ns (ms i)) x)) (v x)).trans
        (mul_le_mul_of_nonneg_right (h _) (norm_nonneg (v x)))
      have h2 := (ContinuousLinearMap.le_opNorm (J (u x)) (v x)).trans
        (mul_le_mul_of_nonneg_right (h _) (norm_nonneg (v x)))
      calc
        _ ≤ ‖J (U (ns (ms i)) x) (v x)‖ + ‖J (u x) (v x)‖ := norm_sub_le _ _
        _ ≤ K * ‖v x‖ + K * ‖v x‖ := add_le_add h1 h2
        _ = _ := by ring
    · filter_upwards [hae, hc] with x hx hy
      rcases hy with hcont | hz
      · have hEv : Continuous fun L : T →L[ℝ] ℝ => L (v x) := continuous_id.clm_apply continuous_const
        have ht := (hEv.tendsto _).comp (hcont.tendsto.comp hx)
        simpa only [F, Function.comp_def, sub_self] using ht.sub (tendsto_const_nhds (x := J (u x) (v x)))
      · simp [F,hz]
  have hvar : Tendsto (fun k => Q (U k) (V k) - Q (U k) v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv := ((tendsto_const_nhds (x := K)).mul (hV.sub (tendsto_const_nhds (x := v))).norm)
    simp only [sub_self, norm_zero, mul_zero] at hv
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => eval_norm J hm h (U k) (V k) v) hv
  have ht := (hvar.add hfix).add (tendsto_const_nhds (x := Q u v))
  simpa only [sub_add_sub_cancel, sub_add_cancel, zero_add] using ht

set_option maxHeartbeats 1000000 in
noncomputable def transform {n : ℕ} {P : T → ℝ} {K : NNReal} (hl : LipschitzWith K P) (h0 : P 0 = 0)
    (hdiff : ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ P x)
    (u v w : H1 n) (hu : Nonnegative u) (hv : Nonnegative v) (hw : Nonnegative w) : H1 n := by
  let U := pack (u.1.1,v.1.1,w.1.1)
  let V (i : Fin n) := pack (u.1.2 i,v.1.2 i,w.1.2 i)
  refine ⟨⟨hl.compLp h0 U, fun i => evalLp (fderiv ℝ P) (measurable_fderiv ℝ P) (fderiv_bound hl) U (V i)⟩, ?_⟩
  intro i
  let e : RN n := Pi.single i 1
  let A (t : ℝ) := shift (t • e) U
  have hA : HasDerivAt A (V i) 0 := by
    have h := (shift_deriv _ _ i (u.2 i)).prodMk ((shift_deriv _ _ i (v.2 i)).prodMk (shift_deriv _ _ i (w.2 i)))
    have h' := (pack (n := n)).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t : ℝ => pack (shift (t • e) u.1.1,shift (t • e) v.1.1,shift (t • e) w.1.1)) (V i) 0 at h'
    simpa only [← shift_comp_pack] using h'
  have hp : ∀ᵐ x ∂volume, HasDerivAt (fun t : ℝ => P (A 0 x + t • V i x)) (fderiv ℝ P (U x) (V i x)) 0 := by
    have hz : A 0 = U := by simp [A, shift_zero]
    rw [hz]
    filter_upwards [pack_pos u v w hu hv hw, pack_vanish u v w hu hv hw i] with x hx hzero
    by_cases h : U x = 0
    · have h' : V i x = 0 := hzero h
      simpa only [h', smul_zero, add_zero, map_zero] using hasDerivAt_const (0 : ℝ) (P (U x))
    · have he : HasDerivAt (fun t : ℝ => U x + t • V i x) (V i x) 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (V i x)).const_add (U x)
      have d : HasFDerivAt P (fderiv ℝ P (U x)) (U x + (0 : ℝ) • V i x) := by
        simpa using (hdiff (U x) hx h).hasFDerivAt
      exact d.comp_hasDerivAt 0 he
  have h := chain_path hl h0 hA (eval_mem (fderiv ℝ P) (measurable_fderiv ℝ P) U (V i) (fderiv_bound hl)) hp
  apply deriv_shift
  simp only [shift_comp_nonlinear]
  exact h

lemma transform_ae {n : ℕ} {P : T → ℝ} {K : NNReal} (hl : LipschitzWith K P) (h0 : P 0 = 0)
    (hdiff : ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ P x)
    (u v w : H1 n) (hu : Nonnegative u) (hv : Nonnegative v) (hw : Nonnegative w) :
    ((transform hl h0 hdiff u v w hu hv hw).1.1 : RN n → ℝ) =ᵐ[volume] fun x => P (u.1.1 x,v.1.1 x,w.1.1 x) := by
  filter_upwards [hl.coeFn_compLp h0 (pack (u.1.1,v.1.1,w.1.1)), pack_ae u.1.1 v.1.1 w.1.1] with x h1 h2
  exact h1.trans (congrArg P h2)

set_option maxHeartbeats 1000000 in
lemma transform_tendsto {n : ℕ} {P : T → ℝ} {K : NNReal} (hl : LipschitzWith K P) (h0 : P 0 = 0)
    (hdiff : ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ P x)
    (hcont : ∀ x ∈ Pos, x ≠ 0 → ContinuousAt (fderiv ℝ P) x)
    {U : ℕ → H1 n} {u v w : H1 n} (hU : Tendsto U atTop (𝓝 u))
    (hUp : ∀ k, Nonnegative (U k)) (hu : Nonnegative u) (hv : Nonnegative v) (hw : Nonnegative w) :
    Tendsto (fun k => transform hl h0 hdiff (U k) v w (hUp k) hv hw) atTop
      (𝓝 (transform hl h0 hdiff u v w hu hv hw)) := by
  apply tendsto_subtype_rng.mpr
  apply Tendsto.prodMk_nhds
  · have h1 : Tendsto (fun k => (U k).1.1) atTop (𝓝 u.1.1) := (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hU
    exact (hl.continuous_compLp h0).continuousAt.tendsto.comp ((pack (n := n)).continuous.continuousAt.tendsto.comp (h1.prodMk_nhds tendsto_const_nhds))
  · apply tendsto_pi_nhds.mpr
    intro i
    have hi : Tendsto (fun k => (U k).1.2 i) atTop (𝓝 (u.1.2 i)) :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt.tendsto.comp hU
    apply eval_tendsto (fderiv ℝ P) (measurable_fderiv ℝ P) (fderiv_bound hl)
    · apply (pack (n := n)).continuous.continuousAt.tendsto.comp
      exact ((continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hU).prodMk_nhds tendsto_const_nhds
    · exact (pack (n := n)).continuous.continuousAt.tendsto.comp (hi.prodMk_nhds tendsto_const_nhds)
    · filter_upwards [pack_pos u v w hu hv hw, pack_vanish u v w hu hv hw i] with x hx hz
      by_cases h : pack (u.1.1,v.1.1,w.1.1) x = 0
      · exact Or.inr (hz h)
      · exact Or.inl (hcont _ hx h)

set_option maxHeartbeats 1000000 in
lemma splitH1 {n : ℕ} (f g h : H1 n) (F : ℕ → H1 n)
    (hf : Nonnegative f) (hg : Nonnegative g) (hh : Nonnegative h)
    (hs : ∀ᵐ x ∂volume, (f.1.1 x)^2 = (g.1.1 x)^2 + (h.1.1 x)^2)
    (hF : ∀ k, Nonnegative (F k)) (ht : Tendsto F atTop (𝓝 f)) :
    ∃ G H : ℕ → H1 n, (∀ k, Nonnegative (G k)) ∧ (∀ k, Nonnegative (H k)) ∧
      (∀ k, ∀ᵐ x ∂volume, ((F k).1.1 x)^2 = ((G k).1.1 x)^2 + ((H k).1.1 x)^2) ∧
      Tendsto G atTop (𝓝 g) ∧ Tendsto H atTop (𝓝 h) := by
  obtain ⟨P,K,hPl,hP0,hPe,hPr⟩ := extend_lift false
  obtain ⟨Q,J,hQl,hQ0,hQe,hQr⟩ := extend_lift true
  let Pd : ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ P x := fun x hx hz => (hPr x hx hz).1
  let Qd : ∀ x ∈ Pos, x ≠ 0 → DifferentiableAt ℝ Q x := fun x hx hz => (hQr x hx hz).1
  let G k := transform hPl hP0 Pd (F k) g h (hF k) hg hh
  let H k := transform hQl hQ0 Qd (F k) g h (hF k) hg hh
  have hPg : transform hPl hP0 Pd f g h hf hg hh = g := by
    apply ext_H1
    apply Lp.ext
    filter_upwards [transform_ae hPl hP0 Pd f g h hf hg hh, hf, hg, hh, hs] with x hx h1 h2 h3 h4
    have hm : (f.1.1 x,g.1.1 x,h.1.1 x) ∈ C := pos_subset ⟨h1,h2,h3⟩
    rw [hx, ← hPe hm]
    exact (lift_eq _ _ _ h1 h2 h3 h4).1
  have hQh : transform hQl hQ0 Qd f g h hf hg hh = h := by
    apply ext_H1
    apply Lp.ext
    filter_upwards [transform_ae hQl hQ0 Qd f g h hf hg hh, hf, hg, hh, hs] with x hx h1 h2 h3 h4
    have hm : (f.1.1 x,g.1.1 x,h.1.1 x) ∈ C := pos_subset ⟨h1,h2,h3⟩
    rw [hx, ← hQe hm]
    exact (lift_eq _ _ _ h1 h2 h3 h4).2
  refine ⟨G,H,?_,?_,?_,?_,?_⟩
  · intro k
    change ∀ᵐ x ∂volume, 0 ≤ (G k).1.1 x
    filter_upwards [transform_ae hPl hP0 Pd (F k) g h (hF k) hg hh, hF k, hg, hh] with x hx h1 h2 h3
    have hm : ((F k).1.1 x,g.1.1 x,h.1.1 x) ∈ Pos := ⟨h1,h2,h3⟩
    change (G k).1.1 x = _ at hx
    rw [hx, ← hPe (pos_subset hm)]
    exact lift_nonneg false hm
  · intro k
    change ∀ᵐ x ∂volume, 0 ≤ (H k).1.1 x
    filter_upwards [transform_ae hQl hQ0 Qd (F k) g h (hF k) hg hh, hF k, hg, hh] with x hx h1 h2 h3
    have hm : ((F k).1.1 x,g.1.1 x,h.1.1 x) ∈ Pos := ⟨h1,h2,h3⟩
    change (H k).1.1 x = _ at hx
    rw [hx, ← hQe (pos_subset hm)]
    exact lift_nonneg true hm
  · intro k
    filter_upwards [transform_ae hPl hP0 Pd (F k) g h (hF k) hg hh,
      transform_ae hQl hQ0 Qd (F k) g h (hF k) hg hh, hF k, hg, hh] with x hx hy h1 h2 h3
    have hm : ((F k).1.1 x,g.1.1 x,h.1.1 x) ∈ C := pos_subset ⟨h1,h2,h3⟩
    change (G k).1.1 x = _ at hx
    change (H k).1.1 x = _ at hy
    rw [hx, hy, ← hPe hm, ← hQe hm]
    exact lift_split hm
  · rw [← hPg]
    exact transform_tendsto hPl hP0 Pd (fun x hx hz => (hPr x hx hz).2) ht hF hf hg hh
  · rw [← hQh]
    exact transform_tendsto hQl hQ0 Qd (fun x hx hz => (hQr x hx hz).2) ht hF hf hg hh

lemma toWeak {n : ℕ} {u v : RN n → ℝ} {i : Fin n} (hu : MemLp u 2 volume)
    (hv : IsWeakDeriv u i v) : HasWeakPartial (hu.toLp u) (hv.1.toLp v) i := by
  intro φ hc hs
  have h₁ : (∫ x, hu.toLp u x * fderiv ℝ φ x (Pi.single i 1)) = ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
  have h₂ : (∫ x, hv.1.toLp v x * φ x) = ∫ x, v x * φ x := by
    apply integral_congr_ae
    filter_upwards [hv.1.coeFn_toLp] with x hx
    rw [hx]
  rw [h₁, h₂]
  exact hv.2 φ hc hs

lemma fromWeak {n : ℕ} {u : RN n → ℝ} {U V : L n ℝ} {i : Fin n}
    (h : (U : RN n → ℝ) =ᵐ[volume] u) (hV : HasWeakPartial U V i) : IsWeakDeriv u i V := by
  refine ⟨Lp.memLp V, fun φ hc hs => ?_⟩
  rw [← hV φ hc hs]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma limitBridge {n : ℕ} {u : ℕ → RN n → ℝ} {v : RN n → ℝ}
    {U : ℕ → L n ℝ} {V : L n ℝ} (hu : ∀ k, (U k : RN n → ℝ) =ᵐ[volume] u k)
    (hv : (V : RN n → ℝ) =ᵐ[volume] v) :
    Tendsto U atTop (𝓝 V) ↔ Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 volume) atTop (𝓝 0) := by
  have he : (fun k => eLpNorm ((U k : RN n → ℝ) - (V : RN n → ℝ)) 2 volume) =
      (fun k => eLpNorm (fun x => u k x - v x) 2 volume) :=
    funext fun k => eLpNorm_congr_ae ((hu k).sub hv)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' U V, he]

noncomputable def mkH {n : ℕ} {u : RN n → ℝ} (hu : MemLp u 2 volume)
    (v : Fin n → RN n → ℝ) (hv : ∀ i, IsWeakDeriv u i (v i)) : H1 n :=
  ⟨⟨hu.toLp u, fun i => (hv i).1.toLp (v i)⟩, fun i => toWeak hu (hv i)⟩

lemma pos_of_ae {n : ℕ} {U : H1 n} {u : RN n → ℝ}
    (he : (U.1.1 : RN n → ℝ) =ᵐ[volume] u) (hp : ∀ᵐ x ∂volume, 0 ≤ u x) : Nonnegative U := by
  change ∀ᵐ x ∂volume, 0 ≤ U.1.1 x
  filter_upwards [he, hp] with x hx hp'
  rwa [hx]

lemma export_limit {n : ℕ} {U : ℕ → H1 n} {V : H1 n} {v : RN n → ℝ}
    (hv : (V.1.1 : RN n → ℝ) =ᵐ[volume] v) (ht : Tendsto U atTop (𝓝 V)) :
    TendstoH1 (fun k => (U k).1.1) v := by
  refine ⟨fun k => Lp.memLp (U k).1.1, MemLp.ae_eq hv (Lp.memLp V.1.1), ?_, fun i => ?_⟩
  · apply (limitBridge (fun _ => EventuallyEq.rfl) hv).mp
    exact (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  · refine ⟨fun k => (U k).1.2 i, V.1.2 i,
      fun k => fromWeak EventuallyEq.rfl ((U k).2 i), fromWeak hv (V.2 i), ?_⟩
    apply (limitBridge (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp
    exact ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt.tendsto.comp ht

end OMA.Splitting

open OMA.Splitting

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_311481.main := by
  classical
  intro n _ f g h _ hg1 hh1 hf hg hh hs F hF ht
  obtain ⟨hmF, hmf, hlim, hd⟩ := ht
  choose v v₀ hv hv₀ hld using hd
  choose vg hvg using hg1.2
  choose vh hvh using hh1.2
  let f' := mkH hmf v₀ hv₀
  let g' := mkH hg1.1 vg hvg
  let h' := mkH hh1.1 vh hvh
  let F' (k : ℕ) := mkH (hmF k) (fun i => v i k) (fun i => hv i k)
  have ef : (f'.1.1 : RN n → ℝ) =ᵐ[volume] f := hmf.coeFn_toLp
  have eg : (g'.1.1 : RN n → ℝ) =ᵐ[volume] g := hg1.1.coeFn_toLp
  have eh : (h'.1.1 : RN n → ℝ) =ᵐ[volume] h := hh1.1.coeFn_toLp
  have eF (k : ℕ) : ((F' k).1.1 : RN n → ℝ) =ᵐ[volume] F k := (hmF k).coeFn_toLp
  have hs' : ∀ᵐ x ∂volume, (f'.1.1 x)^2 = (g'.1.1 x)^2 + (h'.1.1 x)^2 := by
    filter_upwards [ef, eg, eh, hs] with x hx hy hz hsx
    rwa [hx, hy, hz]
  have ht' : Tendsto F' atTop (𝓝 f') := by
    apply tendsto_subtype_rng.mpr
    apply Tendsto.prodMk_nhds
    · exact (limitBridge eF ef).mpr hlim
    · apply tendsto_pi_nhds.mpr
      intro i
      exact (limitBridge (fun k => (hv i k).1.coeFn_toLp) (hv₀ i).1.coeFn_toLp).mpr (hld i)
  obtain ⟨G,H,hG,hH,hsGH,htG,htH⟩ := splitH1 f' g' h' F' (pos_of_ae ef hf)
    (pos_of_ae eg hg) (pos_of_ae eh hh) hs' (fun k => pos_of_ae (eF k) (hF k)) ht'
  refine ⟨fun k => (G k).1.1, fun k => (H k).1.1, hG, hH, ?_, export_limit eg htG, export_limit eh htH⟩
  intro k
  filter_upwards [eF k, hsGH k] with x hx hsx
  rwa [hx] at hsx
