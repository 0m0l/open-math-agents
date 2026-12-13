import OMAStatements.S_mo_236172
-- Thin-rectangle idea from @AndrewG179, https://github.com/lefttosolve2/open-math-agents/pull/165930

namespace OMA.S_mo_236172

open Set Real
open scoped ContDiff

noncomputable section

private theorem rect_geom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpen (rectangle a b) ∧ Bornology.IsBounded (rectangle a b) ∧
    Convex ℝ (rectangle a b) ∧ Metric.diam (rectangle a b) = sqrt (a^2+b^2) := by
  have hc : closure (rectangle a b) = {z : ℂ | z.re ∈ Icc 0 a ∧ z.im ∈ Icc 0 b} := by
    change closure (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
      (Ioo 0 a ×ˢ Ioo 0 b)) = _
    rw [← Homeomorph.preimage_closure, closure_prod_eq, closure_Ioo ha.ne, closure_Ioo hb.ne]
    rfl
  have hbound : ∀ z ∈ closure (rectangle a b), ∀ w ∈ closure (rectangle a b),
      dist z w ≤ sqrt (a^2+b^2) := by
    rw [hc]
    rintro z ⟨⟨z₁,z₂⟩,⟨z₃,z₄⟩⟩ w ⟨⟨w₁,w₂⟩,⟨w₃,w₄⟩⟩
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      ← sq, ← sq]
    apply sqrt_le_sqrt
    apply add_le_add
    · rw [sq_le_sq, abs_of_pos ha]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [sq_le_sq, abs_of_pos hb]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd : Bornology.IsBounded (closure (rectangle a b)) :=
    Metric.isBounded_iff.mpr ⟨_, fun z hz w hw => hbound z hz w hw⟩
  refine ⟨(isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous,
    hbd.subset subset_closure, ?_, ?_⟩
  · exact ((convex_Ioo (𝕜 := ℝ) 0 a).prod (convex_Ioo 0 b)).linear_preimage
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap
  · rw [← Metric.diam_closure]
    apply le_antisymm (Metric.diam_le_of_forall_dist_le (sqrt_nonneg _) hbound)
    have h₁ : (0 : ℂ) ∈ closure (rectangle a b) := by
      rw [hc]
      exact ⟨⟨le_rfl,ha.le⟩,⟨le_rfl,hb.le⟩⟩
    have h₂ : (⟨a,b⟩ : ℂ) ∈ closure (rectangle a b) := by
      rw [hc]
      exact ⟨⟨ha.le,le_rfl⟩,⟨hb.le,le_rfl⟩⟩
    simpa only [dist_zero_right, Complex.norm_def, Complex.normSq_apply, sq] using
      Metric.dist_le_diam_of_mem hbd h₂ h₁

private theorem thin_rect {D : ℝ} (hD : 0 < D) (C : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ IsOpen (rectangle a b) ∧
      Bornology.IsBounded (rectangle a b) ∧ Convex ℝ (rectangle a b) ∧
      Metric.diam (rectangle a b) = D ∧
      ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧
        C * sqrt (bulkSq a b u) < sqrt (traceSq a b u) := by
  let a := min (D / 2) (1 / (C^2 + 1))
  let b := sqrt (D^2 - a^2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haD : a < D := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdiff : 0 < D^2 - a^2 := by nlinarith
  have hb : 0 < b := sqrt_pos.mpr hdiff
  obtain ⟨ho,hbd,hc,hd⟩ := rect_geom ha hb
  have hdiag : a^2 + b^2 = D^2 := by
    unfold b
    rw [sq_sqrt hdiff.le]
    ring
  rw [hdiag, sqrt_sq hD.le] at hd
  refine ⟨a,b,ha,hb,ho,hbd,hc,hd,fun _ => 1,contDiff_const,?_⟩
  have harea : bulkSq a b (fun _ => 1) = a*b := by
    simp [bulkSq, gradSq, areaIntegral, fderiv_const_apply]
  have hper : traceSq a b (fun _ => 1) = 2*(a+b) := by
    simp [traceSq, fracSq, edgeIntegral]
    ring
  rw [harea, hper]
  have hc₁ : a*(C^2+1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < C^2+1)).mp (min_le_right _ _)
  have hc₂ : (C * sqrt (a*b))^2 < (sqrt (2*(a+b)))^2 := by
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc₁ hb.le, mul_pos ha hb]
  exact lt_of_le_of_lt (le_abs_self _) (by
    rw [← abs_of_nonneg (sqrt_nonneg (2*(a+b)))]
    exact sq_lt_sq.mp hc₂)

private theorem scale_line (f : ℝ → ℝ) (r t : ℝ) :
    (∫ x in (0 : ℝ)..r*t, f x) = r * ∫ x in (0 : ℝ)..t, f (r*x) := by
  simpa only [mul_zero, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) f r).symm

private theorem smul_mk (r x y : ℝ) : r • (⟨x,y⟩ : ℂ) = ⟨r*x,r*y⟩ := by
  apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]

private theorem scale_area (f : ℂ → ℝ) (a b r : ℝ) :
    areaIntegral (r*a) (r*b) f = r^2 * areaIntegral a b (fun z => f (r • z)) := by
  unfold areaIntegral
  rw [scale_line]
  simp_rw [scale_line (r := r) (t := b)]
  rw [intervalIntegral.integral_const_mul, sq, mul_assoc]
  simp_rw [smul_mk]

private theorem scale_edges (f : ℂ → ℝ) (a b r : ℝ) :
    edgeIntegral (r*a) (r*b) f = r * edgeIntegral a b (fun z => f (r • z)) := by
  unfold edgeIntegral
  simp_rw [scale_line (r := r) (t := a), scale_line (r := r) (t := b), smul_mk, mul_zero, mul_add]

private theorem scale_derivative {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    fderiv ℝ (rescale r u) (r • z) = r⁻¹ • fderiv ℝ u z := by
  let L : ℂ →L[ℝ] ℂ := r⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have h : HasFDerivAt (rescale r u) ((fderiv ℝ u (L (r • z))).comp L) (r • z) :=
    ((hu.differentiable (by simp) (L (r • z))).hasFDerivAt).comp _ L.hasFDerivAt
  rw [h.fderiv]
  ext w
  simp only [L, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, smul_inv_smul₀ hr.ne', map_smul]

private theorem edge_mul (a b r : ℝ) (f : ℂ → ℝ) :
    edgeIntegral a b (fun z => r * f z) = r * edgeIntegral a b f := by
  simp only [edgeIntegral, intervalIntegral.integral_const_mul, mul_add]

private theorem area_mul (a b r : ℝ) (f : ℂ → ℝ) :
    areaIntegral a b (fun z => r * f z) = r * areaIntegral a b f := by
  simp only [areaIntegral, intervalIntegral.integral_const_mul]

private theorem scale_grad {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (a b : ℝ)
    {r : ℝ} (hr : 0 < r) :
    gradSq (r*a) (r*b) (rescale r u) = gradSq a b u := by
  unfold gradSq
  rw [scale_area]
  simp_rw [scale_derivative hu hr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    mul_pow]
  rw [area_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]

private theorem scale_frac (u : ℂ → ℝ) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    fracSq (r*a) (r*b) (rescale r u) = fracSq a b u := by
  have hker (z w : ℂ) :
      (rescale r u (r • z) - rescale r u (r • w))^2 / dist (r • z) (r • w)^2 =
        (r^2)⁻¹ * ((u z - u w)^2 / dist z w ^ 2) := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    simp only [rescale, inv_smul_smul₀ hr.ne', div_eq_mul_inv, mul_inv_rev]
    ring
  unfold fracSq
  simp_rw [scale_edges (r := r) (a := a) (b := b), hker, edge_mul]
  field_simp

private theorem scale_both {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (a b : ℝ)
    {r : ℝ} (hr : 0 < r) :
    bulkSq (r*a) (r*b) (rescale r u) =
      r^2 * areaIntegral a b (fun z => u z ^ 2) + gradSq a b u ∧
    traceSq (r*a) (r*b) (rescale r u) =
      r * edgeIntegral a b (fun z => u z ^ 2) + fracSq a b u := by
  unfold bulkSq traceSq
  rw [scale_area, scale_grad hu a b hr, scale_edges, scale_frac u a b hr]
  simp only [rescale, inv_smul_smul₀ hr.ne', and_self]

private theorem area_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ areaIntegral a b f :=
  intervalIntegral.integral_nonneg ha.le fun _ _ =>
    intervalIntegral.integral_nonneg hb.le fun _ _ => hf _

private theorem edge_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ edgeIntegral a b f := by
  unfold edgeIntegral
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact intervalIntegral.integral_nonneg ha.le fun _ _ => hf _
  · exact intervalIntegral.integral_nonneg ha.le fun _ _ => hf _
  · exact intervalIntegral.integral_nonneg hb.le fun _ _ => hf _
  · exact intervalIntegral.integral_nonneg hb.le fun _ _ => hf _

private theorem scale_ineq {A B T S K r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hK : 0 ≤ K) (hr : 0 < r)
    (h : T + S ≤ K * (A + B)) :
    r*T + S ≤ max r 1 / min (r^2) 1 * K * (r^2*A + B) := by
  have hm : 0 < min (r^2) 1 := by positivity
  calc
    _ ≤ max r 1 * (T + S) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)
        (le_mul_of_one_le_left hS (le_max_right _ _))
    _ ≤ max r 1 * (K * (A + B)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = max r 1 / min (r^2) 1 * K * (min (r^2) 1 * (A + B)) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hA)
        (mul_le_of_le_one_left hB (min_le_right _ _))

private theorem transfer {a b r K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hK : 0 ≤ K) (h : traceBound a b K) :
    traceBound (r*a) (r*b) (max r 1 / min (r^2) 1 * K) := by
  intro v hv
  let u : ℂ → ℝ := fun z => v (r • z)
  have hu : ContDiff ℝ ∞ u :=
    hv.comp (r • ContinuousLinearMap.id ℝ ℂ).contDiff
  have he : rescale r u = v := by
    funext z
    exact congrArg v (smul_inv_smul₀ hr.ne' z)
  obtain ⟨h₁,h₂⟩ := scale_both hu a b hr
  rw [← he, h₁, h₂]
  refine scale_ineq ?_ ?_ ?_ ?_ hK hr (h u hu)
  · exact area_nonneg ha hb (fun _ => sq_nonneg _)
  · unfold gradSq
    exact area_nonneg ha hb (fun _ => sq_nonneg _)
  · exact edge_nonneg ha hb (fun _ => sq_nonneg _)
  · unfold fracSq
    exact edge_nonneg ha hb fun _ => edge_nonneg ha hb fun _ =>
      div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem scale_diameter {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    Metric.diam (rectangle (r*a) (r*b)) = r * Metric.diam (rectangle a b) := by
  rw [(rect_geom ha hb).2.2.2, (rect_geom (mul_pos hr ha) (mul_pos hr hb)).2.2.2,
    mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
end
end OMA.S_mo_236172
open OMA.S_mo_236172
theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  refine ⟨fun _ hD C => thin_rect hD C, ?_⟩
  intro a b r ha hb hr
  exact ⟨scale_diameter ha hb hr, fun _ hu => scale_both hu a b hr,
    fun _ hK h => transfer ha hb hr hK h⟩
