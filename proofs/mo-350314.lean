import OMAStatements.S_mo_350314
import Mathlib
open MeasureTheory

namespace OMA350314

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma lip_deriv {n : ℕ} (f : Vec n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x y : Vec n) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => hM z)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)

lemma taylor {n : ℕ} (f : Vec n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (z : Vec n) :
    |f z - f 0 - fderiv ℝ f 0 z| ≤ M * ‖z‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  set g : Vec n → ℝ := fun x => f x - fderiv ℝ f 0 x with hg
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x =>
    (hdf x).sub (fderiv ℝ f 0).differentiableAt
  have hgf : ∀ x, fderiv ℝ g x = fderiv ℝ f x - fderiv ℝ f 0 := by
    intro x
    exact ((hdf x).hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt).fderiv
  have bound : ∀ x ∈ Metric.closedBall (0 : Vec n) ‖z‖, ‖fderiv ℝ g x‖ ≤ M * ‖z‖ := by
    intro x hx
    rw [hgf]
    have h1 := lip_deriv f M hf hM x 0
    rw [sub_zero] at h1
    have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hM 0)
    have : ‖x‖ ≤ ‖z‖ := by simpa using hx
    exact h1.trans (mul_le_mul_of_nonneg_left this hM0)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hgd x) bound
    (convex_closedBall 0 ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z))
    (by simp : z ∈ Metric.closedBall (0 : Vec n) ‖z‖)
  simp only [hg, map_zero, sub_zero, Real.norm_eq_abs] at this
  rw [sq, ← mul_assoc, show f z - f 0 - (fderiv ℝ f 0) z = f z - (fderiv ℝ f 0) z - f 0 by ring]
  exact this

lemma moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (h1 : Integrable X μ) (h2 : Integrable (fun ω => X ω ^ 2) μ)
    (h3 : Integrable (fun ω => X ω ^ 3) μ) :
    (∫ ω, X ω ∂μ) * (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, X ω ^ 3 ∂μ := by
  have m1 : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg hX
  have m2 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg (fun ω => by have := hX ω; positivity)
  have A : ∀ c : ℝ, 0 ≤ c → (∫ ω, X ω ∂μ) * c ^ 2 ≤ (∫ ω, X ω ^ 3 ∂μ) / 3 + 2 * c ^ 3 / 3 := by
    intro c hc
    have : ∫ ω, X ω * c ^ 2 ∂μ ≤ ∫ ω, (X ω ^ 3 / 3 + 2 * c ^ 3 / 3) ∂μ := by
      apply integral_mono (h1.mul_const _) ((h3.div_const _).add (integrable_const _))
      intro ω
      have := hX ω
      show X ω * c ^ 2 ≤ X ω ^ 3 / 3 + 2 * c ^ 3 / 3
      nlinarith [mul_nonneg (sq_nonneg (X ω - c)) (by linarith : 0 ≤ X ω + 2 * c)]
    rw [integral_mul_const, integral_add (h3.div_const _) (integrable_const _), integral_div,
      integral_const] at this
    simpa using this
  have B : ∀ c : ℝ, 0 ≤ c → (∫ ω, X ω ^ 2 ∂μ) * c ≤ 2 * (∫ ω, X ω ^ 3 ∂μ) / 3 + c ^ 3 / 3 := by
    intro c hc
    have : ∫ ω, X ω ^ 2 * c ∂μ ≤ ∫ ω, (2 * (X ω ^ 3) / 3 + c ^ 3 / 3) ∂μ := by
      apply integral_mono (h2.mul_const _) (((h3.const_mul 2).div_const _).add (integrable_const _))
      intro ω
      have := hX ω
      show X ω ^ 2 * c ≤ 2 * X ω ^ 3 / 3 + c ^ 3 / 3
      nlinarith [mul_nonneg (sq_nonneg (X ω - c)) (by linarith : 0 ≤ 2 * X ω + c)]
    rw [integral_mul_const, integral_add ((h3.const_mul 2).div_const _) (integrable_const _),
      integral_div, integral_const_mul, integral_const] at this
    simpa using this
  set m3 := ∫ ω, X ω ^ 3 ∂μ
  have m3n : 0 ≤ m3 := integral_nonneg (fun ω => by have := hX ω; positivity)
  set c := m3 ^ ((1 : ℝ) / 3) with hc
  have c0 : 0 ≤ c := Real.rpow_nonneg m3n _
  have c3 : c ^ 3 = m3 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul m3n]; norm_num
  rcases eq_or_lt_of_le c0 with h | h
  · have hm3 : m3 = 0 := by rw [← c3, ← h]; norm_num
    -- then the first moment vanishes
    have key : ∀ d : ℝ, 0 < d → (∫ ω, X ω ∂μ) ≤ 2 * d / 3 := by
      intro d hd
      have := A d hd.le
      rw [hm3, zero_div, zero_add] at this
      have hd2 : 0 < d ^ 2 := by positivity
      by_contra hc'
      push Not at hc'
      have : 2 * d / 3 * d ^ 2 < (∫ ω, X ω ∂μ) * d ^ 2 := mul_lt_mul_of_pos_right hc' hd2
      nlinarith
    have : (∫ ω, X ω ∂μ) ≤ 0 := by
      by_contra hc'
      push Not at hc'
      have := key ((∫ ω, X ω ∂μ) / 2) (by positivity)
      linarith
    have e : (∫ ω, X ω ∂μ) = 0 := le_antisymm this m1
    rw [e, zero_mul]; exact m3n
  · have a := A c c0
    have b := B c c0
    rw [← c3] at a b ⊢
    have h1' : (∫ ω, X ω ∂μ) ≤ c := by
      by_contra hc'; push Not at hc'
      have : c * c ^ 2 < (∫ ω, X ω ∂μ) * c ^ 2 := mul_lt_mul_of_pos_right hc' (by positivity)
      nlinarith
    have h2' : (∫ ω, X ω ^ 2 ∂μ) ≤ c ^ 2 := by
      by_contra hc'; push Not at hc'
      have : c ^ 2 * c < (∫ ω, X ω ^ 2 ∂μ) * c := mul_lt_mul_of_pos_right hc' h
      nlinarith
    calc (∫ ω, X ω ∂μ) * (∫ ω, X ω ^ 2 ∂μ) ≤ c * c ^ 2 := mul_le_mul h1' h2' m2 c0
      _ = c ^ 3 := by ring

theorem mainT (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Vec n) (f : Vec n → ℝ) (M : ℝ) (hZ : MemLp Z 3 μ) (h0 : (∫ ω, Z ω ∂μ) = 0)
    (hf : ContDiff ℝ 2 f) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (i : Fin n) :
    |(∫ ω, Z ω i * f (Z ω) ∂μ) -
        (∫ ω, fderiv ℝ f (Z ω) (∫ s, (Z s i) • Z s ∂μ) ∂μ)| ≤
      2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hM 0)
  have hZi : Integrable Z μ := hZ.integrable (by norm_num)
  have I1 : Integrable (fun ω => ‖Z ω‖) μ := hZi.norm
  have I2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    (hZ.mono_exponent (p := ((2 : ℕ) : ENNReal)) (by norm_num)).integrable_norm_pow (by norm_num)
  have I3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ :=
    (hZ.mono_exponent (p := ((3 : ℕ) : ENNReal)) (by norm_num)).integrable_norm_pow (by norm_num)
  have hco : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i
  have mZ := hZ.1
  have mZi : AEStronglyMeasurable (fun ω => Z ω i) μ :=
    (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable mZ
  have Ici : Integrable (fun ω => Z ω i) μ := by
    refine Integrable.mono' I1 mZi (Filter.Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hco ω
  have hint0 : ∫ ω, Z ω i ∂μ = 0 := by
    have := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).integral_comp_comm hZi
    rw [h0, map_zero] at this
    simpa using this
  set L := fderiv ℝ f 0 with hL
  set v := ∫ s, (Z s i) • Z s ∂μ with hv
  have Iv : Integrable (fun ω => Z ω i • Z ω) μ := by
    refine Integrable.mono' I2 (mZi.smul mZ) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hco ω) (norm_nonneg _)
  have hvn : ‖v‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono Iv.norm I2 fun ω => ?_)
    show ‖Z ω i • Z ω‖ ≤ ‖Z ω‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hco ω) (norm_nonneg _)
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set a : Ω → ℝ := fun ω => Z ω i * (f (Z ω) - f 0 - L (Z ω)) with ha
  set b : Ω → ℝ := fun ω => f 0 * Z ω i with hb
  set c : Ω → ℝ := fun ω => L (Z ω i • Z ω) with hc
  set d : Ω → ℝ := fun ω => (fderiv ℝ f (Z ω) - L) v with hd
  have Ia : Integrable a μ := by
    refine Integrable.mono' (I3.const_mul M) (mZi.mul
      (((hf.continuous.sub continuous_const).sub L.continuous).comp_aestronglyMeasurable mZ))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [ha, Real.norm_eq_abs, abs_mul]
    have t1 := taylor f M hf hM (Z ω)
    calc |Z ω i| * |f (Z ω) - f 0 - L (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
          mul_le_mul (hco ω) t1 (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have Ib : Integrable b μ := Ici.const_mul _
  have Ic : Integrable c μ := L.integrable_comp Iv
  have Id : Integrable d μ := by
    refine Integrable.mono' (I1.mul_const (M * ‖v‖))
      (((hcf.sub continuous_const).clm_apply continuous_const).comp_aestronglyMeasurable mZ)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [hd]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := lip_deriv f M hf hM (Z ω) 0
    rw [sub_zero] at this
    calc ‖fderiv ℝ f (Z ω) - L‖ * ‖v‖ ≤ (M * ‖Z ω‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖Z ω‖ * (M * ‖v‖) := by ring
  have e1 : (fun ω => Z ω i * f (Z ω)) = fun ω => a ω + b ω + c ω := by
    funext ω
    simp only [ha, hb, hc, map_smul, smul_eq_mul]
    ring
  have e2 : (fun ω => fderiv ℝ f (Z ω) v) = fun ω => d ω + L v := by
    funext ω
    simp only [hd]
    rw [sub_apply]
    ring
  have hcint : ∫ ω, c ω ∂μ = L v := by
    rw [hc, hv]; exact L.integral_comp_comm Iv
  have hbint : ∫ ω, b ω ∂μ = 0 := by
    rw [hb, integral_const_mul, hint0, mul_zero]
  have s1 : ∫ ω, a ω + b ω + c ω ∂μ = (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) + ∫ ω, c ω ∂μ := by
    have q1 := integral_add (Ia.add Ib) Ic
    have q2 := integral_add Ia Ib
    simp only [Pi.add_apply] at q1 q2
    rw [q1, q2]
  have s2 : ∫ ω, d ω + L v ∂μ = (∫ ω, d ω ∂μ) + L v := by
    rw [integral_add Id (integrable_const _), integral_const]
    simp
  rw [e1, e2, s1, s2, hcint, hbint]
  simp only [add_zero]
  have hA : |∫ ω, a ω ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono Ia.abs (I3.const_mul M) fun ω => ?_)
    show |a ω| ≤ M * ‖Z ω‖ ^ 3
    rw [ha, abs_mul]
    have t1 := taylor f M hf hM (Z ω)
    calc |Z ω i| * |f (Z ω) - f 0 - L (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
          mul_le_mul (hco ω) t1 (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hD : |∫ ω, d ω ∂μ| ≤ M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans
      (integral_mono Id.abs (I1.const_mul (M * ‖v‖)) fun ω => ?_)
    show |d ω| ≤ M * ‖v‖ * ‖Z ω‖
    rw [hd, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := lip_deriv f M hf hM (Z ω) 0
    rw [sub_zero] at this
    calc ‖fderiv ℝ f (Z ω) - L‖ * ‖v‖ ≤ (M * ‖Z ω‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = M * ‖v‖ * ‖Z ω‖ := by ring
  have hmom := moments μ (fun ω => ‖Z ω‖) (fun ω => norm_nonneg _) I1 I2 I3
  have m1 : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg _
  have hvm : M * ‖v‖ * (∫ ω, ‖Z ω‖ ∂μ) ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM0
    calc ‖v‖ * (∫ ω, ‖Z ω‖ ∂μ) ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * (∫ ω, ‖Z ω‖ ∂μ) :=
          mul_le_mul_of_nonneg_right hvn m1
      _ ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by rw [mul_comm]; exact hmom
  calc |(∫ ω, a ω ∂μ) + L v - ((∫ ω, d ω ∂μ) + L v)|
      = |(∫ ω, a ω ∂μ) - ∫ ω, d ω ∂μ| := by ring_nf
    _ ≤ |∫ ω, a ω ∂μ| + |∫ ω, d ω ∂μ| := abs_sub _ _
    _ ≤ 2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by linarith

end OMA350314

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ h0 hf hM i
  exact OMA350314.mainT n Ω μ Z f M hZ h0 hf hM i
