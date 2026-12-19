import OMAStatements.S_mo_507587
import Mathlib

namespace OMA.W243b

open MeasureTheory OMA.S_mo_507587
open scoped FourierTransform ContDiff

noncomputable def g (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.cos (2 * Real.pi * z 0) + Real.cos (2 * Real.pi * z 1)) *
    (3 * Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 1) - 2)

lemma poly_lower (s t : ℝ) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    -(21 / 10) ≤ (s + t) * (3 * s * t - 2) := by
  have h1 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  rcases le_total 0 (s + t) with hu | hu
  · nlinarith [mul_nonneg hu h1, sq_nonneg (s + t - 5 / 6)]
  · have h2 : 0 ≤ -(s + t) * (s - t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (s + t + 2) * (s + t - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [h2, h3]

lemma poly_bound (s t : ℝ) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |(s + t) * (3 * s * t - 2)| ≤ 21 / 10 := by
  rw [abs_le]
  refine ⟨poly_lower s t hs1 hs2 ht1 ht2, ?_⟩
  have := poly_lower (-s) (-t) (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [this]

lemma g_bound (z : EuclideanSpace ℝ (Fin 2)) : |g z| ≤ 21 / 10 :=
  poly_bound _ _ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _)
    (Real.cos_le_one _)

lemma g_smooth : ContDiff ℝ ∞ g := by
  unfold g
  fun_prop

lemma cos_pair (x y : ℝ) : Real.cos (x + y) + Real.cos (x - y) = 2 * Real.cos x * Real.cos y := by
  rw [Real.cos_add, Real.cos_sub]; ring

lemma trig_id (a b : ℝ) :
    (Real.cos a + Real.cos b) * (3 * Real.cos a * Real.cos b - 2) =
      -(1 / 2) * Real.cos a - (1 / 2) * Real.cos b +
      (3 / 4) * (Real.cos (2 * a + b) + Real.cos (2 * a - b)) +
      (3 / 4) * (Real.cos (2 * b + a) + Real.cos (2 * b - a)) := by
  rw [cos_pair, cos_pair, Real.cos_two_mul, Real.cos_two_mul]; ring

lemma inner2 (z : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    inner ℝ z (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = z 0 * a + z 1 * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

noncomputable def ξs : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[0, 1], !₂[2, 1], !₂[2, -1], !₂[1, 2], !₂[-1, 2]]

noncomputable def cs : Fin 6 → ℝ := ![-(1 / 2), -(1 / 2), 3 / 4, 3 / 4, 3 / 4, 3 / 4]

lemma g_eq (z : EuclideanSpace ℝ (Fin 2)) :
    g z = ∑ j, cs j * Real.cos (2 * Real.pi * inner ℝ z (ξs j)) := by
  rw [g, trig_id, Fin.sum_univ_six]
  simp [ξs, cs, inner2]
  ring_nf

lemma ξs_norm (j : Fin 6) : ‖ξs j‖ ≤ Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  fin_cases j <;> simp [ξs, Fin.sum_univ_two] <;> norm_num

lemma cos_integral (test : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z => (Real.cos (2 * Real.pi * inner ℝ z ξ) : ℂ) *
      (𝓕 (test : EuclideanSpace ℝ (Fin 2) → ℂ)) z) ∧
    (∫ z, (Real.cos (2 * Real.pi * inner ℝ z ξ) : ℂ) *
      (𝓕 (test : EuclideanSpace ℝ (Fin 2) → ℂ)) z) = (test ξ + test (-ξ)) / 2 := by
  set F := 𝓕 (test : EuclideanSpace ℝ (Fin 2) → ℂ) with hF
  have hFi : Integrable F := by
    rw [hF, ← SchwartzMap.fourier_coe]; exact (𝓕 test).integrable
  have inv : ∀ w, (∫ v, Complex.exp ((↑(2 * Real.pi * inner ℝ v w) * Complex.I)) • F v) = test w := by
    intro w
    rw [← Real.fourierInv_eq', hF, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have ie : ∀ w, Integrable (fun v => Complex.exp ((↑(2 * Real.pi * inner ℝ v w) * Complex.I)) • F v) := by
    intro w
    refine hFi.bdd_mul (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Filter.Eventually.of_forall (fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
  have hcos : ∀ z, (Real.cos (2 * Real.pi * inner ℝ z ξ) : ℂ) * F z =
      (1 / 2 : ℂ) * (Complex.exp ((↑(2 * Real.pi * inner ℝ z ξ) * Complex.I)) • F z +
        Complex.exp ((↑(2 * Real.pi * inner ℝ z (-ξ)) * Complex.I)) • F z) := by
    intro z
    rw [Complex.ofReal_cos, Complex.cos, inner_neg_right]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring_nf
  simp_rw [hcos]
  refine ⟨((ie ξ).add (ie (-ξ))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add (ie ξ) (ie (-ξ)), inv, inv]
  ring

lemma g_freq : frequencyBall g (Real.sqrt 5) := by
  intro test _ hdisj
  have hz : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ Real.sqrt 5 → test w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact Set.disjoint_left.1 hdisj hmem (by simpa using hw)
  have e : ∀ z, ((g z : ℝ) : ℂ) * (𝓕 test) z = ∑ j, (cs j : ℂ) *
      ((Real.cos (2 * Real.pi * inner ℝ z (ξs j)) : ℂ) *
        (𝓕 (test : EuclideanSpace ℝ (Fin 2) → ℂ)) z) := by
    intro z
    rw [g_eq, SchwartzMap.fourier_coe]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => (cos_integral test (ξs j)).1.const_mul _)]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [integral_const_mul, (cos_integral test (ξs j)).2, hz _ (ξs_norm j),
    hz _ (by rw [norm_neg]; exact ξs_norm j)]
  simp

lemma g_sym : squareSymmetric g := by
  constructor
  · intro x y; simp [g, mul_neg, Real.cos_neg]
  · intro x y; simp [g]; ring

lemma g_deriv : |fderiv ℝ g (!₂[1 / 6, 0]) (EuclideanSpace.single 0 1)| =
    4 * Real.pi * Real.sqrt 3 := by
  have hd : DifferentiableAt ℝ g (!₂[1 / 6, 0]) :=
    (g_smooth.differentiable (by simp)).differentiableAt
  rw [← hd.lineDeriv_eq_fderiv]
  have hfun : (fun t : ℝ => g (!₂[1 / 6, 0] + t • EuclideanSpace.single 0 1)) =
      fun t => (Real.cos (2 * Real.pi * (1 / 6 + t)) + 1) *
        (3 * Real.cos (2 * Real.pi * (1 / 6 + t)) - 2) := by
    funext t
    simp [g]
  have hc : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * (1 / 6 + t)))
      (-Real.sin (2 * Real.pi * (1 / 6 + 0)) * (2 * Real.pi * 1)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (1 / 6)).const_mul (2 * Real.pi)).cos)
  have hh := (hc.add_const 1).mul ((hc.const_mul 3).sub_const 2)
  have hl : HasLineDerivAt ℝ g (-Real.sin (2 * Real.pi * (1 / 6 + 0)) * (2 * Real.pi * 1) *
      (3 * Real.cos (2 * Real.pi * (1 / 6 + 0)) - 2) + (Real.cos (2 * Real.pi * (1 / 6 + 0)) + 1) *
      (3 * (-Real.sin (2 * Real.pi * (1 / 6 + 0)) * (2 * Real.pi * 1)))) (!₂[1 / 6, 0]) (EuclideanSpace.single 0 1) := by
    unfold HasLineDerivAt
    rw [hfun]
    exact hh
  rw [hl.lineDeriv]
  have e : 2 * Real.pi * (1 / 6 + 0) = Real.pi / 3 := by ring
  rw [e, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [abs_of_nonpos (by nlinarith [Real.pi_pos])]
  ring

end OMA.W243b

open OMA.S_mo_507587 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507587.main) := by
  intro h
  have := h (Real.sqrt 5) (21 / 10) OMA.W243b.g (Real.sqrt_nonneg 5) (by norm_num)
    OMA.W243b.g_smooth OMA.W243b.g_sym OMA.W243b.g_freq OMA.W243b.g_bound
    (!₂[1 / 6, 0]) 0
  rw [OMA.W243b.g_deriv] at this
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h10 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have e : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hlt : 21 / 10 * Real.sqrt 10 < 4 * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 10]
  have hpi := Real.pi_pos
  have : Real.sqrt 2 * Real.pi * Real.sqrt 5 * (21 / 10) = Real.pi * (21 / 10 * Real.sqrt 10) := by
    rw [← e]; ring
  nlinarith
