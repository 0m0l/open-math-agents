import OMAStatements.S_mo_157538

namespace OMA.P_mo_157538

open MeasureTheory

private lemma planeGaussianFunctional_eq (n : ℕ) (y₀ : Fin n → ℝ) (d t₀ : ℝ) (ht₀ : 0 < t₀) :
    OMA.S_mo_157538.planeGaussianFunctional n y₀ d t₀ = Real.exp (-d ^ 2 / (4 * t₀)) := by
  unfold OMA.S_mo_157538.planeGaussianFunctional
  have hrew : ∀ x : Fin n → ℝ,
      Real.exp (-((∑ i : Fin n, (x i - y₀ i) ^ 2) + d ^ 2) / (4 * t₀)) =
        Real.exp (-d ^ 2 / (4 * t₀)) *
          ∏ i : Fin n, Real.exp (-(1 / (4 * t₀)) * (x i - y₀ i) ^ 2) := by
    intro x
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [← Finset.mul_sum]
    have ht0 : t₀ ≠ 0 := ne_of_gt ht₀
    field_simp
    ring
  simp_rw [hrew, integral_const_mul]
  have hprod :
      ∫ x : Fin n → ℝ, (∏ i : Fin n, Real.exp (-(1 / (4 * t₀)) * (x i - y₀ i) ^ 2)) =
        ∏ i : Fin n, ∫ u : ℝ, Real.exp (-(1 / (4 * t₀)) * (u - y₀ i) ^ 2) :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (i : Fin n) (u : ℝ) => Real.exp (-(1 / (4 * t₀)) * (u - y₀ i) ^ 2))
  rw [hprod]
  have h1d : ∀ i : Fin n,
      ∫ u : ℝ, Real.exp (-(1 / (4 * t₀)) * (u - y₀ i) ^ 2) = Real.sqrt (4 * Real.pi * t₀) := by
    intro i
    rw [integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1 / (4 * t₀)) * u ^ 2)) (y₀ i)]
    rw [integral_gaussian (1 / (4 * t₀))]
    congr 1
    have ht0 : t₀ ≠ 0 := ne_of_gt ht₀
    field_simp
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < 4 * Real.pi * t₀ := by positivity
  have hpow : (Real.sqrt (4 * Real.pi * t₀)) ^ n = (4 * Real.pi * t₀) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    ring
  rw [hpow]
  calc (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2) *
        (Real.exp (-d ^ 2 / (4 * t₀)) * (4 * Real.pi * t₀) ^ ((n : ℝ) / 2))
      = ((4 * Real.pi * t₀) ^ (-(n : ℝ) / 2) * (4 * Real.pi * t₀) ^ ((n : ℝ) / 2)) *
          Real.exp (-d ^ 2 / (4 * t₀)) := by ring
    _ = (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2 + (n : ℝ) / 2) * Real.exp (-d ^ 2 / (4 * t₀)) := by
          rw [← Real.rpow_add hpos]
    _ = Real.exp (-d ^ 2 / (4 * t₀)) := by
          rw [show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

private lemma planeEntropy_eq_one (n : ℕ) : OMA.S_mo_157538.planeEntropy n = 1 := by
  unfold OMA.S_mo_157538.planeEntropy
  have hle : ∀ p : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀},
      OMA.S_mo_157538.planeGaussianFunctional n p.1 p.2.1 p.2.2.1 ≤ 1 := by
    intro p
    rw [planeGaussianFunctional_eq n p.1 p.2.1 p.2.2.1 p.2.2.2]
    have hnonpos : -p.2.1 ^ 2 / (4 * p.2.2.1) ≤ 0 := by
      have hpos : 0 < 4 * p.2.2.1 := by linarith [p.2.2.2]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg p.2.1]) hpos.le
    exact Real.exp_le_one_iff.mpr hnonpos
  have hbdd : BddAbove (Set.range fun p : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀} =>
      OMA.S_mo_157538.planeGaussianFunctional n p.1 p.2.1 p.2.2.1) := by
    refine ⟨1, ?_⟩
    rintro y ⟨p, rfl⟩
    exact hle p
  refine le_antisymm (ciSup_le hle) ?_
  let p₀ : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀} := (0, 0, ⟨1, one_pos⟩)
  have heq : OMA.S_mo_157538.planeGaussianFunctional n p₀.1 p₀.2.1 p₀.2.2.1 = 1 := by
    rw [planeGaussianFunctional_eq n p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2]
    simp [p₀]
  rw [← heq]
  exact le_ciSup hbdd p₀

private lemma gaussianFunctional_dilate (n : ℕ)
    (μ : MeasureTheory.Measure (Fin (n + 1) → ℝ))
    (s : ℝ) (x₀ : Fin (n + 1) → ℝ) (t₀ : ℝ) (hs : 0 < s) (ht₀ : 0 < t₀) :
    OMA.S_mo_157538.gaussianFunctional n (OMA.S_mo_157538.dilateMeasure n s μ)
        (fun i => s * x₀ i) (s ^ 2 * t₀) =
      OMA.S_mo_157538.gaussianFunctional n μ x₀ t₀ := by
  unfold OMA.S_mo_157538.gaussianFunctional OMA.S_mo_157538.dilateMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hmeas : AEMeasurable (fun (x : Fin (n + 1) → ℝ) i => s * x i) μ :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).aemeasurable
  have hcont : Continuous (fun x : Fin (n + 1) → ℝ =>
      Real.exp (-(∑ i : Fin (n + 1), (x i - s * x₀ i) ^ 2) / (4 * (s ^ 2 * t₀)))) := by
    fun_prop
  rw [integral_map hmeas hcont.aestronglyMeasurable]
  have hint_eq : ∀ x : Fin (n + 1) → ℝ,
      Real.exp (-(∑ i : Fin (n + 1), (s * x i - s * x₀ i) ^ 2) / (4 * (s ^ 2 * t₀))) =
        Real.exp (-(∑ i : Fin (n + 1), (x i - x₀ i) ^ 2) / (4 * t₀)) := by
    intro x
    congr 1
    have hsum : ∑ i : Fin (n + 1), (s * x i - s * x₀ i) ^ 2 =
        s ^ 2 * ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hs0 : s ≠ 0 := ne_of_gt hs
    have ht0 : t₀ ≠ 0 := ne_of_gt ht₀
    field_simp
  simp_rw [hint_eq]
  have hpref : (4 * Real.pi * (s ^ 2 * t₀)) ^ (-(n : ℝ) / 2) * s ^ n =
      (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2) := by
    have h1 : 4 * Real.pi * (s ^ 2 * t₀) = (4 * Real.pi * t₀) * s ^ 2 := by ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (s ^ 2) ^ (-(n : ℝ) / 2) = s ^ (-(n : ℝ)) := by
      rw [show (s ^ 2 : ℝ) = s ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [h2, mul_assoc, ← Real.rpow_natCast s n, ← Real.rpow_add hs]
    simp
  rw [← mul_assoc, hpref]

private lemma blowup_curvature_eq_zero (n : ℕ) (A : (Fin (n + 1) → ℝ) → ℝ)
    (hAnonneg : ∀ x, 0 ≤ A x)
    (hbound : ∃ (R δ C : ℝ), 0 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ (t : ℝ), -δ < t → t < 0 →
        ∀ x : Fin (n + 1) → ℝ,
          (∑ i : Fin (n + 1), (Real.sqrt (-t) * x i) ^ 2) < R ^ 2 →
          (Real.sqrt (-t))⁻¹ * A x ≤ C) :
    ∀ x, A x = 0 := by
  rcases hbound with ⟨R, δ, C, hR, hδ, hC, hlocal⟩
  intro x
  by_contra hne
  have hApos : 0 < A x := lt_of_le_of_ne (hAnonneg x) (Ne.symm hne)
  let S : ℝ := ∑ i : Fin (n + 1), (x i) ^ 2
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  let ε : ℝ := min (δ / 2) (min (R ^ 2 / (2 * (S + 1))) ((A x / (2 * (C + 1))) ^ 2))
  have hεpos : 0 < ε := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_le1 : ε ≤ δ / 2 := min_le_left _ _
  have hε_le2 : ε ≤ R ^ 2 / (2 * (S + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le3 : ε ≤ (A x / (2 * (C + 1))) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht1 : -δ < -ε := by linarith
  have ht2 : -ε < 0 := by linarith
  have hball : (∑ i : Fin (n + 1), (Real.sqrt (-(-ε)) * x i) ^ 2) < R ^ 2 := by
    rw [neg_neg]
    have hsum : ∑ i : Fin (n + 1), (Real.sqrt ε * x i) ^ 2 = ε * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt hεpos.le]
    rw [hsum]
    have h1 : ε * S ≤ (R ^ 2 / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right hε_le2 hSnonneg
    have h2 : (R ^ 2 / (2 * (S + 1))) * S < R ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [sq_pos_of_pos hR]
    linarith
  have hcurv := hlocal (-ε) ht1 ht2 x hball
  rw [neg_neg] at hcurv
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
  have hAle : A x ≤ C * Real.sqrt ε := by
    have := mul_le_mul_of_nonneg_left hcurv hsqrt_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, mul_comm] at this
  have hsqrt_le : Real.sqrt ε ≤ A x / (2 * (C + 1)) := by
    calc Real.sqrt ε ≤ Real.sqrt ((A x / (2 * (C + 1))) ^ 2) := Real.sqrt_le_sqrt hε_le3
      _ = A x / (2 * (C + 1)) := Real.sqrt_sq (by positivity)
  have hlt : C * (A x / (2 * (C + 1))) < A x := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hle' : C * Real.sqrt ε ≤ C * (A x / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hsqrt_le hC
  linarith

end OMA.P_mo_157538

theorem OMA.solution : type_of% @OMA.S_mo_157538.main :=
  ⟨OMA.P_mo_157538.planeGaussianFunctional_eq,
   OMA.P_mo_157538.planeEntropy_eq_one,
   OMA.P_mo_157538.gaussianFunctional_dilate,
   OMA.P_mo_157538.blowup_curvature_eq_zero⟩
