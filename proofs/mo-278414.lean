import OMAStatements.S_mo_278414
import Mathlib
-- Credit: @pankajarm

namespace X275A

theorem coeff_eq (b : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1:ℝ) b 1 n = Ring.choose (b + n - 1) n := by
  have h1 : (ascPochhammer ℝ n).eval (1:ℝ) = (n.factorial : ℝ) := by
    rw [ascPochhammer_eval_one]
  have h1ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hc := Ring.descPochhammer_eq_factorial_smul_choose (b + n - 1) n
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval] at hc
  have : b + n - 1 - n + 1 = b := by ring
  rw [this, nsmul_eq_mul] at hc
  simp only [ordinaryHypergeometricCoefficient, h1, hc]
  field_simp

theorem hyp_eq (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    ordinaryHypergeometric (1:ℝ) (Real.sqrt 2) 1 z = (1 - z) ^ (-Real.sqrt 2) := by
  have H := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (Real.sqrt 2)
  have hser : ordinaryHypergeometricSeries ℝ (1:ℝ) (Real.sqrt 2) 1 =
      FormalMultilinearSeries.ofScalars ℝ fun n ↦ Ring.choose (Real.sqrt 2 + n - 1) n := by
    unfold ordinaryHypergeometricSeries
    congr 1
    funext n
    exact coeff_eq _ n
  have hmem : z ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    have : ‖z‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe]; simp [abs_of_pos hz.1, hz.2]
    rw [enorm_eq_nnnorm]; exact_mod_cast this
  have hs := H.hasSum hmem
  rw [ordinaryHypergeometric, hser, FormalMultilinearSeries.sum, hs.tsum_eq]
  simp only [zero_add]
  rw [Real.rpow_neg (by linarith [hz.2]), one_div]

end X275A

namespace X275B
open MeasureTheory Set Real

noncomputable def hh (d D t : ℝ) : ℝ := 1 / Real.sqrt (t * (t + d) * (t + D))

theorem hh_meas (d D : ℝ) : Measurable (hh d D) := by
  unfold hh; fun_prop

theorem hh_nonneg (d D t : ℝ) : 0 ≤ hh d D t := by
  unfold hh; positivity

theorem hh_le1 {d D t : ℝ} (hd : 0 < d) (hD : 0 < D) (ht : 0 < t) :
    hh d D t ≤ (d * D) ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) := by
  unfold hh
  rw [← Real.mul_rpow (by positivity) ht.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    one_div]
  apply inv_anti₀ (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith [mul_pos hd hD, mul_pos ht hd, mul_pos ht hD, mul_pos (mul_pos ht ht) ht,
    mul_pos (mul_pos ht ht) hD, mul_pos (mul_pos ht ht) hd, mul_pos (mul_pos ht hd) hD]

theorem hh_le2 {d D t : ℝ} (hd : 0 < d) (hD : 0 < D) (ht : 0 < t) :
    hh d D t ≤ D ^ (-(1/2:ℝ)) * t⁻¹ := by
  unfold hh
  have : D ^ (-(1/2:ℝ)) * t⁻¹ = 1 / Real.sqrt (t * t * D) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self ht.le, Real.rpow_neg hD.le,
      ← Real.sqrt_eq_rpow]
    field_simp
  rw [this]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith [mul_pos hd hD, mul_pos ht hd, mul_pos ht hD, mul_pos (mul_pos ht ht) ht,
    mul_pos (mul_pos ht ht) hD, mul_pos (mul_pos ht ht) hd, mul_pos (mul_pos ht hd) hD]

theorem hh_le3 {d D t : ℝ} (hd : 0 < d) (hD : 0 < D) (ht : 0 < t) :
    hh d D t ≤ t ^ (-(3/2:ℝ)) := by
  unfold hh
  have : t ^ (-(3/2:ℝ)) = 1 / Real.sqrt (t * t * t) := by
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, one_div]
    congr 1
    rw [show t * t * t = t ^ (3:ℝ) by norm_num [pow_succ], ← Real.rpow_mul ht.le]
    norm_num
  rw [this]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith [mul_pos hd hD, mul_pos ht hd, mul_pos ht hD, mul_pos (mul_pos ht ht) ht,
    mul_pos (mul_pos ht ht) hD, mul_pos (mul_pos ht ht) hd, mul_pos (mul_pos ht hd) hD]

theorem hh_ge {d D t : ℝ} (hd : 0 < d) (hdD : d < D) (ht : 0 < t) (htD : t ≤ D) :
    (2 * D)⁻¹ * t ^ (-(1/2:ℝ)) ≤ hh d D t := by
  have hD : 0 < D := hd.trans hdD
  unfold hh
  have : (2 * D)⁻¹ * t ^ (-(1/2:ℝ)) = 1 / Real.sqrt (t * (2 * D) * (2 * D)) := by
    rw [mul_assoc, Real.sqrt_mul ht.le, Real.sqrt_mul_self (by positivity), Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow]
    field_simp
  rw [this]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  have h1 : t + d ≤ 2 * D := by linarith
  have h2 : t + D ≤ 2 * D := by linarith
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left this ht.le]

theorem int_rpow_half (A : ℝ) (hA : 0 < A) :
    ∫ t in Ioc 0 A, t ^ (-(1/2:ℝ)) = 2 * Real.sqrt A := by
  rw [← intervalIntegral.integral_of_le hA.le, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

theorem intOn_rpow_half (A : ℝ) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ))) (Ioc 0 A) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := A) (r := -(1/2:ℝ)) (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp this

theorem hh_intOn {d D : ℝ} (hd : 0 < d) (hdD : d < D) : IntegrableOn (hh d D) (Ioi 0) := by
  have hD : 0 < D := hd.trans hdD
  rw [← Set.Ioc_union_Ioi_eq_Ioi hD.le]
  apply IntegrableOn.union
  · refine Integrable.mono' ((intOn_rpow_half D hD).const_mul ((d * D) ^ (-(1/2:ℝ))))
      (hh_meas d D).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg _ _ _)]
    exact hh_le1 hd hD ht.1
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -(3/2:ℝ)) (by norm_num) hD)
      (hh_meas d D).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg _ _ _)]
    exact hh_le3 hd hD (hD.trans ht)

theorem hh_lower {d D : ℝ} (hd : 0 < d) (hdD : d < D) :
    1 / Real.sqrt D ≤ ∫ t in Ioi 0, hh d D t := by
  have hD : 0 < D := hd.trans hdD
  calc 1 / Real.sqrt D = ∫ t in Ioc 0 D, (2 * D)⁻¹ * t ^ (-(1/2:ℝ)) := by
        rw [integral_const_mul, int_rpow_half D hD]
        have : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
        have : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
        field_simp
        nlinarith
    _ ≤ ∫ t in Ioc 0 D, hh d D t := by
        apply setIntegral_mono_on ((intOn_rpow_half D hD).const_mul _)
          ((hh_intOn hd hdD).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro t ht
        exact hh_ge hd hdD ht.1 ht.2
    _ ≤ ∫ t in Ioi 0, hh d D t := by
        apply setIntegral_mono_set (hh_intOn hd hdD)
        · exact Filter.Eventually.of_forall (fun t => hh_nonneg _ _ _)
        · exact Ioc_subset_Ioi_self.eventuallyLE

theorem hh_upper {d D : ℝ} (hd : 0 < d) (hdD : d < D) :
    ∫ t in Ioi 0, hh d D t ≤ (4 + Real.log (D / d)) / Real.sqrt D := by
  have hD : 0 < D := hd.trans hdD
  have hI := hh_intOn hd hdD
  have e1 : Ioi (0:ℝ) = Ioc 0 d ∪ (Ioc d D ∪ Ioi D) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hdD.le, Set.Ioc_union_Ioi_eq_Ioi hd.le]
  have hI1 : IntegrableOn (hh d D) (Ioc 0 d) := hI.mono_set (by rw [e1]; exact subset_union_left)
  have hI2 : IntegrableOn (hh d D) (Ioc d D) := hI.mono_set (by
    rw [e1]; exact subset_union_left.trans subset_union_right)
  have hI3 : IntegrableOn (hh d D) (Ioi D) := hI.mono_set (by
    rw [e1]; exact subset_union_right.trans subset_union_right)
  rw [e1, setIntegral_union (Set.disjoint_left.mpr (fun t h1 h2 => by
      rcases h2 with h2 | h2
      · linarith [h1.2, h2.1]
      · linarith [h1.2, mem_Ioi.mp h2])) (measurableSet_Ioc.union measurableSet_Ioi) hI1
      (hI2.union hI3),
    setIntegral_union (Set.disjoint_left.mpr (fun t h1 h2 => by
      linarith [h1.2, mem_Ioi.mp h2])) measurableSet_Ioi hI2 hI3]
  have b1 : ∫ t in Ioc 0 d, hh d D t ≤ ∫ t in Ioc 0 d, (d * D) ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) :=
    setIntegral_mono_on hI1 ((intOn_rpow_half d hd).const_mul _) measurableSet_Ioc
      (fun t ht => hh_le1 hd hD ht.1)
  have hinv : IntegrableOn (fun t : ℝ => D ^ (-(1/2:ℝ)) * t⁻¹) (Ioc d D) := by
    have := (intervalIntegral.intervalIntegrable_inv (μ := volume) (a := d) (b := D) (f := fun t => t)
      (fun t ht => by
        rw [Set.uIcc_of_le hdD.le] at ht; exact (hd.trans_le ht.1).ne') continuous_id.continuousOn)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hdD.le).mp this).const_mul _
  have b2 : ∫ t in Ioc d D, hh d D t ≤ ∫ t in Ioc d D, D ^ (-(1/2:ℝ)) * t⁻¹ :=
    setIntegral_mono_on hI2 hinv measurableSet_Ioc
      (fun t ht => hh_le2 hd hD (hd.trans ht.1))
  have b3 : ∫ t in Ioi D, hh d D t ≤ ∫ t in Ioi D, t ^ (-(3/2:ℝ)) :=
    setIntegral_mono_on hI3 (integrableOn_Ioi_rpow_of_lt (a := -(3/2:ℝ)) (by norm_num) hD) measurableSet_Ioi
      (fun t ht => hh_le3 hd hD (hD.trans ht))
  rw [integral_const_mul, int_rpow_half d hd] at b1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (f := fun t : ℝ => t⁻¹) hdD.le,
    integral_inv_of_pos hd hD] at b2
  rw [integral_Ioi_rpow_of_lt (by norm_num) hD] at b3
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have r1 : (d * D) ^ (-(1/2:ℝ)) = 1 / (Real.sqrt d * Real.sqrt D) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hd.le, one_div]
  have r2 : D ^ (-(1/2:ℝ)) = 1 / Real.sqrt D := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have r3 : -D ^ (-(3/2:ℝ) + 1) / (-(3/2:ℝ) + 1) = 2 / Real.sqrt D := by
    rw [show (-(3/2:ℝ) + 1) = -(1/2) by norm_num, r2]
    field_simp
  rw [r1] at b1; rw [r2] at b2; rw [r3] at b3
  have : 1 / (Real.sqrt d * Real.sqrt D) * (2 * Real.sqrt d) = 2 / Real.sqrt D := by
    field_simp
  rw [this] at b1
  have : (4 + Real.log (D / d)) / Real.sqrt D =
      2 / Real.sqrt D + (1 / Real.sqrt D * Real.log (D / d) + 2 / Real.sqrt D) := by
    field_simp; ring
  rw [this]
  linarith

end X275B

namespace X275C
open MeasureTheory Set Real

theorem shift_Ioi (f : ℝ → ℝ) (a : ℝ) :
    ∫ x in Ioi a, f (x - a) = ∫ t in Ioi 0, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have : (Ioi a).indicator (fun x => f (x - a)) = fun x => (Ioi 0).indicator f (x - a) := by
    funext x
    simp only [Set.indicator_apply, mem_Ioi, sub_pos]
  rw [this, integral_sub_right_eq_self (fun x => (Ioi (0:ℝ)).indicator f x) a]

theorem realPeriod_eq (e₁ e₂ e₃ : ℝ) :
    OMA.S_mo_278414.realPeriod e₁ e₂ e₃ =
      2 * ∫ t in Ioi 0, 1 / Real.sqrt (t * (t + (e₁ - e₂)) * (t + (e₁ - e₃))) := by
  unfold OMA.S_mo_278414.realPeriod
  rw [← shift_Ioi _ e₁]
  congr 2
  funext x
  congr 2
  ring

end X275C

namespace X275D
open Polynomial Set Filter Topology

noncomputable def toFnHom : ℝ[X] →+* (Set.Ioo (0:ℝ) 1 → ℝ) :=
  RingHom.pi (fun z => Polynomial.evalRingHom z.1)

noncomputable instance fnAlg : Algebra ℝ[X] (Set.Ioo (0:ℝ) 1 → ℝ) := toFnHom.toAlgebra

theorem aeval_apply (g : Set.Ioo (0:ℝ) 1 → ℝ) (P : ℝ[X][X]) (z : Set.Ioo (0:ℝ) 1) :
    (aeval g P) z = P.evalEval z.1 (g z) := by
  rw [aeval_def]
  have := Polynomial.hom_eval₂ P (algebraMap ℝ[X] (Set.Ioo (0:ℝ) 1 → ℝ)) (Pi.evalRingHom _ z) g
  simp only [Pi.evalRingHom_apply] at this
  rw [this, ← eval₂_evalRingHom]
  rfl

theorem isAlg_of {f : ℝ → ℝ} (hf : OMA.S_mo_278414.IsAlgebraicFunction f) :
    IsAlgebraic ℝ[X] (fun z : Set.Ioo (0:ℝ) 1 => f z) := by
  obtain ⟨P, hP, hPf⟩ := hf
  refine ⟨P, hP, ?_⟩
  funext z
  rw [aeval_apply]
  exact hPf z.1 z.2

theorem of_isAlg {g : Set.Ioo (0:ℝ) 1 → ℝ} (hg : IsAlgebraic ℝ[X] g) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ z (hz : z ∈ Set.Ioo (0:ℝ) 1), P.evalEval z (g ⟨z, hz⟩) = 0 := by
  obtain ⟨P, hP, hPg⟩ := hg
  refine ⟨P, hP, fun z hz => ?_⟩
  have := congrFun hPg ⟨z, hz⟩
  rw [aeval_apply] at this
  exact this

theorem sub_alg {f g : ℝ → ℝ} (hf : OMA.S_mo_278414.IsAlgebraicFunction f)
    (hg : OMA.S_mo_278414.IsAlgebraicFunction g) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ z ∈ Set.Ioo (0:ℝ) 1, P.evalEval z (f z - g z) = 0 := by
  obtain ⟨P, hP, h⟩ := of_isAlg ((isAlg_of hf).sub (isAlg_of hg))
  exact ⟨P, hP, fun z hz => h z hz⟩

/-- algebraic near 0 in the variable s -/
def AlgS (G : ℝ → ℝ) : Prop :=
  ∃ Q : ℝ[X][X], Q ≠ 0 ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1, Q.evalEval s (G s) = 0

theorem algS_of {f : ℝ → ℝ}
    (hf : ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ z ∈ Set.Ioo (0:ℝ) 1, P.evalEval z (f z) = 0) :
    AlgS (fun s => f (1 - s)) := by
  obtain ⟨P, hP, h⟩ := hf
  refine ⟨P.map (Polynomial.compRingHom (1 - X)), ?_, fun s hs => ?_⟩
  · intro h0
    apply hP
    have hinj : Function.Injective (Polynomial.compRingHom (R := ℝ) (1 - X)) := by
      intro p q hpq
      have := congrArg (fun r => r.comp (1 - X)) hpq
      simp only [coe_compRingHom_apply, comp_assoc] at this
      simpa [sub_sub_cancel] using this
    exact (Polynomial.map_eq_zero_iff hinj).mp h0
  · have := h (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← this, ← eval₂_evalRingHom, ← eval₂_evalRingHom, eval₂_map]
    congr 1
    ext p
    · simp
    · simp

theorem evalEval_sum (Q : ℝ[X][X]) (s y : ℝ) :
    Q.evalEval s y = ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).eval s * y ^ i := by
  rw [← eval₂_evalRingHom, eval₂_eq_sum_range]
  rfl

theorem poly_lower (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ c > 0, ∃ m : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ), c * s ^ m ≤ |p.eval s| := by
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [dvd_iff_isRoot, IsRoot] at hq
  have hq0 : 0 < |q.eval 0| := abs_pos.mpr hq
  refine ⟨|q.eval 0| / 2, by positivity, p.rootMultiplicity 0, ?_⟩
  have hc : ContinuousAt (fun s => |q.eval s|) 0 := (q.continuous.abs).continuousAt
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), |q.eval 0| / 2 < |q.eval s| :=
    hc.eventually (lt_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0:ℝ) < s := hs0
  have he : |p.eval s| = s ^ (p.rootMultiplicity 0) * |q.eval s| := by
    conv_lhs => rw [hpq]
    simp only [map_zero, sub_zero, eval_mul, eval_pow, eval_X, abs_mul, abs_pow,
      abs_of_pos hs0']
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left hs.le (pow_nonneg hs0'.le _)

theorem alg_lower {G : ℝ → ℝ} (hG : AlgS G) (hpos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < G s) :
    ∃ c > 0, ∃ m : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ), c * s ^ m ≤ G s := by
  obtain ⟨Q, hQ, hQG⟩ := hG
  set k := Q.natTrailingDegree
  have hk : Q.coeff k ≠ 0 := by
    have := mt Polynomial.trailingCoeff_eq_zero.mp hQ
    exact this
  obtain ⟨c, hc, m, hev⟩ := poly_lower _ hk
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s => ∑ i ∈ Finset.range (Q.natDegree + 1), |(Q.coeff i).eval s|)
    (by fun_prop)
  set B := max B0 1
  have hB : 0 < B := lt_max_of_lt_right one_pos
  refine ⟨min 1 (c / B), lt_min one_pos (div_pos hc hB), m, ?_⟩
  have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) 1 := by
    apply Ioo_mem_nhdsGT one_pos
  filter_upwards [hev, hI] with s hs hsI
  have hy := hpos s hsI
  set y := G s
  have hsm : s ^ m ≤ 1 := pow_le_one₀ hsI.1.le hsI.2.le
  by_cases hy1 : 1 ≤ y
  · calc min 1 (c / B) * s ^ m ≤ 1 * 1 :=
          mul_le_mul (min_le_left _ _) hsm (pow_nonneg hsI.1.le _) zero_le_one
      _ ≤ y := by linarith
  push Not at hy1
  -- main estimate
  have hsum := hQG s hsI
  rw [evalEval_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree Q)))] at hsum
  have hbnd : |(Q.coeff k).eval s| * y ^ k ≤ B * y ^ (k + 1) := by
    have h1 : |(Q.coeff k).eval s * y ^ k| = |∑ i ∈ (Finset.range (Q.natDegree + 1)).erase k,
        (Q.coeff i).eval s * y ^ i| := by
      rw [eq_neg_of_add_eq_zero_left hsum, abs_neg]
    rw [abs_mul, abs_of_pos (pow_pos hy k)] at h1
    rw [h1]
    calc _ ≤ ∑ i ∈ (Finset.range (Q.natDegree + 1)).erase k,
            |(Q.coeff i).eval s * y ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (Finset.range (Q.natDegree + 1)).erase k,
            |(Q.coeff i).eval s| * y ^ (k + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_of_pos (pow_pos hy i)]
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
          · rw [coeff_eq_zero_of_lt_natTrailingDegree hik]; simp
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.le hy1.le hik)
              (abs_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |(Q.coeff i).eval s| * y ^ (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_pos hy _).le)
      _ = (∑ i ∈ Finset.range (Q.natDegree + 1), |(Q.coeff i).eval s|) * y ^ (k + 1) := by
          rw [Finset.sum_mul]
      _ ≤ B * y ^ (k + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := hB0 s ⟨hsI.1.le, hsI.2.le⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
            at this
          exact this.trans (le_max_left _ _)
  have hyk : 0 < y ^ k := pow_pos hy k
  have h2 : |(Q.coeff k).eval s| ≤ B * y := by
    rw [pow_succ] at hbnd
    nlinarith
  calc min 1 (c / B) * s ^ m ≤ (c / B) * s ^ m :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hsI.1.le _)
    _ = (c * s ^ m) / B := by ring
    _ ≤ (B * y) / B := div_le_div_of_nonneg_right (hs.trans h2) hB.le
    _ = y := by field_simp

theorem alg_upper {G : ℝ → ℝ} (hG : AlgS G) (hpos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < G s) :
    ∃ c > 0, ∃ m : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ), c * s ^ m * G s ≤ 1 := by
  obtain ⟨Q, hQ, hQG⟩ := hG
  have hR : AlgS (fun s => (G s)⁻¹) := by
    refine ⟨Q.reverse, fun h => hQ (Polynomial.reverse_eq_zero.mp h), fun s hs => ?_⟩
    have hx : G s ≠ 0 := (hpos s hs).ne'
    let _ : Invertible (G s) := invertibleOfNonzero hx
    have := Polynomial.eval₂_reverse_mul_pow (Polynomial.evalRingHom s) (G s) Q
    rw [eval₂_evalRingHom, hQG s hs, invOf_eq_inv] at this
    show evalEval s (G s)⁻¹ Q.reverse = 0
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hx)
  obtain ⟨c, hc, m, hev⟩ := alg_lower hR (fun s hs => inv_pos.mpr (hpos s hs))
  refine ⟨c, hc, m, ?_⟩
  have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [hev, hI] with s hs hsI
  have hy := hpos s hsI
  have := mul_le_mul_of_nonneg_right hs hy.le
  rwa [inv_mul_cancel₀ hy.ne'] at this

end X275D

namespace X275E
open Polynomial Set Filter Topology

open X275D

theorem logpow_tendsto (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ => (Real.log s) ^ k * s ^ δ) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, one_mul]
    have : Tendsto (fun s : ℝ => s ^ δ) (𝓝 0) (𝓝 ((0:ℝ) ^ δ)) :=
      (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
    rw [Real.zero_rpow hδ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := δ / k) (by positivity)).pow k
    rw [zero_pow hk.ne'] at h1
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    rw [mul_pow, ← Real.rpow_mul_natCast hs'.le]
    congr 2
    field_simp

theorem expand (Q : ℝ[X][X]) (M : ℕ) (hM : ∀ i, (Q.coeff i).natDegree ≤ M) (s y : ℝ) :
    Q.evalEval s y = ∑ p ∈ Finset.range (Q.natDegree + 1) ×ˢ Finset.range (M + 1),
      (Q.coeff p.1).coeff p.2 * s ^ p.2 * y ^ p.1 := by
  rw [evalEval_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hM i)), Finset.sum_mul]

theorem dom {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) {G : ℝ → ℝ} (hG : AlgS G)
    {c0 K : ℝ} (hc0 : 0 < c0) (hK : 0 ≤ K)
    (hlow : ∀ᶠ s in 𝓝[>] (0:ℝ), c0 * s ^ α ≤ G s)
    (hup : ∀ᶠ s in 𝓝[>] (0:ℝ), G s ≤ K * (Real.log s) ^ 2 * s ^ α) : False := by
  obtain ⟨Q, hQ, hQG⟩ := hG
  set N := Q.natDegree
  set M := (Finset.range (N + 1)).sup (fun i => (Q.coeff i).natDegree)
  have hM : ∀ i, (Q.coeff i).natDegree ≤ M := by
    intro i
    by_cases hi : i ≤ N
    · exact Finset.le_sup (f := fun i => (Q.coeff i).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · push Not at hi
      rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  set T := Finset.range (N + 1) ×ˢ Finset.range (M + 1)
  set c : ℕ × ℕ → ℝ := fun p => (Q.coeff p.1).coeff p.2
  set e : ℕ × ℕ → ℝ := fun p => (p.2 : ℝ) + α * p.1
  set S := T.filter (fun p => c p ≠ 0)
  have hSne : S.Nonempty := by
    refine ⟨(N, (Q.coeff N).natDegree), ?_⟩
    simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨Nat.lt_succ_self _, Nat.lt_succ_of_le (hM N)⟩, ?_⟩
    show (Q.coeff N).leadingCoeff ≠ 0
    rw [Ne, leadingCoeff_eq_zero]
    exact mt leadingCoeff_eq_zero.mp hQ
  obtain ⟨p0, hp0S, hp0min⟩ := S.exists_min_image e hSne
  have hstrict : ∀ p ∈ S.erase p0, e p0 < e p := by
    intro p hp
    have hne := Finset.ne_of_mem_erase hp
    have hle := hp0min p (Finset.mem_of_mem_erase hp)
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      simp only [e] at h
      by_cases h1 : p.1 = p0.1
      · rw [h1] at h
        have h2 : p.2 = p0.2 := by exact_mod_cast (add_right_cancel h).symm
        exact hne (Prod.ext h1 h2)
      · have hm : ((p.1 : ℤ) - p0.1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
        have := (hα.mul_intCast hm).ne_int ((p0.2 : ℤ) - p.2)
        apply this
        push_cast
        linarith
  have hc0' : 0 < |c p0| := abs_pos.mpr (Finset.mem_filter.mp hp0S).2
  set A := |c p0| * c0 ^ p0.1
  have hA : 0 < A := by positivity
  -- the remainder tends to zero
  set R : ℝ → ℝ := fun s => ∑ p ∈ S.erase p0,
    |c p| * K ^ p.1 * ((Real.log s) ^ (2 * p.1) * s ^ (e p - e p0))
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (S.erase p0) (fun p hp =>
      (logpow_tendsto (2 * p.1) (sub_pos.mpr (hstrict p hp))).const_mul (|c p| * K ^ p.1))
    simpa using this
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), A ≤ R s := by
    have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [hI, hlow, hup] with s hsI hl hu
    have hs := hsI.1
    have hGpos : 0 < G s := lt_of_lt_of_le (by positivity) hl
    have hsum := hQG s hsI
    rw [expand Q M hM] at hsum
    have hsum2 : ∑ p ∈ S, c p * s ^ p.2 * G s ^ p.1 = 0 := by
      rw [Finset.sum_filter]
      refine (Finset.sum_congr rfl ?_).trans hsum
      intro p _
      split_ifs with h
      · rfl
      · have h' : (Q.coeff p.1).coeff p.2 = 0 := not_not.mp h
        simp [h']
    rw [← Finset.add_sum_erase _ _ hp0S] at hsum2
    have key : |c p0 * s ^ p0.2 * G s ^ p0.1| ≤
        ∑ p ∈ S.erase p0, |c p * s ^ p.2 * G s ^ p.1| := by
      rw [eq_neg_of_add_eq_zero_left hsum2, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hpow : ∀ p : ℕ × ℕ, s ^ p.2 * (s ^ α) ^ p.1 = s ^ e p := by
      intro p
      simp only [e]
      rw [Real.rpow_add hs, Real.rpow_natCast, ← Real.rpow_mul_natCast hs.le]
    have lhs : A * s ^ e p0 ≤ |c p0 * s ^ p0.2 * G s ^ p0.1| := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs _), abs_of_pos (pow_pos hGpos _), ← hpow]
      simp only [A]
      have : c0 ^ p0.1 * (s ^ α) ^ p0.1 ≤ G s ^ p0.1 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hl _
      have hsp : 0 ≤ s ^ p0.2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hc0'.le hsp)]
    have rhs : ∀ p ∈ S.erase p0, |c p * s ^ p.2 * G s ^ p.1| ≤
        |c p| * K ^ p.1 * ((Real.log s) ^ (2 * p.1) * s ^ e p) := by
      intro p _
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs _), abs_of_pos (pow_pos hGpos _), ← hpow]
      have : G s ^ p.1 ≤ K ^ p.1 * (Real.log s) ^ (2 * p.1) * (s ^ α) ^ p.1 := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ hGpos.le hu _
      have hsp : 0 ≤ s ^ p.2 := by positivity
      calc |c p| * s ^ p.2 * G s ^ p.1
          ≤ |c p| * s ^ p.2 * (K ^ p.1 * (Real.log s) ^ (2 * p.1) * (s ^ α) ^ p.1) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have hsum3 := key.trans (Finset.sum_le_sum rhs)
    have hpos : 0 < s ^ e p0 := Real.rpow_pos_of_pos hs _
    have : R s * s ^ e p0 = ∑ p ∈ S.erase p0,
        |c p| * K ^ p.1 * ((Real.log s) ^ (2 * p.1) * s ^ e p) := by
      simp only [R]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [mul_assoc]
      rw [← Real.rpow_add hs, sub_add_cancel]
    have h4 : A * s ^ e p0 ≤ R s * s ^ e p0 := by rw [this]; exact lhs.trans hsum3
    exact le_of_mul_le_mul_right h4 hpos
  have h5 := hev.and (hR.eventually (gt_mem_nhds hA))
  obtain ⟨s, hs1, hs2⟩ := h5.exists
  linarith

end X275E

namespace X275F
open Polynomial Set Filter Topology X275B X275C X275D X275E

theorem sqrt2_mul_two_irr : Irrational (Real.sqrt 2 * 2) := by
  have := irrational_sqrt_two.mul_natCast (m := 2) (by norm_num)
  simpa using this

theorem final_contra (e₁ e₂ e₃ : ℝ → ℝ)
    (h1 : OMA.S_mo_278414.IsAlgebraicFunction e₁) (h2 : OMA.S_mo_278414.IsAlgebraicFunction e₂)
    (h3 : OMA.S_mo_278414.IsAlgebraicFunction e₃)
    (hz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, e₃ z < e₂ z ∧ e₂ z < e₁ z ∧
      OMA.S_mo_278414.realPeriod (e₁ z) (e₂ z) (e₃ z) = (1 - z) ^ (-Real.sqrt 2)) : False := by
  have hDalg := algS_of (sub_alg h1 h3)
  have hdalg := algS_of (sub_alg h1 h2)
  set GD : ℝ → ℝ := fun s => e₁ (1 - s) - e₃ (1 - s) with hGD
  set Gd : ℝ → ℝ := fun s => e₁ (1 - s) - e₂ (1 - s) with hGd
  have hzs : ∀ s ∈ Set.Ioo (0:ℝ) 1, 1 - s ∈ Set.Ioo (0:ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hdpos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < Gd s := fun s hs => by
    have := hz (1 - s) (hzs s hs); simp only [Gd]; linarith [this.1, this.2.1]
  have hdD : ∀ s ∈ Set.Ioo (0:ℝ) 1, Gd s < GD s := fun s hs => by
    have := hz (1 - s) (hzs s hs); simp only [Gd, GD]; linarith [this.1, this.2.1]
  have hDpos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < GD s := fun s hs =>
    (hdpos s hs).trans (hdD s hs)
  -- period bounds
  have hb : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      2 * s ^ Real.sqrt 2 ≤ Real.sqrt (GD s) ∧
      Real.sqrt (GD s) ≤ (8 + 2 * Real.log (GD s / Gd s)) * s ^ Real.sqrt 2 := by
    intro s hs
    have hω := (hz (1 - s) (hzs s hs)).2.2
    rw [realPeriod_eq, sub_sub_cancel] at hω
    have hl := hh_lower (hdpos s hs) (hdD s hs)
    have hu := hh_upper (hdpos s hs) (hdD s hs)
    change 2 * ∫ t in Ioi 0, hh (Gd s) (GD s) t = s ^ (-Real.sqrt 2) at hω
    rw [Real.rpow_neg hs.1.le] at hω
    have hupos : 0 < s ^ Real.sqrt 2 := Real.rpow_pos_of_pos hs.1 _
    have hsq : 0 < Real.sqrt (GD s) := Real.sqrt_pos.mpr (hDpos s hs)
    set u := s ^ Real.sqrt 2
    set I := ∫ t in Ioi 0, hh (Gd s) (GD s) t
    have hI : I = (2 * u)⁻¹ := by
      rw [mul_inv, ← hω]; field_simp
    rw [hI] at hl hu
    constructor
    · rw [div_le_iff₀ hsq] at hl
      have := mul_le_mul_of_nonneg_left hl (le_of_lt (by positivity : (0:ℝ) < 2 * u))
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      linarith
    · rw [le_div_iff₀ hsq] at hu
      have := mul_le_mul_of_nonneg_left hu (le_of_lt (by positivity : (0:ℝ) < 2 * u))
      rw [← mul_assoc, mul_inv_cancel₀ (show (2 * u) ≠ 0 by positivity), one_mul] at this
      nlinarith
  obtain ⟨c1, hc1, m1, hev1⟩ := alg_lower hdalg hdpos
  obtain ⟨c2, hc2, m2, hev2⟩ := alg_upper hDalg hDpos
  set A := |Real.log (c1 * c2)|
  set m := m1 + m2
  set K := (8 + 2 * A + 2 * m) ^ 2
  have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) (Real.exp (-1)) :=
    Ioo_mem_nhdsGT (Real.exp_pos _)
  have hlt1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  apply dom sqrt2_mul_two_irr (by positivity) hDalg (c0 := 4) (K := K) (by norm_num)
    (by positivity)
  · filter_upwards [hI] with s hs
    have hs' : s ∈ Set.Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans hlt1⟩
    have := (hb s hs').1
    have hu : 0 ≤ s ^ Real.sqrt 2 := (Real.rpow_pos_of_pos hs.1 _).le
    rw [show Real.sqrt 2 * 2 = Real.sqrt 2 * ((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast hs.1.le]
    have h2 := mul_self_le_mul_self (by positivity) this
    rw [Real.mul_self_sqrt (hDpos s hs').le] at h2
    nlinarith
  · filter_upwards [hI, hev1, hev2] with s hs he1 he2
    have hs' : s ∈ Set.Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans hlt1⟩
    have hb2 := (hb s hs').2
    have hu : 0 ≤ s ^ Real.sqrt 2 := (Real.rpow_pos_of_pos hs.1 _).le
    have hL : 1 ≤ -Real.log s := by
      have := Real.log_lt_log hs.1 hs.2
      rw [Real.log_exp] at this; linarith
    -- log bound
    have hDs := hDpos s hs'
    have hds := hdpos s hs'
    have hsm : ∀ k : ℕ, 0 < s ^ k := fun k => pow_pos hs.1 k
    have hcc : 0 < c1 * c2 * s ^ m := mul_pos (mul_pos hc1 hc2) (hsm m)
    have hratio : GD s / Gd s ≤ 1 / (c1 * c2 * s ^ m) := by
      rw [div_le_div_iff₀ hds hcc]
      have : c1 * c2 * s ^ m = (c1 * s ^ m1) * (c2 * s ^ m2) := by
        simp only [m, pow_add]; ring
      rw [this]
      have h5 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ c2 * s ^ m2 * GD s from (mul_pos (mul_pos hc2 (hsm m2)) hDs).le)
      nlinarith
    have hlog : Real.log (GD s / Gd s) ≤ A + m * (-Real.log s) := by
      have h6 := Real.log_le_log (div_pos hDs hds) hratio
      rw [one_div, Real.log_inv, Real.log_mul (mul_pos hc1 hc2).ne' (hsm m).ne',
        Real.log_pow] at h6
      have : -Real.log (c1 * c2) ≤ A := neg_le_abs _
      linarith
    have hpos8 : 0 ≤ 8 + 2 * Real.log (GD s / Gd s) := by
      have : 1 ≤ GD s / Gd s := by rw [le_div_iff₀ hds]; linarith [hdD s hs']
      have := Real.log_nonneg this
      linarith
    have hA0 : 0 ≤ A := abs_nonneg _
    have hfac : 8 + 2 * Real.log (GD s / Gd s) ≤ (8 + 2 * A + 2 * m) * (-Real.log s) := by
      have hm0 : (0:ℝ) ≤ m := by positivity
      nlinarith
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hb2
    rw [Real.mul_self_sqrt hDs.le] at hsq
    rw [show Real.sqrt 2 * 2 = Real.sqrt 2 * ((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast hs.1.le]
    have h7 : (8 + 2 * Real.log (GD s / Gd s)) * s ^ Real.sqrt 2 ≤
        (8 + 2 * A + 2 * m) * (-Real.log s) * s ^ Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right hfac hu
    have h8 := mul_self_le_mul_self (by positivity) h7
    have : K * Real.log s ^ 2 * (s ^ Real.sqrt 2) ^ 2 =
        ((8 + 2 * A + 2 * m) * (-Real.log s) * s ^ Real.sqrt 2) *
        ((8 + 2 * A + 2 * m) * (-Real.log s) * s ^ Real.sqrt 2) := by
      simp only [K]; ring
    rw [this]
    exact hsq.trans h8

end X275F

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  intro h
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, hz⟩ := h 1 (Real.sqrt 2) 1 one_pos (by positivity) one_pos
  refine X275F.final_contra e₁ e₂ e₃ h1 h2 h3 (fun z hz' => ?_)
  obtain ⟨a, b, c⟩ := hz z hz'
  exact ⟨a, b, c.trans (X275A.hyp_eq z hz')⟩
