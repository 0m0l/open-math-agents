import OMAStatements.S_mo_407247
import Mathlib

/-!
Only the third limit matters. For each n, f = v n is smooth with tsupport in (0,1), so deriv f
vanishes at 0 and 1 and the integral of f'' over (0,1) is 0. Hence the integral of -f'' - 2 is -2,
so its L^1 norm is at least 2, and on the probability space (0,1) the L^2 norm is at least the
L^1 norm. So these L^2 norms stay at least 2 and cannot tend to 0.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, -, h3⟩
  have hP : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  have key : ∀ n, (2 : ENNReal) ≤ eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    obtain ⟨hs, -, ht⟩ := hv n
    have hd2 : iteratedDeriv 2 (v n) = deriv (deriv (v n)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    obtain ⟨-, hs1⟩ := contDiff_infty_iff_deriv.1 hs
    obtain ⟨hdf1, hs2⟩ := contDiff_infty_iff_deriv.1 hs1
    have hc : Continuous (deriv (deriv (v n))) := hs2.continuous
    have hi1 : IntegrableOn (deriv (deriv (v n))) (Set.Ioo (0 : ℝ) 1) :=
      (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have h0 : (0 : ℝ) ∉ tsupport (deriv (v n)) := fun h =>
      lt_irrefl _ (ht (tsupport_deriv_subset h)).1
    have h1 : (1 : ℝ) ∉ tsupport (deriv (v n)) := fun h =>
      lt_irrefl _ (ht (tsupport_deriv_subset h)).2
    have hint : ∫ x in Set.Ioo (0 : ℝ) 1, deriv (deriv (v n)) x = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => hdf1 x)
          (hc.intervalIntegrable 0 1),
        image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1, sub_zero]
    have hI : ∫ x in Set.Ioo (0 : ℝ) 1, (- deriv (deriv (v n)) x - 2) = -2 := by
      have e : ∫ x in Set.Ioo (0 : ℝ) 1, (- deriv (deriv (v n)) x - 2) =
          (∫ x in Set.Ioo (0 : ℝ) 1, - deriv (deriv (v n)) x) -
            ∫ _ in Set.Ioo (0 : ℝ) 1, (2 : ℝ) :=
        integral_sub hi1.neg (integrable_const _)
      rw [e, integral_neg, hint]
      simp
    rw [hd2]
    calc (2 : ENNReal) = ‖∫ x in Set.Ioo (0 : ℝ) 1, (- deriv (deriv (v n)) x - 2)‖ₑ := by
          rw [hI, enorm_neg]; exact_mod_cast (Real.enorm_natCast 2).symm
      _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖- deriv (deriv (v n)) x - 2‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun x => - deriv (deriv (v n)) x - 2) 1
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm (fun x => - deriv (deriv (v n)) x - 2) 2
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
          eLpNorm_le_eLpNorm_of_exponent_le one_le_two
            (hc.neg.sub continuous_const).aestronglyMeasurable
  have := ge_of_tendsto' h3 key
  simp at this
