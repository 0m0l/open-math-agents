import OMAStatements.S_mo_363298
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace OMA_mo_363298

open OMA.S_mo_363298 MeasureTheory Set

-- Exponential lintegral helpers
private lemma lintegral_exp_neg_Ioo (k a b : ℝ) (hk : 0 < k) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (-k * t)) =
      ENNReal.ofReal ((Real.exp (-k * a) - Real.exp (-k * b)) / k) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-k * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-k * t)) (Ioo a b) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => le_of_lt (Real.exp_pos _)))]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.exp (-k * x) / k) (Real.exp (-k * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -k * x) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-k * x)) (Real.exp (-k * t) * (-k)) t :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-k * x) / k) (-(Real.exp (-k * t) * (-k)) / k) t :=
      (h2.neg).div_const k
    convert h3 using 1
    field_simp [ne_of_gt hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma lintegral_exp_pos_Ioo (k a b : ℝ) (hk : 0 < k) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (k * t)) =
      ENNReal.ofReal ((Real.exp (k * b) - Real.exp (k * a)) / k) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (k * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (k * t)) (Ioo a b) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => le_of_lt (Real.exp_pos _)))]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => Real.exp (k * x) / k) (Real.exp (k * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => k * x) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (k * x)) (Real.exp (k * t) * k) t :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (k * x) / k) (Real.exp (k * t) * k / k) t :=
      h2.div_const k
    convert h3 using 1
    field_simp [ne_of_gt hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma lintegral_exp_neg_Ioi (k a : ℝ) (hk : 0 < k) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-k * t)) =
      ENNReal.ofReal (Real.exp (-k * a) / k) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-k * t)) (Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -k < 0) a
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun t => le_of_lt (Real.exp_pos _)))]
  congr 1
  have hval := integral_exp_mul_Ioi (by linarith : -k < 0) a
  rw [hval]
  field_simp [ne_of_gt hk]

private lemma lintegral_Ioi_split (a b : ℝ) (hab : a ≤ b) (f : ℝ → ENNReal) :
    ∫⁻ s in Ioi a, f s = (∫⁻ s in Ioo a b, f s) + (∫⁻ s in Ioi b, f s) := by
  have hunion : (Ioi a : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioi b : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) (measure_singleton b)
      simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at hx2
      exact le_antisymm hx2.2 (hx2.1 hx1)
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) (measure_empty (μ := volume))
      exfalso; apply hx2
      rcases hx1 with ⟨h1, _⟩ | h2
      · exact h1
      · exact lt_of_le_of_lt hab h2
  rw [setLIntegral_congr hunion, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]
    intro x ⟨_, h1⟩ h2
    exact not_lt.mpr (le_of_lt h1) h2)]

private lemma lintegral_exp_abs_le (k T s : ℝ) (hk : 0 < k) (hT : 0 < T) (hs0 : 0 < s) (hsT : s < T) :
    ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|)) ≤ ENNReal.ofReal (2 / k) := by
  have hsplit : (Ioo (0 : ℝ) T : Set ℝ) =ᵐ[volume] (Ioo 0 s ∪ Ioo s T : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) (measure_singleton s)
      simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hx2
      exact le_antisymm (by by_contra h; exact not_lt.mpr (hx2.2 (lt_of_not_ge h)) hx1.2) (hx2.1 hx1.1)
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) (measure_empty (μ := volume))
      exfalso; apply hx2
      rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, lt_trans h2 hsT⟩
      · exact ⟨lt_trans hs0 h1, h2⟩
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo (by
    rw [Set.disjoint_left]; intro x ⟨_, h1⟩ ⟨h2, _⟩; linarith)]
  have h1 : ∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.exp (-k * |t - s|)) ≤ ENNReal.ofReal (1 / k) := by
    have heq : ∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.exp (-k * |t - s|)) =
        ENNReal.ofReal (Real.exp (-k * s)) * ∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.exp (k * t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add, abs_of_neg (by linarith [ht.2])]
      congr 2; ring
    rw [heq, lintegral_exp_pos_Ioo k 0 s hk (le_of_lt hs0), ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    apply ENNReal.ofReal_le_ofReal
    have hmul : Real.exp (-k * s) * ((Real.exp (k * s) - Real.exp (k * 0)) / k) =
        (1 - Real.exp (-k * s)) / k := by
      rw [mul_zero, Real.exp_zero, mul_div_assoc', mul_sub, ← Real.exp_add]
      simp [add_neg_cancel]
    rw [hmul]
    have hpos : 0 < Real.exp (-k * s) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hk)
  have h2 : ∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-k * |t - s|)) ≤ ENNReal.ofReal (1 / k) := by
    have heq : ∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-k * |t - s|)) =
        ENNReal.ofReal (Real.exp (k * s)) * ∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-k * t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add, abs_of_pos (by linarith [ht.1])]
      congr 2; ring
    rw [heq, lintegral_exp_neg_Ioo k s T hk (le_of_lt hsT), ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    apply ENNReal.ofReal_le_ofReal
    have hmul : Real.exp (k * s) * ((Real.exp (-k * s) - Real.exp (-k * T)) / k) =
        (1 - Real.exp (k * (s - T))) / k := by
      rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have h0 : k * s + -k * s = 0 := by ring
      have hst : k * s + -k * T = k * (s - T) := by ring
      rw [h0, Real.exp_zero, hst]
    rw [hmul]
    have hpos : 0 < Real.exp (k * (s - T)) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hk)
  calc (∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.exp (-k * |t - s|))) +
        (∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-k * |t - s|)))
      ≤ ENNReal.ofReal (1 / k) + ENNReal.ofReal (1 / k) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 / k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

-- Part 1: Uniform-in-T L¹(0, T) and L∞(T, ∞) estimates
private lemma part1 (k T lam0 M : ℝ) (N : ℝ → ℝ)
    (hk : 0 < k) (hT : 0 < T) (hM : 0 ≤ M) (hN : Measurable N)
    (hbound : ∀ s : ℝ, T < s → |N s| ≤ M) :
    (∫⁻ t in Ioo (0 : ℝ) T, lpMagnitude k lam0 N t ≤
      ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
      ENNReal.ofReal (3 / (2 * k ^ 2)) * l1NormReal T N +
      ENNReal.ofReal (M / k ^ 3)) ∧
    (∀ t : ℝ, T < t →
      lpMagnitude k lam0 N t ≤
        ENNReal.ofReal |lam0| +
        ENNReal.ofReal (1 / k) * l1NormReal T N +
        ENNReal.ofReal (3 * M / (2 * k ^ 2))) := by
  -- Shared bound on the tail integral I_tail = ∫_{s > 0} exp(-ks) |N s| ds
  have hItail : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|) ≤
      l1NormReal T N + ENNReal.ofReal (M / k) := by
    rw [lintegral_Ioi_split 0 T (le_of_lt hT)]
    apply add_le_add
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-k * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      nlinarith [abs_nonneg (N s)]
    · calc ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|)
          ≤ ∫⁻ s in Ioi T, ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-k * s)) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              rw [← ENNReal.ofReal_mul hM]
              apply ENNReal.ofReal_le_ofReal
              have := hbound s hs
              nlinarith [Real.exp_pos (-k * s)]
        _ = ENNReal.ofReal M * ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s)) :=
              lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (M * (Real.exp (-k * T) / k)) := by
              rw [lintegral_exp_neg_Ioi k T hk, ← ENNReal.ofReal_mul hM]
        _ ≤ ENNReal.ofReal (M / k) := by
              apply ENNReal.ofReal_le_ofReal
              have hexp : Real.exp (-k * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hk)
  constructor
  · -- (1a) L¹(0, T) bound
    dsimp only [lpMagnitude]
    rw [lintegral_add_left (by fun_prop)]
    -- First term
    have hterm1 : ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * t)) *
          (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|)) ≤
        ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
        ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
        ENNReal.ofReal (M / (2 * k ^ 3)) := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_Ioo k 0 T hk (le_of_lt hT)]
      have hexp_le : ENNReal.ofReal ((Real.exp (-k * 0) - Real.exp (-k * T)) / k) ≤ ENNReal.ofReal (1 / k) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_zero, Real.exp_zero]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-k * T)]) (le_of_lt hk)
      calc ENNReal.ofReal ((Real.exp (-k * 0) - Real.exp (-k * T)) / k) *
              (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
                ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|))
          ≤ ENNReal.ofReal (1 / k) *
              (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
                (l1NormReal T N + ENNReal.ofReal (M / k))) := by
              gcongr
        _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
            (ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k))) * l1NormReal T N +
            (ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k)) := by
              ring
        _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
            ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
            ENNReal.ofReal (M / (2 * k ^ 3)) := by
              have h12 : ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) = ENNReal.ofReal (1 / (2 * k ^ 2)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ne_of_gt hk]
              have h13 : ENNReal.ofReal (1 / (2 * k ^ 2)) * ENNReal.ofReal (M / k) = ENNReal.ofReal (M / (2 * k ^ 3)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ne_of_gt hk]
              rw [h12, h13]
    -- Second term via Tonelli
    have hterm2 : ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) ≤
        ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hswap : (∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) := by
        apply lintegral_lintegral_swap
        exact (ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_abs.measurable.comp measurable_sub))).mul
            (continuous_abs.measurable.comp (hN.comp measurable_snd)))).aemeasurable
      rw [hswap, lintegral_Ioi_split 0 T (le_of_lt hT)]
      have hinner_l : ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
          ENNReal.ofReal (2 / k) * l1NormReal T N := by
        calc ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
            = ∫⁻ s in Ioo (0 : ℝ) T, (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|))) *
                ENNReal.ofReal |N s| := by
                refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
                rw [← lintegral_mul_const _ (by fun_prop)]
                refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
                rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
          _ ≤ ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (2 / k) * ENNReal.ofReal |N s| := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                gcongr
                exact lintegral_exp_abs_le k T s hk hT hs.1 hs.2
          _ = ENNReal.ofReal (2 / k) * l1NormReal T N :=
                lintegral_const_mul _ (by fun_prop)
      have hinner_r : ∫⁻ s in Ioi T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
          ENNReal.ofReal (M / k ^ 2) := by
        calc ∫⁻ s in Ioi T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
            ≤ ∫⁻ s in Ioi T, ENNReal.ofReal (M * Real.exp (k * T) / k) * ENNReal.ofReal (Real.exp (-k * s)) := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                have hinner : ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
                    ENNReal.ofReal (Real.exp (-k * s) * |N s|) *
                      ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (k * t)) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
                  rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _)),
                      abs_of_neg (by linarith [ht.2, mem_Ioi.mp hs])]
                  congr 1
                  have : Real.exp (-k * -(t - s)) = Real.exp (-k * s) * Real.exp (k * t) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [this]; ring
                rw [hinner, lintegral_exp_pos_Ioo k 0 T hk (le_of_lt hT),
                    ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _)),
                    ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have hNs : |N s| ≤ M := hbound s hs
                have hsub : Real.exp (k * T) - Real.exp (k * 0) ≤ Real.exp (k * T) := by
                  linarith [Real.exp_pos (k * 0)]
                have hpos1 : 0 ≤ Real.exp (-k * s) := le_of_lt (Real.exp_pos _)
                have hpos2 : 0 ≤ (Real.exp (k * T) - Real.exp (k * 0)) / k := by
                  rw [mul_zero, Real.exp_zero]
                  exact div_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ k * T)]) (le_of_lt hk)
                calc Real.exp (-k * s) * |N s| * ((Real.exp (k * T) - Real.exp (k * 0)) / k)
                    ≤ Real.exp (-k * s) * M * (Real.exp (k * T) / k) := by
                        gcongr
                  _ = M * Real.exp (k * T) / k * Real.exp (-k * s) := by ring
          _ = ENNReal.ofReal (M * Real.exp (k * T) / k) * ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s)) :=
                lintegral_const_mul _ (by fun_prop)
          _ = ENNReal.ofReal (M / k ^ 2) := by
                rw [lintegral_exp_neg_Ioi k T hk, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hexp : Real.exp (k * T) * Real.exp (-k * T) = 1 := by
                  rw [← Real.exp_add]; simp [add_neg_cancel]
                field_simp [ne_of_gt hk]
                have hneg : -(k * T) = -k * T := by ring
                rw [hneg]
                calc M * Real.exp (k * T) * Real.exp (-k * T)
                    = M * (Real.exp (k * T) * Real.exp (-k * T)) := by ring
                  _ = M := by rw [hexp, mul_one]
      calc ENNReal.ofReal (1 / (2 * k)) *
              ((∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) +
               (∫⁻ s in Ioi T, ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)))
          ≤ ENNReal.ofReal (1 / (2 * k)) * (ENNReal.ofReal (2 / k) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2)) := by
              gcongr
        _ = (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 / k)) * l1NormReal T N +
            (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k ^ 2)) := by ring
        _ = ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3)) := by
              have h1 : ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 / k) = ENNReal.ofReal (1 / k ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ne_of_gt hk]
              have h2 : ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k ^ 2) = ENNReal.ofReal (M / (2 * k ^ 3)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ne_of_gt hk]
              rw [h1, h2]
    calc _ ≤ (ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
              ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
              ENNReal.ofReal (M / (2 * k ^ 3))) +
             (ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3))) :=
               add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
          (ENNReal.ofReal (1 / (2 * k ^ 2)) + ENNReal.ofReal (1 / k ^ 2)) * l1NormReal T N +
          (ENNReal.ofReal (M / (2 * k ^ 3)) + ENNReal.ofReal (M / (2 * k ^ 3))) := by ring
      _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
          ENNReal.ofReal (3 / (2 * k ^ 2)) * l1NormReal T N +
          ENNReal.ofReal (M / k ^ 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            have ha : 1 / (2 * k ^ 2) + 1 / k ^ 2 = 3 / (2 * k ^ 2) := by field_simp [ne_of_gt hk]; ring
            have hb : M / (2 * k ^ 3) + M / (2 * k ^ 3) = M / k ^ 3 := by field_simp [ne_of_gt hk]; ring
            rw [ha, hb]
  · -- (1b) L∞(T, ∞) bound
    intro t ht
    dsimp only [lpMagnitude]
    have hexp_t : ENNReal.ofReal (Real.exp (-k * t)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
    have hterm1 : ENNReal.ofReal (Real.exp (-k * t)) *
          (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|)) ≤
        ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
        ENNReal.ofReal (M / (2 * k ^ 2)) := by
      calc _ ≤ 1 * (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) *
              (l1NormReal T N + ENNReal.ofReal (M / k))) := by gcongr
        _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) := by ring
        _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (M / (2 * k ^ 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 2; field_simp [ne_of_gt hk]
    have hterm2 : ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) ≤
        ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
      rw [lintegral_Ioi_split 0 T (le_of_lt hT)]
      have hleft : ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤ l1NormReal T N := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        apply ENNReal.ofReal_le_ofReal
        have hexp : Real.exp (-k * |t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t - s)])
        nlinarith [abs_nonneg (N s)]
      have hright : ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤ ENNReal.ofReal (2 * M / k) := by
        rw [lintegral_Ioi_split T t (le_of_lt ht)]
        have hr1 : ∫⁻ s in Ioo T t, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤ ENNReal.ofReal (M / k) := by
          calc ∫⁻ s in Ioo T t, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
              ≤ ∫⁻ s in Ioo T t, ENNReal.ofReal (M * Real.exp (-k * t)) * ENNReal.ofReal (Real.exp (k * s)) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  rw [abs_of_pos (by linarith [hs.2])]
                  have h1 : Real.exp (-k * (t - s)) = Real.exp (-k * t) * Real.exp (k * s) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [h1]
                  have := hbound s hs.1
                  have hpos := mul_pos (Real.exp_pos (-k * t)) (Real.exp_pos (k * s))
                  nlinarith
            _ = ENNReal.ofReal (M * Real.exp (-k * t)) * ∫⁻ s in Ioo T t, ENNReal.ofReal (Real.exp (k * s)) :=
                  lintegral_const_mul _ (by fun_prop)
            _ ≤ ENNReal.ofReal (M / k) := by
                  rw [lintegral_exp_pos_Ioo k T t hk (le_of_lt ht), ← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  have hexp : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
                    rw [← Real.exp_add]; simp [neg_add_cancel]
                  have hsub : Real.exp (k * t) - Real.exp (k * T) ≤ Real.exp (k * t) := by
                    linarith [Real.exp_pos (k * T)]
                  have h1 : M * Real.exp (-k * t) * ((Real.exp (k * t) - Real.exp (k * T)) / k) ≤
                      M * Real.exp (-k * t) * (Real.exp (k * t) / k) := by
                    gcongr
                  calc M * Real.exp (-k * t) * ((Real.exp (k * t) - Real.exp (k * T)) / k)
                      ≤ M * Real.exp (-k * t) * (Real.exp (k * t) / k) := h1
                    _ = M * (Real.exp (-k * t) * Real.exp (k * t)) / k := by ring
                    _ = M / k := by rw [hexp, mul_one]
        have hr2 : ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤ ENNReal.ofReal (M / k) := by
          calc ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
              ≤ ∫⁻ s in Ioi t, ENNReal.ofReal (M * Real.exp (k * t)) * ENNReal.ofReal (Real.exp (-k * s)) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  rw [abs_of_neg (by linarith [mem_Ioi.mp hs])]
                  have h1 : Real.exp (-k * -(t - s)) = Real.exp (k * t) * Real.exp (-k * s) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [h1]
                  have := hbound s (lt_trans ht hs)
                  have hpos := mul_pos (Real.exp_pos (k * t)) (Real.exp_pos (-k * s))
                  nlinarith
            _ = ENNReal.ofReal (M * Real.exp (k * t)) * ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-k * s)) :=
                  lintegral_const_mul _ (by fun_prop)
            _ = ENNReal.ofReal (M / k) := by
                  rw [lintegral_exp_neg_Ioi k t hk, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have hexp : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
                    rw [← Real.exp_add]; simp [add_neg_cancel]
                  calc M * Real.exp (k * t) * (Real.exp (-k * t) / k)
                      = M * (Real.exp (k * t) * Real.exp (-k * t)) / k := by ring
                    _ = M / k := by rw [hexp, mul_one]
        calc _ ≤ ENNReal.ofReal (M / k) + ENNReal.ofReal (M / k) := add_le_add hr1 hr2
          _ = ENNReal.ofReal (2 * M / k) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
      calc ENNReal.ofReal (1 / (2 * k)) *
              ((∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) +
               (∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)))
          ≤ ENNReal.ofReal (1 / (2 * k)) * (l1NormReal T N + ENNReal.ofReal (2 * M / k)) := by gcongr
        _ = ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 * M / k) := by ring
        _ = ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 2; field_simp [ne_of_gt hk]
    calc _ ≤ (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
              ENNReal.ofReal (M / (2 * k ^ 2))) +
             (ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2)) :=
               add_le_add hterm1 hterm2
      _ = ENNReal.ofReal |lam0| +
          (ENNReal.ofReal (1 / (2 * k)) + ENNReal.ofReal (1 / (2 * k))) * l1NormReal T N +
          (ENNReal.ofReal (M / (2 * k ^ 2)) + ENNReal.ofReal (M / k ^ 2)) := by ring
      _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / k) * l1NormReal T N +
          ENNReal.ofReal (3 * M / (2 * k ^ 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            have ha : 1 / (2 * k) + 1 / (2 * k) = 1 / k := by field_simp [ne_of_gt hk]; ring
            have hb : M / (2 * k ^ 2) + M / k ^ 2 = 3 * M / (2 * k ^ 2) := by field_simp [ne_of_gt hk]; ring
            rw [ha, hb]

-- Part 2a: Nonlinearity linearization
private lemma part2a (T q C₀ ν : ℝ) (a b : ℝ → ℝ)
    (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ t : ℝ, |a t| ≤ C₀ * ν) (hbB : ∀ t : ℝ, |b t| ≤ C₀ * ν) :
    l1NormReal T (fun t => cubicNonlin q (a t) (b t)) ≤
      ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
        (l1NormReal T a + l1NormReal T b) := by
  dsimp only [l1NormReal]
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards with t
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hab : |a t + b t| ≤ |a t| + |b t| := abs_add_le (a t) (b t)
  have hsmall : |a t + b t| ≤ 2 * C₀ * ν := by linarith [haB t, hbB t]
  have hν2 : ν ^ 2 ≤ ν := by nlinarith
  have h1 : |cubicNonlin q (a t) (b t)| ≤ (3 * |q| * |a t + b t| + |a t + b t| ^ 2) * |a t + b t| := by
    dsimp only [cubicNonlin]
    calc |3 * q * (a t + b t) ^ 2 + (a t + b t) ^ 3|
        ≤ |3 * q * (a t + b t) ^ 2| + |(a t + b t) ^ 3| := abs_add_le _ _
      _ = 3 * |q| * |a t + b t| ^ 2 + |a t + b t| ^ 3 := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = (3 * |q| * |a t + b t| + |a t + b t| ^ 2) * |a t + b t| := by ring
  have h2 : 3 * |q| * |a t + b t| + |a t + b t| ^ 2 ≤ (6 * |q| * C₀ + 4 * C₀ ^ 2) * ν := by
    have hsq : |a t + b t| ^ 2 ≤ (2 * C₀ * ν) ^ 2 := by nlinarith [abs_nonneg (a t + b t)]
    nlinarith [abs_nonneg q, sq_nonneg C₀]
  have h3 : 0 ≤ (6 * |q| * C₀ + 4 * C₀ ^ 2) * ν := by positivity
  nlinarith [abs_nonneg (a t + b t)]

-- Part 2b: Continuous bootstrap closure
private lemma part2b (X : ℝ → ℝ) (C₁ C₂ C₃ C₄ ν : ℝ)
    (hcont : ContinuousOn X (Ici 0))
    (hnn : ∀ T : ℝ, 0 ≤ T → 0 ≤ X T)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hν : 0 < ν)
    (h0 : X 0 ≤ C₁ * ν)
    (hsmall : C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2 < 1 / 2)
    (hboot : ∀ T : ℝ, 0 ≤ T →
      X T ≤ C₁ * ν + C₂ * ν * X T + C₃ * (X T) ^ 2 + C₄ * (X T) ^ 3) :
    ∀ T : ℝ, 0 ≤ T → X T ≤ 2 * C₁ * ν := by
  intro T hT
  by_contra hgt
  push_neg at hgt
  have hIcc : Icc 0 T ⊆ Ici 0 := fun x hx => hx.1
  have hmem : 2 * C₁ * ν ∈ Icc (X 0) (X T) := ⟨by nlinarith, le_of_lt hgt⟩
  obtain ⟨T₀, hT₀_mem, hT₀_eq⟩ := intermediate_value_Icc hT (hcont.mono hIcc) hmem
  have hT₀_boot := hboot T₀ hT₀_mem.1
  rw [hT₀_eq] at hT₀_boot
  have hpos : 0 < 2 * C₁ * ν := by positivity
  have hrew : C₂ * ν * (2 * C₁ * ν) + C₃ * (2 * C₁ * ν) ^ 2 + C₄ * (2 * C₁ * ν) ^ 3 =
      (C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2) * (2 * C₁ * ν) := by ring
  nlinarith

-- Part 3: Exact L¹(0, T) response to pure (T, ∞) tail forcing
private lemma part3 (k T M : ℝ) (hk : 0 < k) (hT : 0 < T) (hM : 0 < M) :
    let N : ℝ → ℝ := Set.indicator (Ioi T) (fun _ => M)
    l1NormReal T N = 0 ∧
    ∫⁻ t in Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3)) ∧
    0 < ∫⁻ t in Ioo (0 : ℝ) T, lpMagnitude k 0 N t := by
  intro N
  have hl1 : l1NormReal T N = 0 := by
    dsimp only [l1NormReal, N]
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun t ht => by
      have hnot : t ∉ Ioi T := not_lt.mpr (le_of_lt ht.2)
      simp [Set.indicator_of_notMem hnot]), lintegral_zero]
  have hItail : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|) =
      ENNReal.ofReal (M * Real.exp (-k * T) / k) := by
    rw [lintegral_Ioi_split 0 T (le_of_lt hT)]
    have h1 : ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun s hs => by
        have hnot : s ∉ Ioi T := not_lt.mpr (le_of_lt hs.2)
        simp [N, Set.indicator_of_notMem hnot]), lintegral_zero]
    have h2 : ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) =
        ENNReal.ofReal (M * Real.exp (-k * T) / k) := by
      have heq : ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) =
          ENNReal.ofReal M * ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
        rw [← ENNReal.ofReal_mul (le_of_lt hM)]
        simp [N, Set.indicator_of_mem hs, abs_of_pos hM, mul_comm]
      rw [heq, lintegral_exp_neg_Ioi k T hk, ← ENNReal.ofReal_mul (le_of_lt hM)]
      congr 1; ring
    rw [h1, zero_add, h2]
  have hIexact : ∫⁻ t in Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3)) := by
    have hpt : ∀ t ∈ Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
        ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) *
          (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by
      intro t ht
      dsimp only [lpMagnitude]
      rw [abs_zero, ENNReal.ofReal_zero, zero_add, hItail]
      have hsec : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
          ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)) := by
        rw [lintegral_Ioi_split 0 T (le_of_lt hT)]
        have h1 : ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun s hs => by
            have hnot : s ∉ Ioi T := not_lt.mpr (le_of_lt hs.2)
            simp [N, Set.indicator_of_notMem hnot]), lintegral_zero]
        have h2 : ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
            ENNReal.ofReal (M * Real.exp (k * t)) * ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (-k * s)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), abs_of_neg (by linarith [ht.2, mem_Ioi.mp hs])]
          simp only [N, Set.indicator_of_mem hs, abs_of_pos hM]
          congr 1
          have : Real.exp (-k * -(t - s)) = Real.exp (k * t) * Real.exp (-k * s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        rw [h1, zero_add, h2, lintegral_exp_neg_Ioi k T hk,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hsec]
      have hcoef : ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k) =
          ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [ne_of_gt hk]
      calc ENNReal.ofReal (Real.exp (-k * t)) *
              (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k)) +
            ENNReal.ofReal (1 / (2 * k)) *
              (ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)))
          = (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k)) *
              (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by ring
        _ = ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) *
              (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by rw [hcoef]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        lintegral_const_mul _ (by fun_prop),
        lintegral_add_left (by fun_prop),
        lintegral_exp_neg_Ioo k 0 T hk (le_of_lt hT),
        lintegral_exp_pos_Ioo k 0 T hk (le_of_lt hT),
        ← ENNReal.ofReal_add (by
          rw [mul_zero, Real.exp_zero]
          exact div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -k * T ≤ 0)]) (le_of_lt hk))
          (by
          rw [mul_zero, Real.exp_zero]
          exact div_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ k * T)]) (le_of_lt hk)),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_zero, Real.exp_zero, mul_zero, Real.exp_zero]
    have h1 : Real.exp (-k * T) * Real.exp (k * T) = 1 := by
      rw [← Real.exp_add]; simp [neg_add_cancel]
    have h2 : Real.exp (-k * T) * Real.exp (-k * T) = Real.exp (-2 * k * T) := by
      rw [← Real.exp_add]; congr 1; ring
    calc M * Real.exp (-k * T) / (2 * k ^ 2) * ((1 - Real.exp (-k * T)) / k + (Real.exp (k * T) - 1) / k)
        = M * (Real.exp (-k * T) * Real.exp (k * T) - Real.exp (-k * T) * Real.exp (-k * T)) / (2 * k ^ 3) := by
            field_simp [ne_of_gt hk]; ring
      _ = M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3) := by rw [h1, h2]
  refine ⟨hl1, hIexact, ?_⟩
  rw [hIexact]
  apply ENNReal.ofReal_pos.mpr
  have hexp : Real.exp (-2 * k * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hnum : 0 < M * (1 - Real.exp (-2 * k * T)) := mul_pos hM (by linarith)
  exact div_pos hnum (by positivity)

end OMA_mo_363298

theorem OMA.solution : type_of% @OMA.S_mo_363298.main := by
  exact ⟨OMA_mo_363298.part1, OMA_mo_363298.part2a, OMA_mo_363298.part2b, OMA_mo_363298.part3⟩
