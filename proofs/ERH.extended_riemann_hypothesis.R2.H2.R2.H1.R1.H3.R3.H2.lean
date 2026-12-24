import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3

/-!
# Mellin evaluation of the smoothed Mobius sum in absolute convergence

Proves `OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3.H2`:
for `1 < s.re`, `χ.LFunction s * (s * (s + 1) * mellin B (-s - 1)) = 1`.

Credit: @mauricerobert2004-sys
-/

open DirichletCharacter Finset Filter MeasureTheory Set Topology
open scoped ArithmeticFunction.Moebius Classical

private lemma B_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ a : (ZMod q)ˣ, χ a.val *
      ((∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
        (μ n : ℝ) * max 0 (x - n) else 0 : ℝ) : ℂ)) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (μ n : ℂ) * (max 0 (x - n) : ℝ) := by
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hu : IsUnit (n : ZMod q)
  · obtain ⟨u, hu_eq⟩ := hu
    have huniq : ∀ a : (ZMod q)ˣ, ((n : ZMod q) = a.val) ↔ a = u := by
      intro a
      rw [← hu_eq, Units.ext_iff]
      exact eq_comm
    rw [Finset.sum_eq_single u]
    · simp [← hu_eq]
      ring
    · intro a _ ha
      have hne : (n : ZMod q) ≠ a.val := fun h => ha ((huniq a).mp h)
      simp [hne]
    · intro hu_mem
      exact absurd (Finset.mem_univ u) hu_mem
  · have hχ0 : χ (n : ZMod q) = 0 := χ.map_nonunit hu
    have hnone : ∀ a : (ZMod q)ˣ, (n : ZMod q) ≠ a.val := fun a h =>
      hu ⟨a, h.symm⟩
    simp [hχ0, hnone]

private lemma B_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (μ n : ℂ) * (max 0 (x - n) : ℝ)) =
      ∑' n : ℕ, if n = 0 then 0 else χ n * (μ n : ℂ) * (max 0 (x - n) : ℝ) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      rw [Finset.mem_Icc] at hn
      omega
    simp [hn0]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hgt : ⌊x⌋₊ < n := by
        rw [Finset.mem_Icc] at hn
        omega
      have hxlt : x < n := Nat.lt_of_floor_lt hgt
      have hmax : max 0 (x - n) = 0 := max_eq_left (sub_nonpos.mpr hxlt.le)
      simp [hn0, hmax]

private lemma term_integral {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : ℝ in Ioi (0 : ℝ),
        (x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ) =
      (n : ℂ) ^ (-s) / (s * (s + 1)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre1 : (-s - 1 : ℂ).re < -1 := by simp; linarith
  have hre2 : (-s - 2 : ℂ).re < -1 := by simp; linarith
  have hint1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hre1 hn0
  have hint2 : IntegrableOn (fun x : ℝ => (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi (n : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hre2 hn0).const_mul (n : ℂ)
  have heq : EqOn
      (fun x : ℝ => (x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ))
      (Set.indicator (Ioi (n : ℝ))
        (fun x : ℝ => (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2)))
      (Ioi (0 : ℝ)) := by
    intro x hx
    by_cases hxn : (n : ℝ) < x
    · have hmax : max 0 (x - n) = x - n := max_eq_right (sub_nonneg.mpr hxn.le)
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      simp only [Set.indicator_apply, Set.mem_Ioi, hxn, ↓reduceIte, hmax, Complex.ofReal_sub]
      calc
        (x : ℂ) ^ (-s - 2) * ((x : ℂ) - n)
            = (x : ℂ) ^ (-s - 2) * (x : ℂ) ^ (1 : ℂ) - n * (x : ℂ) ^ (-s - 2) := by
              rw [Complex.cpow_one]; ring
        _ = (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2) := by
              rw [← Complex.cpow_add _ _ hx0]
              ring_nf
    · have hmax : max 0 (x - n) = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hxn))
      simp only [Set.indicator_apply, Set.mem_Ioi, hxn, ↓reduceIte, hmax, Complex.ofReal_zero,
        mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hn0.le)]
  rw [integral_sub hint1 hint2, integral_const_mul]
  rw [integral_Ioi_cpow_of_lt hre1 hn0, integral_Ioi_cpow_of_lt hre2 hn0]
  have h1 : (-s - 1 + 1 : ℂ) = -s := by ring
  have h2 : (-s - 2 + 1 : ℂ) = -s - 1 := by ring
  rw [h1, h2]
  have hpow : (n : ℂ) * ((n : ℂ) ^ (-s - 1)) = (n : ℂ) ^ (-s) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (n : ℂ)]
    rw [← Complex.cpow_add _ _ hnc]
    ring_nf
  calc
    -(n : ℂ) ^ (-s) / -s - (n : ℂ) * (-(n : ℂ) ^ (-s - 1) / (-s - 1))
        = (n : ℂ) ^ (-s) / s - ((n : ℂ) * (n : ℂ) ^ (-s - 1)) / (s + 1) := by
          rw [show (-s - 1 : ℂ) = -(s + 1) by ring]
          field_simp [hs0, hs1]
    _ = (n : ℂ) ^ (-s) / s - (n : ℂ) ^ (-s) / (s + 1) := by rw [hpow]
    _ = (n : ℂ) ^ (-s) / (s * (s + 1)) := by
          field_simp [hs0, hs1]
          ring

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3.H2 := by
  intro q _ _hq χ _ M B s hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hmellin :
      mellin (fun x => ∑ a : (ZMod q)ˣ, χ a.val *
        ((∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
          (μ n : ℝ) * max 0 (x - n) else 0 : ℝ) : ℂ)) (-s - 1) =
      LSeries (fun n : ℕ => χ n * (μ n : ℂ)) s / (s * (s + 1)) := by
    unfold mellin
    have hintegrand : EqOn
        (fun x : ℝ => (x : ℂ) ^ (-s - 1 - 1) • ∑ a : (ZMod q)ˣ, χ a.val *
          ((∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
            (μ n : ℝ) * max 0 (x - n) else 0 : ℝ) : ℂ))
        (fun x : ℝ => ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          (χ n * (μ n : ℂ)) * ((x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ)))
        (Ioi (0 : ℝ)) := by
      intro x _hx
      dsimp only
      rw [smul_eq_mul, B_eq_sum χ x]
      have htsum_rhs :
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else
            χ n * (μ n : ℂ) * ((x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ))) =
          ∑ n ∈ Icc 1 ⌊x⌋₊,
            χ n * (μ n : ℂ) * ((x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ)) := by
        rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
          simp [hn0]
        · intro n hn
          by_cases hn0 : n = 0
          · simp [hn0]
          · have hgt : ⌊x⌋₊ < n := by rw [Finset.mem_Icc] at hn; omega
            have hmax : max 0 (x - n) = 0 :=
              max_eq_left (sub_nonpos.mpr (Nat.lt_of_floor_lt hgt).le)
            simp [hn0, hmax]
      rw [htsum_rhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hexp : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hintegrand]
    let g : ℕ → ℝ → ℂ := fun n x =>
      if n = 0 then 0 else (χ n * (μ n : ℂ)) * ((x : ℂ) ^ (-s - 2) * (max 0 (x - (n : ℝ)) : ℝ))
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Ioi (0 : ℝ))) := by
      intro n
      by_cases hn : n = 0
      · simp only [g, hn, ↓reduceIte]
        exact aestronglyMeasurable_const
      · simp only [g, hn, ↓reduceIte]
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
        · intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).continuousWithinAt
        · exact (Complex.continuous_ofReal.comp
            (continuous_const.max (continuous_id.sub continuous_const))).continuousOn
    have hbound : ∑' n : ℕ, ∫⁻ x : ℝ in Ioi (0 : ℝ), enorm (g n x) ≠ ⊤ := by
      have hre_bound : ∀ n : ℕ,
          ∫⁻ x : ℝ in Ioi (0 : ℝ), enorm (g n x) ≤
            ENNReal.ofReal (if n = 0 then 0 else (n : ℝ) ^ (-s.re) / s.re) := by
        intro n
        by_cases hn0 : n = 0
        · simp [g, hn0]
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          simp only [hn0, ↓reduceIte]
          let maj : ℝ → ℝ := Set.indicator (Ioi (n : ℝ)) (fun t : ℝ => t ^ (-s.re - 1))
          have hmaj_int : IntegrableOn maj (Ioi (0 : ℝ)) := by
            rw [integrableOn_indicator_iff measurableSet_Ioi,
              Set.inter_eq_left.mpr (Ioi_subset_Ioi hn_pos.le)]
            exact integrableOn_Ioi_rpow_of_lt (by linarith) hn_pos
          have hmaj_nonneg : ∀ x, 0 ≤ maj x := fun x => by
            dsimp only [maj]
            by_cases hxn : (n : ℝ) < x
            · simp only [Set.indicator_apply, Set.mem_Ioi, hxn, ↓reduceIte]
              exact Real.rpow_nonneg (hn_pos.trans hxn).le _
            · simp only [Set.indicator_apply, Set.mem_Ioi, hxn, ↓reduceIte, le_refl]
          have hle_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
              enorm (g n x) ≤ ENNReal.ofReal (maj x) := by
            refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => ?_
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [g, hn0, ↓reduceIte, maj, Set.indicator_apply, Set.mem_Ioi]
            by_cases hxn : (n : ℝ) < x
            · simp only [hxn, ↓reduceIte]
              have h2 : ‖(μ n : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              have hcpow : ‖(x : ℂ) ^ (-s - 2)‖ = x ^ (-s.re - 2) := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
                simp
              have hmax_le : ‖((max 0 (x - (n : ℝ)) : ℝ) : ℂ)‖ ≤ x := by
                rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
                exact max_le hx.le (by linarith)
              rw [norm_mul, norm_mul, norm_mul, hcpow]
              calc
                ‖χ n‖ * ‖(μ n : ℂ)‖ * (x ^ (-s.re - 2) * ‖((max 0 (x - (n : ℝ)) : ℝ) : ℂ)‖)
                    ≤ 1 * 1 * (x ^ (-s.re - 2) * x) := by
                      gcongr
                      exact χ.norm_le_one n
                _ = x ^ (-s.re - 1) := by
                      rw [one_mul, one_mul, show (-s.re - 1 : ℝ) = (-s.re - 2) + 1 by ring,
                        Real.rpow_add hx, Real.rpow_one]
            · have hmax : max 0 (x - (n : ℝ)) = 0 :=
                max_eq_left (sub_nonpos.mpr (le_of_not_gt hxn))
              simp only [hxn, ↓reduceIte, hmax, Complex.ofReal_zero, mul_zero, norm_zero, le_refl]
          have hlin : ∫⁻ x : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (maj x) =
              ENNReal.ofReal (∫ x : ℝ in Ioi (0 : ℝ), maj x) :=
            (ofReal_integral_eq_lintegral_ofReal hmaj_int (ae_of_all _ hmaj_nonneg)).symm
          have hint_val : ∫ x : ℝ in Ioi (0 : ℝ), maj x = (n : ℝ) ^ (-s.re) / s.re := by
            rw [setIntegral_indicator measurableSet_Ioi,
              Set.inter_eq_right.mpr (Ioi_subset_Ioi hn_pos.le)]
            rw [integral_Ioi_rpow_of_lt (by linarith) hn_pos]
            have hadd : -s.re - 1 + 1 = -s.re := by ring
            rw [hadd]
            ring
          exact (lintegral_mono_ae hle_ae).trans_eq (hlin.trans (congrArg ENNReal.ofReal hint_val))
      have hsum_real : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) / s.re) := by
        have hs_nat : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) :=
          Real.summable_nat_rpow_inv.mpr hs
        refine (hs_nat.div_const s.re).congr fun n => ?_
        by_cases hn0 : n = 0
        · simp [hn0, Real.zero_rpow (by linarith : s.re ≠ 0)]
        · simp [hn0, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hre_bound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        split_ifs
        · exact le_rfl
        · positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum hmeas hbound]
    have hterm : ∀ n : ℕ, ∫ x : ℝ in Ioi (0 : ℝ), g n x =
        if n = 0 then 0 else
          LSeries.term (fun k : ℕ => χ k * (μ k : ℂ)) s n / (s * (s + 1)) := by
      intro n
      by_cases hn0 : n = 0
      · simp [g, hn0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        simp only [g, hn0, ↓reduceIte]
        rw [integral_const_mul, term_integral hs hn1, LSeries.term_def]
        simp only [hn0, ↓reduceIte]
        rw [Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
    simp_rw [hterm]
    have hLterm : ∀ n : ℕ,
        (if n = 0 then (0 : ℂ) else
          LSeries.term (fun k : ℕ => χ k * (μ k : ℂ)) s n / (s * (s + 1))) =
          LSeries.term (fun k : ℕ => χ k * (μ k : ℂ)) s n / (s * (s + 1)) := by
      intro n
      by_cases hn0 : n = 0 <;> simp [hn0, LSeries.term_def]
    simp_rw [hLterm, div_eq_mul_inv, tsum_mul_right]
    rfl
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hmellin]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  calc
    LSeries (fun n : ℕ => χ n) s *
        (s * (s + 1) * (LSeries (fun n : ℕ => χ n * (μ n : ℂ)) s / (s * (s + 1))))
        = LSeries (fun n : ℕ => χ n) s * LSeries (fun n : ℕ => χ n * (μ n : ℂ)) s := by
          rw [mul_div_cancel₀ _ (mul_ne_zero hs0 hs1)]
    _ = 1 := hmul
