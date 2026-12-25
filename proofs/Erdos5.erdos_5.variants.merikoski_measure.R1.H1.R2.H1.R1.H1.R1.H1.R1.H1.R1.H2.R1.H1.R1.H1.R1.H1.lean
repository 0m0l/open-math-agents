import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @wholien (assembly, contour shift, general primitive functional equation),
-- @bigdegenenergy (truncated Perron formula, gamma-factor growth, left-line bound framework),
-- @carterleffen (Perron kernel lemmas).

/-!
Truncated explicit formula (Davenport, Multiplicative Number Theory, ch. 17 & 19) for
non-quadratic primitive Dirichlet characters `χ` mod `d > 2`.

Combines four components, none of which assumes `χ ^ 2 = 1`:
1. Truncated Perron formula (`OMA.P_nonquad_perron`, ported from the merged quadratic twin
   `proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean`).
2. Contour shift to `Re s = -1/2` (`OMA.P_merikoski_contour_shift`, reusing
   `contour_shift_all_primitive` from PR #357299).
3. Gamma-factor growth on `Re s = -1/2` and `3/2` (`E5Zeta23` + `OMA.P_nonquad_gamma`, ported
   from the merged quadratic twin
   `proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean`).
4. General primitive functional equation on `Re s = -1/2` (`OMA.P_nonquad_funceq`, adapting
   the merged quadratic twin using `IsPrimitive.completedLFunction_one_sub` and `gammaFactor χ⁻¹ = gammaFactor χ`).

Attribution: the DigammaSeries and StirlingVert blocks below (namespace E5Zeta23) are copied with a
namespace rename from proofs/riemannZeta.distinct_prop_lt.R1.H3.lean in open-math-agents, which
adapts Zeta23 (Copyright 2026 Anthropic, PBC), licensed under the Apache License, Version 2.0.
See that file for the full license text and notices.
-/


namespace OMA.P_nonquad_perron

namespace PortE
open Filter MeasureTheory Finset Classical
open scoped BigOperators Topology
lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-σ) ≤ (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - σ)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (1 - σ) (Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne')).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hk1_pos hx.1.le
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hxpos.ne')
      convert h using 1; ring
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ))
      (fun x => (1 - σ) * x ^ (-σ)) hlt hcont hdiff
    have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
    rw [hden, div_one] at hslope
    have hge : (k : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hc1.le) hc2.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
    nlinarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤
      1 + 1 / (σ - 1) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        1 + ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) := by
      have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Icc 2 N)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Real.one_rpow, zero_add]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      simp [hk0]
    rw [hsplit]
    have htele_sum : ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
      by_cases hN2 : N < 2
      · have hemp : Icc 2 N = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty]; positivity
      push Not at hN2
      calc ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) :=
            sum_le_sum fun k hk => hstep k (mem_Icc.mp hk).1
        _ = (∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ))) / (σ - 1) := by
            rw [sum_div]
        _ = (1 - (N : ℝ) ^ (1 - σ)) / (σ - 1) := by
            congr 1
            have htel : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Icc 2 M, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) =
                  1 - (M : ℝ) ^ (1 - σ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hIcc, sum_insert (by simp), ih]
                simp only [Nat.add_sub_cancel]; ring
            exact htel N hN2
        _ ≤ 1 / (σ - 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1 - σ)]
    linarith
  have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Eventually.of_forall hpart)
end PortE

namespace PortP
open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval
noncomputable section

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectIntegral (fun s => c * f s) a b T = c * rectIntegral f a b T := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s + g s) a b T =
      rectIntegral f a b T + rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hf1 hg1,
      intervalIntegral.integral_add hf2 hg2,
      intervalIntegral.integral_add hf3 hg3,
      intervalIntegral.integral_add hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((Real.arctan (T / d) - Real.arctan ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, Real.arctan_neg]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T
/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, Real.arctan_neg]
    congr 1; ring
  have h1 : Real.arctan ((b - p) / T) + Real.arctan (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := Real.arctan_inv_of_pos hbp
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((p - a) / T) + Real.arctan (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := Real.arctan_inv_of_pos hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : Real.arctan ((a - p) / T) = -Real.arctan ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, Real.arctan_neg]
  have hreal :
      2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
      2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
        I * ↑(2 * Real.arctan (T / (b - p))) - I * ↑(-2 * Real.arctan (T / (p - a)))
      = I * ↑(2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
          2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a)))) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring


def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * I))
        (Complex.exp ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (Complex.hasDerivAt_exp ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * Complex.exp ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : Real.arctan ((-T) / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |Real.log y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [Complex.ofReal_one]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.one_cpow]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_cpow hy.le,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖(Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |Real.log y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |Real.log y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * Real.log y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |Real.log y|) / |t| := by gcongr
        _ = |Real.log y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |Real.log y| / π := by field_simp [Real.pi_pos.ne']

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log y) / Real.log y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log y) (Real.log y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (Real.log y)
      have hb := (Real.hasDerivAt_exp (σ * Real.log y)).comp σ ha
      have hc := hb.div_const (Real.log y)
      refine hc.congr_deriv ?_
      rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * Real.log y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, Complex.cpow_zero, sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * Real.log y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / Real.log y / T ≤ y ^ c / (T * Real.log y) := by
        have hpos : 0 ≤ y ^ (-R) := Real.rpow_nonneg hy0.le (-R)
        rw [div_div, mul_comm (Real.log y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * Real.log y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * Real.log y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * Real.log y) + y ^ c / (2 * π * T * Real.log y) =
        y ^ c / (π * T * Real.log y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * Real.log y)) atTop
      (𝓝 (0 + y ^ c / (π * T * Real.log y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |Real.log y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |Real.log y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / Real.log y / T ≤ y ^ c / (T * |Real.log y|) := by
        have hpos : 0 ≤ y ^ R := Real.rpow_nonneg hy0.le R
        have heq : (y ^ R - y ^ c) / Real.log y = (y ^ c - y ^ R) / |Real.log y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |Real.log y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |Real.log y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |Real.log y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |Real.log y|) + y ^ c / (2 * π * T * |Real.log y|) =
        y ^ c / (π * T * |Real.log y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |Real.log y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |Real.log y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 3) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 8 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 8 := by
    calc y ^ c ≤ 2 ^ c := Real.rpow_le_rpow hy0.le hy2 hc0.le
      _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 8 := by norm_num
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hy0.le c),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      have harc : |Real.arctan (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hdiv : |Real.arctan (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc y ^ c * (|Real.arctan (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |Real.log y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |Real.log y| ≤ y ^ c := by
        calc y ^ c * T * |Real.log y| = y ^ c * (T * |Real.log y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |Real.log y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, Real.log_one, abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |Real.log y| := by
        nlinarith [Real.pi_gt_three]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := h1
        _ ≤ 8 / 3 := by gcongr
        _ ≤ 8 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : Real.log y = |Real.log y| := (abs_of_pos (Real.log_pos hgt)).symm
      have hden : 3 ≤ π * T * Real.log y := by
        rw [hlog]; nlinarith [Real.pi_gt_three]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * Real.log y) ≤ 8 / 3 := by gcongr
      linarith

/-- Helper: harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hharm]
  have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone hN
  unfold Real.eulerMascheroniSeq' at hanti
  rw [if_neg (by omega), if_neg (by omega)] at hanti
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
  simp only [hh1, Nat.cast_one, Real.log_one, sub_zero] at hanti
  linarith


lemma perron_swap_gen {a : ℕ → ℂ} {F : ℂ → ℂ} {x c T : ℝ} (hx : 0 < x) (hc0 : 0 < c) (hT : 0 < T)
    (ha0 : a 0 = 0)
    (hF : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, a n / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
    (hsum_d : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c)) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T,
        F ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
    ∑' n : ℕ, a n * perronInt (x / (n : ℝ)) c T := by
  let f : ℕ → ℝ → ℂ := fun n t =>
    a n * ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      F ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, f n t := by
    intro t
    rw [hF t, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f, ha0]
    | succ k =>
      simp only [f]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast,
            ← Complex.ofReal_log (div_pos hx hkpos).le,
            ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hkpos.le,
            Real.log_div hx.ne' hkpos.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hdiv]
      ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f, ha0]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by rw [Complex.ofReal_re]; exact hdivpos))
        · have := congrArg Complex.re h; simp at this; linarith
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c) := by
    intro n t
    cases n with
    | zero => simp [f, ha0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      rw [Real.div_rpow hx.le hkpos.le]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc0] using this
      calc ‖a (k + 1)‖ * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ ‖a (k + 1)‖ * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c) := by gcongr
        _ = (x ^ c / c) * (‖a (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        ENNReal.ofReal ((2 * T * (x ^ c / c)) * (‖a n‖ / (n : ℝ) ^ c)) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, ENNReal.ofReal ((x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ c / c)) * (‖a n‖ / (n : ℝ) ^ c)) :=
      hsum_d.mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_enn)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  ring

/-- Middle Perron error terms with a general bounded weight. -/
lemma perron_mid_sum_gen {w : ℕ → ℝ} {W c x T : ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < 2 * x → w n ≤ W) (hW0 : 0 ≤ W)
    (hc0 : 0 < c) (hc2 : c ≤ 3) (hx : 2 ≤ x) (hT0 : 0 < T) :
    let N : ℕ := ⌊x⌋₊
    let Bmid : ℕ → ℝ := fun n =>
      if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
        w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
      else 0
    ∑ n ∈ Finset.Icc 1 (2 * N + 2), Bmid n ≤
      (16 * W * x / (π * T)) * (2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ))) := by
  intro N Bmid
  have hx0 : 0 < x := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmid_term : ∀ n ∈ Finset.Icc 1 (2 * N + 2),
      Bmid n ≤
        (16 * W * x / (π * T)) *
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hwn := hw0 n
    dsimp only [Bmid]
    split_ifs with h hltN hgtN1
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hy_gt : 1 < x / (n : ℝ) :=
        (one_lt_div hn0).mpr (lt_of_lt_of_le (by exact_mod_cast hltN) hNx)
      have hlog_ge : ((N - n : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        rw [abs_of_pos (Real.log_pos hy_gt)]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
        rw [inv_div] at h1
        have h2 : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by field_simp [hx0.ne']
        rw [h2] at h1
        have h3 : ((N - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by rw [Nat.cast_sub hltN.le]; linarith
        calc ((N - n : ℕ) : ℝ) / (2 * x) ≤ (x - (n : ℝ)) / (2 * x) := by gcongr
          _ ≤ (x - (n : ℝ)) / x := by
              have hxn : 0 ≤ x - (n : ℝ) := by linarith
              gcongr
              linarith
          _ ≤ Real.log (x / (n : ℝ)) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 8 := by
        have hy2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 8 := by norm_num
      have hdn := hW n hn1 hlt2
      have hNsub_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hltN
      calc w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ W * (8 / (π * T * (((N - n : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * W * x / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hNsub_pos.ne']; ring
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hx_lt_n : x < (n : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgtN1.le)
      have hlog_ge : ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        have hinv : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [Real.log_div hx0.ne' hn0.ne', Real.log_div hn0.ne' hx0.ne']; ring
        rw [hinv, abs_neg, abs_of_pos (Real.log_pos ((one_lt_div hx0).mpr hx_lt_n))]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hx0)
        rw [inv_div] at h1
        have h2 : 1 - x / (n : ℝ) = ((n : ℝ) - x) / (n : ℝ) := by field_simp [hn0.ne']
        rw [h2] at h1
        have h3 : ((n - (N + 1) : ℕ) : ℝ) ≤ (n : ℝ) - x := by
          rw [Nat.cast_sub hgtN1.le]; push_cast; linarith
        calc ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ ((n : ℝ) - x) / (2 * x) := by gcongr
          _ ≤ ((n : ℝ) - x) / (n : ℝ) := by gcongr
          _ ≤ Real.log ((n : ℝ) / x) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 8 := by
        have hy2 : x / (n : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn0]; linarith
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 8 := by norm_num
      have hdn := hW n hn1 hlt2
      have hnsub_pos : (0 : ℝ) < ((n - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hgtN1
      calc w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ W * (8 / (π * T * (((n - (N + 1) : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * W * x / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hnsub_pos.ne']; ring
    · exfalso; omega
    · positivity
    · positivity
    · positivity
  have hsum1 := Finset.sum_le_sum hmid_term
  rw [← Finset.mul_sum] at hsum1
  have hharm_sum :
      ∑ n ∈ Finset.Icc 1 (2 * N + 2),
        (if n < N then 1 / ((N - n : ℕ) : ℝ)
         else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
      2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)) := by
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 (2 * N + 2),
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ)) +
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h1 : n < N
      · have h2 : ¬ N + 1 < n := by omega
        simp [h1, h2]
      · by_cases h2 : N + 1 < n
        · simp [h1, h2]
        · simp [h1, h2]
    have hleft_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (· < N)
      have hinj : Set.InjOn (fun n : ℕ => N - n) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => N - n) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((N - n : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => N - n), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hright_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·)
      have hinj : Set.InjOn (fun n : ℕ => n - (N + 1)) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => n - (N + 1)) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => n - (N + 1)), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hharm := sum_inv_Icc_le (2 * N + 2) (by omega)
    linarith
  exact hsum1.trans (mul_le_mul_of_nonneg_left hharm_sum (by positivity))

lemma tsum_weight_le {a : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hlog : ∀ n : ℕ, ‖a n‖ ≤ Real.log n) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (1 + δ)) ∧
    ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ (2 / δ) * (1 + 1 / (δ / 2)) := by
  let g : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ / 2))
  have hg : Summable g := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2))) := by
      have := Real.summable_nat_rpow_inv.mpr (show 1 < 1 + δ / 2 by linarith)
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using this
    exact h1.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity)
      (fun n => by dsimp [g]; split_ifs <;> [positivity; exact le_rfl])
  have hle : ∀ n : ℕ, ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ (2 / δ) * g n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [g, Real.zero_rpow (show (1 + δ) ≠ 0 by linarith)]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hgn : g n = (n : ℝ) ^ (-(1 + δ / 2)) := by simp [g, hn.ne']
      rw [hgn]
      have hlogn : Real.log n ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (δ / 2) by positivity)
        rw [Real.log_rpow hn0] at h1
        calc Real.log n = (2 / δ) * (δ / 2 * Real.log n) := by field_simp
          _ ≤ (2 / δ) * ((n : ℝ) ^ (δ / 2) - 1) := by gcongr
          _ ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by gcongr; linarith
      have hpow : (n : ℝ) ^ (δ / 2) / (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ (-(1 + δ / 2)) := by
        rw [← Real.rpow_sub hn0]; congr 1; ring
      calc ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ ((2 / δ) * (n : ℝ) ^ (δ / 2)) / (n : ℝ) ^ (1 + δ) := by
            gcongr; exact (hlog n).trans hlogn
        _ = (2 / δ) * ((n : ℝ) ^ (δ / 2) / (n : ℝ) ^ (1 + δ)) := by ring
        _ = (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by rw [hpow]
  have hs : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (1 + δ)) :=
    (hg.mul_left (2 / δ)).of_nonneg_of_le (fun n => by positivity) hle
  refine ⟨hs, ?_⟩
  have h1 := hs.tsum_le_tsum hle (hg.mul_left (2 / δ))
  rw [tsum_mul_left] at h1
  have h2 := PortE.tsum_nat_rpow_neg_le (show 1 < 1 + δ / 2 by linarith)
  have h3 : (1 + δ / 2) - 1 = δ / 2 := by ring
  rw [h3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Truncated Perron formula for a weight bounded by `log n`. -/
lemma perron_error_gen {a : ℕ → ℂ} {F : ℂ → ℂ} {x T : ℝ} (hx : 2 ≤ x) (hT1 : 1 ≤ T)
    (ha0 : a 0 = 0) (hlog : ∀ n : ℕ, ‖a n‖ ≤ Real.log n)
    (hF : ∀ t : ℝ, F (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, a n / (n : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) :
    ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n -
      (1 / (2 * (π : ℂ))) *
        (∫ t : ℝ in (-T)..T,
          F (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) /
            (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      100 * (x * (Real.log (2 * x)) ^ 2 / T + Real.log (2 * x)) := by
  set c : ℝ := 1 + 1 / Real.log x with hc_def
  have hx0 : 0 < x := by linarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlxpos : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by have : 0 < 1 / Real.log x := by positivity
                         linarith
  have hc0 : 0 < c := by linarith
  have hc2 : c ≤ 3 := by
    have : 1 / Real.log x ≤ 2 := by
      rw [div_le_iff₀ hlxpos]; linarith
    linarith
  have hT0 : 0 < T := by linarith
  set W : ℝ := Real.log (2 * x) with hW_def
  have hW1 : 1 ≤ W := by
    have h4 : Real.log 4 ≤ W := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlxW : Real.log x ≤ W := Real.log_le_log hx0 (by linarith)
  obtain ⟨hsum_d, hS⟩ := tsum_weight_le (a := a) (δ := 1 / Real.log x) (by positivity) hlog
  rw [← hc_def] at hsum_d hS
  set Z2 : ℝ := ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ c
  have hZ2 : Z2 ≤ 6 * W ^ 2 := by
    have h1 : (2 / (1 / Real.log x)) * (1 + 1 / ((1 / Real.log x) / 2)) =
        2 * Real.log x * (1 + 2 * Real.log x) := by field_simp
    rw [h1] at hS
    nlinarith
  have hxc : x ^ c ≤ 3 * x := by
    rw [hc_def, Real.rpow_add hx0, Real.rpow_one]
    have : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; field_simp
    rw [this]
    have := Real.exp_one_lt_d9
    nlinarith
  rw [perron_swap_gen hx0 hc0 hT0 ha0 hF hsum_d]
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  let ind : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then a n else 0
  have hsum_ind : Summable ind := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simp [ind, hn]
  have hD_tsum : ∑ n ∈ Finset.range (N + 1), a n = ∑' n : ℕ, ind n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_range] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [ind, ha0]
      · simp [ind, show 1 ≤ n by omega, show n ≤ N by omega]
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp [ind]; intro _; omega
  have hsum_per : Summable (fun n : ℕ => a n * perronInt (x / (n : ℝ)) c T) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        (2 * T * x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c)) (hsum_d.mul_left _) fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx0 hkpos
      rw [norm_mul]
      unfold perronInt
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖(((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
          (x / ((k + 1 : ℕ) : ℝ)) ^ c / c := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hc0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen, Real.div_rpow hx0.le hkpos.le] at hi
      have h1 : 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T)) ≤
          2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by
        have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have h1' : 1 / (2 * π) * (2 * T) ≤ 2 * T := by
          have : 1 / (2 * π) * (2 * T) = T / π := by field_simp [Real.pi_pos.ne']
          rw [this]
          have : T / π ≤ T := div_le_self hT0.le hπ1
          linarith
        calc 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))
            = (1 / (2 * π) * (2 * T)) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
          _ ≤ (2 * T) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
          _ = 2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by ring
      calc ‖a (k + 1)‖ * (1 / (2 * π) *
              ‖∫ t : ℝ in (-T)..T,
                (((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖)
          ≤ ‖a (k + 1)‖ * (1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))) := by
            gcongr
        _ ≤ ‖a (k + 1)‖ * (2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
        _ = 2 * T * x ^ c / c * (‖a (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  rw [hD_tsum, ← hsum_ind.tsum_sub hsum_per]
  let Bnear : ℕ → ℝ := fun n =>
    if n = N ∨ n = N + 1 then 9 * ‖a n‖ else 0
  let Bmid : ℕ → ℝ := fun n =>
    if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
      ‖a n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
    else 0
  let Bfar : ℕ → ℝ := fun n =>
    (2 * x ^ c / (π * T)) * (‖a n‖ / (n : ℝ) ^ c)
  have hterm_le : ∀ n : ℕ,
      ‖ind n - a n * perronInt (x / (n : ℝ)) c T‖ ≤
        Bnear n + Bmid n + Bfar n := by
    intro n
    have hBnear_nn : 0 ≤ Bnear n := by dsimp [Bnear]; split_ifs <;> positivity
    have hBmid_nn : 0 ≤ Bmid n := by dsimp [Bmid]; split_ifs <;> positivity
    have hBfar_nn : 0 ≤ Bfar n := by dsimp [Bfar]; positivity
    cases n with
    | zero =>
      have hz : ‖ind 0 - a 0 * perronInt (x / ((0 : ℕ) : ℝ)) c T‖ = 0 := by
        simp [ind, ha0]
      linarith
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hypos : 0 < x / (m : ℝ) := div_pos hx0 hmpos
      by_cases hnear : m = N ∨ m = N + 1
      · have hy1 : 1 / 2 ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; linarith
          · rw [hmN1]; push_cast; linarith
        have hy2 : x / (m : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            linarith
          · rw [hmN1]; push_cast; linarith
        have hp := norm_perronInt_near_one hy1 hy2 hc0 hc2 hT1
        have hle9 : ‖ind m - a m * perronInt (x / (m : ℝ)) c T‖ ≤ 9 * ‖a m‖ := by
          by_cases hleN : m ≤ N
          · have hind : ind m = a m := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have htri := norm_sub_le (a m) (a m * perronInt (x / (m : ℝ)) c T)
            rw [norm_mul] at htri
            have hmul := mul_le_mul_of_nonneg_left hp (norm_nonneg (a m))
            linarith
          · have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul]
            have hmul := mul_le_mul_of_nonneg_left hp (norm_nonneg (a m))
            have := norm_nonneg (a m)
            linarith
        have hBn : Bnear m = 9 * ‖a m‖ := by simp [Bnear, hnear]
        linarith
      · push Not at hnear
        have hbase : ‖ind m - a m * perronInt (x / (m : ℝ)) c T‖ ≤
            ‖a m‖ * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
          by_cases hleN : m ≤ N
          · have hlt : m < N := lt_of_le_of_ne hleN hnear.1
            have hm_lt_x : (m : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hlt) hNx
            have hy_gt : 1 < x / (m : ℝ) := (one_lt_div hmpos).mpr hm_lt_x
            have hind : ind m = a m := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have hfac : a m - a m * perronInt (x / (m : ℝ)) c T =
                -(a m * (perronInt (x / (m : ℝ)) c T - 1)) := by ring
            rw [hfac, norm_neg, norm_mul, abs_of_pos (Real.log_pos hy_gt)]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_gt_one_sub_one hy_gt hc0 hT0) (norm_nonneg _)
          · have hgt : N + 1 < m := by omega
            have hx_lt_m : x < (m : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgt.le)
            have hy_lt : x / (m : ℝ) < 1 := (div_lt_one hmpos).mpr hx_lt_m
            have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_lt_one hypos hy_lt hc0 hT0) (norm_nonneg _)
        by_cases hmid : x / 2 < (m : ℝ) ∧ (m : ℝ) < 2 * x
        · have hBm : Bmid m = ‖a m‖ *
              ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
            simp [Bmid, hnear, hmid]
          linarith
        · have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlog_ge : (1 : ℝ) / 2 ≤ |Real.log (x / (m : ℝ))| := by
            rcases not_and_or.mp hmid with hle | hge
            · push Not at hle
              have hy2 : 2 ≤ x / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log (x / (m : ℝ)) := Real.log_le_log (by norm_num) hy2
              rw [abs_of_pos (by linarith)]
              linarith
            · push Not at hge
              have hy2 : 2 ≤ (m : ℝ) / x := (le_div_iff₀ hx0).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log ((m : ℝ) / x) := Real.log_le_log (by norm_num) hy2
              have hinv : Real.log (x / (m : ℝ)) = -Real.log ((m : ℝ) / x) := by
                rw [Real.log_div hx0.ne' hmpos.ne', Real.log_div hmpos.ne' hx0.ne']; ring
              rw [hinv, abs_neg, abs_of_pos (by linarith)]
              linarith
          have hfar_le :
              ‖a m‖ * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) ≤
              Bfar m := by
            dsimp only [Bfar]
            rw [Real.div_rpow hx0.le hmpos.le]
            calc ‖a m‖ * (x ^ c / (m : ℝ) ^ c / (π * T * |Real.log (x / (m : ℝ))|))
                ≤ ‖a m‖ * (x ^ c / (m : ℝ) ^ c / (π * T * (1 / 2))) := by gcongr
              _ = 2 * x ^ c / (π * T) * (‖a m‖ / (m : ℝ) ^ c) := by ring
          linarith
  have hsum_Bnear : Summable Bnear := by
    refine summable_of_ne_finset_zero (s := {N, N + 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp [Bnear, hn]
  have hBmid_zero : ∀ n ∉ Finset.Icc 1 (2 * N + 2), Bmid n = 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp only [Bmid]
    split_ifs with h
    · exfalso
      rcases h with ⟨_, hlt1, hlt2⟩
      have h1 : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hlt1; linarith)
      have h2 : n ≤ 2 * N + 2 := by
        have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact (Nat.cast_lt.mp this).le
      exact hn ⟨h1, h2⟩
    · rfl
  have hsum_Bmid : Summable Bmid := summable_of_ne_finset_zero hBmid_zero
  have hsum_Bfar : Summable Bfar := hsum_d.mul_left _
  have hsum_B : Summable (fun n => Bnear n + Bmid n + Bfar n) :=
    (hsum_Bnear.add hsum_Bmid).add hsum_Bfar
  have hsum_norm : Summable (fun n => ‖ind n - a n * perronInt (x / (n : ℝ)) c T‖) :=
    hsum_B.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hmain : ‖∑' n : ℕ, (ind n - a n * perronInt (x / (n : ℝ)) c T)‖ ≤
      (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := by
    have h1 := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_B)
    rwa [(hsum_Bnear.add hsum_Bmid).tsum_add hsum_Bfar, hsum_Bnear.tsum_add hsum_Bmid] at h1
  have haW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * x → ‖a n‖ ≤ W := by
    intro n hn hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact (hlog n).trans (Real.log_le_log hn0 hn2)
  have hbound_near : ∑' n, Bnear n ≤ 18 * W := by
    rw [tsum_eq_sum (s := {N, N + 1})]
    · rw [Finset.sum_pair (by omega : N ≠ N + 1)]
      simp only [Bnear, true_or, or_true, ↓reduceIte]
      have h1 := haW N hN1 (by linarith)
      have h2 := haW (N + 1) (by omega) (by push_cast; linarith)
      linarith
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      simp [Bnear, hn]
  have hbound_far : ∑' n, Bfar n ≤ (36 / π) * (x * W ^ 2 / T) := by
    dsimp only [Bfar]
    rw [tsum_mul_left]
    have hZ0 : 0 ≤ Z2 := tsum_nonneg (fun n => by positivity)
    calc 2 * x ^ c / (π * T) * Z2 ≤ 2 * (3 * x) / (π * T) * (6 * W ^ 2) := by gcongr
      _ = (36 / π) * (x * W ^ 2 / T) := by field_simp; ring
  have hbound_mid : ∑' n, Bmid n ≤ (128 / π) * (x * W ^ 2 / T) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (2 * N + 2)) (fun n hn => hBmid_zero n hn)]
    have h := perron_mid_sum_gen (w := fun n => ‖a n‖) (W := W) (c := c) (x := x) (T := T)
      (fun n => norm_nonneg _) (fun n hn hn2 => haW n hn hn2.le) (by linarith) hc0 hc2 hx hT0
    have hlogN : 1 + Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * W := by
      have h2N : ((2 * N + 2 : ℕ) : ℝ) ≤ 2 * (2 * x) := by push_cast; linarith
      have hl : Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ Real.log 2 + W := by
        rw [hW_def, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) h2N
      linarith
    refine h.trans ?_
    calc 16 * W * x / (π * T) * (2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)))
        ≤ 16 * W * x / (π * T) * (2 * (4 * W)) := by gcongr
      _ = (128 / π) * (x * W ^ 2 / T) := by field_simp; ring
  have hπ : (164 : ℝ) / π ≤ 100 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hq : 0 ≤ x * W ^ 2 / T := by positivity
  calc ‖∑' n : ℕ, (ind n - a n * perronInt (x / (n : ℝ)) c T)‖
      ≤ (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := hmain
    _ ≤ 18 * W + (128 / π) * (x * W ^ 2 / T) + (36 / π) * (x * W ^ 2 / T) := by
        linarith [hbound_near, hbound_mid, hbound_far]
    _ = 18 * W + (164 / π) * (x * W ^ 2 / T) := by ring
    _ ≤ 100 * (x * W ^ 2 / T + W) := by nlinarith

lemma final_bound (d : ℕ) [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (y : ℝ) (hy : 2 ≤ y) (T : ℝ) (hT : 2 ≤ T) :
    ‖∑ n ∈ Finset.range (⌊y⌋₊ + 1), χ (n : ZMod d) * (vonMangoldt n : ℂ) -
      (((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
        -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I)) *
          (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) /
          (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      100 * (y * (Real.log ((d : ℝ) * y)) ^ 2 / T +
        y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) := by
  have hy0 : 0 < y := by linarith
  have hlypos : 0 < Real.log y := Real.log_pos (by linarith)
  have ha0 : (fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) 0 = 0 := by simp
  have hlog : ∀ n : ℕ, ‖(fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) n‖ ≤ Real.log n := by
    intro n
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have h1 := χ.norm_le_one (n : ZMod d)
    have h2 : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have h3 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have h4 := norm_nonneg (χ (n : ZMod d))
    nlinarith
  have hF : ∀ t : ℝ,
      (fun s : ℂ => -(deriv χ.LFunction s / χ.LFunction s))
          (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, (fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) n /
          (n : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro t
    set s : ℂ := ((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I with hs
    have hre : 1 < s.re := by
      have : s.re = 1 + 1 / Real.log y := by simp [s]
      rw [this]
      have : 0 < 1 / Real.log y := by positivity
      linarith
    simp only
    rw [χ.LFunction_eq_LSeries hre, χ.deriv_LFunction_eq_deriv_LSeries hre, ← neg_div,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre, LSeries]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_def]
    split_ifs with h
    · simp [h]
    · rfl
  have h := perron_error_gen (a := fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ))
    (F := fun s : ℂ => -(deriv χ.LFunction s / χ.LFunction s)) (x := y) (T := T) hy (by linarith)
    ha0 hlog hF
  have hcoe : (((1 / (2 * π) : ℝ) : ℂ)) = 1 / (2 * (π : ℂ)) := by push_cast; ring
  rw [hcoe]
  refine h.trans ?_
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hW1 : 1 ≤ Real.log (2 * y) := by
    have h4 : Real.log 4 ≤ Real.log (2 * y) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hWL : Real.log (2 * y) ≤ Real.log ((d : ℝ) * y) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hy12 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hT0 : 0 < T := by linarith
  have hsq : Real.log (2 * y) ^ 2 ≤ Real.log ((d : ℝ) * y) ^ 2 := by gcongr
  have h1 : y * Real.log (2 * y) ^ 2 / T ≤ y * Real.log ((d : ℝ) * y) ^ 2 / T := by gcongr
  have hL1 : 1 ≤ Real.log ((d : ℝ) * y) := by linarith
  have h2 : Real.log (2 * y) ≤ y ^ (1 / 2 : ℝ) * Real.log ((d : ℝ) * y) ^ 2 := by nlinarith
  linarith

end
end PortP

end OMA.P_nonquad_perron

section
noncomputable section

namespace E5Zeta23

namespace DigammaSeries

open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

set_option maxHeartbeats 1600000 in
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

set_option maxHeartbeats 1600000 in
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

set_option maxHeartbeats 1600000 in
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

set_option maxHeartbeats 1600000 in
lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

set_option maxHeartbeats 1600000 in
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

set_option maxHeartbeats 1600000 in
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

set_option maxHeartbeats 1600000 in
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

set_option maxHeartbeats 1600000 in
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN

  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]

  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

set_option maxHeartbeats 1600000 in
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

set_option maxHeartbeats 1600000 in
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

set_option maxHeartbeats 1600000 in
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

set_option maxHeartbeats 1600000 in
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

set_option maxHeartbeats 1600000 in
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring

end DigammaSeries

end E5Zeta23

end
end
section
noncomputable section

namespace E5Zeta23

namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

set_option maxHeartbeats 1600000 in
theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

set_option maxHeartbeats 1600000 in
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

set_option maxHeartbeats 1600000 in
theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

set_option maxHeartbeats 1600000 in
theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

set_option maxHeartbeats 1600000 in
theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

set_option maxHeartbeats 1600000 in
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

section Seq

variable {w : ℂ}

set_option maxHeartbeats 1600000 in
theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

set_option maxHeartbeats 1600000 in
theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

set_option maxHeartbeats 1600000 in
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

set_option maxHeartbeats 1600000 in
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

set_option maxHeartbeats 1600000 in
theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

set_option maxHeartbeats 1600000 in
theorem psum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

set_option maxHeartbeats 1600000 in
theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

set_option maxHeartbeats 1600000 in
theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

set_option maxHeartbeats 1600000 in
theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

set_option maxHeartbeats 1600000 in
theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, E5Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

set_option maxHeartbeats 1600000 in
theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

set_option maxHeartbeats 1600000 in
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (E5Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [psum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

set_option maxHeartbeats 1600000 in
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

set_option maxHeartbeats 1600000 in
theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

set_option maxHeartbeats 1600000 in
theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw

  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

end StirlingVert

end E5Zeta23

end
end


namespace OMA.P_nonquad_gamma

open Filter Function

lemma inv_sq_tsum_le :
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 ∧
      Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have hz := hasSum_zeta_two
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hz.summable
  have hs1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr hs
    simpa using this
  refine ⟨?_, hs1⟩
  have h0 := hs.tsum_eq_zero_add
  rw [hz.tsum_eq] at h0
  have h1 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    rw [h0]; simp
  rw [h1]
  have := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith

lemma re_not_int (w : ℂ) (hw : w.re = -1 / 4 ∨ w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ∀ m : ℤ, w.re ≠ m := by
  intro m h
  rcases hw with h' | h' | h' | h' <;> rw [h'] at h
  · have : (4 * m : ℝ) = -1 := by linarith
    have : 4 * m = -1 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 1 := by linarith
    have : 4 * m = 1 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 3 := by linarith
    have : 4 * m = 3 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 5 := by linarith
    have : 4 * m = 5 := by exact_mod_cast this
    omega

lemma not_neg_nat (w : ℂ) (hw : w.re = -1 / 4 ∨ w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ∀ m : ℕ, w ≠ -m := by
  intro m h
  apply re_not_int w hw (-(m : ℤ))
  rw [h]
  simp

lemma mem_intCompl (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    w ∈ Complex.integerComplement := by
  rintro ⟨m, hm⟩
  apply re_not_int w (Or.inr hw) m
  rw [← hm]
  simp

lemma log_two_le (x : ℝ) (hx : 0 ≤ x) : Real.log 2 ≤ Real.log (x + 2) :=
  Real.log_le_log (by norm_num) (by linarith)

lemma dig_small (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) (him : |w.im| < 1 / 2) :
    ‖Complex.digamma w‖ ≤ 9 := by
  have hre1 : 1 / 4 ≤ w.re := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hre2 : w.re ≤ 5 / 4 := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hwn : ‖w‖ < 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : (0 : ℝ) < w.re)] at this
    linarith
  have hwn' : 1 / 4 ≤ ‖w‖ := le_trans hre1 (Complex.re_le_norm w)
  have hmem := mem_intCompl w hw
  rw [E5Zeta23.DigammaSeries.digamma_series hmem]
  obtain ⟨hT, hsum⟩ := inv_sq_tsum_le
  have hterm : ∀ n : ℕ, ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hA : ((n : ℂ) + 1) ≠ 0 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hn1.ne'
    have hBre : (n : ℝ) + 1 ≤ (w + n + 1).re := by simp; linarith
    have hB : (w + n + 1) ≠ 0 := by
      intro h; rw [h] at hBre; simp at hBre; linarith
    have heq : (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)) = w / (((n : ℂ) + 1) * (w + n + 1)) := by
      field_simp; ring
    rw [heq, norm_div, norm_mul]
    have hnA : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1]
    have hnB : (n : ℝ) + 1 ≤ ‖w + n + 1‖ := le_trans hBre (Complex.re_le_norm _)
    rw [hnA, div_le_iff₀ (by positivity)]
    have : 2 * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ‖w + ↑n + 1‖) =
        2 * (‖w + ↑n + 1‖ / ((n : ℝ) + 1)) := by field_simp
    rw [this]
    have : 1 ≤ ‖w + ↑n + 1‖ / ((n : ℝ) + 1) := by rw [le_div_iff₀ hn1]; linarith
    linarith
  have hsum2 : Summable fun n : ℕ => ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hsum.mul_left 2)
  have htsum : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ ≤ 4 := by
    calc _ ≤ ∑' n : ℕ, ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ := norm_tsum_le_tsum_norm hsum2
      _ ≤ ∑' n : ℕ, 2 * (1 / ((n : ℝ) + 1) ^ 2) := Summable.tsum_le_tsum hterm hsum2 (hsum.mul_left 2)
      _ = 2 * ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) := tsum_mul_left
      _ ≤ 4 := by linarith
  have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hinv : ‖(1 : ℂ) / w‖ ≤ 4 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  calc ‖-(Real.eulerMascheroniConstant : ℂ) - 1 / w + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖
      ≤ ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(1 : ℂ) / w‖ +
          ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_neg]
    _ ≤ 9 := by linarith

lemma dig_large (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) (him : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w‖ ≤ 26 * Real.log (|w.im| + 2) := by
  have hre1 : 1 / 4 ≤ w.re := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hre2 : w.re ≤ 5 / 4 := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hS := E5Zeta23.StirlingVert.digamma_stirling (w := w) (by linarith) him
  have him2 : (1 / 4 : ℝ) ≤ w.im ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ |w.im| ^ 2 := by gcongr
    rw [sq_abs] at this; linarith
  have h3 : 3 / w.im ^ 2 ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hwn1 : 1 / 2 ≤ ‖w‖ := le_trans him (Complex.abs_im_le_norm w)
  have hwn2 : ‖w‖ ≤ |w.im| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : (0 : ℝ) < w.re)] at this
    linarith
  have hL2 := log_two_le |w.im| (abs_nonneg _)
  have hl2 := Real.log_two_gt_d9
  have hlog : ‖Complex.log w‖ ≤ Real.log (|w.im| + 2) + Real.log 2 + Real.pi := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.log_re, Complex.log_im]
    have ha := Complex.abs_arg_le_pi w
    have hup : Real.log ‖w‖ ≤ Real.log (|w.im| + 2) := Real.log_le_log (by linarith) hwn2
    have hlo : -Real.log 2 ≤ Real.log ‖w‖ := by
      have := Real.log_le_log (by norm_num) hwn1
      rw [one_div, Real.log_inv] at this
      linarith
    have : |Real.log ‖w‖| ≤ Real.log (|w.im| + 2) + Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hhalf : ‖(1 / 2 : ℂ) / w‖ ≤ 1 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    norm_num; linarith
  have hpi := Real.pi_lt_d2
  have e1 := norm_sub_le ((Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) + Complex.log w)
    ((1 / 2 : ℂ) / w)
  have e2 := norm_add_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) (Complex.log w)
  calc ‖Complex.digamma w‖
      = ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) + Complex.log w - (1 / 2 : ℂ) / w‖ := by
        congr 1; ring
    _ ≤ ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ + ‖Complex.log w‖ +
          ‖(1 / 2 : ℂ) / w‖ := by linarith
    _ ≤ 12 + (Real.log (|w.im| + 2) + Real.log 2 + Real.pi) + 1 := by linarith
    _ ≤ 26 * Real.log (|w.im| + 2) := by nlinarith

lemma dig_bound (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ‖Complex.digamma w‖ ≤ 26 * Real.log (|w.im| + 2) := by
  rcases lt_or_ge |w.im| (1 / 2) with h | h
  · have := dig_small w hw h
    have := log_two_le |w.im| (abs_nonneg _)
    have := Real.log_two_gt_d9
    linarith
  · exact dig_large w hw h

lemma gammaR_logDeriv (z : ℂ) (t : ℝ) (him : |z.im| = |t|)
    (hre : z.re = -1 / 2 ∨ z.re = 1 / 2 ∨ z.re = 3 / 2 ∨ z.re = 5 / 2) :
    DifferentiableAt ℂ Complex.Gammaℝ z ∧
      ‖logDeriv Complex.Gammaℝ z‖ ≤ 19 * Real.log (|t| + 2) := by
  set u : ℂ := z / 2 with hu
  have hure : u.re = z.re / 2 := by simp [hu]
  have huim : u.im = z.im / 2 := by simp [hu]
  have hure' : u.re = -1 / 4 ∨ u.re = 1 / 4 ∨ u.re = 3 / 4 ∨ u.re = 5 / 4 := by
    rw [hure]; rcases hre with h | h | h | h <;> rw [h] <;> norm_num
  have hun := not_neg_nat u hure'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfun : Complex.Gammaℝ = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext fun z => Complex.Gammaℝ_def z
  have hP : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) z := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) z := by
      simpa using ((hasDerivAt_id z).neg).div_const (2 : ℂ)
    exact h1.const_cpow (Or.inl hpi0)
  have hP0 : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hpi0 h.1
  have hGd : DifferentiableAt ℂ Complex.Gamma u := Complex.differentiableAt_Gamma u hun
  have hQd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) z :=
    hGd.comp z (differentiableAt_id.div_const (2 : ℂ))
  have hQ0 : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero hun
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hP.differentiableAt.mul hQd
  have hmul : logDeriv Complex.Gammaℝ z =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) z + logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) z := by
    rw [hfun]
    exact logDeriv_mul z hP0 hQ0 hP.differentiableAt hQd
  have hPl : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) z = -(Complex.log (Real.pi : ℂ)) / 2 := by
    rw [logDeriv_apply, hP.deriv]
    field_simp
  have hQl : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) z = Complex.digamma u / 2 := by
    have h := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := z) hGd
      (differentiableAt_id.div_const (2 : ℂ))
    have hd : deriv (fun z : ℂ => z / 2) z = 1 / 2 := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).deriv
    rw [show (fun z : ℂ => Complex.Gamma (z / 2)) = Complex.Gamma ∘ (fun z : ℂ => z / 2) from rfl, h, hd,
      ← Complex.digamma_def]
    ring
  rw [hmul, hPl, hQl]
  -- bound the digamma value
  have hL2 := log_two_le |t| (abs_nonneg _)
  have hl2 := Real.log_two_gt_d9
  have hdig : ‖Complex.digamma u‖ ≤ 26 * Real.log (|t| + 2) + 4 := by
    have hmono : ∀ v : ℂ, |v.im| = |t| / 2 → Real.log (|v.im| + 2) ≤ Real.log (|t| + 2) := by
      intro v hv
      rw [hv]
      exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
    have huim' : |u.im| = |t| / 2 := by rw [huim, abs_div, him]; norm_num
    rcases hure' with h | h
    · have hu1 : (u + 1).re = 3 / 4 := by simp [h]; norm_num
      have hrec := Complex.digamma_apply_add_one u hun
      have hb := dig_bound (u + 1) (Or.inr (Or.inl hu1))
      have him1 : |(u + 1).im| = |t| / 2 := by simpa using huim'
      have hb2 := hmono (u + 1) him1
      have hun' : 1 / 4 ≤ ‖u‖ := by
        have := Complex.abs_re_le_norm u
        rw [h] at this; norm_num at this; linarith
      have hinv : ‖u⁻¹‖ ≤ 4 := by
        rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have : Complex.digamma u = Complex.digamma (u + 1) - u⁻¹ := by rw [hrec]; ring
      rw [this]
      calc ‖Complex.digamma (u + 1) - u⁻¹‖ ≤ ‖Complex.digamma (u + 1)‖ + ‖u⁻¹‖ := norm_sub_le _ _
        _ ≤ 26 * Real.log (|t| + 2) + 4 := by nlinarith
    · have hb := dig_bound u h
      have hb2 := hmono u huim'
      nlinarith
  have hlogpi : ‖Complex.log (Real.pi : ℂ)‖ ≤ 3 := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
    have := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_lt_d2]
  calc ‖-Complex.log (Real.pi : ℂ) / 2 + Complex.digamma u / 2‖
      ≤ ‖Complex.log (Real.pi : ℂ)‖ / 2 + ‖Complex.digamma u‖ / 2 := by
        refine le_trans (norm_add_le _ _) ?_
        have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [norm_div, norm_div, norm_neg, hn2]
    _ ≤ 19 * Real.log (|t| + 2) := by linarith


lemma gamma_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ),
      ‖logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖logDeriv (DirichletCharacter.gammaFactor χ) (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * Real.log (|t| + 2) := by
  refine ⟨38, by norm_num, ?_⟩
  intro d χ t
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hsim : |s.im| = |t| := by simp [hs]
  have hwre : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hwim : |(1 - s).im| = |t| := by simp [hs]
  rcases χ.even_or_odd with he | ho
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext fun w => he.gammaFactor_def w
    rw [hfun]
    have h1 := (gammaR_logDeriv s t hsim (Or.inl hsre)).2
    have h2 := (gammaR_logDeriv (1 - s) t hwim (Or.inr (Or.inr (Or.inl hwre)))).2
    linarith
  · have hfun : DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w + 1) :=
      funext fun w => ho.gammaFactor_def w
    rw [hfun]
    have hshift : ∀ z : ℂ, DifferentiableAt ℂ Complex.Gammaℝ (z + 1) →
        logDeriv (fun w => Complex.Gammaℝ (w + 1)) z = logDeriv Complex.Gammaℝ (z + 1) := by
      intro z hz
      have h := logDeriv_comp (f := Complex.Gammaℝ) (g := fun w : ℂ => w + 1) (x := z) hz
        (differentiableAt_id.add_const (1 : ℂ))
      have hd : deriv (fun w : ℂ => w + 1) z = 1 := by simp
      rw [show (fun w => Complex.Gammaℝ (w + 1)) = Complex.Gammaℝ ∘ (fun w : ℂ => w + 1) from rfl,
        h, hd, mul_one]
    have hs1re : (s + 1).re = 1 / 2 := by rw [Complex.add_re, hsre]; norm_num
    have hs1im : |(s + 1).im| = |t| := by simpa using hsim
    have hw1re : (1 - s + 1).re = 5 / 2 := by rw [Complex.add_re, hwre]; norm_num
    have hw1im : |(1 - s + 1).im| = |t| := by simpa using hwim
    obtain ⟨d1, h1⟩ := gammaR_logDeriv (s + 1) t hs1im (Or.inr (Or.inl hs1re))
    obtain ⟨d2, h2⟩ := gammaR_logDeriv (1 - s + 1) t hw1im (Or.inr (Or.inr (Or.inr hw1re)))
    rw [hshift s d1, hshift (1 - s) d2]
    linarith

end OMA.P_nonquad_gamma

namespace OMA.P_merikoski_contour_shift

namespace Abel4

open Complex Finset Filter
open scoped Topology

noncomputable def F (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c
noncomputable def D1 (c : ℂ) (y : ℝ) : ℂ := F c y - F c (y + 1)
noncomputable def D2 (c : ℂ) (y : ℝ) : ℂ := D1 c y - D1 c (y + 1)
noncomputable def D3 (c : ℂ) (y : ℝ) : ℂ := D2 c y - D2 c (y + 1)
noncomputable def D4 (c : ℂ) (y : ℝ) : ℂ := D3 c y - D3 c (y + 1)

lemma hasDerivAt_F (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => F c x) (c * F (c - 1) y) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 hy)
  simpa [F] using h.comp_ofReal

lemma hasDerivAt_D1 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D1 c x) (c * D1 (c - 1) y) y := by
  have h1 := hasDerivAt_F c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_F c (by linarith : 0 < y + 1))
  have e1 : (fun x => D1 c x) = (fun x => F c x) - (fun x => F c (x + 1)) := by
    funext x; simp only [D1, Pi.sub_apply]
  rw [e1, show c * D1 (c - 1) y = c * F (c - 1) y - c * F (c - 1) (y + 1) by
    simp only [D1]; ring]
  exact h1.sub h2

lemma hasDerivAt_D2 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D2 c x) (c * D2 (c - 1) y) y := by
  have h1 := hasDerivAt_D1 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D1 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D2 c x) = (fun x => D1 c x) - (fun x => D1 c (x + 1)) := by
    funext x; simp only [D2, Pi.sub_apply]
  rw [e1, show c * D2 (c - 1) y = c * D1 (c - 1) y - c * D1 (c - 1) (y + 1) by
    simp only [D2]; ring]
  exact h1.sub h2

lemma hasDerivAt_D3 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D3 c x) (c * D3 (c - 1) y) y := by
  have h1 := hasDerivAt_D2 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D2 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D3 c x) = (fun x => D2 c x) - (fun x => D2 c (x + 1)) := by
    funext x; simp only [D3, Pi.sub_apply]
  rw [e1, show c * D3 (c - 1) y = c * D2 (c - 1) y - c * D2 (c - 1) (y + 1) by
    simp only [D3]; ring]
  exact h1.sub h2

lemma step {g h : ℝ → ℂ} {k : ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 0)
    (hd : ∀ y, 0 < y → HasDerivAt g (k * h y) y)
    (hb : ∀ y, 0 < y → ‖h y‖ ≤ M * y ^ r) {y : ℝ} (hy : 0 < y) :
    ‖g y - g (y + 1)‖ ≤ ‖k‖ * M * y ^ r := by
  have hbd : ∀ z ∈ Set.Ico y (y + 1), ‖k * h z‖ ≤ ‖k‖ * M * y ^ r := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖h z‖ ≤ M * z ^ r := hb z hz0
      _ ≤ M * y ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hz.1 hr) hM
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := y) (b := y + 1)
    (f' := fun z => k * h z)
    (fun z hz => (hd z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) hbd (y + 1)
    ⟨by linarith, le_rfl⟩
  have e : y + 1 - y = 1 := by ring
  rw [e, mul_one, norm_sub_rev] at key
  exact key

lemma norm_F (c : ℂ) {y : ℝ} (hy : 0 < y) : ‖F c y‖ = y ^ c.re := by
  simp only [F]; rw [norm_cpow_eq_rpow_re_of_pos hy]

lemma D4_bound (c : ℂ) (hc : c.re - 4 ≤ 0) {y : ℝ} (hy : 0 < y) :
    ‖D4 c y‖ ≤ ‖c‖ * (‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1))) * y ^ (c.re - 4) := by
  have b1 : ∀ y : ℝ, 0 < y → ‖D1 (c - 3) y‖ ≤ ‖c - 3‖ * 1 * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => F (c - 3) x) (h := fun x => F (c - 4) x) (k := c - 3)
      zero_le_one hc ?_ ?_ hy
    · intro z hz
      have h := hasDerivAt_F (c - 3) hz
      rwa [show c - 3 - 1 = c - 4 by ring] at h
    · intro z hz
      rw [norm_F _ hz, one_mul]
      apply le_of_eq; congr 1
  have b2 : ∀ y : ℝ, 0 < y → ‖D2 (c - 2) y‖ ≤ ‖c - 2‖ * (‖c - 3‖ * 1) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D1 (c - 2) x) (h := fun x => D1 (c - 3) x) (k := c - 2)
      (by positivity) hc ?_ b1 hy
    intro z hz
    have h := hasDerivAt_D1 (c - 2) hz
    rwa [show c - 2 - 1 = c - 3 by ring] at h
  have b3 : ∀ y : ℝ, 0 < y → ‖D3 (c - 1) y‖ ≤ ‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1)) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D2 (c - 1) x) (h := fun x => D2 (c - 2) x) (k := c - 1)
      (by positivity) hc ?_ b2 hy
    intro z hz
    have h := hasDerivAt_D2 (c - 1) hz
    rwa [show c - 1 - 1 = c - 2 by ring] at h
  exact step (g := fun x => D3 c x) (h := fun x => D3 (c - 1) x) (k := c)
    (by positivity) hc (fun z hz => hasDerivAt_D3 c hz) b3 hy

noncomputable def K0 (s : ℂ) (n : ℕ) : ℂ := F (-s) ((n : ℝ) + 1)
def Δ (K : ℕ → ℂ) (n : ℕ) : ℂ := K n - K (n + 1)

lemma K4_eq (s : ℂ) (n : ℕ) : Δ (Δ (Δ (Δ (K0 s)))) n = D4 (-s) ((n : ℝ) + 1) := by
  simp only [Δ, K0, D4, D3, D2, D1]; push_cast; ring_nf

lemma norm_K0 (s : ℂ) (n : ℕ) : ‖K0 s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [K0, norm_F _ (by positivity)]; simp

lemma sumK0 {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖K0 s n‖) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  rw [norm_K0]; push_cast; ring_nf

lemma sumΔ {K : ℕ → ℂ} (h : Summable fun n => ‖K n‖) : Summable fun n => ‖Δ K n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    (h.add ((summable_nat_add_iff 1).mpr h))

lemma sumMul {B K : ℕ → ℂ} {M : ℝ} (hB : ∀ n, ‖B n‖ ≤ M) (h : Summable fun n => ‖K n‖) :
    Summable fun n => B n * K n :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
    (h.mul_left M))

def psum (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i

lemma abel (b K : ℕ → ℂ) {M : ℝ} (hB : ∀ n, ‖psum b n‖ ≤ M) (hK : Summable fun n => ‖K n‖) :
    ∑' n, b n * K n = ∑' n, psum b n * Δ K n := by
  have hK1 : Summable fun n => ‖K (n + 1)‖ := (summable_nat_add_iff 1).mpr hK
  have hBK : Summable fun n => psum b n * K n := sumMul hB hK
  have hBK' : Summable fun n => psum b n * K (n + 1) := sumMul hB hK1
  let C : ℕ → ℂ := fun n => (∑ i ∈ range n, b i) * K n
  have hC : Summable C := (summable_nat_add_iff 1).mp hBK'
  have e1 : ∀ n, b n * K n = psum b n * K n - C n := by
    intro n; simp only [psum, C, Finset.sum_range_succ]; ring
  calc ∑' n, b n * K n = ∑' n, (psum b n * K n - C n) := tsum_congr e1
    _ = ∑' n, psum b n * K n - ∑' n, C n := hBK.tsum_sub hC
    _ = ∑' n, psum b n * K n - ∑' n, psum b n * K (n + 1) := by
        rw [hC.tsum_eq_zero_add]; simp [C, psum]
    _ = ∑' n, psum b n * Δ K n := by
        rw [← hBK.tsum_sub hBK']; congr 1; ext n; simp only [Δ]; ring

lemma telescope {K : ℕ → ℂ} (hK : Summable fun n => ‖K n‖) : ∑' n, Δ K n = K 0 := by
  have h0 : Summable K := hK.of_norm
  have h1 : Summable fun n => K (n + 1) := (summable_nat_add_iff 1).mpr h0
  simp only [Δ]; rw [h0.tsum_sub h1, h0.tsum_eq_zero_add]; ring

section Periodic
variable {q : ℕ}

lemma window {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (m : ℕ) :
    ∑ i ∈ range q, b (m + i) = ∑ i ∈ range q, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => b (m + i)) q
    have h2 := Finset.sum_range_succ' (fun i => b (m + i)) q
    rw [hper m] at h1
    simp only [add_zero] at h2
    have e : ∑ i ∈ range q, b (m + 1 + i) = ∑ i ∈ range q, b (m + (i + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; omega
    rw [e]
    exact (add_right_cancel (h1.symm.trans h2)).symm

lemma per_mul {f : ℕ → ℂ} (hf : ∀ n, f (n + q) = f n) (r k : ℕ) : f (r + q * k) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma psum_per {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (hsum : ∑ i ∈ range q, b i = 0)
    (n : ℕ) : psum b (n + q) = psum b n := by
  simp only [psum]
  rw [show n + q + 1 = (n + 1) + q by ring, Finset.sum_range_add, window hper, hsum, add_zero]

lemma psum_bound (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) (n : ℕ) :
    ‖psum b n‖ ≤ q * M := by
  have e : psum b n = psum b (n % q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact per_mul (psum_per hper hsum) _ _
  rw [e]
  have hr : n % q + 1 ≤ q := Nat.mod_lt n hq
  calc ‖psum b (n % q)‖ ≤ ∑ i ∈ range (n % q + 1), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n % q + 1), M := sum_le_sum fun i _ => hb i
    _ = ((n % q + 1 : ℕ) : ℝ) * M := by simp
    _ ≤ q * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hM

noncomputable def mean (q : ℕ) (A : ℕ → ℂ) : ℂ := (∑ i ∈ range q, A i) / q

lemma mean_bound (hq : 0 < q) {A : ℕ → ℂ} {M : ℝ} (hA : ∀ n, ‖A n‖ ≤ M) : ‖mean q A‖ ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hq']
  calc ‖∑ i ∈ range q, A i‖ ≤ ∑ i ∈ range q, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range q, M := sum_le_sum fun i _ => hA i
    _ = M * q := by simp [mul_comm]

noncomputable def ctr (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ := psum b n - mean q (psum b)

lemma ctr_props (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) :
    (∀ n, ctr q b (n + q) = ctr q b n) ∧ (∑ i ∈ range q, ctr q b i = 0) ∧
      (∀ n, ‖ctr q b n‖ ≤ 2 * (q * M)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨fun n => by simp only [ctr]; rw [psum_per hper hsum], ?_, fun n => ?_⟩
  · simp only [ctr, mean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h1 := psum_bound hq hM hper hsum hb n
    have h2 := mean_bound hq (psum_bound hq hM hper hsum hb)
    calc ‖ctr q b n‖ ≤ ‖psum b n‖ + ‖mean q (psum b)‖ := norm_sub_le _ _
      _ ≤ 2 * (q * M) := by linarith

end Periodic

lemma K4_le (z : ℂ) (n : ℕ) {R e : ℝ} (hR : ‖z‖ ≤ R) (he : -z.re - 4 ≤ e) (hz : -4 ≤ z.re) :
    ‖Δ (Δ (Δ (Δ (K0 z)))) n‖ ≤ R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) * ((n : ℝ) + 1) ^ e := by
  rw [K4_eq]
  refine (D4_bound (-z) (by simp; linarith) (by positivity)).trans ?_
  have n1 : ‖-z‖ ≤ R := by rw [norm_neg]; exact hR
  have n2 : ‖-z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have n3 : ‖-z - 2‖ ≤ R + 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have n4 : ‖-z - 3‖ ≤ R + 3 := (norm_sub_le _ _).trans (by simp; linarith)
  have hy : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : ((n : ℝ) + 1) ^ ((-z).re - 4) ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hy (by simp; linarith)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul n1
    (mul_le_mul n2
      (mul_le_mul n3 (mul_le_mul_of_nonneg_right n4 zero_le_one) (by positivity) (by linarith))
      (by positivity) (by linarith))
    (by positivity) hR0

lemma dK0 (n : ℕ) : Differentiable ℂ (fun s => K0 s n) := by
  have hne : ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  show Differentiable ℂ (fun s : ℂ => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s))
  exact Differentiable.const_cpow differentiable_neg (Or.inl hne)

lemma dΔ (K : ℂ → ℕ → ℂ) (h : ∀ n, Differentiable ℂ (fun s => K s n)) (n : ℕ) :
    Differentiable ℂ (fun s => Δ (K s) n) := (h n).sub (h (n + 1))

lemma char_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ∑ k ∈ range d, χ (k : ZMod d) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : ZMod d, χ k := by
      let e : Fin d ≃ ZMod d := Equiv.ofBijective (fun i ↦ (i.val : ZMod d)) ⟨
        fun i j hij ↦ Fin.ext (by
          simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
            using congrArg ZMod.val hij),
        fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

theorem main_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ∀ (t : ℝ) (w : ℂ), w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4 →
          ‖χ.LFunction w‖ ≤ A * ((d : ℝ) * (|t| + 2)) ^ A := by
  have hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    refine h.congr (fun n => ?_); push_cast; ring_nf
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  set A : ℝ := 83 + 5000 * Z with hAdef
  have hA4 : (4 : ℝ) ≤ A := by linarith
  refine ⟨A, by positivity, ?_⟩
  intro d _ hd χ hχ t w hw
  have hdpos : 0 < d := by omega
  have hu1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set u : ℝ := (d : ℝ) with hu
  let b1 : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod d)
  have hb1per : ∀ n, b1 (n + d) = b1 n := by
    intro n; simp only [b1]; congr 1; push_cast; simp
  have hb1sum : ∑ i ∈ range d, b1 i = 0 := by
    have hf : ∀ n, (fun i : ℕ => χ (i : ZMod d)) (n + d) = (fun i : ℕ => χ (i : ZMod d)) n := by
      intro n; simp
    have hw1 := window (b := fun i : ℕ => χ (i : ZMod d)) hf 1
    calc ∑ i ∈ range d, b1 i = ∑ i ∈ range d, (fun i : ℕ => χ (i : ZMod d)) (1 + i) :=
          sum_congr rfl (fun i _ => by simp only [b1]; rw [add_comm])
      _ = 0 := by rw [hw1]; exact char_sum χ hχ
  have hb1 : ∀ n, ‖b1 n‖ ≤ 1 := fun n => χ.norm_le_one _
  obtain ⟨hb2per, hb2sum, hb2⟩ := ctr_props hdpos zero_le_one hb1per hb1sum hb1
  set b2 := ctr d b1 with hb2def
  obtain ⟨hb3per, hb3sum, hb3⟩ := ctr_props hdpos (by positivity) hb2per hb2sum hb2
  set b3 := ctr d b2 with hb3def
  obtain ⟨hb4per, hb4sum, hb4⟩ := ctr_props hdpos (by positivity) hb3per hb3sum hb3
  set b4 := ctr d b3 with hb4def
  have hA1 := psum_bound hdpos zero_le_one hb1per hb1sum hb1
  have hA2 := psum_bound hdpos (by positivity) hb2per hb2sum hb2
  have hA3 := psum_bound hdpos (by positivity) hb3per hb3sum hb3
  have hA4' := psum_bound hdpos (by positivity) hb4per hb4sum hb4
  set c1 := mean d (psum b1) with hc1
  set c2 := mean d (psum b2) with hc2
  set c3 := mean d (psum b3) with hc3
  have hc1b : ‖c1‖ ≤ u * 1 := mean_bound hdpos hA1
  have hc2b : ‖c2‖ ≤ u * (2 * (u * 1)) := mean_bound hdpos hA2
  have hc3b : ‖c3‖ ≤ u * (2 * (u * (2 * (u * 1)))) := mean_bound hdpos hA3
  set M4 : ℝ := u * (2 * (u * (2 * (u * (2 * (u * 1)))))) with hM4
  have hM40 : 0 ≤ M4 := by positivity
  let E : ℂ → ℂ := fun s =>
    c1 * K0 s 0 + c2 * Δ (K0 s) 0 + c3 * Δ (Δ (K0 s)) 0 +
      ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 s)))) n
  have hrep : ∀ s : ℂ, 1 < s.re → χ.LFunction s = E s := by
    intro s hs
    have hK0 := sumK0 hs
    have hK1 := sumΔ hK0
    have hK2 := sumΔ hK1
    have hK3 := sumΔ hK2
    have e1 : χ.LFunction s = ∑' n, b1 n * K0 s n := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).tsum_eq_zero_add,
        LSeries.term_zero, zero_add]
      congr 1; ext n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      simp only [b1, K0, F, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast; ring_nf
    have e2 : ∀ n, psum b1 n = b2 n + c1 := by intro n; simp only [hb2def, ctr]; ring
    have e3 : ∀ n, psum b2 n = b3 n + c2 := by intro n; simp only [hb3def, ctr]; ring
    have e4 : ∀ n, psum b3 n = b4 n + c3 := by intro n; simp only [hb4def, ctr]; ring
    rw [e1, abel b1 (K0 s) hA1 hK0]
    simp only [e2, add_mul]
    rw [(sumMul hb2 hK1).tsum_add (hK1.of_norm.mul_left c1), tsum_mul_left, telescope hK0,
      abel b2 (Δ (K0 s)) hA2 hK1]
    simp only [e3, add_mul]
    rw [(sumMul hb3 hK2).tsum_add (hK2.of_norm.mul_left c2), tsum_mul_left, telescope hK1,
      abel b3 (Δ (Δ (K0 s))) hA3 hK2]
    simp only [e4, add_mul]
    rw [(sumMul hb4 hK3).tsum_add (hK3.of_norm.mul_left c3), tsum_mul_left, telescope hK2,
      abel b4 (Δ (Δ (Δ (K0 s)))) hA4' hK3]
    simp only [E]; ring
  have d4 := dΔ _ (dΔ _ (dΔ _ (dΔ _ dK0)))
  have hE : DifferentiableOn ℂ E {z : ℂ | -3 < z.re} := by
    intro s hs
    have hs' : -3 < s.re := hs
    set δ : ℝ := (s.re + 3) / 2 with hδ
    set R : ℝ := ‖s‖ + 1 with hR
    let U : Set ℂ := {z : ℂ | -3 + δ < z.re} ∩ {z : ℂ | ‖z‖ < R}
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsU : s ∈ U := ⟨show -3 + δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
    have hu_sum : Summable (fun n : ℕ =>
        M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1))
      refine (h.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))).congr (fun n => ?_)
      push_cast; ring_nf
    have hT : DifferentiableOn ℂ (fun z => ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 z)))) n) U := by
      refine differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => ((differentiable_const _).mul (d4 n)).differentiableOn) hUo ?_
      intro n z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : -3 + δ < z.re := hz1
      have hz2' : ‖z‖ < R := hz2
      rw [norm_mul]
      refine (mul_le_mul (hA4' n) (K4_le z n (e := -(1 + δ)) hz2'.le (by linarith) (by linarith))
        (norm_nonneg _) hM40).trans (le_of_eq (by ring))
    have h1 : DifferentiableAt ℂ (fun z => c1 * K0 z 0 + c2 * Δ (K0 z) 0 + c3 * Δ (Δ (K0 z)) 0) s :=
      ((((dK0 0).const_mul c1).add ((dΔ _ dK0 0).const_mul c2)).add
        ((dΔ _ (dΔ _ dK0) 0).const_mul c3)) s
    exact (h1.add (hT.differentiableAt (hUo.mem_nhds hsU))).differentiableWithinAt
  have ho : IsOpen {z : ℂ | -3 < z.re} := isOpen_lt continuous_const continuous_re
  have hcv : Convex ℝ {z : ℂ | -3 < z.re} :=
    (convex_Ioi (-3 : ℝ)).linear_preimage reCLM.toLinearMap
  have hEq : Set.EqOn χ.LFunction E {z : ℂ | -3 < z.re} := by
    refine (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd ho) hcv.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact hrep z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  set s0 : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs0
  have hre : -2 ≤ w.re := by
    have h := Complex.abs_re_le_norm (w - s0)
    have e : (w - s0).re = w.re - 2 := by simp [hs0]
    rw [e] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hs0n : ‖s0‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hwn : ‖w‖ ≤ |t| + 6 := by
    have h2 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      calc ‖w‖ = ‖s0 + (w - s0)‖ := by ring_nf
        _ ≤ ‖s0‖ + ‖w - s0‖ := norm_add_le _ _
    linarith
  rw [hEq (show -3 < w.re by linarith)]
  simp only [E]
  set R : ℝ := |t| + 6 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK00 : ‖K0 w 0‖ = 1 := by rw [norm_K0]; simp
  have hK01 : ‖K0 w 1‖ ≤ 4 := by
    rw [norm_K0]
    have : (((1 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK02 : ‖K0 w 2‖ ≤ 9 := by
    rw [norm_K0]
    have : (((2 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((2 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK10 : ‖Δ (K0 w) 0‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hK00]; linarith
  have hK20 : ‖Δ (Δ (K0 w)) 0‖ ≤ 18 := by
    have hΔ1 : ‖Δ (K0 w) 1‖ ≤ 13 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hT : ‖∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
      M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * Z := by
    refine tsum_of_norm_bounded
      (hZs.hasSum.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))) ?_
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hA4' n) (K4_le w n (e := -2) hwn (by linarith) (by linarith))
      (norm_nonneg _) hM40).trans (le_of_eq (by ring))
  set X : ℝ := |t| + 2 with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg t; linarith
  have hP : R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) ≤ 625 * X ^ 4 := by
    calc R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))
        ≤ (5 * X) * ((5 * X) * ((5 * X) * ((5 * X) * 1))) := by gcongr <;> linarith
      _ = 625 * X ^ 4 := by ring
  have hmain :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        u * 1 * 1 + u * (2 * (u * 1)) * 5 + u * (2 * (u * (2 * (u * 1)))) * 18 +
          M4 * (625 * X ^ 4) * Z := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hK00]; exact mul_le_mul_of_nonneg_right hc1b zero_le_one
        · rw [norm_mul]; exact mul_le_mul hc2b hK10 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul hc3b hK20 (norm_nonneg _) (by positivity)
    · refine hT.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM40) hZ0
  have hX1 : 1 ≤ X := by linarith
  have hpow4 :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        A * (u * X) ^ (4 : ℕ) := by
    refine hmain.trans ?_
    have hv1 : u ≤ u ^ 4 * X ^ 4 :=
      (le_self_pow₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv2 : u ^ 2 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv3 : u ^ 3 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    rw [hM4, hAdef, mul_pow]
    nlinarith [mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ u ^ 4 * X ^ 4)]
  refine hpow4.trans ?_
  have huX1 : 1 ≤ u * X := by nlinarith
  have hrpow : (u * X) ^ (4 : ℕ) ≤ (u * X) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le huX1 (by norm_num; exact hA4)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end Abel4

namespace ContourCore

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-! ### Part 1: Elementary 1D pigeonhole -/

lemma pigeonhole_Ioo (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |x - s| := by
  set n : ℕ := S.card + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set h : ℝ := (b - a) / (n : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hn_pos
  let bin : ℝ → ℕ := fun s => ⌊(s - a) / h⌋₊
  have hcard : (S.image bin).card < (Finset.range n).card := by
    calc (S.image bin).card ≤ S.card := Finset.card_image_le
      _ < n := Nat.lt_succ_self S.card
      _ = (Finset.range n).card := (Finset.card_range n).symm
  obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk_lt : k < n := Finset.mem_range.mp hk_mem
  refine ⟨a + ((k : ℝ) + 1 / 2) * h, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1 / 2) * h := by positivity
    linarith
  · have hk1 : ((k : ℝ) + 1 / 2) < (n : ℝ) := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      linarith
    have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hn_pos.ne'
    nlinarith
  · intro s hs
    have hdist_eq : (b - a) / (2 * ((S.card : ℝ) + 1)) = h / 2 := by
      dsimp only [h, n]; push_cast; field_simp
    rw [hdist_eq]
    by_contra hlt
    push Not at hlt
    have h1 : a + (k : ℝ) * h < s := by
      have := (abs_lt.mp hlt).2
      linarith
    have h2 : s < a + ((k : ℝ) + 1) * h := by
      have := (abs_lt.mp hlt).1
      linarith
    have hdiv1 : (k : ℝ) ≤ (s - a) / h := by
      rw [le_div_iff₀ hh_pos]; linarith
    have hdiv2 : (s - a) / h < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hh_pos]; linarith
    have hfl : bin s = k := by
      dsimp only [bin]
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv1)]
      exact ⟨hdiv1, hdiv2⟩
    exact hk_not (Finset.mem_image.mpr ⟨s, hs, hfl⟩)

/-! ### Part 2: Rectangle contour integrals for 1/(s-w) and 1/s^2 -/

private lemma integral_x_div_sq_add_sq (a b u d : ℝ) (hd : d ≠ 0) :
    ∫ x in a..b, (x - u) / ((x - u) ^ 2 + d ^ 2) =
      (1 / 2) * Real.log (((b - u) ^ 2 + d ^ 2) / ((a - u) ^ 2 + d ^ 2)) := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + d ^ 2))
        ((x - u) / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + d ^ 2) (2 * (x - u)) x := by
      have := ((hasDerivAt_id x).sub_const u).pow 2
      simpa using this.add_const (d ^ 2)
    have h2 := (h1.log (hpos x).ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    have hp := (hpos x).ne'
    field_simp [hp]
  have hcont : ContinuousOn (fun x : ℝ => (x - u) / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact ((continuousAt_id.sub continuousAt_const).div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  rw [← mul_sub, ← Real.log_div (hpos b).ne' (hpos a).ne']

private lemma integral_c_div_sq_add_sq (a b u d : ℝ) (hd : 0 < d) :
    ∫ x in a..b, d / ((x - u) ^ 2 + d ^ 2) =
      Real.arctan ((b - u) / d) - Real.arctan ((a - u) / d) := by
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - u) / d))
        (d / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) / d) (1 / d) x := by
      simpa using ((hasDerivAt_id x).sub_const u).div_const d
    have h2 := (Real.hasDerivAt_arctan ((x - u) / d)).comp x h1
    refine h2.congr_deriv ?_
    have hdne : d ≠ 0 := hd.ne'
    have hne1 : 1 + ((x - u) / d) ^ 2 ≠ 0 := by positivity
    have hne2 : (x - u) ^ 2 + d ^ 2 ≠ 0 := (hpos x).ne'
    field_simp [hdne, hne1, hne2]
    ring
  have hcont : ContinuousOn (fun x : ℝ => d / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact (continuousAt_const.div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma arctan_add_arctan_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hp hq)
  rw [inv_div] at h
  linarith

lemma rect_integral_inv_sub (a b c d : ℝ) (w : ℂ)
    (ha : a < w.re) (hb : w.re < b) (hc : c < w.im) (hd : w.im < d) :
    (((∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - w)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - w)⁻¹)) +
      I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - w)⁻¹)) -
      I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - w)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  set u := w.re
  set v := w.im
  have hbu : 0 < b - u := sub_pos.mpr hb
  have hua : 0 < u - a := sub_pos.mpr ha
  have hdv : 0 < d - v := sub_pos.mpr hd
  have hvc : 0 < v - c := sub_pos.mpr hc
  have hinv_eq : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
      (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
      ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro x y
    have hre : ((x : ℂ) + (y : ℂ) * I - w).re = x - u := by simp [u]
    have him : ((x : ℂ) + (y : ℂ) * I - w).im = y - v := by simp [v]
    apply Complex.ext
    · rw [Complex.inv_re, Complex.normSq_apply, hre, him]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, sq]
    · rw [Complex.inv_im, Complex.normSq_apply, hre, him]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sq]
  have hint_horiz : ∀ y : ℝ, y ≠ v →
      ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
        ((∫ x in a..b, (x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
        ((∫ x in a..b, -(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro y hy
    have hy0 : y - v ≠ 0 := sub_ne_zero.mpr hy
    have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + (y - v) ^ 2 := fun x => by
      have : 0 < (y - v) ^ 2 := sq_pos_of_ne_zero hy0
      positivity
    have h1 : IntervalIntegrable (fun x : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne') |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun x : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne')).mul continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hint_vert : ∀ x : ℝ, x ≠ u →
      I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I - w)⁻¹) =
        ((∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) +
        ((∫ y in c..d, (x - u) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) * I := by
    intro x hx
    have hx0 : x - u ≠ 0 := sub_ne_zero.mpr hx
    have hpos : ∀ y : ℝ, 0 < (y - v) ^ 2 + (x - u) ^ 2 := fun y => by
      have : 0 < (x - u) ^ 2 := sq_pos_of_ne_zero hx0
      positivity
    have h1 : IntervalIntegrable (fun y : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)
        |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun y : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).neg.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)).mul
        continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hswap : ∀ y : ℝ, (x - u) ^ 2 + (y - v) ^ 2 = (y - v) ^ 2 + (x - u) ^ 2 := fun y => add_comm _ _
    simp_rw [hswap]
    have hneg : ∫ y in c..d, -(y - v) / ((y - v) ^ 2 + (x - u) ^ 2) =
        -(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      simp_rw [neg_div]
      exact intervalIntegral.integral_neg
    rw [hneg, mul_add]
    have hI2 : I * (↑(-∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) * I) =
        ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      push_cast
      calc I * (-(↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2))) * I)
          = -(I * I) * ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by ring
        _ = ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by simp
    rw [hI2]
    ring
  rw [hint_horiz c hc.ne, hint_horiz d hd.ne', hint_vert b hb.ne', hint_vert a ha.ne]
  have h1 := integral_x_div_sq_add_sq a b u (c - v) (sub_ne_zero.mpr hc.ne)
  have h2 := integral_x_div_sq_add_sq a b u (d - v) (sub_ne_zero.mpr hd.ne')
  have h3 := integral_x_div_sq_add_sq c d v (b - u) (sub_ne_zero.mpr hb.ne')
  have h4 := integral_x_div_sq_add_sq c d v (a - u) (sub_ne_zero.mpr ha.ne)
  have hc_im : ∫ x in a..b, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) =
      Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c)) := by
    have : ∀ x : ℝ, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) = (v - c) / ((x - u) ^ 2 + (v - c) ^ 2) := by
      intro x; congr 1 <;> ring
    simp_rw [this]
    rw [integral_c_div_sq_add_sq a b u (v - c) hvc]
    have : (a - u) / (v - c) = -((u - a) / (v - c)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hd_im : ∫ x in a..b, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) =
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) := by
    have : ∀ x : ℝ, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) = -((d - v) / ((x - u) ^ 2 + (d - v) ^ 2)) := by
      intro x; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq a b u (d - v) hdv]
    have : (a - u) / (d - v) = -((u - a) / (d - v)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hb_im : ∫ y in c..d, (b - u) / ((y - v) ^ 2 + (b - u) ^ 2) =
      Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u)) := by
    rw [integral_c_div_sq_add_sq c d v (b - u) hbu]
    have : (c - v) / (b - u) = -((v - c) / (b - u)) := by ring
    rw [this, Real.arctan_neg]; ring
  have ha_im : ∫ y in c..d, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) =
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) := by
    have : ∀ y : ℝ, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) = -((u - a) / ((y - v) ^ 2 + (u - a) ^ 2)) := by
      intro y
      have heq : (a - u) ^ 2 = (u - a) ^ 2 := by ring
      rw [heq]; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq c d v (u - a) hua]
    have : (c - v) / (u - a) = -((v - c) / (u - a)) := by ring
    rw [this, Real.arctan_neg]; ring
  rw [h1, h2, h3, h4, hc_im, hd_im, hb_im, ha_im]
  have hBR : 0 < (b - u) ^ 2 + (c - v) ^ 2 := by positivity
  have hBL : 0 < (a - u) ^ 2 + (c - v) ^ 2 := by
    have : 0 < (c - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne)
    positivity
  have hTR : 0 < (b - u) ^ 2 + (d - v) ^ 2 := by positivity
  have hTL : 0 < (a - u) ^ 2 + (d - v) ^ 2 := by
    have : 0 < (d - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne')
    positivity
  have hre_zero :
      (1 / 2) * Real.log (((b - u) ^ 2 + (c - v) ^ 2) / ((a - u) ^ 2 + (c - v) ^ 2)) -
      (1 / 2) * Real.log (((b - u) ^ 2 + (d - v) ^ 2) / ((a - u) ^ 2 + (d - v) ^ 2)) +
      (1 / 2) * Real.log (((d - v) ^ 2 + (b - u) ^ 2) / ((c - v) ^ 2 + (b - u) ^ 2)) -
      (1 / 2) * Real.log (((d - v) ^ 2 + (a - u) ^ 2) / ((c - v) ^ 2 + (a - u) ^ 2)) = 0 := by
    rw [Real.log_div hBR.ne' hBL.ne', Real.log_div hTR.ne' hTL.ne',
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    have e1 : (d - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e2 : (c - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    have e3 : (d - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e4 : (c - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    rw [e1, e2, e3, e4]; ring
  have him_eq :
      (Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c))) -
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) +
      (Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u))) -
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) = 2 * Real.pi := by
    have p1 := arctan_add_arctan_inv hbu hvc
    have p2 := arctan_add_arctan_inv hua hvc
    have p3 := arctan_add_arctan_inv hbu hdv
    have p4 := arctan_add_arctan_inv hua hdv
    linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im]
    linarith [hre_zero]
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero]
    exact him_eq

lemma rect_integral_inv_sq (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) ^ 2)⁻¹)) +
      I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) -
      I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) = 0 := by
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      ∫ x in a..b, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ =
        -((b : ℂ) + (y : ℂ) * I)⁻¹ + ((a : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h =>
      hy (by have := congrArg Complex.im h; simpa using this)
    have hder : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (h1.inv (hne x)).neg
      refine h2.congr_deriv ?_
      have := hne x
      field_simp [this]
    have hcont : ContinuousOn (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc a b) := by
      intro x _
      exact (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).pow 2).inv₀
        (pow_ne_zero 2 (hne x))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  have hvert : ∀ x : ℝ, x ≠ 0 →
      I * (∫ y in c..d, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        -((x : ℂ) + (d : ℂ) * I)⁻¹ + ((x : ℂ) + (c : ℂ) * I)⁻¹ := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h =>
      hx (by have := congrArg Complex.re h; simpa using this)
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun y : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) (I * ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        simpa using this
      have h2 := (h1.inv (hne y)).neg
      refine h2.congr_deriv ?_
      have := hne y
      field_simp [this]
    have hcont : ContinuousOn (fun y : ℝ => I * (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc c d) := by
      intro y _
      exact (continuousAt_const.mul (((continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 2).inv₀
        (pow_ne_zero 2 (hne y)))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  rw [hhoriz c hc.ne, hhoriz d hd.ne', hvert b hb.ne', hvert a ha.ne]
  ring

/-! ### Part 3: Zero-freeness and order at 0 of primitive Dirichlet L-functions -/

lemma LFunction_ne_zero_of_re_le_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) (s : ℂ)
    (hs_re : s.re ≤ 0) (hs_gt : -1 < s.re) (hs0 : s ≠ 0) :
    χ.LFunction s ≠ 0 := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp; linarith)
  have hΛw : χ⁻¹.completedLFunction (1 - s) ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hd1), h, zero_div]
  have hFE := hprim.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hFE
  have hΛs : χ.completedLFunction s ≠ 0 := by
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  have hGs : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      rcases n with _ | n
      · exact hs0 (by simpa using hn)
      · have hre : s.re = -(2 * ((n + 1 : ℕ) : ℝ)) := by
          have := congrArg Complex.re hn; simpa using this
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
    · rw [ho.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : s.re + 1 = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1)]
  exact div_ne_zero hΛs hGs

lemma LFunction_order_at_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) :
    (χ.Odd → χ.LFunction 0 ≠ 0) ∧
    (χ.Even → χ.LFunction 0 = 0 ∧ deriv χ.LFunction 0 ≠ 0) := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp)
  have hΛw : χ⁻¹.completedLFunction 1 ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inr hd1), h, zero_div]
  have hΛ0 : χ.completedLFunction 0 ≠ 0 := by
    have hFE := hprim.completedLFunction_one_sub 1
    rw [sub_self] at hFE
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  constructor
  · intro ho
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hd1),
      ho.gammaFactor_def 0, zero_add]
    have hG1 : Complex.Gammaℝ 1 ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : (1 : ℝ) = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact div_ne_zero hΛ0 hG1
  · intro he
    have hL_eq : χ.LFunction = fun s => χ.completedLFunction s * (Complex.Gammaℝ s)⁻¹ := by
      funext s
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1),
        he.gammaFactor_def s, div_eq_mul_inv]
    have hG0 : (Complex.Gammaℝ 0)⁻¹ = 0 := by
      rw [Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero]
    refine ⟨by rw [hL_eq]; simp [hG0], ?_⟩
    set ψ : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ (s / 2) / (2 * Complex.Gamma (s / 2 + 1))
    have hinv_eq : ∀ᶠ s : ℂ in nhds 0, (Complex.Gammaℝ s)⁻¹ = s * ψ s := by
      have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
      filter_upwards [hball] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hG0]
      · rw [Complex.Gammaℝ_def, mul_inv]
        have hGadd := Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
        have hpi : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
          rw [← Complex.cpow_neg]; congr 1; ring
        have hGne : Complex.Gamma (s / 2) ≠ 0 := by
          refine Complex.Gamma_ne_zero fun m => ?_
          intro hm
          rcases m with _ | m
          · apply hs0
            have : s / 2 = 0 := by simpa using hm
            exact (div_eq_zero_iff.mp this).resolve_right two_ne_zero
          · rw [Metric.mem_ball, dist_zero_right] at hs
            have hnorm : ‖s / 2‖ = ((m + 1 : ℕ) : ℝ) := by
              rw [hm, norm_neg, Complex.norm_natCast]
            rw [norm_div, Complex.norm_ofNat] at hnorm
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith
        dsimp only [ψ]
        rw [hpi, hGadd]
        field_simp [hGne]
    have hψ_cont : ContinuousAt ψ 0 := by
      dsimp only [ψ]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) 0 :=
        ((differentiableAt_id.div_const 2).const_cpow (Or.inl hpi0)).continuousAt
      have h2 : ContinuousAt (fun s : ℂ => 2 * Complex.Gamma (s / 2 + 1)) 0 := by
        have hg : DifferentiableAt ℂ Complex.Gamma (0 / 2 + 1) :=
          Complex.differentiableAt_Gamma _ fun m => by
            intro hm
            have := congrArg Complex.re hm
            simp at this
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
        exact ((hg.comp 0 ((differentiableAt_id.div_const 2).add_const 1)).const_mul 2).continuousAt
      exact h1.div h2 (by simp [Complex.Gamma_one])
    have hGinv_der : HasDerivAt (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) (ψ 0) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s * ψ s) (ψ 0) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hEq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
            ψ t = t⁻¹ • ((0 + t) * ψ (0 + t) - 0 * ψ 0) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := ht
          simp [smul_eq_mul, inv_mul_cancel_left₀ ht0]
        exact (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq
      exact h1.congr_of_eventuallyEq hinv_eq
    have hL_der : HasDerivAt χ.LFunction (χ.completedLFunction 0 * ψ 0) 0 := by
      have h1 := ((DirichletCharacter.differentiable_completedLFunction hχ1 0).hasDerivAt).mul hGinv_der
      rw [hG0, mul_zero, zero_add] at h1
      rwa [hL_eq]
    rw [hL_der.deriv]
    refine mul_ne_zero hΛ0 ?_
    dsimp only [ψ]
    simp [Complex.Gamma_one]

end ContourCore

namespace LandauDecomp

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

lemma lower_on_re_two {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) := by
    have hbd : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          hre, Real.rpow_two]
        have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
        exact div_le_div_of_nonneg_right hχ (by positivity)
    exact Summable.of_norm_bounded (by simpa using hasSum_zeta_two.summable) hbd
  have hLeq : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n :=
    DirichletCharacter.LFunction_eq_LSeries χ hre1
  rw [hLeq, hS.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  have htail_bd : ‖∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      Real.pi ^ 2 / 6 - 1 := by
    rw [← zeta_two_tail]
    have hz2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hsum_r : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 1 <;> simp [h]) hz2
    refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) |>.trans
      (Summable.tsum_le_tsum ?_ (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) hsum_r)
    all_goals
      intro n
      by_cases hne : n = 1
      · simp [hne]
      · simp only [hne, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (by positivity)
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)))
  simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

lemma lower_const_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have hp : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma norm_logDeriv_zero_free (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ) (hK : 0 < K)
    (hgd : DifferentiableOn ℂ g (closedBall s₀ (3 / 2)))
    (hne : ∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖)
    (s : ℂ) (hs : s ∈ closedBall s₀ 1) :
    ‖deriv g s / g s‖ ≤ 144 * K := by
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz; exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han : AnalyticOnNhd ℂ g (ball s₀ (3 / 2)) :=
    (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h3 := (hgdA z hz).hasDerivAt.mul ((hF z hz).neg).cexp
    refine h3.congr_deriv ?_
    field_simp [hgz]
    ring
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ K := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp (by nlinarith)
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * K := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw; exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := fun w hw =>
      ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ K} :=
      fun w hw => hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.borelCaratheodory_zero hK hhd hmaps (by norm_num) hw (by simp [hF0])
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    calc ‖F z‖ ≤ 2 * K * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * K := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hK.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * K) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * K / (1 / 8) = 144 * K := by ring
  linarith

private lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

private lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

private lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hfg s₀, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]; exact hz

private lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

private lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hxU : x ∈ ball s₀ (3 / 2) := closedBall_subset_ball (by norm_num) hxK
  exact hf0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr (mem_ball_self (by norm_num)))

private lemma main_ind_exact (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ∀ n : ℕ, ∀ f : ℂ → ℂ, ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      L.length = n ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → L.count x = analyticOrderNatAt f x) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := fun x => by
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG : AnalyticOnNhd ℂ (dslope f ρ) (ball s₀ (3 / 2)) :=
      (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have hord_any : ∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → analyticOrderNatAt f x =
        (if x = ρ then 1 else 0) + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hx)
      rw [← hfun] at h
      have hlin : analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
        split_ifs with h'
        · subst h'; simp [analyticOrderNatAt]
        · simp [analyticOrderNatAt, h']
      rw [h, hlin]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl (fun x hx => hord_any x (hZs x hx)), Finset.sum_add_distrib,
        Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hlen, hL, hcnt, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, ?_, ?_, hne', ?_⟩
    · intro z; rw [hfg z, hfg' z]; simp only [List.map_cons, List.prod_cons, mul_assoc]
    · simp only [List.length_cons, hlen]; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact hρ2
      · exact hL r h
    · intro x hx
      rw [hord_any x hx, List.count_cons, hcnt x hx]
      by_cases hxr : x = ρ
      · subst hxr; simp [add_comm]
      · simp [hxr, beq_false_of_ne (Ne.symm hxr)]
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := hb' z hz
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · push Not at hex
    have hn0 : n = 0 := by
      rw [← hn]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : f x ≠ 0 := hex x (hZs x hx)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    refine ⟨[], f, hf, fun z => by simp, by simp [hn0], fun _ h => by simp at h, ?_,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    · intro x hx
      have hx0 : f x ≠ 0 := hex x hx
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    · intro z hz; rw [hn0, pow_zero, mul_one]; exact hbd z hz

private lemma jensen_count_unit (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hf0 : f s₀ ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let a : ℂ := (f s₀)⁻¹
  let g : ℂ → ℂ := fun z => a * f z
  have ha_ne : a ≠ 0 := inv_ne_zero hf0
  have hga : AnalyticOnNhd ℂ g (closedBall s₀ |(7 / 5 : ℝ)|) := by
    rw [abs_of_pos (by norm_num)]
    exact (analyticOnNhd_const (v := a)).mul (han.mono (closedBall_subset_ball (by norm_num)))
  have hg0 : g s₀ = 1 := inv_mul_cancel₀ hf0
  have hgb : ∀ z ∈ sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num)] at hz
    have hmem : z ∈ closedBall s₀ (3 / 2) :=
      closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)
    have hfz := hbd z hmem
    have hf0pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
    show ‖a * f z‖ ≤ M
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hf0pos]
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := 5 / 4) (R := 7 / 5) (M := M) (f := g)
    (by norm_num) (by norm_num) hM.le hga (by rw [hg0]; exact one_ne_zero) hgb
  rw [hg0, norm_one, div_one] at hJ
  have hsup : (Function.support (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|)).finiteSupport (isCompact_closedBall _ _)
  have hga54 : AnalyticOnNhd ℂ g (closedBall s₀ |(5 / 4 : ℝ)|) :=
    hga.mono (closedBall_subset_closedBall (by norm_num))
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hga54
  have hsum_le : (∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)) ≤
      ∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u := by
    rw [finsum_eq_sum _ hsup]
    have hZsub : ∀ x ∈ Z, (analyticOrderNatAt f x : ℤ) ≤
        MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
      intro x hx
      have hx_cb : x ∈ closedBall s₀ |(5 / 4 : ℝ)| := by
        rw [abs_of_pos (by norm_num), mem_cb]; exact hZs x hx
      rw [MeromorphicOn.divisor_apply (hga.mono (closedBall_subset_closedBall (by norm_num))).meromorphicOn hx_cb]
      have hfu : AnalyticAt ℂ f x := han x (by rw [mem_ball, dist_eq_norm]; linarith [hZs x hx])
      have hgu : AnalyticAt ℂ g x := (analyticAt_const (v := a)).mul hfu
      have hord_eq : analyticOrderAt g x = analyticOrderAt f x := by
        have hmul := analyticOrderAt_mul (f := fun _ : ℂ => a) (g := f) (analyticAt_const (v := a)) hfu
        have h0 : analyticOrderAt (fun _ : ℂ => a) x = 0 := analyticOrderAt_eq_zero.mpr (Or.inr ha_ne)
        rw [h0, zero_add] at hmul
        exact hmul
      rw [hgu.meromorphicOrderAt_eq, hord_eq]
      have hne : analyticOrderAt f x ≠ ⊤ := ord_ne_top f s₀ hf hf0 x (hZs x hx)
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne]
      simp
    calc ∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)
        ≤ ∑ x ∈ Z, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum hZsub
      _ ≤ ∑ x ∈ Z ∪ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ x ∈ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hcast : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u : ℤ) : ℝ) := by
    exact_mod_cast hsum_le
  exact hcast.trans hJ

lemma logDeriv_list_prod_mul (L : List ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (hL : ∀ ρ ∈ L, z ≠ ρ) :
    deriv (fun w => (L.map (fun ρ => w - ρ)).prod * g w) z /
      ((L.map (fun ρ => z - ρ)).prod * g z) =
    deriv g z / g z + (L.map (fun ρ => (z - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (hL ρ List.mem_cons_self)
    have hL' : ∀ r ∈ L, z ≠ r := fun r hr => hL r (List.mem_cons_of_mem ρ hr)
    have hprod_L : (L.map (fun r => z - r)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0
      obtain ⟨r, hr, hzr⟩ := List.mem_map.mp h0
      exact sub_ne_zero.mpr (hL' r hr) hzr
    have hprod_ne : (L.map (fun r => z - r)).prod * g z ≠ 0 := mul_ne_zero hprod_L hg0
    have hdiff_tail : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod * g w) z := by
      have hp : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod) z := by
        clear ih hL hL' hprod_L hprod_ne
        induction L with
        | nil => exact differentiableAt_const 1
        | cons r L' ih' =>
          simp only [List.map_cons, List.prod_cons]
          exact (differentiableAt_id.sub_const r).mul ih'
      exact hp.mul hg
    have hfun : (fun w => ((ρ :: L).map (fun r => w - r)).prod * g w) =
        fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w) := by
      funext w; simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [hfun]
    have hder : HasDerivAt (fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w))
        (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) z :=
      (hasDerivAt_id z |>.sub_const ρ).mul hdiff_tail.hasDerivAt
    rw [hder.deriv]
    have hstep : (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) /
          ((z - ρ) * ((L.map (fun r => z - r)).prod * g z)) =
        (z - ρ)⁻¹ + deriv (fun w => (L.map (fun r => w - r)).prod * g w) z /
          ((L.map (fun r => z - r)).prod * g z) := by
      field_simp [hzρ, hprod_L, hg0]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    rw [hstep, ih hL']
    ring

lemma landau_decomp_LFunction :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t₀ : ℝ,
        let s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
        ∃ (L : List ℂ) (g : ℂ → ℂ),
          DifferentiableOn ℂ g (closedBall s₀ (39 / 10)) ∧
          (∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
          (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0) ∧
          (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
          (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)) ∧
          (∀ z ∈ closedBall s₀ (13 / 4), g z ≠ 0) ∧
          (∀ z ∈ closedBall s₀ (13 / 5),
            ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2))) := by
  obtain ⟨A, hA_pos, hAbel⟩ := Abel4.main_bound
  set m₀ : ℝ := 2 - Real.pi ^ 2 / 6
  have hm₀_pos : 0 < m₀ := lower_const_pos
  set cJ : ℝ := Real.log ((7 / 5 : ℝ) / (5 / 4))
  have hcJ_pos : 0 < cJ := Real.log_pos (by norm_num)
  set K₁ : ℝ := max 1 (A + |Real.log (A / m₀)| + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_L : ℝ := max (K₁ / cJ) (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5))
  have hC_L_pos : 0 < C_L := by
    have : 0 < K₁ / cJ := div_pos hK₁_pos hcJ_pos
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C_L, hC_L_pos, ?_⟩
  intro d hNZ hd χ hprim t₀
  set s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I with hs₀_def
  set sc : ℝ := 13 / 5 with hsc_def
  have hsc_pos : (0 : ℝ) < sc := by norm_num [hsc_def]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  set X : ℝ := (d : ℝ) * (|t₀| + 2) with hX_def
  have hX6 : (6 : ℝ) ≤ X := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht2 : (2 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
    nlinarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  -- Rescale: f(u) = χ.LFunction (s₀ + sc * u)
  let f : ℂ → ℂ := fun u => χ.LFunction (s₀ + (sc : ℂ) * u)
  have hf_diff : Differentiable ℂ f := fun u =>
    (DirichletCharacter.differentiable_LFunction hχ1 _).comp u
      ((differentiableAt_const s₀).add ((differentiableAt_const (sc : ℂ)).mul differentiableAt_id))
  have hf0_norm : m₀ ≤ ‖f 0‖ := by
    simpa [f, s₀, m₀] using lower_on_re_two χ t₀
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos hf0_norm)
  set M : ℝ := Real.exp (K₁ * Real.log X) with hM_def
  have hM1 : 1 < M := by
    rw [hM_def, Real.one_lt_exp_iff]
    exact mul_pos hK₁_pos hlogX_pos
  have hf_bd : ∀ u ∈ closedBall (0 : ℂ) (3 / 2), ‖f u‖ ≤ M * ‖f 0‖ := by
    intro u hu
    have hu' : ‖u‖ ≤ 3 / 2 := by simpa [mem_cb] using hu
    have hmem4 : s₀ + (sc : ℂ) * u ∈ closedBall s₀ 4 := by
      rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      rw [hsc_def]; linarith
    have h1 : ‖f u‖ ≤ A * X ^ A := hAbel d hd χ hχ1 t₀ _ hmem4
    have h2 : A * X ^ A / m₀ ≤ M := by
      have heq : A * X ^ A / m₀ = A / m₀ * X ^ A := by ring
      rw [heq]
      have hpos1 : 0 < A / m₀ * X ^ A := by positivity
      rw [← Real.exp_log hpos1, hM_def, Real.exp_le_exp]
      rw [Real.log_mul (div_pos hA_pos hm₀_pos).ne' (Real.rpow_pos_of_pos (by linarith) A).ne',
        Real.log_rpow (by linarith)]
      have hle1 : Real.log (A / m₀) ≤ |Real.log (A / m₀)| := le_abs_self _
      have hle2 : A + |Real.log (A / m₀)| + 1 ≤ K₁ := le_max_right _ _
      nlinarith [abs_nonneg (Real.log (A / m₀))]
    have h3 : A * X ^ A ≤ M * m₀ := (div_le_iff₀ hm₀_pos).mp h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hf0_norm (by positivity)))
  have hfin := zeros_finite f 0 hf_diff.differentiableOn hf0
  let Zf : Finset ℂ := hfin.toFinset
  have hZfs : ∀ x ∈ Zf, ‖x - 0‖ ≤ 5 / 4 := fun x hx => by
    rw [sub_zero]; exact (hfin.mem_toFinset.mp hx).1 |> fun h => by simpa using h
  have hZmem : ∀ z : ℂ, ‖z - 0‖ ≤ 5 / 4 → f z = 0 → z ∈ Zf := fun z hz h0 =>
    hfin.mem_toFinset.mpr ⟨hz, h0⟩
  set n : ℕ := ∑ x ∈ Zf, analyticOrderNatAt f x
  have hn_jensen : (n : ℝ) ≤ (K₁ / cJ) * Real.log X := by
    have hJ := jensen_count_unit f 0 M hM1 hf_diff.differentiableOn hf0 hf_bd Zf hZfs
    rw [hM_def, Real.log_exp] at hJ
    calc (n : ℝ) ≤ K₁ * Real.log X / cJ := hJ
      _ = (K₁ / cJ) * Real.log X := by ring
  obtain ⟨Lu, gu, hgu_diff, hfu_eq, hLu_len, hLu_bd, hLu_cnt, hgu_ne, hgu_bd⟩ :=
    main_ind_exact 0 Zf hZfs n f M (by linarith [hM1]) hf_diff.differentiableOn hf0 hf_bd hZmem rfl
  -- Map back to z-coordinates: z = s₀ + sc * u, u = (z - s₀) / sc
  let L : List ℂ := Lu.map (fun u => s₀ + (sc : ℂ) * u)
  let g : ℂ → ℂ := fun z => ((sc : ℂ) ^ n)⁻¹ * gu ((z - s₀) / (sc : ℂ))
  have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
  have hL_len : L.length = n := by simp [L, hLu_len]
  have hprod_map : ∀ z : ℂ, (L.map (fun ρ => z - ρ)).prod =
      (sc : ℂ) ^ n * (Lu.map (fun u => (z - s₀) / (sc : ℂ) - u)).prod := by
    intro z
    rw [← hLu_len]
    dsimp only [L]
    rw [List.map_map]
    clear hgu_diff hfu_eq hLu_len hLu_bd hLu_cnt hgu_ne hgu_bd hL_len
    induction Lu with
    | nil => simp
    | cons u Lu' ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply, pow_succ', ih]
      have h1 : z - (s₀ + (sc : ℂ) * u) = (sc : ℂ) * ((z - s₀) / (sc : ℂ) - u) := by
        field_simp [hscC]; ring
      rw [h1]; ring
  have hmap_cb : ∀ {a : ℝ} {z : ℂ}, z ∈ closedBall s₀ (sc * a) →
      (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) a := by
    intro a z hz
    rw [mem_cb, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
      div_le_iff₀ hsc_pos]
    rw [mem_cb] at hz; linarith
  refine ⟨L, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- DifferentiableOn g on closedBall s₀ (39/10)
    intro z hz
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (3 / 2) :=
      hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hz)
    have hlin : DifferentiableOn ℂ (fun w : ℂ => (w - s₀) / (sc : ℂ)) (closedBall s₀ (39 / 10)) :=
      (differentiableOn_id.sub (differentiableOn_const s₀)).div_const (sc : ℂ)
    have hcomp : DifferentiableWithinAt ℂ (fun w => gu ((w - s₀) / (sc : ℂ))) (closedBall s₀ (39 / 10)) z :=
      (hgu_diff _ hzu).comp z (hlin z hz) fun w hw =>
        hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hw)
    exact (differentiableWithinAt_const _).mul hcomp
  · -- Factorization χ.LFunction z = prod * g z
    intro z
    have hz_eq : s₀ + (sc : ℂ) * ((z - s₀) / (sc : ℂ)) = z := by field_simp [hscC]; ring
    have h1 := hfu_eq ((z - s₀) / (sc : ℂ))
    dsimp only [f] at h1
    rw [hz_eq] at h1
    rw [h1, hprod_map z]
    dsimp only [g]
    have hpow : (sc : ℂ) ^ n ≠ 0 := pow_ne_zero n hscC
    field_simp [hpow]
  · -- Every ρ ∈ L has ‖ρ - s₀‖ ≤ 13/4 and χ.LFunction ρ = 0
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hρ
    have hu_bd : ‖u‖ ≤ 5 / 4 := by simpa using hLu_bd u hu
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, hsc_def]
      linarith
    · have h1 := hfu_eq u
      dsimp only [f] at h1
      rw [h1]
      have h0 : (0 : ℂ) ∈ Lu.map (fun r => u - r) :=
        List.mem_map.mpr ⟨u, hu, sub_self u⟩
      rw [List.prod_eq_zero h0, zero_mul]
  · -- Multiplicity count
    intro ρ hρ
    set u : ℂ := (ρ - s₀) / (sc : ℂ)
    have hρ_eq : s₀ + (sc : ℂ) * u = ρ := by dsimp only [u]; field_simp [hscC]; ring
    have hu_bd : ‖u - 0‖ ≤ 5 / 4 := by
      rw [sub_zero]; dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_iff₀ hsc_pos, hsc_def]
      linarith
    have hinj : Function.Injective (fun w : ℂ => s₀ + (sc : ℂ) * w) := fun w₁ w₂ h => by
      have h1 : (sc : ℂ) * w₁ = (sc : ℂ) * w₂ := add_left_cancel h
      exact mul_left_cancel₀ hscC h1
    have hcnt_L : L.count ρ = Lu.count u := by
      rw [← hρ_eq]
      exact List.count_map_of_injective Lu _ hinj u
    rw [hcnt_L, hLu_cnt u hu_bd]
    -- analyticOrderNatAt f u = analyticOrderNatAt χ.LFunction ρ
    have hord_f : analyticOrderAt f u = analyticOrderAt χ.LFunction ρ := by
      have hL_an : AnalyticAt ℂ χ.LFunction ρ :=
        (DirichletCharacter.differentiable_LFunction hχ1).analyticAt ρ
      have hlin_an : AnalyticAt ℂ (fun w : ℂ => s₀ + (sc : ℂ) * w) u := by fun_prop
      have hne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
        have h0 : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := by
          rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simpa [f] using hf0))]
          exact ENat.zero_ne_top
        exact ((DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd
          isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ s₀) (Set.mem_univ ρ) h0
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an.analyticOrderAt_ne_top).mp hne_top
      have hcomp_eq : f =ᶠ[nhds u] fun w => (w - u) ^ analyticOrderNatAt χ.LFunction ρ •
          ((sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) := by
        have hnhds : Filter.Tendsto (fun w : ℂ => s₀ + (sc : ℂ) * w) (nhds u) (nhds ρ) := by
          rw [← hρ_eq]; exact hlin_an.continuousAt.tendsto
        filter_upwards [hnhds.eventually hφ_eq] with w hw
        dsimp only [f]
        rw [hw]
        have hsub : s₀ + (sc : ℂ) * w - ρ = (sc : ℂ) * (w - u) := by rw [← hρ_eq]; ring
        simp only [hsub, smul_eq_mul, mul_pow]
        ring
      have hφ'_an : AnalyticAt ℂ (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ *
          φ (s₀ + (sc : ℂ) * w)) u :=
        (analyticAt_const).mul (by
          rw [← hρ_eq] at hφ_an
          exact AnalyticAt.comp (f := fun w : ℂ => s₀ + (sc : ℂ) * w) (g := φ) hφ_an hlin_an)
      have hφ'_ne : (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * u) ≠ 0 := by
        rw [hρ_eq]; exact mul_ne_zero (pow_ne_zero _ hscC) hφ0
      rw [analyticOrderAt_congr hcomp_eq]
      have h1 := analyticOrderAt_mul (f := fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ)
        (g := fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))
        (by fun_prop) hφ'_an
      change analyticOrderAt ((fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) *
        (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))) u = _
      have hzero : analyticOrderAt
          (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) u = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hφ'_ne)
      rw [h1, hzero, add_zero]
      have hpow_ord : analyticOrderAt (fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) u =
          analyticOrderNatAt χ.LFunction ρ := by
        generalize analyticOrderNatAt χ.LFunction ρ = k
        induction k with
        | zero => simp [analyticOrderAt_eq_zero]
        | succ m ih =>
          have heq : (fun w : ℂ => (w - u) ^ (m + 1)) = (fun w : ℂ => (w - u) ^ m) * (fun w : ℂ => w - u) := by
            funext w; simp [pow_succ]
          have hmul := analyticOrderAt_mul
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - u) ^ m) u)
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - u) u)
          rw [heq, hmul, ih]
          simp
      rw [hpow_ord, analyticOrderNatAt, ENat.natCast_toNat hne_top]
    simp only [analyticOrderNatAt, hord_f]
  · -- Length bound
    rw [hL_len]
    exact hn_jensen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_pos.le)
  · -- g zero-free on closedBall s₀ (13/4)
    intro z hz
    dsimp only [g]
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (5 / 4) :=
      hmap_cb (a := 5 / 4) (by rw [show sc * (5 / 4) = 13 / 4 by norm_num [hsc_def]]; exact hz)
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero n hscC)) (hgu_ne _ hzu)
  · -- ‖deriv g z / g z‖ ≤ C_L * log X on closedBall s₀ (13/5)
    intro z hz
    set u : ℂ := (z - s₀) / (sc : ℂ) with hu_def
    have hu_cb : u ∈ closedBall (0 : ℂ) 1 :=
      hmap_cb (a := 1) (by rw [show sc * 1 = 13 / 5 by norm_num [hsc_def]]; exact hz)
    set K : ℝ := (K₁ + (K₁ / cJ) * Real.log 5) * Real.log X
    have hK_pos : 0 < K := by
      have : 0 < Real.log 5 := Real.log_pos (by norm_num)
      positivity
    have hgu_exp : ∀ w ∈ closedBall (0 : ℂ) (5 / 4), ‖gu w‖ ≤ Real.exp K * ‖gu 0‖ := by
      intro w hw
      have h1 := hgu_bd w (closedBall_subset_closedBall (by norm_num) hw)
      have h2 : M * 5 ^ n ≤ Real.exp K := by
        have hpos : 0 < M * 5 ^ n := by positivity
        rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
          hM_def, Real.log_exp, Real.log_pow]
        dsimp only [K]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hgu_logd := norm_logDeriv_zero_free gu 0 K hK_pos hgu_diff hgu_ne hgu_exp u hu_cb
    -- Relate deriv g z / g z = (1 / sc) * (deriv gu u / gu u)
    have hgu_at : DifferentiableAt ℂ gu u := by
      have hopen : IsOpen (ball (0 : ℂ) (3 / 2)) := isOpen_ball
      exact (hgu_diff.mono ball_subset_closedBall).differentiableAt
        (hopen.mem_nhds (closedBall_subset_ball (by norm_num) hu_cb))
    have hg_der : HasDerivAt g (((sc : ℂ) ^ n)⁻¹ * (deriv gu u * (sc : ℂ)⁻¹)) z := by
      have hlin : HasDerivAt (fun w : ℂ => (w - s₀) / (sc : ℂ)) (sc : ℂ)⁻¹ z := by
        simpa [one_div] using ((hasDerivAt_id z).sub_const s₀).div_const (sc : ℂ)
      have hcomp := hgu_at.hasDerivAt.comp z hlin
      exact hcomp.const_mul (((sc : ℂ) ^ n)⁻¹)
    have hlog_eq : deriv g z / g z = (sc : ℂ)⁻¹ * (deriv gu u / gu u) := by
      rw [hg_der.deriv]
      dsimp only [g]
      rw [← hu_def]
      have hpow : ((sc : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hscC)
      have hgu0 : gu u ≠ 0 := hgu_ne u (closedBall_subset_closedBall (by norm_num) hu_cb)
      field_simp [hpow, hgu0, hscC]
    rw [hlog_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
    calc sc⁻¹ * ‖deriv gu u / gu u‖
        ≤ sc⁻¹ * (144 * K) := mul_le_mul_of_nonneg_left hgu_logd (inv_nonneg.mpr hsc_pos.le)
      _ = (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5)) * Real.log X := by
          dsimp only [K, sc]; ring
      _ ≤ C_L * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le

end LandauDecomp

namespace RectResidue

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Contour integral of a function around the boundary of `[a, b] × [c, d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
    I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I))) -
    I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma rectInt_congr {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hb : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (c : ℂ) * I) = f₂ ((x : ℂ) + (c : ℂ) * I))
    (ht : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (d : ℂ) * I) = f₂ ((x : ℂ) + (d : ℂ) * I))
    (hr : ∀ y ∈ Set.uIcc c d, f₁ ((b : ℂ) + (y : ℂ) * I) = f₂ ((b : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ Set.uIcc c d, f₁ ((a : ℂ) + (y : ℂ) * I) = f₂ ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f₁ a b c d = rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

private lemma rectInt_sub {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s - f₂ s) a b c d = rectInt f₁ a b c d - rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_sub hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_add {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s + f₂ s) a b c d = rectInt f₁ a b c d + rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_add hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_add hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_add hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun s => k * f s) a b c d = k * rectInt f a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma rectInt_multiset_sum (M : Multiset ℂ) (coeff : ℂ → ℂ) (a b c d : ℝ)
    (hM : ∀ w ∈ M, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d) :
    rectInt (fun s => (M.map (fun w => coeff w * (s - w)⁻¹)).sum) a b c d =
      (2 * (Real.pi : ℂ) * I) * (M.map coeff).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    simp [rectInt]
  | cons w M' ih =>
    have hw := hM w (Multiset.mem_cons_self w M')
    have hM' : ∀ r ∈ M', a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d :=
      fun r hr => hM r (Multiset.mem_cons_of_mem hr)
    have hne_side : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        (∀ x : ℝ, (x : ℂ) + (c : ℂ) * I - r ≠ 0) ∧
        (∀ x : ℝ, (x : ℂ) + (d : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (b : ℂ) + (y : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (a : ℂ) + (y : ℂ) * I - r ≠ 0) := by
      intro r h1 h2 h3 h4
      refine ⟨fun x h => h3.ne (by have := congrArg Complex.im h; simp at this; linarith),
        fun x h => h4.ne' (by have := congrArg Complex.im h; simp at this; linarith),
        fun y h => h2.ne' (by have := congrArg Complex.re h; simp at this; linarith),
        fun y h => h1.ne (by have := congrArg Complex.re h; simp at this; linarith)⟩
    have hcont_one : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) := by
      intro r h1 h2 h3 h4
      obtain ⟨hb, ht, hr, hl⟩ := hne_side r h1 h2 h3 h4
      refine ⟨fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (hb x))).continuousWithinAt,
        fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (ht x))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hr y))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hl y))).continuousWithinAt⟩
    have hcont_ms : ∀ N : Multiset ℂ, (∀ r ∈ N, a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d) →
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) := by
      intro N
      induction N using Multiset.induction_on with
      | empty => intro _; simp [continuousOn_const]
      | cons r N' ihN =>
        intro hN
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hN r (Multiset.mem_cons_self r N')
        obtain ⟨c1, c2, c3, c4⟩ := hcont_one r hr1 hr2 hr3 hr4
        obtain ⟨d1, d2, d3, d4⟩ := ihN (fun q hq => hN q (Multiset.mem_cons_of_mem hq))
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact ⟨c1.add d1, c2.add d2, c3.add d3, c4.add d4⟩
    obtain ⟨c1, c2, c3, c4⟩ := hcont_one w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    obtain ⟨d1, d2, d3, d4⟩ := hcont_ms M' hM'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hr : rectInt (fun s => (s - w)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I :=
      ContourCore.rect_integral_inv_sub a b c d w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    rw [rectInt_add c1 c2 c3 c4 d1 d2 d3 d4, ih hM', rectInt_const_mul, hr]
    ring

private lemma hasDerivAt_tendsto_div {f : ℂ → ℂ} {f' z₀ : ℂ} (h : HasDerivAt f f' z₀) :
    Tendsto (fun s : ℂ => (f s - f z₀) * (s - z₀)⁻¹) (nhdsWithin z₀ {z₀}ᶜ) (𝓝 f') := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp h
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, vsub_eq_sub, smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
/-- Exact rectangle residue identity for `-(L'/L)(s) * y^s / s` on `[-1/2, c] × [-T_neg, T_pos]`. -/
lemma perron_rect_residue {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y c T_pos T_neg : ℝ) (hy : 2 ≤ y) (hc : 1 < c) (hTp : 0 < T_pos) (hTn : 0 < T_neg)
    (hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0)
    (hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0) :
    let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ∃ Z : Multiset ℂ,
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
        Z.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        res0 + ((1 / (2 * Real.pi) : ℝ) : ℂ) * I *
          ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) := by
  intro g res0
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL2_ne : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
  have hord_ne_top : ∀ w : ℂ, analyticOrderAt χ.LFunction w ≠ ⊤ := fun w =>
    hL_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ w)
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hL2_ne)]; exact ENat.zero_ne_top)
  -- Rectangle set
  let R_set : Set ℂ := Set.uIcc (-1 / 2 : ℝ) c ×ℂ Set.uIcc (-T_neg) T_pos
  have hR_compact : IsCompact R_set :=
    (isCompact_uIcc.reProdIm isCompact_uIcc)
  have hR_zeros_fin : {z ∈ R_set | χ.LFunction z = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hR_compact (fun _ h => h.1)
    have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, χ.LFunction z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hx; exact hx.mono fun z hz => hz.2
    exact hL2_ne (hL_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x) hfr (Set.mem_univ 2))
  -- Any zero of L in R_set is either 0 or in (0, 1) × (-T_neg, T_pos)
  have hzero_loc : ∀ z ∈ R_set, χ.LFunction z = 0 →
      z = 0 ∨ (0 < z.re ∧ z.re < 1 ∧ -T_neg < z.im ∧ z.im < T_pos) := by
    intro z hz hLz
    have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ c := by
      have := hz.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    have hz_im : -T_neg ≤ z.im ∧ z.im ≤ T_pos := by
      have := hz.2; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hlt1 : z.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLz
      have hgt0 : 0 < z.re := by
        by_contra hle; push Not at hle
        exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim z hle (by linarith) hz0 hLz
      have him_lt : z.im < T_pos := by
        refine lt_of_le_of_ne hz_im.2 fun heq => hno_top z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + (T_pos : ℂ) * I = z := by rw [← heq]; exact Complex.re_add_im z
        rwa [this]
      have him_gt : -T_neg < z.im := by
        refine lt_of_le_of_ne hz_im.1 fun heq => hno_bot z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + ((-T_neg : ℝ) : ℂ) * I = z := by rw [heq]; exact Complex.re_add_im z
        rwa [this]
      exact ⟨hgt0, hlt1, him_gt, him_lt⟩
  let Z_fin : Finset ℂ := hR_zeros_fin.toFinset.filter (fun z => z ≠ 0)
  have hZfin_iff : ∀ ρ : ℂ, ρ ∈ Z_fin ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ
    simp only [Z_fin, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hR, hL0⟩, hne0⟩
      exact ⟨hL0, (hzero_loc ρ hR hL0).resolve_left hne0⟩
    · rintro ⟨hL0, h1, h2, h3, h4⟩
      refine ⟨⟨⟨?_, ?_⟩, hL0⟩, fun h => by rw [h] at h1; simp at h1⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩
  let Z : Multiset ℂ := Z_fin.val.bind (fun ρ => Multiset.replicate (analyticOrderNatAt χ.LFunction ρ) ρ)
  have hZ_count : ∀ ρ : ℂ, Z.count ρ =
      if ρ ∈ Z_fin then analyticOrderNatAt χ.LFunction ρ else 0 := by
    intro ρ
    dsimp only [Z]
    rw [Multiset.count_bind]
    have hmap : (Z_fin.val.map (fun r => (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ)).sum =
        ∑ r ∈ Z_fin, if r = ρ then analyticOrderNatAt χ.LFunction r else 0 := by
      change ∑ r ∈ Z_fin, (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ = _
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Multiset.count_replicate]
    rw [hmap, Finset.sum_ite_eq']
  have hZ_mem : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ hρ
    have hcpos : 0 < Z.count ρ := Multiset.count_pos.mpr hρ
    rw [hZ_count] at hcpos
    split_ifs at hcpos with h
    · exact (hZfin_iff ρ).mp h
    · omega
  have hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ := by
    intro ρ h1 h2 h3 h4
    rw [hZ_count]
    split_ifs with h
    · rfl
    · have hne0 : χ.LFunction ρ ≠ 0 := fun h0 => h ((hZfin_iff ρ).mpr ⟨h0, h1, h2, h3, h4⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne0)]
      simp
  have hZ_cnt_le : ∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ := by
    intro ρ
    rw [hZ_count]
    split_ifs with h
    · rw [analyticOrderNatAt, ENat.natCast_toNat (hord_ne_top ρ)]
    · exact bot_le
  -- Principal parts and pole-subtracted function
  let dbl0 : ℂ := if χ.Odd then 0 else -1
  let P_sum : ℂ → ℂ := fun s =>
    (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum + res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹
  let F₀ : ℂ → ℂ := fun s => g s - P_sum s
  let S_poles : Finset ℂ := insert 0 Z_fin
  have hS_in_open : ∀ w ∈ S_poles, -1 / 2 < w.re ∧ w.re < c ∧ -T_neg < w.im ∧ w.im < T_pos := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp; exact ⟨by norm_num, by linarith, hTn, hTp⟩
    · obtain ⟨_, h1, h2, h3, h4⟩ := (hZfin_iff w).mp hw'
      exact ⟨by linarith, by linarith, h3, h4⟩
  have hL_ne_off : ∀ s ∈ R_set, s ∉ S_poles → χ.LFunction s ≠ 0 ∧ s ≠ 0 := by
    intro s hs hs_not
    have hs0 : s ≠ 0 := fun h => hs_not (h ▸ Finset.mem_insert_self 0 Z_fin)
    refine ⟨fun hL0 => ?_, hs0⟩
    have hloc := (hzero_loc s hs hL0).resolve_left hs0
    exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr ⟨hL0, hloc⟩))
  have hF₀_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ F₀ s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hg_d : DifferentiableAt ℂ g s := by
      dsimp only [g]
      have h1 : DifferentiableAt ℂ (fun w => -(deriv χ.LFunction w / χ.LFunction w)) s :=
        ((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w) s :=
        differentiableAt_id.const_cpow (Or.inl hy0)
      exact (h1.mul h2).div differentiableAt_id hs0
    have hZ_d : DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
      have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
        subst heq
        exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
      revert hneZ
      induction Z using Multiset.induction_on with
      | empty => intro _; exact differentiableAt_const 0
      | cons ρ M' ih =>
        intro hne
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 : DifferentiableAt ℂ (fun w => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹) s :=
          differentiableAt_const _ |>.mul
            ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
        exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
    have hP_d : DifferentiableAt ℂ P_sum s :=
      (hZ_d.add ((differentiableAt_const _).mul (differentiableAt_id.inv hs0))).add
        ((differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hs0)))
    exact hg_d.sub hP_d
  -- Existence of finite limits at every pole w ∈ S_poles
  have hlim_poles : ∀ w ∈ S_poles, ∃ L_w : ℂ, Tendsto F₀ (nhdsWithin w {w}ᶜ) (𝓝 L_w) := by
    intro w hw
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hyp_diff : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := fun s =>
      differentiableAt_id.const_cpow (Or.inl hy0)
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · -- Pole at w = 0
      have hZ_cont : ContinuousAt (fun s => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) 0 := by
        have h0_not : ∀ ρ ∈ Z, (0 : ℂ) ≠ ρ := fun ρ hρ h => by
          have := (hZ_mem ρ hρ).2.1; rw [← h] at this; simp at this
        revert h0_not
        induction Z using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) 0 :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      rcases χ.even_or_odd with he | ho
      · -- Even character: simple zero at 0
        obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
        have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
        let φ : ℂ → ℂ := dslope χ.LFunction 0
        have hφ_diff : Differentiable ℂ φ := by
          have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            hL_diff.differentiableOn
          exact differentiableOn_univ.mp this
        have hφ0 : φ 0 ≠ 0 := by dsimp only [φ]; rwa [dslope_same]
        have hL_fac : ∀ s : ℂ, χ.LFunction s = s * φ s := fun s => by
          have := sub_smul_dslope χ.LFunction 0 s
          rw [sub_zero, hL0_eq, sub_zero, smul_eq_mul] at this
          exact this.symm
        let e1 : ℂ → ℂ := dslope (fun z : ℂ => (y : ℂ) ^ z) 0
        have he1_diff : Differentiable ℂ e1 :=
          differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
            hyp_diff.differentiableOn)
        have he1_0 : e1 0 = (Real.log y : ℂ) := by
          dsimp only [e1]
          rw [dslope_same]
          have hd_y : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) ((y : ℂ) ^ (0 : ℂ) * Complex.log (y : ℂ)) 0 := by
            simpa using (hasDerivAt_id 0).const_cpow (Or.inl hy0)
          rw [hd_y.deriv, Complex.cpow_zero, one_mul, Complex.ofReal_log (by linarith)]
        let q : ℂ → ℂ := fun s => (deriv φ s / φ s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          ((hφ_diff.analyticAt 0).deriv.differentiableAt.div (hφ_diff 0) hφ0).mul (hyp_diff 0)
        have hq0 : q 0 = deriv φ 0 / deriv χ.LFunction 0 := by
          simp [q, φ, dslope_same]
        have hlim1 : Tendsto (fun s : ℂ => -((e1 s - e1 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv e1 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div (he1_diff 0).hasDerivAt).neg
        have hlim2 : Tendsto (fun s : ℂ => -((q s - q 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv q 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div hq_diff.hasDerivAt).neg
        have hlim_all := (hlim1.add hlim2).sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨-deriv e1 0 + -deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        have hφ_ne_ev : ∀ᶠ s in nhds (0 : ℂ), φ s ≠ 0 :=
          (hφ_diff 0).continuousAt.eventually_ne hφ0
        filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, self_mem_nhdsWithin] with s hφs hs0
        have hs0' : s ≠ 0 := hs0
        have hL_der_s : deriv χ.LFunction s = φ s + s * deriv φ s := by
          have hd1 : HasDerivAt (fun w => w * φ w) (1 * φ s + s * deriv φ s) s :=
            (hasDerivAt_id s).mul (hφ_diff s).hasDerivAt
          have : deriv χ.LFunction s = deriv (fun w => w * φ w) s := by
            congr 1; funext w; exact hL_fac w
          rw [this, hd1.deriv, one_mul]
        have hlogd : deriv χ.LFunction s / χ.LFunction s = s⁻¹ + deriv φ s / φ s := by
          rw [hL_der_s, hL_fac s]
          field_simp [hs0', hφs]
        have he1_s : e1 s = ((y : ℂ) ^ s - 1) * s⁻¹ := by
          dsimp only [e1]
          rw [dslope_of_ne _ hs0', slope, vsub_eq_sub, sub_zero, Complex.cpow_zero, smul_eq_mul, mul_comm]
        dsimp only [F₀, P_sum, g, res0, dbl0]
        simp only [hnot_odd, ↓reduceIte]
        rw [hlogd, he1_s, he1_0, hq0]
        dsimp only [q, φ]
        field_simp [hs0', hφs]
        ring
      · -- Odd character: L(0) ≠ 0, simple pole of g at 0
        have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
        let q : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          (((hL_an 0 (Set.mem_univ 0)).deriv.differentiableAt.div (hL_diff 0) hL0).neg).mul (hyp_diff 0)
        have hq0 : q 0 = res0 := by simp [q, res0, ho]
        have hlim1 : Tendsto (fun s : ℂ => (q s - q 0) * s⁻¹) (nhdsWithin 0 {0}ᶜ) (𝓝 (deriv q 0)) := by
          simpa [sub_zero] using hasDerivAt_tendsto_div hq_diff.hasDerivAt
        have hlim_all := hlim1.sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs0
        have hs0' : s ≠ 0 := hs0
        dsimp only [F₀, P_sum, g, dbl0]
        simp only [ho, ↓reduceIte, zero_mul, add_zero]
        rw [← hq0]
        dsimp only [q]
        field_simp [hs0']
        ring
    · -- Pole at w = ρ ∈ Z_fin (so ρ ≠ 0)
      obtain ⟨hLρ, hre0, hre1, him1, him2⟩ := (hZfin_iff w).mp hw'
      have hw0 : w ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
      set m : ℕ := analyticOrderNatAt χ.LFunction w
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an w (Set.mem_univ w)).analyticOrderAt_ne_top.mp (hord_ne_top w)
      let h : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
      have hh_diff : DifferentiableAt ℂ h w := (hyp_diff w).div differentiableAt_id hw0
      -- Split Z into copies of w and everything else
      let Z_other : Multiset ℂ := Z.filter (· ≠ w)
      have hZ_split : ∀ s : ℂ,
          (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum =
          ((m : ℂ) * (-(y : ℂ) ^ w / w) * (s - w)⁻¹) +
          (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum := by
        intro s
        have hpart : Z = Z.filter (· = w) + Z.filter (· ≠ w) := (Multiset.filter_add_not (· = w) Z).symm
        have hfilt_eq : Z.filter (· = w) = Multiset.replicate m w := by
          ext r
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases h : r = w
          · subst h; simp [hZ_cnt_in r hre0 hre1 him1 him2, m]
          · simp [h, Ne.symm h]
        conv_lhs => rw [hpart, hfilt_eq, Multiset.map_add, Multiset.sum_add]
        simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Z_other]
        ring
      have hZother_cont : ContinuousAt (fun s => (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) w := by
        have hw_not : ∀ ρ ∈ Z_other, w ≠ ρ := fun ρ hρ => (Multiset.mem_filter.mp hρ).2.symm
        revert hw_not
        induction Z_other using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) w :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      have h0_terms_cont : ContinuousAt (fun s : ℂ => res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹) w :=
        (continuousAt_const.mul (continuousAt_id.inv₀ hw0)).add
          (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hw0)))
      have hφ_term_cont : ContinuousAt (fun s => -(deriv φ s / φ s) * h s) w :=
        ((hφ_an.deriv.continuousAt.div hφ_an.continuousAt hφ0).neg).mul hh_diff.continuousAt
      have hlim_h : Tendsto (fun s => -((m : ℂ) * ((h s - h w) * (s - w)⁻¹)))
          (nhdsWithin w {w}ᶜ) (𝓝 (-((m : ℂ) * deriv h w))) :=
        ((hasDerivAt_tendsto_div hh_diff.hasDerivAt).const_mul (m : ℂ)).neg
      have hlim_all := (hlim_h.add (hφ_term_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hZother_cont.add h0_terms_cont).tendsto.mono_left nhdsWithin_le_nhds)
      refine ⟨-((m : ℂ) * deriv h w) + -(deriv φ w / φ w) * h w -
        ((Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum +
          (res0 * w⁻¹ + dbl0 * (w ^ 2)⁻¹)), ?_⟩
      refine hlim_all.congr' ?_
      have hφ_ne_ev : ∀ᶠ s in nhds w, φ s ≠ 0 := hφ_an.continuousAt.eventually_ne hφ0
      have hφ_diff_ev : ∀ᶠ s in nhds w, DifferentiableAt ℂ φ s :=
        (hφ_an.eventually_analyticAt).mono fun s hs => hs.differentiableAt
      have hL_eq_ev : ∀ᶠ s in nhds w, χ.LFunction =ᶠ[nhds s] fun z => (z - w) ^ m * φ z := by
        have h1 : ∀ᶠ s in nhds w, χ.LFunction s = (s - w) ^ m * φ s :=
          hφ_eq.mono fun s hs => by simpa [smul_eq_mul] using hs
        exact h1.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, nhdsWithin_le_nhds hφ_diff_ev,
        nhdsWithin_le_nhds hL_eq_ev, nhdsWithin_le_nhds (continuousAt_id.eventually_ne hw0),
        self_mem_nhdsWithin] with s hφs hφd hLeq hs0 hs_ne
      have hsw : s - w ≠ 0 := sub_ne_zero.mpr hs_ne
      have hLs : χ.LFunction s = (s - w) ^ m * φ s := hLeq.self_of_nhds
      have hder_eq : deriv χ.LFunction s =
          ((m : ℂ) * (s - w) ^ (m - 1)) * φ s + (s - w) ^ m * deriv φ s := by
        rw [hLeq.deriv_eq]
        have hd1 : HasDerivAt (fun z : ℂ => (z - w) ^ m) ((m : ℂ) * (s - w) ^ (m - 1)) s := by
          have htmp := (hasDerivAt_pow m (s - w)).comp s ((hasDerivAt_id s).sub_const w)
          simp only [Function.comp_def, id_eq, mul_one] at htmp
          exact htmp
        exact (hd1.mul hφd.hasDerivAt).deriv
      have hlogd : deriv χ.LFunction s / χ.LFunction s = (m : ℂ) * (s - w)⁻¹ + deriv φ s / φ s := by
        rw [hder_eq, hLs]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_sub_one, pow_succ]
          have hpow : (s - w) ^ k ≠ 0 := pow_ne_zero k hsw
          field_simp [hsw, hpow, hφs]
      have hs0' : s ≠ 0 := hs0
      dsimp only [F₀, P_sum, g]
      simp only [Pi.add_apply]
      rw [hZ_split s, hlogd]
      dsimp only [h]
      generalize (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum = Zs
      field_simp [hsw, hw0, hs0']
      ring
  -- Extend F₀ to F on all of ℂ by filling in the removable singularities
  choose limVal hlimVal using hlim_poles
  let F : ℂ → ℂ := fun s => if hs : s ∈ S_poles then limVal s hs else F₀ s
  have hF_eq_off : ∀ s, s ∉ S_poles → F s = F₀ s := fun s hs => dif_neg hs
  have hF_diff_R : DifferentiableOn ℂ F R_set := by
    intro s hs
    by_cases hsP : s ∈ S_poles
    · -- Removable singularity at s ∈ S_poles
      obtain ⟨h1, h2, h3, h4⟩ := hS_in_open s hsP
      let U : Set ℂ := {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} \
        ↑(S_poles.erase s)
      have hU_open : IsOpen U := by
        have hopen1 : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
           (isOpen_lt Complex.continuous_im continuous_const)))
        exact hopen1.sdiff (Finset.finite_toSet _).isClosed
      have hsU : s ∈ U := ⟨⟨h1, h2, h3, h4⟩, by simp⟩
      have hU_nhds : U ∈ nhds s := hU_open.mem_nhds hsU
      have hU_sub_R : U ⊆ R_set := fun z hz => by
        refine ⟨?_, ?_⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.1.le, hz.1.2.1.le⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.2.2.1.le, hz.1.2.2.2.le⟩
      have hU_diff : DifferentiableOn ℂ F (U \ {s}) := by
        intro z ⟨hzU, hzs⟩
        have hz_not : z ∉ S_poles := fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩)
        have hopen_z : U \ {s} ∈ nhds z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hzU, hzs⟩
        have hF_ev : F =ᶠ[nhds z] F₀ := Filter.eventuallyEq_of_mem hopen_z fun w ⟨hwU, hws⟩ =>
          hF_eq_off w (fun h => hwU.2 (Finset.mem_erase.mpr ⟨hws, h⟩))
        exact ((hF₀_diff_off z (hU_sub_R hzU) hz_not).congr_of_eventuallyEq hF_ev).differentiableWithinAt
      have hF_cont : ContinuousAt F s := by
        rw [ContinuousAt, show F s = limVal s hsP from dif_pos hsP]
        have hF_ev : ∀ᶠ z in nhdsWithin s {s}ᶜ, F z = F₀ z := by
          filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with z hzU hzs
          exact hF_eq_off z (fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩))
        have ht1 : Tendsto F (nhdsWithin s {s}ᶜ) (𝓝 (limVal s hsP)) :=
          (hlimVal s hsP).congr' (hF_ev.mono fun _ h => h.symm)
        have ht2 : Tendsto F (nhdsWithin s {s}) (𝓝 (limVal s hsP)) := by
          rw [nhdsWithin_singleton, tendsto_pure_left]
          intro t ht; exact mem_of_mem_nhds (by rwa [show F s = limVal s hsP from dif_pos hsP])
        simpa [nhdsWithin_union, Set.compl_union_self, nhdsWithin_univ] using ht1.sup ht2
      have hdiff_U : DifferentiableOn ℂ F U :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds).mp ⟨hU_diff, hF_cont⟩
      exact (hdiff_U.differentiableAt hU_nhds).differentiableWithinAt
    · -- Regular point s ∈ R_set \ S_poles
      have hopen : (↑S_poles : Set ℂ)ᶜ ∈ nhds s :=
        (Finset.finite_toSet S_poles).isClosed.isOpen_compl.mem_nhds hsP
      have hF_ev : F =ᶠ[nhds s] F₀ := Filter.eventuallyEq_of_mem hopen fun z hz => hF_eq_off z hz
      exact ((hF₀_diff_off s hs hsP).congr_of_eventuallyEq hF_ev).differentiableWithinAt
  -- Apply Cauchy's theorem on the rectangle [-1/2, c] × [-T_neg, T_pos]
  have hcauchy : rectInt F (-1 / 2) c (-T_neg) T_pos = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (((-1 / 2 : ℝ) : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ((c : ℂ) + (T_pos : ℂ) * I)
      (by simpa [R_set] using hF_diff_R)
    simpa [rectInt, smul_eq_mul] using h
  -- On ∂R, F agrees with F₀ = g - P_sum
  have hside_not_S :
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∉ S_poles) ∧
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + (T_pos : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, ((c : ℂ) + (t : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∉ S_poles) := by
    refine ⟨fun x _ h => (hS_in_open _ h).2.2.1.ne (by simp),
      fun x _ h => (hS_in_open _ h).2.2.2.ne' (by simp),
      fun t _ h => (hS_in_open _ h).2.1.ne' (by simp),
      fun t _ h => (hS_in_open _ h).1.ne (by simp)⟩
  have hF_rect : rectInt F₀ (-1 / 2) c (-T_neg) T_pos = 0 := by
    rw [← hcauchy]
    exact rectInt_congr
      (fun x hx => (hF_eq_off _ (hside_not_S.1 x hx)).symm)
      (fun x hx => (hF_eq_off _ (hside_not_S.2.1 x hx)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.1 t ht)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.2 t ht)).symm)
  -- Continuity of g and P_sum on all 4 sides
  have hside_cont : ∀ (hfn : ℂ → ℂ), (∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ hfn s) →
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + (T_pos : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun t : ℝ => hfn ((c : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) ∧
      ContinuousOn (fun t : ℝ => hfn (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) := by
    intro hfn hd_off
    have hbot_c : Continuous (fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) := by fun_prop
    have htop_c : Continuous (fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) := by fun_prop
    have hright_c : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
    have hleft_c : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    refine ⟨fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.1 x hx)).continuousAt hbot_c.continuousAt).continuousWithinAt,
      fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.2.1 x hx)).continuousAt htop_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.1 t ht)).continuousAt hright_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.2 t ht)).continuousAt hleft_c.continuousAt).continuousWithinAt⟩
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hg_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ g s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    exact ((((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg).mul
      (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
  have hZ_diff_off : ∀ s ∈ R_set, s ∉ S_poles →
      DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
    intro s _ hs_not
    have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
      subst heq; exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
    revert hneZ
    induction Z using Multiset.induction_on with
    | empty => intro _; exact differentiableAt_const 0
    | cons ρ M' ih =>
      intro hne
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (differentiableAt_const _ |>.mul
        ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))).add
        (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
  have h01_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => res0 * w⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul (differentiableAt_id.inv (hL_ne_off s hs hs_not).2)
  have h02_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => dbl0 * (w ^ 2)⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 (hL_ne_off s hs hs_not).2))
  have hP_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ P_sum s :=
    fun s hs hs_not => ((hZ_diff_off s hs hs_not).add (h01_diff_off s hs hs_not)).add (h02_diff_off s hs hs_not)
  obtain ⟨g1, g2, g3, g4⟩ := hside_cont g hg_diff_off
  obtain ⟨p1, p2, p3, p4⟩ := hside_cont P_sum hP_diff_off
  obtain ⟨z1, z2, z3, z4⟩ := hside_cont _ hZ_diff_off
  obtain ⟨o1, o2, o3, o4⟩ := hside_cont _ h01_diff_off
  obtain ⟨q1, q2, q3, q4⟩ := hside_cont _ h02_diff_off
  have hrect_g : rectInt g (-1 / 2) c (-T_neg) T_pos = rectInt P_sum (-1 / 2) c (-T_neg) T_pos := by
    have hsub := rectInt_sub g1 g2 g3 g4 p1 p2 p3 p4
    exact sub_eq_zero.mp (hsub.symm.trans hF_rect)
  have hrect_P : rectInt P_sum (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) := by
    dsimp only [P_sum]
    have hsq0 : rectInt (fun s : ℂ => (s ^ 2)⁻¹) (-1 / 2) c (-T_neg) T_pos = 0 :=
      ContourCore.rect_integral_inv_sq (-1 / 2) c (-T_neg) T_pos (by norm_num) (by linarith) (by linarith) hTp
    rw [rectInt_add (z1.add o1) (z2.add o2) (z3.add o3) (z4.add o4) q1 q2 q3 q4,
      rectInt_add z1 z2 z3 z4 o1 o2 o3 o4,
      rectInt_multiset_sum Z (fun ρ => -(y : ℂ) ^ ρ / ρ) (-1 / 2) c (-T_neg) T_pos
        (fun ρ hρ => by obtain ⟨_, h1, h2, h3, h4⟩ := hZ_mem ρ hρ; exact ⟨by linarith, by linarith, h3, h4⟩),
      rectInt_const_mul res0 (fun s => s⁻¹),
      rectInt_const_mul dbl0 (fun s => (s ^ 2)⁻¹), hsq0]
    have hinv0 : rectInt (fun s : ℂ => s⁻¹) (-1 / 2) c (-T_neg) T_pos = 2 * (Real.pi : ℂ) * I := by
      simpa [rectInt] using ContourCore.rect_integral_inv_sub (-1 / 2) c (-T_neg) T_pos 0
        (by simp; norm_num) (by simp; linarith) (by simp; exact hTn) (by simp; exact hTp)
    rw [hinv0, mul_zero, add_zero]
    have hneg_sum : (Z.map (fun ρ => -(y : ℂ) ^ ρ / ρ)).sum = -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum := by
      have : (fun ρ : ℂ => -(y : ℂ) ^ ρ / ρ) = fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ) := by
        funext ρ; ring
      rw [this, show Z.map (fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ)) = (Z.map (fun ρ : ℂ => (y : ℂ) ^ ρ / ρ)).map Neg.neg by
        rw [Multiset.map_map]; rfl, Multiset.sum_map_neg]
      simp
    rw [hneg_sum]
    ring
  -- Rearrange rectInt g = 2πi * (-sum + res0) into the target identity
  refine ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, ?_⟩
  have heq : rectInt g (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) :=
    hrect_g.trans hrect_P
  dsimp only [rectInt] at heq
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Multiply heq by (2 * π * I)⁻¹
  have hdiv := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ * z) heq
  simp only [inv_mul_cancel_left₀ h2piI] at hdiv
  have hfactor : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    push_cast; rw [one_div]
  rw [hfactor]
  -- Algebraic rearrangement: (2πi)⁻¹ * ((H_b - H_t) + I * J - I * V) = -S + res0
  -- implies (2π)⁻¹ * J + S - (2π)⁻¹ * V = res0 + (2π)⁻¹ * I * (H_b - H_t)
  have hIinv : (2 * (Real.pi : ℂ) * I)⁻¹ = -(2 * (Real.pi : ℂ))⁻¹ * I := by
    field_simp [hpiC, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hIinv] at hdiv
  have hdiv2 : -((2 * (Real.pi : ℂ))⁻¹ * I) *
      ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
       (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0 := by
    have hcalc : -(2 * (Real.pi : ℂ))⁻¹ * I *
        ((((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          I * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I))) -
         I * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) =
        -((2 * (Real.pi : ℂ))⁻¹ * I) *
          ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      have hII : I * I = -1 := Complex.I_mul_I
      linear_combination (-(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) * hII
    rw [← hcalc]
    exact hdiv
  linear_combination hdiv2

end RectResidue

namespace Assembly

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Distance bound: for `σ ∈ [-1/2, 5/2]` and `|t - t₀| ≤ 1/2`, `‖(σ + t*I) - (2 + t₀*I)‖ ≤ 13/5`. -/
private lemma mem_cb_13_5 {σ t t₀ : ℝ} (hσ1 : -1 / 2 ≤ σ) (hσ2 : σ ≤ 5 / 2)
    (ht : |t - t₀| ≤ 1 / 2) :
    ((σ : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) := by
  rw [LandauDecomp.mem_cb]
  have hsub : ((σ : ℂ) + (t : ℂ) * I) - ((2 : ℂ) + (t₀ : ℂ) * I) =
      ((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by push_cast; ring
  rw [hsub]
  have hnsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 = (σ - 2) ^ 2 + (t - t₀) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h1 : (σ - 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    have : |σ - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (σ - 2)]
  have h2 : (t - t₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (t - t₀)]
    nlinarith [abs_nonneg (t - t₀)]
  have hsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 ≤ (13 / 5 : ℝ) ^ 2 := by
    rw [hnsq]; nlinarith
  nlinarith [norm_nonneg (((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I)]

/-- Norm of `y ^ s` for `y > 0`. -/
private lemma norm_cpow_y {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = y ^ s.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos hy s

/-- Bound on `res0` at `s = 0` using `landau_decomp_LFunction` at `t₀ = 0`. -/
private lemma norm_res0_le {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y : ℝ) (hy : 2 ≤ y) (C_L : ℝ) (hC_L : 0 < C_L)
    (L : List ℂ) (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (closedBall (2 : ℂ) (39 / 10)))
    (hfac : ∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z)
    (hL_mem : ∀ ρ ∈ L, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0)
    (hL_cnt : ∀ ρ : ℂ, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ)
    (hL_len : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (hg_ne : ∀ z ∈ closedBall (2 : ℂ) (13 / 4), g z ≠ 0)
    (hg_bd : ∀ z ∈ closedBall (2 : ℂ) (13 / 5),
      ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (Z : Multiset ℂ)
    (hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im| < 1 →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ) :
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ‖res0‖ ≤ Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) +
      ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
  intro res0
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have h0_cb : (0 : ℂ) ∈ closedBall (2 : ℂ) (13 / 5) := by
    rw [LandauDecomp.mem_cb]; norm_num
  have hg_at0 : DifferentiableAt ℂ g 0 :=
    (hg_diff.mono ball_subset_closedBall).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) h0_cb))
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 (closedBall_subset_closedBall (by norm_num) h0_cb)
  have hg0_bd : ‖deriv g 0 / g 0‖ ≤ C_L * Real.log ((d : ℝ) * 2) := by
    simpa using hg_bd 0 h0_cb
  have hL_len' : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * 2) := by simpa using hL_len
  -- Helper: bound sum of ‖(0 - ρ)⁻¹‖ over any sublist L' of L with 0 ∉ L'
  have hsum_L' : ∀ L' : List ℂ, (∀ ρ ∈ L', ρ ≠ 0) → (∀ ρ : ℂ, L'.count ρ ≤ L.count ρ) →
      (L'.length : ℝ) ≤ (L.length : ℝ) →
      ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
        (L.length : ℝ) + ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
    intro L' h0_not hcnt_le hlen_le
    -- Split L' into S_low = {ρ ∈ L' | 0 < ρ.re < 1 ∧ |ρ.im| < 1} and the rest
    let pLow : ℂ → Bool := fun ρ => decide (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1)
    have hnorm_sum : ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
        (L'.map (fun ρ => 1 / ‖ρ‖)).sum := by
      have h1 : ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
          (L'.map (fun ρ => ‖((0 : ℂ) - ρ)⁻¹‖)).sum := by
        clear h0_not hcnt_le hlen_le
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      have h2 : L'.map (fun ρ => ‖((0 : ℂ) - ρ)⁻¹‖) = L'.map (fun ρ => 1 / ‖ρ‖) := by
        refine List.map_congr_left fun ρ _ => ?_
        simp [one_div]
      rwa [h2] at h1
    refine hnorm_sum.trans ?_
    -- Split sum over L' into pLow = true and pLow = false
    have hsplit : (L'.map (fun ρ => 1 / ‖ρ‖)).sum =
        ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum +
        ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum := by
      clear h0_not hcnt_le hlen_le hnorm_sum
      induction L' with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hpr : pLow r
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.sum_cons]
          linarith [ih]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.sum_cons]
          linarith [ih]
    rw [hsplit]
    -- Part 1: pLow = false => ‖ρ‖ ≥ 1 => 1 / ‖ρ‖ ≤ 1
    have hpart2 : ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤ (L.length : ℝ) := by
      have hle_len : ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤
          ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) := by
        have hterm : ∀ ρ ∈ L'.filter (fun ρ => !pLow ρ), 1 / ‖ρ‖ ≤ 1 := by
          intro ρ hρ
          rw [List.mem_filter] at hρ
          have hρL : ρ ∈ L := by
            have hc := List.count_pos_iff.mpr hρ.1
            exact List.count_pos_iff.mp (lt_of_lt_of_le hc (hcnt_le ρ))
          have hρne0 : ρ ≠ 0 := h0_not ρ hρ.1
          obtain ⟨hdist, hLρ⟩ := hL_mem ρ hρL
          have hre_lt1 : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLρ
          have hnot_low : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) := by
            intro h
            have htrue : pLow ρ = true := by simp [pLow, h]
            have h2 := hρ.2
            simp [htrue] at h2
          have hnorm1 : 1 ≤ ‖ρ‖ := by
            by_cases hre0 : 0 < ρ.re
            · have him1 : 1 ≤ |ρ.im| := by
                by_contra hlt; push Not at hlt
                exact hnot_low ⟨hre0, hre_lt1, hlt⟩
              exact him1.trans (Complex.abs_im_le_norm ρ)
            · push Not at hre0
              have hre_le : ρ.re ≤ -1 := by
                by_contra hgt; push Not at hgt
                exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt hρne0 hLρ
              have : 1 ≤ |ρ.re| := by rw [abs_of_nonpos (by linarith)]; linarith
              exact this.trans (Complex.abs_re_le_norm ρ)
          rw [div_le_one (by linarith)]
          exact hnorm1
        clear h0_not hcnt_le hlen_le hnorm_sum hsplit
        generalize L'.filter (fun ρ => !pLow ρ) = M at hterm ⊢
        induction M with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hterm r List.mem_cons_self, ih fun q hq => hterm q (List.mem_cons_of_mem r hq)]
      have hlen2 : ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) ≤ (L'.length : ℝ) := by
        exact_mod_cast List.length_filter_le _ _
      linarith
    -- Part 2: pLow = true => submultiset of Z.filter (|ρ.im| < 1)
    have hpart1 : ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤
        ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
      have hsub : (↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ) ≤ Z.filter (fun ρ => |ρ.im| < 1) := by
        rw [Multiset.le_iff_count]
        intro ρ
        rw [Multiset.coe_count, Multiset.count_filter]
        by_cases hlow : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1
        · simp only [hlow.2.2, ↓reduceIte]
          have hρ_dist : ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 := by
            have hsub2 : ρ - (2 : ℂ) = ((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
              apply Complex.ext <;> simp
            rw [hsub2]
            have hnsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 = (ρ.re - 2) ^ 2 + ρ.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
            have h2 : ρ.im ^ 2 ≤ 1 := by
              rw [← sq_abs ρ.im]; nlinarith [abs_nonneg ρ.im, hlow.2.2]
            have hsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
              rw [hnsq]; linarith
            nlinarith [norm_nonneg (((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I)]
          have hc1 : (L'.filter (fun r => pLow r)).count ρ ≤ L'.count ρ :=
            List.Sublist.count_le ρ List.filter_sublist
          calc (L'.filter (fun r => pLow r)).count ρ ≤ L'.count ρ := hc1
            _ ≤ L.count ρ := hcnt_le ρ
            _ = analyticOrderNatAt χ.LFunction ρ := hL_cnt ρ hρ_dist
            _ = Z.count ρ := (hZ_cnt_in ρ hlow.1 hlow.2.1 hlow.2.2).symm
        · have hfalse : pLow ρ = false := decide_eq_false hlow
          have hnotmem : ρ ∉ L'.filter (fun r => pLow r) := by simp [List.mem_filter, hfalse]
          rw [List.count_eq_zero.mpr hnotmem]
          exact Nat.zero_le _
      have hmap_le : ((↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ).map (fun ρ => 1 / ‖ρ‖)) ≤
          ((Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖)) :=
        Multiset.map_le_map hsub
      obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hmap_le
      have hD_nonneg : 0 ≤ D.sum := by
        refine Multiset.sum_nonneg fun x hx => ?_
        have hx2 : x ∈ (Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖) := by
          rw [hD]; exact Multiset.mem_add.mpr (Or.inr hx)
        obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx2
        positivity
      have hsum_le : (((↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ).map (fun ρ => 1 / ‖ρ‖)).sum) ≤
          ((Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖)).sum := by
        rw [hD, Multiset.sum_add]; linarith
      simpa using hsum_le
    linarith
  -- Split on Odd vs Even character
  rcases χ.even_or_odd with he | ho
  · -- Even character: L(0) = 0, simple zero
    obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
    have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
    have hord0 : analyticOrderNatAt χ.LFunction 0 = 1 := by
      have hds_diff : Differentiable ℂ (dslope χ.LFunction 0) :=
        differentiableOn_univ.mp <|
          (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
      have hfun : χ.LFunction = (fun z : ℂ => z - 0) * dslope χ.LFunction 0 := by
        funext z
        by_cases hz : z = 0
        · subst hz; simp [hL0_eq]
        · simp only [Pi.mul_apply, dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, smul_eq_mul]
          field_simp [hz]
      have h1 : analyticOrderAt χ.LFunction 0 = 1 := by
        have hmul := analyticOrderAt_mul (f := fun z : ℂ => z - 0) (g := dslope χ.LFunction 0)
          (analyticAt_id.sub analyticAt_const) (hds_diff.analyticAt 0)
        have ha : analyticOrderAt (fun z : ℂ => z - 0) 0 = 1 := by
          generalize (0 : ℂ) = c
          simp
        have hb : analyticOrderAt (dslope χ.LFunction 0) 0 = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr (by rw [dslope_same]; exact hL0_der))
        rw [hfun, hmul, ha, hb, add_zero]
      simp [analyticOrderNatAt, h1]
    have hcnt0 : L.count 0 = 1 := by
      rw [hL_cnt 0 (by norm_num), hord0]
    have h0_mem : (0 : ℂ) ∈ L := List.count_pos_iff.mp (by omega)
    let L' : List ℂ := L.erase 0
    have h0_not_L' : ∀ ρ ∈ L', ρ ≠ 0 := by
      intro ρ hρ h0
      subst h0
      have hc : L'.count 0 = L.count 0 - 1 := List.count_erase_self
      have hc0 : L'.count 0 = 0 := by omega
      exact (List.count_eq_zero.mp hc0) hρ
    have hperm : L.Perm (0 :: L') := List.perm_cons_erase h0_mem
    have hdslope_eq : dslope χ.LFunction 0 = fun z => (L'.map (fun ρ => z - ρ)).prod * g z := by
      funext z
      by_cases hz : z = 0
      · subst hz
        -- Both sides are continuous at 0 and equal for z ≠ 0
        have hcont1 : ContinuousAt (dslope χ.LFunction 0) 0 := by
          have hd := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
          exact (differentiableOn_univ.mp hd 0).continuousAt
        have hcont2 : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod * g w) 0 := by
          have hp : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod) 0 := by
            clear h0_not_L' hperm
            induction L' with
            | nil => simp; exact continuousAt_const
            | cons r t ih =>
              simp only [List.map_cons, List.prod_cons]
              exact (continuousAt_id.sub continuousAt_const).mul ih
          exact hp.mul hg_at0.continuousAt
        have heq_ne : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ,
            dslope χ.LFunction 0 w = (L'.map (fun ρ => w - ρ)).prod * g w := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw0 : w ≠ 0 := hw
          rw [dslope_of_ne _ hw0, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
          rw [hfac w, (hperm.map (fun ρ => w - ρ)).prod_eq]
          simp only [List.map_cons, List.prod_cons, sub_zero]
          field_simp [hw0]
        have ht1 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ) (𝓝 (dslope χ.LFunction 0 0)) :=
          hcont1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ)
            (𝓝 ((L'.map (fun ρ => (0 : ℂ) - ρ)).prod * g 0)) :=
          (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_ne.mono fun _ h => h.symm)
        have : Filter.NeBot (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          rw [nhdsWithin_neBot]
          intro U hU
          obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
          exact ⟨((r / 2 : ℝ) : ℂ), hsub (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]; linarith), Complex.ofReal_ne_zero.mpr (by linarith)⟩
        exact tendsto_nhds_unique ht1 ht2
      · rw [dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
        rw [hfac z, (hperm.map (fun ρ => z - ρ)).prod_eq]
        simp only [List.map_cons, List.prod_cons, sub_zero]
        field_simp [hz]
    have hlogd0 : deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0 =
        deriv g 0 / g 0 + (L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hd0 : deriv χ.LFunction 0 = dslope χ.LFunction 0 0 := (dslope_same _ _).symm
      rw [hd0, hdslope_eq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L' ρ hρ).symm)
    have hres_eq : res0 = -((Real.log y : ℂ) + deriv g 0 / g 0 + (L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum) := by
      dsimp only [res0]
      simp only [hnot_odd, ↓reduceIte, hlogd0]
      ring
    rw [hres_eq, norm_neg]
    have h1 := norm_add_le ((Real.log y : ℂ) + deriv g 0 / g 0) ((L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum)
    have h2 := norm_add_le (Real.log y : ℂ) (deriv g 0 / g 0)
    have hlogy : ‖(Real.log y : ℂ)‖ = Real.log y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have hcnt_le : ∀ ρ : ℂ, L'.count ρ ≤ L.count ρ := fun ρ => by
      have h := hperm.count_eq (a := ρ)
      rw [List.count_cons] at h
      omega
    have hlen_le : (L'.length : ℝ) ≤ (L.length : ℝ) := by
      exact_mod_cast List.length_erase_le
    have hsum_bd := hsum_L' L' h0_not_L' hcnt_le hlen_le
    linarith
  · -- Odd character: L(0) ≠ 0
    have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
    have h0_not_L : ∀ ρ ∈ L, ρ ≠ 0 := fun ρ hρ h0 => hL0 (h0 ▸ (hL_mem ρ hρ).2)
    have hlogd0 : deriv χ.LFunction 0 / χ.LFunction 0 =
        deriv g 0 / g 0 + (L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hfeq : χ.LFunction = fun w => (L.map (fun ρ => w - ρ)).prod * g w := funext hfac
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L ρ hρ).symm)
    have hres_eq : res0 = -(deriv g 0 / g 0 + (L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum) := by
      dsimp only [res0]; simp only [ho, ↓reduceIte, hlogd0]
    rw [hres_eq, norm_neg]
    have h1 := norm_add_le (deriv g 0 / g 0) ((L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum)
    have hsum_bd := hsum_L' L h0_not_L (fun _ => le_rfl) le_rfl
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    linarith

set_option maxHeartbeats 1200000 in
/-- Master contour-shift theorem valid for every primitive character `χ` mod `d > 2`. -/
theorem contour_shift_all_primitive :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
          ∃ Z : Multiset ℂ,
            (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
            (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
            ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
              (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
              (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
              A * (y * (Real.log ((d : ℝ) * y)) ^ 2 / T +
                y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) +
              ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
  obtain ⟨C_L, hC_L_pos, hDecomp⟩ := LandauDecomp.landau_decomp_LFunction
  -- Pick a clean explicit constant A
  set A : ℝ := 100 * (1 + C_L + C_L ^ 2) * (Real.exp 1 + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, ?_⟩
  intro d hNZ hd χ hprim y hy T hT2 hTy
  have hy_pos : 0 < y := by linarith
  have hT_pos : 0 < T := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_ge : (2 / 3 : ℝ) < Real.log y := by
    have h1 : Real.exp (2 / 3 : ℝ) < 2 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hcube : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      have hlt8 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
        rw [hcube]
        nlinarith [Real.exp_pos 1]
      by_contra hge; push Not at hge
      have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have := Real.log_lt_log (Real.exp_pos _) (h1.trans_le hy)
    rwa [Real.log_exp] at this
  set c : ℝ := 1 + 1 / Real.log y with hc_def
  have hc_gt1 : 1 < c := by rw [hc_def]; linarith [div_pos one_pos hlogy_pos]
  have hc_le : c ≤ 5 / 2 := by
    rw [hc_def]
    have : 1 / Real.log y ≤ 3 / 2 := by rw [div_le_iff₀ hlogy_pos]; linarith
    linarith
  have hdy_ge6 : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  set Λ : ℝ := Real.log ((d : ℝ) * y) with hΛ_def
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := by
    have h1 : Real.exp 1 ≤ (d : ℝ) * y := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hΛ_pos : 0 < Λ := by linarith
  have hlogy_le_Λ : Real.log y ≤ Λ :=
    Real.log_le_log hy_pos (by nlinarith)
  have hlog2d_le_Λ : Real.log ((d : ℝ) * 2) ≤ Λ :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogT_le_2Λ : Real.log ((d : ℝ) * (|T - 1 / 2| + 2)) ≤ 2 * Λ := by
    have h1 : |T - 1 / 2| + 2 ≤ 2 * y := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : (d : ℝ) * (|T - 1 / 2| + 2) ≤ ((d : ℝ) * y) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlognegT_le_2Λ : Real.log ((d : ℝ) * (|-(T - 1 / 2)| + 2)) ≤ 2 * Λ := by
    rw [abs_neg]; exact hlogT_le_2Λ
  -- Apply Landau decomposition at t₀ = 0, t₀ = T - 1/2, t₀ = -(T - 1/2)
  obtain ⟨L0, g0, hg0_d, hfac0, hL0_m, hL0_c, hL0_len, hg0_ne, hg0_bd⟩ := hDecomp d hd χ hprim 0
  obtain ⟨Lp, gp, hgp_d, hfacp, hLp_m, hLp_c, hLp_len, hgp_ne, hgp_bd⟩ := hDecomp d hd χ hprim (T - 1 / 2)
  obtain ⟨Lm, gm, hgm_d, hfacm, hLm_m, hLm_c, hLm_len, hgm_ne, hgm_bd⟩ := hDecomp d hd χ hprim (-(T - 1 / 2))
  -- Choose T_pos ∈ (T - 1, T) avoiding Lp.map Complex.im, and T_neg ∈ (T - 1, T) avoiding -(Lm.map Complex.im)
  let Sp : Finset ℝ := (Lp.map Complex.im).toFinset
  let Sm : Finset ℝ := (Lm.map (fun ρ => -ρ.im)).toFinset
  obtain ⟨T_pos, hTp_gt, hTp_lt, hTp_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sp
  obtain ⟨T_neg, hTn_gt, hTn_lt, hTn_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sm
  have hTp_ge1 : 1 ≤ T_pos := by linarith
  have hTn_ge1 : 1 ≤ T_neg := by linarith
  have hTp_half : T / 2 ≤ T_pos := by linarith
  have hTn_half : T / 2 ≤ T_neg := by linarith
  have hSp_card : (Sp.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sp.card ≤ Lp.length := by
      calc Sp.card ≤ (Lp.map Complex.im).length := List.toFinset_card_le _
        _ = Lp.length := List.length_map _
    have h2 : (Sp.card : ℝ) ≤ (Lp.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLp_len, hlogT_le_2Λ]
  have hSm_card : (Sm.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sm.card ≤ Lm.length := by
      calc Sm.card ≤ (Lm.map (fun ρ => -ρ.im)).length := List.toFinset_card_le _
        _ = Lm.length := List.length_map _
    have h2 : (Sm.card : ℝ) ≤ (Lm.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLm_len, hlognegT_le_2Λ]
  have hLp_len_bd : (Lp.length : ℝ) ≤ 2 * C_L * Λ :=
    hLp_len.trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hLm_len_bd : (Lm.length : ℝ) ≤ 2 * C_L * Λ :=
    hLm_len.trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgp_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gp z / gp z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgp_bd z hz).trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgm_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gm z / gm z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgm_bd z hz).trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  -- Helper: bound ‖deriv L s / L s‖ on top/bottom horizontal segments and vertical tails
  have htop_sep : ∀ ρ ∈ Lp, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |T_pos - ρ.im| := by
    intro ρ hρ
    have hm : ρ.im ∈ Sp := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTp_sep ρ.im hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have hp1 : (0 : ℝ) < 2 * ((Sp.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sp.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  have hbot_sep : ∀ ρ ∈ Lm, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |(-T_neg) - ρ.im| := by
    intro ρ hρ
    have hm : -ρ.im ∈ Sm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTn_sep (-ρ.im) hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have habs : |(-T_neg) - ρ.im| = |T_neg - (-ρ.im)| := by
      rw [← abs_neg]; congr 1; ring
    rw [habs]
    have hp1 : (0 : ℝ) < 2 * ((Sm.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sm.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  -- No zeros on top and bottom segments
  have hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacp]
    refine mul_ne_zero ?_ (hgp_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : T_pos - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := htop_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  have hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacm]
    refine mul_ne_zero ?_ (hgm_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : (-T_neg) - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := hbot_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  -- Apply the rectangle residue identity!
  let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
  let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
    else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
  obtain ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, hrect⟩ :=
    RectResidue.perron_rect_residue hd χ hprim y c T_pos T_neg hy hc_gt1
      (by linarith) (by linarith) hno_top hno_bot
  -- Z satisfies all target properties
  refine ⟨Z, ?_, hZ_cnt_le, ?_⟩
  · intro ρ hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hZ_mem ρ hρ
    exact ⟨h1, h2, h3, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- Express the [-T, T] integrals via [-T_neg, T_pos] + top tail [T_pos, T] + bottom tail [-T, -T_neg]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hg_cont_line : ∀ σ : ℝ, (∀ t : ℝ, χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧ (σ : ℂ) + (t : ℂ) * I ≠ 0) →
      Continuous (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hne
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨hL, hs0⟩ := hne t
    have hdiff : DifferentiableAt ℂ g ((σ : ℂ) + (t : ℂ) * I) :=
      ((((hL_an _ (Set.mem_univ _)).deriv.differentiableAt.div (hL_diff _) hL).neg).mul
        (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) (g := g)
      hdiff.continuousAt hline.continuousAt
  have hg_cont_c : Continuous (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line c fun t =>
      ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith),
       fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
  have hg_cont_mhalf : Continuous (fun t : ℝ => g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line (-1 / 2) fun t =>
      ⟨ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim _ (by simp; norm_num) (by simp; norm_num)
        (fun h => by have := congrArg Complex.re h; simp at this),
       fun h => by have := congrArg Complex.re h; simp at this⟩
  have hsplit_int : ∀ f : ℝ → ℂ, Continuous f →
      ∫ t in (-T)..T, f t =
        (∫ t in (-T)..(-T_neg), f t) + (∫ t in (-T_neg)..T_pos, f t) + (∫ t in T_pos..T, f t) := by
    intro f hf
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) (-T_neg))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T_neg) T_pos)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) T_pos)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) T_pos T)
    rw [← h2, ← h1]
  -- Algebraic decomposition of the target LHS
  set k : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hk_norm : ‖k‖ ≤ 1 := by
    dsimp only [k]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hLHS_eq :
      (k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
        (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
      k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
      k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [hsplit_int _ hg_cont_c, hsplit_int _ hg_cont_mhalf]
    linear_combination hrect
  -- Change the goal's LHS to match hLHS_eq
  change ‖(k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
    (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ _
  rw [hLHS_eq]
  -- Now bound each of the 6 pieces!
  -- Piece 1: ‖res0‖
  have hres0_bd : ‖res0‖ ≤ Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) +
      ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum :=
    norm_res0_le hd χ hprim y hy C_L hC_L_pos L0 g0 (by simpa using hg0_d) hfac0
      (by simpa using hL0_m) (by simpa using hL0_c) (by simpa using hL0_len)
      (by simpa using hg0_ne) (by simpa using hg0_bd) Z
      (fun ρ h1 h2 h3 => hZ_cnt_in ρ h1 h2 (by linarith [(abs_lt.mp h3).1]) (by linarith [(abs_lt.mp h3).2]))
  -- Helper for pointwise ‖deriv L / L‖ via (Lp, gp) or (Lm, gm)
  have hlogd_bound_gen : ∀ (t₀ : ℝ) (L' : List ℂ) (g' : ℂ → ℂ) (z : ℂ) (δ : ℝ),
      0 < δ →
      z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) →
      DifferentiableOn ℂ g' (closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (39 / 10)) →
      (∀ w : ℂ, χ.LFunction w = (L'.map (fun ρ => w - ρ)).prod * g' w) →
      (∀ w ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 4), g' w ≠ 0) →
      ‖deriv g' z / g' z‖ ≤ 2 * C_L * Λ →
      (L'.length : ℝ) ≤ 2 * C_L * Λ →
      (∀ ρ ∈ L', δ ≤ ‖z - ρ‖) →
      ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2 * C_L * Λ + (2 * C_L * Λ) / δ := by
    intro t₀ L' g' z δ hδ hz_cb hg'_d hfac' hg'_ne hg'_bd hL'_len hsep
    have hg'_at : DifferentiableAt ℂ g' z :=
      (hg'_d.mono ball_subset_closedBall).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz_cb))
    have hne : ∀ ρ ∈ L', z ≠ ρ := fun ρ hρ h => by
      have := hsep ρ hρ; rw [h, sub_self, norm_zero] at this; linarith
    have hfeq : χ.LFunction = fun w => (L'.map (fun ρ => w - ρ)).prod * g' w := funext hfac'
    have hld : deriv χ.LFunction z / χ.LFunction z =
        deriv g' z / g' z + (L'.map (fun ρ => (z - ρ)⁻¹)).sum := by
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g' z hg'_at
        (hg'_ne z (closedBall_subset_closedBall (by norm_num) hz_cb)) hne
    rw [hld]
    have hsum_bd : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.length : ℝ) / δ := by
      have h1 : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum := by
        clear hsep hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      have h2 : (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum ≤ (L'.length : ℝ) * (1 / δ) := by
        clear h1 hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hr : ‖(z - r)⁻¹‖ ≤ 1 / δ := by
            rw [norm_inv, one_div]; exact inv_anti₀ hδ (hsep r List.mem_cons_self)
          have ht := ih (fun q hq => hsep q (List.mem_cons_of_mem r hq))
          linarith
      linarith [show (L'.length : ℝ) * (1 / δ) = (L'.length : ℝ) / δ by ring]
    have hdiv_le : (L'.length : ℝ) / δ ≤ (2 * C_L * Λ) / δ :=
      div_le_div_of_nonneg_right hL'_len hδ.le
    exact (norm_add_le _ _).trans (add_le_add hg'_bd (hsum_bd.trans hdiv_le))
  -- Bounds on g(s) on horizontal segments: |y^s| ≤ e * y, |s| ≥ T/2
  have hy_c : y ^ c = Real.exp 1 * y := by
    rw [hc_def, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne', mul_comm]
  have hM_horiz_bd : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c →
      ‖(y : ℂ) ^ ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ Real.exp 1 * y ∧
      ‖(y : ℂ) ^ ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ Real.exp 1 * y := by
    intro σ _ hσ2
    rw [norm_cpow_y hy_pos, norm_cpow_y hy_pos]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1 : y ^ σ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
    rw [hy_c] at h1
    exact ⟨h1, h1⟩
  set M_H : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)
  have htop_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (htop_sep ρ hρ).trans (by
          have : |((σ : ℂ) + (T_pos : ℂ) * I - ρ).im| = |T_pos - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + (T_pos : ℂ) * I‖ := by
        have hTp_pos : 0 < T_pos := by linarith only [hTp_ge1]
        have him : |((σ : ℂ) + (T_pos : ℂ) * I).im| = T_pos := by simp [abs_of_pos hTp_pos]
        linarith only [him, hTp_half, Complex.abs_im_le_norm ((σ : ℂ) + (T_pos : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).1 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  have hbot_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hbot_sep ρ hρ).trans (by
          have : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I - ρ).im| = |(-T_neg) - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I‖ := by
        have hTn_pos : 0 < T_neg := by linarith only [hTn_ge1]
        have him : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I).im| = T_neg := by
          simp [abs_neg, abs_of_pos hTn_pos]
        linarith only [him, hTn_half, Complex.abs_im_le_norm ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).2 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  -- Bounds on right vertical tails [T_pos, T] and [-T, -T_neg] on Re s = c
  set M_R : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)
  have hrt_top_bd : ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / Real.log y) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLp_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_pos : 0 < t := by linarith only [ht.1, hTp_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = t := by simp [abs_of_pos ht_pos]
        linarith only [him, ht.1, hTp_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  have hrt_bot_bd : ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / Real.log y) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLm_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_le : t ≤ 0 := by linarith only [ht.2, hTn_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = -t := by simp [abs_of_nonpos ht_le]
        linarith only [him, ht.2, hTn_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  -- Bounds on left vertical tails [T_pos, T] and [-T, -T_neg] on Re s = -1/2
  -- Every zero ρ in Lp or Lm has ρ.re ∈ (-∞, -1] ∪ [0, 1), so |-1/2 - ρ.re| ≥ 1/2!
  have hre_sep_mhalf : ∀ ρ : ℂ, χ.LFunction ρ = 0 → (1 / 2 : ℝ) ≤ |(-1 / 2 : ℝ) - ρ.re| := by
    intro ρ hLρ
    by_cases h0 : ρ = 0
    · subst h0; norm_num
    · by_cases hre0 : 0 < ρ.re
      · rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hre0
        have hre_le : ρ.re ≤ -1 := by
          by_contra hgt; push Not at hgt
          exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt h0 hLρ
        rw [abs_of_nonneg (by linarith)]; linarith
  set M_L : ℝ := 12 * C_L * Λ
  have hlt_top_bd : ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num)
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / 2) (by norm_num)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLp_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTp_lt])]; linarith only [hTp_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  have hlt_bot_bd : ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith only [hTn_lt])] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num) (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / 2) (by norm_num)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLm_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTn_lt])]; linarith only [hTn_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  -- Combine all 6 pieces by triangle inequality!
  have htri :
      ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
       k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
       k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      ‖res0‖ + 6 * M_H + 2 * M_R + 2 * M_L := by
    have hb1 : ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ ≤ 6 * M_H := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      calc ‖k‖ * ‖(∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
            (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))‖
          ≤ 1 * (3 * M_H + 3 * M_H) :=
            mul_le_mul hk_norm ((norm_sub_le _ _).trans (add_le_add hbot_int_bd htop_int_bd))
              (norm_nonneg _) zero_le_one
        _ = 6 * M_H := by ring
    have hb2 : ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb3 : ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_top_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb4 : ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    have hb5 : ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_top_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    calc _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
                k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ := norm_sub_le _ _
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0‖ + ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0‖ + 6 * M_H + 2 * M_R + 2 * M_L := by linarith only [hb1, hb2, hb3, hb4, hb5]
  -- Final algebraic comparison with A * (y * Λ^2 / T + y^(1/2) * Λ^2) + low_zero_sum
  have hΛ_le_Λ2 : Λ ≤ Λ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hΛ_ge1 hΛ_pos.le
  have hy_half_ge1 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hy]) (by norm_num)
  have hMH_le : 6 * M_H ≤ (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_H]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) ≤ (6 * C_L + 8 * C_L ^ 2) * Λ ^ 2 := by
      have h1 : 6 * C_L * Λ ≤ 6 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 6 * ((2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)) =
        12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) ≤
        12 * ((6 * C_L + 8 * C_L ^ 2) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hMR_le : 2 * M_R ≤ (4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_R]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * Λ ≤ (4 * C_L) * Λ ^ 2 := by
      have h1 : 2 * C_L * Λ ≤ 2 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 2 * ((2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)) =
        4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) ≤
        4 * ((4 * C_L) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hrest_le : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤
      (1 + 26 * C_L) * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    dsimp only [M_L]
    have h1 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * (12 * C_L * Λ) ≤ (1 + 26 * C_L) * Λ := by
      have h1a := mul_le_mul_of_nonneg_left hlog2d_le_Λ (by positivity : 0 ≤ 2 * C_L)
      linarith only [hlogy_le_Λ, h1a]
    have h2 : Λ ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 :=
      hΛ_le_Λ2.trans (by simpa using mul_le_mul_of_nonneg_right hy_half_ge1 (sq_nonneg Λ))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hcoeff1 : 12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1 ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hcoeff2 : 1 + 26 * C_L ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hfinal1 : 6 * M_H + 2 * M_R ≤ A * (y * Λ ^ 2 / T) := by
    have hpos : 0 ≤ y * Λ ^ 2 / T := by positivity
    have hsum : 6 * M_H + 2 * M_R ≤
        (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
      linarith only [hMH_le, hMR_le]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff1 hpos)
  have hfinal2 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤ A * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    have hpos : 0 ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 := by positivity
    exact hrest_le.trans (mul_le_mul_of_nonneg_right hcoeff2 hpos)
  linarith only [htri, hres0_bd, hfinal1, hfinal2]

end Assembly

end OMA.P_merikoski_contour_shift


namespace OMA.P_nonquad_funceq

open Filter Function Real Finset
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

lemma re_not_even (r : ℝ) (hr : r = -1 / 2 ∨ r = 1 / 2 ∨ r = 3 / 2 ∨ r = 5 / 2) :
    ∀ n : ℕ, r ≠ -(2 * (n : ℝ)) := by
  intro n h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hr with rfl | rfl | rfl | rfl
  · have h' : ((4 * n : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h'' : 4 * n = 1 := by exact_mod_cast h'
    omega
  · linarith
  · linarith
  · linarith

lemma gammaR_good (z : ℂ) (hz : ∀ n : ℕ, z.re ≠ -(2 * (n : ℝ))) :
    Complex.Gammaℝ z ≠ 0 ∧ DifferentiableAt ℂ Complex.Gammaℝ z := by
  have h0 : Complex.Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    apply hz n
    rw [hn]
    simp
  refine ⟨h0, ?_⟩
  have h1 : DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ w)⁻¹)⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv z).inv (inv_ne_zero h0)
  simpa only [inv_inv] using h1

lemma G_good {d : ℕ} (χ : DirichletCharacter ℂ d) (z : ℂ) (hz : z.re = -1 / 2 ∨ z.re = 3 / 2) :
    DirichletCharacter.gammaFactor χ z ≠ 0 ∧
      DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) z := by
  rcases χ.even_or_odd with he | ho
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext fun w => he.gammaFactor_def w
    rw [hfun]
    exact gammaR_good z (re_not_even _ (by rcases hz with h | h <;> simp [h]))
  · have hfun : DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w + 1) :=
      funext fun w => ho.gammaFactor_def w
    have hre : (z + 1).re = z.re + 1 := by simp
    obtain ⟨h0, hd⟩ := gammaR_good (z + 1)
      (re_not_even _ (by rcases hz with h | h <;> rw [hre, h] <;> norm_num))
    rw [hfun]
    refine ⟨h0, ?_⟩
    exact hd.comp z (differentiableAt_id.add_const (1 : ℂ))

lemma gammaFactor_inv_eq {d : ℕ} (χ : DirichletCharacter ℂ d) :
    DirichletCharacter.gammaFactor χ⁻¹ = DirichletCharacter.gammaFactor χ := by
  funext w
  have hmul : χ (-1) * χ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
  rcases χ.even_or_odd with he | ho
  · have he' : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      have h1 : χ (-1) = 1 := he
      rw [h1, one_mul] at hmul
      exact hmul
    rw [he'.gammaFactor_def, he.gammaFactor_def]
  · have ho' : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      have h1 : χ (-1) = -1 := ho
      rw [h1] at hmul
      linear_combination -hmul
    rw [ho'.gammaFactor_def, ho.gammaFactor_def]

lemma lseries_bound (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) (w : ℂ) (hw : w.re = 3 / 2) :
    ‖LSeries f w‖ ≤
      ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
  have hs : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have hsum : Summable fun n =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  have hle : ∀ n, ‖LSeries.term f w n‖ ≤
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
    intro n
    have h1 := LSeries.norm_term_le (f := f)
      (g := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w (hf n)
    have h2 : ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w n‖ =
        ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw]
      norm_num
    linarith
  have hsum2 : Summable fun n => ‖LSeries.term f w n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsum
  calc ‖LSeries f w‖ = ‖∑' n, LSeries.term f w n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f w n‖ := norm_tsum_le_tsum_norm hsum2
    _ ≤ _ := Summable.tsum_le_tsum hle hsum2 hsum

lemma func_eq_all_primitive :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t : ℝ,
        ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            (Real.log (d : ℝ) : ℂ) +
            logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            logDeriv (DirichletCharacter.gammaFactor χ)
              (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ B := by
  set B0 : ℝ := ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
    (3 / 2 : ℂ) n‖ with hB0
  have hB0n : 0 ≤ B0 := tsum_nonneg fun n => norm_nonneg _
  refine ⟨B0 + 1, by linarith, ?_⟩
  intro d hNZ hd χ hprim t
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hwre : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hd1 : d ≠ 1 := by omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    have h := hprim
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    exact hχ1 (inv_eq_one.mp h)
  set Λc := DirichletCharacter.completedLFunction χ with hΛc
  set Λci := DirichletCharacter.completedLFunction χ⁻¹ with hΛci
  set G := DirichletCharacter.gammaFactor χ with hG
  set ε := DirichletCharacter.rootNumber χ with hε
  have hGinv : DirichletCharacter.gammaFactor χ⁻¹ = G := gammaFactor_inv_eq χ
  have hFE : ∀ z, Λc (1 - z) = (d : ℂ) ^ (z - 1 / 2) * ε * Λci z :=
    fun z => hprim.completedLFunction_one_sub z
  have hLdiv : χ.LFunction = fun z => Λc z / G z :=
    funext fun z => DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hd1)
  have hLinv_div : χ⁻¹.LFunction = fun z => Λci z / G z := by
    funext z
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ z (Or.inr hd1), hGinv]
  have hΛdiff : Differentiable ℂ Λc := DirichletCharacter.differentiable_completedLFunction hχ1
  have hΛidiff : Differentiable ℂ Λci := DirichletCharacter.differentiable_completedLFunction hχinv1
  obtain ⟨hGs0, hGsd⟩ := G_good χ s (Or.inl hsre)
  obtain ⟨hGw0, hGwd⟩ := G_good χ (1 - s) (Or.inr hwre)
  have hLw0 : χ.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hwre]; norm_num)
  have hΛw0 : Λc (1 - s) ≠ 0 := by
    intro h
    apply hLw0
    rw [hLdiv]
    simp [h]
  have hLinvw0 : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by rw [hwre]; norm_num)
  have hΛiw0 : Λci (1 - s) ≠ 0 := by
    intro h
    apply hLinvw0
    rw [hLinv_div]
    simp [h]
  have hε0 : ε ≠ 0 := by
    intro h
    apply hΛw0
    rw [hFE s, h, mul_zero, zero_mul]
  have hA0 : (d : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hdC h.1
  have hΛfun : Λc = fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λci (1 - z) := by
    funext z
    have h := hFE (1 - z)
    rw [sub_sub_cancel] at h
    exact h
  have hΛs0 : Λc s ≠ 0 := by
    rw [hΛfun]
    exact mul_ne_zero (mul_ne_zero hA0 hε0) hΛiw0
  have hdivlog_s : logDeriv χ.LFunction s = logDeriv Λc s - logDeriv G s := by
    rw [hLdiv]
    exact logDeriv_div s hΛs0 hGs0 (hΛdiff s) hGsd
  have hdivlog_iw : logDeriv χ⁻¹.LFunction (1 - s) = logDeriv Λci (1 - s) - logDeriv G (1 - s) := by
    rw [hLinv_div]
    exact logDeriv_div (1 - s) hΛiw0 hGw0 (hΛidiff (1 - s)) hGwd
  have hAder : HasDerivAt (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2))
      ((d : ℂ) ^ ((1 - s) - 1 / 2) * Complex.log (d : ℂ) * (-1)) s := by
    have h1 : HasDerivAt (fun z : ℂ => (1 - z) - 1 / 2) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub (1 : ℂ)).sub_const (1 / 2 : ℂ)
    exact h1.const_cpow (Or.inl hdC)
  have hlogA : logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s = -(Real.log d : ℂ) := by
    rw [logDeriv_apply, hAder.deriv, Complex.natCast_log,
      show ∀ a b : ℂ, a * b * (-1) / a = (a / a) * (-b) from fun a b => by ring,
      div_self hA0, one_mul]
  have hcomp : logDeriv (fun z => Λci (1 - z)) s = -logDeriv Λci (1 - s) := by
    have h := logDeriv_comp (f := Λci) (g := fun z : ℂ => 1 - z) (x := s) (hΛidiff (1 - s))
      ((differentiableAt_id).const_sub (1 : ℂ))
    have hd' : deriv (fun z : ℂ => 1 - z) s = -1 := by
      simp
    rw [show (fun z => Λci (1 - z)) = Λci ∘ (fun z : ℂ => 1 - z) from rfl, h, hd']
    ring
  have hlogΛs : logDeriv Λc s = -(Real.log d : ℂ) - logDeriv Λci (1 - s) := by
    have hprod : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λci (1 - z)) s =
        logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s + logDeriv (fun z => Λci (1 - z)) s :=
      logDeriv_mul (f := fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) (g := fun z => Λci (1 - z)) s
        (mul_ne_zero hA0 hε0) hΛiw0 (hAder.differentiableAt.mul_const ε)
        ((hΛidiff (1 - s)).comp s ((differentiableAt_id).const_sub (1 : ℂ)))
    have hconst : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s =
        logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s :=
      logDeriv_mul_const s ε hε0
    conv_lhs => rw [hΛfun]
    rw [hprod, hconst, hlogA, hcomp]
    ring
  have hkey : deriv χ.LFunction s / χ.LFunction s + (Real.log (d : ℝ) : ℂ) + logDeriv G s +
      logDeriv G (1 - s) = -(deriv χ⁻¹.LFunction (1 - s) / χ⁻¹.LFunction (1 - s)) := by
    rw [← logDeriv_apply, ← logDeriv_apply, hdivlog_s, hdivlog_iw, hlogΛs]
    ring
  rw [hkey]
  have hw1 : 1 < (1 - s).re := by rw [hwre]; norm_num
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ⁻¹ hw1,
    DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw1, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ⁻¹ hw1]
  refine le_trans (lseries_bound _ ?_ (1 - s) hwre) (by linarith)
  intro n
  simp only [Pi.mul_apply, norm_mul]
  have := DirichletCharacter.norm_le_one χ⁻¹ (n : ZMod d)
  have h0 : 0 ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := norm_nonneg _
  nlinarith

lemma pointwise (X a g₁ g₂ : ℂ) (B C L₁ L₂ : ℝ) (hX : ‖X + a + g₁ + g₂‖ ≤ B)
    (ha : ‖a‖ ≤ L₁) (hg : ‖g₁‖ + ‖g₂‖ ≤ C * L₂) : ‖X‖ ≤ B + L₁ + C * L₂ := by
  have h : X = (X + a + g₁ + g₂) - a - g₁ - g₂ := by ring
  have h1 : ‖X‖ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by
    calc ‖X‖ = ‖(X + a + g₁ + g₂) - a - g₁ - g₂‖ := by rw [← h]
      _ ≤ ‖(X + a + g₁ + g₂) - a - g₁‖ + ‖g₂‖ := norm_sub_le _ _
      _ ≤ ‖(X + a + g₁ + g₂) - a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
  linarith

lemma left_line_all_primitive :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
          ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            A * (y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) := by
  obtain ⟨C, hC, hG⟩ := OMA.P_nonquad_gamma.gamma_growth_bound
  obtain ⟨B, hB, hF⟩ := func_eq_all_primitive
  refine ⟨4 * (B + 1 + C), by positivity, ?_⟩
  intro d hNZ hd χ hprim y hy T hT2 hTy
  have hy0 : 0 < y := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set Λy : ℝ := Real.log ((d : ℝ) * y) with hΛy
  have hdy : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  have hΛ1 : 1 ≤ Λy := by
    have h2 : Real.exp 1 ≤ (d : ℝ) * y := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((d : ℝ) * y) := Real.log_le_log (Real.exp_pos 1) h2
  have hlogd : Real.log (d : ℝ) ≤ Λy :=
    Real.log_le_log (by linarith) (by nlinarith)
  set K : ℝ := (B + 1 + C) * Λy with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, |t| ≤ T →
      ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := by
    intro t ht
    have h1 := pointwise _ _ _ _ B C (Real.log (d : ℝ)) (Real.log (|t| + 2))
      (hF d hd χ hprim t) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))])
      (hG d χ t)
    have hlt : Real.log (|t| + 2) ≤ Λy :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    calc _ ≤ B + Real.log (d : ℝ) + C * Real.log (|t| + 2) := h1
      _ ≤ B * Λy + 1 * Λy + C * Λy := by
          have : B ≤ B * Λy := le_mul_of_one_le_right hB.le hΛ1
          have : C * Real.log (|t| + 2) ≤ C * Λy := mul_le_mul_of_nonneg_left hlt hC.le
          linarith
      _ = K := by rw [hK]; ring
  have hint : ∀ t ∈ Set.uIoc (-T) T,
      ‖-(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by
    intro t ht
    have htT : |t| ≤ T := by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1.le, ht.2⟩
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsn : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hsre] at this
      norm_num at this ⊢
      linarith
    have hspos : 0 < ‖s‖ := by linarith
    have hcp : ‖(y : ℂ) ^ s‖ = y ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hsre]
    rw [norm_div, norm_mul, norm_neg, hcp, div_le_iff₀ hspos]
    have hp := hpt t htT
    have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
    calc ‖deriv χ.LFunction s / χ.LFunction s‖ * y ^ (-1 / 2 : ℝ)
        ≤ K * y ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hp hyp
      _ = K * y ^ (-1 / 2 : ℝ) * 2 * (1 / 2) := by ring
      _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * ‖s‖ :=
          mul_le_mul_of_nonneg_left hsn (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hint
  have hTT : |T - -T| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  rw [hTT] at hI
  have hyy : y ^ (-1 / 2 : ℝ) * y = y ^ (1 / 2 : ℝ) := by
    have := Real.rpow_add hy0 (-1 / 2 : ℝ) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpi : (1 / (2 * π) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi0]
  have hsq : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  calc 1 / (2 * π) * ‖∫ t in (-T)..T, _‖
      ≤ 1 * (K * y ^ (-1 / 2 : ℝ) * 2 * (2 * T)) :=
        mul_le_mul hpi hI (norm_nonneg _) zero_le_one
    _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * (2 * y) := by
        rw [one_mul]
        have : 0 ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = 4 * K * (y ^ (-1 / 2 : ℝ) * y) := by ring
    _ = 4 * K * y ^ (1 / 2 : ℝ) := by rw [hyy]
    _ ≤ 4 * (B + 1 + C) * (y ^ (1 / 2 : ℝ) * Λy ^ 2) := by
        rw [hK]
        have h2 : Λy ≤ Λy ^ 2 := by nlinarith
        have : 0 ≤ (B + 1 + C) * y ^ (1 / 2 : ℝ) := by positivity
        nlinarith

lemma glue_three (S J Sz V : ℂ) (E₁ E₂ F A₁ A₂ A₃ : ℝ)
    (hE₁ : 0 ≤ E₁) (hA₃ : 0 < A₃)
    (hP : ‖S - J‖ ≤ A₁ * (E₁ + E₂))
    (hC : ‖J + Sz - V‖ ≤ A₂ * (E₁ + E₂) + F)
    (hV : ‖V‖ ≤ A₃ * E₂) :
    ‖S + Sz‖ ≤ (A₁ + A₂ + A₃) * (E₁ + E₂) + F := by
  have heq : S + Sz = (S - J) + ((J + Sz - V) + V) := by ring
  have htri : ‖S + Sz‖ ≤ ‖S - J‖ + (‖J + Sz - V‖ + ‖V‖) := by
    rw [heq]
    calc ‖(S - J) + ((J + Sz - V) + V)‖
        ≤ ‖S - J‖ + ‖(J + Sz - V) + V‖ := norm_add_le _ _
      _ ≤ ‖S - J‖ + (‖J + Sz - V‖ + ‖V‖) := by gcongr; exact norm_add_le _ _
  have hV' : A₃ * E₂ ≤ A₃ * (E₁ + E₂) := mul_le_mul_of_nonneg_left (by linarith) hA₃.le
  linarith

end OMA.P_nonquad_funceq

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  obtain ⟨A₂, hA₂, hC⟩ := OMA.P_merikoski_contour_shift.Assembly.contour_shift_all_primitive
  obtain ⟨A₃, hA₃, hV⟩ := OMA.P_nonquad_funceq.left_line_all_primitive
  refine ⟨100 + A₂ + A₃, by positivity, ?_⟩
  intro d hNZ hd χ hprim _hnonreal y hy T hT2 hTy
  obtain ⟨Z, hZ, hcnt, hCb⟩ := hC d hd χ hprim y hy T hT2 hTy
  refine ⟨Z, hZ, hcnt, ?_⟩
  have hPb := OMA.P_nonquad_perron.PortP.final_bound d hd χ y hy T hT2
  have hVb := hV d hd χ hprim y hy T hT2 hTy
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hE₁ : 0 ≤ y * (Real.log ((d : ℝ) * y)) ^ 2 / T := by positivity
  exact OMA.P_nonquad_funceq.glue_three _ _ _ _ _ _ _ 100 A₂ A₃ hE₁ hA₃ hPb hCb hVb

