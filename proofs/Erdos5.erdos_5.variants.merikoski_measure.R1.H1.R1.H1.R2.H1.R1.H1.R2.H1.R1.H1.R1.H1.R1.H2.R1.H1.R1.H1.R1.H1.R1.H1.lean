import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Truncated Perron formula for the twisted von Mangoldt sum. The Perron kernel lemmas
-- are ported from the merged Dirichlet divisor proof (credit: @carterleffen).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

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

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨100, by norm_num, ?_⟩
  intro d _ hd χ _ _ y hy T hT2 _
  exact OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1.PortP.final_bound d hd χ y hy T hT2
