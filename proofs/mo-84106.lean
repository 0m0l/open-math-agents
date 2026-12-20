import OMAStatements.S_mo_84106
import Mathlib

/-!
# Proof of `mo-84106`: Interpolation inequalities with BMO and Sobolev derivatives

Self-contained zero-Fourier proof via smooth vanishing-moment tensor-product mollifiers:
1. Constructs a 1D `C_c^∞` kernel `rho` with `∫ rho = 1` and `k` vanishing moments,
   together with `psi(u) = -(u rho(u))'` and its `k`-fold compactly supported zero-mean
   antiderivative `W1`, yielding the `n`D mollifier `phi` and zero-mean kernels `Wvec i`
   satisfying `∂_τ (φ_τ) = τ^(k - 1) ∑_i ∂_{i}^k ((Wvec i)_τ)`.
2. Establishes `L^∞`, a.e. approximation (`|f - φ_t * f| ≤ C₁ t^s M_k` via scale FTC
   and `L^q` approximation of identity), and `(k + 1)`-st derivative bounds for both
   BMO (`s = k`) and Sobolev (`s = k - n / r > 0`) seminorms via weak IBP and Schwarz symmetry.
3. Deduces both the `L^∞` and `Lip_α` (`0 < α ≤ s`) interpolation inequalities via an
   iterated finite-difference mean value bound, scale balancing, and geometric mean
   interpolation between `L^∞` and `Lip_s`.
-/

namespace MO84106

open MeasureTheory Set Filter Finset
open scoped BigOperators ContDiff ENNReal Topology
open OMA.S_mo_84106


section BinomialMoments

/-- Alternating binomial sum `∑_{j=0}^N (-1)^j C(N, j) (j + c)^m = 0` for `m < N`. -/
lemma sum_alternating_choose_add_pow :
    ∀ m : ℕ, ∀ N : ℕ, m < N → ∀ c : ℝ,
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * (N.choose j : ℝ) * ((j : ℝ) + c) ^ m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro N hN c
    cases m with
    | zero =>
      simp only [pow_zero, mul_one]
      have h := add_pow (-1 : ℝ) (1 : ℝ) N
      rw [neg_add_cancel, zero_pow (by omega : N ≠ 0)] at h
      simp only [one_pow, mul_one] at h
      exact h.symm
    | succ m =>
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hM : m < M := by omega
      have hsplit :
          ∑ j ∈ Finset.range (M + 2),
            (-1 : ℝ) ^ j * ((M + 1).choose j : ℝ) * ((j : ℝ) + c) ^ (m + 1) =
          ∑ j ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ j * (M.choose j : ℝ) *
              (((j : ℝ) + c) ^ (m + 1) - ((j : ℝ) + (c + 1)) ^ (m + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.cast_one]
        have h1 :
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (j + 1) * ((M + 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) + c) ^ (m + 1) =
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (j + 1) * (M.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) + c) ^ (m + 1) +
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (j + 1) * (M.choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) + c) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.choose_succ_succ, Nat.cast_add]
          ring
        rw [h1]
        have h2 :
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (j + 1) * (M.choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) + c) ^ (m + 1) +
              c ^ (m + 1) =
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * ((j : ℝ) + c) ^ (m + 1) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          rw [add_comm, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.cast_one]
          ring
        have h3 :
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (j + 1) * (M.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) + c) ^ (m + 1) =
            - ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * ((j : ℝ) + (c + 1)) ^ (m + 1) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hj : ((j + 1 : ℕ) : ℝ) + c = (j : ℝ) + (c + 1) := by push_cast; ring
          rw [hj, pow_succ]
          ring
        have hsub :
            (∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) *
                (((j : ℝ) + c) ^ (m + 1) - ((j : ℝ) + (c + 1)) ^ (m + 1))) =
            (∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * ((j : ℝ) + c) ^ (m + 1)) -
            (∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * ((j : ℝ) + (c + 1)) ^ (m + 1)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
        linarith
      rw [hsplit]
      have hexp : ∀ j : ℕ,
          ((j : ℝ) + c) ^ (m + 1) - ((j : ℝ) + (c + 1)) ^ (m + 1) =
          - ∑ r ∈ Finset.range (m + 1), ((m + 1).choose r : ℝ) * ((j : ℝ) + c) ^ r := by
        intro j
        have hadd : (j : ℝ) + (c + 1) = ((j : ℝ) + c) + 1 := by ring
        rw [hadd, add_pow ((j : ℝ) + c) (1 : ℝ) (m + 1), Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one]
        have hcomm :
            ∑ r ∈ Finset.range (m + 1), ((j : ℝ) + c) ^ r * ((m + 1).choose r : ℝ) =
            ∑ r ∈ Finset.range (m + 1), ((m + 1).choose r : ℝ) * ((j : ℝ) + c) ^ r := by
          apply Finset.sum_congr rfl; intro r _; ring
        linarith
      simp_rw [hexp, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero :
          ∑ r ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * (((m + 1).choose r : ℝ) * ((j : ℝ) + c) ^ r) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hr_lt : r < m + 1 := Finset.mem_range.mp hr
        have hfac :
            ∑ j ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ j * (M.choose j : ℝ) * (((m + 1).choose r : ℝ) * ((j : ℝ) + c) ^ r) =
            ((m + 1).choose r : ℝ) *
              ∑ j ∈ Finset.range (M + 1),
                (-1 : ℝ) ^ j * (M.choose j : ℝ) * ((j : ℝ) + c) ^ r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _; ring
        rw [hfac, ih r hr_lt M (by omega) c, mul_zero]
      rw [hzero, neg_zero]

def momentCoeff (k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j - 1) * ((k + 1).choose j : ℝ)

lemma sum_momentCoeff (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j = 1 := by
  have h0 := sum_alternating_choose_add_pow 0 (k + 1) (by omega) 0
  simp only [pow_zero, mul_one] at h0
  rw [Finset.sum_range_succ'] at h0
  simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one] at h0
  have hshift :
      ∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j =
      - ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb
      simp only [Finset.mem_range] at hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : j - 1 + 1 = j := by omega
      unfold momentCoeff
      rw [pow_succ, hj1]
      ring
  rw [hshift]
  linarith

lemma sum_momentCoeff_mul_pow (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j * (j : ℝ) ^ m = 0 := by
  have h0 := sum_alternating_choose_add_pow m (k + 1) (by omega) 0
  simp only [add_zero] at h0
  rw [Finset.sum_range_succ'] at h0
  simp only [Nat.cast_zero, zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at h0
  have hshift :
      ∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j * (j : ℝ) ^ m =
      - ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb
      simp only [Finset.mem_range] at hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : j - 1 + 1 = j := by omega
      unfold momentCoeff
      rw [pow_succ, hj1]
      ring
  rw [hshift, h0, neg_zero]

end BinomialMoments

section OneDimKernel

/-- Base smooth bump on `ℝ` supported in `[-R/(k+1), R/(k+1)]`. -/
noncomputable def baseBump (k : ℕ) (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) where
  rIn := R / (2 * (k + 1 : ℝ))
  rOut := R / (k + 1 : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h2 : R / (2 * (k + 1 : ℝ)) = (1 / 2) * (R / (k + 1 : ℝ)) := by field_simp
    rw [h2]
    have hp : 0 < R / (k + 1 : ℝ) := div_pos hR hk
    linarith

lemma baseBump_integral_pos (k : ℕ) (R : ℝ) (hR : 0 < R) :
    0 < ∫ u : ℝ, (baseBump k R hR u : ℝ) :=
  (baseBump k R hR).integral_pos

noncomputable def rho0 (k : ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) : ℝ :=
  (∫ v : ℝ, (baseBump k R hR v : ℝ))⁻¹ * baseBump k R hR u

lemma rho0_contDiff (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (rho0 k R hR) :=
  contDiff_const.mul (baseBump k R hR).contDiff

lemma rho0_eq_zero_of_lt_abs (k : ℕ) (R : ℝ) (hR : 0 < R) {u : ℝ}
    (hu : R / (k + 1 : ℝ) < |u|) : rho0 k R hR u = 0 := by
  unfold rho0
  have hmem : u ∉ tsupport (baseBump k R hR : ℝ → ℝ) := by
    rw [(baseBump k R hR).tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact not_le_of_gt hu
  rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero]

lemma rho0_hasCompactSupport (k : ℕ) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (rho0 k R hR) :=
  (baseBump k R hR).hasCompactSupport.mul_left

lemma rho0_integral (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∫ u : ℝ, rho0 k R hR u = 1 := by
  unfold rho0
  rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt (baseBump_integral_pos k R hR))]

/-- 1D smooth kernel with `∫ ρ = 1` and vanishing moments of order `1..k`. -/
noncomputable def rho (k : ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (k + 1),
    momentCoeff k j * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))

lemma rho_contDiff (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (rho k R hR) := by
  unfold rho
  refine ContDiff.sum fun j _ => ?_
  refine contDiff_const.mul (contDiff_const.mul ?_)
  exact (rho0_contDiff k R hR).comp (contDiff_id.div_const _)

lemma rho_eq_zero_of_lt_abs (k : ℕ) (R : ℝ) (hR : 0 < R) {u : ℝ}
    (hu : R < |u|) : rho k R hR u = 0 := by
  unfold rho
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj_le : (j : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hj.2
  have hdiv : R / (k + 1 : ℝ) < |u / (j : ℝ)| := by
    rw [abs_div, abs_of_pos hj_pos]
    calc R / (k + 1 : ℝ) ≤ R / (j : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hR) hj_pos hj_le
      _ < |u| / (j : ℝ) := div_lt_div_of_pos_right hu hj_pos
  rw [rho0_eq_zero_of_lt_abs k R hR hdiv, mul_zero, mul_zero]

lemma rho_hasCompactSupport (k : ℕ) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (rho k R hR) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  have habs : R < |u| := by
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hu (rho_eq_zero_of_lt_abs k R hR habs)

lemma integral_div_eq (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, c⁻¹ * g (u / c) = ∫ v : ℝ, g v := by
  have h1 : (fun u : ℝ => g (u / c)) = (fun u : ℝ => g (c⁻¹ • u)) := by
    ext u; simp [div_eq_inv_mul]
  rw [integral_const_mul, h1, Measure.integral_comp_smul]
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hc, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]

lemma integral_pow_mul_div_eq (g : ℝ → ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, u ^ m * (c⁻¹ * g (u / c)) = c ^ m * ∫ v : ℝ, v ^ m * g v := by
  have h1 : (fun u : ℝ => u ^ m * (c⁻¹ * g (u / c))) =
      (fun u : ℝ => c ^ m * (c⁻¹ * ((u / c) ^ m * g (u / c)))) := by
    ext u
    rw [div_pow]
    field_simp [ne_of_gt hc]
  rw [h1, integral_const_mul]
  congr 1
  exact integral_div_eq (fun v => v ^ m * g v) hc

lemma rho_integral (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∫ u : ℝ, rho k R hR u = 1 := by
  unfold rho
  rw [integral_finsetSum]
  · calc ∑ j ∈ Finset.Icc 1 (k + 1),
          ∫ u : ℝ, momentCoeff k j * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))
        = ∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := by
            simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
          rw [integral_const_mul, integral_div_eq _ hj_pos, rho0_integral, mul_one]
      _ = 1 := sum_momentCoeff k
  · intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
    have hcont : Continuous (fun u : ℝ => momentCoeff k j * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))) :=
      continuous_const.mul (continuous_const.mul
        ((rho0_contDiff k R hR).continuous.comp (continuous_id.div_const _)))
    have hsupp : HasCompactSupport (fun u : ℝ => momentCoeff k j * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro u hu
      rw [Function.mem_support] at hu
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have habs : R < |u| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hj_le : (j : ℝ) ≤ (k + 1 : ℝ) := by
        simp only [Finset.mem_Icc] at hj; exact_mod_cast hj.2
      have hdiv : R / (k + 1 : ℝ) < |u / (j : ℝ)| := by
        rw [abs_div, abs_of_pos hj_pos]
        calc R / (k + 1 : ℝ) ≤ R / (j : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hR) hj_pos hj_le
          _ < |u| / (j : ℝ) := div_lt_div_of_pos_right habs hj_pos
      exact hu (by rw [rho0_eq_zero_of_lt_abs k R hR hdiv, mul_zero, mul_zero])
    exact hcont.integrable_of_hasCompactSupport hsupp

lemma rho_moment_zero (k : ℕ) (R : ℝ) (hR : 0 < R) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∫ u : ℝ, u ^ m * rho k R hR u = 0 := by
  have hfun : (fun u : ℝ => u ^ m * rho k R hR u) =
      fun u => ∑ j ∈ Finset.Icc 1 (k + 1),
        momentCoeff k j * (u ^ m * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))) := by
    ext u
    unfold rho
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [hfun, integral_finsetSum]
  · have hterm :
        ∑ j ∈ Finset.Icc 1 (k + 1),
          ∫ u : ℝ, momentCoeff k j * (u ^ m * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ)))) =
        (∑ j ∈ Finset.Icc 1 (k + 1), momentCoeff k j * (j : ℝ) ^ m) *
          (∫ v : ℝ, v ^ m * rho0 k R hR v) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
      rw [integral_const_mul, integral_pow_mul_div_eq _ m hj_pos]
      ring
    rw [hterm, sum_momentCoeff_mul_pow k m hm1 hmk, zero_mul]
  · intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
    have hcont : Continuous (fun u : ℝ =>
        momentCoeff k j * (u ^ m * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ))))) :=
      continuous_const.mul ((continuous_pow m).mul (continuous_const.mul
        ((rho0_contDiff k R hR).continuous.comp (continuous_id.div_const _))))
    have hsupp : HasCompactSupport (fun u : ℝ =>
        momentCoeff k j * (u ^ m * ((j : ℝ)⁻¹ * rho0 k R hR (u / (j : ℝ))))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro u hu
      rw [Function.mem_support] at hu
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have habs : R < |u| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hj_le : (j : ℝ) ≤ (k + 1 : ℝ) := by
        simp only [Finset.mem_Icc] at hj; exact_mod_cast hj.2
      have hdiv : R / (k + 1 : ℝ) < |u / (j : ℝ)| := by
        rw [abs_div, abs_of_pos hj_pos]
        calc R / (k + 1 : ℝ) ≤ R / (j : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hR) hj_pos hj_le
          _ < |u| / (j : ℝ) := div_lt_div_of_pos_right habs hj_pos
      exact hu (by rw [rho0_eq_zero_of_lt_abs k R hR hdiv, mul_zero, mul_zero, mul_zero])
    exact hcont.integrable_of_hasCompactSupport hsupp

/-- `ψ(u) = -(u ρ(u))'`, which has vanishing moments of order `0..k`. -/
noncomputable def psi (k : ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) : ℝ :=
  - deriv (fun v : ℝ => v * rho k R hR v) u

lemma psi_contDiff (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (psi k R hR) := by
  unfold psi
  have h1 : ContDiff ℝ ∞ (fun v : ℝ => v * rho k R hR v) :=
    contDiff_id.mul (rho_contDiff k R hR)
  exact ((contDiff_infty_iff_deriv.mp h1).2).neg

lemma psi_eq_zero_of_lt_abs (k : ℕ) (R : ℝ) (hR : 0 < R) {u : ℝ}
    (hu : R < |u|) : psi k R hR u = 0 := by
  unfold psi
  have hloc : (fun v : ℝ => v * rho k R hR v) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {v : ℝ | R < |v|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hu] with v hv
    rw [rho_eq_zero_of_lt_abs k R hR hv, mul_zero]
  rw [hloc.deriv_eq, deriv_const, neg_zero]

lemma psi_eq_formula (k : ℕ) (R : ℝ) (hR : 0 < R) (u : ℝ) :
    psi k R hR u = - (rho k R hR u + u * deriv (rho k R hR) u) := by
  unfold psi
  have hd : HasDerivAt (fun v : ℝ => v * rho k R hR v)
      (1 * rho k R hR u + u * deriv (rho k R hR) u) u :=
    (hasDerivAt_id u).mul ((rho_contDiff k R hR).differentiable (by simp) u).hasDerivAt
  rw [hd.deriv, one_mul]

/-- Helper: if `g` vanishes for `|u| > R`, its full integral equals `∫_{-(R+1)}^{R+1} g`. -/
lemma integral_eq_intervalIntegral_of_vanish {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hvan : ∀ u, R < |u| → g u = 0) :
    ∫ u : ℝ, g u = ∫ u in (-R - 1)..(R + 1), g u := by
  have hle : -R - 1 ≤ R + 1 := by linarith
  rw [intervalIntegral.integral_of_le hle]
  symm
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  by_cases hu : u ∈ Set.Ioc (-R - 1) (R + 1)
  · simp [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    have habs : R < |u| := by
      rcases hu with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact (hvan u habs).symm

lemma psi_moment_zero (k : ℕ) (R : ℝ) (hR : 0 < R) (m : ℕ) (hmk : m ≤ k) :
    ∫ u : ℝ, u ^ m * psi k R hR u = 0 := by
  have hvan : ∀ u, R < |u| → u ^ m * psi k R hR u = 0 := fun u hu => by
    rw [psi_eq_zero_of_lt_abs k R hR hu, mul_zero]
  rw [integral_eq_intervalIntegral_of_vanish hR hvan]
  let V : ℝ → ℝ := fun v => -(v * rho k R hR v)
  have hV_deriv : ∀ x, HasDerivAt V (psi k R hR x) x := fun x => by
    have h1 := ((contDiff_id.mul (rho_contDiff k R hR)).differentiable (by simp) x).hasDerivAt
    exact h1.neg
  have hU_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := fun x => by
    cases m with
    | zero => simp [hasDerivAt_const]
    | succ m' =>
      simpa [Nat.cast_succ] using hasDerivAt_pow (m' + 1) x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -R - 1) (b := R + 1)
    (u := fun t : ℝ => t ^ m) (v := V)
    (u' := fun t : ℝ => (m : ℝ) * t ^ (m - 1)) (v' := psi k R hR)
    (fun x _ => hU_deriv x)
    (fun x _ => hV_deriv x)
    ((continuous_const.mul (continuous_pow (m - 1))).intervalIntegrable _ _)
    ((psi_contDiff k R hR).continuous.intervalIntegrable _ _)
  rw [hibp]
  have hV_pos : V (R + 1) = 0 := by
    dsimp [V]
    rw [rho_eq_zero_of_lt_abs k R hR (by rw [abs_of_pos (by linarith)]; linarith), mul_zero, neg_zero]
  have hV_neg : V (-R - 1) = 0 := by
    dsimp [V]
    rw [rho_eq_zero_of_lt_abs k R hR (by rw [abs_of_neg (by linarith)]; linarith), mul_zero, neg_zero]
  rw [hV_pos, hV_neg, mul_zero, mul_zero, sub_zero, zero_sub]
  cases m with
  | zero =>
    simp
  | succ m' =>
    have hsimpl : (fun x : ℝ => ((m' + 1 : ℕ) : ℝ) * x ^ m' * V x) =
        (fun x : ℝ => -(((m' + 1 : ℕ) : ℝ) * (x ^ (m' + 1) * rho k R hR x))) := by
      ext x; dsimp [V]; rw [pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    rw [hsimpl, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
    rw [← integral_eq_intervalIntegral_of_vanish hR
      (g := fun u => u ^ (m' + 1) * rho k R hR u)
      (fun u hu => by rw [rho_eq_zero_of_lt_abs k R hR hu, mul_zero])]
    rw [rho_moment_zero k R hR (m' + 1) (by omega) hmk, mul_zero]

/-- Recursive `r`-fold antiderivative of `ψ` starting at `-R - 1`. -/
noncomputable def anti (k : ℕ) (R : ℝ) (hR : 0 < R) : ℕ → ℝ → ℝ
  | 0 => psi k R hR
  | r + 1 => fun u => ∫ v in (-R - 1)..u, anti k R hR r v

lemma anti_hasDerivAt_aux {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    (∀ u, HasDerivAt (fun x => ∫ v in a..x, g v) (g u) u) ∧
    ContDiff ℝ ∞ (fun x => ∫ v in a..x, g v) := by
  have hd : ∀ u, HasDerivAt (fun x => ∫ v in a..x, g v) (g u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable a u)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      hg.continuous.continuousAt
  refine ⟨hd, ?_⟩
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hd u).differentiableAt, ?_⟩
  have heq : deriv (fun x => ∫ v in a..x, g v) = g := funext fun u => (hd u).deriv
  rw [heq]
  exact hg

lemma anti_props (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∀ r : ℕ, r ≤ k + 1 →
      ContDiff ℝ ∞ (anti k R hR r) ∧
      (∀ u, R < |u| → anti k R hR r u = 0) ∧
      (∀ m : ℕ, r + m ≤ k → ∫ u : ℝ, u ^ m * anti k R hR r u = 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨psi_contDiff k R hR, fun u hu => psi_eq_zero_of_lt_abs k R hR hu,
      fun m hm => psi_moment_zero k R hR m (by omega)⟩
  | succ r ih =>
    intro hr
    obtain ⟨hcd, hvan, hmom⟩ := ih (by omega)
    have hstep := anti_hasDerivAt_aux hcd (-R - 1)
    have hvan_next : ∀ u, R < |u| → anti k R hR (r + 1) u = 0 := by
      intro u hu
      dsimp [anti]
      by_cases hneg : u < 0
      · have hu_lt : u < -R := by rw [abs_of_neg hneg] at hu; linarith
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun v hv => by
          have hv_lt : v < -R := by
            rcases le_total (-R - 1) u with hle | hle
            · rw [Set.uIcc_of_le hle] at hv; linarith [hv.2]
            · rw [Set.uIcc_of_ge hle] at hv; linarith [hv.2]
          exact hvan v (by rw [abs_of_neg (by linarith)]; linarith)),
          intervalIntegral.integral_zero]
      · have hu_gt : R < u := by rw [abs_of_nonneg (not_lt.mp hneg)] at hu; exact hu
        have hsplit : ∫ v in (-R - 1)..u, anti k R hR r v =
            (∫ v in (-R - 1)..(R + 1), anti k R hR r v) +
            (∫ v in (R + 1)..u, anti k R hR r v) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcd.continuous.intervalIntegrable _ _)
            (hcd.continuous.intervalIntegrable _ _)).symm
        rw [hsplit]
        have hpart1 : ∫ v in (-R - 1)..(R + 1), anti k R hR r v = 0 := by
          rw [← integral_eq_intervalIntegral_of_vanish hR hvan]
          have hm0 := hmom 0 (by omega)
          simpa using hm0
        have hpart2 : ∫ v in (R + 1)..u, anti k R hR r v = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun v hv => by
            have hv_gt : R < v := by
              rcases le_total (R + 1) u with hle | hle
              · rw [Set.uIcc_of_le hle] at hv; linarith [hv.1]
              · rw [Set.uIcc_of_ge hle] at hv; linarith [hv.1]
            exact hvan v (by rw [abs_of_pos (by linarith)]; exact hv_gt)),
            intervalIntegral.integral_zero]
        rw [hpart1, hpart2, add_zero]
    refine ⟨hstep.2, hvan_next, ?_⟩
    intro m hm
    rw [integral_eq_intervalIntegral_of_vanish hR
      (g := fun u => u ^ m * anti k R hR (r + 1) u)
      (fun u hu => by rw [hvan_next u hu, mul_zero])]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R - 1) (b := R + 1)
      (u := anti k R hR (r + 1)) (v := fun x : ℝ => x ^ (m + 1) / (m + 1 : ℝ))
      (u' := anti k R hR r) (v' := fun x : ℝ => x ^ m)
      (fun x _ => hstep.1 x)
      (fun x _ => by
        have h1 := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
        refine h1.congr_deriv ?_
        have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne])
      (hcd.continuous.intervalIntegrable _ _)
      ((continuous_pow m).intervalIntegrable _ _)
    have hcomm : (∫ u in (-R - 1)..(R + 1), u ^ m * anti k R hR (r + 1) u) =
        ∫ u in (-R - 1)..(R + 1), anti k R hR (r + 1) u * u ^ m := by
      apply intervalIntegral.integral_congr; intro u _; ring
    rw [hcomm, hibp]
    have hbp : anti k R hR (r + 1) (R + 1) = 0 :=
      hvan_next (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)
    have hbn : anti k R hR (r + 1) (-R - 1) = 0 :=
      hvan_next (-R - 1) (by rw [abs_of_neg (by linarith)]; linarith)
    rw [hbp, hbn, zero_mul, zero_mul, sub_zero, zero_sub]
    have hsimpl : (fun x : ℝ => anti k R hR r x * (x ^ (m + 1) / (m + 1 : ℝ))) =
        (fun x : ℝ => ((m + 1 : ℝ)⁻¹) * (x ^ (m + 1) * anti k R hR r x)) := by
      ext x; ring
    rw [hsimpl, intervalIntegral.integral_const_mul]
    rw [← integral_eq_intervalIntegral_of_vanish hR
      (g := fun u => u ^ (m + 1) * anti k R hR r u)
      (fun u hu => by rw [hvan u hu, mul_zero])]
    rw [hmom (m + 1) (by omega), mul_zero, neg_zero]

lemma anti_deriv (k : ℕ) (R : ℝ) (hR : 0 < R) (r : ℕ) (hr : r ≤ k) :
    deriv (anti k R hR (r + 1)) = anti k R hR r := by
  have hcd := (anti_props k R hR r (by omega)).1
  ext u
  exact ((anti_hasDerivAt_aux hcd (-R - 1)).1 u).deriv

lemma anti_iterated_deriv (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∀ r : ℕ, r ≤ k + 1 → deriv^[r] (anti k R hR r) = psi k R hR := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply, anti_deriv k R hR r (by omega), ih (by omega)]

/-- The 1D zero-mean `C_c^∞` kernel `W1` with `deriv^[k] W1 = psi`. -/
noncomputable def W1 (k : ℕ) (R : ℝ) (hR : 0 < R) : ℝ → ℝ :=
  anti k R hR k

lemma W1_contDiff (k : ℕ) (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (W1 k R hR) :=
  (anti_props k R hR k (by omega)).1

lemma W1_eq_zero_of_lt_abs (k : ℕ) (R : ℝ) (hR : 0 < R) {u : ℝ} (hu : R < |u|) :
    W1 k R hR u = 0 :=
  (anti_props k R hR k (by omega)).2.1 u hu

lemma W1_integral_zero (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∫ u : ℝ, W1 k R hR u = 0 := by
  have h := (anti_props k R hR k (by omega)).2.2 0 (by omega)
  unfold W1
  simpa using h

lemma W1_iterated_deriv (k : ℕ) (R : ℝ) (hR : 0 < R) :
    deriv^[k] (W1 k R hR) = psi k R hR :=
  anti_iterated_deriv k R hR k (by omega)

end OneDimKernel

section MultiDimKernel

/-- Radius `R_n = 1 / (2 √n)` ensuring `[-R_n, R_n]^n ⊆ Metric.ball (0 : E n) 1`. -/
noncomputable def radN (n : ℕ) : ℝ :=
  1 / (2 * Real.sqrt (n : ℝ))

lemma radN_pos {n : ℕ} (hn : 0 < n) : 0 < radN n := by
  unfold radN
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  positivity

lemma exists_coord_gt_radN {n : ℕ} (hn : 0 < n) {y : E n} (hy : 1 ≤ ‖y‖) :
    ∃ i : Fin n, radN n < |y i| := by
  by_contra hall
  push Not at hall
  have hsum : ∑ i : Fin n, ‖y i‖ ^ 2 ≤ (n : ℝ) * (radN n) ^ 2 := by
    calc ∑ i : Fin n, ‖y i‖ ^ 2
        ≤ ∑ _i : Fin n, (radN n) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hall i) 2
      _ = (n : ℝ) * (radN n) ^ 2 := by simp
  have hsq : (n : ℝ) * (radN n) ^ 2 = 1 / 4 := by
    unfold radN
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn0)
    have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn0)
    field_simp
    nlinarith
  have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := EuclideanSpace.norm_sq_eq y
  have h1 : (1 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
  linarith

/-- Tensor-product smooth mollifier on `E n`, supported in `Metric.ball 0 1`, with integral `1`. -/
noncomputable def phi (n k : ℕ) (hn : 0 < n) (y : E n) : ℝ :=
  ∏ i : Fin n, rho k (radN n) (radN_pos hn) (y i)

/-- Tensor-product zero-mean kernel `Wvec i` for coordinate `i`. -/
noncomputable def Wvec (n k : ℕ) (hn : 0 < n) (i : Fin n) (y : E n) : ℝ :=
  W1 k (radN n) (radN_pos hn) (y i) *
    ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (y j)

lemma eval_coord_contDiff {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun y : E n => y i) :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff

lemma contDiff_finset_prod_aux {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E n → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun y : E n => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hfun : (fun y : E n => ∏ i ∈ insert a s, f i y) =
        fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma phi_contDiff {n : ℕ} (k : ℕ) (hn : 0 < n) :
    ContDiff ℝ ∞ (phi n k hn) := by
  unfold phi
  exact contDiff_finset_prod_aux Finset.univ _ fun i _ =>
    (rho_contDiff k _ _).comp (eval_coord_contDiff i)

lemma Wvec_contDiff {n : ℕ} (k : ℕ) (hn : 0 < n) (i : Fin n) :
    ContDiff ℝ ∞ (Wvec n k hn i) := by
  unfold Wvec
  refine ((W1_contDiff k _ _).comp (eval_coord_contDiff i)).mul ?_
  exact contDiff_finset_prod_aux (Finset.univ.erase i) _ fun j _ =>
    (rho_contDiff k _ _).comp (eval_coord_contDiff j)

lemma phi_eq_zero_of_one_le_norm {n : ℕ} (k : ℕ) (hn : 0 < n) {y : E n} (hy : 1 ≤ ‖y‖) :
    phi n k hn y = 0 := by
  obtain ⟨i, hi⟩ := exists_coord_gt_radN hn hy
  unfold phi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (rho_eq_zero_of_lt_abs k _ _ hi)

lemma Wvec_eq_zero_of_one_le_norm {n : ℕ} (k : ℕ) (hn : 0 < n) (i : Fin n) {y : E n}
    (hy : 1 ≤ ‖y‖) : Wvec n k hn i y = 0 := by
  obtain ⟨j, hj⟩ := exists_coord_gt_radN hn hy
  unfold Wvec
  by_cases hji : j = i
  · subst hji
    rw [W1_eq_zero_of_lt_abs k _ _ hj, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (rho_eq_zero_of_lt_abs k _ _ hj), mul_zero]

lemma hasCompactSupport_of_vanish_outside_ball {n : ℕ} {g : E n → ℝ} {R : ℝ}
    (hvan : ∀ y : E n, R ≤ ‖y‖ → g y = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) R) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  exact hy (hvan y (le_of_lt (not_le.mp hnot)))

lemma phi_hasCompactSupport {n : ℕ} (k : ℕ) (hn : 0 < n) :
    HasCompactSupport (phi n k hn) :=
  hasCompactSupport_of_vanish_outside_ball (fun _ hy => phi_eq_zero_of_one_le_norm k hn hy)

lemma Wvec_hasCompactSupport {n : ℕ} (k : ℕ) (hn : 0 < n) (i : Fin n) :
    HasCompactSupport (Wvec n k hn i) :=
  hasCompactSupport_of_vanish_outside_ball (fun _ hy => Wvec_eq_zero_of_one_le_norm k hn i hy)

/-- Integral of a product function over `EuclideanSpace ℝ (Fin n)`. -/
lemma integral_prod_euclidean {n : ℕ} (g : Fin n → ℝ → ℝ) :
    ∫ y : E n, (∏ i : Fin n, g i (y i)) = ∏ i : Fin n, ∫ u : ℝ, g i u := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  change ∫ y : E n, (fun z : Fin n → ℝ => ∏ i : Fin n, g i (z i))
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm y) = _
  rw [hmp.integral_comp' (g := fun z : Fin n → ℝ => ∏ i : Fin n, g i (z i))]
  exact MeasureTheory.integral_fintype_prod_eq_prod g

lemma phi_integral {n : ℕ} (k : ℕ) (hn : 0 < n) :
    ∫ y : E n, phi n k hn y = 1 := by
  unfold phi
  rw [integral_prod_euclidean]
  simp [rho_integral]

lemma Wvec_integral_zero {n : ℕ} (k : ℕ) (hn : 0 < n) (i : Fin n) :
    ∫ y : E n, Wvec n k hn i y = 0 := by
  have hprod : Wvec n k hn i = fun y =>
      ∏ j : Fin n, (fun j u => if j = i then W1 k (radN n) (radN_pos hn) u
        else rho k (radN n) (radN_pos hn) u) j (y j) := by
    ext y
    unfold Wvec
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  rw [integral_prod_euclidean (g := fun j u =>
    if j = i then W1 k (radN n) (radN_pos hn) u else rho k (radN n) (radN_pos hn) u)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [W1_integral_zero]

/-- Rescaled kernel `dilate n g τ y = τ^(-n) * g (τ⁻¹ • y)`. -/
noncomputable def dilate (n : ℕ) (g : E n → ℝ) (τ : ℝ) (y : E n) : ℝ :=
  (τ ^ n)⁻¹ * g (τ⁻¹ • y)

lemma dilate_contDiff {n : ℕ} {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (τ : ℝ) :
    ContDiff ℝ ∞ (dilate n g τ) :=
  contDiff_const.mul (hg.comp (contDiff_id.const_smul τ⁻¹))

lemma dilate_eq_zero_of_le_norm {n : ℕ} {g : E n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hvan : ∀ y : E n, 1 ≤ ‖y‖ → g y = 0) {y : E n} (hy : τ ≤ ‖y‖) :
    dilate n g τ y = 0 := by
  unfold dilate
  have h1 : 1 ≤ ‖τ⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    exact (one_le_inv_mul₀ hτ).mpr hy
  rw [hvan _ h1, mul_zero]

lemma dilate_integral {n : ℕ} (g : E n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : E n, dilate n g τ y = ∫ y : E n, g y := by
  unfold dilate
  rw [integral_const_mul, Measure.integral_comp_smul]
  have hfr : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  rw [hfr, inv_pow, inv_inv, abs_of_pos (pow_pos hτ n), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hτ n)), one_mul]

/-- Partial derivative along coordinate `i` of a differentiable function. -/
lemma coordDeriv_cons_eq_deriv {n : ℕ} (i : Fin n) (L : List (Fin n)) (g : E n → ℝ) (y : E n)
    (hdiff : DifferentiableAt ℝ (coordDeriv L g) y) :
    coordDeriv (i :: L) g y =
      deriv (fun t : ℝ => coordDeriv L g (y + t • EuclideanSpace.single i 1)) 0 := by
  simp only [coordDeriv]
  have hline : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)) |>.const_add y
  have hdiff0 : HasFDerivAt (coordDeriv L g) (fderiv ℝ (coordDeriv L g) y)
      (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  exact (hdiff0.comp_hasDerivAt 0 hline).deriv.symm

lemma coordDeriv_contDiff {n : ℕ} :
    ∀ (L : List (Fin n)) {g : E n → ℝ},
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ (coordDeriv L g)
  | [], _, hg => hg
  | i :: L, g, hg => by
    have hL := coordDeriv_contDiff L hg
    simp only [coordDeriv]
    exact (hL.fderiv_right (by simp)).clm_apply contDiff_const

/-- `coordDeriv` of a product function along repeated coordinate `i`. -/
lemma coordDeriv_replicate_prod {n : ℕ} (i : Fin n) (a : ℝ → ℝ) (b : Fin n → ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ∀ j, ContDiff ℝ ∞ (b j)) :
    ∀ m : ℕ, coordDeriv (List.replicate m i)
      (fun y : E n => a (y i) * ∏ j ∈ Finset.univ.erase i, b j (y j)) =
      fun y : E n => (deriv^[m] a) (y i) * ∏ j ∈ Finset.univ.erase i, b j (y j) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    ext y
    have hcd_m : ContDiff ℝ ∞
        (coordDeriv (List.replicate m i)
          (fun y : E n => a (y i) * ∏ j ∈ Finset.univ.erase i, b j (y j))) := by
      refine coordDeriv_contDiff _ ?_
      exact (ha.comp (eval_coord_contDiff i)).mul
        (contDiff_finset_prod_aux (Finset.univ.erase i) _ fun j _ =>
          (hb j).comp (eval_coord_contDiff j))
    rw [coordDeriv_cons_eq_deriv i _ _ y (hcd_m.differentiable (by simp) y), ih]
    have hfun : (fun t : ℝ => (deriv^[m] a) ((y + t • EuclideanSpace.single i (1 : ℝ)) i) *
        ∏ j ∈ Finset.univ.erase i, b j ((y + t • EuclideanSpace.single i (1 : ℝ)) j)) =
      (fun t : ℝ => (deriv^[m] a) (y i + t) * ∏ j ∈ Finset.univ.erase i, b j (y j)) := by
      ext t
      have hi : (y + t • EuclideanSpace.single i (1 : ℝ)) i = y i + t := by simp
      rw [hi]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjv : (y + t • EuclideanSpace.single i (1 : ℝ)) j = y j := by
        simp [hji]
      rw [hjv]
    rw [hfun]
    have hda : ContDiff ℝ ∞ (deriv^[m] a) := by
      clear ih hcd_m hfun
      induction m with
      | zero => exact ha
      | succ m' ihm =>
        rw [Function.iterate_succ_apply']
        exact (contDiff_infty_iff_deriv.mp ihm).2
    have hd : HasDerivAt (fun t : ℝ => (deriv^[m] a) (y i + t))
        (deriv (deriv^[m] a) (y i)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have h2 := (hda.differentiable (by simp) (y i + 0)).hasDerivAt.comp 0 h1
      simpa [Function.comp_def] using h2
    rw [(hd.mul_const _).deriv, Function.iterate_succ_apply']

/-- Exact scaling of `coordDeriv` under `dilate`. -/
lemma coordDeriv_dilate {n : ℕ} :
    ∀ (L : List (Fin n)) {g : E n → ℝ} (_hg : ContDiff ℝ ∞ g) {τ : ℝ} (_hτ : 0 < τ),
      coordDeriv L (dilate n g τ) = fun y => τ ^ (-(L.length : ℤ)) * dilate n (coordDeriv L g) τ y
  | [], _, _, _, _ => by ext y; simp [coordDeriv]
  | i :: L, g, hg, τ, hτ => by
    have ih := coordDeriv_dilate L hg hτ
    have hcd_L : ContDiff ℝ ∞ (coordDeriv L (dilate n g τ)) :=
      coordDeriv_contDiff L (dilate_contDiff hg τ)
    ext y
    rw [coordDeriv_cons_eq_deriv i L (dilate n g τ) y (hcd_L.differentiable (by simp) y), ih]
    have hcd_gL : ContDiff ℝ ∞ (coordDeriv L g) := coordDeriv_contDiff L hg
    have h1 : HasDerivAt (fun t : ℝ => τ⁻¹ • (y + t • EuclideanSpace.single i (1 : ℝ)))
        (τ⁻¹ • EuclideanSpace.single i (1 : ℝ)) 0 := by
      have hadd : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)) |>.const_add y
      exact hadd.const_smul τ⁻¹
    have hdiff0 : HasFDerivAt (coordDeriv L g) (fderiv ℝ (coordDeriv L g) (τ⁻¹ • y))
        (τ⁻¹ • (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
      simpa using (hcd_gL.differentiable (by simp) (τ⁻¹ • y)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => coordDeriv L g (τ⁻¹ • (y + t • EuclideanSpace.single i (1 : ℝ))))
        (fderiv ℝ (coordDeriv L g) (τ⁻¹ • y) (τ⁻¹ • EuclideanSpace.single i (1 : ℝ))) 0 :=
      hdiff0.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt
        (fun t : ℝ => τ ^ (-(L.length : ℤ)) * ((τ ^ n)⁻¹ *
          coordDeriv L g (τ⁻¹ • (y + t • EuclideanSpace.single i (1 : ℝ)))))
        (τ ^ (-(L.length : ℤ)) * ((τ ^ n)⁻¹ *
          fderiv ℝ (coordDeriv L g) (τ⁻¹ • y) (τ⁻¹ • EuclideanSpace.single i (1 : ℝ)))) 0 :=
      (h2.const_mul _).const_mul _
    change deriv (fun t : ℝ => τ ^ (-(L.length : ℤ)) * ((τ ^ n)⁻¹ *
        coordDeriv L g (τ⁻¹ • (y + t • EuclideanSpace.single i (1 : ℝ))))) 0 = _
    rw [h3.deriv, map_smul, smul_eq_mul]
    simp only [dilate, coordDeriv, List.length_cons]
    have hpow : τ ^ (-((L.length + 1 : ℕ) : ℤ)) = τ ^ (-(L.length : ℤ)) * τ⁻¹ := by
      have hne : τ ≠ 0 := ne_of_gt hτ
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hne, zpow_neg_one]
    rw [hpow]
    ring

/-- Exact scale-derivative identity for `dilate n (phi n k hn) τ y`! -/
lemma hasDerivAt_dilate_phi {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {τ : ℝ} (hτ : 0 < τ) (y : E n) :
    HasDerivAt (fun t : ℝ => dilate n (phi n k hn) t y)
      (τ ^ (k - 1) * ∑ i : Fin n, coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) τ) y) τ := by
  have hfactor : ∀ t : ℝ, 0 < t →
      dilate n (phi n k hn) t y = ∏ i : Fin n, (t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i)) := by
    intro t _ht
    unfold dilate phi
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rfl
  have h1d : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i))
        (τ⁻¹ ^ 2 * psi k (radN n) (radN_pos hn) (τ⁻¹ * y i)) τ := by
    intro i
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv (ne_of_gt hτ)
    have harg : HasDerivAt (fun t : ℝ => t⁻¹ * y i) (-(τ ^ 2)⁻¹ * y i) τ := hinv.mul_const (y i)
    have hrho : HasDerivAt (fun t : ℝ => rho k (radN n) (radN_pos hn) (t⁻¹ * y i))
        (deriv (rho k (radN n) (radN_pos hn)) (τ⁻¹ * y i) * (-(τ ^ 2)⁻¹ * y i)) τ := by
      simpa [Function.comp_def] using
        ((rho_contDiff k (radN n) (radN_pos hn)).differentiable (by simp) (τ⁻¹ * y i)).hasDerivAt.comp τ harg
    refine (hinv.mul hrho).congr_deriv ?_
    rw [psi_eq_formula]
    have hne : τ ≠ 0 := ne_of_gt hτ
    field_simp
    ring
  have hprod : HasDerivAt
      (fun t : ℝ => ∏ i : Fin n, (t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i)))
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (τ⁻¹ * rho k (radN n) (radN_pos hn) (τ⁻¹ * y j))) *
        (τ⁻¹ ^ 2 * psi k (radN n) (radN_pos hn) (τ⁻¹ * y i))) τ := by
    have hp := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun i (t : ℝ) => t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i))
      (fun i _ => h1d i)
    have hfn : (∏ i : Fin n, fun t : ℝ => t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i)) =
        fun t : ℝ => ∏ i : Fin n, (t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i)) := by
      ext t; simp [Finset.prod_apply]
    rw [hfn] at hp
    simpa [smul_eq_mul] using hp
  have heq_nhds : (fun t : ℝ => dilate n (phi n k hn) t y) =ᶠ[𝓝 τ]
      (fun t : ℝ => ∏ i : Fin n, (t⁻¹ * rho k (radN n) (radN_pos hn) (t⁻¹ * y i))) := by
    filter_upwards [Ioi_mem_nhds hτ] with t ht
    exact hfactor t ht
  refine (hprod.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordDeriv_dilate (List.replicate k i) (Wvec_contDiff k hn i) hτ]
  simp only [List.length_replicate]
  have hcdW : coordDeriv (List.replicate k i) (Wvec n k hn i) =
      fun z => psi k (radN n) (radN_pos hn) (z i) *
        ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (z j) := by
    unfold Wvec
    rw [coordDeriv_replicate_prod i (W1 k (radN n) (radN_pos hn))
      (fun _ => rho k (radN n) (radN_pos hn))
      (W1_contDiff k _ _) (fun _ => rho_contDiff k _ _) k, W1_iterated_deriv]
  rw [hcdW]
  simp only [dilate, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have hne : τ ≠ 0 := ne_of_gt hτ
  have hn1 : τ⁻¹ ^ (n - 1) * τ⁻¹ ^ 2 = τ⁻¹ * (τ ^ n)⁻¹ := by
    rw [inv_pow, inv_pow, ← mul_inv, ← mul_inv, ← pow_add, ← pow_succ']
    congr 1; congr 1; omega
  have hk1 : τ ^ (k - 1) * τ ^ (-(k : ℤ)) = τ⁻¹ := by
    rw [← zpow_natCast τ (k - 1), ← zpow_add₀ hne]
    have he : ((k - 1 : ℕ) : ℤ) + -(k : ℤ) = -1 := by omega
    rw [he, zpow_neg_one]
  calc (τ⁻¹ ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (τ⁻¹ * y j)) *
        (τ⁻¹ ^ 2 * psi k (radN n) (radN_pos hn) (τ⁻¹ * y i))
      = (τ⁻¹ ^ (n - 1) * τ⁻¹ ^ 2) * (psi k (radN n) (radN_pos hn) (τ⁻¹ * y i) *
          ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (τ⁻¹ * y j)) := by ring
    _ = (τ ^ (k - 1) * τ ^ (-(k : ℤ))) * (τ ^ n)⁻¹ *
          (psi k (radN n) (radN_pos hn) (τ⁻¹ * y i) *
            ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (τ⁻¹ * y j)) := by
        rw [hn1, hk1]
    _ = τ ^ (k - 1) * (τ ^ (-(k : ℤ)) * ((τ ^ n)⁻¹ *
          (psi k (radN n) (radN_pos hn) (τ⁻¹ * y i) *
            ∏ j ∈ Finset.univ.erase i, rho k (radN n) (radN_pos hn) (τ⁻¹ * y j)))) := by ring

end MultiDimKernel




section BasicHelpers

lemma nontrivial_E {n : ℕ} (hn : 0 < n) : Nontrivial (E n) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun v : E n => v ⟨0, hn⟩) h
  simp at h0

lemma exists_bound_of_continuous_vanish {n : ℕ} {g : E n → ℝ}
    (hg_cont : Continuous g) (hg_van : ∀ y : E n, 1 ≤ ‖y‖ → g y = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E n, |g y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · have hmem : y ∈ Metric.closedBall (0 : E n) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hb := hM y hmem
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  · rw [hg_van y (le_of_lt (not_le.mp hy)), abs_zero]
    exact le_max_right _ _

lemma exists_bound_of_continuous_hasCompactSupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {g : E n → F}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E n, ‖g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport g
  · exact (hM y hy).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_right _ _

lemma exists_ball_containing_tsupport {n : ℕ} {g : E n → ℝ} (hg_supp : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : E n, R ≤ ‖y‖ → g y = 0 := by
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E n)
  refine ⟨max R 0 + 1, by linarith [le_max_right R 0], fun y hy => ?_⟩
  by_contra hne
  have hmem : y ∈ Metric.closedBall (0 : E n) R := hR (subset_tsupport g hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R 0]

lemma integrable_mul_of_locallyIntegrable_compact {n : ℕ} {h g : E n → ℝ}
    (hh : LocallyIntegrable h volume) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun y => h y * g y) volume := by
  obtain ⟨R, _, hvan⟩ := exists_ball_containing_tsupport hg_supp
  obtain ⟨M, hM0, hMb⟩ := exists_bound_of_continuous_hasCompactSupport hg_cont hg_supp
  have hdom : Integrable ((Metric.closedBall (0 : E n) R).indicator (fun y => M * ‖h y‖)) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact ((hh.integrableOn_isCompact (isCompact_closedBall (0 : E n) R)).norm).const_mul M
  refine hdom.mono' (hh.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Metric.closedBall (0 : E n) R
  · rw [Set.indicator_of_mem hy, norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMb y) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hy]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hvan y (le_of_lt hy), mul_zero, norm_zero]

lemma integrable_mul_reflect_of_locallyIntegrable {n : ℕ} {h g : E n → ℝ}
    (hh : LocallyIntegrable h volume) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (x : E n) :
    Integrable (fun y => h y * g (x - y)) volume := by
  have hg_cont' : Continuous (fun y : E n => g (x - y)) :=
    hg_cont.comp (continuous_const.sub continuous_id)
  have hg_supp' : HasCompactSupport (fun y : E n => g (x - y)) := by
    obtain ⟨R, _, hvan⟩ := exists_ball_containing_tsupport hg_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hlt
    exact hy (hvan (x - y) (le_of_lt (not_le.mp hlt)))
  exact integrable_mul_of_locallyIntegrable_compact hh hg_cont' hg_supp'

lemma continuous_dilate {n : ℕ} {g : E n → ℝ} (hg : Continuous g) (τ : ℝ) :
    Continuous (dilate n g τ) := by
  unfold dilate
  fun_prop

lemma ball_volume_eq {n : ℕ} (hn : 0 < n) (x : E n) {τ : ℝ} (hτ : 0 < τ) :
    volume (Metric.ball x τ) = ENNReal.ofReal (τ ^ n) * volume (Metric.ball (0 : E n) 1) := by
  have : Nontrivial (E n) := nontrivial_E hn
  have h := Measure.addHaar_ball (volume : Measure (E n)) x (le_of_lt hτ)
  rwa [finrank_euclideanSpace_fin] at h

lemma ball_volume_toReal_eq {n : ℕ} (hn : 0 < n) (x : E n) {τ : ℝ} (hτ : 0 < τ) :
    (volume (Metric.ball x τ)).toReal = τ ^ n * (volume (Metric.ball (0 : E n) 1)).toReal := by
  rw [ball_volume_eq hn x hτ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hτ) n)]

lemma real_holderConjugate_of_one_lt {r : ℝ} (hr : 1 < r) :
    Real.HolderConjugate r (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hr, ?_⟩
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Universal `L^r` bound for convolution against a dilated compactly supported kernel. -/
lemma kernel_Lp_bound {n : ℕ} (hn : 0 < n) {g : E n → ℝ}
    (hg_cont : Continuous g) (hg_van : ∀ y : E n, 1 ≤ ‖y‖ → g y = 0)
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), MemLp h (ENNReal.ofReal r) volume →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n g τ (x - y)) volume ∧
        |∫ y, h y * dilate n g τ (x - y)| ≤
          C * τ ^ (-(n : ℝ) / r) * (eLpNorm h (ENNReal.ofReal r) volume).toReal := by
  obtain ⟨M, hM0, hMb⟩ := exists_bound_of_continuous_vanish hg_cont hg_van
  have hvol_fin : volume (Metric.ball (0 : E n) 1) ≠ ⊤ := ne_of_lt measure_ball_lt_top
  rcases eq_or_lt_of_le hr with rfl | hr1
  · refine ⟨M + 1, by linarith, fun h hh τ hτ x => ?_⟩
    have hp1 : ENNReal.ofReal (1 : ℝ) = 1 := ENNReal.ofReal_one
    have hh1 : Integrable h volume := by
      have hh' : MemLp h 1 volume := by rwa [hp1] at hh
      exact memLp_one_iff_integrable.mp hh'
    have hg_d : Continuous (fun y : E n => dilate n g τ (x - y)) :=
      (continuous_dilate hg_cont τ).comp (continuous_const.sub continuous_id)
    have hpt : ∀ y : E n, ‖h y * dilate n g τ (x - y)‖ ≤ (M * (τ ^ n)⁻¹) * ‖h y‖ := fun y => by
      rw [norm_mul, Real.norm_eq_abs (dilate n g τ (x - y))]
      have hd : |dilate n g τ (x - y)| ≤ M * (τ ^ n)⁻¹ := by
        unfold dilate
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hτ n)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMb _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hτ) n))
      calc ‖h y‖ * |dilate n g τ (x - y)|
          ≤ ‖h y‖ * (M * (τ ^ n)⁻¹) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = (M * (τ ^ n)⁻¹) * ‖h y‖ := mul_comm _ _
    have hint : Integrable (fun y => h y * dilate n g τ (x - y)) volume :=
      (hh1.norm.const_mul (M * (τ ^ n)⁻¹)).mono'
        (hh1.aestronglyMeasurable.mul hg_d.aestronglyMeasurable)
        (Filter.Eventually.of_forall hpt)
    refine ⟨hint, ?_⟩
    have hnorm : ∫ y, ‖h y‖ = (eLpNorm h 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hh1,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    have hpow : τ ^ (-(n : ℝ) / 1) = (τ ^ n)⁻¹ := by
      rw [div_one, Real.rpow_neg (le_of_lt hτ), Real.rpow_natCast]
    calc |∫ y, h y * dilate n g τ (x - y)|
        ≤ ∫ y, ‖h y * dilate n g τ (x - y)‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => h y * dilate n g τ (x - y))
      _ ≤ ∫ y, (M * (τ ^ n)⁻¹) * ‖h y‖ :=
          integral_mono hint.norm (hh1.norm.const_mul _) hpt
      _ = (M * (τ ^ n)⁻¹) * ∫ y, ‖h y‖ := integral_const_mul _ _
      _ = M * τ ^ (-(n : ℝ) / 1) * (eLpNorm h (ENNReal.ofReal 1) volume).toReal := by
          rw [hp1, hnorm, hpow]
      _ ≤ (M + 1) * τ ^ (-(n : ℝ) / 1) * (eLpNorm h (ENNReal.ofReal 1) volume).toReal := by
          have h1 : 0 ≤ τ ^ (-(n : ℝ) / 1) := Real.rpow_nonneg (le_of_lt hτ) _
          have h2 : 0 ≤ (eLpNorm h (ENNReal.ofReal 1) volume).toReal := ENNReal.toReal_nonneg
          nlinarith [mul_nonneg h1 h2]
  · set r' : ℝ := r / (r - 1)
    have hconj : Real.HolderConjugate r r' := real_holderConjugate_of_one_lt hr1
    have hr_pos : 0 < r := by linarith
    have hr'_pos : 0 < r' := by dsimp [r']; positivity
    set V1 : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal
    have hV1_nonneg : 0 ≤ V1 := ENNReal.toReal_nonneg
    refine ⟨M * V1 ^ (1 / r') + 1, by positivity, fun h hh τ hτ x => ?_⟩
    have hg_d : Continuous (fun y : E n => dilate n g τ (x - y)) :=
      (continuous_dilate hg_cont τ).comp (continuous_const.sub continuous_id)
    have hker_enorm : ∀ y : E n, ‖dilate n g τ (x - y)‖ₑ ≤
        (Metric.ball x τ).indicator (fun _ => ENNReal.ofReal (M * (τ ^ n)⁻¹)) y := by
      intro y
      by_cases hy : y ∈ Metric.ball x τ
      · rw [Set.indicator_of_mem hy, Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        unfold dilate
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hτ n)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMb _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hτ) n))
      · rw [Set.indicator_of_notMem hy]
        have hle : τ ≤ ‖x - y‖ := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
          exact hy
        rw [dilate_eq_zero_of_le_norm hτ hg_van hle, enorm_zero]
    have hker_lp : (∫⁻ y, ‖dilate n g τ (x - y)‖ₑ ^ r') ^ (1 / r') ≤
        ENNReal.ofReal (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := by
      have h1 : ∫⁻ y, ‖dilate n g τ (x - y)‖ₑ ^ r' ≤
          ENNReal.ofReal (M * (τ ^ n)⁻¹) ^ r' * volume (Metric.ball x τ) := by
        calc ∫⁻ y, ‖dilate n g τ (x - y)‖ₑ ^ r'
            ≤ ∫⁻ y, ((Metric.ball x τ).indicator (fun _ => ENNReal.ofReal (M * (τ ^ n)⁻¹)) y) ^ r' := by
              refine lintegral_mono fun y => ENNReal.rpow_le_rpow (hker_enorm y) (le_of_lt hr'_pos)
          _ = ∫⁻ y, (Metric.ball x τ).indicator (fun _ => ENNReal.ofReal (M * (τ ^ n)⁻¹) ^ r') y := by
              refine lintegral_congr fun y => ?_
              by_cases hy : y ∈ Metric.ball x τ
              · simp [Set.indicator_of_mem hy]
              · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hr'_pos]
          _ = ENNReal.ofReal (M * (τ ^ n)⁻¹) ^ r' * volume (Metric.ball x τ) := by
              rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      calc (∫⁻ y, ‖dilate n g τ (x - y)‖ₑ ^ r') ^ (1 / r')
          ≤ (ENNReal.ofReal (M * (τ ^ n)⁻¹) ^ r' * volume (Metric.ball x τ)) ^ (1 / r') :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ENNReal.ofReal (M * (τ ^ n)⁻¹) * (volume (Metric.ball x τ)) ^ (1 / r') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel (ne_of_gt hr'_pos), ENNReal.rpow_one]
        _ = ENNReal.ofReal (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := by
            rw [ball_volume_eq hn x hτ,
              ← ENNReal.ofReal_toReal hvol_fin,
              ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hτ) n)]
            change ENNReal.ofReal (M * (τ ^ n)⁻¹) * ENNReal.ofReal (τ ^ n * V1) ^ (1 / r') = _
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hτ) n) hV1_nonneg)
                (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg hM0 (inv_nonneg.mpr (pow_nonneg (le_of_lt hτ) n)))]
            congr 1
            rw [Real.mul_rpow (pow_nonneg (le_of_lt hτ) n) hV1_nonneg]
            have hτ_pow : (τ ^ n)⁻¹ * (τ ^ n) ^ (1 / r') = τ ^ (-(n : ℝ) / r) := by
              have hinv : (τ ^ n)⁻¹ = τ ^ (-(n : ℝ)) := by
                rw [Real.rpow_neg (le_of_lt hτ), Real.rpow_natCast]
              have hpow2 : (τ ^ n) ^ (1 / r') = τ ^ ((n : ℝ) * (1 / r')) := by
                rw [← Real.rpow_natCast τ n, ← Real.rpow_mul (le_of_lt hτ)]
              rw [hinv, hpow2, ← Real.rpow_add hτ]
              congr 1
              have hsum : 1 / r + 1 / r' = 1 := by
                dsimp [r']
                have hr0 : r ≠ 0 := by linarith
                have hr1' : r - 1 ≠ 0 := by linarith
                field_simp; ring
              have h1sub : -(1 : ℝ) + 1 / r' = -(1 / r) := by linarith
              calc -(n : ℝ) + (n : ℝ) * (1 / r') = (n : ℝ) * (-1 + 1 / r') := by ring
                _ = (n : ℝ) * (-(1 / r)) := by rw [h1sub]
                _ = -(n : ℝ) / r := by ring
            calc M * (τ ^ n)⁻¹ * ((τ ^ n) ^ (1 / r') * V1 ^ (1 / r'))
                = M * V1 ^ (1 / r') * ((τ ^ n)⁻¹ * (τ ^ n) ^ (1 / r')) := by ring
              _ = M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r) := by rw [hτ_pow]
    have hholder : ∫⁻ y, ‖h y * dilate n g τ (x - y)‖ₑ ≤
        eLpNorm h (ENNReal.ofReal r) volume *
          ENNReal.ofReal (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := by
      have hmul : (fun y => ‖h y * dilate n g τ (x - y)‖ₑ) =
          (fun y => ‖h y‖ₑ) * (fun y => ‖dilate n g τ (x - y)‖ₑ) := by
        ext y; simp [enorm_mul]
      rw [hmul]
      have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        hh.aestronglyMeasurable.enorm hg_d.aestronglyMeasurable.enorm
      have hp_eq : (∫⁻ y, ‖h y‖ₑ ^ r) ^ (1 / r) = eLpNorm h (ENNReal.ofReal r) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr_pos]) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (le_of_lt hr_pos)]
      rw [hp_eq] at hle
      exact hle.trans (by gcongr)
    have hfin : ∫⁻ y, ‖h y * dilate n g τ (x - y)‖ₑ < ⊤ :=
      lt_of_le_of_lt hholder (ENNReal.mul_lt_top hh.eLpNorm_lt_top ENNReal.ofReal_lt_top)
    have hint : Integrable (fun y => h y * dilate n g τ (x - y)) volume :=
      ⟨hh.aestronglyMeasurable.mul hg_d.aestronglyMeasurable, hfin⟩
    refine ⟨hint, ?_⟩
    have hreal : ∫ y, ‖h y * dilate n g τ (x - y)‖ ≤
        (eLpNorm h (ENNReal.ofReal r) volume).toReal *
          (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := by
      have h1 : ENNReal.ofReal (∫ y, ‖h y * dilate n g τ (x - y)‖) ≤
          eLpNorm h (ENNReal.ofReal r) volume *
            ENNReal.ofReal (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := by
        rw [ofReal_integral_norm_eq_lintegral_enorm hint]
        exact hholder
      have h2 := ENNReal.toReal_mono
        (ne_of_lt (ENNReal.mul_lt_top hh.eLpNorm_lt_top ENNReal.ofReal_lt_top)) h1
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at h2
      exact h2
    calc |∫ y, h y * dilate n g τ (x - y)|
        ≤ ∫ y, ‖h y * dilate n g τ (x - y)‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => h y * dilate n g τ (x - y))
      _ ≤ (eLpNorm h (ENNReal.ofReal r) volume).toReal *
            (M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r)) := hreal
      _ = M * V1 ^ (1 / r') * τ ^ (-(n : ℝ) / r) *
            (eLpNorm h (ENNReal.ofReal r) volume).toReal := by ring
      _ ≤ (M * V1 ^ (1 / r') + 1) * τ ^ (-(n : ℝ) / r) *
            (eLpNorm h (ENNReal.ofReal r) volume).toReal := by
          have h1 : 0 ≤ τ ^ (-(n : ℝ) / r) := Real.rpow_nonneg (le_of_lt hτ) _
          have h2 : 0 ≤ (eLpNorm h (ENNReal.ofReal r) volume).toReal := ENNReal.toReal_nonneg
          nlinarith [mul_nonneg h1 h2]

/-- Universal BMO bound for convolution against a zero-mean dilated compactly supported kernel. -/
lemma kernel_bmo_bound {n : ℕ} (hn : 0 < n) {g : E n → ℝ}
    (hg_cont : Continuous g) (hg_van : ∀ y : E n, 1 ≤ ‖y‖ → g y = 0)
    (hg_zero : ∫ y : E n, g y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), LocallyIntegrable h volume → bmo h < ⊤ →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n g τ (x - y)) volume ∧
        |∫ y, h y * dilate n g τ (x - y)| ≤ C * (bmo h).toReal := by
  obtain ⟨M, hM0, hMb⟩ := exists_bound_of_continuous_vanish hg_cont hg_van
  set V1 : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal
  have hV1_nonneg : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨M * V1 + 1, by positivity, fun h hh hbmo τ hτ x => ?_⟩
  have hg_d_cont : Continuous (dilate n g τ) := continuous_dilate hg_cont τ
  have hg_d_supp : HasCompactSupport (dilate n g τ) :=
    hasCompactSupport_of_vanish_outside_ball (fun _ hy => dilate_eq_zero_of_le_norm hτ hg_van hy)
  have hint : Integrable (fun y => h y * dilate n g τ (x - y)) volume :=
    integrable_mul_reflect_of_locallyIntegrable hh hg_d_cont hg_d_supp x
  refine ⟨hint, ?_⟩
  set c : ℝ := ⨍ y in Metric.ball x τ, h y
  have hint_c : Integrable (fun y => c * dilate n g τ (x - y)) volume :=
    integrable_mul_reflect_of_locallyIntegrable (locallyIntegrable_const c) hg_d_cont hg_d_supp x
  have hzero_c : ∫ y, c * dilate n g τ (x - y) = 0 := by
    rw [integral_const_mul, integral_sub_left_eq_self (dilate n g τ) volume x,
      dilate_integral g hτ, hg_zero, mul_zero]
  have hsub : ∫ y, h y * dilate n g τ (x - y) =
      ∫ y in Metric.ball x τ, (h y - c) * dilate n g τ (x - y) := by
    have h1 : ∫ y, h y * dilate n g τ (x - y) =
        ∫ y, (h y - c) * dilate n g τ (x - y) := by
      have hfun : (fun y => (h y - c) * dilate n g τ (x - y)) =
          fun y => h y * dilate n g τ (x - y) - c * dilate n g τ (x - y) := by
        ext y; ring
      rw [hfun, integral_sub hint hint_c, hzero_c, sub_zero]
    rw [h1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hle : τ ≤ ‖x - y‖ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      exact hy
    rw [dilate_eq_zero_of_le_norm hτ hg_van hle, mul_zero]
  have hsub_int : IntegrableOn (fun y => (h y - c) * dilate n g τ (x - y)) (Metric.ball x τ) volume := by
    have hfun : (fun y => (h y - c) * dilate n g τ (x - y)) =
        fun y => h y * dilate n g τ (x - y) - c * dilate n g τ (x - y) := by
      ext y; ring
    rw [hfun]
    exact (hint.sub hint_c).integrableOn
  have hhc_int : IntegrableOn (fun y => |h y - c|) (Metric.ball x τ) volume := by
    have h1 : IntegrableOn h (Metric.ball x τ) volume :=
      (hh.integrableOn_isCompact (isCompact_closedBall x τ)).mono_set Metric.ball_subset_closedBall
    have h2 : IntegrableOn (fun _ => c) (Metric.ball x τ) volume :=
      integrableOn_const (hs := ne_of_lt measure_ball_lt_top)
    exact (h1.sub h2).norm
  have hpt : ∀ y ∈ Metric.ball x τ,
      ‖(h y - c) * dilate n g τ (x - y)‖ ≤ (M * (τ ^ n)⁻¹) * |h y - c| := fun y _ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hd : |dilate n g τ (x - y)| ≤ M * (τ ^ n)⁻¹ := by
      unfold dilate
      rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hτ n)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMb _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hτ) n))
    calc |h y - c| * |dilate n g τ (x - y)|
        ≤ |h y - c| * (M * (τ ^ n)⁻¹) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = (M * (τ ^ n)⁻¹) * |h y - c| := mul_comm _ _
  have havg_eq : ∫ y in Metric.ball x τ, |h y - c| =
      (volume (Metric.ball x τ)).toReal * (⨍ y in Metric.ball x τ, |h y - c|) := by
    rw [setAverage_eq, smul_eq_mul, Measure.real_def]
    have hvol_pos : 0 < (volume (Metric.ball x τ)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hτ))
        (ne_of_lt measure_ball_lt_top)
    field_simp [ne_of_gt hvol_pos]
  have hbmo_le : ⨍ y in Metric.ball x τ, |h y - c| ≤ (bmo h).toReal := by
    have hle : ENNReal.ofReal (⨍ y in Metric.ball x τ, |h y - c|) ≤ bmo h := by
      unfold bmo
      exact le_iSup₂_of_le x ⟨τ, hτ⟩ le_rfl
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hbmo)).mp hle
  have hτ_cancel : (τ ^ n)⁻¹ * (volume (Metric.ball x τ)).toReal = V1 := by
    rw [ball_volume_toReal_eq hn x hτ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hτ n)),
      one_mul]
  calc |∫ y, h y * dilate n g τ (x - y)|
      = |∫ y in Metric.ball x τ, (h y - c) * dilate n g τ (x - y)| := by rw [hsub]
    _ ≤ ∫ y in Metric.ball x τ, ‖(h y - c) * dilate n g τ (x - y)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Metric.ball x τ))
            (fun y => (h y - c) * dilate n g τ (x - y))
    _ ≤ ∫ y in Metric.ball x τ, (M * (τ ^ n)⁻¹) * |h y - c| :=
        setIntegral_mono_on hsub_int.norm (hhc_int.const_mul _) measurableSet_ball hpt
    _ = (M * (τ ^ n)⁻¹) * ∫ y in Metric.ball x τ, |h y - c| := integral_const_mul _ _
    _ = M * ((τ ^ n)⁻¹ * (volume (Metric.ball x τ)).toReal) *
          (⨍ y in Metric.ball x τ, |h y - c|) := by rw [havg_eq]; ring
    _ = M * V1 * (⨍ y in Metric.ball x τ, |h y - c|) := by rw [hτ_cancel]
    _ ≤ M * V1 * (bmo h).toReal := mul_le_mul_of_nonneg_left hbmo_le (mul_nonneg hM0 hV1_nonneg)
    _ ≤ (M * V1 + 1) * (bmo h).toReal := by
        nlinarith [ENNReal.toReal_nonneg (a := bmo h)]

end BasicHelpers

section WeakIBP

/-- Schwarz symmetry: swapping two adjacent coordinate derivatives on a `C^∞` function. -/
lemma coordDeriv_swap {n : ℕ} (i j : Fin n) (L : List (Fin n)) {g : E n → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    coordDeriv (i :: j :: L) g = coordDeriv (j :: i :: L) g := by
  have hL : ContDiff ℝ ∞ (coordDeriv L g) := coordDeriv_contDiff L hg
  ext x
  have heq : ∀ a b : Fin n,
      coordDeriv (a :: b :: L) g x =
        fderiv ℝ (fderiv ℝ (coordDeriv L g)) x (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1) := by
    intro a b
    simp only [coordDeriv]
    have hf1 : HasFDerivAt (fderiv ℝ (coordDeriv L g))
        (fderiv ℝ (fderiv ℝ (coordDeriv L g)) x) x :=
      ((hL.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    have happ := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
      x hf1
    have hfun : (fun z => fderiv ℝ (coordDeriv L g) z (EuclideanSpace.single b 1)) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘
          (fderiv ℝ (coordDeriv L g)) := rfl
    rw [hfun, happ.fderiv]
    rfl
  rw [heq i j, heq j i]
  have hsymm : IsSymmSndFDerivAt ℝ (coordDeriv L g) x :=
    hL.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  exact hsymm.eq _ _

/-- Coordinate derivatives of `C^∞` functions are invariant under permutations of the index list. -/
lemma coordDeriv_perm {n : ℕ} {L₁ L₂ : List (Fin n)} (hp : L₁.Perm L₂) {g : E n → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    coordDeriv L₁ g = coordDeriv L₂ g := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    simp only [coordDeriv, ih]
  | swap a b L =>
    exact coordDeriv_swap b a L hg
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

/-- Appending two lists of coordinate derivatives equals composing them. -/
lemma coordDeriv_append {n : ℕ} :
    ∀ (L₁ L₂ : List (Fin n)) (g : E n → ℝ),
      coordDeriv (L₁ ++ L₂) g = coordDeriv L₁ (coordDeriv L₂ g)
  | [], _, _ => rfl
  | i :: L₁, L₂, g => by
    simp only [List.cons_append, coordDeriv, coordDeriv_append L₁ L₂ g]

/-- Canonical sorted list of coordinate indices corresponding to a multi-index `μ`. -/
def sortedList {n k : ℕ} (μ : Fin n → Fin (k + 1)) : List (Fin n) :=
  (List.ofFn fun i : Fin n => i).flatMap fun i => List.replicate (μ i).val i

/-- Multi-index counting occurrences of each coordinate in `L` of length `k`. -/
def muOf {n k : ℕ} (L : List (Fin n)) (hL : L.length = k) : Fin n → Fin (k + 1) :=
  fun i => ⟨L.count i, by have := List.count_le_length (a := i) (l := L); omega⟩

lemma count_flatMap_replicate {n k : ℕ} (μ : Fin n → Fin (k + 1)) (j : Fin n) :
    (sortedList μ).count j = (μ j).val := by
  unfold sortedList
  rw [List.count_flatMap, List.map_ofFn]
  change (List.ofFn fun i : Fin n => (List.replicate (μ i).val i).count j).sum = (μ j).val
  rw [List.sum_ofFn]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [List.count_replicate, beq_false_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma sortedList_perm {n k : ℕ} (L : List (Fin n)) (hL : L.length = k) :
    (sortedList (muOf L hL)).Perm L := by
  rw [List.perm_iff_count]
  intro j
  rw [count_flatMap_replicate]
  rfl

lemma sortedList_length {n k : ℕ} (L : List (Fin n)) (hL : L.length = k) :
    (sortedList (muOf L hL)).length = k :=
  (sortedList_perm L hL).length_eq.trans hL

lemma sum_muOf {n k : ℕ} (L : List (Fin n)) (hL : L.length = k) :
    (∑ i : Fin n, (muOf L hL i : ℕ)) = k := by
  have h1 : (sortedList (muOf L hL)).length = ∑ i : Fin n, (muOf L hL i : ℕ) := by
    unfold sortedList
    rw [List.length_flatMap, List.map_ofFn]
    change (List.ofFn fun i : Fin n => (List.replicate (muOf L hL i).val i).length).sum = _
    simp [List.sum_ofFn]
  rw [← h1, sortedList_length L hL]

lemma bmo_sortedList_le_derivBMO {n k : ℕ} (D : DerivativeData n) (L : List (Fin n))
    (hL : L.length = k) :
    bmo (D (sortedList (muOf L hL))) ≤ derivBMO k D := by
  unfold derivBMO
  have hmem : muOf L hL ∈ Finset.univ.filter (fun μ : Fin n → Fin (k + 1) => (∑ i, (μ i : ℕ)) = k) := by
    simp [sum_muOf L hL]
  exact Finset.single_le_sum (f := fun μ : Fin n → Fin (k + 1) => bmo (D (sortedList μ)))
    (fun _ _ => bot_le) hmem

lemma abs_D_le_derivTensorNorm {n k : ℕ} (D : DerivativeData n) (L : List (Fin n))
    (hL : L.length = k) (y : E n) :
    |D L y| ≤ derivTensorNorm k D y := by
  unfold derivTensorNorm
  let idx : Fin k → Fin n := fun j => L.get (Fin.cast hL.symm j)
  have hof : List.ofFn idx = L := by
    apply List.ext_getElem
    · simp [hL]
    · intro i hi1 hi2
      simp [idx]
  have hle : (D L y) ^ 2 ≤ ∑ indices : Fin k → Fin n, (D (List.ofFn indices) y) ^ 2 := by
    rw [← hof]
    exact Finset.single_le_sum (f := fun indices : Fin k → Fin n => (D (List.ofFn indices) y) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

lemma eLpNorm_D_le_derivTensorNorm {n k : ℕ} (D : DerivativeData n) (L : List (Fin n))
    (hL : L.length = k) (p : ℝ≥0∞) :
    eLpNorm (D L) p volume ≤ eLpNorm (derivTensorNorm k D) p volume :=
  eLpNorm_mono_real fun y => by
    simpa [Real.norm_eq_abs] using abs_D_le_derivTensorNorm D L hL y

/-- Coordinate derivatives of `y ↦ g (x - y)` acquire the factor `(-1)^|L|`. -/
lemma coordDeriv_reflect {n : ℕ} :
    ∀ (L : List (Fin n)) {g : E n → ℝ} (_hg : ContDiff ℝ ∞ g) (x y : E n),
      coordDeriv L (fun z => g (x - z)) y = (-1 : ℝ) ^ L.length * coordDeriv L g (x - y)
  | [], _, _, _, _ => by simp [coordDeriv]
  | i :: L, g, hg, x, y => by
    have hcd_L : ContDiff ℝ ∞ (coordDeriv L (fun z => g (x - z))) :=
      coordDeriv_contDiff L (hg.comp (contDiff_const.sub contDiff_id))
    rw [coordDeriv_cons_eq_deriv i L _ y (hcd_L.differentiable (by simp) y)]
    have hfun : (fun t : ℝ => coordDeriv L (fun z => g (x - z))
          (y + t • EuclideanSpace.single i 1)) =
        fun t : ℝ => (-1 : ℝ) ^ L.length * coordDeriv L g ((x - y) + (-t) • EuclideanSpace.single i 1) := by
      ext t
      rw [coordDeriv_reflect L hg x (y + t • EuclideanSpace.single i 1)]
      congr 2
      rw [neg_smul]
      abel
    rw [hfun]
    have hcd_gL : ContDiff ℝ ∞ (coordDeriv L g) := coordDeriv_contDiff L hg
    have hline : HasDerivAt (fun t : ℝ => (x - y) + (-t) • EuclideanSpace.single i (1 : ℝ))
        (-(EuclideanSpace.single i (1 : ℝ))) 0 := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have hsm := hneg.smul_const (EuclideanSpace.single i (1 : ℝ))
      simpa using hsm.const_add (x - y)
    have hdiff0 : HasFDerivAt (coordDeriv L g) (fderiv ℝ (coordDeriv L g) (x - y))
        ((x - y) + (-(0 : ℝ)) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using (hcd_gL.differentiable (by simp) (x - y)).hasFDerivAt
    have hd : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ L.length * coordDeriv L g ((x - y) + (-t) • EuclideanSpace.single i 1))
        ((-1 : ℝ) ^ L.length * fderiv ℝ (coordDeriv L g) (x - y) (-(EuclideanSpace.single i (1 : ℝ)))) 0 :=
      (hdiff0.comp_hasDerivAt 0 hline).const_mul ((-1 : ℝ) ^ L.length)
    rw [hd.deriv, map_neg]
    simp only [coordDeriv, List.length_cons, pow_succ]
    ring

/-- Weak integration by parts against reflected `C_c^∞` test functions, landing on `sortedList`. -/
lemma weak_ibp_reflect {n k : ℕ} {f : E n → ℝ} {D : DerivativeData n}
    (hD : HasWeakDerivatives k f D) (L : List (Fin n)) (hL : L.length = k)
    {g : E n → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (x : E n) :
    ∫ y, f y * coordDeriv L g (x - y) =
      ∫ y, D (sortedList (muOf L hL)) y * g (x - y) := by
  let φ : E n → ℝ := fun y => g (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := hg_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    obtain ⟨R, _, hvan⟩ := exists_ball_containing_tsupport hg_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hlt
    exact hy (hvan (x - y) (le_of_lt (not_le.mp hlt)))
  have hL' : (sortedList (muOf L hL)).length = k := sortedList_length L hL
  have hibp := (hD (sortedList (muOf L hL)) hL').2 φ hφ_cd hφ_supp
  have hperm : coordDeriv (sortedList (muOf L hL)) φ = coordDeriv L φ :=
    coordDeriv_perm (sortedList_perm L hL) hφ_cd
  rw [hperm] at hibp
  have hrefl : (fun y => f y * coordDeriv L φ y) =
      fun y => (-1 : ℝ) ^ k * (f y * coordDeriv L g (x - y)) := by
    ext y
    dsimp [φ]
    rw [coordDeriv_reflect L hg_cd x y, hL]
    ring
  rw [hrefl, integral_const_mul] at hibp
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  rw [hibp, ← mul_assoc, hsign, one_mul]

end WeakIBP

section ConvolutionDerivatives

/-- Convolution `conv f g x = ∫ y, f y * g (x - y)`. -/
noncomputable def conv {n : ℕ} (f g : E n → ℝ) (x : E n) : ℝ :=
  ∫ y : E n, f y * g (x - y)

/-- Mollification of `f` at scale `τ > 0` with the vanishing-moment kernel `phi n k hn`. -/
noncomputable def mollify (n k : ℕ) (hn : 0 < n) (f : E n → ℝ) (τ : ℝ) : E n → ℝ :=
  conv f (dilate n (phi n k hn) τ)

lemma hasCompactSupport_fderiv_of_hasCompactSupport {n : ℕ} {g : E n → ℝ}
    (hg_supp : HasCompactSupport g) : HasCompactSupport (fderiv ℝ g) := by
  obtain ⟨R, _, hvan⟩ := exists_ball_containing_tsupport hg_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) R) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  have hopen : IsOpen {z : E n | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hloc : g =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds (not_le.mp hlt)] with z hz
    exact hvan z (le_of_lt hz)
  exact hy (by rw [hloc.fderiv_eq, fderiv_const_apply])

/-- Fréchet derivative of convolution against a `C_c^∞` kernel. -/
lemma hasFDerivAt_conv {n : ℕ} {f g : E n → ℝ} (hf : LocallyIntegrable f volume)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (x : E n) :
    HasFDerivAt (conv f g) (∫ y : E n, f y • fderiv ℝ g (x - y)) x := by
  obtain ⟨R, hR, hvan⟩ := exists_ball_containing_tsupport hg_supp
  have hfd_cont : Continuous (fderiv ℝ g) := (hg_cd.fderiv_right (m := ∞) (by simp)).continuous
  have hfd_supp : HasCompactSupport (fderiv ℝ g) :=
    hasCompactSupport_fderiv_of_hasCompactSupport hg_supp
  obtain ⟨M, hM0, hMb⟩ := exists_bound_of_continuous_hasCompactSupport hfd_cont hfd_supp
  have hfd_van : ∀ w : E n, R < ‖w‖ → fderiv ℝ g w = 0 := by
    intro w hw
    have hopen : IsOpen {z : E n | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hloc : g =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact hvan z (le_of_lt hz)
    rw [hloc.fderiv_eq, fderiv_const_apply]
  let bound : E n → ℝ := (Metric.closedBall x (R + 1)).indicator (fun y => M * ‖f y‖)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact ((hf.integrableOn_isCompact (isCompact_closedBall x (R + 1))).norm).const_mul M
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun z y => f y * g (z - y))
    (F' := fun z y => f y • fderiv ℝ g (z - y))
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    exact hf.aestronglyMeasurable.mul
      (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact integrable_mul_reflect_of_locallyIntegrable hf hg_cd.continuous hg_supp x
  · exact hf.aestronglyMeasurable.smul
      (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y z hz => ?_
    dsimp only [bound]
    by_cases hy : y ∈ Metric.closedBall x (R + 1)
    · rw [Set.indicator_of_mem hy, norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hMb (z - y)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hgt : R < ‖z - y‖ := by
        have htri : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - x)
        rw [norm_sub_rev y z] at htri
        linarith
      rw [hfd_van (z - y) hgt, smul_zero, norm_zero]
  · refine Filter.Eventually.of_forall fun y z _ => ?_
    have hsub : HasFDerivAt (fun w : E n => w - y) (ContinuousLinearMap.id ℝ (E n)) z :=
      (hasFDerivAt_id z).sub_const y
    have hcomp : HasFDerivAt (fun w : E n => g (w - y)) (fderiv ℝ g (z - y)) z := by
      simpa [Function.comp_def] using (hg_cd.differentiable (by simp) (z - y)).hasFDerivAt.comp z hsub
    simpa [smul_eq_mul] using hcomp.const_mul (f y)

lemma conv_differentiable {n : ℕ} {f g : E n → ℝ} (hf : LocallyIntegrable f volume)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    Differentiable ℝ (conv f g) :=
  fun x => (hasFDerivAt_conv hf hg_cd hg_supp x).differentiableAt

lemma conv_continuous {n : ℕ} {f g : E n → ℝ} (hf : LocallyIntegrable f volume)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    Continuous (conv f g) :=
  (conv_differentiable hf hg_cd hg_supp).continuous

lemma hasCompactSupport_coordDeriv {n : ℕ} :
    ∀ (L : List (Fin n)) {g : E n → ℝ},
      HasCompactSupport g → HasCompactSupport (coordDeriv L g)
  | [], _, hg => hg
  | i :: L, g, hg => by
    have hL := hasCompactSupport_coordDeriv L hg
    have hfd := hasCompactSupport_fderiv_of_hasCompactSupport hL
    refine hfd.mono ?_
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp only [coordDeriv, h0, zero_apply]

lemma fderiv_conv_single {n : ℕ} {f g : E n → ℝ} (hf : LocallyIntegrable f volume)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (x : E n) (i : Fin n) :
    fderiv ℝ (conv f g) x (EuclideanSpace.single i 1) = conv f (coordDeriv [i] g) x := by
  have hfd := hasFDerivAt_conv hf hg_cd hg_supp x
  rw [hfd.fderiv]
  have hint : Integrable (fun y : E n => f y • fderiv ℝ g (x - y)) volume := by
    obtain ⟨R, hR, hvan⟩ := exists_ball_containing_tsupport hg_supp
    have hfd_cont : Continuous (fderiv ℝ g) := (hg_cd.fderiv_right (m := ∞) (by simp)).continuous
    have hfd_supp : HasCompactSupport (fderiv ℝ g) :=
      hasCompactSupport_fderiv_of_hasCompactSupport hg_supp
    obtain ⟨M, _, hMb⟩ := exists_bound_of_continuous_hasCompactSupport hfd_cont hfd_supp
    have hdom : Integrable ((Metric.closedBall x R).indicator (fun y => M * ‖f y‖)) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact ((hf.integrableOn_isCompact (isCompact_closedBall x R)).norm).const_mul M
    refine hdom.mono'
      (hf.aestronglyMeasurable.smul
        (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall x R
    · rw [Set.indicator_of_mem hy, norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hMb (x - y)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
      have hopen : IsOpen {z : E n | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hloc : g =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hvan z (le_of_lt hz)
      rw [hloc.fderiv_eq, fderiv_const_apply]
      simp
  rw [ContinuousLinearMap.integral_apply hint (EuclideanSpace.single i 1)]
  rfl

lemma coordDeriv_conv {n : ℕ} :
    ∀ (L : List (Fin n)) {f g : E n → ℝ},
      LocallyIntegrable f volume → ContDiff ℝ ∞ g → HasCompactSupport g →
      coordDeriv L (conv f g) = conv f (coordDeriv L g)
  | [], _, _, _, _, _ => rfl
  | i :: L, f, g, hf, hg_cd, hg_supp => by
    have ih := coordDeriv_conv L hf hg_cd hg_supp
    ext x
    simp only [coordDeriv, ih]
    rw [fderiv_conv_single hf (coordDeriv_contDiff L hg_cd)
      (hasCompactSupport_coordDeriv L hg_supp) x i]
    rfl

lemma coordDeriv_mollify_differentiable {n k : ℕ} (hn : 0 < n) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) {τ : ℝ} (hτ : 0 < τ) (L : List (Fin n)) :
    Differentiable ℝ (coordDeriv L (mollify n k hn f τ)) := by
  have hg_cd : ContDiff ℝ ∞ (dilate n (phi n k hn) τ) := dilate_contDiff (phi_contDiff k hn) τ
  have hg_supp : HasCompactSupport (dilate n (phi n k hn) τ) :=
    hasCompactSupport_of_vanish_outside_ball (fun _ hy =>
      dilate_eq_zero_of_le_norm hτ (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy)
  rw [mollify, coordDeriv_conv L hf hg_cd hg_supp]
  exact conv_differentiable hf (coordDeriv_contDiff L hg_cd)
    (hasCompactSupport_coordDeriv L hg_supp)

/-- Exact scale derivative of `t ↦ mollify n k hn f t x`, expressed via weak derivatives `D`. -/
lemma hasDerivAt_mollify_scale {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {f : E n → ℝ}
    {D : DerivativeData n} (hf : LocallyIntegrable f volume) (hD : HasWeakDerivatives k f D)
    {τ : ℝ} (hτ : 0 < τ) (x : E n) :
    HasDerivAt (fun t : ℝ => mollify n k hn f t x)
      (τ ^ (k - 1) * ∑ i : Fin n,
        ∫ y, D (sortedList (muOf (List.replicate k i) (List.length_replicate))) y *
          dilate n (Wvec n k hn i) τ (x - y)) τ := by
  let F : ℝ → E n → ℝ := fun t y => f y * dilate n (phi n k hn) t (x - y)
  let F' : ℝ → E n → ℝ := fun t y =>
    f y * (t ^ (k - 1) * ∑ i : Fin n,
      coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) t) (x - y))
  have hM_all : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z : E n, |coordDeriv (List.replicate k i) (Wvec n k hn i) z| ≤ M := fun i => by
    refine exists_bound_of_continuous_vanish
      (coordDeriv_contDiff (List.replicate k i) (Wvec_contDiff k hn i)).continuous ?_
    intro z hz
    have hvan : ∀ w : E n, 1 ≤ ‖w‖ → Wvec n k hn i w = 0 :=
      fun w hw => Wvec_eq_zero_of_one_le_norm k hn i hw
    have hcd_van : ∀ m : ℕ, ∀ w : E n, 1 < ‖w‖ →
        coordDeriv (List.replicate m i) (Wvec n k hn i) w = 0 := by
      intro m
      induction m with
      | zero => intro w hw; exact hvan w (le_of_lt hw)
      | succ m ih =>
        intro w hw
        have hopen : IsOpen {u : E n | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
        have hloc : coordDeriv (List.replicate m i) (Wvec n k hn i) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hw] with u hu
          exact ih u hu
        simp only [List.replicate_succ, coordDeriv]
        rw [hloc.fderiv_eq, fderiv_const_apply]
        simp
    by_cases hgt : 1 < ‖z‖
    · exact hcd_van k z hgt
    · have hcont := (coordDeriv_contDiff (List.replicate k i) (Wvec_contDiff k hn i)).continuous
      have hlim : Filter.Tendsto (fun m : ℕ => (1 + 1 / (m + 1 : ℝ)) • z) atTop (𝓝 z) := by
        have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1.smul (tendsto_const_nhds (x := z))
      have hzero : Filter.Tendsto
          (fun m : ℕ => coordDeriv (List.replicate k i) (Wvec n k hn i) ((1 + 1 / (m + 1 : ℝ)) • z))
          atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun m => ?_
        symm
        apply hcd_van k
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        nlinarith
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) hzero
  choose M_i hM_i0 hM_ib using hM_all
  let C_loc : ℝ := (2 * τ) ^ (k - 1) * ((τ / 2) ^ (-(k : ℤ)) * ((τ / 2) ^ n)⁻¹) * ∑ i : Fin n, M_i i
  have hC_loc_nonneg : 0 ≤ C_loc := by
    have h1 : 0 ≤ (2 * τ) ^ (k - 1) := by positivity
    have h2 : 0 ≤ (τ / 2) ^ (-(k : ℤ)) := zpow_nonneg (by positivity) _
    have h3 : 0 ≤ ((τ / 2) ^ n)⁻¹ := by positivity
    have h4 : 0 ≤ ∑ i : Fin n, M_i i := Finset.sum_nonneg fun i _ => hM_i0 i
    exact mul_nonneg (mul_nonneg h1 (mul_nonneg h2 h3)) h4
  let bound : E n → ℝ := (Metric.closedBall x (2 * τ)).indicator (fun y => C_loc * ‖f y‖)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact ((hf.integrableOn_isCompact (isCompact_closedBall x (2 * τ))).norm).const_mul C_loc
  let s : Set ℝ := Metric.ball τ (τ / 2)
  have hs_mem : s ∈ 𝓝 τ := Metric.ball_mem_nhds τ (by linarith)
  have hs_pos : ∀ t ∈ s, τ / 2 < t ∧ t < 2 * τ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  have hcd_van_one : ∀ i : Fin n, ∀ z : E n, 1 ≤ ‖z‖ →
      coordDeriv (List.replicate k i) (Wvec n k hn i) z = 0 := by
    intro i z hz
    have hcd_van : ∀ m : ℕ, ∀ w : E n, 1 < ‖w‖ →
        coordDeriv (List.replicate m i) (Wvec n k hn i) w = 0 := by
      intro m
      induction m with
      | zero => intro w hw; exact Wvec_eq_zero_of_one_le_norm k hn i (le_of_lt hw)
      | succ m ih =>
        intro w hw
        have hopen : IsOpen {u : E n | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
        have hloc : coordDeriv (List.replicate m i) (Wvec n k hn i) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hw] with u hu
          exact ih u hu
        simp only [List.replicate_succ, coordDeriv]
        rw [hloc.fderiv_eq, fderiv_const_apply]
        simp
    have hcont := (coordDeriv_contDiff (List.replicate k i) (Wvec_contDiff k hn i)).continuous
    have hlim : Filter.Tendsto (fun m : ℕ => (1 + 1 / (m + 1 : ℝ)) • z) atTop (𝓝 z) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.smul (tendsto_const_nhds (x := z))
    have hzero : Filter.Tendsto
        (fun m : ℕ => coordDeriv (List.replicate k i) (Wvec n k hn i) ((1 + 1 / (m + 1 : ℝ)) • z))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun m => ?_
      symm
      apply hcd_van k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      nlinarith
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) hzero
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hs_mem ?_ ?_ ?_ ?_ hbound_int ?_
  · have hderiv := hstep.2
    refine hderiv.congr_deriv ?_
    have hfun : (fun y => F' τ y) =
        fun y => τ ^ (k - 1) * ∑ i : Fin n,
          f y * coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) τ) (x - y) := by
      ext y; dsimp [F']; rw [← mul_assoc, mul_comm (f y), mul_assoc, Finset.mul_sum]
    rw [hfun, integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact weak_ibp_reflect hD (List.replicate k i) List.length_replicate
        (dilate_contDiff (Wvec_contDiff k hn i) τ)
        (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
          dilate_eq_zero_of_le_norm hτ (fun _ h => Wvec_eq_zero_of_one_le_norm k hn i h) hy) x
    · intro i _
      have hg_cd := coordDeriv_contDiff (List.replicate k i) (dilate_contDiff (Wvec_contDiff k hn i) τ)
      have hg_supp := hasCompactSupport_coordDeriv (List.replicate k i)
        (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
          dilate_eq_zero_of_le_norm hτ (fun _ h => Wvec_eq_zero_of_one_le_norm k hn i h) hy)
      exact integrable_mul_reflect_of_locallyIntegrable hf hg_cd.continuous hg_supp x
  · refine Filter.Eventually.of_forall fun t => ?_
    exact hf.aestronglyMeasurable.mul
      ((dilate_contDiff (phi_contDiff k hn) t).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact integrable_mul_reflect_of_locallyIntegrable hf
      (dilate_contDiff (phi_contDiff k hn) τ).continuous
      (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
        dilate_eq_zero_of_le_norm hτ (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy) x
  · refine hf.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul ?_)
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
    exact ((coordDeriv_contDiff (List.replicate k i)
      (dilate_contDiff (Wvec_contDiff k hn i) τ)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y t ht => ?_
    obtain ⟨ht_lo, ht_hi⟩ := hs_pos t ht
    have ht_pos : 0 < t := by linarith
    dsimp only [bound]
    by_cases hy : y ∈ Metric.closedBall x (2 * τ)
    · rw [Set.indicator_of_mem hy]
      dsimp [F']
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos ht_pos _), mul_comm C_loc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc t ^ (k - 1) * |∑ i : Fin n, coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) t) (x - y)|
          ≤ t ^ (k - 1) * ∑ i : Fin n, |coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) t) (x - y)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (le_of_lt ht_pos) _)
        _ ≤ (2 * τ) ^ (k - 1) * ∑ i : Fin n,
              ((τ / 2) ^ (-(k : ℤ)) * ((τ / 2) ^ n)⁻¹ * M_i i) := by
            refine mul_le_mul (pow_le_pow_left₀ (le_of_lt ht_pos) (le_of_lt ht_hi) _) ?_
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
            refine Finset.sum_le_sum fun i _ => ?_
            rw [coordDeriv_dilate (List.replicate k i) (Wvec_contDiff k hn i) ht_pos,
              List.length_replicate]
            unfold dilate
            rw [abs_mul, abs_mul, abs_of_pos (zpow_pos ht_pos _),
              abs_of_pos (inv_pos.mpr (pow_pos ht_pos n))]
            have htk : t ^ (-(k : ℤ)) ≤ (τ / 2) ^ (-(k : ℤ)) := by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) (le_of_lt ht_lo) k)
            have htn : (t ^ n)⁻¹ ≤ ((τ / 2) ^ n)⁻¹ :=
              inv_anti₀ (pow_pos (by linarith) n) (pow_le_pow_left₀ (by linarith) (le_of_lt ht_lo) n)
            calc t ^ (-(k : ℤ)) * ((t ^ n)⁻¹ * |coordDeriv (List.replicate k i) (Wvec n k hn i) (t⁻¹ • (x - y))|)
                ≤ (τ / 2) ^ (-(k : ℤ)) * (((τ / 2) ^ n)⁻¹ * M_i i) := by
                  refine mul_le_mul htk (mul_le_mul htn (hM_ib i _) (abs_nonneg _) (by positivity))
                    (by positivity) (zpow_nonneg (by positivity) _)
              _ = (τ / 2) ^ (-(k : ℤ)) * ((τ / 2) ^ n)⁻¹ * M_i i := by ring
        _ = C_loc := by
            dsimp [C_loc]; rw [← Finset.mul_sum]; ring
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
      have hsum0 : ∑ i : Fin n,
          coordDeriv (List.replicate k i) (dilate n (Wvec n k hn i) t) (x - y) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [coordDeriv_dilate (List.replicate k i) (Wvec_contDiff k hn i) ht_pos]
        dsimp only
        rw [dilate_eq_zero_of_le_norm ht_pos (hcd_van_one i) (by linarith), mul_zero]
      dsimp [F']
      rw [hsum0, mul_zero, mul_zero, abs_zero]
  · refine Filter.Eventually.of_forall fun y t ht => ?_
    have ht_pos : 0 < t := by linarith [(hs_pos t ht).1]
    exact (hasDerivAt_dilate_phi hn hk ht_pos (x - y)).const_mul (f y)

/-- `coordDeriv [i₀] (phi n k hn)` vanishes outside the unit ball and has integral zero. -/
lemma coordDeriv_single_phi_props {n k : ℕ} (hn : 0 < n) (i₀ : Fin n) :
    ContDiff ℝ ∞ (coordDeriv [i₀] (phi n k hn)) ∧
    (∀ y : E n, 1 ≤ ‖y‖ → coordDeriv [i₀] (phi n k hn) y = 0) ∧
    ∫ y : E n, coordDeriv [i₀] (phi n k hn) y = 0 := by
  have hcd : ContDiff ℝ ∞ (coordDeriv [i₀] (phi n k hn)) :=
    coordDeriv_contDiff [i₀] (phi_contDiff k hn)
  have hprod : coordDeriv [i₀] (phi n k hn) = fun y : E n =>
      deriv (rho k (radN n) (radN_pos hn)) (y i₀) *
        ∏ j ∈ Finset.univ.erase i₀, rho k (radN n) (radN_pos hn) (y j) := by
    have hphi : phi n k hn = fun y : E n =>
        rho k (radN n) (radN_pos hn) (y i₀) *
          ∏ j ∈ Finset.univ.erase i₀, rho k (radN n) (radN_pos hn) (y j) := by
      ext y; unfold phi
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have h1 := coordDeriv_replicate_prod i₀ (rho k (radN n) (radN_pos hn))
      (fun _ => rho k (radN n) (radN_pos hn)) (rho_contDiff k _ _)
      (fun _ => rho_contDiff k _ _) 1
    simpa [hphi] using h1
  have hvan : ∀ y : E n, 1 ≤ ‖y‖ → coordDeriv [i₀] (phi n k hn) y = 0 := by
    intro y hy
    obtain ⟨j, hj⟩ := exists_coord_gt_radN hn hy
    rw [hprod]
    dsimp only
    by_cases hji : j = i₀
    · subst hji
      have hopen : IsOpen {u : ℝ | radN n < |u|} := isOpen_lt continuous_const continuous_abs
      have hloc : rho k (radN n) (radN_pos hn) =ᶠ[𝓝 (y j)] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hj] with u hu
        exact rho_eq_zero_of_lt_abs k _ _ hu
      rw [hloc.deriv_eq, deriv_const, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (rho_eq_zero_of_lt_abs k _ _ hj), mul_zero]
  have hint0 : ∫ y : E n, coordDeriv [i₀] (phi n k hn) y = 0 := by
    have hfun : coordDeriv [i₀] (phi n k hn) = fun y : E n =>
        ∏ j : Fin n, (fun j u => if j = i₀ then deriv (rho k (radN n) (radN_pos hn)) u
          else rho k (radN n) (radN_pos hn) u) j (y j) := by
      ext y
      rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [hfun, integral_prod_euclidean (g := fun j u =>
      if j = i₀ then deriv (rho k (radN n) (radN_pos hn)) u
      else rho k (radN n) (radN_pos hn) u)]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [↓reduceIte]
    have hR := radN_pos hn
    have hvan_d : ∀ u : ℝ, radN n < |u| → deriv (rho k (radN n) (radN_pos hn)) u = 0 := by
      intro u hu
      have hopen : IsOpen {v : ℝ | radN n < |v|} := isOpen_lt continuous_const continuous_abs
      have hloc : rho k (radN n) (radN_pos hn) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hu] with v hv
        exact rho_eq_zero_of_lt_abs k _ _ hv
      rw [hloc.deriv_eq, deriv_const]
    rw [integral_eq_intervalIntegral_of_vanish hR hvan_d]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun u _ => (rho_contDiff k (radN n) (radN_pos hn)).differentiable (by simp) u)
      (((contDiff_infty_iff_deriv.mp (rho_contDiff k _ _)).2).continuous.intervalIntegrable _ _)]
    rw [rho_eq_zero_of_lt_abs k _ _ (by rw [abs_of_pos (by linarith)]; linarith),
      rho_eq_zero_of_lt_abs k _ _ (by rw [abs_of_neg (by linarith)]; linarith), sub_self]
  exact ⟨hcd, hvan, hint0⟩

/-- Exact `(k + 1)`-st spatial derivative of `mollify n k hn f τ`, expressed via `D` and `coordDeriv [i₀] phi`. -/
lemma coordDeriv_succ_mollify {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {D : DerivativeData n}
    (hf : LocallyIntegrable f volume) (hD : HasWeakDerivatives k f D)
    {τ : ℝ} (hτ : 0 < τ) (i₀ : Fin n) (L : List (Fin n)) (hL : L.length = k) (x : E n) :
    coordDeriv (i₀ :: L) (mollify n k hn f τ) x =
      τ⁻¹ * ∫ y, D (sortedList (muOf L hL)) y *
        dilate n (coordDeriv [i₀] (phi n k hn)) τ (x - y) := by
  have hphi_d_cd : ContDiff ℝ ∞ (dilate n (phi n k hn) τ) :=
    dilate_contDiff (phi_contDiff k hn) τ
  have hphi_d_supp : HasCompactSupport (dilate n (phi n k hn) τ) :=
    hasCompactSupport_of_vanish_outside_ball fun _ hy =>
      dilate_eq_zero_of_le_norm hτ (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy
  rw [mollify, coordDeriv_conv (i₀ :: L) hf hphi_d_cd hphi_d_supp]
  have hperm : (i₀ :: L).Perm (L ++ [i₀]) := by
    rw [← List.singleton_append]
    exact List.perm_append_comm
  rw [coordDeriv_perm hperm hphi_d_cd, coordDeriv_append]
  rw [coordDeriv_dilate [i₀] (phi_contDiff k hn) hτ]
  simp only [List.length_singleton, Nat.cast_one, zpow_neg_one]
  have hlin : ∀ M : List (Fin n), ∀ {h : E n → ℝ} (c : ℝ),
      ContDiff ℝ ∞ h → coordDeriv M (fun z => c * h z) = fun z => c * coordDeriv M h z := by
    intro M
    induction M with
    | nil => intro h c _; rfl
    | cons a M ih =>
      intro h c hh
      ext z
      have hcdM : ContDiff ℝ ∞ (coordDeriv M h) := coordDeriv_contDiff M hh
      simp only [coordDeriv, ih c hh]
      have hd : HasFDerivAt (fun w => c * coordDeriv M h w)
          (c • fderiv ℝ (coordDeriv M h) z) z :=
        (hcdM.differentiable (by simp) z).hasFDerivAt.const_mul c
      rw [hd.fderiv]
      simp [smul_eq_mul]
  have hcd_i0 := (coordDeriv_single_phi_props (k := k) hn i₀).1
  have hvan_i0 := (coordDeriv_single_phi_props (k := k) hn i₀).2.1
  rw [hlin L τ⁻¹ (dilate_contDiff hcd_i0 τ)]
  unfold conv
  have hfun : (fun y : E n => f y * (τ⁻¹ * coordDeriv L (dilate n (coordDeriv [i₀] (phi n k hn)) τ) (x - y))) =
      fun y => τ⁻¹ * (f y * coordDeriv L (dilate n (coordDeriv [i₀] (phi n k hn)) τ) (x - y)) := by
    ext y; ring
  rw [hfun, integral_const_mul]
  congr 1
  exact weak_ibp_reflect hD L hL (dilate_contDiff hcd_i0 τ)
    (hasCompactSupport_of_vanish_outside_ball fun _ hy => dilate_eq_zero_of_le_norm hτ hvan_i0 hy) x

end ConvolutionDerivatives

section ApproximationIdentity

/-- Change of variable `mollify f τ x = ∫ u, phi u * f (x - τ • u)`. -/
lemma mollify_eq_integral_shift {n k : ℕ} (hn : 0 < n) (f : E n → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : E n) :
    mollify n k hn f τ x = ∫ u : E n, phi n k hn u * f (x - τ • u) := by
  unfold mollify conv dilate
  have h1 : (∫ y : E n, f y * ((τ ^ n)⁻¹ * phi n k hn (τ⁻¹ • (x - y)))) =
      ∫ z : E n, (τ ^ n)⁻¹ * (phi n k hn (τ⁻¹ • z) * f (x - z)) := by
    have hs := integral_sub_left_eq_self
      (fun z : E n => (τ ^ n)⁻¹ * (phi n k hn (τ⁻¹ • z) * f (x - z))) volume x
    rw [← hs]
    congr 1; ext y; rw [sub_sub_cancel]; ring
  rw [h1]
  have hsm := Measure.integral_comp_smul (volume : Measure (E n))
    (fun z : E n => phi n k hn (τ⁻¹ • z) * f (x - z)) τ
  have hfr : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  rw [hfr, abs_of_pos (inv_pos.mpr (pow_pos hτ n)), smul_eq_mul] at hsm
  have hsm' : (∫ u : E n, phi n k hn u * f (x - τ • u)) =
      (τ ^ n)⁻¹ * ∫ z : E n, phi n k hn (τ⁻¹ • z) * f (x - z) := by
    have heq : (fun u : E n => phi n k hn u * f (x - τ • u)) =
        fun u : E n => phi n k hn (τ⁻¹ • (τ • u)) * f (x - τ • u) := by
      ext u; rw [inv_smul_smul₀ (ne_of_gt hτ)]
    rw [heq, hsm]
  rw [integral_const_mul, ← hsm']

/-- Young's inequality for `mollify` in `L^q` (`1 ≤ q`). -/
lemma eLpNorm_mollify_le {n k : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q) {f : E n → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) {τ : ℝ} (hτ : 0 < τ) :
    eLpNorm (mollify n k hn f τ) (ENNReal.ofReal q) volume ≤
      (∫⁻ u : E n, ‖phi n k hn u‖ₑ) * eLpNorm f (ENNReal.ofReal q) volume := by
  let f₀ : E n → ℝ := hf.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmoll_eq : mollify n k hn f τ = mollify n k hn f₀ τ := by
    ext x
    unfold mollify conv
    refine integral_congr_ae ?_
    filter_upwards [hf_eq] with y hy
    rw [hy]
  rw [hmoll_eq, eLpNorm_congr_ae hf_eq]
  set Cphi : ℝ≥0∞ := ∫⁻ u : E n, ‖phi n k hn u‖ₑ
  have hpt : ∀ x : E n, ‖mollify n k hn f₀ τ x‖ₑ ≤
      ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ := fun x => by
    rw [mollify_eq_integral_shift hn f₀ hτ x]
    calc ‖∫ u : E n, phi n k hn u * f₀ (x - τ • u)‖ₑ
        ≤ ∫⁻ u : E n, ‖phi n k hn u * f₀ (x - τ • u)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ := by
          congr 1; ext u; exact enorm_mul _ _
  have hphi_meas : Measurable (fun u : E n => ‖phi n k hn u‖ₑ) :=
    (phi_contDiff k hn).continuous.measurable.enorm
  have hshift_meas : Measurable (fun p : E n × E n => ‖f₀ (p.1 - τ • p.2)‖ₑ) :=
    hf₀_meas.enorm.comp (measurable_fst.sub (measurable_snd.const_smul τ))
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x : E n, ‖mollify n k hn f₀ τ x‖ₑ
        ≤ ∫⁻ x : E n, ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ := lintegral_mono hpt
      _ = ∫⁻ u : E n, ∫⁻ x : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ :=
          lintegral_lintegral_swap ((hphi_meas.comp measurable_snd).mul hshift_meas).aemeasurable
      _ = ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ∫⁻ x : E n, ‖f₀ x‖ₑ := by
          refine lintegral_congr fun u => ?_
          have hm : Measurable (fun x : E n => ‖f₀ (x - τ • u)‖ₑ) :=
            hf₀_meas.enorm.comp (measurable_id.sub measurable_const)
          rw [lintegral_const_mul _ hm,
            lintegral_sub_right_eq_self (fun x => ‖f₀ x‖ₑ) (τ • u)]
      _ = Cphi * ∫⁻ x : E n, ‖f₀ x‖ₑ := lintegral_mul_const _ hphi_meas
  · set q' : ℝ := q / (q - 1)
    have hconj : Real.HolderConjugate q q' := real_holderConjugate_of_one_lt hq1
    have hq_pos : 0 < q := by linarith
    have hq'_pos : 0 < q' := by dsimp [q']; positivity
    have hsum_inv : 1 / q + 1 / q' = 1 := by
      dsimp [q']
      have hq0 : q ≠ 0 := by linarith
      have hq1' : q - 1 ≠ 0 := by linarith
      field_simp; ring
    have hpt_q : ∀ x : E n, ‖mollify n k hn f₀ τ x‖ₑ ^ q ≤
        (∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) * Cphi ^ (q / q') := by
      intro x
      have hfactor : ∀ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ =
          (‖phi n k hn u‖ₑ ^ (1 / q) * ‖f₀ (x - τ • u)‖ₑ) * (‖phi n k hn u‖ₑ ^ (1 / q')) := fun u => by
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / q') (by positivity) (by positivity),
          hsum_inv, ENNReal.rpow_one]
      have hle1 : ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ≤
          (∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) ^ (1 / q) * Cphi ^ (1 / q') := by
        have hrew : (fun u => ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ) =
            (fun u => ‖phi n k hn u‖ₑ ^ (1 / q) * ‖f₀ (x - τ • u)‖ₑ) *
              (fun u => ‖phi n k hn u‖ₑ ^ (1 / q')) := by
          ext u; exact hfactor u
        rw [hrew]
        have hf1_m : AEMeasurable (fun u : E n => ‖phi n k hn u‖ₑ ^ (1 / q) * ‖f₀ (x - τ • u)‖ₑ) volume :=
          ((hphi_meas.pow_const _).mul
            (hf₀_meas.enorm.comp (measurable_const.sub (measurable_id.const_smul τ)))).aemeasurable
        have hf2_m : AEMeasurable (fun u : E n => ‖phi n k hn u‖ₑ ^ (1 / q')) volume :=
          (hphi_meas.pow_const _).aemeasurable
        have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf1_m hf2_m
        refine hho.trans_eq ?_
        congr 1
        · congr 1; apply lintegral_congr; intro u
          rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq_pos), ← ENNReal.rpow_mul,
            one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
        · congr 1; apply lintegral_congr; intro u
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq'_pos), ENNReal.rpow_one]
      calc ‖mollify n k hn f₀ τ x‖ₑ ^ q
          ≤ ((∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) ^ (1 / q) * Cphi ^ (1 / q')) ^ q :=
            ENNReal.rpow_le_rpow ((hpt x).trans hle1) (le_of_lt hq_pos)
        _ = (∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) * Cphi ^ (q / q') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq_pos),
              ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one,
              ← ENNReal.rpow_mul, one_div_mul_eq_div]
    have hswap : ∫⁻ x : E n, ‖mollify n k hn f₀ τ x‖ₑ ^ q ≤
        Cphi ^ q * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q := by
      have hm_meas : Measurable (fun p : E n × E n => ‖phi n k hn p.2‖ₑ * ‖f₀ (p.1 - τ • p.2)‖ₑ ^ q) :=
        (hphi_meas.comp measurable_snd).mul (hshift_meas.pow_const q)
      calc ∫⁻ x : E n, ‖mollify n k hn f₀ τ x‖ₑ ^ q
          ≤ ∫⁻ x : E n, (∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) * Cphi ^ (q / q') :=
            lintegral_mono hpt_q
        _ = (∫⁻ x : E n, ∫⁻ u : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) * Cphi ^ (q / q') :=
            lintegral_mul_const _ (Measurable.lintegral_prod_right' hm_meas)
        _ = (∫⁻ u : E n, ∫⁻ x : E n, ‖phi n k hn u‖ₑ * ‖f₀ (x - τ • u)‖ₑ ^ q) * Cphi ^ (q / q') := by
            rw [lintegral_lintegral_swap hm_meas.aemeasurable]
        _ = (∫⁻ u : E n, ‖phi n k hn u‖ₑ * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q) * Cphi ^ (q / q') := by
            congr 1
            refine lintegral_congr fun u => ?_
            have hm : Measurable (fun x : E n => ‖f₀ (x - τ • u)‖ₑ ^ q) :=
              (hf₀_meas.enorm.comp (measurable_id.sub measurable_const)).pow_const q
            rw [lintegral_const_mul _ hm,
              lintegral_sub_right_eq_self (fun x => ‖f₀ x‖ₑ ^ q) (τ • u)]
        _ = (Cphi * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q) * Cphi ^ (q / q') := by
            rw [lintegral_mul_const _ hphi_meas]
        _ = (Cphi ^ (1 : ℝ) * Cphi ^ (q / q')) * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q := by
            rw [ENNReal.rpow_one]; ring
        _ = Cphi ^ q * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q := by
            rw [← ENNReal.rpow_add_of_nonneg 1 (q / q') (by positivity) (by positivity)]
            have hexp : (1 : ℝ) + q / q' = q := by
              have hqq : 1 / q + 1 / q' = 1 := hsum_inv
              have hmulq := congrArg (fun t => q * t) hqq
              field_simp [ne_of_gt hq_pos, ne_of_gt hq'_pos] at hmulq ⊢
              linarith
            rw [hexp]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq_pos]) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq_pos]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_of_lt hq_pos)]
    calc (∫⁻ x : E n, ‖mollify n k hn f₀ τ x‖ₑ ^ q) ^ (1 / q)
        ≤ (Cphi ^ q * ∫⁻ x : E n, ‖f₀ x‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hswap (by positivity)
      _ = Cphi * (∫⁻ x : E n, ‖f₀ x‖ₑ ^ q) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]

/-- `L^q` convergence of `mollify g τ → g` for continuous compactly supported `g`. -/
lemma tendsto_eLpNorm_mollify_sub_of_continuous_compact {n k : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q)
    {g : E n → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun m : ℕ =>
      eLpNorm (fun x => mollify n k hn g (1 / ((m : ℝ) + 1)) x - g x) (ENNReal.ofReal q) volume)
      atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨R, hR, hvan_g⟩ := exists_ball_containing_tsupport hg_supp
  set B : Set (E n) := Metric.closedBall (0 : E n) (R + 1)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B ≠ ⊤ := ne_of_lt measure_closedBall_lt_top
  set C1 : ℝ := ∫ u : E n, |phi n k hn u|
  have hC1_nonneg : 0 ≤ C1 := integral_nonneg fun _ => abs_nonneg _
  have hphi_int_abs : Integrable (fun u : E n => |phi n k hn u|) volume :=
    ((phi_contDiff k hn).continuous.integrable_of_hasCompactSupport (phi_hasCompactSupport k hn)).norm
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal (η * C1) * (volume B) ^ (1 / q) ≤ ε := by
    set K : ℝ := C1 * (volume B).toReal ^ (1 / q) + 1
    have hK_pos : 0 < K := by positivity
    by_cases hε_top : ε = ⊤
    · refine ⟨1, zero_lt_one, by simp [hε_top]⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
      refine ⟨ε.toReal / K, div_pos hε_pos hK_pos, ?_⟩
      rw [← ENNReal.ofReal_toReal hB_fin,
        ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := volume B)) (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (div_pos hε_pos hK_pos)) hC1_nonneg)]
      conv_rhs => rw [← ENNReal.ofReal_toReal hε_top]
      apply ENNReal.ofReal_le_ofReal
      have h1 : C1 * (volume B).toReal ^ (1 / q) ≤ K := by dsimp [K]; linarith
      calc ε.toReal / K * C1 * (volume B).toReal ^ (1 / q)
          = ε.toReal / K * (C1 * (volume B).toReal ^ (1 / q)) := by ring
        _ ≤ ε.toReal / K * K := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hε_pos hK_pos))
        _ = ε.toReal := div_mul_cancel₀ _ (ne_of_gt hK_pos)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ_pos zero_lt_one)
  refine ⟨N, fun m hm => ?_⟩
  set τ : ℝ := 1 / ((m : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt : τ < min δ 1 := by
    calc τ = 1 / ((m : ℝ) + 1) := rfl
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < min δ 1 := hN
  have hτ_lt_δ : τ < δ := lt_of_lt_of_le hτ_lt (min_le_left _ _)
  have hτ_le_1 : τ ≤ 1 := le_of_lt (lt_of_lt_of_le hτ_lt (min_le_right _ _))
  have hpt : ∀ x : E n, ‖mollify n k hn g τ x - g x‖ ≤
      B.indicator (fun _ => η * C1) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      rw [mollify_eq_integral_shift hn g hτ_pos x]
      have hg_eq : g x = ∫ u : E n, phi n k hn u * g x := by
        rw [integral_mul_const, phi_integral k hn, one_mul]
      have hint1 : Integrable (fun u : E n => phi n k hn u * g (x - τ • u)) volume := by
        have hcont1 : Continuous (fun u : E n => phi n k hn u * g (x - τ • u)) := by
          have hphi_c := (phi_contDiff k hn).continuous
          fun_prop
        exact hcont1.integrable_of_hasCompactSupport (phi_hasCompactSupport k hn).mul_right
      have hint2 : Integrable (fun u : E n => phi n k hn u * g x) volume :=
        ((phi_contDiff k hn).continuous.integrable_of_hasCompactSupport (phi_hasCompactSupport k hn)).mul_const _
      have hint_sub : Integrable (fun u : E n => phi n k hn u * (g (x - τ • u) - g x)) volume := by
        refine (hint1.sub hint2).congr (Filter.Eventually.of_forall fun u => ?_)
        simp only [Pi.sub_apply]; ring
      have hsub : (∫ u : E n, phi n k hn u * g (x - τ • u)) - g x =
          ∫ u : E n, phi n k hn u * (g (x - τ • u) - g x) := by
        conv_lhs => rw [hg_eq]
        rw [← integral_sub hint1 hint2]
        congr 1; ext u; ring
      rw [hsub]
      calc |∫ u : E n, phi n k hn u * (g (x - τ • u) - g x)|
          ≤ ∫ u : E n, ‖phi n k hn u * (g (x - τ • u) - g x)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u : E n => phi n k hn u * (g (x - τ • u) - g x))
        _ ≤ ∫ u : E n, η * |phi n k hn u| := by
            refine integral_mono hint_sub.norm (hphi_int_abs.const_mul η) fun u => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            by_cases hu : 1 ≤ ‖u‖
            · rw [phi_eq_zero_of_one_le_norm k hn hu, abs_zero, zero_mul, mul_zero]
            · have hdist : dist (x - τ • u) x < δ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                  Real.norm_eq_abs, abs_of_pos hτ_pos]
                have hu1 : ‖u‖ < 1 := not_le.mp hu
                nlinarith
              have hdiff : |g (x - τ • u) - g x| ≤ η := le_of_lt (by simpa [Real.dist_eq] using hδ hdist)
              calc |phi n k hn u| * |g (x - τ • u) - g x|
                  ≤ |phi n k hn u| * η := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
                _ = η * |phi n k hn u| := mul_comm _ _
        _ = η * C1 := integral_const_mul _ _
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hgx : g x = 0 := hvan_g x (by linarith)
      have hmx : mollify n k hn g τ x = 0 := by
        rw [mollify_eq_integral_shift hn g hτ_pos x]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
        change phi n k hn u * g (x - τ • u) = 0
        by_cases hu : 1 ≤ ‖u‖
        · rw [phi_eq_zero_of_one_le_norm k hn hu, zero_mul]
        · have hu1 : ‖u‖ < 1 := not_le.mp hu
          have hnorm : R ≤ ‖x - τ • u‖ := by
            have htri : ‖x‖ ≤ ‖x - τ • u‖ + ‖τ • u‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - τ • u) (τ • u)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos] at htri
            nlinarith
          rw [hvan_g (x - τ • u) hnorm, mul_zero]
      rw [hgx, hmx, sub_zero, norm_zero]
  calc eLpNorm (fun x => mollify n k hn g τ x - g x) (ENNReal.ofReal q) volume
      ≤ eLpNorm (B.indicator fun _ => η * C1) (ENNReal.ofReal q) volume :=
        eLpNorm_mono_real hpt
    _ = ‖η * C1‖ₑ * (volume B) ^ (1 / (ENNReal.ofReal q).toReal) :=
        eLpNorm_indicator_const hB_meas hp0 hp_top
    _ = ENNReal.ofReal (η * C1) * (volume B) ^ (1 / q) := by
        rw [ENNReal.toReal_ofReal (le_of_lt hq_pos), Real.enorm_eq_ofReal (by positivity)]
    _ ≤ ε := hη_le

/-- `L^q` convergence of `mollify f (1/(m+1)) → f` for any `MemLp f (ENNReal.ofReal q) volume`. -/
lemma tendsto_eLpNorm_mollify_sub {n k : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q) {f : E n → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    Tendsto (fun m : ℕ =>
      eLpNorm (fun x => mollify n k hn f (1 / ((m : ℝ) + 1)) x - f x) (ENNReal.ofReal q) volume)
      atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  set Cphi : ℝ≥0∞ := ∫⁻ u : E n, ‖phi n k hn u‖ₑ
  have hCphi_lt : Cphi < ⊤ :=
    ((phi_contDiff k hn).continuous.integrable_of_hasCompactSupport (phi_hasCompactSupport k hn)).2
  have hK_lt : Cphi + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hCphi_lt, ENNReal.one_lt_top⟩
  have hK_ne0 : Cphi + 1 ≠ 0 := by simp
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  set δ : ℝ≥0∞ := (ε / 2) / (Cphi + 1)
  have hδ_ne0 : δ ≠ 0 := by
    have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ne_of_gt hε, by norm_num⟩
    exact ENNReal.div_ne_zero.mpr ⟨hε2, ne_of_lt hK_lt⟩
  obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hδ_ne0
  have hconv_g := tendsto_eLpNorm_mollify_sub_of_continuous_compact (k := k) hn hq hg_cont hg_supp
  rw [ENNReal.tendsto_atTop_zero] at hconv_g
  obtain ⟨N, hN⟩ := hconv_g (ε / 2) (ENNReal.div_pos (ne_of_gt hε) (by norm_num))
  refine ⟨N, fun m hm => ?_⟩
  set τ : ℝ := 1 / ((m : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hlin : (fun x => mollify n k hn f τ x - f x) =
      (fun x => mollify n k hn (f - g) τ x) + ((fun x => mollify n k hn g τ x - g x) - (f - g)) := by
    ext x
    have hsub_m : mollify n k hn (f - g) τ x = mollify n k hn f τ x - mollify n k hn g τ x := by
      unfold mollify conv
      have h1 : Integrable (fun y => f y * dilate n (phi n k hn) τ (x - y)) volume :=
        integrable_mul_reflect_of_locallyIntegrable (hf.locallyIntegrable hp1)
          (dilate_contDiff (phi_contDiff k hn) τ).continuous
          (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
            dilate_eq_zero_of_le_norm hτ_pos (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy) x
      have h2 : Integrable (fun y => g y * dilate n (phi n k hn) τ (x - y)) volume :=
        integrable_mul_reflect_of_locallyIntegrable (hg_mem.locallyIntegrable hp1)
          (dilate_contDiff (phi_contDiff k hn) τ).continuous
          (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
            dilate_eq_zero_of_le_norm hτ_pos (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy) x
      rw [← integral_sub h1 h2]
      congr 1; ext y; simp [sub_mul]
    simp only [Pi.add_apply, Pi.sub_apply, hsub_m]
    ring
  have hmg_cont : Continuous (mollify n k hn g τ) :=
    conv_continuous (hg_mem.locallyIntegrable hp1) (dilate_contDiff (phi_contDiff k hn) τ)
      (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
        dilate_eq_zero_of_le_norm hτ_pos (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy)
  have hmfg_cont : Continuous (mollify n k hn (f - g) τ) :=
    conv_continuous ((hf.sub hg_mem).locallyIntegrable hp1) (dilate_contDiff (phi_contDiff k hn) τ)
      (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
        dilate_eq_zero_of_le_norm hτ_pos (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy)
  have htri1 := eLpNorm_add_le hmfg_cont.aestronglyMeasurable
    ((hmg_cont.sub hg_cont).aestronglyMeasurable.sub (hf.sub hg_mem).aestronglyMeasurable) hp1
  have htri2 := eLpNorm_sub_le (hmg_cont.sub hg_cont).aestronglyMeasurable
    (hf.sub hg_mem).aestronglyMeasurable hp1
  have hyoung := eLpNorm_mollify_le (k := k) hn hq (hf.sub hg_mem) hτ_pos
  have hKδ : (Cphi + 1) * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [mul_comm, ENNReal.div_mul_cancel hK_ne0 (ne_of_lt hK_lt)]
  calc eLpNorm (fun x => mollify n k hn f τ x - f x) (ENNReal.ofReal q) volume
      ≤ eLpNorm (mollify n k hn (f - g) τ) (ENNReal.ofReal q) volume +
          eLpNorm ((fun x => mollify n k hn g τ x - g x) - (f - g)) (ENNReal.ofReal q) volume := by
        rw [hlin]; exact htri1
    _ ≤ Cphi * eLpNorm (f - g) (ENNReal.ofReal q) volume +
          (eLpNorm (fun x => mollify n k hn g τ x - g x) (ENNReal.ofReal q) volume +
            eLpNorm (f - g) (ENNReal.ofReal q) volume) := add_le_add hyoung htri2
    _ = (Cphi + 1) * eLpNorm (f - g) (ENNReal.ofReal q) volume +
          eLpNorm (fun x => mollify n k hn g τ x - g x) (ENNReal.ofReal q) volume := by ring
    _ ≤ (Cphi + 1) * δ + ε / 2 := add_le_add (by gcongr) (hN m hm)
    _ ≤ ε / 2 + ε / 2 := add_le_add hKδ le_rfl
    _ = ε := ENNReal.add_halves ε

/-- From a pointwise radial derivative bound `|d_τ (mollify f τ x)| ≤ A * τ^(s-1)`,
    deduce the almost-everywhere approximation bound `|f x - mollify f t x| ≤ (A / s) * t^s`. -/
lemma ae_abs_sub_mollify_le_of_scale_deriv_bound {n k : ℕ} (hn : 0 < n) {q s A : ℝ}
    (hq : 1 ≤ q) (hs : 0 < s) (hA : 0 ≤ A) {f : E n → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume)
    (hderiv : ∀ x : E n, ∀ τ : ℝ, 0 < τ →
      ∃ d : ℝ, HasDerivAt (fun t : ℝ => mollify n k hn f t x) d τ ∧ |d| ≤ A * τ ^ (s - 1)) :
    ∀ᵐ x : E n ∂volume, ∀ t : ℝ, 0 < t → |f x - mollify n k hn f t x| ≤ (A / s) * t ^ s := by
  have hq_pos : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hftc : ∀ x : E n, ∀ {ε t : ℝ}, 0 < ε → ε ≤ t →
      |mollify n k hn f t x - mollify n k hn f ε x| ≤ (A / s) * t ^ s := by
    intro x ε t hε hεt
    let u : ℝ → ℝ := fun τ => (A / s) * τ ^ s - mollify n k hn f τ x
    let v : ℝ → ℝ := fun τ => (A / s) * τ ^ s + mollify n k hn f τ x
    have hpow_d : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun r : ℝ => (A / s) * r ^ s) (A * τ ^ (s - 1)) τ := by
      intro τ hτ
      have h1 := (Real.hasDerivAt_rpow_const (p := s) (Or.inl (ne_of_gt hτ))).const_mul (A / s)
      refine h1.congr_deriv ?_
      field_simp [ne_of_gt hs]
    have hu_mono : MonotoneOn u (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun τ hτ => ((hpow_d τ hτ).sub (hderiv x τ hτ).choose_spec.1).continuousAt.continuousWithinAt
      · intro τ hτ
        rw [interior_Ioi] at hτ
        exact ((hpow_d τ hτ).sub (hderiv x τ hτ).choose_spec.1).differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [interior_Ioi] at hτ
        obtain ⟨hd, hbd⟩ := (hderiv x τ hτ).choose_spec
        have hdu : HasDerivAt u (A * τ ^ (s - 1) - (hderiv x τ hτ).choose) τ :=
          (hpow_d τ hτ).sub hd
        rw [hdu.deriv]
        linarith [le_abs_self (hderiv x τ hτ).choose]
    have hv_mono : MonotoneOn v (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun τ hτ => ((hpow_d τ hτ).add (hderiv x τ hτ).choose_spec.1).continuousAt.continuousWithinAt
      · intro τ hτ
        rw [interior_Ioi] at hτ
        exact ((hpow_d τ hτ).add (hderiv x τ hτ).choose_spec.1).differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [interior_Ioi] at hτ
        obtain ⟨hd, hbd⟩ := (hderiv x τ hτ).choose_spec
        have hdv : HasDerivAt v (A * τ ^ (s - 1) + (hderiv x τ hτ).choose) τ :=
          (hpow_d τ hτ).add hd
        rw [hdv.deriv]
        linarith [neg_le_abs (hderiv x τ hτ).choose]
    have hu_le : u ε ≤ u t := hu_mono hε (lt_of_lt_of_le hε hεt) hεt
    have hv_le : v ε ≤ v t := hv_mono hε (lt_of_lt_of_le hε hεt) hεt
    have hε_nonneg : 0 ≤ (A / s) * ε ^ s := mul_nonneg (div_nonneg hA (le_of_lt hs)) (Real.rpow_nonneg (le_of_lt hε) _)
    rw [abs_le]
    dsimp [u, v] at hu_le hv_le
    constructor <;> linarith
  have htend_lp := tendsto_eLpNorm_mollify_sub (k := k) hn hq hf
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (mollify n k hn f (1 / ((m : ℝ) + 1))) volume := fun m =>
    (conv_continuous (hf.locallyIntegrable hp1)
      (dilate_contDiff (phi_contDiff k hn) (1 / ((m : ℝ) + 1)))
      (hasCompactSupport_of_vanish_outside_ball fun _ hy =>
        dilate_eq_zero_of_le_norm (by positivity)
          (fun _ h => phi_eq_zero_of_one_le_norm k hn h) hy)).aestronglyMeasurable
  have htim : TendstoInMeasure volume (fun m : ℕ => mollify n k hn f (1 / ((m : ℝ) + 1))) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hmeas hf.aestronglyMeasurable htend_lp
  obtain ⟨ns, hns_mono, hae⟩ := htim.exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  intro t ht
  have hlim_abs : Tendsto (fun j : ℕ => |mollify n k hn f t x - mollify n k hn f (1 / ((ns j : ℝ) + 1)) x|)
      atTop (𝓝 |mollify n k hn f t x - f x|) :=
    ((tendsto_const_nhds.sub hx).abs)
  have hev : ∀ᶠ j : ℕ in atTop,
      |mollify n k hn f t x - mollify n k hn f (1 / ((ns j : ℝ) + 1)) x| ≤ (A / s) * t ^ s := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
    have hns_ge : N ≤ ns j := hj.trans (hns_mono.id_le j)
    have hε_le : 1 / ((ns j : ℝ) + 1) ≤ t := by
      have h1 : 1 / ((ns j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact h1.trans (le_of_lt hN)
    exact hftc x (by positivity) hε_le
  have hle := le_of_tendsto hlim_abs hev
  rwa [abs_sub_comm] at hle

end ApproximationIdentity

section MainBundles

/-- Bundled mollification estimates for the BMO case (`s = k`). -/
theorem mollify_estimates_bmo {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : E n → ℝ) (D : DerivativeData n),
        MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D → derivBMO k D < ⊤ →
        (∀ t : ℝ, 0 < t → ∀ x : E n,
          |mollify n k hn f t x| ≤ C₀ * t ^ (-(n : ℝ) / q) * (eLpNorm f (ENNReal.ofReal q) volume).toReal) ∧
        (∀ᵐ x : E n ∂volume, ∀ t : ℝ, 0 < t →
          |f x - mollify n k hn f t x| ≤ C₁ * t ^ (k : ℝ) * (derivBMO k D).toReal) ∧
        (∀ t : ℝ, 0 < t → ∀ L : List (Fin n), L.length = k + 1 → ∀ x : E n,
          |coordDeriv L (mollify n k hn f t) x| ≤ C₂ * t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) * (derivBMO k D).toReal) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := kernel_Lp_bound hn (phi_contDiff k hn).continuous
    (fun _ hy => phi_eq_zero_of_one_le_norm k hn hy) hq
  have hW_all : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), LocallyIntegrable h volume → bmo h < ⊤ →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n (Wvec n k hn i) τ (x - y)) volume ∧
        |∫ y, h y * dilate n (Wvec n k hn i) τ (x - y)| ≤ C * (bmo h).toReal := fun i =>
    kernel_bmo_bound hn (Wvec_contDiff k hn i).continuous
      (fun _ hy => Wvec_eq_zero_of_one_le_norm k hn i hy) (Wvec_integral_zero k hn i)
  choose CW hCW_pos hCW_bd using hW_all
  have hDphi_all : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), LocallyIntegrable h volume → bmo h < ⊤ →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n (coordDeriv [i] (phi n k hn)) τ (x - y)) volume ∧
        |∫ y, h y * dilate n (coordDeriv [i] (phi n k hn)) τ (x - y)| ≤ C * (bmo h).toReal := fun i =>
    kernel_bmo_bound hn (coordDeriv_single_phi_props (k := k) hn i).1.continuous
      (coordDeriv_single_phi_props (k := k) hn i).2.1
      (coordDeriv_single_phi_props (k := k) hn i).2.2
  choose CD hCD_pos hCD_bd using hDphi_all
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let C_sum : ℝ := ∑ i : Fin n, CW i
  have hC_sum_pos : 0 < C_sum := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (hCW_pos ⟨0, hn⟩) (Finset.single_le_sum (fun i _ => le_of_lt (hCW_pos i)) h0)
  let C₁ : ℝ := C_sum / (k : ℝ)
  have hC₁_pos : 0 < C₁ := div_pos hC_sum_pos hk_pos
  let C₂ : ℝ := ∑ i : Fin n, CD i
  have hC₂_pos : 0 < C₂ := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (hCD_pos ⟨0, hn⟩) (Finset.single_le_sum (fun i _ => le_of_lt (hCD_pos i)) h0)
  refine ⟨C₀, C₁, C₂, hC₀, hC₁_pos, hC₂_pos, fun f D hf hD hbmo => ?_⟩
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable hp1
  refine ⟨fun t ht x => (hC₀_bd f hf ht x).2, ?_, ?_⟩
  · have hbound_ae := ae_abs_sub_mollify_le_of_scale_deriv_bound (k := k) (A := C_sum * (derivBMO k D).toReal)
      hn hq hk_pos (mul_nonneg (le_of_lt hC_sum_pos) ENNReal.toReal_nonneg) hf (fun x τ hτ => ?_)
    · filter_upwards [hbound_ae] with x hx
      intro t ht
      have h1 := hx t ht
      have hring : C_sum * (derivBMO k D).toReal / (k : ℝ) * t ^ (k : ℝ) =
          C₁ * t ^ (k : ℝ) * (derivBMO k D).toReal := by dsimp [C₁]; ring
      rwa [hring] at h1
    · refine ⟨_, hasDerivAt_mollify_scale hn hk hf_loc hD hτ x, ?_⟩
      have hpow : τ ^ (k - 1) = τ ^ ((k : ℝ) - 1) := by
        rw [← Real.rpow_natCast τ (k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [abs_mul, abs_of_pos (pow_pos hτ (k - 1)), hpow]
      calc τ ^ ((k : ℝ) - 1) * |∑ i : Fin n, ∫ y, D (sortedList (muOf (List.replicate k i) List.length_replicate)) y *
              dilate n (Wvec n k hn i) τ (x - y)|
          ≤ τ ^ ((k : ℝ) - 1) * ∑ i : Fin n, |∫ y, D (sortedList (muOf (List.replicate k i) List.length_replicate)) y *
              dilate n (Wvec n k hn i) τ (x - y)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.rpow_nonneg (le_of_lt hτ) _)
        _ ≤ τ ^ ((k : ℝ) - 1) * ∑ i : Fin n, CW i * (derivBMO k D).toReal := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (Real.rpow_nonneg (le_of_lt hτ) _)
            let Li := sortedList (muOf (List.replicate k i) List.length_replicate)
            have hLi_len : Li.length = k := sortedList_length _ List.length_replicate
            have hLi_loc : LocallyIntegrable (D Li) volume := (hD Li hLi_len).1
            have hLi_le : bmo (D Li) ≤ derivBMO k D := bmo_sortedList_le_derivBMO D _ List.length_replicate
            have hLi_lt : bmo (D Li) < ⊤ := lt_of_le_of_lt hLi_le hbmo
            have hb1 := (hCW_bd i (D Li) hLi_loc hLi_lt hτ x).2
            exact hb1.trans (mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (ne_of_lt hbmo) hLi_le) (le_of_lt (hCW_pos i)))
        _ = C_sum * (derivBMO k D).toReal * τ ^ ((k : ℝ) - 1) := by
            rw [← Finset.sum_mul]; ring
  · intro t ht L hL x
    cases L with
    | nil => simp at hL
    | cons i₀ L' =>
      have hL' : L'.length = k := by simp at hL; omega
      rw [coordDeriv_succ_mollify hn hf_loc hD ht i₀ L' hL' x]
      let Ls := sortedList (muOf L' hL')
      have hLs_len : Ls.length = k := sortedList_length L' hL'
      have hLs_loc : LocallyIntegrable (D Ls) volume := (hD Ls hLs_len).1
      have hLs_le : bmo (D Ls) ≤ derivBMO k D := bmo_sortedList_le_derivBMO D L' hL'
      have hLs_lt : bmo (D Ls) < ⊤ := lt_of_le_of_lt hLs_le hbmo
      have hb1 := (hCD_bd i₀ (D Ls) hLs_loc hLs_lt ht x).2
      have hCD_le : CD i₀ ≤ C₂ :=
        Finset.single_le_sum (fun i _ => le_of_lt (hCD_pos i)) (Finset.mem_univ i₀)
      have hpow : t⁻¹ = t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
        have hexp : (k : ℝ) - ((k + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [hexp, Real.rpow_neg_one]
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht), hpow]
      calc t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) *
            |∫ y, D Ls y * dilate n (coordDeriv [i₀] (phi n k hn)) t (x - y)|
          ≤ t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) * (CD i₀ * (bmo (D Ls)).toReal) :=
            mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg (le_of_lt ht) _)
        _ ≤ t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) * (C₂ * (derivBMO k D).toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt ht) _)
            exact mul_le_mul hCD_le (ENNReal.toReal_mono (ne_of_lt hbmo) hLs_le)
              ENNReal.toReal_nonneg (le_of_lt hC₂_pos)
        _ = C₂ * t ^ ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) * (derivBMO k D).toReal := by ring

/-- Bundled mollification estimates for the Sobolev case (`s = k - n / r > 0`). -/
theorem mollify_estimates_sobolev {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {q r : ℝ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hnrk : (n : ℝ) < r * (k : ℝ)) :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : E n → ℝ) (D : DerivativeData n),
        MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D →
        eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume < ⊤ →
        (∀ t : ℝ, 0 < t → ∀ x : E n,
          |mollify n k hn f t x| ≤ C₀ * t ^ (-(n : ℝ) / q) * (eLpNorm f (ENNReal.ofReal q) volume).toReal) ∧
        (∀ᵐ x : E n ∂volume, ∀ t : ℝ, 0 < t →
          |f x - mollify n k hn f t x| ≤
            C₁ * t ^ ((k : ℝ) - (n : ℝ) / r) * (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) ∧
        (∀ t : ℝ, 0 < t → ∀ L : List (Fin n), L.length = k + 1 → ∀ x : E n,
          |coordDeriv L (mollify n k hn f t) x| ≤
            C₂ * t ^ (((k : ℝ) - (n : ℝ) / r) - ((k + 1 : ℕ) : ℝ)) *
              (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < (k : ℝ) - (n : ℝ) / r := by
    rw [sub_pos, div_lt_iff₀ hr_pos]; linarith
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := kernel_Lp_bound hn (phi_contDiff k hn).continuous
    (fun _ hy => phi_eq_zero_of_one_le_norm k hn hy) hq
  have hW_all : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), MemLp h (ENNReal.ofReal r) volume →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n (Wvec n k hn i) τ (x - y)) volume ∧
        |∫ y, h y * dilate n (Wvec n k hn i) τ (x - y)| ≤
          C * τ ^ (-(n : ℝ) / r) * (eLpNorm h (ENNReal.ofReal r) volume).toReal := fun i =>
    kernel_Lp_bound hn (Wvec_contDiff k hn i).continuous
      (fun _ hy => Wvec_eq_zero_of_one_le_norm k hn i hy) hr
  choose CW hCW_pos hCW_bd using hW_all
  have hDphi_all : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ (h : E n → ℝ), MemLp h (ENNReal.ofReal r) volume →
      ∀ {τ : ℝ}, 0 < τ → ∀ x : E n,
        Integrable (fun y => h y * dilate n (coordDeriv [i] (phi n k hn)) τ (x - y)) volume ∧
        |∫ y, h y * dilate n (coordDeriv [i] (phi n k hn)) τ (x - y)| ≤
          C * τ ^ (-(n : ℝ) / r) * (eLpNorm h (ENNReal.ofReal r) volume).toReal := fun i =>
    kernel_Lp_bound hn (coordDeriv_single_phi_props (k := k) hn i).1.continuous
      (coordDeriv_single_phi_props (k := k) hn i).2.1 hr
  choose CD hCD_pos hCD_bd using hDphi_all
  let C_sum : ℝ := ∑ i : Fin n, CW i
  have hC_sum_pos : 0 < C_sum := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (hCW_pos ⟨0, hn⟩) (Finset.single_le_sum (fun i _ => le_of_lt (hCW_pos i)) h0)
  let C₁ : ℝ := C_sum / ((k : ℝ) - (n : ℝ) / r)
  have hC₁_pos : 0 < C₁ := div_pos hC_sum_pos hs_pos
  let C₂ : ℝ := ∑ i : Fin n, CD i
  have hC₂_pos : 0 < C₂ := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (hCD_pos ⟨0, hn⟩) (Finset.single_le_sum (fun i _ => le_of_lt (hCD_pos i)) h0)
  refine ⟨C₀, C₁, C₂, hC₀, hC₁_pos, hC₂_pos, fun f D hf hD hsob => ?_⟩
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable hp1
  have hmem_D : ∀ L : List (Fin n), L.length = k → MemLp (D L) (ENNReal.ofReal r) volume := fun L hL =>
    ⟨(hD L hL).1.aestronglyMeasurable,
      lt_of_le_of_lt (eLpNorm_D_le_derivTensorNorm D L hL (ENNReal.ofReal r)) hsob⟩
  refine ⟨fun t ht x => (hC₀_bd f hf ht x).2, ?_, ?_⟩
  · have hbound_ae := ae_abs_sub_mollify_le_of_scale_deriv_bound (k := k)
      (A := C_sum * (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal)
      hn hq hs_pos (mul_nonneg (le_of_lt hC_sum_pos) ENNReal.toReal_nonneg) hf (fun x τ hτ => ?_)
    · filter_upwards [hbound_ae] with x hx
      intro t ht
      have h1 := hx t ht
      have hring : C_sum * (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal /
            ((k : ℝ) - (n : ℝ) / r) * t ^ ((k : ℝ) - (n : ℝ) / r) =
          C₁ * t ^ ((k : ℝ) - (n : ℝ) / r) *
            (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal := by dsimp [C₁]; ring
      rwa [hring] at h1
    · refine ⟨_, hasDerivAt_mollify_scale hn hk hf_loc hD hτ x, ?_⟩
      have hpow_comb : τ ^ (k - 1) * τ ^ (-(n : ℝ) / r) = τ ^ (((k : ℝ) - (n : ℝ) / r) - 1) := by
        rw [← Real.rpow_natCast τ (k - 1), ← Real.rpow_add hτ,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        congr 1; ring
      rw [abs_mul, abs_of_pos (pow_pos hτ (k - 1))]
      calc τ ^ (k - 1) * |∑ i : Fin n, ∫ y, D (sortedList (muOf (List.replicate k i) List.length_replicate)) y *
              dilate n (Wvec n k hn i) τ (x - y)|
          ≤ τ ^ (k - 1) * ∑ i : Fin n, |∫ y, D (sortedList (muOf (List.replicate k i) List.length_replicate)) y *
              dilate n (Wvec n k hn i) τ (x - y)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (le_of_lt hτ) _)
        _ ≤ τ ^ (k - 1) * ∑ i : Fin n,
              CW i * τ ^ (-(n : ℝ) / r) *
                (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (pow_nonneg (le_of_lt hτ) _)
            let Li := sortedList (muOf (List.replicate k i) List.length_replicate)
            have hLi_len : Li.length = k := sortedList_length _ List.length_replicate
            have hb1 := (hCW_bd i (D Li) (hmem_D Li hLi_len) hτ x).2
            exact hb1.trans (mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (ne_of_lt hsob)
                (eLpNorm_D_le_derivTensorNorm D Li hLi_len (ENNReal.ofReal r)))
              (mul_nonneg (le_of_lt (hCW_pos i)) (Real.rpow_nonneg (le_of_lt hτ) _)))
        _ = C_sum * (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal *
              (τ ^ (k - 1) * τ ^ (-(n : ℝ) / r)) := by
            have hsum_eq : (∑ i : Fin n, CW i * τ ^ (-(n : ℝ) / r) *
                (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) =
              C_sum * (τ ^ (-(n : ℝ) / r) *
                (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
            rw [hsum_eq]; ring
        _ = C_sum * (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal *
              τ ^ (((k : ℝ) - (n : ℝ) / r) - 1) := by rw [hpow_comb]
  · intro t ht L hL x
    cases L with
    | nil => simp at hL
    | cons i₀ L' =>
      have hL' : L'.length = k := by simp at hL; omega
      rw [coordDeriv_succ_mollify hn hf_loc hD ht i₀ L' hL' x]
      let Ls := sortedList (muOf L' hL')
      have hLs_len : Ls.length = k := sortedList_length L' hL'
      have hb1 := (hCD_bd i₀ (D Ls) (hmem_D Ls hLs_len) ht x).2
      have hCD_le : CD i₀ ≤ C₂ :=
        Finset.single_le_sum (fun i _ => le_of_lt (hCD_pos i)) (Finset.mem_univ i₀)
      have hpow : t⁻¹ * t ^ (-(n : ℝ) / r) = t ^ (((k : ℝ) - (n : ℝ) / r) - ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
        congr 1; push_cast; ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
      calc t⁻¹ * |∫ y, D Ls y * dilate n (coordDeriv [i₀] (phi n k hn)) t (x - y)|
          ≤ t⁻¹ * (CD i₀ * t ^ (-(n : ℝ) / r) * (eLpNorm (D Ls) (ENNReal.ofReal r) volume).toReal) :=
            mul_le_mul_of_nonneg_left hb1 (inv_nonneg.mpr (le_of_lt ht))
        _ ≤ t⁻¹ * (C₂ * t ^ (-(n : ℝ) / r) *
              (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt ht))
            exact mul_le_mul (mul_le_mul_of_nonneg_right hCD_le (Real.rpow_nonneg (le_of_lt ht) _))
              (ENNReal.toReal_mono (ne_of_lt hsob)
                (eLpNorm_D_le_derivTensorNorm D Ls hLs_len (ENNReal.ofReal r)))
              ENNReal.toReal_nonneg (mul_nonneg (le_of_lt hC₂_pos) (Real.rpow_nonneg (le_of_lt ht) _))
        _ = C₂ * (t⁻¹ * t ^ (-(n : ℝ) / r)) *
              (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal := by ring
        _ = C₂ * t ^ (((k : ℝ) - (n : ℝ) / r) - ((k + 1 : ℕ) : ℝ)) *
              (eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume).toReal := by rw [hpow]

end MainBundles




section FiniteDifferences

/-- Forward finite-difference operator `(Δ_h g)(x) = g(x + h) - g(x)`. -/
def diffOp {n : ℕ} (h : E n) (g : E n → ℝ) (x : E n) : ℝ :=
  g (x + h) - g x

lemma diffOp_sub {n : ℕ} (h : E n) (f g : E n → ℝ) :
    diffOp h (f - g) = diffOp h f - diffOp h g := by
  ext x; simp only [diffOp, Pi.sub_apply]; ring

lemma diffOp_iterate_sub {n : ℕ} (h : E n) :
    ∀ (m : ℕ) (f g : E n → ℝ),
      (diffOp h)^[m] (f - g) = (diffOp h)^[m] f - (diffOp h)^[m] g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      diffOp_iterate_sub h m f g, diffOp_sub]

lemma diffOp_iterate_ae_bound {n : ℕ} (h : E n) :
    ∀ (m : ℕ) {g : E n → ℝ} {B : ℝ},
      (∀ᵐ x : E n ∂volume, |g x| ≤ B) →
      ∀ᵐ x : E n ∂volume, |(diffOp h)^[m] g x| ≤ (2 : ℝ) ^ m * B
  | 0, g, B, hg => by simpa using hg
  | m + 1, g, B, hg => by
    have ih := diffOp_iterate_ae_bound h m hg
    have hshift : ∀ᵐ x : E n ∂volume, |(diffOp h)^[m] g (x + h)| ≤ (2 : ℝ) ^ m * B :=
      (measurePreserving_add_right (volume : Measure (E n)) h).quasiMeasurePreserving.ae ih
    filter_upwards [ih, hshift] with x hx1 hx2
    rw [Function.iterate_succ_apply', diffOp, pow_succ]
    calc |(diffOp h)^[m] g (x + h) - (diffOp h)^[m] g x|
        ≤ |(diffOp h)^[m] g (x + h)| + |(diffOp h)^[m] g x| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * B + (2 : ℝ) ^ m * B := add_le_add hx2 hx1
      _ = (2 : ℝ) ^ m * 2 * B := by ring

lemma sum_abs_le_sqrt_mul_norm {n : ℕ} (h : E n) :
    ∑ i : Fin n, |h i| ≤ Real.sqrt (n : ℝ) * ‖h‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => (1 : ℝ)) (g := fun i => |h i|)
  have hnorm : ∑ i : Fin n, |h i| ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hnorm] at hcs
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |h i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ i : Fin n, |h i|
      = Real.sqrt ((∑ i : Fin n, |h i|) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt ((n : ℝ) * ‖h‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (n : ℝ) * Real.sqrt (‖h‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt (n : ℝ) * ‖h‖ := by rw [Real.sqrt_sq (norm_nonneg h)]

lemma euclideanSpace_eq_sum_single {n : ℕ} (h : E n) :
    h = ∑ i : Fin n, h i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma abs_diffOp_le_of_coordDeriv_bound {n : ℕ} {F : E n → ℝ} (hF : Differentiable ℝ F)
    (h : E n) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ i : Fin n, ∀ z : E n, |coordDeriv [i] F z| ≤ M) (x : E n) :
    |diffOp h F x| ≤ Real.sqrt (n : ℝ) * ‖h‖ * M := by
  let φ : ℝ → ℝ := fun t => F (x + t • h)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ F (x + t • h) h) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hF (x + t • h)).hasFDerivAt.comp_hasDerivAt t hline
  have hderiv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (x + t • h) h‖ ≤ Real.sqrt (n : ℝ) * ‖h‖ * M := by
    intro t _
    rw [Real.norm_eq_abs]
    have hexp : fderiv ℝ F (x + t • h) h = ∑ i : Fin n, h i * coordDeriv [i] F (x + t • h) := by
      have hmap := congrArg (fderiv ℝ F (x + t • h)) (euclideanSpace_eq_sum_single h)
      rw [hmap, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hexp]
    calc |∑ i : Fin n, h i * coordDeriv [i] F (x + t • h)|
        ≤ ∑ i : Fin n, |h i * coordDeriv [i] F (x + t • h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |h i| * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbd i (x + t • h)) (abs_nonneg _)
      _ = (∑ i : Fin n, |h i|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt (n : ℝ) * ‖h‖) * M :=
          mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_mul_norm h) hM
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun t => fderiv ℝ F (x + t • h) h) (s := Set.Icc (0 : ℝ) 1)
    (fun t _ => (hφ_deriv t).hasDerivWithinAt) hderiv_bd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hval : φ 1 - φ 0 = diffOp h F x := by simp [φ, diffOp]
  rw [Real.norm_eq_abs, hval, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

lemma coordDeriv_diffOp {n : ℕ} (h : E n) :
    ∀ (L : List (Fin n)) {g : E n → ℝ},
      (∀ L' : List (Fin n), Differentiable ℝ (coordDeriv L' g)) →
      coordDeriv L (diffOp h g) = diffOp h (coordDeriv L g)
  | [], _, _ => rfl
  | i :: L, g, hg => by
    have ih := coordDeriv_diffOp h L hg
    ext x
    simp only [coordDeriv, ih]
    have hdiffL : Differentiable ℝ (coordDeriv L g) := hg L
    have h1 : HasFDerivAt (fun z : E n => coordDeriv L g (z + h))
        (fderiv ℝ (coordDeriv L g) (x + h)) x := by
      have hadd : HasFDerivAt (fun z : E n => z + h) (ContinuousLinearMap.id ℝ (E n)) x :=
        (hasFDerivAt_id x).add_const h
      simpa [Function.comp_def] using (hdiffL (x + h)).hasFDerivAt.comp x hadd
    have h2 : HasFDerivAt (diffOp h (coordDeriv L g))
        (fderiv ℝ (coordDeriv L g) (x + h) - fderiv ℝ (coordDeriv L g) x) x :=
      h1.sub (hdiffL x).hasFDerivAt
    rw [h2.fderiv]
    rfl

lemma coordDeriv_diffOp_differentiable {n : ℕ} (h : E n) {g : E n → ℝ}
    (hg : ∀ L : List (Fin n), Differentiable ℝ (coordDeriv L g)) :
    ∀ L : List (Fin n), Differentiable ℝ (coordDeriv L (diffOp h g)) := fun L => by
  rw [coordDeriv_diffOp h L hg]
  exact ((hg L).comp (differentiable_id.add_const h)).sub (hg L)

lemma abs_iterate_diffOp_le {n : ℕ} :
    ∀ (m : ℕ) {g : E n → ℝ} (h : E n) {M : ℝ} (_hM : 0 ≤ M),
      (∀ L : List (Fin n), Differentiable ℝ (coordDeriv L g)) →
      (∀ L : List (Fin n), L.length = m → ∀ z : E n, |coordDeriv L g z| ≤ M) →
      ∀ x : E n, |(diffOp h)^[m] g x| ≤ (Real.sqrt (n : ℝ) * ‖h‖) ^ m * M
  | 0, g, h, M, _, _, hbd, x => by
    simpa [coordDeriv] using hbd [] rfl x
  | m + 1, g, h, M, hM, hg_diff, hbd, x => by
    rw [Function.iterate_succ_apply]
    have hM' : 0 ≤ Real.sqrt (n : ℝ) * ‖h‖ * M := by positivity
    have hbd' : ∀ L : List (Fin n), L.length = m → ∀ z : E n,
        |coordDeriv L (diffOp h g) z| ≤ Real.sqrt (n : ℝ) * ‖h‖ * M := by
      intro L hL z
      rw [coordDeriv_diffOp h L hg_diff]
      exact abs_diffOp_le_of_coordDeriv_bound (hg_diff L) h hM
        (fun i w => hbd (i :: L) (by simp [hL]) w) z
    have hstep := abs_iterate_diffOp_le m h hM' (coordDeriv_diffOp_differentiable h hg_diff) hbd' x
    calc |(diffOp h)^[m] (diffOp h g) x|
        ≤ (Real.sqrt (n : ℝ) * ‖h‖) ^ m * (Real.sqrt (n : ℝ) * ‖h‖ * M) := hstep
      _ = (Real.sqrt (n : ℝ) * ‖h‖) ^ (m + 1) * M := by rw [pow_succ]; ring

end FiniteDifferences

section ScaleBalancing

lemma rpow_geom_mean_le {X A B lam : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXA : X ≤ A) (hXB : X ≤ B) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    X ≤ A ^ (1 - lam) * B ^ lam := by
  rcases eq_or_lt_of_le hX with rfl | hXpos
  · exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  · calc X = X ^ ((1 - lam) + lam) := by rw [sub_add_cancel, Real.rpow_one]
      _ = X ^ (1 - lam) * X ^ lam := Real.rpow_add hXpos _ _
      _ ≤ A ^ (1 - lam) * B ^ lam :=
          mul_le_mul (Real.rpow_le_rpow hX hXA (by linarith))
            (Real.rpow_le_rpow hX hXB hlam0)
            (Real.rpow_nonneg hX _) (Real.rpow_nonneg hA _)

/-- Unified scale-balancing theorem turning mollification estimates into `InterpolationBounds`. -/
theorem interpolationBounds_of_mollify {n k : ℕ} (hn : 0 < n) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s)
    {derivativeNorm : DerivativeData n → ℝ≥0∞}
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hmoll : ∀ (f : E n → ℝ) (D : DerivativeData n),
      MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D → derivativeNorm D < ⊤ →
      (∀ t : ℝ, 0 < t → ∀ x : E n,
        |mollify n k hn f t x| ≤ C₀ * t ^ (-(n : ℝ) / q) * (eLpNorm f (ENNReal.ofReal q) volume).toReal) ∧
      (∀ᵐ x : E n ∂volume, ∀ t : ℝ, 0 < t →
        |f x - mollify n k hn f t x| ≤ C₁ * t ^ s * (derivativeNorm D).toReal) ∧
      (∀ t : ℝ, 0 < t → ∀ L : List (Fin n), L.length = k + 1 → ∀ x : E n,
        |coordDeriv L (mollify n k hn f t) x| ≤ C₂ * t ^ (s - ((k + 1 : ℕ) : ℝ)) * (derivativeNorm D).toReal)) :
    InterpolationBounds (n := n) k q s (q * s / ((n : ℝ) + q * s)) derivativeNorm := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hden_pos : 0 < (n : ℝ) + q * s := by positivity
  set θ : ℝ := q * s / ((n : ℝ) + q * s)
  have hθ_pos : 0 < θ := div_pos (mul_pos hq_pos hs) hden_pos
  have h1θ_eq : 1 - θ = (n : ℝ) / ((n : ℝ) + q * s) := by
    dsimp [θ]; field_simp [ne_of_gt hden_pos]; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; positivity
  -- Helper: pointwise a.e. L^∞ bound for any admissible (f, D)
  have hLinf_ae : ∀ (f : E n → ℝ) (D : DerivativeData n),
      MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D → derivativeNorm D < ⊤ →
      ∀ᵐ x : E n ∂volume,
        |f x| ≤ (C₀ + C₁) *
          ((eLpNorm f (ENNReal.ofReal q) volume).toReal) ^ θ *
          ((derivativeNorm D).toReal) ^ (1 - θ) := by
    intro f D hf hD hDfin
    obtain ⟨h1, h2, _⟩ := hmoll f D hf hD hDfin
    set M₀ : ℝ := (eLpNorm f (ENNReal.ofReal q) volume).toReal
    set Mk : ℝ := (derivativeNorm D).toReal
    have hM₀_nonneg : 0 ≤ M₀ := ENNReal.toReal_nonneg
    have hMk_nonneg : 0 ≤ Mk := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hM₀_nonneg with hM₀_zero | hM₀_pos
    · have hf_zero : eLpNorm f (ENNReal.ofReal q) volume = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hM₀_zero.symm |>.resolve_right (ne_of_lt hf.eLpNorm_lt_top)
      have hae0 : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hf.aestronglyMeasurable hp0).mp hf_zero
      filter_upwards [hae0] with x hx
      rw [hx, Pi.zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hM₀_nonneg _))
        (Real.rpow_nonneg hMk_nonneg _)
    · rcases eq_or_lt_of_le hMk_nonneg with hMk_zero | hMk_pos
      · filter_upwards [h2] with x hx
        have hle_all : ∀ m : ℕ, |f x| ≤ C₀ * ((m : ℝ) + 1) ^ (-(n : ℝ) / q) * M₀ := fun m => by
          have ht : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hx1 := hx ((m : ℝ) + 1) ht
          rw [← hMk_zero, mul_zero] at hx1
          have hfx_eq : f x = mollify n k hn f ((m : ℝ) + 1) x := sub_eq_zero.mp (abs_nonpos_iff.mp hx1)
          rw [hfx_eq]
          exact h1 ((m : ℝ) + 1) ht x
        have hlim : Tendsto (fun m : ℕ => C₀ * ((m : ℝ) + 1) ^ (-(n : ℝ) / q) * M₀) atTop (𝓝 0) := by
          have hpow : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-(n : ℝ) / q)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun x : ℝ => x ^ (-((n : ℝ) / q))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (div_pos hn_pos hq_pos)
            have h2 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            simpa only [Function.comp_def, neg_div] using h1.comp h2
          have hmul := (hpow.const_mul C₀).mul_const M₀
          simpa using hmul
        have hfx0 : |f x| ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hle_all)
        exact hfx0.trans (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hM₀_nonneg _))
          (Real.rpow_nonneg hMk_nonneg _))
      · set t : ℝ := (M₀ / Mk) ^ (q / ((n : ℝ) + q * s))
        have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hM₀_pos hMk_pos) _
        have hterm1 : t ^ (-(n : ℝ) / q) * M₀ = M₀ ^ θ * Mk ^ (1 - θ) := by
          dsimp [t]
          rw [← Real.rpow_mul (le_of_lt (div_pos hM₀_pos hMk_pos)),
            Real.div_rpow (le_of_lt hM₀_pos) (le_of_lt hMk_pos)]
          have hexp : q / ((n : ℝ) + q * s) * (-(n : ℝ) / q) = -(1 - θ) := by
            rw [h1θ_eq]; field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos]
          rw [hexp, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hMk_pos), neg_neg]
          have hM0_pow : M₀ ^ (-(1 - θ)) * M₀ = M₀ ^ θ := by
            conv_lhs => arg 2; rw [← Real.rpow_one M₀]
            rw [← Real.rpow_add hM₀_pos]
            congr 1; ring
          calc M₀ ^ (-(1 - θ)) * Mk ^ (1 - θ) * M₀
              = (M₀ ^ (-(1 - θ)) * M₀) * Mk ^ (1 - θ) := by ring
            _ = M₀ ^ θ * Mk ^ (1 - θ) := by rw [hM0_pow]
        have hterm2 : t ^ s * Mk = M₀ ^ θ * Mk ^ (1 - θ) := by
          dsimp [t]
          rw [← Real.rpow_mul (le_of_lt (div_pos hM₀_pos hMk_pos)),
            Real.div_rpow (le_of_lt hM₀_pos) (le_of_lt hMk_pos)]
          have hexp : q / ((n : ℝ) + q * s) * s = θ := by
            dsimp [θ]; field_simp [ne_of_gt hden_pos]
          rw [hexp, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hMk_pos)]
          have hMk_pow : Mk ^ (-θ) * Mk = Mk ^ (1 - θ) := by
            conv_lhs => arg 2; rw [← Real.rpow_one Mk]
            rw [← Real.rpow_add hMk_pos]
            congr 1; ring
          calc M₀ ^ θ * Mk ^ (-θ) * Mk
              = M₀ ^ θ * (Mk ^ (-θ) * Mk) := by ring
            _ = M₀ ^ θ * Mk ^ (1 - θ) := by rw [hMk_pow]
        filter_upwards [h2] with x hx
        have h1x := h1 t ht_pos x
        have h2x := hx t ht_pos
        calc |f x| = |(f x - mollify n k hn f t x) + mollify n k hn f t x| := by ring_nf
          _ ≤ |f x - mollify n k hn f t x| + |mollify n k hn f t x| := abs_add_le _ _
          _ ≤ C₁ * t ^ s * Mk + C₀ * t ^ (-(n : ℝ) / q) * M₀ := add_le_add h2x h1x
          _ = C₁ * (t ^ s * Mk) + C₀ * (t ^ (-(n : ℝ) / q) * M₀) := by ring
          _ = (C₀ + C₁) * M₀ ^ θ * Mk ^ (1 - θ) := by rw [hterm1, hterm2]; ring
  -- Part 1: L^∞ interpolation bound
  refine ⟨⟨C₀ + C₁, by linarith, fun f D hf hD hDfin => ?_⟩, ?_⟩
  · rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [hLinf_ae f D hf hD hDfin] with x hx
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |f x|
        ≤ ENNReal.ofReal ((C₀ + C₁) *
            ((eLpNorm f (ENNReal.ofReal q) volume).toReal) ^ θ *
            ((derivativeNorm D).toReal) ^ (1 - θ)) := ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (C₀ + C₁) *
            (ENNReal.ofReal (eLpNorm f (ENNReal.ofReal q) volume).toReal) ^ θ *
            (ENNReal.ofReal (derivativeNorm D).toReal) ^ (1 - θ) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
            ENNReal.ofReal_mul (by linarith),
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hθ_pos),
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt h1θ_pos)]
      _ = ENNReal.ofReal (C₀ + C₁) *
            (eLpNorm f (ENNReal.ofReal q) volume) ^ θ * (derivativeNorm D) ^ (1 - θ) := by
          rw [ENNReal.ofReal_toReal (ne_of_lt hf.eLpNorm_lt_top),
            ENNReal.ofReal_toReal (ne_of_lt hDfin)]
  -- Part 2: Lip_α interpolation bound for 0 < α ≤ s
  · intro α hα_pos hα_le
    set lam : ℝ := α / s
    have hlam_pos : 0 < lam := div_pos hα_pos hs
    have hlam_le1 : lam ≤ 1 := (div_le_one hs).mpr hα_le
    have h1lam_nonneg : 0 ≤ 1 - lam := by linarith
    set CA : ℝ := (2 : ℝ) ^ (k + 1) * (C₀ + C₁)
    set CB : ℝ := (2 : ℝ) ^ (k + 1) * C₁ + (Real.sqrt (n : ℝ)) ^ (k + 1) * C₂
    have hCA_pos : 0 < CA := by positivity
    have hCB_pos : 0 < CB := by positivity
    set Clip : ℝ := CA ^ (1 - lam) * CB ^ lam
    have hClip_pos : 0 < Clip := mul_pos (Real.rpow_pos_of_pos hCA_pos _) (Real.rpow_pos_of_pos hCB_pos _)
    refine ⟨Clip, hClip_pos, fun f D hf hD hDfin h hh => ?_⟩
    obtain ⟨_, h2, h3⟩ := hmoll f D hf hD hDfin
    set M₀ : ℝ := (eLpNorm f (ENNReal.ofReal q) volume).toReal
    set Mk : ℝ := (derivativeNorm D).toReal
    have hM₀_nonneg : 0 ≤ M₀ := ENNReal.toReal_nonneg
    have hMk_nonneg : 0 ≤ Mk := ENNReal.toReal_nonneg
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    -- Endpoint A (from L^∞ bound)
    have hbdA : ∀ᵐ x : E n ∂volume,
        |(diffOp h)^[k + 1] f x| ≤ CA * M₀ ^ θ * Mk ^ (1 - θ) := by
      have hA1 := diffOp_iterate_ae_bound h (k + 1) (hLinf_ae f D hf hD hDfin)
      filter_upwards [hA1] with x hx
      calc |(diffOp h)^[k + 1] f x|
          ≤ (2 : ℝ) ^ (k + 1) * ((C₀ + C₁) * M₀ ^ θ * Mk ^ (1 - θ)) := hx
        _ = CA * M₀ ^ θ * Mk ^ (1 - θ) := by dsimp [CA]; ring
    -- Endpoint B (from mollification at scale t = ‖h‖)
    have hbdB : ∀ᵐ x : E n ∂volume,
        |(diffOp h)^[k + 1] f x| ≤ CB * Mk * ‖h‖ ^ s := by
      have hdiff_sub : ∀ᵐ x : E n ∂volume,
          |(diffOp h)^[k + 1] (f - mollify n k hn f ‖h‖) x| ≤
            (2 : ℝ) ^ (k + 1) * (C₁ * ‖h‖ ^ s * Mk) := by
        refine diffOp_iterate_ae_bound h (k + 1) ?_
        filter_upwards [h2] with x hx
        exact hx ‖h‖ hh_pos
      have hdiff_smooth : ∀ x : E n,
          |(diffOp h)^[k + 1] (mollify n k hn f ‖h‖) x| ≤
            (Real.sqrt (n : ℝ)) ^ (k + 1) * C₂ * Mk * ‖h‖ ^ s := fun x => by
        have hM_nonneg : 0 ≤ C₂ * ‖h‖ ^ (s - ((k + 1 : ℕ) : ℝ)) * Mk :=
          mul_nonneg (mul_nonneg (le_of_lt hC₂) (Real.rpow_nonneg (le_of_lt hh_pos) _)) hMk_nonneg
        have hmvt := abs_iterate_diffOp_le (k + 1) h hM_nonneg
          (coordDeriv_mollify_differentiable hn (hf.locallyIntegrable hp1) hh_pos)
          (h3 ‖h‖ hh_pos) x
        have hpow_comb : ‖h‖ ^ (k + 1) * ‖h‖ ^ (s - ((k + 1 : ℕ) : ℝ)) = ‖h‖ ^ s := by
          rw [← Real.rpow_natCast ‖h‖ (k + 1), ← Real.rpow_add hh_pos]
          congr 1; ring
        calc |(diffOp h)^[k + 1] (mollify n k hn f ‖h‖) x|
            ≤ (Real.sqrt (n : ℝ) * ‖h‖) ^ (k + 1) * (C₂ * ‖h‖ ^ (s - ((k + 1 : ℕ) : ℝ)) * Mk) := hmvt
          _ = (Real.sqrt (n : ℝ)) ^ (k + 1) * C₂ * Mk * (‖h‖ ^ (k + 1) * ‖h‖ ^ (s - ((k + 1 : ℕ) : ℝ))) := by
              rw [mul_pow]; ring
          _ = (Real.sqrt (n : ℝ)) ^ (k + 1) * C₂ * Mk * ‖h‖ ^ s := by rw [hpow_comb]
      filter_upwards [hdiff_sub] with x hx1
      have hdecomp : (diffOp h)^[k + 1] f x =
          (diffOp h)^[k + 1] (f - mollify n k hn f ‖h‖) x +
          (diffOp h)^[k + 1] (mollify n k hn f ‖h‖) x := by
        have hsub := congrFun (diffOp_iterate_sub h (k + 1) f (mollify n k hn f ‖h‖)) x
        simp only [Pi.sub_apply] at hsub
        linarith
      calc |(diffOp h)^[k + 1] f x|
          ≤ |(diffOp h)^[k + 1] (f - mollify n k hn f ‖h‖) x| +
            |(diffOp h)^[k + 1] (mollify n k hn f ‖h‖) x| := by rw [hdecomp]; exact abs_add_le _ _
        _ ≤ (2 : ℝ) ^ (k + 1) * (C₁ * ‖h‖ ^ s * Mk) +
            (Real.sqrt (n : ℝ)) ^ (k + 1) * C₂ * Mk * ‖h‖ ^ s := add_le_add hx1 (hdiff_smooth x)
        _ = CB * Mk * ‖h‖ ^ s := by dsimp [CB]; ring
    -- Handle M₀ = 0 or Mk = 0 first to avoid 0^0 ambiguity in Real vs ENNReal
    rcases eq_or_lt_of_le hM₀_nonneg with hM₀_zero | hM₀_pos
    · have hf_zero : eLpNorm f (ENNReal.ofReal q) volume = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hM₀_zero.symm |>.resolve_right (ne_of_lt hf.eLpNorm_lt_top)
      have hae0 : ∀ᵐ x : E n ∂volume, |f x| ≤ 0 := by
        filter_upwards [(eLpNorm_eq_zero_iff hf.aestronglyMeasurable hp0).mp hf_zero] with x hx
        rw [hx, Pi.zero_apply, abs_zero]
      have hΔ0 := diffOp_iterate_ae_bound h (k + 1) hae0
      change eLpNorm ((diffOp h)^[k + 1] f) ∞ volume ≤ _
      rw [eLpNorm_exponent_top]
      refine (eLpNormEssSup_le_of_ae_enorm_bound (C := 0) ?_).trans bot_le
      filter_upwards [hΔ0] with x hx
      rw [mul_zero] at hx
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_eq_zero.mpr hx |>.le
    · rcases eq_or_lt_of_le hMk_nonneg with hMk_zero | hMk_pos
      · change eLpNorm ((diffOp h)^[k + 1] f) ∞ volume ≤ _
        rw [eLpNorm_exponent_top]
        refine (eLpNormEssSup_le_of_ae_enorm_bound (C := 0) ?_).trans bot_le
        filter_upwards [hbdB] with x hx
        rw [← hMk_zero, mul_zero, zero_mul] at hx
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_eq_zero.mpr hx |>.le
      · -- Main case: 0 < M₀ and 0 < Mk, combine endpoints via geometric mean
        change eLpNorm ((diffOp h)^[k + 1] f) ∞ volume ≤ _
        rw [eLpNorm_exponent_top]
        refine eLpNormEssSup_le_of_ae_enorm_bound ?_
        filter_upwards [hbdA, hbdB] with x hxA hxB
        have hgeom := rpow_geom_mean_le (abs_nonneg _)
          (by positivity) (by positivity) hxA hxB (le_of_lt hlam_pos) hlam_le1
        have hexpand :
            (CA * M₀ ^ θ * Mk ^ (1 - θ)) ^ (1 - lam) * (CB * Mk * ‖h‖ ^ s) ^ lam =
            Clip * M₀ ^ (θ * (1 - lam)) * Mk ^ ((1 - θ) * (1 - lam) + lam) * ‖h‖ ^ α := by
          rw [Real.mul_rpow (mul_nonneg (le_of_lt hCA_pos) (Real.rpow_nonneg (le_of_lt hM₀_pos) _))
              (Real.rpow_nonneg (le_of_lt hMk_pos) _),
            Real.mul_rpow (le_of_lt hCA_pos) (Real.rpow_nonneg (le_of_lt hM₀_pos) _),
            Real.mul_rpow (mul_nonneg (le_of_lt hCB_pos) (le_of_lt hMk_pos))
              (Real.rpow_nonneg (le_of_lt hh_pos) _),
            Real.mul_rpow (le_of_lt hCB_pos) (le_of_lt hMk_pos),
            ← Real.rpow_mul (le_of_lt hM₀_pos),
            ← Real.rpow_mul (le_of_lt hMk_pos),
            ← Real.rpow_mul (le_of_lt hh_pos),
            Real.rpow_add hMk_pos]
          have hsα : s * lam = α := mul_div_cancel₀ α (ne_of_gt hs)
          rw [hsα]
          dsimp [Clip]
          ring
        rw [hexpand] at hgeom
        rw [Real.enorm_eq_ofReal_abs]
        have hM₀_exp_nonneg : 0 ≤ θ * (1 - lam) := mul_nonneg (le_of_lt hθ_pos) h1lam_nonneg
        have hMk_exp_nonneg : 0 ≤ (1 - θ) * (1 - lam) + lam := by positivity
        calc ENNReal.ofReal |(diffOp h)^[k + 1] f x|
            ≤ ENNReal.ofReal (Clip * M₀ ^ (θ * (1 - lam)) *
                Mk ^ ((1 - θ) * (1 - lam) + lam) * ‖h‖ ^ α) := ENNReal.ofReal_le_ofReal hgeom
          _ = ENNReal.ofReal Clip *
                (ENNReal.ofReal M₀) ^ (θ * (1 - lam)) *
                (ENNReal.ofReal Mk) ^ ((1 - θ) * (1 - lam) + lam) *
                ENNReal.ofReal (‖h‖ ^ α) := by
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (le_of_lt hClip_pos),
                ENNReal.ofReal_rpow_of_nonneg (le_of_lt hM₀_pos) hM₀_exp_nonneg,
                ENNReal.ofReal_rpow_of_nonneg (le_of_lt hMk_pos) hMk_exp_nonneg]
          _ = ENNReal.ofReal Clip *
                (eLpNorm f (ENNReal.ofReal q) volume) ^ (θ * (1 - α / s)) *
                (derivativeNorm D) ^ ((1 - θ) * (1 - α / s) + α / s) *
                ENNReal.ofReal (‖h‖ ^ α) := by
              dsimp [M₀, Mk, lam]
              rw [ENNReal.ofReal_toReal (ne_of_lt hf.eLpNorm_lt_top),
                ENNReal.ofReal_toReal (ne_of_lt hDfin)]

/-- Proof of `OMA.S_mo_84106.main`. -/
theorem main_proof :
    ∀ n k : ℕ, 0 < n → 0 < k → ∀ q : ℝ, 1 ≤ q →
      InterpolationBounds (n := n) k q k (q * k / (n + q * k)) (derivBMO k) ∧
      ∀ r : ℝ, 1 ≤ r → (n : ℝ) < r * k →
        InterpolationBounds (n := n) k q (k - n / r)
          ((q / r) / (n / (r * k - n) + q / r))
          (fun D => eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume) := by
  intro n k hn hk q hq
  refine ⟨?_, ?_⟩
  · obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hmoll⟩ := mollify_estimates_bmo hn hk hq
    exact interpolationBounds_of_mollify hn hq (by exact_mod_cast hk) hC₀ hC₁ hC₂ hmoll
  · intro r hr hnrk
    have hr_pos : 0 < r := by linarith
    have hs_pos : 0 < (k : ℝ) - (n : ℝ) / r := by
      rw [sub_pos, div_lt_iff₀ hr_pos]; linarith
    have hθ_eq : (q / r) / ((n : ℝ) / (r * (k : ℝ) - (n : ℝ)) + q / r) =
        q * ((k : ℝ) - (n : ℝ) / r) / ((n : ℝ) + q * ((k : ℝ) - (n : ℝ) / r)) := by
      have h1 : r * (k : ℝ) - (n : ℝ) ≠ 0 := by linarith
      have h2 : (n : ℝ) + q * ((k : ℝ) - (n : ℝ) / r) ≠ 0 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hq_pos : 0 < q := by linarith
        positivity
      have h3 : (n : ℝ) / (r * (k : ℝ) - (n : ℝ)) + q / r ≠ 0 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hq_pos : 0 < q := by linarith
        have hsub_pos : 0 < r * (k : ℝ) - (n : ℝ) := by linarith
        positivity
      field_simp [ne_of_gt hr_pos, h1, h2, h3]
    rw [hθ_eq]
    obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hmoll⟩ := mollify_estimates_sobolev hn hk hq hr hnrk
    exact interpolationBounds_of_mollify hn hq hs_pos hC₀ hC₁ hC₂ hmoll

end ScaleBalancing


end MO84106

theorem OMA.solution : type_of% @OMA.S_mo_84106.main :=
  MO84106.main_proof
