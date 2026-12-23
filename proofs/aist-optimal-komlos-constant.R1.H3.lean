import OMAReductions.R_aist_optimal_komlos_constant_R1
import Mathlib

-- Step aist-optimal-komlos-constant.R1.H3: hypothesis H3 of reduction aist-optimal-komlos-constant.R1
-- Credit: @vadimloginov

/-!
The scalar inequality `G(π / C₀) ≤ 1` at `C₀ = 6.90129` (margin about `4·10⁻⁶`).

* Pointwise, `exp (-(s²)/2)` is at most its Taylor polynomial of degree `< 10` in `-(s²)/2` plus the
  remainder bound of `Real.exp_bound` (valid since `s² ≤ 2` on the range `s ≤ 6 π / (2 C₀) < 1.37`).
* Integrating this polynomial in `s` and then against `6 - t` over `[0, 6]` gives an explicit
  polynomial `T c` in `c = π / (2 C₀)`.
* With `3.141592 < π < 3.141593`, each monomial of `T c` is bounded, so `T c ≤ 7.5198564`, and
  `7.5198564 / 3 ≤ √(2π)` finishes, since the left side is at most `T c / (3 √(2π))`.
-/

open Real intervalIntegral Finset

namespace OMA.KomlosH3


noncomputable def a (i : ℕ) : ℝ := (-1 / 2 : ℝ) ^ i / (i.factorial : ℝ)

noncomputable def E : ℝ := (1 / 2 : ℝ) ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))

noncomputable def P (b : ℝ) : ℝ :=
  ∑ i ∈ range 10, a i * (b ^ (2 * i + 1) / (2 * i + 1)) + E * (b ^ 21 / 21)

lemma pt (s : ℝ) (hs : s ^ 2 ≤ 2) :
    exp (-(s ^ 2) / 2) ≤ ∑ i ∈ range 10, a i * s ^ (2 * i) + E * s ^ 20 := by
  have hx : |-(s ^ 2) / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have h := Real.exp_bound hx (n := 10) (by norm_num)
  have h1 := (abs_le.1 h).2
  have hsum : ∑ m ∈ range 10, (-(s ^ 2) / 2) ^ m / (m.factorial : ℝ) =
      ∑ i ∈ range 10, a i * s ^ (2 * i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [a]
    rw [pow_mul, show -(s ^ 2) / 2 = (-1 / 2) * s ^ 2 by ring, mul_pow]
    ring
  have habs : |-(s ^ 2) / 2| ^ 10 = (1 / 2) ^ 10 * s ^ 20 := by
    rw [abs_of_nonpos (by nlinarith [sq_nonneg s])]; ring
  rw [hsum, habs] at h1
  have hE : (1 / 2 : ℝ) ^ 10 * s ^ 20 * ((Nat.succ 10 : ℕ) / ((Nat.factorial 10 : ℕ) * (10 : ℕ))) =
      E * s ^ 20 := by
    simp only [E]; push_cast; ring
  push_cast at h1 hE
  linarith

lemma inner (b : ℝ) (hb : 0 ≤ b) (hb2 : b ^ 2 ≤ 2) :
    ∫ s in (0 : ℝ)..b, exp (-(s ^ 2) / 2) ≤ P b := by
  have hU : ∫ s in (0 : ℝ)..b, (∑ i ∈ range 10, a i * s ^ (2 * i) + E * s ^ 20) = P b := by
    rw [integral_add, integral_finsetSum]
    · simp only [integral_const_mul, integral_pow, P]
      push_cast
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]; norm_num
    · intro i _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← hU]
  apply integral_mono_on hb (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro s hs
  apply pt
  nlinarith [hs.1, hs.2]

lemma J (n : ℕ) : ∫ t in (0 : ℝ)..6, (6 - t) * t ^ n = 6 ^ (n + 2) / ((n + 1) * (n + 2)) := by
  have : (fun t : ℝ => (6 - t) * t ^ n) = fun t => 6 * t ^ n - t ^ (n + 1) := by
    funext t; ring
  rw [this, integral_sub, integral_const_mul, integral_pow, integral_pow]
  · have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

noncomputable def T (c : ℝ) : ℝ :=
  ∑ i ∈ range 10, a i * (c ^ (2 * i + 1) / (2 * i + 1)) *
      (6 ^ (2 * i + 3) / ((2 * i + 2) * (2 * i + 3))) +
    E * (c ^ 21 / 21) * (6 ^ 23 / (22 * 23))

lemma outer (k c : ℝ) :
    ∫ t in (0 : ℝ)..6, (6 - t) * (k * P (c * t)) = k * T c := by
  have hf : (fun t : ℝ => (6 - t) * (k * P (c * t))) = fun t =>
      ∑ i ∈ range 10, (k * a i * (c ^ (2 * i + 1) / (2 * i + 1))) * ((6 - t) * t ^ (2 * i + 1)) +
        (k * E * (c ^ 21 / 21)) * ((6 - t) * t ^ 21) := by
    funext t
    simp only [P, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow]; ring
    · rw [mul_pow]; ring
  rw [hf, integral_add, integral_finsetSum]
  · simp only [integral_const_mul, J, T, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      push_cast; ring
    · push_cast; ring
  · intro i _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma final (c : ℝ) (h1 : (3141592 / 1000000 : ℝ) / (2 * (690129 / 100000)) ≤ c)
    (h2 : c ≤ (3141593 / 1000000 : ℝ) / (2 * (690129 / 100000))) :
    T c ≤ 75198564 / 10000000 := by
  have h0 : 0 ≤ c := le_trans (by norm_num) h1
  have l0 : (0 : ℝ) ≤ 3141592 / 1000000 / (2 * (690129 / 100000)) := by norm_num
  simp only [T, a, E, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  nlinarith [pow_le_pow_left₀ h0 h2 1, pow_le_pow_left₀ l0 h1 3, pow_le_pow_left₀ h0 h2 5,
    pow_le_pow_left₀ l0 h1 7, pow_le_pow_left₀ h0 h2 9, pow_le_pow_left₀ l0 h1 11,
    pow_le_pow_left₀ h0 h2 13, pow_le_pow_left₀ l0 h1 15, pow_le_pow_left₀ h0 h2 17,
    pow_le_pow_left₀ l0 h1 19, pow_le_pow_left₀ h0 h2 21]

end OMA.KomlosH3

open OMA.KomlosH3 in
theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H3 := by
  unfold OMA.R_aist_optimal_komlos_constant_R1.H3
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  set c : ℝ := Real.pi / (2 * (690129 / 100000)) with hc
  have hc1 : (3141592 / 1000000 : ℝ) / (2 * (690129 / 100000)) ≤ c := by
    rw [hc]; apply div_le_div_of_nonneg_right _ (by norm_num); norm_num at hπ1 ⊢; linarith
  have hc2 : c ≤ (3141593 / 1000000 : ℝ) / (2 * (690129 / 100000)) := by
    rw [hc]; apply div_le_div_of_nonneg_right _ (by norm_num); norm_num at hπ2 ⊢; linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc1
  have hr : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hcont : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 2) := by fun_prop
  have hprim : Continuous fun b : ℝ => ∫ s in (0 : ℝ)..b, Real.exp (-(s ^ 2) / 2) :=
    intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
  have hg : Continuous fun t : ℝ => (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) := by
    have : Continuous fun t : ℝ => Real.pi * t / (2 * (690129 / 100000 : ℝ)) := by fun_prop
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul (hprim.comp this))
  have hP : Continuous fun t : ℝ => (6 - t) * (4 / Real.sqrt (2 * Real.pi) * P (c * t)) := by
    simp only [P]; fun_prop
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 6) (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 6)
    (hP.intervalIntegrable (μ := MeasureTheory.volume) 0 6) (fun t ht => by
      apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : Real.pi * t / (2 * (690129 / 100000)) = c * t := by rw [hc]; ring
      rw [he]
      have ht0 := ht.1
      have ht6 := ht.2
      apply inner _ (mul_nonneg hc0 ht0)
      have : c * t ≤ 3141593 / 1000000 / (2 * (690129 / 100000)) * 6 :=
        mul_le_mul hc2 ht6 ht0 (by norm_num)
      have : 0 ≤ c * t := mul_nonneg hc0 ht0
      nlinarith)
  rw [outer] at hmono
  have hT := final c hc1 hc2
  have hsq : (75198564 / 10000000 : ℝ) / 3 ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hk : 4 / Real.sqrt (2 * Real.pi) * T c ≤ 12 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith
  nlinarith
