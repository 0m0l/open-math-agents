import OMAStatements.S_mo_480598
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof for MathOverflow 480598: Primitive Multiplier of a Ramanujan Series

We prove all parts of the main theorem:
1. Exact level-signature correspondence `4 sin²(π / s) = 1, 2, 3, 4` for `s = 6, 4, 3, 2`.
2. Universal multiplier properties (positivity, reciprocal duality, self-dual value `1`,
   strict monotonicity on `(0, 1)`, singular-value recovery from `z₀ = 4 α₀ (1 - α₀)`),
   Gauss Picard-Fuchs ODE, and constant Wronskian for all `s > 1`.
3. Exact AGM limit, elliptic integral / Wallis / binomial series identification
   `₂F₁(1/2, 1/2; 1; α) = AGM(1, √(1 - α))⁻¹`, Landen modular doubling
   `m₂(4 t / (1 + t)²) = 2 m₂(t²)`, and exact singular-value evaluations at
   `α₀ = (√2 - 1)²` and `α₀ = (√2 - 1)⁴`.
-/

namespace OMA.P_mo_480598

open OMA.S_mo_480598

section LevelSignature

private lemma level_signature_identities :
    4 * (Real.sin (Real.pi / 6)) ^ 2 = 1 ∧
    4 * (Real.sin (Real.pi / 4)) ^ 2 = 2 ∧
    4 * (Real.sin (Real.pi / 3)) ^ 2 = 3 ∧
    4 * (Real.sin (Real.pi / 2)) ^ 2 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.sin_pi_div_six]; norm_num
  · rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  · rw [Real.sin_pi_div_two]; norm_num

end LevelSignature

section PowerSeriesAndODE

private lemma const_on_Ioo_of_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    f x = f y := by
  have hlt : ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u < v → f u = f v := by
    intro u v hu hv huv
    have hcont : ContinuousOn f (Set.Icc u v) := by
      intro z hz
      exact (hderiv z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo u v, HasDerivAt f 0 z := fun z hz =>
      hderiv z ⟨lt_trans hu.1 hz.1, lt_trans hz.2 hv.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) huv hcont hdiff
    have hsub : f v - f u = 0 := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  rcases lt_trichotomy x y with h | h | h
  · exact hlt x y hx hy h
  · rw [h]
  · exact (hlt y x hy hx h).symm

private lemma pow_sub_pow_sub_linear_bound {x x₀ r : ℝ} (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hx₀ : |x₀| ≤ r) :
    ∀ n : ℕ, |x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀)| ≤
      |x - x₀| ^ 2 * (n : ℝ) ^ 2 * r ^ (n - 2) := by
  intro n
  cases n with
  | zero =>
    simp
  | succ m =>
    cases m with
    | zero =>
      simp
      positivity
    | succ k =>
      have hgeom : ∀ j : ℕ, x ^ j - x₀ ^ j =
          (x - x₀) * ∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ]
          have h1 : x ^ (j + 1) - x₀ ^ (j + 1) =
              x₀ * (x ^ j - x₀ ^ j) + (x - x₀) * x ^ j := by ring
          rw [h1, ih]
          have h2 : ∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - i) =
              x₀ * ∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i < j := Finset.mem_range.mp hi
            have hexp : j - i = (j - 1 - i) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          have h3 : j - j = 0 := Nat.sub_self j
          simp only [Nat.add_sub_cancel, h3, pow_zero, mul_one]
          rw [h2]
          ring
      have hmain : x ^ (k + 2) - x₀ ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x₀ ^ (k + 1) * (x - x₀) =
          (x - x₀) ^ 2 * ∑ j ∈ Finset.range (k + 2),
            (∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i)) * x₀ ^ (k + 1 - j) := by
        have hstep1 : x ^ (k + 2) - x₀ ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x₀ ^ (k + 1) * (x - x₀) =
            (x - x₀) * ∑ j ∈ Finset.range (k + 2),
              (x ^ j - x₀ ^ j) * x₀ ^ (k + 1 - j) := by
          rw [hgeom (k + 2)]
          have hconst : ((k + 2 : ℕ) : ℝ) * x₀ ^ (k + 1) =
              ∑ j ∈ Finset.range (k + 2), x₀ ^ j * x₀ ^ (k + 1 - j) := by
            have hterm : ∀ j ∈ Finset.range (k + 2),
                x₀ ^ j * x₀ ^ (k + 1 - j) = x₀ ^ (k + 1) := by
              intro j hj
              rw [← pow_add]
              congr 1
              have : j < k + 2 := Finset.mem_range.mp hj
              omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hconst, mul_comm (∑ j ∈ Finset.range (k + 2), _), ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : k + 2 - 1 - j = k + 1 - j := by omega
          rw [hsub]
          ring
        rw [hstep1]
        have hstep2 : ∑ j ∈ Finset.range (k + 2), (x ^ j - x₀ ^ j) * x₀ ^ (k + 1 - j) =
            (x - x₀) * ∑ j ∈ Finset.range (k + 2),
              (∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i)) * x₀ ^ (k + 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgeom j]
          ring
        rw [hstep2]
        ring
      change |x ^ (k + 2) - x₀ ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x₀ ^ (k + 1) * (x - x₀)| ≤
        |x - x₀| ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2 - 2)
      rw [hmain, abs_mul, abs_pow]
      have hsum_bound :
          |∑ j ∈ Finset.range (k + 2),
            (∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i)) * x₀ ^ (k + 1 - j)| ≤
          ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ k := by
        calc
          |∑ j ∈ Finset.range (k + 2),
              (∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i)) * x₀ ^ (k + 1 - j)|
              ≤ ∑ j ∈ Finset.range (k + 2),
                  |(∑ i ∈ Finset.range j, x ^ i * x₀ ^ (j - 1 - i)) * x₀ ^ (k + 1 - j)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (k + 2), ((k + 2 : ℕ) : ℝ) * r ^ k := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjlt : j < k + 2 := Finset.mem_range.mp hj
                rw [abs_mul, abs_pow]
                cases j with
                | zero =>
                  simp only [Finset.range_zero, Finset.sum_empty, abs_zero, zero_mul]
                  positivity
                | succ j' =>
                  have hinner : |∑ i ∈ Finset.range (j' + 1), x ^ i * x₀ ^ (j' - i)| ≤
                      ((j' + 1 : ℕ) : ℝ) * r ^ j' := by
                    calc
                      |∑ i ∈ Finset.range (j' + 1), x ^ i * x₀ ^ (j' - i)|
                          ≤ ∑ i ∈ Finset.range (j' + 1), |x ^ i * x₀ ^ (j' - i)| :=
                            Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _i ∈ Finset.range (j' + 1), r ^ j' := by
                            refine Finset.sum_le_sum fun i hi => ?_
                            have hilt : i < j' + 1 := Finset.mem_range.mp hi
                            rw [abs_mul, abs_pow, abs_pow]
                            calc
                              |x| ^ i * |x₀| ^ (j' - i) ≤ r ^ i * r ^ (j' - i) :=
                                mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx i)
                                  (pow_le_pow_left₀ (abs_nonneg x₀) hx₀ (j' - i))
                                  (pow_nonneg (abs_nonneg x₀) _) (pow_nonneg hr _)
                              _ = r ^ (i + (j' - i)) := (pow_add r i (j' - i)).symm
                              _ = r ^ j' := by congr 1; omega
                      _ = ((j' + 1 : ℕ) : ℝ) * r ^ j' := by
                            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  have hle1 : |x₀| ^ (k + 1 - (j' + 1)) ≤ r ^ (k - j') := by
                    have : k + 1 - (j' + 1) = k - j' := by omega
                    rw [this]
                    exact pow_le_pow_left₀ (abs_nonneg x₀) hx₀ (k - j')
                  calc
                    |∑ i ∈ Finset.range (j' + 1), x ^ i * x₀ ^ (j' + 1 - 1 - i)| *
                        |x₀| ^ (k + 1 - (j' + 1))
                        ≤ (((j' + 1 : ℕ) : ℝ) * r ^ j') * r ^ (k - j') := by
                          simpa only [Nat.add_sub_cancel] using
                            mul_le_mul hinner hle1 (pow_nonneg (abs_nonneg x₀) _)
                              (by positivity)
                    _ = ((j' + 1 : ℕ) : ℝ) * r ^ k := by
                          rw [mul_assoc, ← pow_add]
                          congr 2
                          omega
                    _ ≤ ((k + 2 : ℕ) : ℝ) * r ^ k := by
                          gcongr
          _ = ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ k := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                ring
      have hsub2 : k + 2 - 2 = k := by omega
      rw [hsub2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_bound (sq_nonneg _)

private lemma summable_power_series_of_poly_bound {c : ℕ → ℝ} {C r : ℝ} (p : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ p) :
    Summable (fun n : ℕ => |c n| * r ^ n) := by
  have hsum : Summable (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ p * r ^ n)) := by
    have hshift : Summable (fun n : ℕ => ((n : ℝ) ^ p * r ^ n)) :=
      summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have hshift1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hshift
    by_cases hrpos : r = 0
    · subst hrpos
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
    · have hdiv : Summable (fun n : ℕ => r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ p * r ^ (n + 1))) :=
        hshift1.mul_left r⁻¹
      have heq : (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ p * r ^ n)) =
          fun n : ℕ => C * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ p * r ^ (n + 1))) := by
        ext n
        rw [pow_succ]
        field_simp [hrpos]
      rw [heq]
      exact hdiv.mul_left C
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)) ?_ hsum
  intro n
  have h1 := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hr0 n)
  linarith [mul_assoc C (((n + 1 : ℕ) : ℝ) ^ p) (r ^ n)]

private lemma hasDerivAt_power_series {c : ℕ → ℝ} {C : ℝ} (p : ℕ) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ p)
    {x₀ : ℝ} (hx₀ : |x₀| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, c n * x ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * x₀ ^ n) x₀ := by
  set r : ℝ := (|x₀| + 1) / 2 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith [hr_def]
  have hx₀r : |x₀| < r := by linarith [hr_def]
  have hsum_x : ∀ x : ℝ, |x| ≤ r → Summable (fun n : ℕ => c n * x ^ n) := by
    intro x hx
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
      (summable_power_series_of_poly_bound p hr0 hr1 hc)
    intro n
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)
  have hsum_d : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c (n + 1) * x₀ ^ n) := by
    have hc' : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * c (n + 1)| ≤
        (C * (2 : ℝ) ^ p) * ((n + 1 : ℕ) : ℝ) ^ (p + 1) := by
      intro n
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : |c (n + 1)| ≤ C * ((n + 2 : ℕ) : ℝ) ^ p := hc (n + 1)
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have h3 : ((n + 2 : ℕ) : ℝ) ^ p ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ p :=
        pow_le_pow_left₀ (by positivity) h2 p
      calc
        ((n + 1 : ℕ) : ℝ) * |c (n + 1)|
            ≤ ((n + 1 : ℕ) : ℝ) * (C * (2 * ((n + 1 : ℕ) : ℝ)) ^ p) := by
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_left h3 hC)
        _ = (C * (2 : ℝ) ^ p) * ((n + 1 : ℕ) : ℝ) ^ (p + 1) := by
              rw [mul_pow, pow_succ]
              ring
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
      (summable_power_series_of_poly_bound (p + 1) hr0 hr1 hc')
    intro n
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x₀) (le_of_lt hx₀r) n)
      (abs_nonneg _)
  have hsum_err : Summable (fun n : ℕ => |c n| * (n : ℝ) ^ 2 * r ^ (n - 2)) := by
    have hshift : Summable (fun k : ℕ => |c (k + 2)| * ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ k) := by
      have hc2 : ∀ k : ℕ, |c (k + 2) * ((k + 2 : ℕ) : ℝ) ^ 2| ≤
          (C * (3 : ℝ) ^ (p + 2)) * ((k + 1 : ℕ) : ℝ) ^ (p + 2) := by
        intro k
        rw [abs_mul, abs_of_nonneg (sq_nonneg (((k + 2 : ℕ) : ℝ)))]
        have h1 : |c (k + 2)| ≤ C * ((k + 3 : ℕ) : ℝ) ^ p := hc (k + 2)
        have h2 : ((k + 3 : ℕ) : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h3 : ((k + 2 : ℕ) : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc
          |c (k + 2)| * ((k + 2 : ℕ) : ℝ) ^ 2
              ≤ (C * (3 * ((k + 1 : ℕ) : ℝ)) ^ p) * (3 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
                gcongr
                exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 p) hC)
          _ = (C * (3 : ℝ) ^ (p + 2)) * ((k + 1 : ℕ) : ℝ) ^ (p + 2) := by
                rw [mul_pow, mul_pow, pow_add, pow_add]
                ring
      have hs := summable_power_series_of_poly_bound (p + 2) hr0 hr1 hc2
      refine hs.congr fun k => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (((k + 2 : ℕ) : ℝ)))]
    rw [← summable_nat_add_iff 2]
    exact hshift.congr fun k => by simp
  set K : ℝ := ∑' n : ℕ, |c n| * (n : ℝ) ^ 2 * r ^ (n - 2)
  have hK : 0 ≤ K := tsum_nonneg fun n => by positivity
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  set δ : ℝ := min (r - |x₀|) (ε / (K + 1))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hxr : |x| ≤ r := by
    have h1 : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
    have h2 : |x - x₀| < r - |x₀| := lt_of_lt_of_le hx (min_le_left _ _)
    linarith
  have hsum_d_base : Summable (fun n : ℕ => c n * ((n : ℝ) * x₀ ^ (n - 1))) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_d.congr fun n => by simp only [Nat.add_sub_cancel]; ring
  have hsum_d_shift : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * x₀ ^ n =
      ∑' n : ℕ, c n * ((n : ℝ) * x₀ ^ (n - 1)) := by
    rw [hsum_d_base.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun n => by ring
  have hsum_d0 : Summable (fun n : ℕ => c n * ((n : ℝ) * x₀ ^ (n - 1)) * (x - x₀)) := by
    have h0 : Summable (fun n : ℕ => c n * ((n : ℝ) * x₀ ^ (n - 1))) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_d.congr fun n => by simp only [Nat.add_sub_cancel]; ring
    exact h0.mul_right (x - x₀)
  have hdiff :
      (∑' n : ℕ, c n * x ^ n) - (∑' n : ℕ, c n * x₀ ^ n) -
        (x - x₀) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * x₀ ^ n) =
      ∑' n : ℕ, c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀)) := by
    rw [hsum_d_shift, mul_comm (x - x₀), ← tsum_mul_right,
      ← (hsum_x x hxr).tsum_sub (hsum_x x₀ (le_of_lt hx₀r)),
      ← ((hsum_x x hxr).sub (hsum_x x₀ (le_of_lt hx₀r))).tsum_sub hsum_d0]
    refine tsum_congr fun n => by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hdiff]
  have hterm_le : ∀ n : ℕ,
      |c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))| ≤
      |x - x₀| ^ 2 * (|c n| * (n : ℝ) ^ 2 * r ^ (n - 2)) := by
    intro n
    rw [abs_mul]
    calc
      |c n| * |x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀)|
          ≤ |c n| * (|x - x₀| ^ 2 * (n : ℝ) ^ 2 * r ^ (n - 2)) :=
            mul_le_mul_of_nonneg_left
              (pow_sub_pow_sub_linear_bound hr0 hxr (le_of_lt hx₀r) n) (abs_nonneg _)
      _ = |x - x₀| ^ 2 * (|c n| * (n : ℝ) ^ 2 * r ^ (n - 2)) := by ring
  have hsum_abs : Summable (fun n : ℕ =>
      |c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hsum_err.mul_left _)
  have habs_le :
      |∑' n : ℕ, c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))| ≤
      |x - x₀| ^ 2 * K := by
    calc
      |∑' n : ℕ, c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))|
          ≤ ∑' n : ℕ, |c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))| := by
            have hsum_norm : Summable (fun n : ℕ =>
                ‖c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))‖) := by
              simpa only [Real.norm_eq_abs] using hsum_abs
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, |x - x₀| ^ 2 * (|c n| * (n : ℝ) ^ 2 * r ^ (n - 2)) :=
            hsum_abs.tsum_le_tsum hterm_le (hsum_err.mul_left _)
      _ = |x - x₀| ^ 2 * K := tsum_mul_left
  calc
    |∑' n : ℕ, c n * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀))|
        ≤ |x - x₀| ^ 2 * K := habs_le
    _ = |x - x₀| * (|x - x₀| * K) := by ring
    _ ≤ |x - x₀| * ε := by
          gcongr
          have hxe : |x - x₀| ≤ ε / (K + 1) := le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
          calc
            |x - x₀| * K ≤ (ε / (K + 1)) * K := by gcongr
            _ ≤ (ε / (K + 1)) * (K + 1) := by gcongr; linarith
            _ = ε := div_mul_cancel₀ ε (by linarith)
    _ = ε * |x - x₀| := mul_comm _ _

private noncomputable def hypCoeff (s : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, ((1 / s + (k : ℝ)) * (1 - 1 / s + (k : ℝ)))) /
    ((n.factorial : ℝ) ^ 2)

private lemma hyp2F1_eq_tsum (s α : ℝ) :
    hyp2F1 s α = ∑' n : ℕ, hypCoeff s n * α ^ n := rfl

private lemma hypCoeff_zero (s : ℝ) : hypCoeff s 0 = 1 := by
  simp [hypCoeff]

private lemma hypCoeff_succ (s : ℝ) (n : ℕ) :
    hypCoeff s (n + 1) =
      hypCoeff s n * ((1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ))) / ((n + 1 : ℝ) ^ 2) := by
  simp only [hypCoeff, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hn1]

private lemma hypCoeff_pos {s : ℝ} (hs : 1 < s) (n : ℕ) : 0 < hypCoeff s n := by
  have h0 : 0 < 1 / s := by positivity
  have h1 : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs
  induction n with
  | zero => rw [hypCoeff_zero]; norm_num
  | succ n ih =>
    rw [hypCoeff_succ]
    have hnum : 0 < (1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ)) := by
      apply mul_pos <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity

private lemma hypCoeff_le_one {s : ℝ} (hs : 1 < s) (n : ℕ) : hypCoeff s n ≤ 1 := by
  have h0 : 0 < 1 / s := by positivity
  have h1 : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs
  induction n with
  | zero => rw [hypCoeff_zero]
  | succ n ih =>
    rw [hypCoeff_succ]
    have hnum : (1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ)) ≤ ((n + 1 : ℝ) ^ 2) := by
      have hprod : (1 / s) * (1 - 1 / s) ≤ 1 := by nlinarith
      nlinarith
    have hpos : 0 < (n + 1 : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    calc
      hypCoeff s n * ((1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ)))
          ≤ 1 * ((n + 1 : ℝ) ^ 2) :=
            mul_le_mul ih hnum (by positivity) zero_le_one
      _ = (n + 1 : ℝ) ^ 2 := one_mul _

private lemma hyp2F1_summable {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    Summable (fun n : ℕ => hypCoeff s n * α ^ n) := by
  refine Summable.of_abs ?_
  have hgeom : Summable (fun n : ℕ => |α| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg α) hα
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hgeom
  intro n
  rw [abs_mul, abs_pow, abs_of_pos (hypCoeff_pos hs n)]
  calc
    hypCoeff s n * |α| ^ n ≤ 1 * |α| ^ n :=
      mul_le_mul_of_nonneg_right (hypCoeff_le_one hs n) (pow_nonneg (abs_nonneg α) n)
    _ = |α| ^ n := one_mul _

private lemma hyp2F1_ge_one {s α : ℝ} (hs : 1 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    1 ≤ hyp2F1 s α := by
  rw [hyp2F1_eq_tsum]
  have hsum := hyp2F1_summable hs (by rwa [abs_of_nonneg hα0])
  calc
    1 = hypCoeff s 0 * α ^ 0 := by rw [hypCoeff_zero, pow_zero, mul_one]
    _ ≤ ∑' n : ℕ, hypCoeff s n * α ^ n :=
      hsum.le_tsum 0 fun k _ => mul_nonneg (le_of_lt (hypCoeff_pos hs k)) (pow_nonneg hα0 k)

private lemma hyp2F1_strictMonoOn {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (hyp2F1 s) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [hyp2F1_eq_tsum, hyp2F1_eq_tsum]
  have hsumx := hyp2F1_summable hs (by rw [abs_of_pos hx.1]; exact hx.2)
  have hsumy := hyp2F1_summable hs (by rw [abs_of_pos hy.1]; exact hy.2)
  refine hsumx.tsum_lt_tsum (i := 1) ?_ ?_ hsumy
  · intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hxy) n)
      (le_of_lt (hypCoeff_pos hs n))
  · simp only [pow_one]
    exact mul_lt_mul_of_pos_left hxy (hypCoeff_pos hs 1)

private lemma multiplier_props {s : ℝ} (hs : 1 < s) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ hyp2F1 s α ∧ 0 < multiplier s α ∧ multiplier s (1 - α) = (multiplier s α)⁻¹) ∧
    multiplier s (1 / 2) = 1 ∧
    StrictMonoOn (multiplier s) (Set.Ioo (0 : ℝ) 1) ∧
    (∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
      4 * α₁ * (1 - α₁) = 4 * α₂ * (1 - α₂) →
        multiplier s α₁ = multiplier s α₂ ∨ multiplier s α₁ = (multiplier s α₂)⁻¹) := by
  have hdual : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ hyp2F1 s α ∧ 0 < multiplier s α ∧ multiplier s (1 - α) = (multiplier s α)⁻¹ := by
    intro α hα
    have h1 : 1 ≤ hyp2F1 s α := hyp2F1_ge_one hs (le_of_lt hα.1) hα.2
    have h2 : 1 ≤ hyp2F1 s (1 - α) := hyp2F1_ge_one hs (by linarith [hα.2]) (by linarith [hα.1])
    refine ⟨h1, div_pos (by linarith) (by linarith), ?_⟩
    simp only [multiplier, sub_sub_cancel, inv_div]
  have hhalf : multiplier s (1 / 2) = 1 := by
    have h1 : 1 ≤ hyp2F1 s (1 / 2) := hyp2F1_ge_one hs (by norm_num) (by norm_num)
    simp only [multiplier]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, div_self (by linarith)]
  have hmono : StrictMonoOn (multiplier s) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    simp only [multiplier]
    have hFx : 0 < hyp2F1 s x := lt_of_lt_of_le zero_lt_one (hyp2F1_ge_one hs (le_of_lt hx.1) hx.2)
    have hF1x : 0 < hyp2F1 s (1 - x) :=
      lt_of_lt_of_le zero_lt_one (hyp2F1_ge_one hs (by linarith [hx.2]) (by linarith [hx.1]))
    have hF1y : 0 < hyp2F1 s (1 - y) :=
      lt_of_lt_of_le zero_lt_one (hyp2F1_ge_one hs (by linarith [hy.2]) (by linarith [hy.1]))
    have hlt1 : hyp2F1 s x < hyp2F1 s y := hyp2F1_strictMonoOn hs hx hy hxy
    have hlt2 : hyp2F1 s (1 - y) < hyp2F1 s (1 - x) :=
      hyp2F1_strictMonoOn hs ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    rw [div_lt_div_iff₀ hF1x hF1y]
    nlinarith
  have hz0 : ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
      4 * α₁ * (1 - α₁) = 4 * α₂ * (1 - α₂) →
        multiplier s α₁ = multiplier s α₂ ∨ multiplier s α₁ = (multiplier s α₂)⁻¹ := by
    intro α₁ _ α₂ hα₂ heq
    have hfact : (α₁ - α₂) * (α₁ + α₂ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfact with h1 | h2
    · left; rw [sub_eq_zero.mp h1]
    · right
      have hsub : α₁ = 1 - α₂ := by linarith
      rw [hsub, (hdual α₂ hα₂).2.2]
  exact ⟨hdual, hhalf, hmono, hz0⟩

private lemma hyp2F1_hasDerivAt {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    HasDerivAt (hyp2F1 s)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n) α := by
  change HasDerivAt (fun x : ℝ => ∑' n : ℕ, hypCoeff s n * x ^ n) _ α
  refine hasDerivAt_power_series (p := 0) (C := 1) zero_le_one ?_ hα
  intro n
  rw [abs_of_pos (hypCoeff_pos hs n), pow_zero, mul_one]
  exact hypCoeff_le_one hs n

private lemma hyp2F1_hasDerivAt_deriv {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    HasDerivAt (deriv (hyp2F1 s))
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * hypCoeff s (n + 2)) * α ^ n) α := by
  have hEq : deriv (hyp2F1 s) =ᶠ[nhds α]
      fun x => ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1)) * x ^ n := by
    have hopen : Metric.ball (0 : ℝ) 1 ∈ nhds α :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hα)
    filter_upwards [hopen] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact (hyp2F1_hasDerivAt hs hx).deriv
  refine (hasDerivAt_power_series (p := 1) (C := 1) zero_le_one ?_ hα).congr_of_eventuallyEq hEq
  intro n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (hypCoeff_pos hs (n + 1)),
    pow_one, one_mul]
  calc
    ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hypCoeff_le_one hs (n + 1)) (Nat.cast_nonneg _)
    _ = ((n + 1 : ℕ) : ℝ) := mul_one _

private lemma hyp2F1_ode {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α * (1 - α) * deriv (deriv (hyp2F1 s)) α +
      (1 - 2 * α) * deriv (hyp2F1 s) α -
      (1 / s) * (1 - 1 / s) * hyp2F1 s α = 0 := by
  have habs : |α| < 1 := by rw [abs_of_pos hα.1]; exact hα.2
  have hd1 := (hyp2F1_hasDerivAt hs habs).deriv
  have hd2 := (hyp2F1_hasDerivAt_deriv hs habs).deriv
  have hsum0 : Summable (fun n : ℕ => hypCoeff s n * α ^ n) := hyp2F1_summable hs habs
  have hsum1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n) := by
    refine Summable.of_abs ?_
    have hc : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1)| ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 1 := by
      intro n
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (hypCoeff_pos hs _),
        pow_one, one_mul]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hypCoeff_le_one hs _)
    refine (summable_power_series_of_poly_bound 1 (abs_nonneg α) habs hc).congr fun n => ?_
    simp only [abs_mul, abs_pow]
  have hsum2 : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * hypCoeff s (n + 2)) * α ^ n) := by
    refine Summable.of_abs ?_
    have hc : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * hypCoeff s (n + 2))| ≤
        2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      intro n
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (hypCoeff_pos hs _)]
      have h1 : hypCoeff s (n + 2) ≤ 1 := hypCoeff_le_one hs (n + 2)
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : ((n + 2 : ℕ) : ℝ) * hypCoeff s (n + 2) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        nlinarith [hypCoeff_pos hs (n + 2), Nat.cast_nonneg (α := ℝ) (n + 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    refine (summable_power_series_of_poly_bound 2 (abs_nonneg α) habs hc).congr fun n => ?_
    simp only [abs_mul, abs_pow]
  have hs_t1 : Summable (fun n : ℕ => (n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact (hsum2.mul_left α).congr fun n => by rw [pow_succ]; ring
  have hs_t2 : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * hypCoeff s n * α ^ n) := by
    rw [← summable_nat_add_iff 2]
    exact (hsum2.mul_left (α ^ 2)).congr fun n => by
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hs_t2_shift : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * hypCoeff s (n + 1) * α ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs_t2
  have hs_t3 : Summable (fun n : ℕ => (n : ℝ) * hypCoeff s n * α ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact (hsum1.mul_left α).congr fun n => by rw [pow_succ]; ring
  have ht1 : α * deriv (deriv (hyp2F1 s)) α =
      ∑' n : ℕ, (n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n := by
    rw [hd2, ← tsum_mul_left, hs_t1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun n => by rw [pow_succ]; ring
  have ht2 : α ^ 2 * deriv (deriv (hyp2F1 s)) α =
      ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * hypCoeff s n * α ^ n := by
    rw [hd2, ← tsum_mul_left, hs_t2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [hs_t2_shift.tsum_eq_zero_add]
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun n => by
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have ht3 : α * deriv (hyp2F1 s) α =
      ∑' n : ℕ, (n : ℝ) * hypCoeff s n * α ^ n := by
    rw [hd1, ← tsum_mul_left, hs_t3.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun n => by rw [pow_succ]; ring
  have hrewrite :
      α * (1 - α) * deriv (deriv (hyp2F1 s)) α +
        (1 - 2 * α) * deriv (hyp2F1 s) α -
        (1 / s) * (1 - 1 / s) * hyp2F1 s α =
      (α * deriv (deriv (hyp2F1 s)) α + deriv (hyp2F1 s) α) -
        (α ^ 2 * deriv (deriv (hyp2F1 s)) α + 2 * (α * deriv (hyp2F1 s) α) +
          (1 / s) * (1 - 1 / s) * hyp2F1 s α) := by ring
  rw [hrewrite, ht1, ht2, ht3, hd1, hyp2F1_eq_tsum, ← tsum_mul_left, ← tsum_mul_left,
    ← hs_t1.tsum_add hsum1, ← hs_t2.tsum_add (hs_t3.mul_left 2),
    ← (hs_t2.add (hs_t3.mul_left 2)).tsum_add (hsum0.mul_left _),
    ← (hs_t1.add hsum1).tsum_sub ((hs_t2.add (hs_t3.mul_left 2)).add (hsum0.mul_left _))]
  trans ∑' _n : ℕ, (0 : ℝ)
  swap
  · exact tsum_zero
  refine tsum_congr fun n => ?_
  have hrec := hypCoeff_succ s n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) ^ 2 * hypCoeff s (n + 1) =
      hypCoeff s n * ((1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ))) := by
    rw [hrec]
    push_cast
    field_simp [hn1]
  have hcoef :
      ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) + ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1)) -
        ((n : ℝ) * ((n : ℝ) - 1) * hypCoeff s n + 2 * ((n : ℝ) * hypCoeff s n) +
          (1 / s) * (1 - 1 / s) * hypCoeff s n) = 0 := by
    have h1 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) +
        ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) =
        ((n + 1 : ℕ) : ℝ) ^ 2 * hypCoeff s (n + 1) := by push_cast; ring
    rw [h1, hmul]
    ring
  calc
    ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n +
        ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) * α ^ n) -
      ((n : ℝ) * ((n : ℝ) - 1) * hypCoeff s n * α ^ n +
        2 * ((n : ℝ) * hypCoeff s n * α ^ n) +
        (1 / s) * (1 - 1 / s) * (hypCoeff s n * α ^ n))
        = (((n : ℝ) * ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1) +
            ((n + 1 : ℕ) : ℝ) * hypCoeff s (n + 1)) -
          ((n : ℝ) * ((n : ℝ) - 1) * hypCoeff s n + 2 * ((n : ℝ) * hypCoeff s n) +
            (1 / s) * (1 - 1 / s) * hypCoeff s n)) * α ^ n := by ring
    _ = 0 := by rw [hcoef, zero_mul]

private lemma hyp2F1_wronskian_const {s : ℝ} (hs : 1 < s) :
    ∃ W : ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      α * (1 - α) *
        (deriv (hyp2F1 s) α * hyp2F1 s (1 - α) +
          hyp2F1 s α * deriv (hyp2F1 s) (1 - α)) = W := by
  let Wf : ℝ → ℝ := fun α =>
    α * (1 - α) *
      (deriv (hyp2F1 s) α * hyp2F1 s (1 - α) +
        hyp2F1 s α * deriv (hyp2F1 s) (1 - α))
  refine ⟨Wf (1 / 2), fun α hα => ?_⟩
  refine const_on_Ioo_of_hasDerivAt_zero (a := 0) (b := 1) (f := Wf) ?_ hα ⟨by norm_num, by norm_num⟩
  intro x hx
  have habs1 : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have habs2 : |1 - x| < 1 := by rw [abs_of_pos hx'.1]; exact hx'.2
  have hF1 : HasDerivAt (hyp2F1 s) (deriv (hyp2F1 s) x) x := by
    have hd := hyp2F1_hasDerivAt hs habs1
    rw [hd.deriv]; exact hd
  have hF2 : HasDerivAt (deriv (hyp2F1 s)) (deriv (deriv (hyp2F1 s)) x) x := by
    have hd := hyp2F1_hasDerivAt_deriv hs habs1
    rw [hd.deriv]; exact hd
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    rwa [zero_sub] at h
  have hG1 : HasDerivAt (fun t => hyp2F1 s (1 - t)) (-(deriv (hyp2F1 s) (1 - x))) x := by
    have hd := hyp2F1_hasDerivAt hs habs2
    have hd' : HasDerivAt (hyp2F1 s) (deriv (hyp2F1 s) (1 - x)) (1 - x) := by
      rw [hd.deriv]; exact hd
    simpa [Function.comp_def] using hd'.comp x hsub
  have hG2 : HasDerivAt (fun t => deriv (hyp2F1 s) (1 - t))
      (-(deriv (deriv (hyp2F1 s)) (1 - x))) x := by
    have hd := hyp2F1_hasDerivAt_deriv hs habs2
    have hd' : HasDerivAt (deriv (hyp2F1 s)) (deriv (deriv (hyp2F1 s)) (1 - x)) (1 - x) := by
      rw [hd.deriv]; exact hd
    simpa [Function.comp_def] using hd'.comp x hsub
  have hp : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
    have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * (-1)) x :=
      (hasDerivAt_id x).mul hsub
    have hv : 1 * (1 - x) + x * (-1) = 1 - 2 * x := by ring
    rwa [hv] at h
  have hbr : HasDerivAt
      (fun t => deriv (hyp2F1 s) t * hyp2F1 s (1 - t) + hyp2F1 s t * deriv (hyp2F1 s) (1 - t))
      (deriv (deriv (hyp2F1 s)) x * hyp2F1 s (1 - x) +
        deriv (hyp2F1 s) x * (-(deriv (hyp2F1 s) (1 - x))) +
        (deriv (hyp2F1 s) x * deriv (hyp2F1 s) (1 - x) +
          hyp2F1 s x * (-(deriv (deriv (hyp2F1 s)) (1 - x))))) x :=
    (hF2.mul hG1).add (hF1.mul hG2)
  have hW := hp.mul hbr
  have hode1 := hyp2F1_ode hs hx
  have hode2 := hyp2F1_ode hs hx'
  have hzero :
      (1 - 2 * x) * (deriv (hyp2F1 s) x * hyp2F1 s (1 - x) +
          hyp2F1 s x * deriv (hyp2F1 s) (1 - x)) +
        x * (1 - x) *
          (deriv (deriv (hyp2F1 s)) x * hyp2F1 s (1 - x) +
            deriv (hyp2F1 s) x * -deriv (hyp2F1 s) (1 - x) +
            (deriv (hyp2F1 s) x * deriv (hyp2F1 s) (1 - x) +
              hyp2F1 s x * -deriv (deriv (hyp2F1 s)) (1 - x))) = 0 := by
    have h1 : x * (1 - x) * deriv (deriv (hyp2F1 s)) x + (1 - 2 * x) * deriv (hyp2F1 s) x =
        (1 / s) * (1 - 1 / s) * hyp2F1 s x := by linarith
    have h2 : (1 - x) * x * deriv (deriv (hyp2F1 s)) (1 - x) +
        (2 * x - 1) * deriv (hyp2F1 s) (1 - x) =
        (1 / s) * (1 - 1 / s) * hyp2F1 s (1 - x) := by linarith
    calc
      (1 - 2 * x) * (deriv (hyp2F1 s) x * hyp2F1 s (1 - x) +
            hyp2F1 s x * deriv (hyp2F1 s) (1 - x)) +
          x * (1 - x) *
            (deriv (deriv (hyp2F1 s)) x * hyp2F1 s (1 - x) +
              deriv (hyp2F1 s) x * -deriv (hyp2F1 s) (1 - x) +
              (deriv (hyp2F1 s) x * deriv (hyp2F1 s) (1 - x) +
                hyp2F1 s x * -deriv (deriv (hyp2F1 s)) (1 - x)))
          = (x * (1 - x) * deriv (deriv (hyp2F1 s)) x + (1 - 2 * x) * deriv (hyp2F1 s) x) *
              hyp2F1 s (1 - x) -
            hyp2F1 s x *
              ((1 - x) * x * deriv (deriv (hyp2F1 s)) (1 - x) +
                (2 * x - 1) * deriv (hyp2F1 s) (1 - x)) := by ring
      _ = ((1 / s) * (1 - 1 / s) * hyp2F1 s x) * hyp2F1 s (1 - x) -
            hyp2F1 s x * ((1 / s) * (1 - 1 / s) * hyp2F1 s (1 - x)) := by rw [h1, h2]
      _ = 0 := by ring
  change HasDerivAt Wf 0 x
  rw [← hzero]
  exact hW

end PowerSeriesAndODE

section BinomialAndWallis

private noncomputable def binomHalf (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, ((k : ℝ) + 1 / 2)) / (n.factorial : ℝ)

private lemma binomHalf_zero : binomHalf 0 = 1 := by
  simp [binomHalf]

private lemma binomHalf_succ (n : ℕ) :
    binomHalf (n + 1) = binomHalf n * ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
  unfold binomHalf
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_mul_eq_mul_div, div_div, mul_comm (n.factorial : ℝ)]

private lemma binomHalf_pos (n : ℕ) : 0 < binomHalf n := by
  induction n with
  | zero => rw [binomHalf_zero]; norm_num
  | succ n ih => rw [binomHalf_succ]; positivity

private lemma binomHalf_le_one (n : ℕ) : binomHalf n ≤ 1 := by
  induction n with
  | zero => rw [binomHalf_zero]
  | succ n ih =>
    rw [binomHalf_succ, div_le_one (by positivity)]
    have h1 : (n : ℝ) + 1 / 2 ≤ (n : ℝ) + 1 := by linarith
    nlinarith [binomHalf_pos n]

private lemma binomHalf_sq_eq_hypCoeff_two (n : ℕ) :
    (binomHalf n) ^ 2 = hypCoeff 2 n := by
  induction n with
  | zero => rw [binomHalf_zero, hypCoeff_zero, one_pow]
  | succ n ih =>
    rw [binomHalf_succ, hypCoeff_succ, ← ih]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    ring

private lemma binomHalf_summable {u : ℝ} (hu : |u| < 1) :
    Summable (fun n : ℕ => binomHalf n * u ^ n) := by
  refine Summable.of_abs ?_
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    (summable_geometric_of_lt_one (abs_nonneg u) hu)
  intro n
  rw [abs_mul, abs_pow, abs_of_pos (binomHalf_pos n)]
  calc
    binomHalf n * |u| ^ n ≤ 1 * |u| ^ n :=
      mul_le_mul_of_nonneg_right (binomHalf_le_one n) (pow_nonneg (abs_nonneg u) n)
    _ = |u| ^ n := one_mul _

private lemma inv_sqrt_one_sub_eq_tsum {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    (Real.sqrt (1 - u))⁻¹ = ∑' n : ℕ, binomHalf n * u ^ n := by
  let g : ℝ → ℝ := fun x => ∑' n : ℕ, binomHalf n * x ^ n
  let h : ℝ → ℝ := fun x => Real.sqrt (1 - x) * g x
  have hconst : h u = h 0 := by
    refine const_on_Ioo_of_hasDerivAt_zero (a := -1) (b := 1) (f := h) ?_ hu
      ⟨by norm_num, by norm_num⟩
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hg : HasDerivAt g (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) x := by
      refine hasDerivAt_power_series (p := 0) (C := 1) zero_le_one ?_ habs
      intro n
      rw [abs_of_pos (binomHalf_pos n), pow_zero, mul_one]
      exact binomHalf_le_one n
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        rwa [zero_sub] at h
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt (ne_of_gt h1x)).comp x hsub
    have hprod := hsqrt.mul hg
    have hsum_dg : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) := by
      refine Summable.of_abs ?_
      have hc : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * binomHalf (n + 1)| ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 1 := by
        intro n
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (binomHalf_pos _),
          pow_one, one_mul]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (binomHalf_le_one _)
      refine (summable_power_series_of_poly_bound 1 (abs_nonneg x) habs hc).congr fun n => ?_
      simp only [abs_mul, abs_pow]
    have hode_g : (1 - x) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) =
        (1 / 2) * g x := by
      have hs_xg : Summable (fun n : ℕ => (n : ℝ) * binomHalf n * x ^ n) := by
        rw [← summable_nat_add_iff 1]
        exact (hsum_dg.mul_left x).congr fun n => by rw [pow_succ]; ring
      have hxg : x * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) =
          ∑' n : ℕ, (n : ℝ) * binomHalf n * x ^ n := by
        rw [← tsum_mul_left, hs_xg.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        refine tsum_congr fun n => by rw [pow_succ]; ring
      have hsub1 : (1 - x) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) =
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) -
            x * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) := by ring
      rw [hsub1, hxg, ← hsum_dg.tsum_sub hs_xg]
      change _ = (1 / 2) * ∑' n : ℕ, binomHalf n * x ^ n
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hrec := binomHalf_succ n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hstep : ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) = binomHalf n * ((n : ℝ) + 1 / 2) := by
        rw [hrec]
        push_cast
        field_simp [hn1]
      rw [hstep]
      ring
    have hzero :
        -(1 / (2 * Real.sqrt (1 - x))) * g x +
          Real.sqrt (1 - x) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) = 0 := by
      have hsq : Real.sqrt (1 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1x)
      have hsq2 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (le_of_lt h1x)
      calc
        -(1 / (2 * Real.sqrt (1 - x))) * g x +
            Real.sqrt (1 - x) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n)
            = ((1 - x) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * binomHalf (n + 1) * x ^ n) -
                (1 / 2) * g x) / Real.sqrt (1 - x) := by
              field_simp [hsq]
              rw [hsq2]
              ring
        _ = 0 := by rw [hode_g, sub_self, zero_div]
    change HasDerivAt h 0 x
    rw [← hzero]
    exact hprod
  have h0 : h 0 = 1 := by
    have hg0 : g 0 = 1 := by
      change ∑' n : ℕ, binomHalf n * (0 : ℝ) ^ n = 1
      rw [tsum_eq_single 0]
      · simp [binomHalf_zero]
      · intro n hn; simp [zero_pow hn]
    simp [h, hg0]
  have heq : Real.sqrt (1 - u) * g u = 1 := hconst.trans h0
  exact (eq_inv_of_mul_eq_one_right heq).symm

private lemma wallis_integral (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) = (Real.pi / 2) * binomHalf n := by
  induction n with
  | zero =>
    simp [binomHalf_zero]
  | succ n ih =>
    have hpow : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [hpow, integral_sin_pow, Real.sin_zero, Real.cos_pi_div_two]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_self, zero_div, zero_add]
    rw [ih, binomHalf_succ]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]

private lemma ellipticIntegral_eq_hyp2F1 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), (Real.sqrt (1 - α * Real.sin θ ^ 2))⁻¹ =
      (Real.pi / 2) * hyp2F1 2 α := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))
  let F : ℕ → ℝ → ℝ := fun n θ => binomHalf n * (α * Real.sin θ ^ 2) ^ n
  let bound : ℕ → ℝ → ℝ := fun n _ => α ^ n
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n) μ := fun n =>
    Continuous.aestronglyMeasurable (by continuity)
  have hle : ∀ n : ℕ, ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ bound n θ := by
    intro n
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_pos (binomHalf_pos n),
      abs_of_pos hα.1, abs_of_nonneg (sq_nonneg _)]
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hα0 : 0 ≤ α := le_of_lt hα.1
    calc
      binomHalf n * (α * Real.sin θ ^ 2) ^ n
          ≤ 1 * α ^ n :=
            mul_le_mul (binomHalf_le_one n)
              (pow_le_pow_left₀ (by positivity) (by nlinarith [hα.1]) n)
              (by positivity) zero_le_one
      _ = α ^ n := one_mul _
  have hsum_b : ∀ᵐ θ ∂μ, Summable (fun n : ℕ => bound n θ) := by
    filter_upwards with _
    exact summable_geometric_of_lt_one (le_of_lt hα.1) hα.2
  have hint_b : MeasureTheory.Integrable (fun θ => ∑' n : ℕ, bound n θ) μ := by
    change MeasureTheory.Integrable (fun _ => ∑' n : ℕ, α ^ n) μ
    exact MeasureTheory.integrable_const _
  have hpoint : ∀ᵐ θ ∂μ, HasSum (fun n : ℕ => F n θ) (Real.sqrt (1 - α * Real.sin θ ^ 2))⁻¹ := by
    filter_upwards with θ
    have hu : α * Real.sin θ ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      refine ⟨by nlinarith [hα.1, sq_nonneg (Real.sin θ)], ?_⟩
      have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [hα.1, hα.2]
    have hsum := binomHalf_summable (u := α * Real.sin θ ^ 2) (abs_lt.mpr hu)
    rw [inv_sqrt_one_sub_eq_tsum hu]
    exact hsum.hasSum
  have hHasSum := MeasureTheory.hasSum_integral_of_dominated_convergence bound hmeas hle hsum_b
    hint_b hpoint
  have hterm : ∀ n : ℕ, ∫ θ, F n θ ∂μ = (Real.pi / 2) * (hypCoeff 2 n * α ^ n) := by
    intro n
    have h1 : ∀ θ : ℝ, F n θ = (binomHalf n * α ^ n) * Real.sin θ ^ (2 * n) := by
      intro θ
      simp only [F, mul_pow, pow_mul]
      ring
    simp_rw [h1]
    rw [MeasureTheory.integral_const_mul]
    have hIoo : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.sin θ ^ (2 * n) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    change (binomHalf n * α ^ n) * ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.sin θ ^ (2 * n) = _
    rw [hIoo, wallis_integral n, ← binomHalf_sq_eq_hypCoeff_two n]
    ring
  have hHasSum' : HasSum (fun n : ℕ => (Real.pi / 2) * (hypCoeff 2 n * α ^ n))
      (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), (Real.sqrt (1 - α * Real.sin θ ^ 2))⁻¹) := by
    simpa only [hterm] using hHasSum
  rw [← hHasSum'.tsum_eq, tsum_mul_left, hyp2F1_eq_tsum]

end BinomialAndWallis

section AGMAndLanden

private lemma agmIter_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, 0 < (agmStep^[k] (a, b)).1 ∧ 0 < (agmStep^[k] (a, b)).2 := by
  intro k
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨by dsimp [agmStep]; linarith [ih.1, ih.2],
      by dsimp [agmStep]; exact Real.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩

private lemma agmIter_ge_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, (agmStep^[k + 1] (a, b)).2 ≤ (agmStep^[k + 1] (a, b)).1 := by
  intro k
  rw [Function.iterate_succ_apply']
  dsimp [agmStep]
  have hp := agmIter_pos ha hb k
  have hsq : (Real.sqrt (agmStep^[k] (a, b)).1 - Real.sqrt (agmStep^[k] (a, b)).2) ^ 2 ≥ 0 :=
    sq_nonneg _
  have h1 : Real.sqrt (agmStep^[k] (a, b)).1 ^ 2 = (agmStep^[k] (a, b)).1 :=
    Real.sq_sqrt (le_of_lt hp.1)
  have h2 : Real.sqrt (agmStep^[k] (a, b)).2 ^ 2 = (agmStep^[k] (a, b)).2 :=
    Real.sq_sqrt (le_of_lt hp.2)
  have hmul : Real.sqrt ((agmStep^[k] (a, b)).1 * (agmStep^[k] (a, b)).2) =
      Real.sqrt (agmStep^[k] (a, b)).1 * Real.sqrt (agmStep^[k] (a, b)).2 :=
    Real.sqrt_mul (le_of_lt hp.1) _
  nlinarith

private lemma agmIter_antitone_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Antitone (fun k : ℕ => (agmStep^[k + 1] (a, b)).1) := by
  refine antitone_nat_of_succ_le fun k => ?_
  change (agmStep^[k + 2] (a, b)).1 ≤ (agmStep^[k + 1] (a, b)).1
  conv_lhs => rw [Function.iterate_succ_apply' (n := k + 1)]
  change ((agmStep^[k + 1] (a, b)).1 + (agmStep^[k + 1] (a, b)).2) / 2 ≤ (agmStep^[k + 1] (a, b)).1
  linarith [agmIter_ge_snd ha hb k]

private lemma agmIter_monotone_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (fun k : ℕ => (agmStep^[k + 1] (a, b)).2) := by
  refine monotone_nat_of_le_succ fun k => ?_
  change (agmStep^[k + 1] (a, b)).2 ≤ (agmStep^[k + 2] (a, b)).2
  conv_rhs => rw [Function.iterate_succ_apply' (n := k + 1)]
  dsimp [agmStep]
  have hp := agmIter_pos ha hb (k + 1)
  have hge := agmIter_ge_snd ha hb k
  have h1 : (agmStep^[k + 1] (a, b)).2 ^ 2 ≤ (agmStep^[k + 1] (a, b)).1 * (agmStep^[k + 1] (a, b)).2 := by
    nlinarith [hp.2]
  calc
    (agmStep^[k + 1] (a, b)).2 = Real.sqrt ((agmStep^[k + 1] (a, b)).2 ^ 2) :=
      (Real.sqrt_sq (le_of_lt hp.2)).symm
    _ ≤ Real.sqrt ((agmStep^[k + 1] (a, b)).1 * (agmStep^[k + 1] (a, b)).2) :=
      Real.sqrt_le_sqrt h1

private lemma agmIter_diff_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, (agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2 ≤
      ((1 / 2 : ℝ) ^ k) * ((agmStep (a, b)).1 - (agmStep (a, b)).2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (agmStep^[k + 2] (a, b)).1 - (agmStep^[k + 2] (a, b)).2 ≤
        (1 / 2 : ℝ) * ((agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2) := by
      have hmon : (agmStep^[k + 1] (a, b)).2 ≤ (agmStep^[k + 2] (a, b)).2 :=
        agmIter_monotone_snd ha hb (Nat.le_succ k)
      have hf : (agmStep^[k + 2] (a, b)).1 =
          ((agmStep^[k + 1] (a, b)).1 + (agmStep^[k + 1] (a, b)).2) / 2 := by
        rw [Function.iterate_succ_apply']; rfl
      linarith
    calc
      (agmStep^[k + 2] (a, b)).1 - (agmStep^[k + 2] (a, b)).2
          ≤ (1 / 2 : ℝ) * ((agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2) := hstep
      _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k) * ((agmStep (a, b)).1 - (agmStep (a, b)).2)) := by
            gcongr
      _ = ((1 / 2 : ℝ) ^ (k + 1)) * ((agmStep (a, b)).1 - (agmStep (a, b)).2) := by
            rw [pow_succ]; ring

private lemma agm_exists_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧
      Filter.Tendsto (fun k => (agmStep^[k] (a, b)).1) Filter.atTop (nhds M) ∧
      Filter.Tendsto (fun k => (agmStep^[k] (a, b)).2) Filter.atTop (nhds M) := by
  have hanti := agmIter_antitone_fst ha hb
  have hbdd : BddBelow (Set.range (fun k : ℕ => (agmStep^[k + 1] (a, b)).1)) := by
    refine ⟨(agmStep (a, b)).2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (agmIter_monotone_snd ha hb (Nat.zero_le k)).trans (agmIter_ge_snd ha hb k)
  have ht1_shift : Filter.Tendsto (fun k => (agmStep^[k + 1] (a, b)).1) Filter.atTop
      (nhds (⨅ k, (agmStep^[k + 1] (a, b)).1)) :=
    tendsto_atTop_ciInf hanti hbdd
  set M : ℝ := ⨅ k, (agmStep^[k + 1] (a, b)).1
  have hMpos : 0 < M := by
    have hle : (agmStep (a, b)).2 ≤ M :=
      le_ciInf fun k => (agmIter_monotone_snd ha hb (Nat.zero_le k)).trans (agmIter_ge_snd ha hb k)
    exact lt_of_lt_of_le (agmIter_pos ha hb 1).2 hle
  have ht1 : Filter.Tendsto (fun k => (agmStep^[k] (a, b)).1) Filter.atTop (nhds M) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp ht1_shift
  have hdiff0 : Filter.Tendsto
      (fun k => (agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k => sub_nonneg.mpr (agmIter_ge_snd ha hb k))
      (agmIter_diff_le ha hb) ?_
    have hgeom : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hgeom.mul_const ((agmStep (a, b)).1 - (agmStep (a, b)).2)
  have ht2_shift : Filter.Tendsto (fun k => (agmStep^[k + 1] (a, b)).2) Filter.atTop (nhds M) := by
    have hsub := ht1_shift.sub hdiff0
    simp only [sub_sub_cancel, sub_zero] at hsub
    exact hsub
  have ht2 : Filter.Tendsto (fun k => (agmStep^[k] (a, b)).2) Filter.atTop (nhds M) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp ht2_shift
  exact ⟨M, hMpos, ht1, ht2⟩

private lemma agmIter_scale {c a b : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, agmStep^[k] (c * a, c * b) =
      (c * (agmStep^[k] (a, b)).1, c * (agmStep^[k] (a, b)).2) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · dsimp [agmStep]; ring
    · dsimp [agmStep]
      have hmul : (c * (agmStep^[k] (a, b)).1) * (c * (agmStep^[k] (a, b)).2) =
          c ^ 2 * ((agmStep^[k] (a, b)).1 * (agmStep^[k] (a, b)).2) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]

private noncomputable def ellipticI (a b : ℝ) : ℝ :=
  ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
    (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹

private lemma ellipticI_eq_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipticI a b =
      ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹ := by
  let f : ℝ → ℝ := fun θ => b * Real.tan θ
  have himg : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
    · intro hy
      refine ⟨Real.arctan (y / b),
        ⟨Real.arctan_pos.mpr (div_pos hy hb), Real.arctan_lt_pi_div_two _⟩, ?_⟩
      simp only [f, Real.tan_arctan]
      exact mul_div_cancel₀ y (ne_of_gt hb)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (b * (1 / Real.cos θ ^ 2)) (Set.Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact ((Real.hasDerivAt_tan (ne_of_gt hcos_pos)).const_mul b).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have htan_eq : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ (ne_of_gt hb) hEq
    have h1 : Real.arctan (Real.tan θ₁) = θ₁ :=
      Real.arctan_tan (by linarith [hθ₁.1, Real.pi_pos]) hθ₁.2
    have h2 : Real.arctan (Real.tan θ₂) = θ₂ :=
      Real.arctan_tan (by linarith [hθ₂.1, Real.pi_pos]) hθ₂.2
    rw [← h1, ← h2, htan_eq]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcos
  have htan : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hprod : ((b * Real.tan θ) ^ 2 + a ^ 2) * ((b * Real.tan θ) ^ 2 + b ^ 2) =
      (b / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    rw [htan]
    have h1 : (b * (Real.sin θ / Real.cos θ)) ^ 2 + b ^ 2 = b ^ 2 / Real.cos θ ^ 2 := by
      field_simp [hcos_ne]
      nlinarith [htrig]
    have h2 : (b * (Real.sin θ / Real.cos θ)) ^ 2 + a ^ 2 =
        (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) / Real.cos θ ^ 2 := by
      field_simp [hcos_ne]
      ring
    rw [h1, h2]
    field_simp [hcos_ne]
  have hbc_pos : 0 < b / Real.cos θ ^ 2 := by positivity
  simp only [f, smul_eq_mul]
  rw [abs_of_pos (by positivity : 0 < b * (1 / Real.cos θ ^ 2)), hprod,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hbc_pos), mul_inv]
  have hbc_ne : b / Real.cos θ ^ 2 ≠ 0 := ne_of_gt hbc_pos
  have hden_pos : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hcos, sq_nonneg (Real.sin θ)]
  have hsq_ne : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden_pos)
  field_simp [hbc_ne, hcos_ne, hsq_ne]

private lemma ellipticI_agmStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipticI ((a + b) / 2) (Real.sqrt (a * b)) = ellipticI a b := by
  have ha' : 0 < (a + b) / 2 := by linarith
  have hb' : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [ellipticI_eq_Ioi ha' hb', ellipticI_eq_Ioi ha hb]
  let g : ℝ → ℝ := fun u =>
    (Real.sqrt ((u ^ 2 + ((a + b) / 2) ^ 2) * (u ^ 2 + (Real.sqrt (a * b)) ^ 2)))⁻¹
  let φ : ℝ → ℝ := fun t => (t - a * b / t) / 2
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    refine ⟨u + Real.sqrt (u ^ 2 + a * b), ?_, ?_⟩
    · have hlt : |u| < Real.sqrt (u ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [mul_pos ha hb])
      linarith [neg_abs_le u]
    · set r : ℝ := Real.sqrt (u ^ 2 + a * b)
      have hr2 : r ^ 2 = u ^ 2 + a * b := Real.sq_sqrt (by positivity)
      have hpos : 0 < u + r := by
        have hlt : |u| < r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [mul_pos ha hb])
        linarith [neg_abs_le u]
      have hne : u + r ≠ 0 := ne_of_gt hpos
      simp only [φ]
      field_simp [hne]
      nlinarith [hr2]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ ((1 + a * b / t ^ 2) / 2) (Set.Ioi (0 : ℝ)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ => a * b / x) (-(a * b) / t ^ 2) t := by
      have h : HasDerivAt (fun x : ℝ => a * b / x) ((0 * t - a * b * 1) / t ^ 2) t :=
        (hasDerivAt_const t (a * b)).div (hasDerivAt_id t) ht_ne
      have hv : (0 * t - a * b * 1) / t ^ 2 = -(a * b) / t ^ 2 := by ring
      rwa [hv] at h
    have h2 : HasDerivAt φ ((1 + a * b / t ^ 2) / 2) t := by
      have h : HasDerivAt φ ((1 - -(a * b) / t ^ 2) / 2) t :=
        ((hasDerivAt_id t).sub h1).div_const 2
      have hv : (1 - -(a * b) / t ^ 2) / 2 = (1 + a * b / t ^ 2) / 2 := by ring
      rwa [hv] at h
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ - a * b / t₁ = t₂ - a * b / t₂ := by
      simp only [φ] at hEq; linarith
    have ht1 : t₁ ≠ 0 := ne_of_gt ht₁
    have ht2 : t₂ ≠ 0 := ne_of_gt ht₂
    have hfact : (t₁ - t₂) * (t₁ * t₂ + a * b) = 0 := by
      have hmul : (t₁ - a * b / t₁) * (t₁ * t₂) = (t₂ - a * b / t₂) * (t₁ * t₂) := by rw [h1]
      field_simp [ht1, ht2] at hmul
      linarith
    have hpos : 0 < t₁ * t₂ + a * b := by nlinarith [ht₁.out, ht₂.out, ha, hb]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right (ne_of_gt hpos))
  have hcov : ∫ u in Set.univ, g u =
      2 * ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹ := by
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hsq_ab : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
    have h1 : φ t ^ 2 + ((a + b) / 2) ^ 2 = (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) := by
      simp only [φ]
      field_simp [ht_ne]
      ring
    have h2 : φ t ^ 2 + (Real.sqrt (a * b)) ^ 2 = (t ^ 2 + a * b) ^ 2 / (4 * t ^ 2) := by
      rw [hsq_ab]
      simp only [φ]
      field_simp [ht_ne]
      ring
    have hprod :
        (φ t ^ 2 + ((a + b) / 2) ^ 2) * (φ t ^ 2 + (Real.sqrt (a * b)) ^ 2) =
        ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [h1, h2]
      field_simp [ht_ne]
    have hc_pos : 0 < (t ^ 2 + a * b) / (4 * t ^ 2) := by positivity
    have hd_pos : 0 < (1 + a * b / t ^ 2) / 2 := by positivity
    have hden_pos : 0 < (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by positivity
    have hsq_ne : Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hden_pos)
    simp only [g, smul_eq_mul]
    rw [abs_of_pos hd_pos, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hc_pos),
      mul_inv]
    have hnum_ne : t ^ 2 + a * b ≠ 0 := by positivity
    field_simp [ht_ne, hnum_ne, hsq_ne]
    ring
  have heven : ∫ u in Set.univ, g u = 2 * ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hneg : ∫ u in Set.Iio (0 : ℝ), g u = ∫ u in Set.Ioi (0 : ℝ), g u := by
      have himg_neg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext y
        simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨x, hx, hxy⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
      have hd_neg : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ => -x) (-1) (Set.Ioi (0 : ℝ)) x :=
        fun x _ => (hasDerivAt_neg x).hasDerivWithinAt
      have hinj_neg : Set.InjOn (fun x : ℝ => -x) (Set.Ioi (0 : ℝ)) :=
        neg_injective.injOn
      rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hd_neg hinj_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [g]
    have hint_g : MeasureTheory.Integrable g MeasureTheory.volume := by
      set m : ℝ := min (min ((a + b) / 2) (Real.sqrt (a * b))) 1
      have hm_pos : 0 < m := lt_min (lt_min ha' hb') zero_lt_one
      have hm_le_a : m ≤ (a + b) / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hm_le_b : m ≤ Real.sqrt (a * b) := (min_le_left _ _).trans (min_le_right _ _)
      have hm_le_one : m ≤ 1 := min_le_right _ _
      have hdom : MeasureTheory.Integrable (fun u : ℝ => (m ^ 2)⁻¹ * (1 + u ^ 2)⁻¹)
          MeasureTheory.volume :=
        integrable_inv_one_add_sq.const_mul (m ^ 2)⁻¹
      have hcont_g : Continuous g := by
        refine Continuous.inv₀ (by continuity) fun u => ?_
        have hpos : 0 < (u ^ 2 + ((a + b) / 2) ^ 2) * (u ^ 2 + (Real.sqrt (a * b)) ^ 2) := by
          positivity
        exact ne_of_gt (Real.sqrt_pos.mpr hpos)
      refine MeasureTheory.Integrable.mono' hdom hcont_g.aestronglyMeasurable ?_
      filter_upwards with u
      have hpos_g : 0 ≤ g u := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hpos_g]
      have hsq1 : m ^ 2 * (1 + u ^ 2) ≤ u ^ 2 + ((a + b) / 2) ^ 2 := by
        have h1 : m ^ 2 ≤ ((a + b) / 2) ^ 2 := by nlinarith
        have h2 : m ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      have hsq2 : m ^ 2 * (1 + u ^ 2) ≤ u ^ 2 + (Real.sqrt (a * b)) ^ 2 := by
        have h1 : m ^ 2 ≤ (Real.sqrt (a * b)) ^ 2 := by nlinarith
        have h2 : m ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      have hprod : (m ^ 2 * (1 + u ^ 2)) ^ 2 ≤
          (u ^ 2 + ((a + b) / 2) ^ 2) * (u ^ 2 + (Real.sqrt (a * b)) ^ 2) := by
        rw [sq]
        exact mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      have hsqrt_le : m ^ 2 * (1 + u ^ 2) ≤
          Real.sqrt ((u ^ 2 + ((a + b) / 2) ^ 2) * (u ^ 2 + (Real.sqrt (a * b)) ^ 2)) := by
        calc
          m ^ 2 * (1 + u ^ 2) = Real.sqrt ((m ^ 2 * (1 + u ^ 2)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((u ^ 2 + ((a + b) / 2) ^ 2) * (u ^ 2 + (Real.sqrt (a * b)) ^ 2)) :=
            Real.sqrt_le_sqrt hprod
      have hinv := inv_anti₀ (by positivity : 0 < m ^ 2 * (1 + u ^ 2)) hsqrt_le
      simpa only [g, mul_inv] using hinv
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.Iio_union_Ici
    rw [← hunion, MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint_g.integrableOn hint_g.integrableOn, MeasureTheory.integral_Ici_eq_integral_Ioi, hneg]
    ring
  linarith

private lemma ellipticI_agmIter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, ellipticI (agmStep^[k] (a, b)).1 (agmStep^[k] (a, b)).2 = ellipticI a b := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp := agmIter_pos ha hb k
    dsimp [agmStep]
    rw [ellipticI_agmStep hp.1 hp.2, ih]

private lemma ellipticI_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    (Real.pi / 2) / a ≤ ellipticI a b ∧ ellipticI a b ≤ (Real.pi / 2) / b := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hmeas_int : ∀ c : ℝ, ∫ _θ in Set.Ioo (0 : ℝ) (Real.pi / 2), c = (Real.pi / 2) * c := by
    intro c
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), sub_zero]
  have hcont : ContinuousOn
      (fun θ : ℝ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by continuity)) fun θ _ => ?_
    have hpos : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith
      have h2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hb, sq_nonneg (Real.cos θ)]
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hint_f : MeasureTheory.IntegrableOn
      (fun θ : ℝ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) MeasureTheory.volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hlow : (Real.pi / 2) / a ≤ ellipticI a b := by
    have h1 : (Real.pi / 2) / a = ∫ _θ in Set.Ioo (0 : ℝ) (Real.pi / 2), a⁻¹ := by
      rw [hmeas_int, div_eq_mul_inv]
    rw [h1]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp)) hint_f
      measurableSet_Ioo fun θ _ => ?_
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hle : a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 ≤ a ^ 2 := by
      have : b ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.sin θ)]
    have hpos : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have : b ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hb, sq_nonneg (Real.cos θ)]
    have hsq : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≤ a := by
      calc
        Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt (a ^ 2) :=
          Real.sqrt_le_sqrt hle
        _ = a := Real.sqrt_sq (le_of_lt ha)
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) hsq
  have hhigh : ellipticI a b ≤ (Real.pi / 2) / b := by
    have h1 : (Real.pi / 2) / b = ∫ _θ in Set.Ioo (0 : ℝ) (Real.pi / 2), b⁻¹ := by
      rw [hmeas_int, div_eq_mul_inv]
    rw [h1]
    refine MeasureTheory.setIntegral_mono_on hint_f (MeasureTheory.integrableOn_const (by simp))
      measurableSet_Ioo fun θ _ => ?_
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hle : b ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have : b ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.cos θ)]
    have hsq : b ≤ Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
      calc
        b = Real.sqrt (b ^ 2) := (Real.sqrt_sq (le_of_lt hb)).symm
        _ ≤ Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) :=
          Real.sqrt_le_sqrt hle
    exact inv_anti₀ hb hsq
  exact ⟨hlow, hhigh⟩

private lemma ellipticI_eq_pi_div_two_mul_agm_inv {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlim : Filter.Tendsto (fun k => (agmStep^[k] (a, b)).1) Filter.atTop (nhds M)) :
    ellipticI a b = (Real.pi / 2) * M⁻¹ := by
  obtain ⟨M₀, hM₀pos, ht1, ht2⟩ := agm_exists_limit ha hb
  have hMeq : M = M₀ := tendsto_nhds_unique hlim ht1
  subst hMeq
  have hMne : M ≠ 0 := ne_of_gt hM₀pos
  have hlow : ∀ k : ℕ, (Real.pi / 2) / (agmStep^[k + 1] (a, b)).1 ≤ ellipticI a b := by
    intro k
    have hp := agmIter_pos ha hb (k + 1)
    have hge := agmIter_ge_snd ha hb k
    rw [← ellipticI_agmIter ha hb (k + 1)]
    exact (ellipticI_bounds hp.1 hp.2 hge).1
  have hhigh : ∀ k : ℕ, ellipticI a b ≤ (Real.pi / 2) / (agmStep^[k + 1] (a, b)).2 := by
    intro k
    have hp := agmIter_pos ha hb (k + 1)
    have hge := agmIter_ge_snd ha hb k
    rw [← ellipticI_agmIter ha hb (k + 1)]
    exact (ellipticI_bounds hp.1 hp.2 hge).2
  have ht1' : Filter.Tendsto (fun k => (Real.pi / 2) / (agmStep^[k + 1] (a, b)).1)
      Filter.atTop (nhds ((Real.pi / 2) / M)) :=
    tendsto_const_nhds.div ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht1) hMne
  have ht2' : Filter.Tendsto (fun k => (Real.pi / 2) / (agmStep^[k + 1] (a, b)).2)
      Filter.atTop (nhds ((Real.pi / 2) / M)) :=
    tendsto_const_nhds.div ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht2) hMne
  have hle1 : (Real.pi / 2) / M ≤ ellipticI a b :=
    le_of_tendsto ht1' (Filter.Eventually.of_forall hlow)
  have hle2 : ellipticI a b ≤ (Real.pi / 2) / M :=
    ge_of_tendsto ht2' (Filter.Eventually.of_forall hhigh)
  rw [le_antisymm hle2 hle1, div_eq_mul_inv]

private lemma hyp2F1_two_eq_agm_inv {α M₁ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hM₁ : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt (1 - α))).1)
      Filter.atTop (nhds M₁)) :
    hyp2F1 2 α = M₁⁻¹ := by
  have hb : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr (by linarith [hα.2])
  have hI1 : ellipticI 1 (Real.sqrt (1 - α)) = (Real.pi / 2) * M₁⁻¹ :=
    ellipticI_eq_pi_div_two_mul_agm_inv zero_lt_one hb hM₁
  have hI2 : ellipticI 1 (Real.sqrt (1 - α)) = (Real.pi / 2) * hyp2F1 2 α := by
    rw [← ellipticIntegral_eq_hyp2F1 hα]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hsq : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith [hα.2])
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    congr 2
    rw [hsq]
    nlinarith
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi (hI2.symm.trans hI1)

private lemma multiplier_two_eq_agm_div {α M₁ M₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hM₁ : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt (1 - α))).1)
      Filter.atTop (nhds M₁))
    (hM₂ : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt α)).1)
      Filter.atTop (nhds M₂)) :
    hyp2F1 2 α = M₁⁻¹ ∧ multiplier 2 α = M₂ / M₁ := by
  have h1 : hyp2F1 2 α = M₁⁻¹ := hyp2F1_two_eq_agm_inv hα hM₁
  have hα' : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hM₂' : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt (1 - (1 - α)))).1)
      Filter.atTop (nhds M₂) := by
    simpa only [sub_sub_cancel] using hM₂
  have h2 : hyp2F1 2 (1 - α) = M₂⁻¹ := hyp2F1_two_eq_agm_inv hα' hM₂'
  refine ⟨h1, ?_⟩
  simp only [multiplier, h1, h2, div_inv_eq_mul, inv_mul_eq_div]

private lemma multiplier_two_landen {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    multiplier 2 (4 * t / (1 + t) ^ 2) = 2 * multiplier 2 (t ^ 2) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hu_mem : 4 * t / (1 + t) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (sq_pos_of_pos h1t)]
    nlinarith [sq_pos_of_pos h1mt]
  have ht2_mem : t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
  obtain ⟨A, hApos, hAlim, _⟩ := agm_exists_limit zero_lt_one ht0
  obtain ⟨B, hBpos, hBlim, _⟩ :=
    agm_exists_limit zero_lt_one (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - t ^ 2))
  have hM2_t2 : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt (t ^ 2))).1)
      Filter.atTop (nhds A) := by
    simpa only [Real.sqrt_sq (le_of_lt ht0)] using hAlim
  have hmul_t2 : multiplier 2 (t ^ 2) = A / B :=
    (multiplier_two_eq_agm_div ht2_mem hBlim hM2_t2).2
  have hsqrt_u : Real.sqrt (4 * t / (1 + t) ^ 2) = (2 / (1 + t)) * Real.sqrt t := by
    have h1 : 4 * t / (1 + t) ^ 2 = (2 / (1 + t)) ^ 2 * t := by
      field_simp [ne_of_gt h1t]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt_1mu : Real.sqrt (1 - 4 * t / (1 + t) ^ 2) = (1 - t) / (1 + t) := by
    have h1 : 1 - 4 * t / (1 + t) ^ 2 = ((1 - t) / (1 + t)) ^ 2 := by
      field_simp [ne_of_gt h1t]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hstep_A : Filter.Tendsto (fun k => (agmStep^[k] (1, Real.sqrt (4 * t / (1 + t) ^ 2))).1)
      Filter.atTop (nhds ((2 / (1 + t)) * A)) := by
    have hpair : (1, Real.sqrt (4 * t / (1 + t) ^ 2)) =
        ((2 / (1 + t)) * (agmStep (1, t)).1, (2 / (1 + t)) * (agmStep (1, t)).2) := by
      refine Prod.ext ?_ ?_
      · dsimp [agmStep]; field_simp [ne_of_gt h1t]
      · dsimp [agmStep]; rw [one_mul, hsqrt_u]
    have hseq : ∀ k : ℕ, (agmStep^[k] (1, Real.sqrt (4 * t / (1 + t) ^ 2))).1 =
        (2 / (1 + t)) * (agmStep^[k + 1] (1, t)).1 := by
      intro k
      rw [hpair, agmIter_scale (by positivity : 0 < 2 / (1 + t)), Function.iterate_succ_apply]
    simp_rw [hseq]
    exact ((Filter.tendsto_add_atTop_iff_nat 1).mpr hAlim).const_mul (2 / (1 + t))
  have hstep_B : Filter.Tendsto
      (fun k => (agmStep^[k] (1, Real.sqrt (1 - 4 * t / (1 + t) ^ 2))).1)
      Filter.atTop (nhds ((1 / (1 + t)) * B)) := by
    have hpair : agmStep (1, (1 - t) / (1 + t)) =
        ((1 / (1 + t)) * 1, (1 / (1 + t)) * Real.sqrt (1 - t ^ 2)) := by
      refine Prod.ext ?_ ?_
      · dsimp [agmStep]; field_simp [ne_of_gt h1t]; ring
      · dsimp [agmStep]
        have h1 : 1 * ((1 - t) / (1 + t)) = (1 / (1 + t)) ^ 2 * (1 - t ^ 2) := by
          field_simp [ne_of_gt h1t]; ring
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hseq : ∀ k : ℕ, (agmStep^[k + 1] (1, Real.sqrt (1 - 4 * t / (1 + t) ^ 2))).1 =
        (1 / (1 + t)) * (agmStep^[k] (1, Real.sqrt (1 - t ^ 2))).1 := by
      intro k
      rw [hsqrt_1mu, Function.iterate_succ_apply, hpair,
        agmIter_scale (by positivity : 0 < 1 / (1 + t))]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [hseq]
    exact hBlim.const_mul (1 / (1 + t))
  have hmul_u : multiplier 2 (4 * t / (1 + t) ^ 2) =
      ((2 / (1 + t)) * A) / ((1 / (1 + t)) * B) :=
    (multiplier_two_eq_agm_div hu_mem hstep_B hstep_A).2
  rw [hmul_u, hmul_t2]
  field_simp [ne_of_gt h1t, ne_of_gt hBpos]

private lemma multiplier_two_singular_values :
    multiplier 2 ((Real.sqrt 2 - 1) ^ 2) = (Real.sqrt 2)⁻¹ ∧
    multiplier 2 ((Real.sqrt 2 - 1) ^ 4) = 1 / 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have ht1_mem : Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hland1 := multiplier_two_landen ht1_mem
  have heq1 : 4 * (Real.sqrt 2 - 1) / (1 + (Real.sqrt 2 - 1)) ^ 2 = 1 - (Real.sqrt 2 - 1) ^ 2 := by
    have hden : (1 + (Real.sqrt 2 - 1)) ^ 2 = 2 := by
      have : 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 := by ring
      rw [this, hsq2]
    rw [hden]
    nlinarith [hsq2]
  rw [heq1] at hland1
  have hmem1 : (Real.sqrt 2 - 1) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos ht1_mem.1, by nlinarith [ht1_mem.1, ht1_mem.2]⟩
  have hprops := (multiplier_props (by norm_num : (1 : ℝ) < 2)).1 ((Real.sqrt 2 - 1) ^ 2) hmem1
  have hm1_pos : 0 < multiplier 2 ((Real.sqrt 2 - 1) ^ 2) := hprops.2.1
  rw [hprops.2.2] at hland1
  have hm1_sq : (multiplier 2 ((Real.sqrt 2 - 1) ^ 2)) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    have hm_ne : multiplier 2 ((Real.sqrt 2 - 1) ^ 2) ≠ 0 := ne_of_gt hm1_pos
    have hmul : multiplier 2 ((Real.sqrt 2 - 1) ^ 2) * (multiplier 2 ((Real.sqrt 2 - 1) ^ 2))⁻¹ =
        multiplier 2 ((Real.sqrt 2 - 1) ^ 2) * (2 * multiplier 2 ((Real.sqrt 2 - 1) ^ 2)) := by
      rw [hland1]
    rw [mul_inv_cancel₀ hm_ne] at hmul
    rw [inv_pow, hsq2]
    linarith
  have hm1 : multiplier 2 ((Real.sqrt 2 - 1) ^ 2) = (Real.sqrt 2)⁻¹ := by
    have hdiff : (multiplier 2 ((Real.sqrt 2 - 1) ^ 2) - (Real.sqrt 2)⁻¹) *
        (multiplier 2 ((Real.sqrt 2 - 1) ^ 2) + (Real.sqrt 2)⁻¹) = 0 := by nlinarith
    have hpos : 0 < multiplier 2 ((Real.sqrt 2 - 1) ^ 2) + (Real.sqrt 2)⁻¹ := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos))
  have hland2 := multiplier_two_landen hmem1
  have heq2 : 4 * (Real.sqrt 2 - 1) ^ 2 / (1 + (Real.sqrt 2 - 1) ^ 2) ^ 2 = 1 / 2 := by
    have hden_pos : 0 < (1 + (Real.sqrt 2 - 1) ^ 2) ^ 2 := by positivity
    rw [div_eq_div_iff (ne_of_gt hden_pos) (by norm_num)]
    nlinarith [hsq2]
  have hpow4 : ((Real.sqrt 2 - 1) ^ 2) ^ 2 = (Real.sqrt 2 - 1) ^ 4 := by ring
  rw [heq2, hpow4, (multiplier_props (by norm_num : (1 : ℝ) < 2)).2.1] at hland2
  exact ⟨hm1, by linarith⟩

end AGMAndLanden

end OMA.P_mo_480598

theorem OMA.solution : type_of% @OMA.S_mo_480598.main := by
  refine ⟨OMA.P_mo_480598.level_signature_identities, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := OMA.P_mo_480598.multiplier_props hs
    exact ⟨h1, h2, h3, h4, fun α hα => OMA.P_mo_480598.hyp2F1_ode hs hα,
      OMA.P_mo_480598.hyp2F1_wronskian_const hs⟩
  · exact ⟨fun a b ha hb => OMA.P_mo_480598.agm_exists_limit ha hb,
      fun α hα M₁ M₂ hM₁ hM₂ => OMA.P_mo_480598.multiplier_two_eq_agm_div hα hM₁ hM₂,
      fun t ht => OMA.P_mo_480598.multiplier_two_landen ht,
      OMA.P_mo_480598.multiplier_two_singular_values.1,
      OMA.P_mo_480598.multiplier_two_singular_values.2⟩

