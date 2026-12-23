import FormalConjectures.ErdosProblems.«233»
import Mathlib.NumberTheory.Chebyshev

/-! The short-gap contribution to the second moment of consecutive prime gaps. -/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R3

open Filter Real Asymptotics
open scoped BigOperators

/-- Short gaps: the square of each gap is bounded by the cutoff times the gap. -/
def H1 : Prop :=
  (fun N : ℕ => ∑ n ∈ Finset.range N,
    if (primeGap n : ℝ) ≤ (log N)^3 then (primeGap n : ℝ)^2 else 0)
    =O[atTop] fun N => (N : ℝ) * (log N)^4

/-- The remaining estimate is only for gaps strictly above the cutoff. -/
def H2 : Prop :=
  (fun N : ℕ => ∑ n ∈ Finset.range N,
    if (log N)^3 < (primeGap n : ℝ) then (primeGap n : ℝ)^2 else 0)
    =O[atTop] fun N => (N : ℝ) * (log N)^4

lemma nth_prime_bound (N : ℕ) (hN : 8 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 20 * (N : ℝ) * log N := by
  let p := Nat.nth Nat.Prime N
  let x : ℝ := p
  let y : ℝ := N
  have hp : 2 ≤ p := (Nat.prime_nth_prime N).two_le
  have hpc : Nat.primeCounting p = N + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hx : (2 : ℝ) ≤ x := by
    change (2 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hy : (8 : ℝ) ≤ y := by
    change (8 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < log x := log_pos (by linarith)
  have hlogy : 0 ≤ log y := log_nonneg (by linarith)
  have hcount := Chebyshev.pi_ge p
  rw [hpc, Nat.cast_add, Nat.cast_one] at hcount
  change (x * log 2 - log (x + 1)) / log x ≤ y + 1 at hcount
  have hcount' := (div_le_iff₀ hlogx).mp hcount
  have hlogplus : log (x + 1) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    exact log_le_log (by positivity) (by linarith)
  have hlin : x * log 2 ≤ (y + 2) * log x + log 2 := by
    linarith only [hcount', hlogplus]
  let a : ℝ := 4 * (y + 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have halog : log a ≤ 2 * log y := calc
    log a ≤ log (y ^ 2) := log_le_log ha (by
      dsimp [a]
      nlinarith [mul_nonneg (show 0 ≤ y - 8 by linarith) (show 0 ≤ y by positivity)])
    _ = 2 * log y := by simpa using log_pow y 2
  -- Apply the tangent-line bound for log at a = 4(y+2) and absorb x/4.
  have ht := log_le_sub_one_of_pos (div_pos hx0 ha)
  rw [log_div hx0.ne' ha.ne'] at ht
  have hlog_upper : log x ≤ 2 * log y + x / a := by linarith
  have hscale := mul_le_mul_of_nonneg_left hlog_upper (show 0 ≤ y + 2 by positivity)
  have hdiv : (y + 2) * (x / a) = x / 4 := by
    field_simp [a, (show y + 2 ≠ 0 by positivity)]
    dsimp [a]
    ring
  have hlinear : (y + 2) * log x ≤ 4 * (y * log y) + x / 4 := by
    rw [mul_add, hdiv] at hscale
    nlinarith only [hscale, mul_nonneg (show 0 ≤ y - 2 by linarith) hlogy]
  have htwo : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hxlog := mul_le_mul_of_nonneg_left htwo hx0.le
  have hylog : log 2 ≤ y * log y := calc
    log 2 ≤ log y := log_le_log (by norm_num) (by linarith)
    _ ≤ y * log y := by nlinarith only [mul_nonneg (show 0 ≤ y - 1 by linarith) hlogy]
  change x ≤ 20 * y * log y
  linarith only [hlin, hlinear, hxlog, hylog]

private lemma gap_sum_le (N : ℕ) :
    (∑ n ∈ Finset.range N, (primeGap n : ℝ)) ≤ (Nat.nth Nat.Prime N : ℝ) := by
  exact_mod_cast (calc
    (∑ n ∈ Finset.range N, primeGap n) = Nat.nth Nat.Prime N - Nat.nth Nat.Prime 0 :=
      Finset.sum_range_tsub (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone N
    _ ≤ Nat.nth Nat.Prime N := Nat.sub_le ..)

/-- Chebyshev's lower bound on prime counting suffices for the short-gap part. -/
theorem short_gaps : H1 := by
  unfold H1
  refine isBigO_iff.mpr ⟨20, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with N hN
  have hlog : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (N : ℝ) * (log N)^4 by positivity)]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => by split <;> positivity))]
  calc
    _ ≤ ∑ n ∈ Finset.range N, (log N)^3 * (primeGap n : ℝ) := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      split_ifs with h
      · rw [sq]
        exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      · positivity
    _ = (log N)^3 * ∑ n ∈ Finset.range N, (primeGap n : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (log N)^3 * (Nat.nth Nat.Prime N : ℝ) :=
      mul_le_mul_of_nonneg_left (gap_sum_le N) (by positivity)
    _ ≤ (log N)^3 * (20 * (N : ℝ) * log N) :=
      mul_le_mul_of_nonneg_left (nth_prime_bound N hN) (by positivity)
    _ = 20 * ((N : ℝ) * (log N)^4) := by ring

-- Partition the same range of indices, so the two estimates add without changing N.
theorem main : H1 → H2 → type_of% @Erdos233.erdos_233.variants.upper_bound_unconditional := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  have hadd := h₁.add h₂
  have hsplit (N : ℕ) :
      (∑ n ∈ Finset.range N, if (primeGap n : ℝ) ≤ (log N)^3 then (primeGap n : ℝ)^2 else 0) +
      (∑ n ∈ Finset.range N, if (log N)^3 < (primeGap n : ℝ) then (primeGap n : ℝ)^2 else 0) =
      ∑ n ∈ Finset.range N, (primeGap n : ℝ)^2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : (primeGap n : ℝ) ≤ (log N)^3
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  simpa only [Pi.add_apply, hsplit, Nat.cast_sum, Nat.cast_pow] using hadd

end OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R3
