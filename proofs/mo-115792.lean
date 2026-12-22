import OMAStatements.S_mo_115792
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_115792

private noncomputable def stepRatio (a z : ℂ) (m : ℕ) : ℂ :=
  (a + ((m : ℂ) + 1 / 2)) * z ^ 2 / (((m : ℂ) + 1) * ((m : ℂ) + 2))

private theorem seriesTerm_succ (a z : ℂ) (j n : ℕ) :
    seriesTerm a z j (n + 1) = seriesTerm a z j n * stepRatio a z (2 * n + j) := by
  have hindex : 2 * (n + 1) + j = (2 * n + j + 1) + 1 := by omega
  simp only [seriesTerm, stepRatio, Finset.prod_range_succ]
  rw [hindex, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ, div_mul_div_comm]
  push_cast
  congr 1 <;> ring

private theorem stepRatio_norm_le_half (a z : ℂ) (n m : ℕ)
    (hn : cutoff a z ≤ n) (hm : 2 * n ≤ m) :
    ‖stepRatio a z m‖ ≤ 1 / 2 := by
  let x : ℝ := (m : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hn_x : 2 * (n : ℝ) ≤ x := by
    have h : 2 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [x]
    linarith only [h]
  have hcutoff : 2 * ‖z‖ ^ 2 + Real.sqrt ‖a‖ * ‖z‖ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hroot_nonneg : 0 ≤ Real.sqrt ‖a‖ * ‖z‖ := by positivity
  have hroot : Real.sqrt ‖a‖ * ‖z‖ ≤ (n : ℝ) :=
    (le_add_of_nonneg_left (show 0 ≤ 2 * ‖z‖ ^ 2 by positivity)).trans hcutoff
  have hsize : ‖a‖ * ‖z‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc
      _ = (Real.sqrt ‖a‖ * ‖z‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg a)]
      _ ≤ _ := pow_le_pow_left₀ hroot_nonneg hroot 2
  have hpower : 4 * (‖a‖ * ‖z‖ ^ 2) ≤ x ^ 2 := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith only [hsize]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hn_x 2
  have hlinear : 4 * ‖z‖ ^ 2 ≤ x := by
    linarith only [hcutoff, hroot_nonneg, hn_x]
  have hnorm (c : ℝ) (hc : 0 ≤ c) : ‖(m : ℂ) + (c : ℂ)‖ = (m : ℝ) + c := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real]
    exact abs_of_nonneg (by positivity)
  have hnumerator : ‖a + ((m : ℂ) + 1 / 2)‖ ≤ ‖a‖ + x := by
    have hreal : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      _ ≤ ‖a‖ + ‖(m : ℂ) + 1 / 2‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [hreal, hnorm (1 / 2) (by norm_num)]
        dsimp [x]
        linarith
  have hone : ‖(m : ℂ) + 1‖ = x := by simpa [x] using hnorm 1 zero_le_one
  have htwo : ‖(m : ℂ) + 2‖ = x + 1 := by
    simpa [x, add_assoc, one_add_one_eq_two] using hnorm 2 (by norm_num)
  rw [stepRatio, norm_div, norm_mul, norm_pow, norm_mul, hone, htwo]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ (‖a‖ + x) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hnumerator (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hlinear hx.le
      nlinarith only [hpower, h, hx.le]

private theorem seriesTerm_norm_succ (a z : ℂ) (j n : ℕ) (hn : cutoff a z ≤ n) :
    ‖seriesTerm a z j (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖seriesTerm a z j n‖ := by
  rw [seriesTerm_succ, norm_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (stepRatio_norm_le_half a z n (2 * n + j) hn (by omega)) (norm_nonneg _)

private theorem geometric_remainder {f : ℕ → ℂ} {N : ℕ}
    (hstep : ∀ n ≥ N, ‖f (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖f n‖)
    (k : ℕ) :
    ‖(∑' n, f n) - ∑ n ∈ Finset.range (N + k), f n‖ ≤
      2 * ‖f N‖ * (1 / 2 : ℝ) ^ k := by
  have hf : Summable f := by
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    exact Filter.eventually_atTop.mpr ⟨N, hstep⟩
  have hdecay (i : ℕ) : ‖f (i + N)‖ ≤ (1 / 2 : ℝ) ^ i * ‖f N‖ := by
    simpa using
      (le_geom (u := fun i ↦ ‖f (i + N)‖) (c := (1 / 2 : ℝ)) (by norm_num) i
        fun n _ ↦ by
          rw [show (n + 1) + N = (n + N) + 1 by omega]
          exact hstep (n + N) (by omega))
  rw [← hf.sum_add_tsum_nat_add (N + k), add_sub_cancel_left]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ k * ‖f N‖) * 2 := by
      refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun i ↦ ?_
      rw [show i + (N + k) = (i + k) + N by omega]
      calc
        _ ≤ (1 / 2 : ℝ) ^ (i + k) * ‖f N‖ := hdecay _
        _ = _ := by rw [pow_add]; ring
    _ = _ := by ring

end OMA.S_mo_115792

open OMA.S_mo_115792 in
theorem OMA.solution : type_of% @OMA.S_mo_115792.main := by
  intro B a z ha hz him k
  let N := cutoff a z
  change ‖cylinderU a z - approximation a z (N + k)‖ ≤
    errorBound a z N * (1 / 2 : ℝ) ^ k
  have hEven := geometric_remainder (f := seriesTerm a z 0) (N := N)
    (seriesTerm_norm_succ a z 0) k
  have hOdd := geometric_remainder (f := seriesTerm a z 1) (N := N)
    (seriesTerm_norm_succ a z 1) k
  rw [cylinderU, approximation, errorBound]
  calc
    _ = ‖evenFactor a z * ((∑' n, seriesTerm a z 0 n) -
          ∑ n ∈ Finset.range (N + k), seriesTerm a z 0 n) +
        oddFactor a z * ((∑' n, seriesTerm a z 1 n) -
          ∑ n ∈ Finset.range (N + k), seriesTerm a z 1 n)‖ := by
        congr 1
        ring
    _ ≤ ‖evenFactor a z‖ * (2 * ‖seriesTerm a z 0 N‖ * (1 / 2 : ℝ) ^ k) +
        ‖oddFactor a z‖ * (2 * ‖seriesTerm a z 1 N‖ * (1 / 2 : ℝ) ^ k) := by
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hEven (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hOdd (norm_nonneg _))
    _ = _ := by simp only [norm_mul]; ring
