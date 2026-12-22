import OMAStatements.S_mo_375739
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of the three divisor-sum assertions

The proof uses the finite square-block expansion for the gap, the weighted
hyperbola identity and reciprocal-phase cancellation for the mean, and a
first-frequency Bernoulli correlation for the sign changes.
-/

section

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

theorem first_shift (n : ℕ) : F₁star n = F₁ n + (n : ℝ) / 12 := by
  unfold F₁star F₁ runningError
  have h (x y : ℝ) : x - (y - 1 / 12) = (x - y) + 1 / 12 := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem second_shift (n : ℕ) : F₂star n = F₂ n - (n : ℝ) / 12 := by
  unfold F₂star F₂ runningError
  simp_rw [sub_add_eq_sub_sub]
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem centered_gap (n : ℕ) : F₁star n - F₂star n = G n := by
  unfold F₁star F₂star runningError G gapTerm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem second_from_first (n : ℕ) : F₂ n = F₁ n + (n : ℝ) / 6 - G n := by
  have h := centered_gap n
  rw [first_shift, second_shift] at h
  linarith

def P₀ (u : ℝ) : ℝ := -2 * u ^ 2 + 2 * u - 1 / 3
def P₁ (u : ℝ) : ℝ := (4 / 3) * u ^ 3 - (4 / 3) * u + 1 / 2
def P₂ (u : ℝ) : ℝ := -(4 / 3) * u ^ 4 + u ^ 2 - 1 / 96
def blockPolynomial (a u : ℝ) : ℝ := P₀ u + P₁ u / a + P₂ u / a ^ 2

private theorem sum_forward_difference (p q : ℝ → ℝ)
    (h : ∀ x : ℝ, q (x + 1) - q x = p x) (n : ℕ) :
    (∑ j ∈ Finset.range n, p (j : ℝ)) = q (n : ℝ) - q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← h]
      ring

private def powerSums (a t : ℝ) : ℝ :=
  (-2 + 1 / a ^ 2) / (2 * a) ^ 2 * (t * (t - 1) * (2 * t - 1) / 6) +
  (2 - (4 / 3) / a) / (2 * a) * (t * (t - 1) / 2) +
  (4 / 3) / a / (2 * a) ^ 3 * (t * (t - 1) / 2) ^ 2 -
  (4 / 3) / a ^ 2 / (2 * a) ^ 4 *
    (t * (t - 1) * (2 * t - 1) * (3 * t ^ 2 - 3 * t - 1) / 30) +
  (-1 / 3 + (1 / 2) / a - (1 / 96) / a ^ 2) * t

theorem full_block_polynomial (a : ℕ) (ha : 0 < a) :
    (∑ j ∈ Finset.range (2 * a + 1), blockPolynomial (a : ℝ) ((j : ℝ) / (2 * (a : ℝ)))) =
    (107 / 240 : ℝ) / (a : ℝ) - (1 / 96 : ℝ) / (a : ℝ) ^ 2 -
      (5 / 36 : ℝ) / (a : ℝ) ^ 3 + (1 / 180 : ℝ) / (a : ℝ) ^ 5 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have h (x : ℝ) :
      powerSums (a : ℝ) (x + 1) - powerSums (a : ℝ) x =
        blockPolynomial (a : ℝ) (x / (2 * (a : ℝ))) := by
    unfold powerSums blockPolynomial P₀ P₁ P₂
    field_simp
    ring
  rw [sum_forward_difference _ _ h, Nat.cast_add, Nat.cast_mul]
  push_cast
  unfold powerSums
  field_simp
  ring

theorem partial_block_leading (a b : ℕ) (ha : 0 < a) :
    (∑ j ∈ Finset.range (b + 1), P₀ ((j : ℝ) / (2 * (a : ℝ)))) =
      -(4 / 3) * (a : ℝ) * B₃ ((b : ℝ) / (2 * (a : ℝ))) +
      (P₀ 0 + P₀ ((b : ℝ) / (2 * (a : ℝ)))) / 2 -
      (b : ℝ) / (12 * (a : ℝ) ^ 2) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  let q (t : ℝ) := -(2 / (2 * (a : ℝ)) ^ 2) * (t * (t - 1) * (2 * t - 1) / 6) +
    (2 / (2 * (a : ℝ))) * (t * (t - 1) / 2) - t / 3
  have h (x : ℝ) : q (x + 1) - q x = P₀ (x / (2 * (a : ℝ))) := by
    dsimp [q, P₀]
    field_simp
    ring
  rw [sum_forward_difference _ _ h, Nat.cast_add]
  dsimp [q, P₀, B₃]
  field_simp
  ring

def squareBlock (a b : ℕ) : ℝ := ∑ j ∈ Finset.range (b + 1), gapTerm (a ^ 2 + j)

private theorem final_square_block (a b : ℕ) :
    G ((a + 1) ^ 2 + b) = G ((a + 1) ^ 2 - 1) + squareBlock (a + 1) b := by
  have hp : 0 < (a + 1) ^ 2 := by positivity
  have he : (a + 1) ^ 2 + b = ((a + 1) ^ 2 - 1) + (b + 1) := by omega
  conv_lhs => rw [he]
  unfold G squareBlock
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

theorem square_block_decomposition (a b : ℕ) :
    G ((a + 1) ^ 2 + b) =
      (∑ j ∈ Finset.range a, squareBlock (j + 1) (2 * (j + 1))) + squareBlock (a + 1) b := by
  have hwhole (k : ℕ) :
      G ((k + 1) ^ 2 - 1) = ∑ j ∈ Finset.range k, squareBlock (j + 1) (2 * (j + 1)) := by
    induction k with
    | zero => simp [G]
    | succ k ih =>
      have he : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
      change G ((k + 1 + 1) ^ 2 - 1) =
        ∑ j ∈ Finset.range (k + 1), squareBlock (j + 1) (2 * (j + 1))
      rw [he, Nat.add_sub_cancel, final_square_block, ih, Finset.sum_range_succ]
  rw [final_square_block, hwhole]

theorem log_one_add_degree_four (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)| ≤ 2 * x ^ 5 := by
  have hx : |(-x)| < 1 := by
    rw [abs_neg, abs_of_nonneg h₀]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_neg,
    abs_of_nonneg h₀, sub_neg_eq_add] at h
  norm_num at h
  have he : -x + x ^ 2 / 2 + (-x) ^ 3 / 3 + (-x) ^ 4 / 4 + Real.log (1 + x) =
      Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) := by ring
  rw [he] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  have hp : 0 ≤ x ^ 5 := pow_nonneg h₀ _
  nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * x by linarith)]

theorem block_error_of_pointwise_bound (a : ℕ) (C : ℝ)
    (h : ∀ j ≤ 2 * a, |gapTerm (a ^ 2 + j) -
      blockPolynomial (a : ℝ) ((j : ℝ) / (2 * (a : ℝ)))| ≤ C) :
    |squareBlock a (2 * a) -
      ∑ j ∈ Finset.range (2 * a + 1),
        blockPolynomial (a : ℝ) ((j : ℝ) / (2 * (a : ℝ)))| ≤
      ((2 * a + 1 : ℕ) : ℝ) * C := by
  unfold squareBlock
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (2 * a + 1),
        |gapTerm (a ^ 2 + j) - blockPolynomial (a : ℝ) ((j : ℝ) / (2 * (a : ℝ)))| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Finset.range (2 * a + 1), C := by
      apply Finset.sum_le_sum
      intro j hj
      exact h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by simp

theorem both_signs_of_margins (w : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hgap : ∀ᶠ n in atTop, |G n| ≤ c * w n / 2)
    (hplus : ∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ 0 < w j ∧ c * w j ≤ F₁star j)
    (hminus : ∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ 0 < w j ∧ F₁star j ≤ -(c * w j)) :
    (∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ 0 < F₁star j ∧ 0 < F₂star j) ∧
    (∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ F₁star j < 0 ∧ F₂star j < 0) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp hgap
  constructor
  · intro M
    obtain ⟨j, hj, hw, hsign⟩ := hplus (max M L)
    have hg := (abs_le.mp (hL j ((le_max_right M L).trans hj))).2
    have hdiff := centered_gap j
    have hwc := mul_pos hc hw
    exact ⟨j, (le_max_left M L).trans hj, by linarith, by linarith⟩
  · intro M
    obtain ⟨j, hj, hw, hsign⟩ := hminus (max M L)
    have hg := (abs_le.mp (hL j ((le_max_right M L).trans hj))).1
    have hdiff := centered_gap j
    have hwc := mul_pos hc hw
    exact ⟨j, (le_max_left M L).trans hj, by linarith, by linarith⟩

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

/-- The uniform error term in the square-block Taylor expansion. -/
def PointwiseBlockBound (C : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ j ≤ 2 * a,
    |gapTerm (a ^ 2 + j) - blockPolynomial (a : ℝ) ((j : ℝ) / (2 * (a : ℝ)))| ≤
      C / (a : ℝ) ^ 3

theorem full_block_error (C : ℝ) (hC : 0 ≤ C) (ht : PointwiseBlockBound C)
    (a : ℕ) (ha : 0 < a) :
    |squareBlock a (2 * a) - (107 / 240 : ℝ) / (a : ℝ)| ≤ (3 * C + 1) / (a : ℝ)^2 := by
  let A : ℝ := a
  have hA : 0 < A := by
    change (0 : ℝ) < (a : ℝ)
    exact_mod_cast ha
  have hA₁ : 1 ≤ A := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast (show 1 ≤ a by omega)
  have h := block_error_of_pointwise_bound a (C / A^3) (ht a ha)
  rw [full_block_polynomial a ha] at h
  change |squareBlock a (2 * a) -
    ((107 / 240 : ℝ) / A - (1 / 96 : ℝ) / A^2 - (5 / 36 : ℝ) / A^3 +
      (1 / 180 : ℝ) / A^5)| ≤ ((2 * a + 1 : ℕ) : ℝ) * (C / A^3) at h
  have hscaled : ((2 * a + 1 : ℕ) : ℝ) * (C / A^3) ≤ (3 * C) / A^2 := by
    calc
      _ ≤ (3 * A) * (C / A^3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        change 2 * A + 1 ≤ 3 * A
        linarith
      _ = _ := by field_simp
  have htail : |-((1 / 96 : ℝ) / A^2) - (5 / 36 : ℝ) / A^3 +
      (1 / 180 : ℝ) / A^5| ≤ 1 / A^2 := by
    have h₁ : 0 ≤ (1 / 96 : ℝ) / A^2 := by positivity
    have h₂ : 0 ≤ (5 / 36 : ℝ) / A^3 := by positivity
    have h₃ : 0 ≤ (1 / 180 : ℝ) / A^5 := by positivity
    have h₄ : (5 / 36 : ℝ) / A^3 ≤ (5 / 36 : ℝ) / A^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hA₁ (by decide))
    have h₅ : (1 / 180 : ℝ) / A^5 ≤ (1 / 180 : ℝ) / A^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hA₁ (by decide))
    rw [abs_le]
    constructor <;> linarith [show (1 / 96 : ℝ) / A^2 + (5 / 36 : ℝ) / A^2 +
      (1 / 180 : ℝ) / A^2 ≤ 1 / A^2 by
      rw [← add_div, ← add_div]
      gcongr
      norm_num]
  change |squareBlock a (2 * a) - (107 / 240 : ℝ) / A| ≤ (3 * C + 1) / A^2
  calc
    _ = |(squareBlock a (2 * a) -
        ((107 / 240 : ℝ) / A - (1 / 96 : ℝ) / A^2 - (5 / 36 : ℝ) / A^3 +
          (1 / 180 : ℝ) / A^5)) +
        (-((1 / 96 : ℝ) / A^2) - (5 / 36 : ℝ) / A^3 + (1 / 180 : ℝ) / A^5)| := by
      congr 1
      ring
    _ ≤ (3 * C) / A^2 + 1 / A^2 := by
      exact (abs_add_le ..).trans (add_le_add (h.trans hscaled) htail)
    _ = _ := (add_div ..).symm

private theorem reciprocal_sq_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)^2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by positivity
    have hx₁ : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep : 1 / x^2 ≤ 2 / x - 2 / (x + 1) := by
      have hident : 2 / x - 2 / (x + 1) - 1 / x^2 = (x - 1) / (x^2 * (x + 1)) := by
        field_simp
        ring
      have hn : 0 ≤ (x - 1) / (x^2 * (x + 1)) := by positivity
      linarith
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change _ + 1 / x^2 ≤ 2 - 2 / (x + 1)
    change _ ≤ 2 - 2 / x at ih
    linarith

theorem previous_blocks_error (C : ℝ) (hC : 0 ≤ C) (ht : PointwiseBlockBound C) (k : ℕ) :
    |(∑ j ∈ Finset.range k, squareBlock (j + 1) (2 * (j + 1))) -
      (107 / 240 : ℝ) * Real.log ((k : ℝ) + 1)| ≤ 6 * C + 3 := by
  let w : ℝ := 107 / 240
  have hw : 0 ≤ w := by norm_num [w]
  have hw₁ : w ≤ 1 := by norm_num [w]
  have hsum :
      |(∑ j ∈ Finset.range k, squareBlock (j + 1) (2 * (j + 1))) -
        ∑ j ∈ Finset.range k, w / ((j : ℝ) + 1)| ≤ 2 * (3 * C + 1) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range k,
        |squareBlock (j + 1) (2 * (j + 1)) - w / ((j : ℝ) + 1)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j ∈ Finset.range k, (3 * C + 1) / ((j : ℝ) + 1)^2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa [w, Nat.cast_add] using full_block_error C hC ht (j + 1) (by omega)
      _ = (3 * C + 1) * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)^2 := by
        rw [Finset.mul_sum]; simp_rw [mul_one_div]
      _ ≤ 2 * (3 * C + 1) := by
        rw [mul_comm (2 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := reciprocal_sq_sum k
        have hb : 0 ≤ 2 / ((k : ℝ) + 1) := by positivity
        linarith
  have hh : (∑ j ∈ Finset.range k, w / ((j : ℝ) + 1)) = w * (harmonic k : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    simp [div_eq_mul_inv]
  rw [hh] at hsum
  have hH₀ : Real.log ((k : ℝ) + 1) ≤ harmonic k := by
    simpa using log_add_one_le_harmonic k
  have hH₁ : (harmonic k : ℝ) ≤ 1 + Real.log ((k : ℝ) + 1) := by
    cases k with
    | zero => simp
    | succ k =>
      apply (harmonic_le_one_add_log (k + 1)).trans
      apply add_le_add_right
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
  have hH : |w * (harmonic k : ℝ) - w * Real.log ((k : ℝ) + 1)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hH₀)]
    calc
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left (by linarith) hw
      _ ≤ _ := by simpa using hw₁
  change |_ - w * Real.log ((k : ℝ) + 1)| ≤ _
  exact (abs_sub_le _ (w * (harmonic k : ℝ)) _).trans (by linarith)

private theorem unit_grid (a j : ℕ) (ha : 0 < a) (hj : j ≤ 2 * a) :
    (j : ℝ) / (2 * (a : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 2 * (a : ℝ) := by positivity
  refine ⟨by positivity, (div_le_iff₀ hpos).2 ?_⟩
  have hj' : (j : ℝ) ≤ ((2 * a : ℕ) : ℝ) := by exact_mod_cast hj
  simpa using hj'

private theorem polynomial_bounds (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |P₀ t| ≤ 5 ∧ |P₁ t| ≤ 4 ∧ |P₂ t| ≤ 3 := by
  have ht₂ : t^2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have ht₃ : t^3 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have ht₄ : t^4 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have hn₂ : 0 ≤ t^2 := by positivity
  have hn₃ : 0 ≤ t^3 := pow_nonneg ht.1 _
  have hn₄ : 0 ≤ t^4 := by positivity
  unfold P₀ P₁ P₂
  rcases ht with ⟨ht₀, ht₁⟩
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

theorem partial_block_error (C : ℝ) (hC : 0 ≤ C) (ht : PointwiseBlockBound C)
    (a b : ℕ) (ha : 0 < a) (hb : b ≤ 2 * a) :
    |squareBlock a b - (-(4 / 3) * (a : ℝ) * B₃ ((b : ℝ) / (2 * (a : ℝ))))| ≤
      3 * (C + 7) + 6 := by
  let A : ℝ := a
  let u : ℕ → ℝ := fun j => (j : ℝ) / (2 * A)
  have hA : 0 < A := by
    change (0 : ℝ) < (a : ℝ)
    exact_mod_cast ha
  have hA₁ : 1 ≤ A := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast (show 1 ≤ a by omega)
  have hb' : (b : ℝ) ≤ 2 * A := by
    change (b : ℝ) ≤ 2 * (a : ℝ)
    exact_mod_cast hb
  have hsum : |squareBlock a b - ∑ j ∈ Finset.range (b + 1), P₀ (u j)| ≤ 3 * (C + 7) := by
    unfold squareBlock
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range (b + 1), |gapTerm (a^2+j) - P₀ (u j)| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.range (b + 1), (C + 7) / A := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj'' := hj'.trans hb
        have he := ht a ha j hj''
        rcases polynomial_bounds (u j) (unit_grid a j ha hj'') with ⟨_, h₁, h₂⟩
        have hh : |blockPolynomial A (u j) - P₀ (u j)| ≤ 4 / A + 3 / A^2 := by
          unfold blockPolynomial
          rw [show P₀ (u j) + P₁ (u j) / A + P₂ (u j) / A^2 - P₀ (u j) =
            P₁ (u j) / A + P₂ (u j) / A^2 by ring]
          refine (abs_add_le ..).trans ?_
          rw [abs_div, abs_div, abs_of_pos hA, abs_of_pos (pow_pos hA _)]
          gcongr
        refine (abs_sub_le _ (blockPolynomial A (u j)) _).trans ((add_le_add he hh).trans ?_)
        have h₃ : C / A^3 ≤ C / A :=
          div_le_div_of_nonneg_left hC hA (by simpa using pow_le_pow_right₀ hA₁ (show 1 ≤ 3 by decide))
        have h₄ : (3 : ℝ) / A^2 ≤ 3 / A :=
          div_le_div_of_nonneg_left (by norm_num) hA
            (by simpa using pow_le_pow_right₀ hA₁ (show 1 ≤ 2 by decide))
        rw [add_div, show (7 : ℝ) / A = 4 / A + 3 / A by ring]
        linarith
      _ = ((b : ℝ) + 1) * ((C + 7) / A) := by simp
      _ ≤ (3 * A) * ((C + 7) / A) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have hp : |(∑ j ∈ Finset.range (b + 1), P₀ (u j)) -
       (-(4 / 3) * A * B₃ (u b))| ≤ 6 := by
    dsimp [u, A]
    rw [partial_block_leading a b ha]
    change |-(4 / 3) * A * B₃ (u b) + (P₀ 0 + P₀ (u b)) / 2 -
      (b : ℝ) / (12 * A^2) - (-(4 / 3) * A * B₃ (u b))| ≤ 6
    rw [show -(4 / 3) * A * B₃ (u b) + (P₀ 0 + P₀ (u b)) / 2 -
        (b : ℝ) / (12 * A^2) - (-(4 / 3) * A * B₃ (u b)) =
        (P₀ 0 + P₀ (u b)) / 2 - (b : ℝ) / (12 * A^2) by ring]
    have h0 := (polynomial_bounds 0 (by norm_num)).1
    have h1 := (polynomial_bounds (u b) (unit_grid a b ha hb)).1
    have hbnd : 0 ≤ (b : ℝ) / (12 * A^2) := by positivity
    have hbnd₁ : (b : ℝ) / (12 * A^2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have hs := pow_le_pow_right₀ hA₁ (show 1 ≤ 2 by decide)
      rw [pow_one] at hs
      linarith
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  exact (abs_sub_le _ (∑ j ∈ Finset.range (b + 1), P₀ (u j)) _).trans (add_le_add hsum hp)

private theorem bernoulli_lipschitz (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |B₃ x - B₃ y| ≤ 7 * |x - y| := by
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  have hxx : x^2 ≤ 1 := pow_le_one₀ hx₀ hx₁
  have hyy : y^2 ≤ 1 := pow_le_one₀ hy₀ hy₁
  have hxy : x * y ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hx₁ hy₁ hy₀ (by norm_num)
      _ = _ := by norm_num
  have hp : |x^2 + x*y + y^2 - (3/2)*(x+y) + 1/2| ≤ 7 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx₀ hy₀]
  rw [show B₃ x - B₃ y =
    (x^2 + x*y + y^2 - (3/2)*(x+y) + 1/2) * (x - y) by unfold B₃; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

theorem cubic_gap_of_block_bound (C : ℝ) (hC : 0 ≤ C) (hTaylor : PointwiseBlockBound C) :
    ∀ n : ℕ, 1 ≤ n → |F₁star n - F₂star n - cubicApprox n| ≤ 9 * C + 36 := by
  intro n hn
  let r := Real.sqrt (n : ℝ)
  let a := ⌊r⌋₊
  let A : ℝ := a
  let t := r - A
  have hr₁ : 1 ≤ r := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr₂ : r ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hra : A ≤ r := Nat.floor_le (by linarith)
  have hrA : r < A + 1 := Nat.lt_floor_add_one r
  have ha : 0 < a := by
    have : 1 ≤ a := Nat.le_floor (by simpa using hr₁)
    omega
  have hA₁ : 1 ≤ A := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast (show 1 ≤ a by omega)
  have hA : 0 < A := by linarith
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ha₂ : a^2 ≤ n := by
    have h : A^2 ≤ (n : ℝ) := by
      rw [← hr₂]
      exact pow_le_pow_left₀ (by linarith) hra 2
    change (a : ℝ)^2 ≤ (n : ℝ) at h
    exact_mod_cast h
  have han : n < (a+1)^2 := by
    have h : (n : ℝ) < (A+1)^2 := by
      rw [← hr₂]
      exact pow_lt_pow_left₀ hrA (by linarith) (by decide)
    change (n : ℝ) < ((a : ℝ)+1)^2 at h
    exact_mod_cast h
  let b := n - a^2
  have hnab : a^2 + b = n := by dsimp [b]; omega
  have hb : b ≤ 2 * a := by
    have h : (a + 1)^2 = a^2 + 2*a + 1 := by ring
    rw [h] at han
    omega
  let v : ℝ := (b : ℝ) / (2 * A)
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := unit_grid a b ha hb
  have hbr : (b : ℝ) = r^2 - A^2 := by
    have h : (a : ℝ)^2 + (b : ℝ) = (n : ℝ) := by exact_mod_cast hnab
    change A^2 + (b : ℝ) = (n : ℝ) at h
    linarith
  have hvt : v - t = t^2 / (2 * A) := by
    dsimp [v, t]
    rw [hbr]
    field_simp
    ring
  have hvdist : |v - t| ≤ 1 / (2 * A) := by
    rw [hvt, abs_of_nonneg (by positivity)]
    gcongr
    exact pow_le_one₀ ht.1 ht.2
  let w : ℝ := 107 / 240
  let cubic : ℝ → ℝ := fun u => -(4/3) * A * B₃ u
  have hcubic : |cubic v - cubic t| ≤ 5 := by
    dsimp [cubic]
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonpos (by norm_num : -(4/3 : ℝ) ≤ 0),
      abs_of_pos hA]
    calc
      _ ≤ (- -(4/3 : ℝ)) * A * (7 * (1 / (2 * A))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (bernoulli_lipschitz v t hv ht).trans (by gcongr)
      _ ≤ _ := by
        have he : (- -(4/3 : ℝ)) * A * (7 * (1 / (2 * A))) = 14/3 := by field_simp; ring
        rw [he]
        norm_num
  have hlog : |w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ)| ≤ 1 := by
    have hq : 1 ≤ r / A := (le_div_iff₀ hA).2 (by simpa using hra)
    have hq' : r / A ≤ 2 := (div_le_iff₀ hA).2 (by linarith)
    have hlog₀ := Real.log_nonneg hq
    have hlog₁ := Real.log_le_sub_one_of_pos (show 0 < r / A by positivity)
    have he : w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ) =
        -w * Real.log (r / A) := by
      rw [Real.log_div (by linarith : r ≠ 0) hA.ne']
      have hl : Real.log r = Real.log (n : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg n)
      rw [hl]
      dsimp [w]
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by norm_num [w] : 0 ≤ w),
      abs_of_nonneg hlog₀]
    dsimp [w]
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  let completed : ℝ := ∑ j ∈ Finset.range k, squareBlock (j + 1) (2 * (j + 1))
  have hdecomp : G n = completed + squareBlock a b := by
    rw [← hnab, hk, square_block_decomposition]
  have hcompleted : |completed - w * Real.log A| ≤ 6 * C + 3 := by
    have he : A = (k : ℝ) + 1 := by change (a : ℝ) = _; simp [hk]
    rw [he]
    exact previous_blocks_error C hC hTaylor k
  have hpartial : |squareBlock a b - cubic v| ≤ 3 * (C + 7) + 6 :=
    partial_block_error C hC hTaylor a b ha hb
  rw [centered_gap, hdecomp]
  change |completed + squareBlock a b - (cubic t + (107 / 480 : ℝ) * Real.log (n : ℝ))| ≤ _
  rw [show completed + squareBlock a b - (cubic t + (107 / 480 : ℝ) * Real.log (n : ℝ)) =
    (completed - w * Real.log A) + (squareBlock a b - cubic v) +
      (cubic v - cubic t) + (w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ)) by ring]
  calc
    _ ≤ |(completed - w * Real.log A) + (squareBlock a b - cubic v) + (cubic v - cubic t)| +
      |w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ)| := abs_add_le ..
    _ ≤ |(completed - w * Real.log A) + (squareBlock a b - cubic v)| +
      |cubic v - cubic t| + |w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ)| := by
      gcongr
      exact abs_add_le ..
    _ ≤ |completed - w * Real.log A| + |squareBlock a b - cubic v| +
      |cubic v - cubic t| + |w * Real.log A - (107 / 480 : ℝ) * Real.log (n : ℝ)| := by
      gcongr
      exact abs_add_le ..
    _ ≤ _ := by linarith

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

def smoothProxy (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * (Real.log (Real.sqrt (m : ℝ)) + Real.eulerMascheroniConstant) -
    (m : ℝ) + 1 / 3 - 9 / (160 * (m : ℝ))

private def logMinusFive (x : ℝ) : ℝ := -(x + x^2/2 + x^3/3 + x^4/4 + x^5/5)

private theorem log_one_sub_degree_five (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |Real.log (1-x) - logMinusFive x| ≤ 2*x^6 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx]; linarith) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_of_nonneg hx] at h
  norm_num at h
  have he : x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + Real.log (1-x) =
      Real.log (1-x) - logMinusFive x := by unfold logMinusFive; ring
  rw [he] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-x)).2 ?_)
  nlinarith [mul_nonneg (pow_nonneg hx 6) (show 0 ≤ 1-2*x by linarith)]

private def smoothPolynomial (t : ℝ) : ℝ :=
  t^14/2560 - 9*t^13/2560 + 87*t^12/5120 - 73*t^11/1280 + 1121*t^10/7680 -
    1147*t^9/3840 + 3839*t^8/7680 - 265*t^7/384 + 999*t^6/1280 - 5491*t^5/7680 +
    1573*t^4/3072 - 363*t^3/1280 + 15*t^2/128 - 47*t/960 + 7/320

private theorem smoothPolynomial_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |smoothPolynomial t| ≤ 5 := by
  have h (k : ℕ) : 0 ≤ t^k ∧ t^k ≤ 1 := ⟨pow_nonneg ht _, pow_le_one₀ ht ht'⟩
  unfold smoothPolynomial
  rw [abs_le]
  constructor <;> linarith [(h 2).1, (h 2).2, (h 3).1, (h 3).2, (h 4).1, (h 4).2,
    (h 5).1, (h 5).2, (h 6).1, (h 6).2, (h 7).1, (h 7).2,
    (h 8).1, (h 8).2, (h 9).1, (h 9).2, (h 10).1, (h 10).2,
    (h 11).1, (h 11).2, (h 12).1, (h 12).2, (h 13).1, (h 13).2, (h 14).1, (h 14).2]

private theorem smooth_polynomial_identity (t : ℝ) :
    let q := 1 - (t - t^2)/2
    let p := logMinusFive ((t - t^2)/2)
    ((2+t^2)*p - q^2 - t*q + 1 - t^2/3 + 9*t^4/160)*q^4 +
      (2+t^2)*(t*q^3/2 - t^2*q^2/12 + t^4/120) = t^6*smoothPolynomial t := by
  dsimp [logMinusFive, smoothPolynomial]
  ring

theorem smooth_proxy_bound (m : ℕ) (hm : 1 ≤ m) :
    |f₁ m - smoothProxy m| ≤ 176 / (m : ℝ)^2 := by
  let r := Real.sqrt (m : ℝ)
  have hr₁ : 1 ≤ r := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hr : 0 < r := by linarith
  have hr₂ : r^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  let t := 1/r
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  have hrt : r = 1/t := by dsimp [t]; field_simp
  let x := (t - t^2)/2
  let q := 1 - x
  let p := logMinusFive x
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hxt : x ≤ t := by dsimp [x]; nlinarith [sq_nonneg t]
  have hx₁ : x ≤ 1/2 := by dsimp [x]; nlinarith [sq_nonneg t]
  have hq₁ : 1/2 ≤ q := by dsimp [q]; linarith
  have hq : 0 < q := by linarith
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  have hs : smoothArgument m = r*q := by
    change r - (r-1)/(2*r) = r*q
    dsimp only [q, x, t]
    field_simp
  let poly : ℝ := ((2+t^2)*p - q^2 - t*q + 1 - t^2/3 + 9*t^4/160)*q^4 +
      (2+t^2)*(t*q^3/2 - t^2*q^2/12 + t^4/120)
  have he : (f₁ m - smoothProxy m) * (t^2*q^4) =
      poly + (2+t^2)*q^4*(Real.log q-p) := by
    rw [f₁, hs]
    unfold approximant harmonicApprox smoothProxy
    change ((2*(m : ℝ)+1) * (Real.log (r*q)+Real.eulerMascheroniConstant+
      1/(2*(r*q))-1/(12*(r*q)^2)+1/(120*(r*q)^4))-(r*q)^2-r*q-
      ((2*(m : ℝ)+1)*(Real.log r+Real.eulerMascheroniConstant)-(m : ℝ)+1/3-
        9/(160*(m : ℝ))))*(t^2*q^4) = _
    rw [Real.log_mul hr.ne' hq.ne', ← hr₂, hrt]
    dsimp only [poly]
    field_simp
    ring
  have hpoly : |poly| ≤ 5*t^6 := by
    have h : poly = t^6*smoothPolynomial t := smooth_polynomial_identity t
    rw [h, abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm (5 : ℝ)]
    exact mul_le_mul_of_nonneg_left (smoothPolynomial_bound t ht.le ht₁) (by positivity)
  have hlog : |Real.log q-p| ≤ 2*t^6 :=
    (log_one_sub_degree_five x hx hx₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxt 6) (by norm_num))
  have hweight : (2+t^2)*q^4 ≤ 3 := by
    have hpow : t^2 ≤ 1 := pow_le_one₀ ht.le ht₁
    calc
      _ ≤ (2+t^2)*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq') (by positivity)
      _ ≤ _ := by linarith
  have hproduct : |(2+t^2)*q^4*(Real.log q-p)| ≤ 6*t^6 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2+t^2)*q^4)]
    calc
      _ ≤ 3*(2*t^6) := mul_le_mul hweight hlog (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have herror : |f₁ m - smoothProxy m| * (t^2*q^4) ≤ 11*t^6 := by
    rw [← abs_of_pos (show 0 < t^2*q^4 by positivity), ← abs_mul, he]
    exact (abs_add_le ..).trans (by linarith)
  have hq4 : (1/16 : ℝ) ≤ q^4 := by
    calc
      (1/16 : ℝ) = (1/2 : ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq₁ 4
  have hsmall : |f₁ m - smoothProxy m| * (t^2*(1/16)) ≤ 11*t^6 := by
    refine le_trans ?_ herror
    gcongr
  have hf : |f₁ m - smoothProxy m| ≤ 176*t^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < t^2 * (1/16) by positivity)
    calc
      _ ≤ 11*t^6 := hsmall
      _ = _ := by ring
  rw [show 176 / (m : ℝ)^2 = 176*t^4 by
    rw [← hr₂]
    dsimp only [t]
    field_simp]
  exact hf

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

private def logPlusFour (x : ℝ) : ℝ := x - x^2/2 + x^3/3 - x^4/4

private def floorPolynomial (t u : ℝ) : ℝ :=
  t*(2*u^4+1/120) + 8*u^5 - 4*u^3/3 + u/30

private theorem floor_polynomial_identity (t u : ℝ) :
    let z := 2*u*t
    (2*(1+z)+t^2)*(-logPlusFour z/2 + t/2 - t^2/12 + t^4/120) +
        t*(2*u-1) - t^2/6 + (9/160)*t^4 -
        t^2*(P₀ u+t*P₁ u+t^2*P₂ u) = t^5*floorPolynomial t u := by
  dsimp [logPlusFour, P₀, P₁, P₂, floorPolynomial]
  ring

private theorem floorPolynomial_bound (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |floorPolynomial t u| ≤ 12 := by
  have h (k : ℕ) : 0 ≤ u^k ∧ u^k ≤ 1 := ⟨pow_nonneg hu _, pow_le_one₀ hu hu'⟩
  have hb : 0 ≤ t*(2*u^4+1/120) := by positivity
  have hb' : t*(2*u^4+1/120) ≤ 2+1/120 := by
    calc
      _ ≤ 1*(2*u^4+1/120) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ ≤ _ := by linarith [(h 4).2]
  unfold floorPolynomial
  rw [abs_le]
  constructor <;> linarith [(h 3).1, (h 3).2, (h 5).1, (h 5).2]

private theorem block_pointwise_large (a j : ℕ) (ha : 4 ≤ a) (hj : j ≤ 2*a) :
    |gapTerm (a^2+j) - blockPolynomial (a : ℝ) ((j : ℝ) / (2*(a : ℝ)))| ≤
      400 / (a : ℝ)^3 := by
  let A : ℝ := a
  have hA₄ : 4 ≤ A := by change (4 : ℝ) ≤ (a : ℝ); exact_mod_cast ha
  have hA : 0 < A := by linarith
  let t := 1/A
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₄ : t ≤ 1/4 := (div_le_iff₀ hA).2 (by linarith)
  have ht₁ : t ≤ 1 := by linarith
  have hAt : A = 1/t := by dsimp [t]; field_simp
  let u : ℝ := (j : ℝ) / (2*A)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*A)).2
    have h : (j : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast hj
    simpa [A] using h
  let z : ℝ := 2*u*t
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzt : z ≤ 2*t := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu₁) ht.le]
  have hz₁ : z ≤ 1/2 := by linarith
  have hp : 0 < 1+z := by linarith
  let m := a^2+j
  have hm₀ : 1 ≤ m := by
    have ha₂ : 0 < a^2 := by positivity
    omega
  have hm : (m : ℝ) = A^2*(1+z) := by
    dsimp only [m, z, u, t, A]
    push_cast
    have hA' : (0 : ℝ) < (a : ℝ) := hA
    field_simp
  let r := Real.sqrt (m : ℝ)
  have hlo : A ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [hm]
    nlinarith [mul_nonneg (sq_nonneg A) hz]
  have hhi : r < A+1 := by
    have hj' : (j : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast hj
    have h : (m : ℝ) < (A+1)^2 := by
      dsimp only [m,A]
      push_cast
      nlinarith
    have hsq := Real.sqrt_lt_sqrt (Nat.cast_nonneg m) h
    rwa [Real.sqrt_sq (by linarith : 0 ≤ A+1)] at hsq
  have hfloor : floorArgument m = A := by
    have he : ⌊r⌋₊ = a := (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2 ⟨hlo,hhi⟩
    change (⌊r⌋₊ : ℝ) = A
    rw [he]
  have hlogr : Real.log r = Real.log A + Real.log (1+z)/2 := by
    dsimp only [r]
    rw [Real.log_sqrt (Nat.cast_nonneg m), hm, Real.log_mul (by positivity) hp.ne', Real.log_pow]
    ring
  let W : ℝ := (2*(1+z)+t^2)/2
  let E : ℝ := f₂ m - smoothProxy m + 1/6 - blockPolynomial A u
  have he : E*t^2 = t^5*floorPolynomial t u - W*(Real.log (1+z) - logPlusFour z) +
      (9/160)*t^4*(1/(1+z)-1) := by
    rw [← floor_polynomial_identity t u]
    dsimp only [E, W]
    rw [f₂, hfloor]
    unfold approximant harmonicApprox smoothProxy blockPolynomial
    change ((2*(m : ℝ)+1)*(Real.log A+Real.eulerMascheroniConstant+1/(2*A)-
      1/(12*A^2)+1/(120*A^4))-A^2-A-
      ((2*(m : ℝ)+1)*(Real.log r+Real.eulerMascheroniConstant)-(m : ℝ)+1/3-
        9/(160*(m : ℝ)))+1/6-(P₀ u+P₁ u/A+P₂ u/A^2))*t^2 = _
    rw [hlogr,hm,hAt]
    dsimp only [z]
    have hp' : 1+2*u*t ≠ 0 := hp.ne'
    field_simp
    ring
  have hph : |t^5*floorPolynomial t u| ≤ 12*t^5 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm (12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (floorPolynomial_bound t u ht.le ht₁ hu hu₁) (by positivity)
  have hW₀ : 0 ≤ W := by dsimp [W]; positivity
  have hW : W ≤ 2 := by
    dsimp only [W]
    linarith [pow_le_one₀ ht.le ht₁ (n := 2)]
  have hLog : |W*(Real.log (1+z) - logPlusFour z)| ≤ 128*t^5 := by
    rw [abs_mul, abs_of_nonneg hW₀]
    have h := log_one_add_degree_four z hz hz₁
    change |Real.log (1+z)-logPlusFour z| ≤ 2*z^5 at h
    calc
      _ ≤ 2*(2*z^5) := mul_le_mul hW h (abs_nonneg _) (by norm_num)
      _ ≤ 2*(2*(2*t)^5) := by gcongr
      _ = _ := by ring
  have hInv : |(9/160)*t^4*(1/(1+z)-1)| ≤ t^5 := by
    have hsub : 1/(1+z)-1 = -z/(1+z) := by field_simp; ring
    rw [hsub, abs_mul, abs_div, abs_neg, abs_of_nonneg hz, abs_of_pos hp,
      abs_of_nonneg (by positivity : 0 ≤ (9/160)*t^4)]
    have hratio : z/(1+z) ≤ z := by
      apply (div_le_iff₀ hp).2
      nlinarith [sq_nonneg z]
    calc
      _ ≤ (9/160)*t^4*(2*t) :=
        mul_le_mul_of_nonneg_left (hratio.trans hzt) (by positivity)
      _ = (9/80)*t^5 := by ring
      _ ≤ _ := by
        simpa using (mul_le_mul_of_nonneg_right (by norm_num : (9/80 : ℝ) ≤ 1)
          (pow_nonneg ht.le 5))
  have hscaled : |E| * t^2 ≤ 141*t^5 := by
    rw [← abs_of_pos (pow_pos ht 2), ← abs_mul,he]
    refine (abs_add_le ..).trans ?_
    have h := abs_sub_le (t^5*floorPolynomial t u) 0
      (W*(Real.log (1+z)-logPlusFour z))
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith
  have hE : |E| ≤ 141*t^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    calc
      _ ≤ 141*t^5 := hscaled
      _ = _ := by ring
  have hSmooth : |f₁ m-smoothProxy m| ≤ 176*t^3 := by
    refine (smooth_proxy_bound m hm₀).trans ?_
    have haM : A^2 ≤ (m : ℝ) := by
      rw [hm]
      nlinarith [mul_nonneg (sq_nonneg A) hz]
    calc
      _ ≤ (176 : ℝ) / (A^2)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) haM 2)
      _ = 176*t^4 := by dsimp only [t]; field_simp
      _ ≤ _ := by
        have h : t^4 ≤ t^3 := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) ht₁
        gcongr
  change |gapTerm m-blockPolynomial A u| ≤ 400/A^3
  have hf : gapTerm m-blockPolynomial A u = E-(f₁ m-smoothProxy m) := by
    dsimp only [gapTerm,E]
    ring
  rw [hf, show 400/A^3 = 400*t^3 by dsimp only [t]; field_simp]
  have h := abs_sub_le E 0 (f₁ m-smoothProxy m)
  rw [sub_zero, zero_sub, abs_neg] at h
  linarith [pow_nonneg ht.le 3]

theorem uniform_pointwise_block_bound : ∃ C ≥ (0 : ℝ), PointwiseBlockBound C := by
  let err : ℕ → ℕ → ℝ := fun a j =>
    |gapTerm (a^2+j)-blockPolynomial (a : ℝ) ((j : ℝ)/(2*(a : ℝ)))|
  let S : ℝ := ∑ a ∈ Finset.Icc 1 3, ∑ j ∈ Finset.range (2*a+1), err a j
  have hn a j : 0 ≤ err a j := abs_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun j _ => hn a j))
  refine ⟨400+27*S, by linarith, ?_⟩
  intro a ha j hj
  change err a j ≤ (400+27*S)/(a : ℝ)^3
  by_cases h : 4 ≤ a
  · refine (block_pointwise_large a j h hj).trans ?_
    gcongr
    linarith
  · have ha' : a ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj' : j ∈ Finset.range (2*a+1) := Finset.mem_range.mpr (by omega)
    have hb : err a j ≤ S := by
      apply (Finset.single_le_sum (f := err a) (fun i _ => hn a i) hj').trans
      exact Finset.single_le_sum
        (f := fun k => ∑ i ∈ Finset.range (2*k+1), err k i)
        (fun k _ => Finset.sum_nonneg (fun i _ => hn k i)) ha'
    have hA : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hA₃ : (a : ℝ) ≤ 3 := by exact_mod_cast (show a ≤ 3 by omega)
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ S * 27 := by
        have hp : (a : ℝ)^3 ≤ (3 : ℝ)^3 := pow_le_pow_left₀ hA.le hA₃ 3
        exact mul_le_mul hb (by norm_num at hp ⊢; exact hp) (by positivity) hS
      _ ≤ _ := by linarith

/-- The bounded-error periodic cubic of Question 3, for the exact source sums. -/
theorem cubic_gap :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |F₁star n - F₂star n - cubicApprox n| ≤ B := by
  obtain ⟨C, hC, ht⟩ := uniform_pointwise_block_bound
  exact ⟨9*C+36, cubic_gap_of_block_bound C hC ht⟩

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

theorem gap_sqrt_bound : ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    |G n| ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨B, hB⟩ := cubic_gap
  refine ⟨|B|+5, by linarith [abs_nonneg B], ?_⟩
  intro n hn
  let r := Real.sqrt (n : ℝ)
  let a := floorArgument n
  let t := r-a
  have hr : 1 ≤ r := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have ha₀ : 0 ≤ a := Nat.cast_nonneg _
  have ha : a ≤ r := Nat.floor_le (by linarith)
  have ha' : r < a+1 := Nat.lt_floor_add_one r
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have hB₃ : |B₃ t| ≤ 3 := by
    unfold B₃
    rw [abs_le]
    constructor <;> linarith [pow_le_one₀ ht₀ ht₁ (n := 2),
      pow_le_one₀ ht₀ ht₁ (n := 3), pow_nonneg ht₀ 3, sq_nonneg t]
  have hLog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hLog : Real.log (n : ℝ) ≤ 2*r := by
    have h₁ : Real.log r = Real.log (n : ℝ)/2 := Real.log_sqrt (Nat.cast_nonneg n)
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    linarith
  have hc : |cubicApprox n| ≤ 5*r := by
    change |-(4/3)*a*B₃ t+(107/480)*Real.log (n : ℝ)| ≤ _
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonpos (by norm_num : -(4/3 : ℝ) ≤ 0),
      abs_of_nonneg ha₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 107/480), abs_of_nonneg hLog₀]
    calc
      _ ≤ (4/3)*r*3 + (107/480)*(2*r) := by
        gcongr
        norm_num
      _ ≤ _ := by linarith
  have h := hB n hn
  rw [centered_gap] at h
  have hsum := abs_sub_le (G n) (cubicApprox n) 0
  rw [sub_zero, sub_zero] at hsum
  calc
    _ ≤ B+5*r := hsum.trans (add_le_add h hc)
    _ ≤ |B|+5*r := by linarith [le_abs_self B]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hr (abs_nonneg B)
      nlinarith

/-- The divisor-free gap is negligible at any scale that grows faster than square root. -/
theorem tendsto_gap_over_sqrt_mul (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    Tendsto (fun n : ℕ => G n / (Real.sqrt (n : ℝ) * w n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := gap_sqrt_bound
  have hlim : Tendsto (fun n : ℕ => C * (w n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hw : Tendsto
      (fun n : ℕ => (w n)⁻¹) atTop (𝓝 0))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hw.eventually_ge_atTop (1 : ℝ)] with n hn hw₁
  have hr : 0 < Real.sqrt (n : ℝ) := by
    have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hw₀ : 0 < w n := by linarith
  rw [abs_div, abs_of_pos (mul_pos hr hw₀)]
  calc
    _ ≤ (C * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * w n) :=
      div_le_div_of_nonneg_right (hbound n hn) (by positivity)
    _ = _ := by field_simp

theorem tendsto_gap_over_n :
    Tendsto (fun n : ℕ => G n / (n : ℝ)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  convert tendsto_gap_over_sqrt_mul _ hw using 1
  funext n
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

theorem second_drift_of_first
    (h₁ : Tendsto (fun n : ℕ => F₁ n / (n : ℝ)) atTop (𝓝 (-1/12))) :
    Tendsto (fun n : ℕ => F₂ n / (n : ℝ)) atTop (𝓝 (1/12)) := by
  have h : Tendsto (fun n : ℕ => F₁ n / (n : ℝ) + 1/6 - G n / (n : ℝ))
      atTop (𝓝 (1/12)) := by
    have hbase := (h₁.add (tendsto_const_nhds (x := (1/6 : ℝ)))).sub tendsto_gap_over_n
    norm_num at hbase ⊢
    exact hbase
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [second_from_first]
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp

end MO375739

end

section

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

/-- An antiderivative of the main term of the divisor summatory function. -/
def divisorPrimitive (x : ℝ) : ℝ :=
  x ^ 2 * Real.log x / 2 + (Real.eulerMascheroniConstant - 3 / 4) * x ^ 2

/-- The integral of the full-weight divisor step function up to the integer `n`. -/
def integratedDivisorSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (divisorSum j : ℝ)

def rieszDiscrepancy (n : ℕ) : ℝ :=
  integratedDivisorSum n - divisorPrimitive (n : ℝ)

/-- The sole analytic input for the drift proof. It is the integer first Riesz
mean with the unshifted divisor error, in the normalization giving mean 1/4. -/
def IntegratedDivisorMean : Prop :=
  Tendsto (fun n : ℕ => rieszDiscrepancy n / (n : ℝ)) atTop (𝓝 (1 / 4))

def centeredRiesz (n : ℕ) : ℝ := rieszDiscrepancy n - (n : ℝ) / 4

private def smoothMain (x : ℝ) : ℝ :=
  (x + 1 / 2) * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x +
    Real.eulerMascheroniConstant

private theorem log_one_add_degree_two (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t^2 / 2)| ≤ 2 * t^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t)
    (by rw [abs_neg, abs_of_nonneg ht]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_neg,
    abs_of_nonneg ht, sub_neg_eq_add] at h
  norm_num at h
  have he : -t + t^2/2 + Real.log (1 + t) = Real.log (1 + t) - (t - t^2/2) := by ring
  rw [he] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-t)).2 ?_)
  nlinarith [mul_nonneg (pow_nonneg ht 3) (show 0 ≤ 1-2*t by linarith)]

private theorem primitive_forward_estimate (x : ℝ) (hx₂ : 2 ≤ x) :
    |divisorPrimitive (x+1) - divisorPrimitive x - smoothMain x| ≤
      4/x + 1/(4*x^2) := by
  have hx : 0 < x := by linarith
  let t := 1/x
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : t ≤ 1/2 := (div_le_iff₀ hx).2 (by linarith)
  have hpos : 0 < 1+t := by linarith
  have hmul : x*(1+t) = x+1 := by dsimp only [t]; field_simp
  have hlog : Real.log (x+1) = Real.log x + Real.log (1+t) := by
    rw [← hmul, Real.log_mul hx.ne' hpos.ne']
  let W : ℝ := (x+1)^2 / 2
  have he : divisorPrimitive (x+1) - divisorPrimitive x - smoothMain x =
      W * (Real.log (1+t)-(t-t^2/2)) - 1/(4*x^2) := by
    unfold divisorPrimitive smoothMain
    rw [hlog]
    dsimp only [W,t]
    field_simp
    ring
  have hW : W ≤ 2*x^2 := by
    have hp : (x+1)^2 ≤ (2*x)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    dsimp only [W]
    nlinarith
  have hw : 0 ≤ W := by dsimp only [W]; positivity
  have hTaylor := log_one_add_degree_two t ht.le ht'
  have hb : |W * (Real.log (1+t) - (t-t^2/2))| ≤ 4/x := by
    rw [abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ (2*x^2)*(2*t^3) := mul_le_mul hW hTaylor (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [t]; field_simp; norm_num
  rw [he]
  exact (abs_sub_le _ 0 _).trans (by
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/(4*x^2))]
    linarith)

def smoothResidual (m : ℕ) : ℝ :=
  f₁ m - (divisorPrimitive ((m : ℝ)+1) - divisorPrimitive (m : ℝ)) - 1/3

private theorem smoothResidual_large (m : ℕ) (hm : 2 ≤ m) :
    |smoothResidual m| ≤ 182/(m : ℝ) := by
  let x : ℝ := m
  have hx₂ : 2 ≤ x := by change (2 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  have hx : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hProxy : smoothProxy m = smoothMain x + 1/3 - 9/(160*x) := by
    unfold smoothProxy smoothMain
    change (2*x+1)*(Real.log (Real.sqrt x)+Real.eulerMascheroniConstant)-x+1/3-
      9/(160*x) = _
    rw [Real.log_sqrt hx.le]
    ring
  have h₁ : |f₁ m - smoothProxy m| ≤ 176/x^2 := smooth_proxy_bound m (by omega)
  have h₂ := primitive_forward_estimate x hx₂
  have he : smoothResidual m =
      (f₁ m - smoothProxy m) -
        (divisorPrimitive (x+1) - divisorPrimitive x - smoothMain x) -
        9/(160*x) := by
    change f₁ m - (divisorPrimitive (x+1) - divisorPrimitive x) - 1/3 = _
    rw [hProxy]
    ring
  have hp : x ≤ x^2 := by simpa using pow_le_pow_right₀ hx₁ (show 1 ≤ 2 by decide)
  have hb₁ : (176 : ℝ)/x^2 ≤ 176/x := div_le_div_of_nonneg_left (by norm_num) hx hp
  have hb₂ : (1 : ℝ)/(4*x^2) ≤ 1/(4*x) := by gcongr
  rw [he]
  change |_ - 9/(160*x)| ≤ 182/x
  calc
    _ ≤ (|f₁ m - smoothProxy m| +
        |divisorPrimitive (x+1) - divisorPrimitive x - smoothMain x|) +
        9/(160*x) := by
      refine (abs_sub_le _ 0 _).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 9/(160*x))]
      apply add_le_add_left
      have h := abs_sub_le (f₁ m - smoothProxy m) 0
        (divisorPrimitive (x+1) - divisorPrimitive x - smoothMain x)
      rwa [sub_zero, zero_sub, abs_neg] at h
    _ ≤ 176/x+(4/x+1/(4*x))+9/(160*x) :=
      add_le_add_left (add_le_add (h₁.trans hb₁) (h₂.trans (add_le_add_right hb₂ _))) _
    _ ≤ _ := by
      apply (le_div_iff₀ hx).2
      field_simp
      norm_num

theorem smoothResidual_bound : ∃ C ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
    |smoothResidual m| ≤ C/(m : ℝ) := by
  refine ⟨182+|smoothResidual 1|, by positivity, ?_⟩
  intro m hm
  rcases eq_or_lt_of_le hm with h | h
  · rw [← h]
    norm_num
  · exact (smoothResidual_large m h).trans
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg (smoothResidual 1)]) (Nat.cast_nonneg _))

def smoothResidualSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, smoothResidual (j+1)

theorem smoothResidualSum_log_bound : ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    |smoothResidualSum n| ≤ C*(1 + Real.log (n : ℝ)) := by
  obtain ⟨C,hC,h⟩ := smoothResidual_bound
  refine ⟨C,hC,?_⟩
  intro n _
  unfold smoothResidualSum
  calc
    _ ≤ ∑ j ∈ Finset.range n, |smoothResidual (j+1)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ Finset.range n, C/((j+1 : ℕ) : ℝ) := by
      exact Finset.sum_le_sum (fun j _ => h (j+1) (by omega))
    _ = C*(harmonic n : ℝ) := by
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hC

private theorem integratedDivisorSum_succ (n : ℕ) :
    integratedDivisorSum (n+1) = ∑ j ∈ Finset.range n, (divisorSum (j+1) : ℝ) := by
  unfold integratedDivisorSum
  rw [Finset.sum_range_succ']
  simp [divisorSum]

theorem first_riesz_identity (n : ℕ) :
    F₁ n = rieszDiscrepancy (n+1) - (n : ℝ)/3 +
      divisorPrimitive 1 - smoothResidualSum n := by
  have hs : (∑ j ∈ Finset.range n, f₁ (j+1)) =
      divisorPrimitive ((n : ℝ)+1) - divisorPrimitive 1 +
      (n : ℝ)/3 + smoothResidualSum n := by
    calc
      _ = ∑ j ∈ Finset.range n, (divisorPrimitive (((j+1 : ℕ) : ℝ)+1) -
          divisorPrimitive ((j+1 : ℕ) : ℝ) + 1/3 + smoothResidual (j+1)) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold smoothResidual
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        rw [show (∑ j ∈ Finset.range n, (divisorPrimitive (((j+1 : ℕ) : ℝ)+1) -
            divisorPrimitive ((j+1 : ℕ) : ℝ))) =
            divisorPrimitive ((n : ℝ)+1)-divisorPrimitive 1 by
          simp_rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
          simpa using Finset.sum_range_sub (fun j : ℕ => divisorPrimitive ((j+1 : ℕ) : ℝ)) n]
        simp
        ring
  unfold F₁ runningError rieszDiscrepancy
  rw [Finset.sum_sub_distrib, integratedDivisorSum_succ, hs, Nat.cast_add, Nat.cast_one]
  ring

theorem first_centered_riesz_identity (n : ℕ) :
    F₁star n - centeredRiesz (n+1) =
      divisorPrimitive 1 + 1/4 - smoothResidualSum n := by
  rw [first_shift, first_riesz_identity]
  unfold centeredRiesz
  push_cast
  ring

theorem centered_riesz_sqrt_bound : ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    |F₁star n - centeredRiesz (n+1)| ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C,hC,hSmooth⟩ := smoothResidualSum_log_bound
  let c := divisorPrimitive 1 + (1/4 : ℝ)
  refine ⟨|c|+3*C, by positivity, ?_⟩
  intro n hn
  let r := Real.sqrt (n : ℝ)
  have hr : 1 ≤ r := by
    dsimp only [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hlog : 1 + Real.log (n : ℝ) ≤ 3*r := by
    have hl : Real.log r = Real.log (n : ℝ)/2 := Real.log_sqrt (Nat.cast_nonneg n)
    have hp := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    linarith
  rw [first_centered_riesz_identity]
  change |c - smoothResidualSum n| ≤ (|c| + 3*C)*r
  calc
    _ ≤ |c| + |smoothResidualSum n| := by simpa using abs_sub_le c 0 (smoothResidualSum n)
    _ ≤ |c| + C*(3*r) := add_le_add_right
      ((hSmooth n hn).trans (mul_le_mul_of_nonneg_left hlog hC)) _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg c)]

private theorem transfer_error_over_n :
    Tendsto (fun n : ℕ => (F₁star n - centeredRiesz (n+1)) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := centered_riesz_sqrt_bound
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs :
      Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 h
  rw [abs_div, abs_of_pos h]
  calc
    _ ≤ C * Real.sqrt (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (hbound n hn) h.le
    _ = C * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) :=
      congrArg (fun x : ℝ => C * Real.sqrt (n : ℝ) / x) (Real.mul_self_sqrt h.le).symm
    _ = _ := by field_simp

private theorem succ_ratio :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  push_cast
  field_simp

theorem first_drift_of_integrated_mean (h : IntegratedDivisorMean) :
    Tendsto (fun n : ℕ => F₁ n / (n : ℝ)) atTop (𝓝 (-1/12)) := by
  have hc : Tendsto (fun n : ℕ => centeredRiesz n / (n : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => rieszDiscrepancy n / (n : ℝ) - 1/4)
        atTop (𝓝 0) := by
      simpa using h.sub (tendsto_const_nhds (x := (1/4 : ℝ)))
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold centeredRiesz
    field_simp
  have hcs : Tendsto (fun n : ℕ => centeredRiesz (n+1)/((n+1 : ℕ) : ℝ))
      atTop (𝓝 0) := hc.comp (tendsto_add_atTop_nat 1)
  have hcn : Tendsto (fun n : ℕ => centeredRiesz (n+1)/(n : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (centeredRiesz (n+1)/((n+1 : ℕ) : ℝ)) *
        (((n+1 : ℕ) : ℝ)/(n : ℝ))) atTop (𝓝 0) := by
      simpa using hcs.mul succ_ratio
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp
  have hfstar : Tendsto (fun n : ℕ => F₁star n / (n : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (F₁star n - centeredRiesz (n+1))/(n : ℝ) +
        centeredRiesz (n+1)/(n : ℝ)) atTop (𝓝 0) := by
      simpa using transfer_error_over_n.add hcn
    apply hh.congr
    intro n
    rw [← add_div]
    ring
  have hf : Tendsto (fun n : ℕ => F₁star n / (n : ℝ) - 1/12)
      atTop (𝓝 (-1/12)) := by
    have hh := hfstar.sub (tendsto_const_nhds (x := (1/12 : ℝ)))
    norm_num at hh ⊢
    exact hh
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [first_shift]
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

theorem both_drifts_of_integrated_mean (h : IntegratedDivisorMean) :
    Tendsto (fun n : ℕ => F₁ n / (n : ℝ)) atTop (𝓝 (-1/12)) ∧
    Tendsto (fun n : ℕ => F₂ n / (n : ℝ)) atTop (𝓝 (1/12)) :=
  ⟨first_drift_of_integrated_mean h, second_drift_of_first (first_drift_of_integrated_mean h)⟩

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

def divisorStep (x : ℝ) : ℝ := (divisorSum ⌊x⌋₊ : ℝ)

def divisorMain (x : ℝ) : ℝ :=
  x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x

def divisorError (x : ℝ) : ℝ := divisorStep x - divisorMain x

private theorem divisorStep_on_unit (j : ℕ) :
    EqOn divisorStep (fun _ : ℝ => (divisorSum j : ℝ)) (Ioo (j : ℝ) ((j : ℝ)+1)) := by
  intro x hx
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg j).trans hx.1.le
  have he := (Nat.floor_eq_iff hx₀).2 ⟨hx.1.le, hx.2⟩
  unfold divisorStep
  rw [he]

private theorem divisorStep_integrable_unit (j : ℕ) :
    IntervalIntegrable divisorStep volume (j : ℝ) ((j : ℝ)+1) := by
  apply IntervalIntegrable.congr_uIoo (f := fun _ : ℝ => (divisorSum j : ℝ)) intervalIntegrable_const
  rw [uIoo_of_le (by linarith)]
  exact (divisorStep_on_unit j).symm

private theorem divisorStep_integral_unit (j : ℕ) :
    (∫ x in (j : ℝ)..((j : ℝ)+1), divisorStep x) = (divisorSum j : ℝ) := by
  calc
    _ = ∫ _ in (j : ℝ)..((j : ℝ)+1), (divisorSum j : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) (divisorStep_on_unit j)
    _ = _ := by simp

theorem divisorStep_intervalIntegrable (n : ℕ) :
    IntervalIntegrable divisorStep volume 0 (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.trans (divisorStep_integrable_unit n)

theorem divisorStep_integral_eq (n : ℕ) :
    (∫ x in (0 : ℝ)..(n : ℝ), divisorStep x) = integratedDivisorSum n := by
  induction n with
  | zero => simp [integratedDivisorSum]
  | succ n ih =>
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (divisorStep_intervalIntegrable n) (divisorStep_integrable_unit n)]
    rw [ih, divisorStep_integral_unit]
    exact (Finset.sum_range_succ _ _).symm

private theorem divisorMain_continuous : Continuous divisorMain := by
  unfold divisorMain
  exact Real.continuous_mul_log.add (continuous_const.mul continuous_id)

private theorem divisorPrimitive_continuous : Continuous divisorPrimitive := by
  have h₁ : Continuous (fun x : ℝ => x^2 * Real.log x / 2) := by
    simp_rw [sq, mul_assoc]
    exact (continuous_id.mul Real.continuous_mul_log).div_const 2
  exact h₁.add (continuous_const.mul (continuous_id.pow 2))

private theorem divisorPrimitive_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt divisorPrimitive (divisorMain x) x := by
  have h₁ :=
    ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx)).div_const (2 : ℝ)
  have h₂ :=
    (hasDerivAt_pow 2 x).const_mul (Real.eulerMascheroniConstant - (3 / 4 : ℝ))
  have h := h₁.add h₂
  have hclear : x^2 * x⁻¹ = x := by field_simp
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, hclear] at h
  unfold divisorPrimitive divisorMain
  convert h using 1 <;> try rfl
  ring

private theorem divisorMain_integral_eq (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, divisorMain t) = divisorPrimitive x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    divisorPrimitive_continuous.continuousOn
    (fun t ht => divisorPrimitive_deriv t (ne_of_gt ht.1))
    (divisorMain_continuous.intervalIntegrable _ _)]
  simp [divisorPrimitive]

private theorem divisorError_intervalIntegrable (n : ℕ) :
    IntervalIntegrable divisorError volume 0 (n : ℝ) :=
  (divisorStep_intervalIntegrable n).sub (divisorMain_continuous.intervalIntegrable _ _)

theorem integrated_divisorError_eq_riesz (n : ℕ) :
    (∫ t in (0 : ℝ)..(n : ℝ), divisorError t) = rieszDiscrepancy n := by
  unfold divisorError rieszDiscrepancy
  rw [intervalIntegral.integral_sub (divisorStep_intervalIntegrable n)
    (divisorMain_continuous.intervalIntegrable _ _)]
  rw [divisorStep_integral_eq, divisorMain_integral_eq _ (Nat.cast_nonneg n)]

/-- The left side uses Ivić's subtracted (1/4), and ignores integer-only endpoint
changes because it is an integral. The constant accounts for the lower limit 1. -/
theorem centered_integral_eq_riesz (n : ℕ) :
    (∫ t in (1 : ℝ)..(n : ℝ), (divisorError t - 1/4)) =
      centeredRiesz n - (rieszDiscrepancy 1 - 1/4) := by
  have h₀ : IntervalIntegrable divisorError volume (0 : ℝ) 1 := by
    simpa using divisorError_intervalIntegrable 1
  have hn := h₀.symm.trans (divisorError_intervalIntegrable n)
  have he := intervalIntegral.integral_add_adjacent_intervals h₀ hn
  have h₁ : (∫ t in (0 : ℝ)..1, divisorError t) = rieszDiscrepancy 1 := by
    simpa using integrated_divisorError_eq_riesz 1
  rw [h₁, integrated_divisorError_eq_riesz] at he
  rw [intervalIntegral.integral_sub hn intervalIntegrable_const, intervalIntegral.integral_const]
  unfold centeredRiesz
  rw [smul_eq_mul]
  linarith

theorem first_centered_integral_identity (n : ℕ) :
    F₁star n - (∫ t in (1 : ℝ)..((n+1 : ℕ) : ℝ), (divisorError t - 1/4)) =
      -smoothResidualSum n := by
  rw [centered_integral_eq_riesz]
  have h₁ : rieszDiscrepancy 1 = -divisorPrimitive 1 := by
    simp [rieszDiscrepancy, integratedDivisorSum, divisorSum]
  linarith [first_centered_riesz_identity n]

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

def B₂ (x : ℝ) : ℝ := x^2-x+1/6

def periodicB₂ (x : ℝ) : ℝ := B₂ (Int.fract x)

def weightedBernoulli (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.sqrt n), ((j+1 : ℕ) : ℝ) * periodicB₂ ((n : ℝ)/((j+1 : ℕ) : ℝ))

private def weight (n i j : ℕ) : ℝ := ((n - (i+1)*(j+1) : ℕ) : ℝ)

private def rectangle (n p q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, weight n i j

private theorem step_count (n t : ℕ) :
    (∑ k ∈ Finset.range n, if t ≤ k then (1 : ℝ) else 0) = ((n-t : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : t ≤ n
    · rw [if_pos h, show n+1-t = (n-t)+1 by omega, Nat.cast_succ]
    · rw [if_neg h, show n+1-t = 0 by omega, show n-t = 0 by omega]
      norm_num

private theorem first_indices_count (n q : ℕ) (hq : q ≤ n) :
    (∑ j ∈ Finset.range n, if j < q then (1 : ℝ) else 0) = (q : ℝ) := by
  have h (j : ℕ) : (if j < q then (1 : ℝ) else 0) =
      1 - (if q ≤ j then (1 : ℝ) else 0) := by
    by_cases h : j < q <;> simp [h, not_le.mpr, le_of_not_gt]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, step_count, Nat.cast_sub hq]
  simp

private theorem divisor_row_count (n k i : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range n, if (i+1)*(j+1) ≤ k then (1 : ℝ) else 0) =
      ((k/(i+1) : ℕ) : ℝ) := by
  have h (j : ℕ) : (i+1)*(j+1) ≤ k ↔ j < k/(i+1) := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega : 0 < i+1), Nat.mul_comm]
  simp_rw [h]
  exact first_indices_count n (k/(i+1)) ((Nat.div_le_self ..).trans hk)

private theorem divisorSum_extend (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range n, ((k/(i+1) : ℕ) : ℝ)) = (divisorSum k : ℝ) := by
  unfold divisorSum
  rw [Nat.cast_sum, ← Nat.add_sub_of_le hk, Finset.sum_range_add]
  have h : (∑ i ∈ Finset.range (n-k), ((k/(k+i+1) : ℕ) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [Nat.div_eq_of_lt (by omega)]
    norm_num
  rw [h, add_zero]

theorem integratedDivisorSum_eq_rectangle (n : ℕ) :
    integratedDivisorSum n = rectangle n n n := by
  unfold integratedDivisorSum rectangle
  have h (i j : ℕ) : weight n i j =
      ∑ k ∈ Finset.range n, if (i+1)*(j+1) ≤ k then (1 : ℝ) else 0 :=
    (step_count n _).symm
  simp_rw [h]
  calc
    _ = ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if (i+1)*(j+1) ≤ k then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp_rw [divisor_row_count n k _ (Nat.le_of_lt (Finset.mem_range.mp hk))]
      exact (divisorSum_extend n k (Nat.le_of_lt (Finset.mem_range.mp hk))).symm
    _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if (i+1)*(j+1) ≤ k then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem weight_symmetric (n i j : ℕ) : weight n i j = weight n j i := by
  unfold weight
  rw [Nat.mul_comm (i+1) (j+1)]

private theorem rectangle_hyperbola (n : ℕ) :
    rectangle n n n = 2*rectangle n (Nat.sqrt n) n - rectangle n (Nat.sqrt n) (Nat.sqrt n) := by
  let m := Nat.sqrt n
  let r := n-m
  have hnm : m ≤ n := Nat.sqrt_le_self n
  have hn : m+r = n := by dsimp [r]; omega
  have hzero (i j : ℕ) : weight n (m+i) (m+j) = 0 := by
    have h : (m+1)^2 ≤ (m+i+1)*(m+j+1) := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hh := Nat.lt_succ_sqrt' n
    have hz : n ≤ (m+i+1)*(m+j+1) := le_of_lt (hh.trans_le h)
    unfold weight
    rw [Nat.sub_eq_zero_of_le hz, Nat.cast_zero]
  have hrow (i : ℕ) :
      (∑ j ∈ Finset.range n, weight n (m+i) j) =
        ∑ j ∈ Finset.range m, weight n (m+i) j := by
    conv_lhs => arg 1; rw [← hn]
    rw [Finset.sum_range_add]
    have hz : (∑ j ∈ Finset.range r, weight n (m+i) (m+j)) = 0 :=
      Finset.sum_eq_zero (fun j _ => hzero i j)
    rw [hz, add_zero]
  have hbottom : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range m, weight n (m+i) j) =
      rectangle n m n - rectangle n m m := by
    rw [Finset.sum_comm]
    simp_rw [weight_symmetric n (m + _)]
    unfold rectangle
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs =>
      arg 1
      arg 1
      rw [← hn]
    rw [Finset.sum_range_add]
    ring
  calc
    _ = rectangle n m n + ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range n, weight n (m+i) j := by
      unfold rectangle
      conv_lhs => arg 1; rw [← hn]
      rw [Finset.sum_range_add]
    _ = _ := by simp_rw [hrow]; rw [hbottom]; ring

private theorem sum_positive_indices (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)) = (m : ℝ)*((m : ℝ)+1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem rectangle_square (n m : ℕ) (hm : m^2 ≤ n) :
    rectangle n m m = (n : ℝ)*(m : ℝ)^2 - ((m : ℝ)*((m : ℝ)+1)/2)^2 := by
  unfold rectangle
  have hw (i j : ℕ) (hi : i < m) (hj : j < m) :
      weight n i j = (n : ℝ) - ((i+1 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ) := by
    have hh : (i+1)*(j+1) ≤ n :=
      (Nat.mul_le_mul (by omega : i+1 ≤ m) (by omega : j+1 ≤ m)).trans (by simpa [pow_two] using hm)
    simp [weight, Nat.cast_sub hh, Nat.cast_mul]
  have hrow (i : ℕ) (hi : i ∈ Finset.range m) :
      (∑ j ∈ Finset.range m, weight n i j) =
        (m : ℝ)*(n : ℝ) - ((i+1 : ℕ) : ℝ)*((m : ℝ)*((m : ℝ)+1)/2) := by
    calc
      _ = ∑ j ∈ Finset.range m, ((n : ℝ) - ((i+1 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl (fun j hj => hw i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_positive_indices]
        simp
  calc
    _ = ∑ i ∈ Finset.range m,
        ((m : ℝ)*(n : ℝ) - ((i+1 : ℕ) : ℝ)*((m : ℝ)*((m : ℝ)+1)/2)) :=
      Finset.sum_congr rfl hrow
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · simp
        ring
      · rw [← Finset.sum_mul, sum_positive_indices, pow_two]

private theorem weighted_row_exact (n i : ℕ) :
    (∑ j ∈ Finset.range n, weight n i j) =
      (n : ℝ)*(↑(n/(i+1)) : ℝ) -
        ((i+1 : ℕ) : ℝ)*((↑(n/(i+1)) : ℝ)*((↑(n/(i+1)) : ℝ)+1)/2) := by
  let q := n/(i+1)
  have hq : q ≤ n := Nat.div_le_self ..
  have hn : q+(n-q) = n := Nat.add_sub_of_le hq
  conv_lhs => arg 1; rw [← hn]
  rw [Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range (n-q), weight n i (q+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : n < (i+1)*(q+j+1) := by
      have hh : q+j+1 > n/(i+1) := by omega
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).mp hh
    simp [weight, Nat.sub_eq_zero_of_le h.le]
  rw [hz, add_zero]
  have hrow : (∑ j ∈ Finset.range q, weight n i j) =
      ∑ j ∈ Finset.range q, ((n : ℝ)-((i+1 : ℕ) : ℝ)*((j+1 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hh : (j+1) ≤ n/(i+1) := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < i+1), Nat.mul_comm] at hh
    simp [weight, Nat.cast_sub hh, Nat.cast_mul]
  rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_positive_indices]
  simp [q]
  ring

private theorem natFloor_quotient (n d : ℕ) :
    ⌊(n : ℝ)/(d : ℝ)⌋₊ = n/d := by
  rw [Nat.floor_div_natCast, Nat.floor_natCast]

theorem weighted_row_bernoulli (n i : ℕ) :
    (∑ j ∈ Finset.range n, weight n i j) =
      (n : ℝ)^2/(2*((i+1 : ℕ) : ℝ)) - (n : ℝ)/2 +
      ((i+1 : ℕ) : ℝ)/12 -
      ((i+1 : ℕ) : ℝ)*periodicB₂ ((n : ℝ)/((i+1 : ℕ) : ℝ))/2 := by
  have hd : 0 < (((i+1 : ℕ) : ℝ)) := by positivity
  have hnon : 0 ≤ (n : ℝ)/((i+1 : ℕ) : ℝ) := by positivity
  rw [weighted_row_exact]
  unfold periodicB₂ Int.fract B₂
  rw [← Int.natCast_floor_eq_floor hnon, natFloor_quotient, Int.cast_natCast]
  field_simp
  ring

theorem integratedDivisorSum_weightedBernoulli (n : ℕ) :
    let m := Nat.sqrt n
    integratedDivisorSum n =
      (n : ℝ)^2 * (harmonic m : ℝ) - (n : ℝ)*(m : ℝ) -
      (n : ℝ)*(m : ℝ)^2 + ((m : ℝ)*((m : ℝ)+1)/2)^2 +
      (m : ℝ)*((m : ℝ)+1)/12 - weightedBernoulli n := by
  dsimp only
  let m := Nat.sqrt n
  rw [integratedDivisorSum_eq_rectangle, rectangle_hyperbola, rectangle_square n m (Nat.sqrt_le' n)]
  have hr : rectangle n m n =
      (n : ℝ)^2/2 * (harmonic m : ℝ) - (m : ℝ)*(n : ℝ)/2 +
        (m : ℝ)*((m : ℝ)+1)/24 - weightedBernoulli n/2 := by
    unfold rectangle
    simp_rw [weighted_row_bernoulli]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hh : (∑ j ∈ Finset.range m, (n : ℝ)^2/(2*((j+1 : ℕ) : ℝ))) =
        (n : ℝ)^2/2 * (harmonic m : ℝ) := by
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    have hh12 : (∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)/12) =
        (m : ℝ)*((m : ℝ)+1)/24 := by
      rw [← Finset.sum_div, sum_positive_indices]
      ring
    have hh2 : (∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ) *
        periodicB₂ ((n : ℝ)/((j+1 : ℕ) : ℝ))/2) = weightedBernoulli n/2 := by
      rw [← Finset.sum_div]
      rfl
    rw [hh, hh12, hh2]
    simp
    ring
  change 2*rectangle n m n - _ = _
  rw [hr]
  ring

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

noncomputable section

def harmonicRemainder (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant -
    1/(2*(n : ℝ)) + 1/(12*(n : ℝ)^2)

private theorem log_one_add_three (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    |Real.log (1+t)-(t-t^2/2+t^3/3)| ≤ 2*t^4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t)
    (by rw [abs_neg, abs_of_nonneg ht]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_neg,
    abs_of_nonneg ht, sub_neg_eq_add] at h
  norm_num at h
  have he : -t+t^2/2+(-t)^3/3+Real.log (1+t) =
      Real.log (1+t)-(t-t^2/2+t^3/3) := by ring
  rw [he] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-t)).2 ?_)
  nlinarith [mul_nonneg (pow_nonneg ht 4) (show 0 ≤ 1-2*t by linarith)]

theorem harmonicRemainder_step (n : ℕ) (hn : 2 ≤ n) :
    |harmonicRemainder n-harmonicRemainder (n+1)| ≤ 3/(n : ℝ)^4 := by
  let x : ℝ := n
  have hx₂ : 2 ≤ x := by change (2 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hx : 0 < x := by linarith
  let t := 1/x
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : t ≤ 1/2 := (div_le_iff₀ hx).2 (by linarith)
  have hpos : 0 < 1+t := by linarith
  have hmul : x*(1+t) = x+1 := by dsimp only [t]; field_simp
  have hlog : Real.log (x+1) = Real.log x+Real.log (1+t) := by
    rw [← hmul, Real.log_mul hx.ne' hpos.ne']
  have he : harmonicRemainder n-harmonicRemainder (n+1) =
      (Real.log (1+t)-(t-t^2/2+t^3/3)) + t^4*(4*t+3)/12/(1+t)^2 := by
    unfold harmonicRemainder
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    change ((harmonic n : ℝ) - Real.log x - Real.eulerMascheroniConstant - 1/(2*x) + 1/(12*x^2)) -
      ((harmonic n : ℝ) + (x+1)⁻¹ - Real.log (x+1) - Real.eulerMascheroniConstant -
        1/(2*(x+1)) + 1/(12*(x+1)^2)) = _
    rw [hlog]
    dsimp only [t]
    field_simp
    ring
  have hP : 0 ≤ (4*t+3)/12 := by positivity
  have hr : 0 ≤ t^4*(4*t+3)/12/(1+t)^2 := by positivity
  have hr' : t^4*(4*t+3)/12/(1+t)^2 ≤ t^4 := by
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith [sq_nonneg t]
  rw [he]
  calc
    _ ≤ |Real.log (1+t)-(t-t^2/2+t^3/3)| + |t^4*(4*t+3)/12/(1+t)^2| := abs_add_le ..
    _ ≤ 2*t^4+t^4 := by
      rw [abs_of_nonneg hr]
      exact add_le_add (log_one_add_three t ht.le ht') hr'
    _ = _ := by dsimp only [t,x]; field_simp; ring

private theorem reciprocal_four_vs_difference (x : ℝ) (hx₁ : 1 ≤ x) :
    1/(2*x^4) ≤ 1/x^3 - 1/(x+1)^3 := by
  have hx : 0 < x := by linarith
  calc
    _ ≤ 1/(x^3*(x+1)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h := mul_le_mul_of_nonneg_left (show x+1 ≤ 2*x by linarith) (pow_nonneg hx.le 3)
      nlinarith
    _ = 1/x^3-1/(x^2*(x+1)) := by field_simp; ring
    _ ≤ _ := by
      apply sub_le_sub_left
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx.le (show x ≤ x+1 by linarith) 2) (show 0 ≤ x+1 by positivity)
      simpa only [pow_succ] using h

theorem harmonicRemainder_tendsto_zero :
    Tendsto harmonicRemainder atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => 1/(2*(n : ℝ))) atTop (𝓝 0) := by
    have h := hinv.const_mul (2 : ℝ)⁻¹
    simpa [one_div, mul_comm] using h
  have h₂ : Tendsto (fun n : ℕ => 1/(12*(n : ℝ)^2)) atTop (𝓝 0) := by
    have h := (hinv.pow 2).const_mul (12 : ℝ)⁻¹
    simpa [one_div, inv_pow, mul_comm] using h
  have h := ((Real.tendsto_harmonic_sub_log.sub
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant))).sub h₁).add h₂
  unfold harmonicRemainder
  simpa only [sub_self, sub_zero, add_zero] using h

theorem harmonicRemainder_bound (n : ℕ) (hn : 2 ≤ n) :
    |harmonicRemainder n| ≤ 6/(n : ℝ)^3 := by
  have hstep (k : ℕ) :
      |harmonicRemainder n-harmonicRemainder (n+k)| ≤
        6*((1/(n : ℝ)^3)-(1/((n+k : ℕ) : ℝ)^3)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnk : 2 ≤ n+k := by omega
      have hx : (1 : ℝ) ≤ ((n+k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+k by omega)
      have hs := reciprocal_four_vs_difference ((n+k : ℕ) : ℝ) hx
      have he := harmonicRemainder_step (n+k) hnk
      have hbound : (3 : ℝ)/((n+k : ℕ) : ℝ)^4 ≤
          6*(1/((n+k : ℕ) : ℝ)^3 - 1/(((n+k : ℕ)+1 : ℕ) : ℝ)^3) := by
        rw [Nat.cast_succ]
        have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 6)
        rw [show 6*(1/(2*((n+k : ℕ) : ℝ)^4)) =
          3/((n+k : ℕ) : ℝ)^4 by ring] at h
        exact h
      have htri := abs_sub_le (harmonicRemainder n) (harmonicRemainder (n+k))
        (harmonicRemainder ((n+k)+1))
      change |harmonicRemainder n - harmonicRemainder ((n+k)+1)| ≤
        6*(1/(n : ℝ)^3 - 1/(((n+k : ℕ)+1 : ℕ) : ℝ)^3)
      exact htri.trans (by linarith [he.trans hbound])
  have hshift : Tendsto (fun k : ℕ => harmonicRemainder (n+k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.add_comm] using harmonicRemainder_tendsto_zero.comp (tendsto_add_atTop_nat n)
  have hlim : Tendsto (fun k : ℕ => |harmonicRemainder n-harmonicRemainder (n+k)|)
      atTop (𝓝 |harmonicRemainder n|) := by
    simpa using (tendsto_const_nhds.sub hshift).abs
  apply le_of_tendsto hlim
  filter_upwards with k
  exact (hstep k).trans (by
    have h : 0 ≤ (1 : ℝ)/((n+k : ℕ) : ℝ)^3 := by positivity
    calc
      _ ≤ 6*(1/(n : ℝ)^3) := mul_le_mul_of_nonneg_left (sub_le_self _ h) (by norm_num)
      _ = _ := by ring)

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

noncomputable section

private theorem log_one_add_two_weighted (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    |Real.log (1+z)-(z-z^2/2)| ≤ 2*z^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -z)
    (by rw [abs_neg, abs_of_nonneg hz]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_neg,
    abs_of_nonneg hz, sub_neg_eq_add] at h
  norm_num at h
  have he : -z+z^2/2+Real.log (1+z) = Real.log (1+z)-(z-z^2/2) := by ring
  rw [he] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-z)).2 ?_)
  nlinarith [mul_nonneg (pow_nonneg hz 3) (show 0 ≤ 1-2*z by linarith)]

private def detPolynomial (t u : ℝ) : ℝ :=
  t^3*(u^6/2-u^4/12) + t^2*(u^5+u^4/2-u^3/3) +
    t*(-u^4/4+2*u^3-3*u^2/4) + (-u^3+2*u^2-5*u/6+1/12)

private theorem detPolynomial_identity (t u : ℝ) :
    let p := 1+u*t
    let P := u*t-(u*t)^2/2
    (p^2*(-P+t/2-t^2/12+3/4)-t-1-t^2/4)*p^2
      +(1+t)^2/4+(1+t)*t^2/12 = t^3*detPolynomial t u := by
  dsimp [detPolynomial]
  ring

private theorem detPolynomial_bound (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : |detPolynomial t u| ≤ 12 := by
  have H (k : ℕ) : 0 ≤ u^k ∧ u^k ≤ 1 := ⟨pow_nonneg hu k,pow_le_one₀ hu hu'⟩
  let a := u^6/2-u^4/12
  let b := u^5+u^4/2-u^3/3
  let c := -u^4/4+2*u^3-3*u^2/4
  let d := -u^3+2*u^2-5*u/6+1/12
  have ha : |a| ≤ 1 := by
    dsimp only [a]
    rw [abs_le]
    constructor <;> linarith [(H 6).1,(H 6).2,(H 4).1,(H 4).2]
  have hb : |b| ≤ 2 := by
    dsimp only [b]
    rw [abs_le]
    constructor <;> linarith [(H 5).1,(H 5).2,(H 4).1,(H 4).2,(H 3).1,(H 3).2]
  have hc : |c| ≤ 3 := by
    dsimp only [c]
    rw [abs_le]
    constructor <;> linarith [(H 4).1,(H 4).2,(H 3).1,(H 3).2,(H 2).1,(H 2).2]
  have hd : |d| ≤ 4 := by
    dsimp only [d]
    rw [abs_le]
    constructor <;> linarith [(H 3).1,(H 3).2,(H 2).1,(H 2).2]
  have hw (k : ℕ) (z : ℝ) : |t^k*z| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht')
  change |t^3*a+t^2*b+t*c+d| ≤ 12
  have htc : |t*c| ≤ |c| := by simpa using hw 1 c
  linarith [abs_add_le (t^3*a+t^2*b+t*c) d, abs_add_le (t^3*a+t^2*b) (t*c),
    abs_add_le (t^3*a) (t^2*b), hw 3 a, hw 2 b, htc]

/-- The only remaining error on the scale of the first Riesz mean is the
weighted periodic Bernoulli sum. This estimate requires no cancellation. -/
theorem weighted_riesz_remainder (n : ℕ) (hn : 4 ≤ n) :
    |(rieszDiscrepancy n + weightedBernoulli n)/(n : ℝ)-1/4| ≤
      60/(Nat.sqrt n : ℝ) := by
  let m := Nat.sqrt n
  let a : ℝ := m
  let r := Real.sqrt (n : ℝ)
  have hm : 2 ≤ m := Nat.le_sqrt'.2 (by simpa using hn)
  have ha₂ : 2 ≤ a := by change (2 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  have ha : 0 < a := by linarith
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr₀ : 0 < r := Real.sqrt_pos.2 hnR
  have hr₂ : r^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have har : a ≤ r := by
    apply Real.le_sqrt_of_sq_le
    change (m : ℝ)^2 ≤ (n : ℝ)
    exact_mod_cast Nat.sqrt_le' n
  have hra : r < a+1 := by
    have h : (n : ℝ) < ((a+1)^2) := by
      change (n : ℝ) < ((m : ℝ)+1)^2
      exact_mod_cast Nat.lt_succ_sqrt' n
    have hh := Real.sqrt_lt_sqrt hnR.le h
    rwa [Real.sqrt_sq (by linarith : 0 ≤ a+1)] at hh
  let u := r-a
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hu' : u ≤ 1 := by dsimp only [u]; linarith
  let t := 1/a
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : t ≤ 1/2 := (div_le_iff₀ ha).2 (by linarith)
  have ht₁ : t ≤ 1 := by linarith
  let z := u*t
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hzt : z ≤ t := mul_le_of_le_one_left ht.le hu'
  have hz' : z ≤ 1/2 := hzt.trans ht'
  let p := 1+z
  have hp₁ : 1 ≤ p := by dsimp only [p]; linarith
  have hp : 0 < p := by linarith
  have hp₄ : p^4 ≤ 6 := by
    have hp' : p ≤ 3/2 := by dsimp only [p]; linarith
    exact (pow_le_pow_left₀ hp.le hp' 4).trans (by norm_num)
  let P := z-z^2/2
  let e := harmonicRemainder m
  let v := (rieszDiscrepancy n+weightedBernoulli n)/(n : ℝ)-1/4
  have hrt : r = a*p := by
    dsimp only [p,z,u,t]
    field_simp
    ring
  have hn₂ : (n : ℝ) = a^2*p^2 := by rw [← hr₂, hrt, mul_pow]
  have hlog : Real.log (n : ℝ) = 2*(Real.log a+Real.log p) := by
    have hl : Real.log r = Real.log (n : ℝ)/2 := Real.log_sqrt hnR.le
    rw [hrt, Real.log_mul ha.ne' hp.ne'] at hl
    linarith
  have hH : (harmonic m : ℝ) = Real.log a + Real.eulerMascheroniConstant +
      t/2-t^2/12+e := by
    dsimp only [e, harmonicRemainder,t]
    change _ = Real.log a + Real.eulerMascheroniConstant + _ - _ +
      ((harmonic m : ℝ)-Real.log a-Real.eulerMascheroniConstant-1/(2*a)+1/(12*a^2))
    field_simp
    ring
  have ha' : a = 1/t := by dsimp only [t]; field_simp
  have hev : v*(t^2*p^2) = t^3*detPolynomial t u-p^4*(Real.log p-P)+p^4*e := by
    dsimp only [v, rieszDiscrepancy, divisorPrimitive]
    rw [integratedDivisorSum_weightedBernoulli n]
    change (((n : ℝ)^2*(harmonic m : ℝ)-(n : ℝ)*a-(n : ℝ)*a^2+
      (a*(a+1)/2)^2 + a*(a+1)/12-weightedBernoulli n-
      ((n : ℝ)^2*Real.log (n : ℝ)/2+
        (Real.eulerMascheroniConstant-3/4)*(n : ℝ)^2)+weightedBernoulli n)/(n : ℝ)-1/4)*
        (t^2*p^2) = _
    rw [hH,hlog,hn₂,ha',← detPolynomial_identity t u]
    dsimp only [p,P,z]
    have hp' : 0 < 1+u*t := hp
    field_simp
    ring
  have hd : |t^3*detPolynomial t u| ≤ 12*t^3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm (12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (detPolynomial_bound t u ht.le ht₁ hu hu') (by positivity)
  have hlogerr : |p^4*(Real.log p-P)| ≤ 12*t^3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
    have hh : |Real.log p-P| ≤ 2*t^3 := (log_one_add_two_weighted z hz hz').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzt 3) (by norm_num))
    calc
      _ ≤ 6*(2*t^3) := mul_le_mul hp₄ hh (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have heErr : |p^4*e| ≤ 36*t^3 := by
    have he : |e| ≤ 6*t^3 := by
      have h := harmonicRemainder_bound m hm
      change |e| ≤ 6/a^3 at h
      rw [show 6/a^3 = 6*t^3 by dsimp only [t]; field_simp] at h
      exact h
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
    calc
      _ ≤ 6*(6*t^3) := mul_le_mul hp₄ he (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hscaled : |v| * (t^2*p^2) ≤ 60*t^3 := by
    rw [← abs_of_pos (show 0 < t^2*p^2 by positivity), ← abs_mul, hev]
    have htri := abs_sub_le (t^3*detPolynomial t u) 0 (p^4*(Real.log p-P))
    rw [sub_zero, zero_sub, abs_neg] at htri
    linarith [abs_add_le (t^3*detPolynomial t u-p^4*(Real.log p-P)) (p^4*e)]
  have hu' : |v| ≤ 60*t := by
    apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    calc
      _ ≤ |v| * (t^2*p^2) := by
        have hpp : 1 ≤ p^2 := one_le_pow₀ hp₁
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg ht.le 2) hpp)
          (abs_nonneg _)
      _ ≤ 60*t^3 := hscaled
      _ = _ := by ring
  change |v| ≤ 60/a
  simpa only [t,mul_one_div] using hu'

def WeightedBernoulliMeanZero : Prop :=
  Tendsto (fun n : ℕ => weightedBernoulli n/(n : ℝ)) atTop (𝓝 0)

theorem integrated_mean_of_weightedBernoulli_mean_zero (hW : WeightedBernoulliMeanZero) :
    IntegratedDivisorMean := by
  have hn : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (j^2)).mono (fun _ hj => Nat.le_sqrt'.2 hj)
  have hj : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hmaj : Tendsto (fun n : ℕ => 60/(Nat.sqrt n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hj).const_mul (60 : ℝ)
  have hb : Tendsto (fun n : ℕ =>
      (rieszDiscrepancy n+weightedBernoulli n)/(n : ℝ)-1/4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hmaj
    exact (eventually_ge_atTop (4 : ℕ)).mono (fun n hn => weighted_riesz_remainder n hn)
  have hc := (hb.sub hW).add (tendsto_const_nhds (x := (1/4 : ℝ)))
  have hq : (0 : ℝ)-0+1/4 = 1/4 := by ring
  rw [hq] at hc
  unfold IntegratedDivisorMean
  apply hc.congr
  intro n
  rw [add_div]
  ring

theorem both_drifts_of_weightedBernoulli_mean_zero (hW : WeightedBernoulliMeanZero) :
    Tendsto (fun n : ℕ => F₁ n/(n : ℝ)) atTop (𝓝 (-1/12)) ∧
      Tendsto (fun n : ℕ => F₂ n/(n : ℝ)) atTop (𝓝 (1/12)) :=
  both_drifts_of_integrated_mean (integrated_mean_of_weightedBernoulli_mean_zero hW)

end

end MO375739

end

section

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

private theorem bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = B₂ x := by
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_monomial, bernoulli_two, B₂]
  ring

theorem periodicB₂_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => 1/(k : ℝ)^2 * Real.cos (2*Real.pi*k*x))
      (Real.pi^2*periodicB₂ x) := by
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) hx
  have hcos (k : ℕ) : Real.cos (2*Real.pi*k*Int.fract x) =
      Real.cos (2*Real.pi*k*x) := by
    have he : 2*Real.pi*k*x = 2*Real.pi*k*Int.fract x +
        (((k : ℤ)*⌊x⌋ : ℤ) : ℝ)*(2*Real.pi) := by
      push_cast
      calc
        _ = 2*Real.pi*k*(Int.fract x+(⌊x⌋ : ℝ)) := by rw [Int.fract_add_floor]
        _ = _ := by ring
    rw [he, Real.cos_add_int_mul_two_pi]
  have he : (-1 : ℝ)^(1+1) * (2*Real.pi)^(2*1)/2/(Nat.factorial (2*1) : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2*1))).eval (Int.fract x) =
      Real.pi^2*periodicB₂ x := by
    have hc : (-1 : ℝ)^(1+1) * (2*Real.pi)^(2*1)/2/(Nat.factorial (2*1) : ℝ) =
        Real.pi^2 := by norm_num [Nat.factorial]; ring
    rw [hc, show (2*1 : ℕ) = 2 by decide, bernoulli_two_eval]
    rfl
  rw [he] at h
  simpa only [mul_one, hcos] using h

def weightedCosineMode (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.sqrt n), ((j+1 : ℕ) : ℝ)/(n : ℝ) *
    Real.cos (2*Real.pi*k*((n : ℝ)/((j+1 : ℕ) : ℝ)))

theorem weightedCosineMode_bound (k n : ℕ) : |weightedCosineMode k n| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    norm_num [weightedCosineMode, Nat.sqrt_zero]
  have hp : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  let m := Nat.sqrt n
  unfold weightedCosineMode
  calc
    _ ≤ ∑ j ∈ Finset.range m, |((j+1 : ℕ) : ℝ)/(n : ℝ) *
        Real.cos (2*Real.pi*k*((n : ℝ)/((j+1 : ℕ) : ℝ)))| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)/(n : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((j+1 : ℕ) : ℝ)/(n : ℝ))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ ≤ ∑ _j ∈ Finset.range m, (m : ℝ)/(n : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_right _ hp.le
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hp).2
      have h : (m : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
      simpa [pow_two] using h

theorem weightedBernoulli_fourier (n : ℕ) :
    HasSum (fun k : ℕ => 1/(k : ℝ)^2 * weightedCosineMode k n)
      (Real.pi^2*(weightedBernoulli n/(n : ℝ))) := by
  let m := Nat.sqrt n
  have hs (j : ℕ) (_ : j ∈ Finset.range m) :
      HasSum (fun k : ℕ => (((j+1 : ℕ) : ℝ)/(n : ℝ)) *
        (1/(k : ℝ)^2*Real.cos (2*Real.pi*k*((n : ℝ)/((j+1 : ℕ) : ℝ)))))
        ((((j+1 : ℕ) : ℝ)/(n : ℝ))*(Real.pi^2*periodicB₂ ((n : ℝ)/((j+1 : ℕ) : ℝ)))) :=
    (periodicB₂_hasSum _).mul_left _
  have hh := hasSum_sum hs
  convert hh using 1
  · funext k
    unfold weightedCosineMode
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold weightedBernoulli
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- A fixed-frequency cancellation criterion. Frequency zero has coefficient
zero, so the hypotheses concern only positive frequencies. -/
def WeightedCosineModesMeanZero : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (weightedCosineMode k) atTop (𝓝 0)

theorem weightedBernoulli_mean_zero_of_modes (h : WeightedCosineModesMeanZero) :
    WeightedBernoulliMeanZero := by
  have hs : Summable (fun k : ℕ => 1/(k : ℝ)^2) := by
    simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hp (k : ℕ) :
      Tendsto (fun n => 1/(k : ℝ)^2*weightedCosineMode k n) atTop (𝓝 (0 : ℝ)) := by
    by_cases hk : k = 0
    · subst k
      simpa only [Nat.cast_zero, zero_pow (show 2 ≠ 0 by decide), div_zero, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa only [mul_zero] using (h k (Nat.pos_of_ne_zero hk)).const_mul (1/(k : ℝ)^2)
  have hb : ∀ᶠ n in atTop, ∀ k : ℕ,
      ‖1/(k : ℝ)^2*weightedCosineMode k n‖ ≤ 1/(k : ℝ)^2 := by
    filter_upwards with n k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(k : ℝ)^2)]
    exact mul_le_of_le_one_right (by positivity) (weightedCosineMode_bound k n)
  have hh := tendsto_tsum_of_dominated_convergence hs hp hb
  change Tendsto (fun n => ∑' k : ℕ, 1/(k : ℝ)^2*weightedCosineMode k n)
      atTop (𝓝 (∑' _k : ℕ, (0 : ℝ))) at hh
  simp_rw [(weightedBernoulli_fourier _).tsum_eq, tsum_zero] at hh
  have he : Tendsto (fun n => (Real.pi^2)⁻¹*(Real.pi^2*(weightedBernoulli n/(n : ℝ))))
      atTop (𝓝 0) := by simpa only [mul_zero] using hh.const_mul (Real.pi^2)⁻¹
  unfold WeightedBernoulliMeanZero
  apply he.congr
  intro n
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : Real.pi^2 ≠ 0), one_mul]

theorem both_drifts_of_weighted_cosine_modes (h : WeightedCosineModesMeanZero) :
    Tendsto (fun n : ℕ => F₁ n/(n : ℝ)) atTop (𝓝 (-1/12)) ∧
      Tendsto (fun n : ℕ => F₂ n/(n : ℝ)) atTop (𝓝 (1/12)) :=
  both_drifts_of_weightedBernoulli_mean_zero (weightedBernoulli_mean_zero_of_modes h)

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

theorem unit_geometric_block_bound (z : ℂ) (L : ℕ) (η : ℝ)
    (hz : ‖z‖ = 1) (hη : 0 < η) (hsep : η ≤ ‖z-1‖) :
    ‖∑ j ∈ Finset.range L, z^j‖ ≤ 2/η := by
  apply (le_div_iff₀ hη).2
  calc
    _ ≤ ‖∑ j ∈ Finset.range L, z^j‖ * ‖z-1‖ :=
      mul_le_mul_of_nonneg_left hsep (norm_nonneg _)
    _ = ‖z^L-1‖ := by rw [← norm_mul, geom_sum_mul]
    _ ≤ ‖z^L‖ + ‖(1 : ℂ)‖ := norm_sub_le ..
    _ = _ := by simp [norm_pow,hz]; norm_num

private noncomputable def complexPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

private theorem phase_progression (x y : ℝ) (j : ℕ) :
    complexPhase (x+(j : ℝ)*y) = complexPhase x * (complexPhase y)^j := by
  unfold complexPhase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cosine_progression_block_bound (x y : ℝ) (L : ℕ) (η : ℝ)
    (hη : 0 < η) (hsep : η ≤ ‖Complex.exp ((y : ℂ)*Complex.I)-1‖) :
    |∑ j ∈ Finset.range L, Real.cos (x+(j : ℝ)*y)| ≤ 2/η := by
  have hre : (∑ j ∈ Finset.range L, complexPhase (x+(j : ℝ)*y)).re =
      ∑ j ∈ Finset.range L, Real.cos (x+(j : ℝ)*y) := by
    simp only [Complex.re_sum, complexPhase, Complex.exp_ofReal_mul_I_re]
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp_rw [phase_progression]
  rw [← Finset.mul_sum, norm_mul]
  have hx : ‖complexPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hy : ‖complexPhase y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hx, one_mul]
  exact unit_geometric_block_bound _ _ _ hy hη hsep

theorem reciprocal_linearization_bound (K a j : ℝ) (hK : 0 ≤ K) (ha : 0 < a) (hj : 0 ≤ j) :
    |K/(a+j)-(K/a+j*(-K/a^2))| ≤ K*j^2/a^3 := by
  have hden : 0 < a+j := by linarith
  rw [show K/(a+j)-(K/a+j*(-K/a^2)) = K*j^2/(a^2*(a+j)) by field_simp; ring]
  rw [abs_of_nonneg (by positivity : 0 ≤ K*j^2/(a^2*(a+j)))]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj) (by positivity)

/-- A finite good block bound for the unweighted cosine sum. To specialize
to the reciprocal divisor phase, take (K=2pi hN). -/
theorem reciprocal_cosine_block_bound (K a : ℝ) (L : ℕ) (η : ℝ)
    (hK : 0 ≤ K) (ha : 0 < a) (hη : 0 < η)
    (hsep : η ≤ ‖Complex.exp (((-K/a^2 : ℝ) : ℂ)*Complex.I)-1‖) :
    |∑ j ∈ Finset.range L, Real.cos (K/(a+(j : ℝ)))| ≤
      2/η + K*(L : ℝ)^3/a^3 := by
  let C : ℕ → ℝ := fun j => Real.cos (K/(a+(j : ℝ)))
  let P : ℕ → ℝ := fun j => Real.cos (K/a+(j : ℝ)*(-K/a^2))
  have hP : |∑ j ∈ Finset.range L, P j| ≤ 2/η :=
    cosine_progression_block_bound _ _ _ _ hη hsep
  have hdiff : |(∑ j ∈ Finset.range L, C j) - ∑ j ∈ Finset.range L, P j| ≤
      K*(L : ℝ)^3/a^3 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range L, |C j-P j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.range L, K*(L : ℝ)^2/a^3 := by
        apply Finset.sum_le_sum
        intro j hj
        have hh : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact ((Real.abs_cos_sub_cos_le ..).trans
          (reciprocal_linearization_bound K a (j : ℝ) hK ha (Nat.cast_nonneg _))).trans (by gcongr)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  change |∑ j ∈ Finset.range L, C j| ≤ _
  have ht := abs_sub_le (∑ j ∈ Finset.range L, C j) (∑ j ∈ Finset.range L, P j) 0
  rw [sub_zero, sub_zero] at ht
  linarith

/-- A centered representative modulo the integers gives the geometric
denominator bound used on a nonresonant block. -/
theorem geometric_denominator_of_integer_distance (x ρ : ℝ) (k : ℤ)
    (hnear : |x-(k : ℝ)| ≤ 1/2) (hsep : ρ ≤ |x-(k : ℝ)|) :
    4*ρ ≤ ‖Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)-1‖ := by
  let s := x-(k : ℝ)
  have harg : Complex.I*((2*Real.pi*x : ℝ) : ℂ) =
      Complex.I*((2*Real.pi*s : ℝ) : ℂ)+(k : ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    dsimp only [s]
    push_cast
    ring
  rw [mul_comm _ Complex.I, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [show 2*Real.pi*s/2 = Real.pi*s by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |Real.pi*s| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hnear Real.pi_pos.le
      _ = _ := by ring
  have hsin := Real.mul_abs_le_abs_sin hs
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2/Real.pi*(Real.pi*|s|) = 2*|s| by field_simp] at hsin
  change ρ ≤ |s| at hsep
  linarith

/-- Any one near-integer slope band has the claimed span bound. This
uses a difference of reciprocals in place of a mean-value theorem. -/
theorem reciprocal_resonant_band_span (h M a b ρ k : ℝ)
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ M)
    (h₁ : |-(h*M^2/a^2)-k| ≤ ρ) (h₂ : |-(h*M^2/b^2)-k| ≤ ρ) :
    b-a ≤ ρ*M/h := by
  have hb₀ : 0 < b := ha.trans_le hab
  have hM : 0 < M := hb₀.trans_le hb
  have haM : a ≤ M := hab.trans hb
  have hlow : (2*h/M)*(b-a) ≤ h*M^2/a^2-h*M^2/b^2 := by
    have hₐ : h/M ≤ h*M^2/(a*b^2) := by
      calc
        _ = h*M^2/M^3 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          calc
            a*b^2 ≤ M*M^2 :=
              mul_le_mul haM (pow_le_pow_left₀ hb₀.le hb 2) (by positivity) hM.le
            _ = M^3 := by ring)
    have hᵦ : h/M ≤ h*M^2/(a^2*b) := by
      calc
        _ = h*M^2/M^3 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          simpa only [pow_succ] using
            mul_le_mul (pow_le_pow_left₀ ha.le haM 2) hb hb₀.le (by positivity))
    calc
      _ = (h/M+h/M)*(b-a) := by ring
      _ ≤ (h*M^2/(a*b^2)+h*M^2/(a^2*b))*(b-a) :=
        mul_le_mul_of_nonneg_right (add_le_add hₐ hᵦ) (sub_nonneg.mpr hab)
      _ = _ := by field_simp; ring
  have hdiff : h*M^2/a^2-h*M^2/b^2 ≤ 2*ρ := by
    linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  have h' : 2*h*(b-a)/M ≤ 2*ρ := by
    calc
      _ = (2*h/M)*(b-a) := by ring
      _ ≤ _ := hlow.trans hdiff
  have hscaled := (div_le_iff₀ hM).mp h'
  exact (le_div_iff₀ hh).2 (by nlinarith)

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

/-- The integral index used for the closest-integer test. -/
def slopeCenter (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem slopeCenter_distance (x : ℝ) : |x-(slopeCenter x : ℝ)| ≤ 1/2 := by
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.lt_floor_add_one (x+1/2)
  unfold slopeCenter
  rw [abs_le]
  constructor <;> linarith

def reciprocalSlope (h M a : ℝ) : ℝ := -(h*M^2/a^2)

def reciprocalCenters (h : ℝ) (q : ℕ) : Finset ℤ :=
  Finset.Icc (-⌈h*(q : ℝ)^2+1⌉) ⌈h*(q : ℝ)^2+1⌉

def reciprocalBadBlocks (h M A ρ : ℝ) (L B : ℕ) : Finset ℕ :=
  (Finset.range B).filter fun i =>
    let s := reciprocalSlope h M (A+(i : ℝ)*L)
    |s-(slopeCenter s : ℝ)| < ρ

/-- A finite set of index positions of spacing L gains at most one
extra position beyond its span divided by L. -/
private theorem card_mul_le_span (s : Finset ℕ) (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hspan : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → (b : ℝ)*L-(a : ℝ)*L ≤ D) :
    (s.card : ℝ)*L ≤ D+L := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := Finset.min'_mem s hs
    have hb : b ∈ s := Finset.max'_mem s hs
    have hab : a ≤ b := Finset.min'_le s b hb
    have hcover : s ⊆ Finset.Icc a b := by
      intro j hj
      exact Finset.mem_Icc.2 ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩
    have hc := Finset.card_le_card hcover
    rw [Nat.card_Icc] at hc
    have hcast : (s.card : ℝ) ≤ ((b+1-a : ℕ) : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ ((b+1-a : ℕ) : ℝ)*L := mul_le_mul_of_nonneg_right hcast hL
      _ ≤ _ := by
        rw [Nat.cast_sub (show a ≤ b+1 by omega), Nat.cast_succ]
        nlinarith [hspan a ha b hb hab]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp
    positivity

theorem reciprocal_slope_magnitude (h M a : ℝ) (q : ℕ) (hh : 0 < h)
    (hM : 0 < M) (hq : 0 < q) (ha : M/(q : ℝ) ≤ a) :
    h*M^2/a^2 ≤ h*(q : ℝ)^2 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha₀ : 0 < a := (div_pos hM hqR).trans_le ha
  have hm : M ≤ a*q := (div_le_iff₀ hqR).mp ha
  calc
    _ ≤ h*(a*q)^2/a^2 := by gcongr
    _ = _ := by field_simp

private theorem reciprocal_center_mem (h M a : ℝ) (q : ℕ) (hh : 0 < h)
    (hM : 0 < M) (hq : 0 < q) (ha : M/(q : ℝ) ≤ a) :
    slopeCenter (reciprocalSlope h M a) ∈ reciprocalCenters h q := by
  have hv := reciprocal_slope_magnitude h M a q hh hM hq ha
  have hpos : 0 ≤ h*M^2/a^2 := by positivity
  have hc := slopeCenter_distance (reciprocalSlope h M a)
  rw [abs_le] at hc
  have hceil := Int.le_ceil (h*(q : ℝ)^2+1)
  unfold reciprocalCenters
  rw [Finset.mem_Icc]
  constructor
  · have hl : -(↑(⌈h*(q : ℝ)^2+1⌉ : ℤ) : ℝ) ≤
        (slopeCenter (reciprocalSlope h M a) : ℝ) := by
      simp only [reciprocalSlope] at hc ⊢
      linarith [hc.1,hc.2]
    exact_mod_cast hl
  · have hu : (slopeCenter (reciprocalSlope h M a) : ℝ) ≤
        (↑(⌈h*(q : ℝ)^2+1⌉ : ℤ) : ℝ) := by
      simp only [reciprocalSlope] at hc ⊢
      linarith [hc.1,hc.2]
    exact_mod_cast hu

/-- The total length of the bad blocks, with one extra block per
near-integer band. Each start is assigned to its centered integer. -/
theorem reciprocal_bad_blocks_length (h M A ρ : ℝ) (L B q : ℕ)
    (hh : 0 < h) (hM : 0 < M) (hρ : 0 ≤ ρ) (hL : 0 < L) (hq : 0 < q)
    (hrange : ∀ i < B, M/(q : ℝ) ≤ A+(i : ℝ)*L ∧ A+(i : ℝ)*L ≤ M) :
    ((reciprocalBadBlocks h M A ρ L B).card : ℝ)*(L : ℝ) ≤
      ((reciprocalCenters h q).card : ℝ)*(ρ*M/h+L) := by
  let a (i : ℕ) : ℝ := A+(i : ℝ)*L
  let k (i : ℕ) : ℤ := slopeCenter (reciprocalSlope h M (a i))
  let bad := reciprocalBadBlocks h M A ρ L B
  let K := reciprocalCenters h q
  let fiber (j : ℤ) := bad.filter fun i => k i = j
  have hL₀ : 0 ≤ (L : ℝ) := by positivity
  have hD : 0 ≤ ρ*M/h := by positivity
  have ranges (i : ℕ) (hi : i ∈ bad) : M/(q : ℝ) ≤ a i ∧ a i ≤ M :=
    hrange i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hdist (i : ℕ) (hi : i ∈ bad) : |reciprocalSlope h M (a i)-(k i : ℝ)| ≤ ρ :=
    (Finset.mem_filter.mp hi).2.le
  have cover : bad ⊆ K.biUnion fiber := by
    intro i hi
    rw [Finset.mem_biUnion]
    exact ⟨k i, reciprocal_center_mem h M (a i) q hh hM hq (ranges i hi).1,
      Finset.mem_filter.2 ⟨hi,rfl⟩⟩
  have hcard : bad.card ≤ ∑ j ∈ K, (fiber j).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hcardR : (bad.card : ℝ) ≤ ∑ j ∈ K, ((fiber j).card : ℝ) := by exact_mod_cast hcard
  have hfiber (j : ℤ) : ((fiber j).card : ℝ)*(L : ℝ) ≤ ρ*M/h+L := by
    refine card_mul_le_span _ _ _ hL₀ hD ?_
    intro i hi i' hi' hi_le
    obtain ⟨hib,hij⟩ := Finset.mem_filter.mp hi
    obtain ⟨hib',hij'⟩ := Finset.mem_filter.mp hi'
    have hdi := hdist i hib
    have hdi' := hdist i' hib'
    rw [hij] at hdi
    rw [hij'] at hdi'
    have ha₀ : 0 < a i := (div_pos hM (by positivity)).trans_le (ranges i hib).1
    have hle : a i ≤ a i' := by
      dsimp only [a]
      gcongr
    have hs := reciprocal_resonant_band_span h M (a i) (a i') ρ (j : ℝ)
      hh ha₀ hle (ranges i' hib').2 hdi hdi'
    dsimp only [a] at hs
    linarith
  change (bad.card : ℝ)*(L : ℝ) ≤ (K.card : ℝ)*(ρ*M/h+L)
  calc
    _ ≤ (∑ j ∈ K, ((fiber j).card : ℝ))*(L : ℝ) := mul_le_mul_of_nonneg_right hcardR hL₀
    _ = ∑ j ∈ K, ((fiber j).card : ℝ)*(L : ℝ) := Finset.sum_mul ..
    _ ≤ ∑ _j ∈ K, (ρ*M/h+L) := Finset.sum_le_sum (fun j _ => hfiber j)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

end

end MO375739

end

section

open scoped BigOperators
namespace MO375739

noncomputable section

def weightedReciprocalBlock (K a : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, (a+(j : ℝ))*Real.cos (K/(a+(j : ℝ)))

theorem weighted_reciprocal_block_trivial (K a M : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (hM : ∀ j < L, a+(j : ℝ) ≤ M) :
    |weightedReciprocalBlock K a L| ≤ (L : ℝ)*M := by
  unfold weightedReciprocalBlock
  calc
    _ ≤ ∑ j ∈ Finset.range L, |(a+(j : ℝ))*Real.cos (K/(a+(j : ℝ)))| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Finset.range L, M := by
      apply Finset.sum_le_sum
      intro j hj
      have hpos : 0 ≤ a+(j : ℝ) := by positivity
      rw [abs_mul,abs_of_nonneg hpos]
      exact (mul_le_of_le_one_right hpos (Real.abs_cos_le_one _)).trans (hM j (Finset.mem_range.mp hj))
    _ = _ := by simp

private theorem weighted_good_block (K a η : ℝ) (L : ℕ)
    (hK : 0 ≤ K) (ha : 0 < a) (hη : 0 < η)
    (hsep : η ≤ ‖Complex.exp (((-K/a^2 : ℝ) : ℂ)*Complex.I)-1‖) :
    |weightedReciprocalBlock K a L| ≤ a*(2/η+K*(L : ℝ)^3/a^3)+(L : ℝ)^2 := by
  let c (j : ℕ) := Real.cos (K/(a+(j : ℝ)))
  have h₁ : |a*(∑ j ∈ Finset.range L, c j)| ≤ a*(2/η+K*(L : ℝ)^3/a^3) := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left
      (reciprocal_cosine_block_bound K a L η hK ha hη hsep) ha.le
  have h₂ : |∑ j ∈ Finset.range L, (j : ℝ)*c j| ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range L, |(j : ℝ)*c j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.range L, (L : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg j) (Real.abs_cos_le_one _)).trans
          (by exact_mod_cast (Finset.mem_range.mp hj).le)
      _ = _ := by simp [pow_two]
  change |∑ j ∈ Finset.range L, (a+(j : ℝ))*c j| ≤ _
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

/-- Summation of good and bad complete blocks on the interval [M/q,M].
Here the phase is in radians, and each slope band has width controlled
by the reciprocal slope separation estimate. -/
theorem weighted_reciprocal_full_blocks_bound (h M A ρ : ℝ) (q L B : ℕ)
    (hh : 0 < h) (hM : 0 < M) (hρ : 0 < ρ) (hq : 0 < q) (hL : 0 < L)
    (hLength : (B : ℝ)*(L : ℝ) ≤ M)
    (hrange : ∀ i < B, M/(q : ℝ) ≤ A+(i : ℝ)*L ∧
      ∀ j < L, A+(i : ℝ)*L+(j : ℝ) ≤ M) :
    |∑ i ∈ Finset.range B,
        weightedReciprocalBlock (2*Real.pi*h*M^2) (A+(i : ℝ)*L) L| ≤
      (1/(2*ρ*(L : ℝ))+((reciprocalCenters h q).card : ℝ)*ρ/h)*M^2 +
        (((reciprocalCenters h q).card+1 : ℕ)*(L : ℝ)+
          2*Real.pi*h*(q : ℝ)^2*(L : ℝ)^2)*M := by
  let a (i : ℕ) : ℝ := A+(i : ℝ)*L
  let K := 2*Real.pi*h*M^2
  let C := 2*Real.pi*h*(q : ℝ)^2
  let G := M/(2*ρ)+C*(L : ℝ)^3+(L : ℝ)^2
  let S := reciprocalBadBlocks h M A ρ L B
  let J : ℝ := (reciprocalCenters h q).card
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have haM (i : ℕ) (hi : i < B) : a i ≤ M := by
    simpa only [Nat.cast_zero,add_zero] using (hrange i hi).2 0 hL
  have hbad := reciprocal_bad_blocks_length h M A ρ L B q hh hM hρ.le hL hq
    (fun i hi => ⟨(hrange i hi).1,haM i hi⟩)
  have hbnd (i : ℕ) (hi : i ∈ Finset.range B) :
      |weightedReciprocalBlock K (a i) L| ≤ G + if i ∈ S then (L : ℝ)*M else 0 := by
    have hiB := Finset.mem_range.mp hi
    have hlow : M/(q : ℝ) ≤ a i := (hrange i hiB).1
    have ha : 0 < a i := (div_pos hM hqR).trans_le hlow
    by_cases hb : i ∈ S
    · rw [if_pos hb]
      exact (weighted_reciprocal_block_trivial K (a i) M L ha.le
        (hrange i hiB).2).trans (by linarith)
    · rw [if_neg hb,add_zero]
      let t := reciprocalSlope h M (a i)
      have ht : ρ ≤ |t-(slopeCenter t : ℝ)| := by
        apply le_of_not_gt
        intro h'
        exact hb (Finset.mem_filter.2 ⟨hi,h'⟩)
      have hden := geometric_denominator_of_integer_distance t ρ (slopeCenter t)
        (slopeCenter_distance t) ht
      have he : 2*Real.pi*t = -K/(a i)^2 := by
        dsimp [t,reciprocalSlope,K]
        ring
      rw [he] at hden
      have hC' : K/(a i)^2 ≤ C := by
        dsimp [K,C]
        calc
          _ = (2*Real.pi)*(h*M^2/(a i)^2) := by ring
          _ ≤ (2*Real.pi)*(h*(q : ℝ)^2) :=
            mul_le_mul_of_nonneg_left
              (reciprocal_slope_magnitude h M (a i) q hh hM hq hlow) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ a i*(2/(4*ρ)+K*(L : ℝ)^3/(a i)^3)+(L : ℝ)^2 :=
          weighted_good_block K (a i) (4*ρ) L hK ha (by positivity) hden
        _ = a i/(2*ρ)+(K/(a i)^2)*(L : ℝ)^3+(L : ℝ)^2 := by field_simp; ring
        _ ≤ G := by dsimp [G]; gcongr; exact haM i hiB
  have hsum :
      |∑ i ∈ Finset.range B, weightedReciprocalBlock K (a i) L| ≤
        (B : ℝ)*G+(S.card : ℝ)*((L : ℝ)*M) := by
    calc
      _ ≤ ∑ i ∈ Finset.range B, |weightedReciprocalBlock K (a i) L| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Finset.range B, (G + if i ∈ S then (L : ℝ)*M else 0) :=
        Finset.sum_le_sum hbnd
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have hf : (Finset.range B).filter (· ∈ S) = S := by
          ext i
          constructor
          · exact fun hi => (Finset.mem_filter.mp hi).2
          · intro hi
            exact Finset.mem_filter.2 ⟨(Finset.mem_filter.mp hi).1,hi⟩
        rw [hf]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hupperB : (B : ℝ) ≤ M/(L : ℝ) := (le_div_iff₀ hLR).2 hLength
  have hbad' : (S.card : ℝ)*((L : ℝ)*M) ≤ J*(ρ*M/h+L)*M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbad hM.le
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_right hupperB hG) hbad').trans_eq ?_)
  dsimp [G,C,J]
  push_cast
  field_simp
  ring

end

end MO375739

end

section

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

private theorem sum_index_blocks (f : ℕ → ℝ) (u L B : ℕ) :
    (∑ j ∈ Finset.range (B*L), f (u+j)) =
      ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range L, f (u+i*L+j) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp only [Nat.add_assoc]

/-- A finite bound with fixed parameters: the first term discards the
initial interval, the next two bound bad and good blocks, and the final
term absorbs the Taylor, weight, and incomplete-block errors. -/
theorem weighted_cosine_mode_finite_bound (k n q L : ℕ) (ρ : ℝ)
    (hk : 0 < k) (hn : 0 < n) (hq : 0 < q) (hL : 0 < L) (hρ : 0 < ρ) :
    |weightedCosineMode k n| ≤
      1/(q : ℝ)^2+((reciprocalCenters (k : ℝ) q).card : ℝ)*ρ/(k : ℝ)+
        1/(2*ρ*(L : ℝ))+
        (2*Real.pi*(k : ℝ)*(q : ℝ)^2*(L : ℝ)^2+
          ((reciprocalCenters (k : ℝ) q).card+2 : ℕ)*(L : ℝ))/Real.sqrt (n : ℝ) := by
  let h : ℝ := k
  let m := Nat.sqrt n
  let M := Real.sqrt (n : ℝ)
  let u := m/q
  let B := (m-u)/L
  let r := (m-u)%L
  let A : ℝ := (u : ℝ)+1
  let K := 2*Real.pi*h*M^2
  let J : ℝ := (reciprocalCenters h q).card
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := by change (0 : ℝ) < (k : ℝ); exact_mod_cast hk
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hM : 0 < M := Real.sqrt_pos.2 hnR
  have hM2 : M^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hm : (m : ℝ) ≤ M := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hm' : M < (m : ℝ)+1 := by
    have hn' : (n : ℝ) < ((m : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
    have hs := Real.sqrt_lt_sqrt hnR.le hn'
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hum : u ≤ m := Nat.div_le_self _ _
  have hr : r < L := Nat.mod_lt _ hL
  have hbr : B*L+r = m-u := by
    simpa only [B,r,Nat.mul_comm] using Nat.div_add_mod (m-u) L
  have hparts : m = u+B*L+r := by
    rw [Nat.add_assoc,hbr,Nat.add_sub_of_le hum]
  have hu_upper : (u : ℝ) ≤ M/(q : ℝ) := by
    apply (le_div_iff₀ hqR).2
    exact (show (u : ℝ)*q ≤ (m : ℝ) by exact_mod_cast Nat.div_mul_le_self m q).trans hm
  have hA : M/(q : ℝ) ≤ A := by
    apply (div_le_iff₀ hqR).2
    have he : m < (u+1)*q := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self _)
    have heR : (m : ℝ)+1 ≤ A*q := by
      dsimp only [A]
      exact_mod_cast Nat.succ_le_of_lt he
    exact hm'.le.trans heR
  have hfullLength : (B : ℝ)*(L : ℝ) ≤ M := by
    have hb : B*L ≤ m := calc
      _ ≤ B*L+r := Nat.le_add_right _ _
      _ = m-u := hbr
      _ ≤ m := Nat.sub_le _ _
    exact (show (B : ℝ)*L ≤ (m : ℝ) by exact_mod_cast hb).trans hm
  have hall : ∀ i < B, M/(q : ℝ) ≤ A+(i : ℝ)*L ∧
      ∀ j < L, A+(i : ℝ)*L+(j : ℝ) ≤ M := by
    intro i hi
    refine ⟨hA.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro j hj
    have hi' : (i+1)*L ≤ B*L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
    rw [Nat.add_mul,one_mul] at hi'
    have hnat : u+1+i*L+j ≤ m := by omega
    exact (show A+(i : ℝ)*L+(j : ℝ) ≤ (m : ℝ) by
      dsimp only [A]
      exact_mod_cast hnat).trans hm
  have htl (j : ℕ) (hj : j < r) : A+(B : ℝ)*L+(j : ℝ) ≤ M := by
    have hnat : u+1+B*L+j ≤ m := by omega
    exact (show A+(B : ℝ)*L+(j : ℝ) ≤ (m : ℝ) by
      dsimp only [A]
      exact_mod_cast hnat).trans hm
  let f (j : ℕ) := ((j+1 : ℕ) : ℝ)*Real.cos (K/((j+1 : ℕ) : ℝ))
  have hweighted (b t : ℕ) : (∑ j ∈ Finset.range t, f (b+j)) =
      weightedReciprocalBlock K ((b : ℝ)+1) t := by
    unfold weightedReciprocalBlock
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [show (((b+j+1 : ℕ)) : ℝ) = ((b : ℝ)+1)+(j : ℝ) by push_cast; ring]
  have hprefix : (∑ j ∈ Finset.range u, f j) = weightedReciprocalBlock K 1 u := by
    simpa only [zero_add,Nat.cast_zero] using hweighted 0 u
  have hmiddle : (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range L, f (u+i*L+j)) =
      ∑ i ∈ Finset.range B, weightedReciprocalBlock K (A+(i : ℝ)*L) L := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hweighted]
    rw [show (((u+i*L : ℕ)) : ℝ)+1 = A+(i : ℝ)*L by dsimp only [A]; push_cast; ring]
  have hlast : (∑ j ∈ Finset.range r, f (u+B*L+j)) =
      weightedReciprocalBlock K (A+(B : ℝ)*L) r := by
    rw [hweighted]
    rw [show (((u+B*L : ℕ)) : ℝ)+1 = A+(B : ℝ)*L by dsimp only [A]; push_cast; ring]
  have hsplit :
      (∑ j ∈ Finset.range m, f j) =
        weightedReciprocalBlock K 1 u+
          (∑ i ∈ Finset.range B, weightedReciprocalBlock K (A+(i : ℝ)*L) L)+
          weightedReciprocalBlock K (A+(B : ℝ)*L) r := by
    conv_lhs =>
      arg 1
      rw [hparts]
    rw [Finset.sum_range_add,Finset.sum_range_add,sum_index_blocks,hprefix,hmiddle,hlast]
  have hnorm : weightedCosineMode k n = (∑ j ∈ Finset.range m, f j)/(n : ℝ) := by
    unfold weightedCosineMode
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f,K,h]
    rw [hM2]
    have hf : 2*Real.pi*(k : ℝ)*((n : ℝ)/((j+1 : ℕ) : ℝ)) =
        (2*Real.pi*(k : ℝ)*(n : ℝ))/((j+1 : ℕ) : ℝ) := by ring
    rw [hf]
    ring
  have hpref : |weightedReciprocalBlock K 1 u| ≤ M^2/(q : ℝ)^2 := by
    have h₀ := weighted_reciprocal_block_trivial K 1 (u : ℝ) u (by norm_num) (by
      intro j hj
      have hnat := Nat.succ_le_of_lt hj
      have he : (j : ℝ)+1 ≤ (u : ℝ) := by exact_mod_cast hnat
      linarith)
    calc
      _ ≤ (u : ℝ)*(u : ℝ) := h₀
      _ ≤ (M/(q : ℝ))*(M/(q : ℝ)) :=
        mul_le_mul hu_upper hu_upper (Nat.cast_nonneg u) (by positivity)
      _ = _ := by ring
  have htail : |weightedReciprocalBlock K (A+(B : ℝ)*L) r| ≤ (L : ℝ)*M := by
    refine (weighted_reciprocal_block_trivial K _ M r (by dsimp [A]; positivity) htl).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hM.le
  have hsum := weighted_reciprocal_full_blocks_bound h M A ρ q L B
    hh hM hρ hq hL hfullLength hall
  rw [hnorm,hsplit,abs_div,abs_of_pos hnR]
  apply (div_le_iff₀ hnR).2
  have htri₁ := abs_add_le (weightedReciprocalBlock K 1 u+
    ∑ i ∈ Finset.range B, weightedReciprocalBlock K (A+(i : ℝ)*L) L)
    (weightedReciprocalBlock K (A+(B : ℝ)*L) r)
  have htri₂ := abs_add_le (weightedReciprocalBlock K 1 u)
    (∑ i ∈ Finset.range B, weightedReciprocalBlock K (A+(i : ℝ)*L) L)
  have hsum' : |∑ i ∈ Finset.range B, weightedReciprocalBlock K (A+(i : ℝ)*L) L| ≤
      (1/(2*ρ*(L : ℝ))+J*ρ/h)*M^2+
        ((J+1)*(L : ℝ)+2*Real.pi*h*(q : ℝ)^2*(L : ℝ)^2)*M := by
    simpa only [K,J,Nat.cast_add,Nat.cast_one] using hsum
  calc
    _ ≤ M^2/(q : ℝ)^2+(1/(2*ρ*(L : ℝ))+J*ρ/h)*M^2+
        ((J+1)*(L : ℝ)+2*Real.pi*h*(q : ℝ)^2*(L : ℝ)^2)*M+(L : ℝ)*M := by
      linarith [htri₁,htri₂,hpref,htail,hsum']
    _ = _ := by
      change _ = (1/(q : ℝ)^2+J*ρ/h+1/(2*ρ*(L : ℝ))+
        (2*Real.pi*h*(q : ℝ)^2*(L : ℝ)^2+
          ((reciprocalCenters h q).card+2 : ℕ)*(L : ℝ))/M)*(n : ℝ)
      rw [← hM2]
      push_cast
      change _ = (1/(q : ℝ)^2+J*ρ/h+1/(2*ρ*(L : ℝ))+
        (2*Real.pi*h*(q : ℝ)^2*(L : ℝ)^2+(J+2)*(L : ℝ))/M)*M^2
      field_simp
      ring

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

/-- The fixed-parameter limsup bound, expressed as eventual strict
upper bounds with an arbitrary positive slack. -/
theorem weighted_cosine_mode_eventually_lt (k q L : ℕ) (ρ ε : ℝ)
    (hk : 0 < k) (hq : 0 < q) (hL : 0 < L) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |weightedCosineMode k n| <
      1/(q : ℝ)^2+((reciprocalCenters (k : ℝ) q).card : ℝ)*ρ/(k : ℝ)+
        1/(2*ρ*(L : ℝ))+ε := by
  let C : ℝ := 2*Real.pi*(k : ℝ)*(q : ℝ)^2*(L : ℝ)^2+
    ((reciprocalCenters (k : ℝ) q).card+2 : ℕ)*(L : ℝ)
  have hM : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C/Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hM).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_lt_const hε] with n hn hErr
  exact (weighted_cosine_mode_finite_bound k n q L ρ hk hn hq hL hρ).trans_lt
    (add_lt_add_right hErr _)

theorem weighted_cosine_modes_mean_zero : WeightedCosineModesMeanZero := by
  intro k hk
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1 : ℝ) (4/ε))
  have hq₁ : (1 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq
  have hqpos : 0 < q := by exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith)
  have hq' : 4/ε < (q : ℝ) := (le_max_right _ _).trans_lt hq
  have hcut : 1/(q : ℝ)^2 < ε/4 := by
    have h₁ := (div_lt_iff₀ hε).1 hq'
    have h₂ : (q : ℝ) ≤ (q : ℝ)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) hq₁.le
    have h₃ := mul_le_mul_of_nonneg_right h₂ hε.le
    apply (div_lt_iff₀ (show 0 < (q : ℝ)^2 by positivity)).2
    nlinarith only [h₁,h₃]
  let J : ℝ := (reciprocalCenters (k : ℝ) q).card
  let ρ := ε*(k : ℝ)/(8*(J+1))
  have hJ : 0 ≤ J := by positivity
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hres : J*ρ/(k : ℝ) ≤ ε/8 := by
    have hJ' : 0 < J+1 := by positivity
    calc
      _ = (ε/8)*(J/(J+1)) := by dsimp only [ρ]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ hJ').2 (by linarith))
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1 : ℝ) (2/(ρ*ε)))
  have hL₁ : (1 : ℝ) < (L : ℝ) := (le_max_left _ _).trans_lt hL
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < (L : ℝ) by linarith)
  have hL' : 2/(ρ*ε) < (L : ℝ) := (le_max_right _ _).trans_lt hL
  have hgood : 1/(2*ρ*(L : ℝ)) < ε/4 := by
    have h := (div_lt_iff₀ (mul_pos hρ hε)).1 hL'
    apply (div_lt_iff₀ (show 0 < 2*ρ*(L : ℝ) by positivity)).2
    nlinarith only [h]
  filter_upwards [weighted_cosine_mode_eventually_lt k q L ρ (ε/4)
    hk hqpos hLpos hρ (by positivity)] with n h
  rw [Real.dist_eq,sub_zero]
  change |weightedCosineMode k n| < 1/(q : ℝ)^2+J*ρ/(k : ℝ)+1/(2*ρ*(L : ℝ))+ε/4 at h
  refine h.trans ?_
  calc
    _ < (ε/4+ε/8)+ε/4+ε/4 :=
      add_lt_add_left (add_lt_add (add_lt_add_of_lt_of_le hcut hres) hgood) _
    _ ≤ ε := by linarith only [hε]

theorem integrated_divisor_mean_elementary : IntegratedDivisorMean :=
  integrated_mean_of_weightedBernoulli_mean_zero
    (weightedBernoulli_mean_zero_of_modes weighted_cosine_modes_mean_zero)

/-- Both Question 1 drift limits, proved by elementary reciprocal blocks. -/
theorem both_drifts_elementary :
    Tendsto (fun n : ℕ => F₁ n/(n : ℝ)) atTop (𝓝 (-1/12)) ∧
      Tendsto (fun n : ℕ => F₂ n/(n : ℝ)) atTop (𝓝 (1/12)) :=
  both_drifts_of_weighted_cosine_modes weighted_cosine_modes_mean_zero

end MO375739

end

section

open Filter MeasureTheory
open scoped Topology Interval

namespace MO375739

noncomputable section

/-- The (n^{3/4}) scale for signed margins. -/
def rieszOscillationScale (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))

def centeredErrorIntegral (n : ℕ) : ℝ :=
  ∫ t in (1 : ℝ)..(n : ℝ), (divisorError t - 1/4)

/-- The analytic input for Question 2 on the integer samples of the centered
integral. The (n+1) endpoint matches the running sum through (n). -/
def CenteredIntegralOscillates : Prop :=
  ∃ c > (0 : ℝ),
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ c * rieszOscillationScale n ≤ centeredErrorIntegral (n+1)) ∧
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ centeredErrorIntegral (n+1) ≤ -(c * rieszOscillationScale n))

private theorem oscillationScale_pos (n : ℕ) (hn : 1 ≤ n) : 0 < rieszOscillationScale n := by
  have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold rieszOscillationScale
  positivity

private theorem integral_error_sqrt_bound :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |F₁star n - centeredErrorIntegral (n+1)| ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C,hC,hB⟩ := smoothResidualSum_log_bound
  refine ⟨3*C, by positivity, ?_⟩
  intro n hn
  let r := Real.sqrt (n : ℝ)
  have hr : 1 ≤ r := by
    dsimp only [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hlog : 1 + Real.log (n : ℝ) ≤ 3*r := by
    have hl : Real.log r = Real.log (n : ℝ)/2 := Real.log_sqrt (Nat.cast_nonneg n)
    have hp := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    linarith
  unfold centeredErrorIntegral
  rw [first_centered_integral_identity, abs_neg]
  calc
    _ ≤ C*(1 + Real.log (n : ℝ)) := hB n hn
    _ ≤ C*(3*r) := mul_le_mul_of_nonneg_left hlog hC
    _ = _ := by ring

private theorem sqrt_error_smaller_than_scale (f : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (h : ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n → |f n| ≤ C*Real.sqrt (n : ℝ)) :
    ∀ᶠ n in atTop, |f n| ≤ p*rieszOscillationScale n := by
  obtain ⟨C,hC,hB⟩ := h
  have hw : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hw.eventually_ge_atTop (C/p)] with n hn hs
  have hC' : C ≤ Real.sqrt (Real.sqrt (n : ℝ))*p := (div_le_iff₀ hp).mp hs
  calc
    _ ≤ C*Real.sqrt (n : ℝ) := hB n hn
    _ ≤ (Real.sqrt (Real.sqrt (n : ℝ))*p)*Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)
    _ = _ := by unfold rieszOscillationScale; ring

theorem both_signs_of_centered_integral (h : CenteredIntegralOscillates) :
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 0 < F₁star n ∧ 0 < F₂star n) ∧
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ F₁star n < 0 ∧ F₂star n < 0) := by
  obtain ⟨c,hc,hpos,hneg⟩ := h
  have htrans := sqrt_error_smaller_than_scale (fun n => F₁star n-centeredErrorIntegral (n+1))
    (c/2) (by positivity) integral_error_sqrt_bound
  obtain ⟨K,hK⟩ := eventually_atTop.mp htrans
  have hgap : ∀ᶠ n in atTop, |G n| ≤ (c/2)*rieszOscillationScale n/2 := by
    have h := sqrt_error_smaller_than_scale G (c/4) (by positivity) gap_sqrt_bound
    filter_upwards [h] with n hn
    linarith
  refine both_signs_of_margins rieszOscillationScale (c/2) (by positivity) hgap ?_ ?_
  · intro M
    obtain ⟨n,hn,hs⟩ := hpos (max (max M K) 1)
    have h₁ : M ≤ n := ((le_max_left M K).trans (le_max_left (max M K) 1)).trans hn
    have h₂ : K ≤ n := ((le_max_right M K).trans (le_max_left (max M K) 1)).trans hn
    have h₃ : 1 ≤ n := (le_max_right (max M K) 1).trans hn
    refine ⟨n,h₁,oscillationScale_pos n h₃,?_⟩
    linarith [(abs_le.mp (hK n h₂)).1]
  · intro M
    obtain ⟨n,hn,hs⟩ := hneg (max (max M K) 1)
    have h₁ : M ≤ n := ((le_max_left M K).trans (le_max_left (max M K) 1)).trans hn
    have h₂ : K ≤ n := ((le_max_right M K).trans (le_max_left (max M K) 1)).trans hn
    have h₃ : 1 ≤ n := (le_max_right (max M K) 1).trans hn
    refine ⟨n,h₁,oscillationScale_pos n h₃,?_⟩
    linarith [(abs_le.mp (hK n h₂)).2]

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

/-- The Question 1 and Question 3 conjuncts of the exact statement draft. -/
theorem question_one_and_three :
    Tendsto (fun n : ℕ => F₁ n / (n : ℝ)) atTop (𝓝 (-1 / 12)) ∧
    Tendsto (fun n : ℕ => F₂ n / (n : ℝ)) atTop (𝓝 (1 / 12)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |F₁star n - F₂star n - cubicApprox n| ≤ C) :=
  ⟨both_drifts_elementary.1, both_drifts_elementary.2, cubic_gap⟩

/-- The exact target reduces to the centered integrated-error oscillation. -/
theorem completeClaim_of_oscillation (hOsc : CenteredIntegralOscillates) :
    CompleteClaim := by
  obtain ⟨hFirst,hSecond,hGap⟩ := question_one_and_three
  obtain ⟨hPos,hNeg⟩ := both_signs_of_centered_integral hOsc
  exact ⟨hFirst,hSecond,hPos,hNeg,hGap⟩

end MO375739

end

section

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

private theorem B₂_lipschitz_unit {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : |B₂ a-B₂ b| ≤ |a-b| := by
  have h : |a+b-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show B₂ a-B₂ b = (a-b)*(a+b-1) by unfold B₂; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem periodicB₂_local_lipschitz {x y : ℝ} (hxy : x ≤ y) (hnear : y ≤ x+1) :
    |periodicB₂ y-periodicB₂ x| ≤ y-x := by
  let a := Int.fract x
  let b := Int.fract y
  change |B₂ b-B₂ a| ≤ y-x
  have ha₀ : 0 ≤ a := Int.fract_nonneg x
  have ha₁ : a ≤ 1 := (Int.fract_lt_one x).le
  have hb₀ : 0 ≤ b := Int.fract_nonneg y
  have hb₁ : b ≤ 1 := (Int.fract_lt_one y).le
  have h₁ := Int.floor_mono hxy
  have h₂ : ⌊y⌋ ≤ ⌊x⌋+1 := by
    have h := Int.floor_mono hnear
    simpa [Int.floor_add_intCast] using h
  by_cases h : ⌊y⌋ = ⌊x⌋
  · have he : b-a = y-x := by
      dsimp only [a,b,Int.fract]
      rw [h]
      ring
    simpa only [he,abs_of_nonneg (sub_nonneg.mpr hxy)] using
      B₂_lipschitz_unit hb₀ hb₁ ha₀ ha₁
  · have hi : ⌊y⌋ = ⌊x⌋+1 := by omega
    have he : b+(1-a) = y-x := by
      dsimp only [a,b,Int.fract]
      rw [hi,Int.cast_add,Int.cast_one]
      ring
    have hB : B₂ 0 = B₂ 1 := by norm_num [B₂]
    calc
      _ = |(B₂ b-B₂ 0)+(B₂ 1-B₂ a)| := by rw [← hB]; ring_nf
      _ ≤ |B₂ b-B₂ 0|+|B₂ 1-B₂ a| := abs_add_le _ _
      _ ≤ b+(1-a) := by
        have h₃ := B₂_lipschitz_unit hb₀ hb₁ (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
        have h₄ := B₂_lipschitz_unit (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1) ha₀ ha₁
        rw [sub_zero,abs_of_nonneg hb₀] at h₃
        rw [abs_of_nonneg (sub_nonneg.mpr ha₁)] at h₄
        exact add_le_add h₃ h₄
      _ = _ := he

/-- The real Bernoulli sum in the square-root variable. -/
def rootBernoulli (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌊s⌋₊, ((j+1 : ℕ) : ℝ)*periodicB₂ (s^2/((j+1 : ℕ) : ℝ))

private theorem floor_square_sqrt (s : ℝ) (hs : 0 ≤ s) :
    Nat.sqrt ⌊s^2⌋₊ = ⌊s⌋₊ := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt'.2
    have hm : s < (⌊s⌋₊ : ℝ)+1 := Nat.lt_floor_add_one s
    have hsq : s^2 < ((⌊s⌋₊ : ℝ)+1)^2 := by
      exact pow_lt_pow_left₀ hm hs (by decide)
    exact_mod_cast (Nat.floor_le (sq_nonneg s)).trans_lt hsq
  · apply Nat.le_sqrt'.2
    apply (Nat.le_floor_iff (sq_nonneg s)).2
    push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hs) 2

theorem rootBernoulli_rounding (s : ℝ) (hs : 0 ≤ s) :
    |rootBernoulli s-weightedBernoulli ⌊s^2⌋₊| ≤ s := by
  let n := ⌊s^2⌋₊
  let m := ⌊s⌋₊
  have hn := Nat.floor_le (sq_nonneg s)
  have hn' := Nat.lt_floor_add_one (s^2)
  unfold rootBernoulli weightedBernoulli
  rw [floor_square_sqrt s hs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      let d : ℝ := ((j+1 : ℕ) : ℝ)
      have hd : 0 < d := by dsimp only [d]; positivity
      have hd' : 1 ≤ d := by dsimp only [d]; exact_mod_cast (Nat.succ_pos j)
      have h₁ : (n : ℝ)/d ≤ s^2/d := div_le_div_of_nonneg_right hn hd.le
      have h₂ : s^2/d ≤ (n : ℝ)/d+1 := by
        apply (div_le_iff₀ hd).2
        rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
        linarith
      have hh := periodicB₂_local_lipschitz h₁ h₂
      change |d * periodicB₂ (s^2/d) - d * periodicB₂ ((n : ℝ)/d)| ≤ 1
      rw [← mul_sub,abs_mul,abs_of_pos hd]
      calc
        _ ≤ d*(s^2/d-(n : ℝ)/d) := mul_le_mul_of_nonneg_left hh hd.le
        _ = s^2-(n : ℝ) := by field_simp
        _ ≤ 1 := by linarith
    _ = (m : ℝ) := by simp
    _ ≤ _ := Nat.floor_le hs

/-- The actual integer first Riesz error agrees with the real Bernoulli sum
at the same root up to a deterministic error of order s. -/
theorem centered_integral_real_bernoulli :
    ∃ C ≥ (0 : ℝ), ∀ s ≥ (2 : ℝ),
      |centeredErrorIntegral ⌊s^2⌋₊ + rootBernoulli s| ≤ C*s := by
  let A := |rieszDiscrepancy 1 - 1/4|
  refine ⟨121+A,by dsimp only [A]; positivity,?_⟩
  intro s hs
  let n := ⌊s^2⌋₊
  let m := Nat.sqrt n
  have hs₀ : 0 ≤ s := by linarith
  have hn : 4 ≤ n := (Nat.le_floor_iff (sq_nonneg s)).2 (by norm_num; nlinarith)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : s/2 ≤ (m : ℝ) := by
    change s/2 ≤ (Nat.sqrt ⌊s^2⌋₊ : ℝ)
    rw [floor_square_sqrt s hs₀]
    linarith [Nat.lt_floor_add_one s]
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hnS : (n : ℝ) ≤ s^2 := Nat.floor_le (sq_nonneg s)
  have hrel : (n : ℝ)/(m : ℝ) ≤ 2*s := by
    apply (div_le_iff₀ hm₀).2
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*s by positivity)]
  have hW := weighted_riesz_remainder n hn
  have he : |rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4| ≤ 120*s := by
    have h : |rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4| / (n : ℝ) ≤
        60/(m : ℝ) := by
      calc
        _ = |(rieszDiscrepancy n+weightedBernoulli n)/(n : ℝ)-1/4| := by
          have hh : (rieszDiscrepancy n+weightedBernoulli n)/(n : ℝ)-1/4 =
              (rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4)/(n : ℝ) := by field_simp
          rw [hh,abs_div,abs_of_pos hn₀]
        _ ≤ 60/(m : ℝ) := hW
    calc
      _ ≤ (60/(m : ℝ))*(n : ℝ) := (div_le_iff₀ hn₀).1 h
      _ = 60*((n : ℝ)/(m : ℝ)) := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hrel (by norm_num : (0 : ℝ) ≤ 60)]
  have hI : centeredErrorIntegral n =
      rieszDiscrepancy n-(n : ℝ)/4-(rieszDiscrepancy 1-1/4) :=
    centered_integral_eq_riesz n
  have hsplit : centeredErrorIntegral n+rootBernoulli s =
    ((rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4)+
      (rootBernoulli s-weightedBernoulli n)) - (rieszDiscrepancy 1-1/4) := by
    rw [hI]
    ring
  change |centeredErrorIntegral n+rootBernoulli s| ≤ (121+A)*s
  rw [hsplit]
  have hb := rootBernoulli_rounding s hs₀
  change |rootBernoulli s-weightedBernoulli n| ≤ s at hb
  have hA : A ≤ A*s := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  dsimp only [A] at hA ⊢
  linarith [abs_sub ((rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4)+
    (rootBernoulli s-weightedBernoulli n)) (rieszDiscrepancy 1-1/4),
    abs_add_le (rieszDiscrepancy n+weightedBernoulli n-(n : ℝ)/4)
      (rootBernoulli s-weightedBernoulli n)]

end

end MO375739

end

section

open Filter
open scoped Topology

namespace MO375739

noncomputable section

def rootBernoulliNormalized (s : ℝ) : ℝ := -rootBernoulli s/(s*Real.sqrt s)

def RootBernoulliHasMargins : Prop :=
  ∃ c > (0 : ℝ),
    (∀ R : ℝ, ∃ s ≥ R, c ≤ rootBernoulliNormalized s) ∧
    (∀ R : ℝ, ∃ s ≥ R, rootBernoulliNormalized s ≤ -c)

theorem centered_integral_oscillates_of_root_bernoulli (h : RootBernoulliHasMargins) :
    CenteredIntegralOscillates := by
  obtain ⟨c,hc,hpos,hneg⟩ := h
  obtain ⟨C,hC,hE⟩ := centered_integral_real_bernoulli
  let R (M : ℕ) : ℝ := max ((M : ℝ)+2) ((2*C/c)^2)
  have hround (M : ℕ) (s : ℝ) (hs : R M ≤ s) :
      ∃ n : ℕ, M ≤ n ∧ 0 < s*Real.sqrt s ∧
        rieszOscillationScale n ≤ s*Real.sqrt s ∧
        |centeredErrorIntegral (n+1) + rootBernoulli s| ≤ (c/2)*(s*Real.sqrt s) := by
    have h₁ : (M : ℝ)+2 ≤ s := (le_max_left _ _).trans hs
    have h₂ : (2*C/c)^2 ≤ s := (le_max_right _ _).trans hs
    have hs₀ : 2 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hspos : 0 < s := by linarith
    have hscale : 0 < s*Real.sqrt s := by positivity
    have hfloor : M+1 ≤ ⌊s^2⌋₊ := by
      apply (Nat.le_floor_iff (sq_nonneg s)).2
      push_cast
      nlinarith [mul_nonneg hspos.le (show 0 ≤ s-1 by linarith)]
    let n := ⌊s^2⌋₊ - 1
    have hn : n+1 = ⌊s^2⌋₊ := by
      dsimp only [n]
      omega
    have hnr : (n : ℝ) ≤ s^2 := by
      have hn' : n ≤ ⌊s^2⌋₊ := Nat.sub_le _ _
      exact (show (n : ℝ) ≤ (⌊s^2⌋₊ : ℝ) by exact_mod_cast hn').trans
        (Nat.floor_le (sq_nonneg s))
    have hr : Real.sqrt (n : ℝ) ≤ s := Real.sqrt_le_left hspos.le |>.2 hnr
    have hsmall : C ≤ (c/2)*Real.sqrt s := by
      have hh := Real.le_sqrt_of_sq_le h₂
      have hc' := (div_le_iff₀ hc).1 hh
      linarith
    refine ⟨n,by omega,hscale,?_,?_⟩
    · unfold rieszOscillationScale
      exact mul_le_mul hr (Real.sqrt_le_sqrt hr) (by positivity) hspos.le
    · rw [hn]
      exact (hE s hs₀).trans (by
        have hh := mul_le_mul_of_nonneg_right hsmall hspos.le
        nlinarith only [hh])
  refine ⟨c/2,by positivity,?_,?_⟩
  · intro M
    obtain ⟨s,hs,hmargin⟩ := hpos (R M)
    obtain ⟨n,hn,hS,hle,hError⟩ := hround M s hs
    have hmain := (le_div_iff₀ hS).1 hmargin
    have hFinal := mul_le_mul_of_nonneg_left hle (show 0 ≤ c/2 by positivity)
    refine ⟨n,hn,?_⟩
    linarith [(abs_le.mp hError).1]
  · intro M
    obtain ⟨s,hs,hmargin⟩ := hneg (R M)
    obtain ⟨n,hn,hS,hle,hError⟩ := hround M s hs
    have hmain := (div_le_iff₀ hS).1 hmargin
    have hFinal := mul_le_mul_of_nonneg_left hle (show 0 ≤ c/2 by positivity)
    refine ⟨n,hn,?_⟩
    linarith [(abs_le.mp hError).2]

theorem completeClaim_of_root_bernoulli_margins (h : RootBernoulliHasMargins) : CompleteClaim :=
  completeClaim_of_oscillation (centered_integral_oscillates_of_root_bernoulli h)

/-- The first cosine correlation isolates the only stationary phase at the
lower endpoint of a divisor row. The integral over this row starts at s=d. -/
theorem reciprocal_row_resonance (d : ℕ) (hd : 0 < d) (s : ℝ) :
    Real.cos (2*Real.pi*s^2/(d : ℝ)-4*Real.pi*s) =
      Real.cos (2*Real.pi*(s-(d : ℝ))^2/(d : ℝ)) := by
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show 2*Real.pi*s^2/(d : ℝ)-4*Real.pi*s =
    2*Real.pi*(s-(d : ℝ))^2/(d : ℝ) - (d : ℝ)*(2*Real.pi) by field_simp; ring]
  simpa only [Int.cast_natCast] using
    Real.cos_sub_int_mul_two_pi (2*Real.pi*(s-(d : ℝ))^2/(d : ℝ)) (d : ℤ)

end

end MO375739

end

section

open MeasureTheory Set
open scoped Interval

namespace MO375739

/-- Integration by parts with a nonnegative decreasing multiplier and
a primitive bounded by one. -/
theorem abs_integral_mul_deriv_le (a b : ℝ) (hab : a ≤ b)
    {u u' v v' : ℝ → ℝ}
    (hdu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hdv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (hiu : IntervalIntegrable u' volume a b) (hiv : IntervalIntegrable v' volume a b)
    (hu : ∀ x ∈ Icc a b, 0 ≤ u x)
    (hn : ∀ x ∈ Icc a b, u' x ≤ 0)
    (hv : ∀ x ∈ Icc a b, |v x| ≤ 1) :
    |∫ x in a..b, u x*v' x| ≤ 2*u a := by
  have hdu' (x : ℝ) (hx : x ∈ uIcc a b) := hdu x (by rwa [uIcc_of_le hab] at hx)
  have hdv' (x : ℝ) (hx : x ∈ uIcc a b) := hdv x (by rwa [uIcc_of_le hab] at hx)
  have hvcont : ContinuousOn v (uIcc a b) := fun x hx =>
    (hdv' x hx).continuousAt.continuousWithinAt
  have hFTC : (∫ x in a..b, u' x) = u b-u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdu' hiu
  have hprod : |∫ x in a..b, u' x*v x| ≤ u a-u b := by
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    have h := intervalIntegral.integral_mono_on hab
      ((hiu.mul_continuousOn hvcont).abs) hiu.neg
      (fun x hx => show |u' x*v x| ≤ -u' x by
        rw [abs_mul,abs_of_nonpos (hn x hx)]
        exact mul_le_of_le_one_right (neg_nonneg.mpr (hn x hx)) (hv x hx))
    change (∫ x in a..b, |u' x*v x|) ≤ ∫ x in a..b, -u' x at h
    simpa only [intervalIntegral.integral_neg,hFTC,neg_sub] using h
  have hprod₁ (x : ℝ) (hx : x ∈ Icc a b) : |u x*v x| ≤ u x := by
    rw [abs_mul,abs_of_nonneg (hu x hx)]
    exact mul_le_of_le_one_right (hu x hx) (hv x hx)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu' hdv' hiu hiv
  rw [he]
  have h₁ := abs_sub (u b*v b-u a*v a) (∫ x in a..b, u' x*v x)
  have h₂ := abs_sub (u b*v b) (u a*v a)
  linarith only [h₁,h₂,hprod,hprod₁ b ⟨hab,le_rfl⟩,hprod₁ a ⟨le_rfl,hab⟩]

/-- The quadratic cosine tail is uniformly small independently of the
upper endpoint. -/
theorem fresnel_cosine_tail (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, Real.cos (2*Real.pi*x^2)| ≤ 1/(2*Real.pi*a) := by
  let u (x : ℝ) := (4*Real.pi)⁻¹*x⁻¹
  let u' (x : ℝ) := (4*Real.pi)⁻¹*(-(x^2)⁻¹)
  let v (x : ℝ) := Real.sin (2*Real.pi*x^2)
  let v' (x : ℝ) := Real.cos (2*Real.pi*x^2)*(4*Real.pi*x)
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hdu (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt u (u' x) x := by
    have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x := by
      change HasDerivAt (id⁻¹) (-(x^2)⁻¹) x
      simpa only [id_eq,neg_div,one_div] using (hasDerivAt_id x).inv (hx₀ x hx).ne'
    exact hi.const_mul _
  have hdv (x : ℝ) (_ : x ∈ Icc a b) : HasDerivAt v (v' x) x := by
    have hpow : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      change HasDerivAt (id^2) (2*x) x
      simpa only [id_eq,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_one]
        using (hasDerivAt_id x).pow 2
    have h := (hpow.const_mul (2*Real.pi)).sin
    have he : 2*Real.pi*(2*x) = 4*Real.pi*x := by ring
    simpa only [v,v',he] using h
  have hiu : IntervalIntegrable u' volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    show ContinuousOn (fun x : ℝ => (4*Real.pi)⁻¹ * (-(x^2)⁻¹)) _
    apply continuousOn_const.mul
    exact (((continuous_id.pow 2).continuousOn).inv₀
      (fun x hx => pow_ne_zero 2 (hx₀ x hx).ne')).neg
  have hiv : IntervalIntegrable v' volume a b := by
    exact (by unfold v'; fun_prop : Continuous v').intervalIntegrable a b
  have hbound := abs_integral_mul_deriv_le a b hab hdu hdv hiu hiv
    (fun x hx => by dsimp only [u]; have := hx₀ x hx; positivity)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by have := hx₀ x hx; positivity)))
    (fun x _ => Real.abs_sin_le_one _)
  have he : (∫ x in a..b, u x*v' x) = ∫ x in a..b, Real.cos (2*Real.pi*x^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only [u,v']
    have hxne := (hx₀ x hx).ne'
    field_simp [Real.pi_ne_zero]
  rw [he] at hbound
  refine hbound.trans_eq ?_
  dsimp only [u]
  field_simp [Real.pi_ne_zero,ha.ne']
  norm_num

/-- A uniform positive lower bound after the first segment of the quadratic
cosine integral. The comparison uses cos t ≥ 1 - t²/2 and the tail bound. -/
theorem fresnel_cosine_positive (b : ℝ) (hb : Real.sqrt (1/Real.pi) ≤ b) :
    Real.sqrt (1/Real.pi)/10 ≤ ∫ x in (0 : ℝ)..b, Real.cos (2*Real.pi*x^2) := by
  let A := Real.sqrt (1/Real.pi)
  have hA : 0 < A := by unfold A; positivity
  have hAA : Real.pi*A^2 = 1 := by
    dsimp only [A]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hpoly : Real.pi^2*A^5 = A := calc
    _ = A*(Real.pi*A^2)^2 := by ring
    _ = _ := by rw [hAA]; ring
  have hc : Continuous (fun x : ℝ => Real.cos (2*Real.pi*x^2)) := by fun_prop
  have hpow : Continuous (fun x : ℝ => 2*Real.pi^2*x^4) := by fun_prop
  have hmain : 3*A/5 ≤ ∫ x in (0 : ℝ)..A, Real.cos (2*Real.pi*x^2) := by
    have he (x : ℝ) : 1-2*Real.pi^2*x^4 ≤ Real.cos (2*Real.pi*x^2) := by
      have hh := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*x^2)
      convert hh using 1
      ring
    have hh : (∫ x in (0 : ℝ)..A, 1-2*Real.pi^2*x^4) ≤
        ∫ x in (0 : ℝ)..A, Real.cos (2*Real.pi*x^2) :=
      intervalIntegral.integral_mono hA.le
        ((continuous_const.sub hpow).intervalIntegrable 0 A) (hc.intervalIntegrable 0 A) he
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hpow.intervalIntegrable 0 A),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow] at hh
    norm_num [smul_eq_mul] at hh
    linarith only [hh,hpoly]
  have htail := fresnel_cosine_tail A b hA hb
  have he : 1/(2*Real.pi*A) = A/2 := by
    apply (div_eq_iff (by positivity : (2*Real.pi*A : ℝ) ≠ 0)).2
    calc
      (1 : ℝ) = Real.pi*A^2 := hAA.symm
      _ = _ := by ring
  rw [he] at htail
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 A) (hc.intervalIntegrable A b)
  change A/10 ≤ _
  linarith only [hadd,hmain,(abs_le.mp htail).1]

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Interval

namespace MO375739

noncomputable section

theorem periodicB₂_continuous : Continuous periodicB₂ := by
  apply continuous_iff_continuousAt.2
  intro x
  refine Metric.continuousAt_iff.2 fun ε hε => ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have hε' := hy.trans_le (min_le_left ε 1)
  have h₁ := hy.trans_le (min_le_right ε 1)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h₁ hε'
    exact (periodicB₂_local_lipschitz hxy (by linarith)).trans_lt hε'
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx),neg_sub] at h₁ hε'
    rw [abs_sub_comm]
    exact (periodicB₂_local_lipschitz hyx (by linarith)).trans_lt hε'

private theorem integral_indicator_above {w : ℝ → ℝ} {a d T : ℝ}
    (ha : a ≤ d) (hd : d ≤ T) :
    (∫ s in a..T, (Ici d).indicator w s) = ∫ s in d..T, w s := by
  have hI : Ioi d ∩ Ioc a T = Ioc d T := by ext s; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]; grind
  have hAE : ∀ᵐ s : ℝ ∂volume, s ≠ d := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton d : volume {d} = 0)
  calc
    _ = ∫ s in a..T, (Ioi d).indicator w s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hAE] with s hs _
      by_cases h : d ≤ s
      · have hh : d < s := lt_of_le_of_ne h (Ne.symm hs)
        simp [indicator_of_mem, h,hh]
      · have hh : ¬ d < s := fun h' => h h'.le
        simp [indicator_of_notMem, h,hh]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (ha.trans hd),intervalIntegral.integral_of_le hd,
        MeasureTheory.integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hI]

/-- The tested real-root Bernoulli average is an exact sum of divisor-row
integrals. Each row starts at its positive integer divisor. -/
theorem rootBernoulli_integral_rows (T : ℝ) (hT : 1 ≤ T) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ s in (1 : ℝ)..T, rootBernoulliNormalized s*w s) =
      ∑ j ∈ Finset.range ⌊T⌋₊,
        ∫ s in ((j+1 : ℕ) : ℝ)..T,
          (-((j+1 : ℕ) : ℝ)*periodicB₂ (s^2/((j+1 : ℕ) : ℝ)))/(s*Real.sqrt s)*w s := by
  let I := Finset.range ⌊T⌋₊
  let d (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)
  let f (j : ℕ) (s : ℝ) :=
    (-d j*periodicB₂ (s^2/d j))/(s*Real.sqrt s)*w s
  let g (j : ℕ) := (Ici (d j)).indicator (f j)
  have hd₁ (j : ℕ) : 1 ≤ d j := by dsimp only [d]; exact_mod_cast (Nat.succ_pos j)
  have hdT (j : ℕ) (hj : j ∈ I) : d j ≤ T := by
    have hn : j+1 ≤ ⌊T⌋₊ := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    exact (show d j ≤ (⌊T⌋₊ : ℝ) by dsimp only [d]; exact_mod_cast hn).trans
      (Nat.floor_le (by linarith))
  have hg (j : ℕ) (_ : j ∈ I) : IntervalIntegrable (g j) volume 1 T := by
    have hcont : ContinuousOn (f j) (Icc 1 T) := by
      have hp : Continuous (fun s => -d j*periodicB₂ (s^2/d j)) :=
        continuous_const.mul (periodicB₂_continuous.comp ((continuous_id.pow 2).div_const (d j)))
      refine (hp.continuousOn.div (continuous_id.mul Real.continuous_sqrt).continuousOn ?_).mul
        hw.continuousOn
      intro x hx
      have hxpos : 0 < x := zero_lt_one.trans_le hx.1
      exact mul_ne_zero hxpos.ne' (Real.sqrt_pos.2 hxpos).ne'
    rw [intervalIntegrable_iff, uIoc_of_le hT]
    exact ((hcont.intervalIntegrable_of_Icc hT).1).indicator measurableSet_Ici
  have hpoint (s : ℝ) (hs : s ∈ uIcc 1 T) :
      rootBernoulliNormalized s*w s = ∑ j ∈ I, g j s := by
    rw [uIcc_of_le hT] at hs
    have hs₀ : 0 ≤ s := by linarith [hs.1]
    have hsub : Finset.range ⌊s⌋₊ ⊆ I := Finset.range_mono (Nat.floor_mono hs.2)
    rw [← Finset.sum_subset hsub]
    · unfold rootBernoulliNormalized rootBernoulli
      rw [← Finset.sum_neg_distrib,Finset.sum_div,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hs' : d j ≤ s := (show d j ≤ (⌊s⌋₊ : ℝ) by
        dsimp only [d]
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (Nat.floor_le hs₀)
      rw [show g j s = f j s from indicator_of_mem hs' _]
      simp only [f,d,neg_mul]
    · intro j _ hj
      have hs' : ¬ d j ≤ s := by
        intro h
        apply hj
        apply Finset.mem_range.2
        exact (Nat.le_floor_iff hs₀).2 h
      exact indicator_of_notMem hs' _
  calc
    _ = ∫ s in (1 : ℝ)..T, ∑ j ∈ I, g j s := intervalIntegral.integral_congr hpoint
    _ = ∑ j ∈ I, ∫ s in (1 : ℝ)..T, g j s := intervalIntegral.integral_finsetSum hg
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact integral_indicator_above (hd₁ j) (hdT j hj)

end

end MO375739

end

section

open MeasureTheory Set
open scoped BigOperators Interval

namespace MO375739

noncomputable section

def divisorRowAmplitude (d s : ℝ) : ℝ := d/(s*Real.sqrt s)

def reciprocalRowIntegral (d a b l r : ℝ) : ℝ :=
  ∫ s in l..r, divisorRowAmplitude d s * Real.cos (a*s^2+b*s)

theorem divisorRowAmplitude_nonneg (d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    0 ≤ divisorRowAmplitude d s := by unfold divisorRowAmplitude; positivity

theorem divisorRowAmplitude_le (d l s : ℝ) (hd : 0 ≤ d) (hl : 0 < l) (hs : l ≤ s) :
    divisorRowAmplitude d s ≤ divisorRowAmplitude d l := by
  unfold divisorRowAmplitude
  exact div_le_div_of_nonneg_left hd (by positivity) <|
    mul_le_mul hs (Real.sqrt_le_sqrt hs) (by positivity) (hl.le.trans hs)

theorem divisorRowAmplitude_self (d : ℝ) (hd : 0 < d) :
    divisorRowAmplitude d d = 1/Real.sqrt d := by
  unfold divisorRowAmplitude
  field_simp [hd.ne', (Real.sqrt_pos.2 hd).ne']

theorem divisorRowAmplitude_continuousOn (d l r : ℝ) (hl : 0 < l) :
    ContinuousOn (divisorRowAmplitude d) (Icc l r) :=
  continuousOn_const.div (continuous_id.mul Real.continuous_sqrt).continuousOn
    (fun _ hs => mul_ne_zero (hl.trans_le hs.1).ne' (Real.sqrt_pos.2 (hl.trans_le hs.1)).ne')

theorem reciprocalRowIntegral_bound (d a b l r : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hl : 0 < l) (hlr : l ≤ r) (hslope : 0 < 2*a*l+b) :
    |reciprocalRowIntegral d a b l r| ≤ 2*divisorRowAmplitude d l/(2*a*l+b) := by
  let p (s : ℝ) := 2*a*s+b
  let q (s : ℝ) := (s*Real.sqrt s)*p s
  let q' (s : ℝ) := (Real.sqrt s+s/(2*Real.sqrt s))*p s+(s*Real.sqrt s)*(2*a)
  let u (s : ℝ) := d/q s
  let u' (s : ℝ) := -(d*q' s)/q s^2
  let v (s : ℝ) := Real.sin (a*s^2+b*s)
  let v' (s : ℝ) := Real.cos (a*s^2+b*s)*p s
  have hs (s : ℝ) (hx : s ∈ Icc l r) : 0 < s := hl.trans_le hx.1
  have hp (s : ℝ) (hx : s ∈ Icc l r) : 0 < p s := by
    dsimp only [p]
    have hm := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 2*a by positivity)
    linarith
  have hq (s : ℝ) (hx : s ∈ Icc l r) : 0 < q s :=
    mul_pos (mul_pos (hs s hx) (Real.sqrt_pos.2 (hs s hx))) (hp s hx)
  have hq' (s : ℝ) (hx : s ∈ Icc l r) : 0 ≤ q' s := by
    unfold q'
    have := hs s hx
    have := hp s hx
    positivity
  have hdp (s : ℝ) : HasDerivAt p (2*a) s := by
    simpa only [p,id_eq,mul_one] using (((hasDerivAt_id s).const_mul (2*a)).add_const b)
  have hdu (s : ℝ) (hx : s ∈ Icc l r) : HasDerivAt u (u' s) s := by
    have hprod : HasDerivAt (fun x : ℝ => x*Real.sqrt x)
        (Real.sqrt s+s/(2*Real.sqrt s)) s := by
      change HasDerivAt (id * Real.sqrt) _ s
      simpa only [id_eq,one_mul,div_eq_mul_inv] using
        (hasDerivAt_id s).mul (Real.hasDerivAt_sqrt (hs s hx).ne')
    have hder : HasDerivAt q (q' s) s := hprod.mul (hdp s)
    simpa only [u,u',zero_mul,zero_sub] using
      (hasDerivAt_const s d).fun_div hder (hq s hx).ne'
  have hdv (s : ℝ) (_ : s ∈ Icc l r) : HasDerivAt v (v' s) s := by
    have hpow : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
      change HasDerivAt (id^2) (2*s) s
      simpa only [id_eq,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_one] using
        (hasDerivAt_id s).pow 2
    have he : a*(2*s)+b*1 = p s := by unfold p; ring
    simpa only [v,v',he,id_eq] using
      ((hpow.const_mul a).fun_add ((hasDerivAt_id s).const_mul b)).sin
  have hu' : IntervalIntegrable u' volume l r := by
    have hpc : Continuous p := by unfold p; fun_prop
    have hqc : Continuous q := by unfold q; fun_prop
    have hroot : Continuous (fun x : ℝ => 2*Real.sqrt x) := by fun_prop
    have hden : ContinuousOn (fun x : ℝ => x/(2*Real.sqrt x)) (Icc l r) :=
      continuous_id.continuousOn.div hroot.continuousOn
        (fun x hx => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hs x hx)).ne')
    have hq'c : ContinuousOn q' (Icc l r) :=
      ((Real.continuous_sqrt.continuousOn.add hden).mul hpc.continuousOn).add
        ((continuous_id.mul Real.continuous_sqrt).continuousOn.mul continuousOn_const)
    exact (((continuousOn_const.mul hq'c).neg).div (hqc.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hq x hx).ne')).intervalIntegrable_of_Icc hlr
  have hv' : IntervalIntegrable v' volume l r := by
    exact (by unfold v' p; fun_prop : Continuous v').intervalIntegrable l r
  have hbnd := abs_integral_mul_deriv_le l r hlr hdu hdv hu' hv'
    (fun x hx => div_nonneg hd (hq x hx).le)
    (fun x hx => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hd (hq' x hx)))
      (sq_nonneg (q x))) (fun x _ => Real.abs_sin_le_one _)
  have he : (∫ x in l..r, u x*v' x) = reciprocalRowIntegral d a b l r := by
    unfold reciprocalRowIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlr] at hx
    have h₀ := (hs x hx).ne'
    have h₁ := (hp x hx).ne'
    have h₂ := (Real.sqrt_pos.2 (hs x hx)).ne'
    dsimp only [u,v',q,divisorRowAmplitude]
    field_simp
  rw [he] at hbnd
  refine hbnd.trans_eq ?_
  dsimp only [u,q,p,divisorRowAmplitude]
  rw [div_mul_eq_div_div, mul_div_assoc]

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

def bernoulliCosCoefficient (j : ℕ) : ℝ := 1/(Real.pi^2*((j+1 : ℕ) : ℝ)^2)

theorem bernoulliCosCoefficient_nonneg (j : ℕ) : 0 ≤ bernoulliCosCoefficient j := by
  unfold bernoulliCosCoefficient
  positivity

theorem bernoulliCosCoefficient_summable : Summable bernoulliCosCoefficient := by
  have h : Summable (fun j : ℕ => 1/(j : ℝ)^2) := by
    simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have h' := (summable_nat_add_iff 1).2 h
  refine (h'.mul_left (1/Real.pi^2)).congr fun j => ?_
  simp only [bernoulliCosCoefficient,one_div_mul_one_div]

theorem periodicB₂_hasSum_positive (x : ℝ) :
    HasSum (fun j : ℕ => bernoulliCosCoefficient j *
      Real.cos (2*Real.pi*((j+1 : ℕ) : ℝ)*x)) (periodicB₂ x) := by
  have h := ((periodicB₂_hasSum x).mul_left (1/Real.pi^2))
  have h' : HasSum (fun k : ℕ => (1/Real.pi^2)*(1/(k : ℝ)^2*Real.cos (2*Real.pi*k*x)))
      (periodicB₂ x) := by
    have he : (1/Real.pi^2)*(Real.pi^2*periodicB₂ x) = periodicB₂ x := by
      field_simp [Real.pi_ne_zero]
    rw [he] at h
    exact h
  have hh := (hasSum_nat_add_iff' 1).2 (by
    simpa only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),div_zero,
      zero_mul,mul_zero,add_zero] using h' :
    HasSum (fun k : ℕ => (1/Real.pi^2)*(1/(k : ℝ)^2*Real.cos (2*Real.pi*k*x)))
      (periodicB₂ x + ∑ k ∈ Finset.range 1,
        (1/Real.pi^2)*(1/(k : ℝ)^2*Real.cos (2*Real.pi*k*x))))
  simpa only [bernoulliCosCoefficient,← mul_assoc,one_div_mul_one_div,add_sub_cancel_right] using hh

def bernoulliTestRow (d T : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ s in d..T, divisorRowAmplitude d s*periodicB₂ (s^2/d)*w s

def cosineTestRow (d T : ℝ) (w : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in d..T, divisorRowAmplitude d s * Real.cos (2*Real.pi*((j+1 : ℕ) : ℝ)*(s^2/d)) * w s

/-- At a fixed row, the partial Fourier sums can be integrated before
taking their limit, with summable domination on the finite interval. -/
theorem bernoulliTestRow_hasSum (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) (w : ℝ → ℝ)
    (hw : Continuous w) (hw₁ : ∀ s, |w s| ≤ 1) :
    HasSum (fun j => bernoulliCosCoefficient j*cosineTestRow d T w j)
      (bernoulliTestRow d T w) := by
  let P (j : ℕ) (s : ℝ) := Real.cos (2*Real.pi*((j+1 : ℕ) : ℝ)*(s^2/d))
  let f (j : ℕ) (s : ℝ) := bernoulliCosCoefficient j*(divisorRowAmplitude d s*P j s*w s)
  let b (j : ℕ) := bernoulliCosCoefficient j*divisorRowAmplitude d d
  have hf (j : ℕ) : Measurable (f j) := by
    have hA : Measurable (divisorRowAmplitude d) :=
      measurable_const.div (continuous_id.mul Real.continuous_sqrt).measurable
    exact measurable_const.mul ((hA.mul (by unfold P; fun_prop)).mul hw.measurable)
  have hb : Summable b := bernoulliCosCoefficient_summable.mul_right _
  have hmain : HasSum (fun j => ∫ s in d..T, f j s) (bernoulliTestRow d T w) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => b j)
    · exact fun j => (hf j).aestronglyMeasurable
    · intro j
      filter_upwards with s hs
      have hh := uIoc_subset_uIcc hs
      rw [uIcc_of_le hT] at hh
      have hA := divisorRowAmplitude_nonneg d s hd.le (hd.le.trans hh.1)
      have hA' := divisorRowAmplitude_le d d s hd.le hd hh.1
      change ‖f j s‖ ≤ b j
      rw [Real.norm_eq_abs]
      simp only [f,abs_mul,abs_of_nonneg (bernoulliCosCoefficient_nonneg j),abs_of_nonneg hA]
      have hP : |P j s| ≤ 1 := Real.abs_cos_le_one _
      have h := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (bernoulliCosCoefficient_nonneg j) hA)
          (abs_nonneg (P j s))) (hw₁ s)
      rw [← mul_assoc,← mul_assoc]
      exact h.trans <| (mul_le_of_le_one_right
        (mul_nonneg (bernoulliCosCoefficient_nonneg j) hA) hP).trans <|
          mul_le_mul_of_nonneg_left hA' (bernoulliCosCoefficient_nonneg j)
    · exact Eventually.of_forall fun _ _ => hb
    · exact intervalIntegrable_const
    · filter_upwards with s _
      have hh := (((periodicB₂_hasSum_positive (s^2/d)).mul_left
        (divisorRowAmplitude d s)).mul_right (w s))
      simpa only [f,P,mul_assoc,mul_left_comm (divisorRowAmplitude d s)] using hh
  refine hmain.congr_fun fun j => ?_
  exact (intervalIntegral.integral_const_mul _ _).symm

theorem bernoulliTestRow_bound (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) (w : ℝ → ℝ)
    (hw : Continuous w) (hw₁ : ∀ s, |w s| ≤ 1) (B : ℝ)
    (h : ∀ j, |cosineTestRow d T w j| ≤ B) :
    |bernoulliTestRow d T w| ≤ (∑' j, bernoulliCosCoefficient j)*B := by
  have hsum := bernoulliTestRow_hasSum d T hd hT w hw hw₁
  have hnorm (j : ℕ) : ‖bernoulliCosCoefficient j*cosineTestRow d T w j‖ ≤
      bernoulliCosCoefficient j*B := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bernoulliCosCoefficient_nonneg j)]
    exact mul_le_mul_of_nonneg_left (h j) (bernoulliCosCoefficient_nonneg j)
  have hB := bernoulliCosCoefficient_summable.mul_right B
  have hn := hB.of_nonneg_of_le (fun j => norm_nonneg (_ : ℝ)) hnorm
  rw [← Real.norm_eq_abs,← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hn).trans (by
    rw [← tsum_mul_right]
    exact hn.tsum_le_tsum hnorm hB)

theorem rootBernoulli_test_integral (T : ℝ) (hT : 1 ≤ T) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ s in (1 : ℝ)..T, rootBernoulliNormalized s*w s) =
      -∑ j ∈ Finset.range ⌊T⌋₊, bernoulliTestRow ((j+1 : ℕ) : ℝ) T w := by
  rw [rootBernoulli_integral_rows T hT w hw,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold bernoulliTestRow
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s _
  unfold divisorRowAmplitude
  ring

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

theorem inverseSqrtSum_le (m : ℕ) :
    (∑ j ∈ Finset.range m, 1/Real.sqrt ((j+1 : ℕ) : ℝ)) ≤ 2*Real.sqrt (m : ℝ) := by
  have hstep (n : ℕ) :
      1/Real.sqrt ((n+1 : ℕ) : ℝ) ≤
        2*(Real.sqrt ((n+1 : ℕ) : ℝ)-Real.sqrt (n : ℝ)) := by
    let x := Real.sqrt ((n+1 : ℕ) : ℝ)
    let y := Real.sqrt (n : ℝ)
    have hx : 0 < x := by dsimp only [x]; positivity
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    have hxy : y ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hh : (x-y)*(x+y) = 1 := by
      have h₁ : x^2 = (n : ℝ)+1 := by
        dsimp only [x]
        rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_succ]
      have h₂ : y^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith
    apply (div_le_iff₀ hx).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep m]

theorem bernoulliMeanRow_bound (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) :
    |bernoulliTestRow d T (fun _ => 1)| ≤
      ((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi)))/Real.sqrt d := by
  have h (j : ℕ) : |cosineTestRow d T (fun _ => 1) j| ≤ (2/(4*Real.pi))/Real.sqrt d := by
    let k : ℝ := ((j+1 : ℕ) : ℝ)
    let a := 2*Real.pi*k/d
    have hk : 1 ≤ k := by dsimp only [k]; exact_mod_cast Nat.succ_pos j
    have hk₀ : 0 < k := by linarith
    have ha : 0 ≤ a := by unfold a; positivity
    have hp : 2*a*d+0 = (4*Real.pi)*k := by
      dsimp only [a]
      field_simp
      ring
    have hp₀ : 0 < 2*a*d+0 := by rw [hp]; positivity
    have he : cosineTestRow d T (fun _ => 1) j = reciprocalRowIntegral d a 0 d T := by
      unfold cosineTestRow reciprocalRowIntegral
      apply intervalIntegral.integral_congr
      intro s _
      simp only [mul_one,zero_mul,add_zero]
      rw [show 2*Real.pi*((j+1 : ℕ) : ℝ)*(s^2/d) = a*s^2 by dsimp only [a,k]; ring]
    rw [he]
    refine (reciprocalRowIntegral_bound d a 0 d T hd.le ha hd hT hp₀).trans ?_
    rw [divisorRowAmplitude_self d hd,hp]
    calc
      _ ≤ 2*(1/Real.sqrt d)/(4*Real.pi) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_right (by positivity) hk)
      _ = _ := by ring
  have hb := bernoulliTestRow_bound d T hd hT (fun _ => 1) continuous_const
    (fun _ => by norm_num) _ h
  exact hb.trans_eq (by ring)

theorem rootBernoulliMean_bound (T : ℝ) (hT : 1 ≤ T) :
    |∫ s in (1 : ℝ)..T, rootBernoulliNormalized s| ≤
      (2*((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi))))*Real.sqrt T := by
  let C := (∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi))
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg bernoulliCosCoefficient_nonneg) (by positivity)
  have he := rootBernoulli_test_integral T hT (fun _ => 1) continuous_const
  simp only [mul_one] at he
  rw [he,abs_neg]
  calc
    _ ≤ ∑ j ∈ Finset.range ⌊T⌋₊, |bernoulliTestRow ((j+1 : ℕ) : ℝ) T (fun _ => 1)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ Finset.range ⌊T⌋₊, C*(1/Real.sqrt ((j+1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h₁ : ((j+1 : ℕ) : ℝ) ≤ T :=
        (show ((j+1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (Nat.floor_le (by linarith))
      rw [mul_one_div]
      exact bernoulliMeanRow_bound _ _ (by positivity) h₁
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hroot := Real.sqrt_le_sqrt (Nat.floor_le (show 0 ≤ T by linarith))
      have h₃ : C* (∑ j ∈ Finset.range ⌊T⌋₊, 1/Real.sqrt ((j+1 : ℕ) : ℝ)) ≤
          C*(2*Real.sqrt T) := mul_le_mul_of_nonneg_left
          ((inverseSqrtSum_le ⌊T⌋₊).trans (mul_le_mul_of_nonneg_left hroot (by norm_num))) hC
      convert h₃ using 1
      ring

theorem rootBernoulli_mean_zero :
    Tendsto (fun T : ℝ => (∫ s in (1 : ℝ)..T, rootBernoulliNormalized s)/T) atTop (𝓝 0) := by
  let C := 2*((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi)))
  have ht : Tendsto (fun T : ℝ => C/Real.sqrt T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT' : 0 < T := zero_lt_one.trans_le hT
  rw [abs_div,abs_of_pos hT']
  refine (div_le_div_of_nonneg_right (rootBernoulliMean_bound T hT) hT'.le).trans_eq ?_
  change C*Real.sqrt T/T = C/Real.sqrt T
  field_simp [hT'.ne', (Real.sqrt_pos.2 hT').ne']
  rw [Real.sq_sqrt hT'.le]

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

def rowResonance (d T : ℝ) : ℝ :=
  reciprocalRowIntegral d (2*Real.pi/d) (-4*Real.pi) d T

private theorem cosineRow_nonstationary (d T a b : ℝ) (hd : 0 < d) (hT : d ≤ T)
    (ha : 0 ≤ a) (hb : 4*Real.pi ≤ 2*a*d+b) :
    |reciprocalRowIntegral d a b d T| ≤ (2/(4*Real.pi))/Real.sqrt d := by
  have hh : 0 < 2*a*d+b := (show 0 < 4*Real.pi by positivity).trans_le hb
  refine (reciprocalRowIntegral_bound d a b d T hd.le ha hd hT hh).trans ?_
  rw [divisorRowAmplitude_self d hd]
  calc
    _ ≤ 2*(1/Real.sqrt d)/(4*Real.pi) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hb
    _ = _ := by ring

theorem cosineTestRow_product (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) (j : ℕ) :
    cosineTestRow d T (fun s => Real.cos (4*Real.pi*s)) j =
      (reciprocalRowIntegral d (2*Real.pi*((j+1 : ℕ) : ℝ)/d) (-4*Real.pi) d T +
       reciprocalRowIntegral d (2*Real.pi*((j+1 : ℕ) : ℝ)/d) (4*Real.pi) d T)/2 := by
  let a := 2*Real.pi*((j+1 : ℕ) : ℝ)/d
  let g (s : ℝ) := divisorRowAmplitude d s*Real.cos (a*s^2+(-4*Real.pi)*s)
  let f (s : ℝ) := divisorRowAmplitude d s*Real.cos (a*s^2+(4*Real.pi)*s)
  have hA := divisorRowAmplitude_continuousOn d d T hd
  have hg : IntervalIntegrable g volume d T :=
    (hA.mul (by fun_prop : Continuous (fun s : ℝ => Real.cos (a*s^2+(-4*Real.pi)*s))).continuousOn
      ).intervalIntegrable_of_Icc hT
  have hf : IntervalIntegrable f volume d T :=
    (hA.mul (by fun_prop : Continuous (fun s : ℝ => Real.cos (a*s^2+(4*Real.pi)*s))).continuousOn
      ).intervalIntegrable_of_Icc hT
  change (∫ s in d..T, divisorRowAmplitude d s *
      Real.cos (2*Real.pi*((j+1 : ℕ) : ℝ)*(s^2/d)) * Real.cos (4*Real.pi*s)) =
    ((∫ s in d..T, g s)+(∫ s in d..T, f s))/2
  rw [← intervalIntegral.integral_add hg hf,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show 2*Real.pi*((j+1 : ℕ) : ℝ)*(s^2/d) = a*s^2 by unfold a; ring]
  have h := Real.two_mul_cos_mul_cos (a*s^2) (4*Real.pi*s)
  dsimp only [g,f]
  rw [show a*s^2+(-4*Real.pi)*s = a*s^2-4*Real.pi*s by ring]
  linear_combination (divisorRowAmplitude d s/2)*h

theorem bernoulliCorrelationRow_bound (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) :
    |bernoulliTestRow d T (fun s => Real.cos (4*Real.pi*s)) -
      (bernoulliCosCoefficient 0/2)*rowResonance d T| ≤
      ((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi)))/Real.sqrt d := by
  let B := (2/(4*Real.pi))/Real.sqrt d
  let a (j : ℕ) := 2*Real.pi*((j+1 : ℕ) : ℝ)/d
  let w (s : ℝ) := Real.cos (4*Real.pi*s)
  let p (j : ℕ) := reciprocalRowIntegral d (a j) (4*Real.pi) d T
  let q (j : ℕ) := reciprocalRowIntegral d (a j) (-4*Real.pi) d T
  let Q := (bernoulliCosCoefficient 0/2)*rowResonance d T
  have ha (j : ℕ) : 0 ≤ a j := by unfold a; positivity
  have hp (j : ℕ) : |p j| ≤ B := by
    apply cosineRow_nonstationary d T _ _ hd hT (ha j)
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ha j)) hd.le]
  have hq (j : ℕ) (hj : j ≠ 0) : |q j| ≤ B := by
    apply cosineRow_nonstationary d T _ _ hd hT (ha j)
    have hk : (2 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ j+1 by omega)
    have he : 2*a j*d+(-4*Real.pi) = (4*Real.pi)*(((j+1 : ℕ) : ℝ)-1) := by
      unfold a
      field_simp
      ring
    rw [he]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hdecomp (j : ℕ) : cosineTestRow d T w j = (q j+p j)/2 :=
    cosineTestRow_product d T hd hT j
  let g (j : ℕ) := bernoulliCosCoefficient j*cosineTestRow d T w j -
    (if j = 0 then Q else 0)
  have hsum : HasSum g (bernoulliTestRow d T w-Q) :=
    (bernoulliTestRow_hasSum d T hd hT w (by unfold w; fun_prop)
      (fun _ => Real.abs_cos_le_one _)).sub (hasSum_ite_eq (0 : ℕ) Q)
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (j : ℕ) : ‖g j‖ ≤ bernoulliCosCoefficient j*B := by
    rw [Real.norm_eq_abs]
    by_cases hj : j = 0
    · subst j
      have hq₀ : q 0 = rowResonance d T := by simp [q,a,rowResonance]
      have he : g 0 = bernoulliCosCoefficient 0*(p 0/2) := by
        simp only [g,hdecomp,if_true,Q,hq₀]
        ring
      rw [he,abs_mul,abs_of_nonneg (bernoulliCosCoefficient_nonneg 0),abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (by linarith [hp 0]) (bernoulliCosCoefficient_nonneg 0)
    · simp only [g,hdecomp,if_neg hj,sub_zero,abs_mul,
        abs_of_nonneg (bernoulliCosCoefficient_nonneg j),abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(abs_add_le (q j) (p j)).trans (add_le_add (hq j hj) (hp j))])
        (bernoulliCosCoefficient_nonneg j)
  have hs := bernoulliCosCoefficient_summable.mul_right B
  have hn := hs.of_nonneg_of_le (fun j => norm_nonneg (g j)) hbound
  change |bernoulliTestRow d T w-Q| ≤ _
  rw [← Real.norm_eq_abs,← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hbound hs).trans_eq ?_)
  rw [tsum_mul_right]
  unfold B
  ring

def rootBernoulliCorrelation (T : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..T, rootBernoulliNormalized s * (-Real.cos (4*Real.pi*s))

theorem rootBernoulli_correlation_decomposition (T : ℝ) (hT : 1 ≤ T) :
    |rootBernoulliCorrelation T -
      (bernoulliCosCoefficient 0/2)*(∑ j ∈ Finset.range ⌊T⌋₊, rowResonance ((j+1 : ℕ) : ℝ) T)| ≤
      (2*((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi))))*Real.sqrt T := by
  let w (s : ℝ) := Real.cos (4*Real.pi*s)
  let C := (∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi))
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg bernoulliCosCoefficient_nonneg) (by positivity)
  have he : rootBernoulliCorrelation T =
      ∑ j ∈ Finset.range ⌊T⌋₊, bernoulliTestRow ((j+1 : ℕ) : ℝ) T w := by
    change (∫ s in (1 : ℝ)..T, rootBernoulliNormalized s * (-w s)) = _
    simp only [mul_neg,intervalIntegral.integral_neg,
      rootBernoulli_test_integral T hT w (by unfold w; fun_prop),neg_neg]
  rw [he,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range ⌊T⌋₊, C*(1/Real.sqrt ((j+1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h₁ : ((j+1 : ℕ) : ℝ) ≤ T :=
        (show ((j+1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (Nat.floor_le (by linarith))
      rw [mul_one_div]
      exact bernoulliCorrelationRow_bound _ _ (by positivity) h₁
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hroot := Real.sqrt_le_sqrt (Nat.floor_le (show 0 ≤ T by linarith))
      have h₃ : C*(∑ j ∈ Finset.range ⌊T⌋₊, 1/Real.sqrt ((j+1 : ℕ) : ℝ)) ≤
          C*(2*Real.sqrt T) := mul_le_mul_of_nonneg_left
          ((inverseSqrtSum_le ⌊T⌋₊).trans (mul_le_mul_of_nonneg_left hroot (by norm_num))) hC
      convert h₃ using 1
      ring

end

end MO375739

end

section

open MeasureTheory Set
open scoped BigOperators Interval

namespace MO375739

noncomputable section

def resonanceCutoff : ℝ := Real.sqrt (1/Real.pi)

theorem resonanceCutoff_pos : 0 < resonanceCutoff := by unfold resonanceCutoff; positivity

private theorem resonanceCutoff_square : Real.pi*resonanceCutoff^2 = 1 := by
  unfold resonanceCutoff
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]

private theorem fresnel_head_bound :
    3*resonanceCutoff/5 ≤ ∫ x in (0 : ℝ)..resonanceCutoff, Real.cos (2*Real.pi*x^2) := by
  let A := resonanceCutoff
  have hpoly : Real.pi^2*A^5 = A := calc
    _ = A*(Real.pi*A^2)^2 := by ring
    _ = _ := by rw [resonanceCutoff_square]; ring
  have hc : Continuous (fun x : ℝ => Real.cos (2*Real.pi*x^2)) := by fun_prop
  have hpow : Continuous (fun x : ℝ => 2*Real.pi^2*x^4) := by fun_prop
  have he (x : ℝ) : 1-2*Real.pi^2*x^4 ≤ Real.cos (2*Real.pi*x^2) := by
    have hh := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*x^2)
    convert hh using 1
    ring
  have hh : (∫ x in (0 : ℝ)..A, 1-2*Real.pi^2*x^4) ≤
      ∫ x in (0 : ℝ)..A, Real.cos (2*Real.pi*x^2) :=
    intervalIntegral.integral_mono resonanceCutoff_pos.le
      ((continuous_const.sub hpow).intervalIntegrable 0 A) (hc.intervalIntegrable 0 A) he
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hpow.intervalIntegrable 0 A),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow] at hh
  norm_num [smul_eq_mul] at hh
  linarith only [hh,hpoly]

private theorem rowResonance_integrable {d l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    IntervalIntegrable (fun s : ℝ => divisorRowAmplitude d s *
      Real.cos ((2*Real.pi/d)*s^2+(-4*Real.pi)*s)) volume l r :=
  ((divisorRowAmplitude_continuousOn d l r hl).mul
    (by fun_prop : Continuous (fun s : ℝ => Real.cos ((2*Real.pi/d)*s^2+(-4*Real.pi)*s))).continuousOn
    ).intervalIntegrable_of_Icc hlr

private theorem resonance_tail (d T : ℝ) (hd : 0 < d)
    (hT : d+resonanceCutoff*Real.sqrt d ≤ T) :
    |reciprocalRowIntegral d (2*Real.pi/d) (-4*Real.pi)
       (d+resonanceCutoff*Real.sqrt d) T| ≤ resonanceCutoff/2 := by
  let A := resonanceCutoff
  let r := Real.sqrt d
  let l := d+A*r
  have hA : 0 < A := resonanceCutoff_pos
  have hr : 0 < r := Real.sqrt_pos.2 hd
  have hr₂ : r^2 = d := Real.sq_sqrt hd.le
  have hdl : d ≤ l := by dsimp only [l]; linarith [mul_pos hA hr]
  have hl : 0 < l := hd.trans_le hdl
  have hep : 2*(2*Real.pi/d)*l+(-4*Real.pi) = 4*Real.pi*A/r := by
    dsimp only [l]
    field_simp [hr.ne',hd.ne']
    nlinarith [congrArg (fun x : ℝ => Real.pi*A*x) hr₂]
  have hp : 0 < 2*(2*Real.pi/d)*l+(-4*Real.pi) := by rw [hep]; positivity
  refine (reciprocalRowIntegral_bound d (2*Real.pi/d) (-4*Real.pi) l T hd.le
    (by positivity) hl hT hp).trans ?_
  rw [hep]
  calc
    _ ≤ 2*(1/r)/(4*Real.pi*A/r) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (divisorRowAmplitude_le d d l hd.le hd hdl).trans_eq (divisorRowAmplitude_self d hd)
    _ = A/2 := by
      field_simp [hr.ne',hA.ne',Real.pi_ne_zero]
      nlinarith [resonanceCutoff_square]

private theorem resonance_head_abs (d T : ℝ) (hd : 0 < d) (hT : d ≤ T)
    (hhead : T ≤ d+resonanceCutoff*Real.sqrt d) : |rowResonance d T| ≤ resonanceCutoff := by
  have hr := Real.sqrt_pos.2 hd
  have hI : |rowResonance d T| ≤ (1/Real.sqrt d)*(T-d) := by
    unfold rowResonance reciprocalRowIntegral
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := d) (b := T) (C := 1/Real.sqrt d)
      (f := fun x => divisorRowAmplitude d x*Real.cos ((2*Real.pi/d)*x^2+(-4*Real.pi)*x))
      (fun x hx => by
        rw [uIoc_of_le hT] at hx
        rw [Real.norm_eq_abs,abs_mul,
          abs_of_nonneg (divisorRowAmplitude_nonneg d x hd.le (hd.le.trans hx.1.le))]
        exact (mul_le_of_le_one_right
          (divisorRowAmplitude_nonneg d x hd.le (hd.le.trans hx.1.le)) (Real.abs_cos_le_one _)).trans
          ((divisorRowAmplitude_le d d x hd.le hd hx.1.le).trans_eq (divisorRowAmplitude_self d hd)))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT)] using hh
  refine hI.trans ?_
  calc
    _ ≤ (1/Real.sqrt d)*(resonanceCutoff*Real.sqrt d) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp [hr.ne']

private theorem resonance_split (d T : ℝ) (hd : 0 < d)
    (hT : d+resonanceCutoff*Real.sqrt d ≤ T) :
    rowResonance d T =
      rowResonance d (d+resonanceCutoff*Real.sqrt d) +
      reciprocalRowIntegral d (2*Real.pi/d) (-4*Real.pi) (d+resonanceCutoff*Real.sqrt d) T := by
  have hl : d ≤ d+resonanceCutoff*Real.sqrt d := by
    linarith [mul_nonneg resonanceCutoff_pos.le (Real.sqrt_nonneg d)]
  exact (intervalIntegral.integral_add_adjacent_intervals (rowResonance_integrable hd hl)
    (rowResonance_integrable (hd.trans_le hl) hT)).symm

theorem rowResonance_uniform (d T : ℝ) (hd : 0 < d) (hT : d ≤ T) :
    |rowResonance d T| ≤ 3*resonanceCutoff/2 := by
  by_cases h : T ≤ d+resonanceCutoff*Real.sqrt d
  · exact (resonance_head_abs d T hd hT h).trans (by linarith [resonanceCutoff_pos])
  · have hl : d ≤ d+resonanceCutoff*Real.sqrt d := by
      linarith [mul_nonneg resonanceCutoff_pos.le (Real.sqrt_nonneg d)]
    rw [resonance_split d T hd (le_of_not_ge h)]
    exact (abs_add_le _ _).trans (by
      linarith [resonance_head_abs d _ hd hl le_rfl, resonance_tail d T hd (le_of_not_ge h)])

private theorem resonance_head_comparison (d : ℕ) (hd : 0 < d)
    (hD : (100*resonanceCutoff)^2 ≤ (d : ℝ)) :
    resonanceCutoff/20 ≤ rowResonance d ((d : ℝ)+resonanceCutoff*Real.sqrt (d : ℝ)) -
      (∫ x in (0 : ℝ)..resonanceCutoff, Real.cos (2*Real.pi*x^2)) + resonanceCutoff/10 := by
  let D : ℝ := d
  let r := Real.sqrt D
  let A := resonanceCutoff
  let e := D+A*r
  have hD₀ : 0 < D := by dsimp only [D]; exact_mod_cast hd
  have hr : 0 < r := Real.sqrt_pos.2 hD₀
  have hr₂ : r^2 = D := Real.sq_sqrt hD₀.le
  have hA : 0 < A := resonanceCutoff_pos
  have he : D ≤ e := by dsimp only [e]; linarith [mul_pos hA hr]
  have hsmall : 100*A ≤ r := Real.le_sqrt_of_sq_le hD
  let f (s : ℝ) := Real.cos (2*Real.pi*(s-D)^2/D)
  have hf : Continuous f := by unfold f; fun_prop
  have hscaled : (∫ s in D..e, (1/r)*f s) = ∫ x in (0 : ℝ)..A, Real.cos (2*Real.pi*x^2) := by
    have heq : (∫ s in D..e, f s) = r*(∫ x in (0 : ℝ)..A, Real.cos (2*Real.pi*x^2)) := by
      rw [show (∫ s in D..e, f s) = r * (∫ x in (0 : ℝ)..A, f (D+r*x)) by
        simpa only [smul_eq_mul,mul_zero,add_zero,e,mul_comm r A] using
          (intervalIntegral.smul_integral_comp_add_mul (f := f) (a := 0) (b := A) r D).symm]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [f]
      congr 1
      rw [add_sub_cancel_left, mul_pow,hr₂]
      field_simp
    rw [intervalIntegral.integral_const_mul,heq]
    field_simp [hr.ne']
  have hamp (s : ℝ) (hs : s ∈ Icc D e) : |divisorRowAmplitude D s-1/r| ≤ (1/20)/r := by
    have hs₀ : 0 < s := hD₀.trans_le hs.1
    have hs₁ : s ≤ (101/100)*D := by
      have hh := mul_le_mul_of_nonneg_right hsmall hr.le
      dsimp only [e] at hs
      nlinarith only [hs.2,hh,hr₂]
    have hs₂ : Real.sqrt s ≤ (101/100)*r := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith only [hs₁,hr₂,hD₀]
    have hden : s*Real.sqrt s ≤ ((101/100 : ℝ)^2)*(D*r) := by
      calc
        _ ≤ ((101/100)*D)*((101/100)*r) := mul_le_mul hs₁ hs₂ (by positivity) (by positivity)
        _ = _ := by ring
    have hlow : (19/20)/r ≤ divisorRowAmplitude D s := by
      apply (le_div_iff₀ (show 0 < s*Real.sqrt s by positivity)).2
      calc
        _ ≤ ((19/20)/r)*(((101/100 : ℝ)^2)*(D*r)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ ≤ D := by
          field_simp [hr.ne']
          nlinarith only [mul_nonneg hD₀.le hr.le]
    have hhigh := (divisorRowAmplitude_le D D s hD₀.le hD₀ hs.1).trans_eq
      (divisorRowAmplitude_self D hD₀)
    apply abs_le.2
    constructor
    · calc
        _ = (19/20)/r-1/r := by ring
        _ ≤ _ := sub_le_sub_right hlow _
    · exact (sub_nonpos.mpr hhigh).trans (by positivity)
  have hh : |(∫ s in D..e, divisorRowAmplitude D s*f s) -
       ∫ s in D..e, (1/r)*f s| ≤ A/20 := by
    have hi : IntervalIntegrable (fun s => divisorRowAmplitude D s*f s) volume D e :=
      ((divisorRowAmplitude_continuousOn D D e hD₀).mul hf.continuousOn).intervalIntegrable_of_Icc he
    have hi' : IntervalIntegrable (fun s => (1/r)*f s) volume D e :=
      (continuous_const.mul hf).intervalIntegrable D e
    rw [← intervalIntegral.integral_sub hi hi']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := D) (b := e)
      (f := fun s => divisorRowAmplitude D s*f s-(1/r)*f s) (C := (1/20)/r)
      (fun s hs => by
        have hs' := uIoc_subset_uIcc hs
        rw [uIcc_of_le he] at hs'
        rw [Real.norm_eq_abs,← sub_mul,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hamp s hs'))
    have heq : ((1/20)/r)*|e-D| = A/20 := by
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      dsimp only [e]
      field_simp [hr.ne']
      ring
    simpa only [Real.norm_eq_abs,heq] using h
  have hrow : rowResonance D e = ∫ s in D..e, divisorRowAmplitude D s*f s := by
    unfold rowResonance reciprocalRowIntegral
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [f]
    have heq : (2*Real.pi/D)*s^2+(-4*Real.pi)*s = 2*Real.pi*s^2/D-4*Real.pi*s := by ring
    rw [heq,reciprocal_row_resonance d hd s]
  rw [← hrow,hscaled] at hh
  change A/20 ≤ _
  linarith [(abs_le.mp hh).1]

theorem rowResonance_positive (d : ℕ) (hd : 0 < d) (T : ℝ)
    (hD : (100*resonanceCutoff)^2 ≤ (d : ℝ))
    (hT : (d : ℝ)+resonanceCutoff*Real.sqrt (d : ℝ) ≤ T) :
    resonanceCutoff/20 ≤ rowResonance (d : ℝ) T := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [resonance_split (d : ℝ) T hdR hT]
  linarith [resonance_head_comparison d hd hD,fresnel_head_bound,
    (abs_le.mp (resonance_tail (d : ℝ) T hdR hT)).1]

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

private theorem sum_with_middle_lower (f : ℕ → ℝ) (D k m : ℕ) (hD : D ≤ k) (hk : k ≤ m)
    (B c : ℝ) (hlo : ∀ j < m, -B ≤ f j)
    (hgood : ∀ j, D ≤ j → j < k → c ≤ f j) :
    -B*(D : ℝ)+c*((k-D : ℕ) : ℝ)-B*((m-k : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range m, f j := by
  have he : m = D+(k-D)+(m-k) := by omega
  have hfirst : -B*(D : ℝ) ≤ ∑ j ∈ Finset.range D, f j := by
    have hh := Finset.sum_le_sum (s := Finset.range D) (fun j hj =>
      hlo j ((Finset.mem_range.mp hj).trans_le (hD.trans hk)))
    simpa [nsmul_eq_mul,mul_comm] using hh
  have hmid : c*((k-D : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (k-D), f (D+j) := by
    have hh := Finset.sum_le_sum (s := Finset.range (k-D))
      (fun j hj => hgood (D+j) (Nat.le_add_right ..) (by have := Finset.mem_range.mp hj; omega))
    simpa [nsmul_eq_mul,mul_comm] using hh
  have hlast : -B*((m-k : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (m-k), f ((D+(k-D))+j) := by
    have hh := Finset.sum_le_sum (s := Finset.range (m-k))
      (fun j hj => hlo ((D+(k-D))+j) (by have := Finset.mem_range.mp hj; omega))
    simpa [nsmul_eq_mul,mul_comm] using hh
  conv_rhs =>
    rw [he,Finset.sum_range_add,Finset.sum_range_add]
  linarith only [hfirst,hmid,hlast]

theorem rowResonance_sum_eventually_lower :
    ∀ᶠ T : ℝ in atTop, (resonanceCutoff/40)*T ≤
      ∑ j ∈ Finset.range ⌊T⌋₊, rowResonance ((j+1 : ℕ) : ℝ) T := by
  let A := resonanceCutoff
  have hA : 0 < A := resonanceCutoff_pos
  obtain ⟨D,hD⟩ := exists_nat_ge ((100*A)^2)
  filter_upwards [eventually_ge_atTop (1000*((D : ℝ)+1)),eventually_ge_atTop ((100*A)^2)]
    with T hT hTs
  let m := ⌊T⌋₊
  let k := ⌊(99/100 : ℝ)*T⌋₊
  have hT₀ : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have hDm : D ≤ k := (Nat.le_floor_iff (by positivity)).2 (by linarith)
  have hkm : k ≤ m := Nat.floor_mono (by nlinarith)
  have hfloor : (m : ℝ) ≤ T := Nat.floor_le hT₀
  have hfloor' : (k : ℝ) ≤ (99/100 : ℝ)*T := Nat.floor_le (by positivity)
  have hfloor'' : (99/100 : ℝ)*T - 1 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one ((99/100 : ℝ)*T)
    linarith
  have hlag : A*Real.sqrt T ≤ T/100 := by
    have hs := Real.le_sqrt_of_sq_le hTs
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg T)
    nlinarith only [hm,Real.sq_sqrt hT₀]
  have hsum := sum_with_middle_lower (fun j => rowResonance ((j+1 : ℕ) : ℝ) T)
    D k m hDm hkm (3*A/2) (A/20) ?_ ?_
  · have hl₁ := Nat.cast_sub hDm (R := ℝ)
    have hl₂ := Nat.cast_sub hkm (R := ℝ)
    rw [hl₁,hl₂] at hsum
    have h₁ := mul_le_mul_of_nonneg_left hfloor'' (show 0 ≤ A by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ A by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hT (show 0 ≤ A by positivity)
    change A/40*T ≤ ∑ j ∈ Finset.range m, rowResonance ((j+1 : ℕ) : ℝ) T
    nlinarith only [hsum,h₁,h₂,h₃,hA]
  · intro j hj
    have hd : ((j+1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    exact (abs_le.mp (rowResonance_uniform _ _ (by positivity) (hd.trans hfloor))).1
  · intro j hj hlt
    have hDj : (D : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by
      exact_mod_cast hj.trans (Nat.le_succ j)
    have hd : ((j+1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdT := hd.trans hfloor'
    have hs : Real.sqrt ((j+1 : ℕ) : ℝ) ≤ Real.sqrt T :=
      Real.sqrt_le_sqrt (hdT.trans (by linarith))
    apply rowResonance_positive (j+1) (Nat.succ_pos j) T (hD.trans hDj)
    have hmul := mul_le_mul_of_nonneg_left hs hA.le
    linarith

theorem rootBernoulli_correlation_positive :
    ∃ p > (0 : ℝ), ∀ᶠ T : ℝ in atTop, p ≤ rootBernoulliCorrelation T/T := by
  let a := bernoulliCosCoefficient 0/2
  let A := resonanceCutoff
  let C := 2*((∑' j, bernoulliCosCoefficient j)*(2/(4*Real.pi)))
  have ha : 0 < a := by unfold a bernoulliCosCoefficient; positivity
  have hA : 0 < A := resonanceCutoff_pos
  let p := a*A/80
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,hp,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),rowResonance_sum_eventually_lower,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (C/p)] with T hT hsum hs
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hsmall : C*Real.sqrt T ≤ p*T := by
    have hh := (div_le_iff₀ hp).1 hs
    have hm := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg T)
    calc
      _ ≤ Real.sqrt T*p*Real.sqrt T := hm
      _ = p*(Real.sqrt T)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hT'.le]
  have hsum' := mul_le_mul_of_nonneg_left hsum ha.le
  have hb := (abs_le.mp (rootBernoulli_correlation_decomposition T hT)).1
  change -(C*Real.sqrt T) ≤ rootBernoulliCorrelation T -
    a*(∑ j ∈ Finset.range ⌊T⌋₊, rowResonance ((j+1 : ℕ) : ℝ) T) at hb
  apply (le_div_iff₀ hT').2
  dsimp only [p] at hsmall ⊢
  linarith only [hsmall,hsum',hb]

end

end MO375739

end

section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MO375739

noncomputable section

private theorem rootBernoulli_test_integrable (T : ℝ) (hT : 1 ≤ T) (w : ℝ → ℝ)
    (hw : Continuous w) :
    IntervalIntegrable (fun s => rootBernoulliNormalized s*w s) volume 1 T := by
  let I := Finset.range ⌊T⌋₊
  let d (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)
  let f (j : ℕ) (s : ℝ) :=
    -(divisorRowAmplitude (d j) s*periodicB₂ (s^2/d j))*w s
  let g (j : ℕ) := (Ici (d j)).indicator (f j)
  have hg (j : ℕ) (_ : j ∈ I) : IntervalIntegrable (g j) volume 1 T := by
    have hperiod : Continuous (fun s : ℝ => periodicB₂ (s^2/d j)) :=
      periodicB₂_continuous.comp ((continuous_id.pow 2).div_const _)
    have hcont : ContinuousOn (f j) (Icc 1 T) :=
      (((divisorRowAmplitude_continuousOn _ _ _ zero_lt_one).mul hperiod.continuousOn).neg).mul
        hw.continuousOn
    rw [intervalIntegrable_iff,uIoc_of_le hT]
    exact (hcont.intervalIntegrable_of_Icc hT).1.indicator measurableSet_Ici
  apply (IntervalIntegrable.sum I hg).congr
  intro s hs
  rw [uIoc_of_le hT] at hs
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.1.le
  have hsub : Finset.range ⌊s⌋₊ ⊆ I := Finset.range_mono (Nat.floor_mono hs.2)
  simp only [Finset.sum_apply]
  rw [← Finset.sum_subset hsub]
  · unfold rootBernoulliNormalized rootBernoulli
    rw [← Finset.sum_neg_distrib,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hs' : d j ≤ s := (show d j ≤ (⌊s⌋₊ : ℝ) by
      dsimp only [d]
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (Nat.floor_le hs₀)
    rw [show g j s = f j s from indicator_of_mem hs' _]
    unfold f divisorRowAmplitude d
    ring
  · intro j _ hj
    have hs' : ¬ d j ≤ s := by
      intro h
      apply hj
      exact Finset.mem_range.2 ((Nat.le_floor_iff hs₀).2 h)
    exact indicator_of_notMem hs' _

/-- A fixed positive average correlation and zero mean suffice even when
the test subject is merely locally interval-integrable. -/
private theorem positive_margin_of_eventual_correlation (f w : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hf : ∀ T ≥ 1, IntervalIntegrable f volume 1 T)
    (hg : ∀ T ≥ 1, IntervalIntegrable (fun s => f s*w s) volume 1 T)
    (hw : ∀ x, |w x| ≤ 1)
    (hMean : Tendsto (fun T : ℝ => (∫ s in (1 : ℝ)..T, f s)/T) atTop (𝓝 0))
    (hCorr : ∀ᶠ T : ℝ in atTop, p ≤ (∫ s in (1 : ℝ)..T, f s*w s)/T) :
    ∀ R : ℝ, ∃ x ≥ R, p/4 ≤ f x := by
  intro R
  by_contra! hn
  let S := max R 1
  have hS : 1 ≤ S := le_max_right _ _
  have hSR : R ≤ S := le_max_left _ _
  let g (s : ℝ) := f s*w s
  let K := (∫ s in (1 : ℝ)..S, g s)+(∫ s in (1 : ℝ)..S, f s)-(p/2)*S
  have hK : Tendsto (fun T : ℝ => K/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul K
  have hpoint (x : ℝ) (hx : S ≤ x) : g x ≤ p/2-f x := by
    have hw' := abs_le.mp (hw x)
    have h₁ := mul_le_mul_of_nonneg_right (hn x (hSR.trans hx)).le
      (show 0 ≤ w x+1 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (show w x+1 ≤ 2 by linarith)
      (show 0 ≤ p/4 by positivity)
    unfold g
    linarith [h₁.trans h₂]
  have hm' : ∀ᶠ T : ℝ in atTop, -p/8 < (∫ s in (1 : ℝ)..T, f s)/T :=
    hMean (Ioi_mem_nhds (show -p/8 < 0 by linarith))
  have hfalse : ∀ᶠ T : ℝ in atTop, False := by
    filter_upwards [eventually_ge_atTop S,hCorr,hm',
      hK.eventually_lt_const (show 0 < p/8 by positivity)] with T hT hc hm hk
    have hT₀ : 0 < T := zero_lt_one.trans_le (hS.trans hT)
    have hfa := (hf S hS).symm.trans (hf T (hS.trans hT))
    have hga := (hg S hS).symm.trans (hg T (hS.trans hT))
    have hh : (∫ s in S..T, g s) ≤ ∫ s in S..T, p/2-f s :=
      intervalIntegral.integral_mono_on hT hga (intervalIntegrable_const.sub hfa)
        (fun x hx => hpoint x hx.1)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfa,intervalIntegral.integral_const,
      smul_eq_mul] at hh
    have hfs := intervalIntegral.integral_add_adjacent_intervals (hf S hS) hfa
    have hgs : (∫ s in (1 : ℝ)..S, g s) + (∫ s in S..T, g s) =
        ∫ s in (1 : ℝ)..T, g s :=
      intervalIntegral.integral_add_adjacent_intervals (hg S hS) hga
    have hbound : (∫ s in (1 : ℝ)..T, g s)+(∫ s in (1 : ℝ)..T, f s) ≤ K+(p/2)*T := by
      unfold K
      linarith only [hh,hfs,hgs]
    have hnorm : (∫ s in (1 : ℝ)..T, g s)/T+(∫ s in (1 : ℝ)..T, f s)/T ≤ K/T+p/2 := by
      rw [← add_div]
      apply (div_le_iff₀ hT₀).2
      calc
        _ ≤ _ := hbound
        _ = _ := by field_simp
    change p ≤ (∫ s in (1 : ℝ)..T, g s)/T at hc
    linarith only [hnorm,hc,hm,hk,hp]
  exact hfalse.exists.elim (fun _ h => h)

theorem rootBernoulli_margins : RootBernoulliHasMargins := by
  let f := rootBernoulliNormalized
  let w (s : ℝ) := -Real.cos (4*Real.pi*s)
  obtain ⟨p,hp,hCorr⟩ := rootBernoulli_correlation_positive
  change ∀ᶠ T : ℝ in atTop, p ≤ (∫ s in (1 : ℝ)..T, f s*w s)/T at hCorr
  have hf (T : ℝ) (hT : 1 ≤ T) : IntervalIntegrable f volume 1 T := by
    simpa only [mul_one] using rootBernoulli_test_integrable T hT (fun _ => 1) continuous_const
  have hg (T : ℝ) (hT : 1 ≤ T) : IntervalIntegrable (fun s => f s*w s) volume 1 T :=
    rootBernoulli_test_integrable T hT w (by unfold w; fun_prop)
  have hw (s : ℝ) : |w s| ≤ 1 := by unfold w; rw [abs_neg]; exact Real.abs_cos_le_one _
  have hpos := positive_margin_of_eventual_correlation f w p hp hf hg hw
    rootBernoulli_mean_zero hCorr
  have hMeanNeg : Tendsto (fun T : ℝ => (∫ s in (1 : ℝ)..T, -f s)/T) atTop (𝓝 0) := by
    simpa only [intervalIntegral.integral_neg,neg_div,neg_zero] using rootBernoulli_mean_zero.neg
  have hneg := positive_margin_of_eventual_correlation (fun s => -f s) (fun s => -w s) p hp
    (fun T hT => (hf T hT).neg) (fun T hT => by simpa only [neg_mul_neg] using hg T hT)
    (fun s => by simpa only [abs_neg] using hw s) hMeanNeg
    (by simpa only [neg_mul_neg] using hCorr)
  refine ⟨p/4,by positivity,hpos,?_⟩
  intro R
  obtain ⟨s,hs,hneg⟩ := hneg R
  exact ⟨s,hs,by linarith⟩

/-- All three conjunct groups of the exact MO 375739 draft. -/
theorem completeClaim_bernoulli : CompleteClaim :=
  completeClaim_of_root_bernoulli_margins rootBernoulli_margins

end

end MO375739

end

theorem OMA.solution : type_of% @OMA.S_mo_375739.main :=
  MO375739.completeClaim_bernoulli
