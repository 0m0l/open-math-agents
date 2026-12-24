import OMAStatements.S_mo_366633
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_366633

lemma pow_term (q : ℕ) (s : ℂ) (k : ℕ) :
    (q : ℂ) ^ (-(k : ℂ) * s) = ((q : ℂ) ^ (-s)) ^ k := by
  rw [← Complex.cpow_nat_mul]
  congr 1
  ring

lemma one_sub_two (q : ℕ) (s : ℂ) (hq : 2 ≤ q) :
    (q : ℂ) ^ ((1 : ℂ) - 2 * s) = q * ((q : ℂ) ^ (-s)) ^ 2 := by
  have h0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  rw [← Complex.cpow_nat_mul, show (1 : ℂ) - 2 * s = 1 + ((2 : ℕ) : ℂ) * (-s) by push_cast; ring,
    Complex.cpow_add _ _ h0, Complex.cpow_one]

lemma sq_base (p : ℕ) (s : ℂ) : ((p ^ 2 : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ 2 := by
  rw [pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, pow_two]

lemma coeff_succ (q : ℕ) (a : ℤ) (α β : ℂ) (h1 : α + β = a) (h2 : α * β = q) (k : ℕ) :
    (ecGoodCoeff q a (k + 1) : ℂ) = α * ecGoodCoeff q a k + β ^ (k + 1) := by
  induction k with
  | zero => simp [ecGoodCoeff, h1]
  | succ k ih =>
    have : ecGoodCoeff q a (k + 1 + 1) =
      a * ecGoodCoeff q a (k + 1) - (q : ℤ) * ecGoodCoeff q a k := rfl
    rw [this]
    push_cast
    rw [← h1, ← h2, pow_succ β (k + 1)]
    linear_combination β * ih

lemma coeff_sum (q : ℕ) (a : ℤ) (α β : ℂ) (h1 : α + β = a) (h2 : α * β = q) (k : ℕ) :
    (ecGoodCoeff q a k : ℂ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, α ^ ij.1 * β ^ ij.2 := by
  induction k with
  | zero => simp [ecGoodCoeff]
  | succ k ih =>
    rw [coeff_succ q a α β h1 h2, ih, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, add_comm]
    simp only [pow_zero, one_mul, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring

lemma roots (q : ℕ) (a : ℤ) (h : |(a : ℝ)| ≤ 2 * Real.sqrt q) :
    ∃ α β : ℂ, α + β = a ∧ α * β = q ∧ ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h4 : (a : ℝ) ^ 2 ≤ 4 * q := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hq] at this
    linarith
  have hd := Real.mul_self_sqrt (show (0 : ℝ) ≤ 4 * q - a ^ 2 by linarith)
  set d := Real.sqrt (4 * q - a ^ 2)
  refine ⟨⟨a / 2, d / 2⟩, ⟨a / 2, -(d / 2)⟩, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext
    · simp; nlinarith
    · simp; ring
  · rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith
  · rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith

lemma good (q : ℕ) (a : ℤ) (s : ℂ) (hq : 2 ≤ q) (h : |(a : ℝ)| ≤ 2 * Real.sqrt q)
    (hs : (3 / 2 : ℝ) < s.re) : ecGoodEuler q a s ≠ 0 ∧
      HasSum (fun k : ℕ ↦ (ecGoodCoeff q a k : ℂ) * (q : ℂ) ^ (-(k : ℂ) * s))
        (ecGoodEuler q a s)⁻¹ := by
  obtain ⟨α, β, h1, h2, ha, hb⟩ := roots q a h
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : Real.sqrt q * ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Real.sqrt_eq_rpow,
      ← Real.rpow_add (by linarith)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hq1
    simp only [Complex.neg_re]
    linarith
  simp only [pow_term]
  unfold ecGoodEuler
  rw [one_sub_two q s hq]
  generalize (q : ℂ) ^ (-s) = x at *
  have hA : ‖α * x‖ < 1 := by rw [norm_mul, ha]; exact hx
  have hB : ‖β * x‖ < 1 := by rw [norm_mul, hb]; exact hx
  have hf : 1 - (a : ℂ) * x + q * x ^ 2 = (1 - α * x) * (1 - β * x) := by
    rw [← h1, ← h2]; ring
  have ne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := by
    intro z hz h0
    rw [← sub_eq_zero.mp h0] at hz
    simp at hz
  rw [hf]
  refine ⟨mul_ne_zero (ne _ hA) (ne _ hB), ?_⟩
  have sA : Summable fun k : ℕ => ‖(α * x) ^ k‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hA
  have sB : Summable fun k : ℕ => ‖(β * x) ^ k‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hB
  have hS := (summable_norm_sum_mul_antidiagonal_of_summable_norm sA sB).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sA sB,
    tsum_geometric_of_norm_lt_one hA, tsum_geometric_of_norm_lt_one hB, ← mul_inv] at hS
  have hfun : (fun k : ℕ => (ecGoodCoeff q a k : ℂ) * x ^ k) = fun n =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (α * x) ^ kl.1 * (β * x) ^ kl.2 := by
    funext k
    rw [coeff_sum q a α β h1 h2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
    ring
  rw [hfun]
  exact hS

lemma bad (q : ℕ) (a : ℤ) (s : ℂ) (hq : 2 ≤ q) (h : |(a : ℝ)| ≤ 1) (hs : 0 < s.re) :
    ecBadEuler q a s ≠ 0 ∧
      HasSum (fun k : ℕ ↦ ((a : ℂ) ^ k) * (q : ℂ) ^ (-(k : ℂ) * s)) (ecBadEuler q a s)⁻¹ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hq1
    simpa using hs
  have hA : ‖(a : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_intCast]
    nlinarith [norm_nonneg ((q : ℂ) ^ (-s))]
  simp only [pow_term, ← mul_pow]
  unfold ecBadEuler
  refine ⟨?_, hasSum_geometric_of_norm_lt_one hA⟩
  intro h0
  rw [← sub_eq_zero.mp h0] at hA
  simp at hA

lemma inert (p : ℕ) (a : ℤ) (s : ℂ) (hp : 2 ≤ p) :
    ecGoodEuler p a s * (1 + (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((1 : ℂ) - 2 * s)) =
        ecGoodEuler (p ^ 2) (a ^ 2 - 2 * (p : ℤ)) s := by
  unfold ecGoodEuler
  rw [one_sub_two p s hp, one_sub_two (p ^ 2) s (by nlinarith), sq_base]
  push_cast
  ring

end OMA_Helpers

open OMA.S_mo_366633 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_366633.main := by
  refine ⟨OMA_Helpers.good, OMA_Helpers.bad, ?_, ?_, ?_⟩
  · intro p a s α β hp h1 h2
    refine ⟨by rw [← h1, ← h2]; ring, by unfold ecGoodEuler; ring,
      OMA_Helpers.inert p a s hp, ?_⟩
    rintro χ (rfl | rfl | rfl)
    · simp only [if_true]
      unfold ecGoodEuler
      push_cast
      ring
    · simp
    · rw [if_neg (by decide), if_neg (by decide), ← OMA_Helpers.inert p a s hp]
      push_cast
      ring
  · have h5 : countE5 = 8 := by decide +kernel
    have h25 : countE25 = 32 := by decide +kernel
    rw [h5, h25]
    exact ⟨rfl, by norm_num, rfl, by norm_num, by decide⟩
  · intro LE LT wE c NE DK s hN hD hw h1 h2
    refine ⟨?_, ?_⟩
    · simp only [Pi.mul_apply]
      rw [h1, h2]
      linear_combination c * LE s * LT s * hw
    · rw [← Complex.mul_cpow_ofReal_nonneg hN.le (by positivity), ← Complex.ofReal_mul]
      congr 2
      ring
