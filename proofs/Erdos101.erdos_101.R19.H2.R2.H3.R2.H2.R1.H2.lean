import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1

-- Credit: @longvvy

/-!
# Proof of Erdos101.erdos_101.R19.H2.R2.H3.R2.H2.R1.H2

Two applications of Cauchy-Schwarz (Mathlib's `sq_sum_le_card_mul_sum_sq`). With `d z` the number
of `x ∈ T` with `(x, z) ∈ E` and `c (x, y)` the number of common neighbours `z`, double counting
gives `∑ d = |E|` (`hA`) and `∑ d ^ 2 = ∑ c` (`hB`), so `|E| ^ 2 ≤ |T| * ∑ c` and
`(∑ c) ^ 2 ≤ |T| ^ 2 * ∑ c ^ 2`; with `δ |T| ^ 2 ≤ |E|` this yields `δ ^ 4 |T| ^ 4 ≤ ∑ c ^ 2`
after multiplying through by `|T| ^ 4` (the case `T = ∅` is trivial).
-/

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H2 := by
  intro T E hE δ hδ h
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hA : ∑ z ∈ T, #(T.filter fun x => (x, z) ∈ E) = #E := by
    rw [card_eq_sum_ite hE, sum_product_right]
    simp only [card_filter]
  have hB : ∑ z ∈ T, (#(T.filter fun x => (x, z) ∈ E) : ℝ) ^ 2 =
      ∑ p ∈ T ×ˢ T, (#(T.filter fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E) : ℝ) := by
    simp only [natCast_card_filter, sq, sum_mul_sum, sum_product, ite_zero_mul_ite_zero, mul_one]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun z => (#(T.filter fun x => (x, z) ∈ E) : ℝ))
  rw [← Nat.cast_sum, hA, hB] at h1
  have h2 := pow_le_pow_left₀ (by positivity) (h1.trans' (pow_le_pow_left₀ (by positivity) h 2)) 2
  have h3 := sq_sum_le_card_mul_sum_sq (s := T ×ˢ T)
    (f := fun p => (#(T.filter fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E) : ℝ))
  rw [card_product, Nat.cast_mul] at h3
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (#T : ℝ))])
    (by positivity : (0 : ℝ) < #T ^ 4)
