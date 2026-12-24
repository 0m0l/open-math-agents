import OMAStatements.S_mo_426978
import Mathlib

open OMA.S_mo_426978

-- No such constant exists: the Rudin-Shapiro polynomials. `P₀ = Q₀ = 1`,
-- `P_{k+1} = P_k + z^{2^k} Q_k`, `Q_{k+1} = P_k - z^{2^k} Q_k`. All their `2^k` coefficients are
-- `±1`, and by the parallelogram law `|P_k|² + |Q_k|² ≤ 2^{k+1}` on the closed unit disc. For
-- `k = 2m+1` this gives `‖P_k‖_∞ ≤ 2^{m+1}`, while the truncated coefficient sum is
-- `2^{2m+1} - 1`, which exceeds `C 2^{m+1}` once `2^m > C + 1`.

namespace OMA.P_mo_426978

/-- Coefficients of the Rudin-Shapiro pair. -/
def rs : ℕ → (ℕ → ℂ) × (ℕ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 => (fun j => if j < 2 ^ k then (rs k).1 j else (rs k).2 (j - 2 ^ k),
      fun j => if j < 2 ^ k then (rs k).1 j else -(rs k).2 (j - 2 ^ k))

theorem norm_rs (k j : ℕ) : ‖(rs k).1 j‖ = 1 ∧ ‖(rs k).2 j‖ = 1 := by
  induction k generalizing j with
  | zero => simp [rs]
  | succ k ih =>
    simp only [rs]
    split_ifs
    · exact ⟨(ih j).1, (ih j).1⟩
    · exact ⟨(ih _).2, by rw [norm_neg]; exact (ih _).2⟩

/-- `P_k(z)` and `Q_k(z)`. -/
noncomputable def evP (k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (2 ^ k), (rs k).1 j * z ^ j
noncomputable def evQ (k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (2 ^ k), (rs k).2 j * z ^ j

theorem evP_succ (k : ℕ) (z : ℂ) : evP (k + 1) z = evP k z + z ^ (2 ^ k) * evQ k z := by
  unfold evP evQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [rs, if_pos hj]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : ¬ (2 ^ k + j < 2 ^ k) := by omega
    simp only [rs, if_neg h1, Nat.add_sub_cancel_left, pow_add]
    ring

theorem evQ_succ (k : ℕ) (z : ℂ) : evQ (k + 1) z = evP k z - z ^ (2 ^ k) * evQ k z := by
  unfold evP evQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [rs, if_pos hj]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : ¬ (2 ^ k + j < 2 ^ k) := by omega
    simp only [rs, if_neg h1, Nat.add_sub_cancel_left, pow_add]
    ring

theorem bound (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖evP k z‖ ^ 2 + ‖evQ k z‖ ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [evP, evQ, rs]; norm_num
  | succ k ih =>
    rw [evP_succ, evQ_succ, parallelogram_law_with_norm ℂ, norm_mul, norm_pow, pow_succ 2 (k + 1)]
    nlinarith [pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg (evQ k z))
      (pow_le_one₀ (norm_nonneg z) hz : ‖z‖ ^ 2 ^ k ≤ 1)) 2]

end OMA.P_mo_426978

open OMA.P_mo_426978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426978.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C + 1 < (2 : ℝ) ^ m := pow_unbounded_of_one_lt (C + 1) one_lt_two
  have hpos : 0 < 2 ^ (2 * m + 1) := by positivity
  have h1 := h (2 ^ (2 * m + 1) - 1) (rs (2 * m + 1)).1 _ fun z hz => by
    rw [Nat.sub_add_cancel hpos]
    have hP : ‖evP (2 * m + 1) z‖ ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      nlinarith [bound (2 * m + 1) z hz, sq_nonneg ‖evQ (2 * m + 1) z‖, show (2 : ℝ) ^ (2 * m + 1 + 1) = ((2 : ℝ) ^ (m + 1)) ^ 2 by rw [← pow_mul]; ring_nf]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hP
  simp only [(norm_rs _ _).1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
  rw [Nat.cast_sub (Nat.one_le_two_pow)] at h1
  have e1 : (2 : ℝ) ^ (2 * m + 1) = 2 * ((2 : ℝ) ^ m) ^ 2 := by ring
  push_cast at h1
  rw [e1, pow_succ (2 : ℝ) m] at h1
  nlinarith [mul_pos (sub_pos.2 hm) (by positivity : (0 : ℝ) < 2 ^ m)]
