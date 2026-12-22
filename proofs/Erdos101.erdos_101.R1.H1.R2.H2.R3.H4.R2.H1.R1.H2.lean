import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H1.R1.H2: two hubs with a large common shadow. With
-- s = |S|, the cherry identity and the degree bound give |B| + (sum of the common shadows) >=
-- |W0| (eta s) ^ 2 >= eta ^ 2 s ^ 3 / 4, and |B| <= s ^ 2 / 16, so the shadows add up to at least
-- eta ^ 2 s ^ 3 / 4 - s ^ 2 / 16. Since W0 and W1 are disjoint inside S and |W0| >= s / 4, the set
-- W1 offDiag has at most (3 s / 4) ^ 2 elements, so the largest shadow is at least
-- 4 eta ^ 2 s / 9 - 1 / 9 >= eta ^ 2 s / 3, using eta ^ 2 s >= 1. The same bound rules out an empty
-- W1 offDiag.

open Finset

theorem avg {E : Type*} (η : ℝ) (s w1 b : ℕ) (W0 : Finset E) (P : Finset (E × E))
    (f : E × E → ℕ) (d : E → ℕ) (hη : 0 < η) (hηS : 1 ≤ η ^ 2 * (s : ℝ))
    (hw : W0.card + w1 ≤ s) (hS4 : s ≤ 4 * W0.card) (hb : 16 * b ≤ s ^ 2)
    (hP : P.card ≤ w1 * w1) (hdeg : ∀ x ∈ W0, η * (s : ℝ) ≤ (d x : ℝ))
    (hid : b + ∑ pq ∈ P, f pq = ∑ x ∈ W0, d x ^ 2) :
    ∃ pq ∈ P, (1 / 3 : ℝ) * η ^ 2 * (s : ℝ) ≤ (f pq : ℝ) := by
  have hs : 0 < (s : ℝ) := by contrapose! hηS; nlinarith [sq_nonneg η]
  have hsq : (W0.card : ℝ) * (η * s) ^ 2 ≤ ∑ x ∈ W0, ((d x : ℝ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (hdeg x hx) 2
  have hid : (b : ℝ) + ∑ pq ∈ P, (f pq : ℝ) = ∑ x ∈ W0, ((d x : ℝ)) ^ 2 := mod_cast hid
  have hw : (W0.card : ℝ) + w1 ≤ s := mod_cast hw
  have hS4 : (s : ℝ) ≤ 4 * W0.card := mod_cast hS4
  have hb : 16 * (b : ℝ) ≤ (s : ℝ) ^ 2 := mod_cast hb
  have hP : (P.card : ℝ) ≤ 9 * (s : ℝ) ^ 2 / 16 := by
    have : (P.card : ℝ) ≤ (w1 : ℝ) * w1 := mod_cast hP
    nlinarith [(Nat.cast_nonneg w1 : (0 : ℝ) ≤ w1)]
  have hsum : η ^ 2 * (s : ℝ) ^ 3 / 4 - (s : ℝ) ^ 2 / 16 ≤ ∑ pq ∈ P, (f pq : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hηS (sq_nonneg (s : ℝ)), mul_le_mul_of_nonneg_right (show (s : ℝ) / 4 ≤ W0.card by linarith) (sq_nonneg (η * s))]
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty] at hsum
    nlinarith [mul_pos hs hs, mul_le_mul_of_nonneg_left hηS (sq_nonneg (s : ℝ))]
  · obtain ⟨pq, hpq, h⟩ := exists_le_of_sum_le hne (f := fun _ => (1 / 3 : ℝ) * η ^ 2 * s) (g := fun pq => (f pq : ℝ)) (by
      rw [sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) * η ^ 2 * s), mul_le_mul_of_nonneg_left hηS (sq_nonneg (s : ℝ))])
    exact ⟨pq, hpq, h⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H2 := by
  intro η S W0 W1 B hη hηS hW0 hW1 hdisj hS4 hB16 hdeg hid
  obtain ⟨pq, hpq, hbound⟩ := avg η S.card W1.card B.card W0 W1.offDiag _ _ hη hηS
    (by rw [← card_union_of_disjoint hdisj]; exact card_le_card (union_subset hW0 hW1)) hS4 hB16
    ((offDiag_card W1).trans_le (Nat.sub_le _ _)) hdeg hid
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  exact ⟨pq.1, hp, pq.2, hq, hne, hbound⟩
