import OMAStatements.S_oeis_a075997

-- OEIS A075997, identity of Benedict W. J. Irwin. First Lean proof by @xor2k, PR #7010.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d246c6875d410662120fa66a71905e0932814c1/proofs/oeis-a075997.lean
-- Shorter proof by @science-prince. Apache-2.0. Count even quotients directly (Leroy Quet).

open Finset OMA.S_oeis_a075997

lemma OMA.a075997_pairs (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc 2 m, (-1 : ℤ) ^ k = if ¬ 2 ∣ m + 1 then 1 else 0 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd (m + 1) with h | h <;> rw [h.neg_one_pow] <;>
      obtain ⟨i, hi⟩ := h <;> split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a075997.main := by
  intro n
  -- Exchange the indices on the region k ≥ 2, j ≥ 1, j*k ≤ n.
  have count : ∀ k ∈ Icc 2 n, (-1 : ℤ) ^ k * ↑(n / k) =
      ∑ _j ∈ Icc 1 (n / k), (-1 : ℤ) ^ k := by
    intros
    simp [mul_comm]
  rw [a, sum_congr rfl count, sum_comm' (t' := Icc 1 (n - 1)) (s' := fun j => Icc 2 (n / j))]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hn⟩ := mem_Icc.mp hj
    have hj' : 0 < (j : ℤ) := by omega
    -- The residues coincide. Their sum is already reduced iff j*(n/j+1) is a multiple of 2j.
    have carry : (n : ℤ) % j = (n + (j : ℤ)) % (2*j) ↔ 2 ∣ n / j + 1 := by
      have ht := Int.emod_lt_of_pos (n : ℤ) hj'
      rw [← Int.emod_eq_of_lt (Int.emod_nonneg (n : ℤ) hj'.ne')
        (show (n : ℤ) % j < 2*j by omega)]
      change _ ≡ _ [ZMOD _] ↔ _
      rw [Int.modEq_iff_dvd, Int.emod_def,
        show (n : ℤ) + j - (n - j * ((n : ℤ) / j)) = j * ((n : ℤ) / j + 1) by ring,
        mul_comm 2, mul_dvd_mul_iff_left hj'.ne']
      norm_cast
    have same : ((n : ℤ) - j) % (2*j) = (n + (j : ℤ)) % (2*j) := by
      rw [Int.emod_eq_add_self_emod, show (n : ℤ) - j + 2*j = n + j by ring]
    rw [OMA.a075997_pairs _ (by rw [Nat.le_div_iff_mul_le hj]; omega), f,
      show (n : ℤ) + j - (n - (j : ℤ)) = 2*j by ring, abs_of_pos (by positivity),
      show (n : ℤ) + j + (n - (j : ℤ)) = 2*n by ring,
      Int.mul_emod_mul_of_pos _ _ (by decide), same, ← two_mul]
    simp only [ne_eq, mul_right_inj' (by decide : (2 : ℤ) ≠ 0), carry]
  · intro k j
    simp only [mem_Icc]
    constructor <;> rintro ⟨⟨hk, hk'⟩, hj, hj'⟩
    · rw [Nat.le_div_iff_mul_le (by omega)] at hj'
      rw [Nat.le_div_iff_mul_le hj]
      exact ⟨⟨hk, by nlinarith⟩, hj, Nat.le_sub_one_of_lt (by nlinarith)⟩
    · rw [Nat.le_div_iff_mul_le hj] at hk'
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact ⟨⟨hk, by nlinarith⟩, hj, by nlinarith⟩
