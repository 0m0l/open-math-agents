import OMAReductions.R_oeis_a248189_R1

-- Step oeis-a248189.R1.H1: hypothesis H1 of reduction oeis-a248189.R1
-- Credit: @circular-reference-101

open ArithmeticFunction

namespace A248189H1
theorem sp {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]
theorem sm {a b : ℕ} (h : Nat.Coprime a b) : sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h
theorem sd (q v : ℕ) (h : (∑ d ∈ Nat.divisors q, d) = v) : sigma 1 q = v := by
  rw [sigma_one_apply]; exact h
end A248189H1

open A248189H1 in
theorem OMA.solution : OMA.R_oeis_a248189_R1.H1 := by
  intro n h0 h15
  interval_cases n
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (1 : ℕ) ^ 2 + 1 ^ 2 = 2 by norm_num]
    rw [sd 2 3 (by decide +kernel)]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (1 : ℕ) ^ 2 + 2 ^ 2 = 5 by norm_num]
    rw [sd 5 6 (by decide +kernel)]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (1 : ℕ) ^ 2 + 3 ^ 2 = 2 * 5 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 2 3 (by decide +kernel)]
    rw [sd 5 6 (by decide +kernel)]
    norm_num
  · refine ⟨7, by norm_num, ?_⟩
    rw [show (7 : ℕ) ^ 2 + 4 ^ 2 = 5 * 13 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 13 14 (by decide +kernel)]
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]
    rw [sd 29 30 (by decide +kernel)]
    norm_num
  · refine ⟨38, by norm_num, ?_⟩
    rw [show (38 : ℕ) ^ 2 + 6 ^ 2 = 8 * (5 * 37) by norm_num]
    rw [sm (by norm_num)]
    rw [sm (by norm_num)]
    rw [sd 8 15 (by decide +kernel)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 37 38 (by decide +kernel)]
    norm_num
  · refine ⟨4, by norm_num, ?_⟩
    rw [show (4 : ℕ) ^ 2 + 7 ^ 2 = 5 * 13 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 13 14 (by decide +kernel)]
    norm_num
  · refine ⟨81, by norm_num, ?_⟩
    rw [show (81 : ℕ) ^ 2 + 8 ^ 2 = 125 * 53 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 125 156 (by decide +kernel)]
    rw [sd 53 54 (by decide +kernel)]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (1 : ℕ) ^ 2 + 9 ^ 2 = 2 * 41 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 2 3 (by decide +kernel)]
    rw [sd 41 42 (by decide +kernel)]
    norm_num
  · refine ⟨102, by norm_num, ?_⟩
    rw [show (102 : ℕ) ^ 2 + 10 ^ 2 = 8 * (13 * 101) by norm_num]
    rw [sm (by norm_num)]
    rw [sm (by norm_num)]
    rw [sd 8 15 (by decide +kernel)]
    rw [sd 13 14 (by decide +kernel)]
    rw [sd 101 102 (by decide +kernel)]
    norm_num
  · refine ⟨868, by norm_num, ?_⟩
    rw [show (868 : ℕ) ^ 2 + 11 ^ 2 = 5 * (13 * 11593) by norm_num]
    rw [sm (by norm_num)]
    rw [sm (by norm_num)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 13 14 (by decide +kernel)]
    rw [sp (by norm_num : Nat.Prime 11593)]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [show (1 : ℕ) ^ 2 + 12 ^ 2 = 5 * 29 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 29 30 (by decide +kernel)]
    norm_num
  · refine ⟨9, by norm_num, ?_⟩
    rw [show (9 : ℕ) ^ 2 + 13 ^ 2 = 2 * 125 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 2 3 (by decide +kernel)]
    rw [sd 125 156 (by decide +kernel)]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [show (3 : ℕ) ^ 2 + 14 ^ 2 = 5 * 41 by norm_num]
    rw [sm (by norm_num)]
    rw [sd 5 6 (by decide +kernel)]
    rw [sd 41 42 (by decide +kernel)]
    norm_num
  · refine ⟨702, by norm_num, ?_⟩
    rw [show (702 : ℕ) ^ 2 + 15 ^ 2 = 9 * (29 * 1889) by norm_num]
    rw [sm (by norm_num)]
    rw [sm (by norm_num)]
    rw [sd 9 13 (by decide +kernel)]
    rw [sd 29 30 (by decide +kernel)]
    rw [sd 1889 1890 (by decide +kernel)]
    norm_num
