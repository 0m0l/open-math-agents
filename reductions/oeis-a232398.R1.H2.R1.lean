import OMAReductions.R_oeis_a232398_R1
import Mathlib

/-
  Every n with 50000 < n ≤ 50150 is p + (2^k - k) + (2^m - m) with p prime and 0 < k ≤ m.
  The leftover is every n > 50150.
-/

namespace OMA.R_oeis_a232398_R1_H2_R1

private theorem exists_50001 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50001 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49999, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50002 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50002 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49999, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50003 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50003 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49499, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50004 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50004 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49991, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50005 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50005 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49999, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50006 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50006 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49993, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50007 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50007 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨47969, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50008 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50008 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨33637, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50009 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50009 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨33637, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50010 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50010 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49993, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50011 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50011 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨17257, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50012 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50012 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49999, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50013 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50013 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49891, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50014 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50014 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49891, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50015 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50015 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨47977, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50016 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50016 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49957, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50017 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50017 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49957, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50018 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50018 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49003, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50019 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50019 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49991, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50020 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50020 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49991, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50021 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50021 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49993, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50022 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50022 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49993, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50023 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50023 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50021, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50024 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50024 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50021, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50025 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50025 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50026 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50026 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50027 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50027 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50021, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50028 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50028 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨45943, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50029 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50029 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50030 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50030 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50031 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50031 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41851, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50032 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50032 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49783, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50033 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50033 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49529, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50034 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50034 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50021, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50035 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50035 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50036 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50036 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50037 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50037 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50038 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50038 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49789, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50039 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50039 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50040 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50040 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50041 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50041 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49919, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50042 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50042 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49919, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50043 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50043 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49921, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50044 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50044 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨45959, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50045 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50045 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨17291, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50046 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50046 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50047 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50047 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨17293, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50048 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50048 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49033, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50049 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50049 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50047, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50050 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50050 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50047, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50051 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50051 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50052 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50052 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49993, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50053 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50053 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50051, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50054 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50054 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50051, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50055 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50055 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50056 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50056 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50057 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50057 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50051, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50058 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50058 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49999, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50059 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50059 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50060 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50060 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50047, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50061 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50061 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50062 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50062 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50063 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50063 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49559, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50064 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50064 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50051, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50065 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50065 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49943, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50066 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50066 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50067 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50067 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨48029, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50068 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50068 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨48029, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50069 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50069 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49943, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50070 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50070 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50071 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50071 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50072 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50072 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50073 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50073 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41893, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50074 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50074 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨45989, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50075 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50075 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50076 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50076 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50077 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50077 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41897, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50078 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50078 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41897, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50079 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50079 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50077, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50080 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50080 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50077, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50081 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50081 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50082 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50082 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50083 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50083 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50077, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50084 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50084 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49069, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50085 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50085 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49069, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50086 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50086 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50087 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50087 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨48049, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50088 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50088 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨48049, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50089 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50089 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50090 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50090 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50091 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50091 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41911, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50092 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50092 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50033, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50093 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50093 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50094 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50094 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50095 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50095 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50093, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50096 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50096 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50093, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50097 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50097 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50098 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50098 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50099 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50099 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50093, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50100 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50100 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50101 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50101 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49597, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50102 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50102 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49853, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50103 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50103 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50101, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50104 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50104 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50101, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50105 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50105 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50077, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50106 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50106 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50093, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50107 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50107 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50101, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50108 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50108 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50101, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50109 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50109 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50077, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50110 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50110 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50051, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50111 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50111 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨48073, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50112 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50112 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50053, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50113 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50113 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50111, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50114 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50114 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50111, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50115 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50115 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50116 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50116 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50117 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50117 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50111, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50118 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50118 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49103, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50119 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50119 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49103, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50120 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50120 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49871, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50121 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50121 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50119, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50122 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50122 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50119, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50123 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50123 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50119, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50124 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50124 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50111, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50125 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50125 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50123, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50126 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50126 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50123, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50127 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50127 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨41947, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50128 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50128 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50069, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50129 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50129 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50123, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50130 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50130 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50123, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50131 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50131 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50129, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50132 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50132 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50129, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50133 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50133 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50131, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50134 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50134 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50131, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50135 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50135 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50129, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50136 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50136 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50123, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50137 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50137 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50131, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50138 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50138 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49123, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50139 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50139 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50111, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50140 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50140 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨49891, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50141 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50141 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨17387, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50142 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50142 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50129, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50143 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50143 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50021, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50144 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50144 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50131, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50145 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50145 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50023, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50146 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50146 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50087, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50147 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50147 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50119, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50148 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50148 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50119, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50149 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50149 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50147, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50150 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ 50150 = p + (2 ^ k - k) + (2 ^ m - m) :=
  ⟨50147, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_50001_50020 (n : ℕ) (hlo : 50001 ≤ n) (hhi : n ≤ 50020) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50001
  · exact exists_50002
  · exact exists_50003
  · exact exists_50004
  · exact exists_50005
  · exact exists_50006
  · exact exists_50007
  · exact exists_50008
  · exact exists_50009
  · exact exists_50010
  · exact exists_50011
  · exact exists_50012
  · exact exists_50013
  · exact exists_50014
  · exact exists_50015
  · exact exists_50016
  · exact exists_50017
  · exact exists_50018
  · exact exists_50019
  · exact exists_50020
private theorem exists_block_50021_50040 (n : ℕ) (hlo : 50021 ≤ n) (hhi : n ≤ 50040) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50021
  · exact exists_50022
  · exact exists_50023
  · exact exists_50024
  · exact exists_50025
  · exact exists_50026
  · exact exists_50027
  · exact exists_50028
  · exact exists_50029
  · exact exists_50030
  · exact exists_50031
  · exact exists_50032
  · exact exists_50033
  · exact exists_50034
  · exact exists_50035
  · exact exists_50036
  · exact exists_50037
  · exact exists_50038
  · exact exists_50039
  · exact exists_50040
private theorem exists_block_50041_50060 (n : ℕ) (hlo : 50041 ≤ n) (hhi : n ≤ 50060) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50041
  · exact exists_50042
  · exact exists_50043
  · exact exists_50044
  · exact exists_50045
  · exact exists_50046
  · exact exists_50047
  · exact exists_50048
  · exact exists_50049
  · exact exists_50050
  · exact exists_50051
  · exact exists_50052
  · exact exists_50053
  · exact exists_50054
  · exact exists_50055
  · exact exists_50056
  · exact exists_50057
  · exact exists_50058
  · exact exists_50059
  · exact exists_50060
private theorem exists_block_50061_50080 (n : ℕ) (hlo : 50061 ≤ n) (hhi : n ≤ 50080) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50061
  · exact exists_50062
  · exact exists_50063
  · exact exists_50064
  · exact exists_50065
  · exact exists_50066
  · exact exists_50067
  · exact exists_50068
  · exact exists_50069
  · exact exists_50070
  · exact exists_50071
  · exact exists_50072
  · exact exists_50073
  · exact exists_50074
  · exact exists_50075
  · exact exists_50076
  · exact exists_50077
  · exact exists_50078
  · exact exists_50079
  · exact exists_50080
private theorem exists_block_50081_50100 (n : ℕ) (hlo : 50081 ≤ n) (hhi : n ≤ 50100) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50081
  · exact exists_50082
  · exact exists_50083
  · exact exists_50084
  · exact exists_50085
  · exact exists_50086
  · exact exists_50087
  · exact exists_50088
  · exact exists_50089
  · exact exists_50090
  · exact exists_50091
  · exact exists_50092
  · exact exists_50093
  · exact exists_50094
  · exact exists_50095
  · exact exists_50096
  · exact exists_50097
  · exact exists_50098
  · exact exists_50099
  · exact exists_50100
private theorem exists_block_50101_50120 (n : ℕ) (hlo : 50101 ≤ n) (hhi : n ≤ 50120) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50101
  · exact exists_50102
  · exact exists_50103
  · exact exists_50104
  · exact exists_50105
  · exact exists_50106
  · exact exists_50107
  · exact exists_50108
  · exact exists_50109
  · exact exists_50110
  · exact exists_50111
  · exact exists_50112
  · exact exists_50113
  · exact exists_50114
  · exact exists_50115
  · exact exists_50116
  · exact exists_50117
  · exact exists_50118
  · exact exists_50119
  · exact exists_50120
private theorem exists_block_50121_50140 (n : ℕ) (hlo : 50121 ≤ n) (hhi : n ≤ 50140) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50121
  · exact exists_50122
  · exact exists_50123
  · exact exists_50124
  · exact exists_50125
  · exact exists_50126
  · exact exists_50127
  · exact exists_50128
  · exact exists_50129
  · exact exists_50130
  · exact exists_50131
  · exact exists_50132
  · exact exists_50133
  · exact exists_50134
  · exact exists_50135
  · exact exists_50136
  · exact exists_50137
  · exact exists_50138
  · exact exists_50139
  · exact exists_50140
private theorem exists_block_50141_50150 (n : ℕ) (hlo : 50141 ≤ n) (hhi : n ≤ 50150) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  interval_cases n
  · exact exists_50141
  · exact exists_50142
  · exact exists_50143
  · exact exists_50144
  · exact exists_50145
  · exact exists_50146
  · exact exists_50147
  · exact exists_50148
  · exact exists_50149
  · exact exists_50150

private theorem exists_of_range (n : ℕ) (hn : 50000 < n) (hN : n ≤ 50150) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m) := by
  rcases Nat.lt_or_ge n 50021 with h50021 | h50021
  · exact exists_block_50001_50020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h50021)
  rcases Nat.lt_or_ge n 50041 with h50041 | h50041
  · exact exists_block_50021_50040 n h50021 (Nat.lt_succ_iff.mp h50041)
  rcases Nat.lt_or_ge n 50061 with h50061 | h50061
  · exact exists_block_50041_50060 n h50041 (Nat.lt_succ_iff.mp h50061)
  rcases Nat.lt_or_ge n 50081 with h50081 | h50081
  · exact exists_block_50061_50080 n h50061 (Nat.lt_succ_iff.mp h50081)
  rcases Nat.lt_or_ge n 50101 with h50101 | h50101
  · exact exists_block_50081_50100 n h50081 (Nat.lt_succ_iff.mp h50101)
  rcases Nat.lt_or_ge n 50121 with h50121 | h50121
  · exact exists_block_50101_50120 n h50101 (Nat.lt_succ_iff.mp h50121)
  rcases Nat.lt_or_ge n 50141 with h50141 | h50141
  · exact exists_block_50121_50140 n h50121 (Nat.lt_succ_iff.mp h50141)
  exact exists_block_50141_50150 n h50141 hN

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 50150 → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

def H2 : Prop :=
  ∀ n : ℕ, 50150 < n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a232398_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 50150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a232398_R1_H2_R1
