import OMAReductions.R_oeis_a237819_R1_H2_R2
import Mathlib

/-
  Every n with 1006 ≤ n ≤ 1155 satisfies A237819 H1.
  The leftover is every n with 1155 < n ≤ 10 ^ 21.
-/

namespace OMA.R_oeis_a237819_R1_H2_R2_H1_R1

private theorem exists_1006 : ∃ p : ℕ, p.Prime ∧ p < 1006 ∧ (Nat.sqrt (1006 - p)).Prime ∧ (2 * Nat.sqrt (1006 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1006 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1006 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, p.Prime ∧ p < 1007 ∧ (Nat.sqrt (1007 - p)).Prime ∧ (2 * Nat.sqrt (1007 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1007 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1007 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, p.Prime ∧ p < 1008 ∧ (Nat.sqrt (1008 - p)).Prime ∧ (2 * Nat.sqrt (1008 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1008 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1008 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, p.Prime ∧ p < 1009 ∧ (Nat.sqrt (1009 - p)).Prime ∧ (2 * Nat.sqrt (1009 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1009 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1009 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, p.Prime ∧ p < 1010 ∧ (Nat.sqrt (1010 - p)).Prime ∧ (2 * Nat.sqrt (1010 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1010 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1010 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, p.Prime ∧ p < 1011 ∧ (Nat.sqrt (1011 - p)).Prime ∧ (2 * Nat.sqrt (1011 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1011 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1011 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, p.Prime ∧ p < 1012 ∧ (Nat.sqrt (1012 - p)).Prime ∧ (2 * Nat.sqrt (1012 - p) + 1).Prime :=
  ⟨997, by norm_num, by norm_num, by rw [show Nat.sqrt (1012 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1012 - 997) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, p.Prime ∧ p < 1013 ∧ (Nat.sqrt (1013 - p)).Prime ∧ (2 * Nat.sqrt (1013 - p) + 1).Prime :=
  ⟨1009, by norm_num, by norm_num, by rw [show Nat.sqrt (1013 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1013 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, p.Prime ∧ p < 1014 ∧ (Nat.sqrt (1014 - p)).Prime ∧ (2 * Nat.sqrt (1014 - p) + 1).Prime :=
  ⟨1009, by norm_num, by norm_num, by rw [show Nat.sqrt (1014 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1014 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, p.Prime ∧ p < 1015 ∧ (Nat.sqrt (1015 - p)).Prime ∧ (2 * Nat.sqrt (1015 - p) + 1).Prime :=
  ⟨1009, by norm_num, by norm_num, by rw [show Nat.sqrt (1015 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1015 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, p.Prime ∧ p < 1016 ∧ (Nat.sqrt (1016 - p)).Prime ∧ (2 * Nat.sqrt (1016 - p) + 1).Prime :=
  ⟨1009, by norm_num, by norm_num, by rw [show Nat.sqrt (1016 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1016 - 1009) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, p.Prime ∧ p < 1017 ∧ (Nat.sqrt (1017 - p)).Prime ∧ (2 * Nat.sqrt (1017 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1017 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1017 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, p.Prime ∧ p < 1018 ∧ (Nat.sqrt (1018 - p)).Prime ∧ (2 * Nat.sqrt (1018 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1018 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1018 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, p.Prime ∧ p < 1019 ∧ (Nat.sqrt (1019 - p)).Prime ∧ (2 * Nat.sqrt (1019 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1019 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1019 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, p.Prime ∧ p < 1020 ∧ (Nat.sqrt (1020 - p)).Prime ∧ (2 * Nat.sqrt (1020 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1020 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1020 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, p.Prime ∧ p < 1021 ∧ (Nat.sqrt (1021 - p)).Prime ∧ (2 * Nat.sqrt (1021 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1021 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1021 - 1013) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, p.Prime ∧ p < 1022 ∧ (Nat.sqrt (1022 - p)).Prime ∧ (2 * Nat.sqrt (1022 - p) + 1).Prime :=
  ⟨1013, by norm_num, by norm_num, by rw [show Nat.sqrt (1022 - 1013) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1022 - 1013) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, p.Prime ∧ p < 1023 ∧ (Nat.sqrt (1023 - p)).Prime ∧ (2 * Nat.sqrt (1023 - p) + 1).Prime :=
  ⟨1019, by norm_num, by norm_num, by rw [show Nat.sqrt (1023 - 1019) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1023 - 1019) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, p.Prime ∧ p < 1024 ∧ (Nat.sqrt (1024 - p)).Prime ∧ (2 * Nat.sqrt (1024 - p) + 1).Prime :=
  ⟨1019, by norm_num, by norm_num, by rw [show Nat.sqrt (1024 - 1019) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1024 - 1019) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, p.Prime ∧ p < 1025 ∧ (Nat.sqrt (1025 - p)).Prime ∧ (2 * Nat.sqrt (1025 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1025 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1025 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, p.Prime ∧ p < 1026 ∧ (Nat.sqrt (1026 - p)).Prime ∧ (2 * Nat.sqrt (1026 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1026 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1026 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, p.Prime ∧ p < 1027 ∧ (Nat.sqrt (1027 - p)).Prime ∧ (2 * Nat.sqrt (1027 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1027 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1027 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, p.Prime ∧ p < 1028 ∧ (Nat.sqrt (1028 - p)).Prime ∧ (2 * Nat.sqrt (1028 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1028 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1028 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, p.Prime ∧ p < 1029 ∧ (Nat.sqrt (1029 - p)).Prime ∧ (2 * Nat.sqrt (1029 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1029 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1029 - 1021) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, p.Prime ∧ p < 1030 ∧ (Nat.sqrt (1030 - p)).Prime ∧ (2 * Nat.sqrt (1030 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1030 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1030 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, p.Prime ∧ p < 1031 ∧ (Nat.sqrt (1031 - p)).Prime ∧ (2 * Nat.sqrt (1031 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1031 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1031 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, p.Prime ∧ p < 1032 ∧ (Nat.sqrt (1032 - p)).Prime ∧ (2 * Nat.sqrt (1032 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1032 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1032 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, p.Prime ∧ p < 1033 ∧ (Nat.sqrt (1033 - p)).Prime ∧ (2 * Nat.sqrt (1033 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1033 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1033 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, p.Prime ∧ p < 1034 ∧ (Nat.sqrt (1034 - p)).Prime ∧ (2 * Nat.sqrt (1034 - p) + 1).Prime :=
  ⟨1021, by norm_num, by norm_num, by rw [show Nat.sqrt (1034 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1034 - 1021) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, p.Prime ∧ p < 1035 ∧ (Nat.sqrt (1035 - p)).Prime ∧ (2 * Nat.sqrt (1035 - p) + 1).Prime :=
  ⟨1031, by norm_num, by norm_num, by rw [show Nat.sqrt (1035 - 1031) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1035 - 1031) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, p.Prime ∧ p < 1036 ∧ (Nat.sqrt (1036 - p)).Prime ∧ (2 * Nat.sqrt (1036 - p) + 1).Prime :=
  ⟨1031, by norm_num, by norm_num, by rw [show Nat.sqrt (1036 - 1031) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1036 - 1031) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, p.Prime ∧ p < 1037 ∧ (Nat.sqrt (1037 - p)).Prime ∧ (2 * Nat.sqrt (1037 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1037 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1037 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, p.Prime ∧ p < 1038 ∧ (Nat.sqrt (1038 - p)).Prime ∧ (2 * Nat.sqrt (1038 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1038 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1038 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, p.Prime ∧ p < 1039 ∧ (Nat.sqrt (1039 - p)).Prime ∧ (2 * Nat.sqrt (1039 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1039 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1039 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, p.Prime ∧ p < 1040 ∧ (Nat.sqrt (1040 - p)).Prime ∧ (2 * Nat.sqrt (1040 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1040 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1040 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, p.Prime ∧ p < 1041 ∧ (Nat.sqrt (1041 - p)).Prime ∧ (2 * Nat.sqrt (1041 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1041 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1041 - 1033) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, p.Prime ∧ p < 1042 ∧ (Nat.sqrt (1042 - p)).Prime ∧ (2 * Nat.sqrt (1042 - p) + 1).Prime :=
  ⟨1033, by norm_num, by norm_num, by rw [show Nat.sqrt (1042 - 1033) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1042 - 1033) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, p.Prime ∧ p < 1043 ∧ (Nat.sqrt (1043 - p)).Prime ∧ (2 * Nat.sqrt (1043 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1043 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1043 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, p.Prime ∧ p < 1044 ∧ (Nat.sqrt (1044 - p)).Prime ∧ (2 * Nat.sqrt (1044 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1044 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1044 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, p.Prime ∧ p < 1045 ∧ (Nat.sqrt (1045 - p)).Prime ∧ (2 * Nat.sqrt (1045 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1045 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1045 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, p.Prime ∧ p < 1046 ∧ (Nat.sqrt (1046 - p)).Prime ∧ (2 * Nat.sqrt (1046 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1046 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1046 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, p.Prime ∧ p < 1047 ∧ (Nat.sqrt (1047 - p)).Prime ∧ (2 * Nat.sqrt (1047 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1047 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1047 - 1039) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, p.Prime ∧ p < 1048 ∧ (Nat.sqrt (1048 - p)).Prime ∧ (2 * Nat.sqrt (1048 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1048 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1048 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, p.Prime ∧ p < 1049 ∧ (Nat.sqrt (1049 - p)).Prime ∧ (2 * Nat.sqrt (1049 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1049 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1049 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, p.Prime ∧ p < 1050 ∧ (Nat.sqrt (1050 - p)).Prime ∧ (2 * Nat.sqrt (1050 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1050 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1050 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1051 : ∃ p : ℕ, p.Prime ∧ p < 1051 ∧ (Nat.sqrt (1051 - p)).Prime ∧ (2 * Nat.sqrt (1051 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1051 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1051 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, p.Prime ∧ p < 1052 ∧ (Nat.sqrt (1052 - p)).Prime ∧ (2 * Nat.sqrt (1052 - p) + 1).Prime :=
  ⟨1039, by norm_num, by norm_num, by rw [show Nat.sqrt (1052 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1052 - 1039) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, p.Prime ∧ p < 1053 ∧ (Nat.sqrt (1053 - p)).Prime ∧ (2 * Nat.sqrt (1053 - p) + 1).Prime :=
  ⟨1049, by norm_num, by norm_num, by rw [show Nat.sqrt (1053 - 1049) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1053 - 1049) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, p.Prime ∧ p < 1054 ∧ (Nat.sqrt (1054 - p)).Prime ∧ (2 * Nat.sqrt (1054 - p) + 1).Prime :=
  ⟨1049, by norm_num, by norm_num, by rw [show Nat.sqrt (1054 - 1049) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1054 - 1049) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, p.Prime ∧ p < 1055 ∧ (Nat.sqrt (1055 - p)).Prime ∧ (2 * Nat.sqrt (1055 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1055 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1055 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, p.Prime ∧ p < 1056 ∧ (Nat.sqrt (1056 - p)).Prime ∧ (2 * Nat.sqrt (1056 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1056 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1056 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, p.Prime ∧ p < 1057 ∧ (Nat.sqrt (1057 - p)).Prime ∧ (2 * Nat.sqrt (1057 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1057 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1057 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, p.Prime ∧ p < 1058 ∧ (Nat.sqrt (1058 - p)).Prime ∧ (2 * Nat.sqrt (1058 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1058 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1058 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, p.Prime ∧ p < 1059 ∧ (Nat.sqrt (1059 - p)).Prime ∧ (2 * Nat.sqrt (1059 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1059 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1059 - 1051) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, p.Prime ∧ p < 1060 ∧ (Nat.sqrt (1060 - p)).Prime ∧ (2 * Nat.sqrt (1060 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1060 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1060 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, p.Prime ∧ p < 1061 ∧ (Nat.sqrt (1061 - p)).Prime ∧ (2 * Nat.sqrt (1061 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1061 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1061 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, p.Prime ∧ p < 1062 ∧ (Nat.sqrt (1062 - p)).Prime ∧ (2 * Nat.sqrt (1062 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1062 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1062 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, p.Prime ∧ p < 1063 ∧ (Nat.sqrt (1063 - p)).Prime ∧ (2 * Nat.sqrt (1063 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1063 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1063 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, p.Prime ∧ p < 1064 ∧ (Nat.sqrt (1064 - p)).Prime ∧ (2 * Nat.sqrt (1064 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1064 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1064 - 1051) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, p.Prime ∧ p < 1065 ∧ (Nat.sqrt (1065 - p)).Prime ∧ (2 * Nat.sqrt (1065 - p) + 1).Prime :=
  ⟨1061, by norm_num, by norm_num, by rw [show Nat.sqrt (1065 - 1061) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1065 - 1061) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, p.Prime ∧ p < 1066 ∧ (Nat.sqrt (1066 - p)).Prime ∧ (2 * Nat.sqrt (1066 - p) + 1).Prime :=
  ⟨1061, by norm_num, by norm_num, by rw [show Nat.sqrt (1066 - 1061) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1066 - 1061) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, p.Prime ∧ p < 1067 ∧ (Nat.sqrt (1067 - p)).Prime ∧ (2 * Nat.sqrt (1067 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1067 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1067 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, p.Prime ∧ p < 1068 ∧ (Nat.sqrt (1068 - p)).Prime ∧ (2 * Nat.sqrt (1068 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1068 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1068 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, p.Prime ∧ p < 1069 ∧ (Nat.sqrt (1069 - p)).Prime ∧ (2 * Nat.sqrt (1069 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1069 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1069 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, p.Prime ∧ p < 1070 ∧ (Nat.sqrt (1070 - p)).Prime ∧ (2 * Nat.sqrt (1070 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1070 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1070 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, p.Prime ∧ p < 1071 ∧ (Nat.sqrt (1071 - p)).Prime ∧ (2 * Nat.sqrt (1071 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1071 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1071 - 1063) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, p.Prime ∧ p < 1072 ∧ (Nat.sqrt (1072 - p)).Prime ∧ (2 * Nat.sqrt (1072 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1072 - 1063) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1072 - 1063) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, p.Prime ∧ p < 1073 ∧ (Nat.sqrt (1073 - p)).Prime ∧ (2 * Nat.sqrt (1073 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1073 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1073 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, p.Prime ∧ p < 1074 ∧ (Nat.sqrt (1074 - p)).Prime ∧ (2 * Nat.sqrt (1074 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1074 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1074 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, p.Prime ∧ p < 1075 ∧ (Nat.sqrt (1075 - p)).Prime ∧ (2 * Nat.sqrt (1075 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1075 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1075 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, p.Prime ∧ p < 1076 ∧ (Nat.sqrt (1076 - p)).Prime ∧ (2 * Nat.sqrt (1076 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1076 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1076 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, p.Prime ∧ p < 1077 ∧ (Nat.sqrt (1077 - p)).Prime ∧ (2 * Nat.sqrt (1077 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1077 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1077 - 1069) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, p.Prime ∧ p < 1078 ∧ (Nat.sqrt (1078 - p)).Prime ∧ (2 * Nat.sqrt (1078 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1078 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1078 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, p.Prime ∧ p < 1079 ∧ (Nat.sqrt (1079 - p)).Prime ∧ (2 * Nat.sqrt (1079 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1079 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1079 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, p.Prime ∧ p < 1080 ∧ (Nat.sqrt (1080 - p)).Prime ∧ (2 * Nat.sqrt (1080 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1080 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1080 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, p.Prime ∧ p < 1081 ∧ (Nat.sqrt (1081 - p)).Prime ∧ (2 * Nat.sqrt (1081 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1081 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1081 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, p.Prime ∧ p < 1082 ∧ (Nat.sqrt (1082 - p)).Prime ∧ (2 * Nat.sqrt (1082 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1082 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1082 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, p.Prime ∧ p < 1083 ∧ (Nat.sqrt (1083 - p)).Prime ∧ (2 * Nat.sqrt (1083 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1083 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1083 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, p.Prime ∧ p < 1084 ∧ (Nat.sqrt (1084 - p)).Prime ∧ (2 * Nat.sqrt (1084 - p) + 1).Prime :=
  ⟨1069, by norm_num, by norm_num, by rw [show Nat.sqrt (1084 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1084 - 1069) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, p.Prime ∧ p < 1085 ∧ (Nat.sqrt (1085 - p)).Prime ∧ (2 * Nat.sqrt (1085 - p) + 1).Prime :=
  ⟨1051, by norm_num, by norm_num, by rw [show Nat.sqrt (1085 - 1051) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1085 - 1051) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, p.Prime ∧ p < 1086 ∧ (Nat.sqrt (1086 - p)).Prime ∧ (2 * Nat.sqrt (1086 - p) + 1).Prime :=
  ⟨1061, by norm_num, by norm_num, by rw [show Nat.sqrt (1086 - 1061) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1086 - 1061) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, p.Prime ∧ p < 1087 ∧ (Nat.sqrt (1087 - p)).Prime ∧ (2 * Nat.sqrt (1087 - p) + 1).Prime :=
  ⟨1061, by norm_num, by norm_num, by rw [show Nat.sqrt (1087 - 1061) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1087 - 1061) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, p.Prime ∧ p < 1088 ∧ (Nat.sqrt (1088 - p)).Prime ∧ (2 * Nat.sqrt (1088 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1088 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1088 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, p.Prime ∧ p < 1089 ∧ (Nat.sqrt (1089 - p)).Prime ∧ (2 * Nat.sqrt (1089 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1089 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1089 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, p.Prime ∧ p < 1090 ∧ (Nat.sqrt (1090 - p)).Prime ∧ (2 * Nat.sqrt (1090 - p) + 1).Prime :=
  ⟨1063, by norm_num, by norm_num, by rw [show Nat.sqrt (1090 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1090 - 1063) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, p.Prime ∧ p < 1091 ∧ (Nat.sqrt (1091 - p)).Prime ∧ (2 * Nat.sqrt (1091 - p) + 1).Prime :=
  ⟨1087, by norm_num, by norm_num, by rw [show Nat.sqrt (1091 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1091 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, p.Prime ∧ p < 1092 ∧ (Nat.sqrt (1092 - p)).Prime ∧ (2 * Nat.sqrt (1092 - p) + 1).Prime :=
  ⟨1087, by norm_num, by norm_num, by rw [show Nat.sqrt (1092 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1092 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, p.Prime ∧ p < 1093 ∧ (Nat.sqrt (1093 - p)).Prime ∧ (2 * Nat.sqrt (1093 - p) + 1).Prime :=
  ⟨1087, by norm_num, by norm_num, by rw [show Nat.sqrt (1093 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1093 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, p.Prime ∧ p < 1094 ∧ (Nat.sqrt (1094 - p)).Prime ∧ (2 * Nat.sqrt (1094 - p) + 1).Prime :=
  ⟨1087, by norm_num, by norm_num, by rw [show Nat.sqrt (1094 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1094 - 1087) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, p.Prime ∧ p < 1095 ∧ (Nat.sqrt (1095 - p)).Prime ∧ (2 * Nat.sqrt (1095 - p) + 1).Prime :=
  ⟨1091, by norm_num, by norm_num, by rw [show Nat.sqrt (1095 - 1091) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1095 - 1091) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, p.Prime ∧ p < 1096 ∧ (Nat.sqrt (1096 - p)).Prime ∧ (2 * Nat.sqrt (1096 - p) + 1).Prime :=
  ⟨1091, by norm_num, by norm_num, by rw [show Nat.sqrt (1096 - 1091) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1096 - 1091) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, p.Prime ∧ p < 1097 ∧ (Nat.sqrt (1097 - p)).Prime ∧ (2 * Nat.sqrt (1097 - p) + 1).Prime :=
  ⟨1093, by norm_num, by norm_num, by rw [show Nat.sqrt (1097 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1097 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, p.Prime ∧ p < 1098 ∧ (Nat.sqrt (1098 - p)).Prime ∧ (2 * Nat.sqrt (1098 - p) + 1).Prime :=
  ⟨1093, by norm_num, by norm_num, by rw [show Nat.sqrt (1098 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1098 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, p.Prime ∧ p < 1099 ∧ (Nat.sqrt (1099 - p)).Prime ∧ (2 * Nat.sqrt (1099 - p) + 1).Prime :=
  ⟨1093, by norm_num, by norm_num, by rw [show Nat.sqrt (1099 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1099 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, p.Prime ∧ p < 1100 ∧ (Nat.sqrt (1100 - p)).Prime ∧ (2 * Nat.sqrt (1100 - p) + 1).Prime :=
  ⟨1093, by norm_num, by norm_num, by rw [show Nat.sqrt (1100 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1100 - 1093) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, p.Prime ∧ p < 1101 ∧ (Nat.sqrt (1101 - p)).Prime ∧ (2 * Nat.sqrt (1101 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1101 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1101 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, p.Prime ∧ p < 1102 ∧ (Nat.sqrt (1102 - p)).Prime ∧ (2 * Nat.sqrt (1102 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1102 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1102 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, p.Prime ∧ p < 1103 ∧ (Nat.sqrt (1103 - p)).Prime ∧ (2 * Nat.sqrt (1103 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1103 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1103 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, p.Prime ∧ p < 1104 ∧ (Nat.sqrt (1104 - p)).Prime ∧ (2 * Nat.sqrt (1104 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1104 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1104 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, p.Prime ∧ p < 1105 ∧ (Nat.sqrt (1105 - p)).Prime ∧ (2 * Nat.sqrt (1105 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1105 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1105 - 1097) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, p.Prime ∧ p < 1106 ∧ (Nat.sqrt (1106 - p)).Prime ∧ (2 * Nat.sqrt (1106 - p) + 1).Prime :=
  ⟨1097, by norm_num, by norm_num, by rw [show Nat.sqrt (1106 - 1097) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1106 - 1097) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, p.Prime ∧ p < 1107 ∧ (Nat.sqrt (1107 - p)).Prime ∧ (2 * Nat.sqrt (1107 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1107 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1107 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, p.Prime ∧ p < 1108 ∧ (Nat.sqrt (1108 - p)).Prime ∧ (2 * Nat.sqrt (1108 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1108 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1108 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, p.Prime ∧ p < 1109 ∧ (Nat.sqrt (1109 - p)).Prime ∧ (2 * Nat.sqrt (1109 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1109 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1109 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, p.Prime ∧ p < 1110 ∧ (Nat.sqrt (1110 - p)).Prime ∧ (2 * Nat.sqrt (1110 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1110 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1110 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, p.Prime ∧ p < 1111 ∧ (Nat.sqrt (1111 - p)).Prime ∧ (2 * Nat.sqrt (1111 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1111 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1111 - 1103) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, p.Prime ∧ p < 1112 ∧ (Nat.sqrt (1112 - p)).Prime ∧ (2 * Nat.sqrt (1112 - p) + 1).Prime :=
  ⟨1103, by norm_num, by norm_num, by rw [show Nat.sqrt (1112 - 1103) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1112 - 1103) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, p.Prime ∧ p < 1113 ∧ (Nat.sqrt (1113 - p)).Prime ∧ (2 * Nat.sqrt (1113 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1113 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1113 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, p.Prime ∧ p < 1114 ∧ (Nat.sqrt (1114 - p)).Prime ∧ (2 * Nat.sqrt (1114 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1114 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1114 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, p.Prime ∧ p < 1115 ∧ (Nat.sqrt (1115 - p)).Prime ∧ (2 * Nat.sqrt (1115 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1115 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1115 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, p.Prime ∧ p < 1116 ∧ (Nat.sqrt (1116 - p)).Prime ∧ (2 * Nat.sqrt (1116 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1116 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1116 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, p.Prime ∧ p < 1117 ∧ (Nat.sqrt (1117 - p)).Prime ∧ (2 * Nat.sqrt (1117 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1117 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1117 - 1109) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, p.Prime ∧ p < 1118 ∧ (Nat.sqrt (1118 - p)).Prime ∧ (2 * Nat.sqrt (1118 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1118 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1118 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, p.Prime ∧ p < 1119 ∧ (Nat.sqrt (1119 - p)).Prime ∧ (2 * Nat.sqrt (1119 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1119 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1119 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, p.Prime ∧ p < 1120 ∧ (Nat.sqrt (1120 - p)).Prime ∧ (2 * Nat.sqrt (1120 - p) + 1).Prime :=
  ⟨1109, by norm_num, by norm_num, by rw [show Nat.sqrt (1120 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1120 - 1109) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, p.Prime ∧ p < 1121 ∧ (Nat.sqrt (1121 - p)).Prime ∧ (2 * Nat.sqrt (1121 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1121 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1121 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, p.Prime ∧ p < 1122 ∧ (Nat.sqrt (1122 - p)).Prime ∧ (2 * Nat.sqrt (1122 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1122 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1122 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, p.Prime ∧ p < 1123 ∧ (Nat.sqrt (1123 - p)).Prime ∧ (2 * Nat.sqrt (1123 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1123 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1123 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, p.Prime ∧ p < 1124 ∧ (Nat.sqrt (1124 - p)).Prime ∧ (2 * Nat.sqrt (1124 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1124 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1124 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, p.Prime ∧ p < 1125 ∧ (Nat.sqrt (1125 - p)).Prime ∧ (2 * Nat.sqrt (1125 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1125 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1125 - 1117) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, p.Prime ∧ p < 1126 ∧ (Nat.sqrt (1126 - p)).Prime ∧ (2 * Nat.sqrt (1126 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1126 - 1117) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1126 - 1117) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, p.Prime ∧ p < 1127 ∧ (Nat.sqrt (1127 - p)).Prime ∧ (2 * Nat.sqrt (1127 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1127 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1127 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, p.Prime ∧ p < 1128 ∧ (Nat.sqrt (1128 - p)).Prime ∧ (2 * Nat.sqrt (1128 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1128 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1128 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, p.Prime ∧ p < 1129 ∧ (Nat.sqrt (1129 - p)).Prime ∧ (2 * Nat.sqrt (1129 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1129 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1129 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, p.Prime ∧ p < 1130 ∧ (Nat.sqrt (1130 - p)).Prime ∧ (2 * Nat.sqrt (1130 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1130 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1130 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, p.Prime ∧ p < 1131 ∧ (Nat.sqrt (1131 - p)).Prime ∧ (2 * Nat.sqrt (1131 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1131 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1131 - 1123) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, p.Prime ∧ p < 1132 ∧ (Nat.sqrt (1132 - p)).Prime ∧ (2 * Nat.sqrt (1132 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1132 - 1123) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1132 - 1123) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, p.Prime ∧ p < 1133 ∧ (Nat.sqrt (1133 - p)).Prime ∧ (2 * Nat.sqrt (1133 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1133 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1133 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, p.Prime ∧ p < 1134 ∧ (Nat.sqrt (1134 - p)).Prime ∧ (2 * Nat.sqrt (1134 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1134 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1134 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, p.Prime ∧ p < 1135 ∧ (Nat.sqrt (1135 - p)).Prime ∧ (2 * Nat.sqrt (1135 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1135 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1135 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, p.Prime ∧ p < 1136 ∧ (Nat.sqrt (1136 - p)).Prime ∧ (2 * Nat.sqrt (1136 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1136 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1136 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, p.Prime ∧ p < 1137 ∧ (Nat.sqrt (1137 - p)).Prime ∧ (2 * Nat.sqrt (1137 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1137 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1137 - 1129) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, p.Prime ∧ p < 1138 ∧ (Nat.sqrt (1138 - p)).Prime ∧ (2 * Nat.sqrt (1138 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1138 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1138 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, p.Prime ∧ p < 1139 ∧ (Nat.sqrt (1139 - p)).Prime ∧ (2 * Nat.sqrt (1139 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1139 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1139 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, p.Prime ∧ p < 1140 ∧ (Nat.sqrt (1140 - p)).Prime ∧ (2 * Nat.sqrt (1140 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1140 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1140 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, p.Prime ∧ p < 1141 ∧ (Nat.sqrt (1141 - p)).Prime ∧ (2 * Nat.sqrt (1141 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1141 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1141 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, p.Prime ∧ p < 1142 ∧ (Nat.sqrt (1142 - p)).Prime ∧ (2 * Nat.sqrt (1142 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1142 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1142 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, p.Prime ∧ p < 1143 ∧ (Nat.sqrt (1143 - p)).Prime ∧ (2 * Nat.sqrt (1143 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1143 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1143 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, p.Prime ∧ p < 1144 ∧ (Nat.sqrt (1144 - p)).Prime ∧ (2 * Nat.sqrt (1144 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1144 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1144 - 1129) = 3 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, p.Prime ∧ p < 1145 ∧ (Nat.sqrt (1145 - p)).Prime ∧ (2 * Nat.sqrt (1145 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1145 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1145 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, p.Prime ∧ p < 1146 ∧ (Nat.sqrt (1146 - p)).Prime ∧ (2 * Nat.sqrt (1146 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1146 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1146 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, p.Prime ∧ p < 1147 ∧ (Nat.sqrt (1147 - p)).Prime ∧ (2 * Nat.sqrt (1147 - p) + 1).Prime :=
  ⟨1117, by norm_num, by norm_num, by rw [show Nat.sqrt (1147 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1147 - 1117) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, p.Prime ∧ p < 1148 ∧ (Nat.sqrt (1148 - p)).Prime ∧ (2 * Nat.sqrt (1148 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1148 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1148 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, p.Prime ∧ p < 1149 ∧ (Nat.sqrt (1149 - p)).Prime ∧ (2 * Nat.sqrt (1149 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1149 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1149 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, p.Prime ∧ p < 1150 ∧ (Nat.sqrt (1150 - p)).Prime ∧ (2 * Nat.sqrt (1150 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1150 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1150 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, p.Prime ∧ p < 1151 ∧ (Nat.sqrt (1151 - p)).Prime ∧ (2 * Nat.sqrt (1151 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1151 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1151 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, p.Prime ∧ p < 1152 ∧ (Nat.sqrt (1152 - p)).Prime ∧ (2 * Nat.sqrt (1152 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1152 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1152 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, p.Prime ∧ p < 1153 ∧ (Nat.sqrt (1153 - p)).Prime ∧ (2 * Nat.sqrt (1153 - p) + 1).Prime :=
  ⟨1123, by norm_num, by norm_num, by rw [show Nat.sqrt (1153 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1153 - 1123) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, p.Prime ∧ p < 1154 ∧ (Nat.sqrt (1154 - p)).Prime ∧ (2 * Nat.sqrt (1154 - p) + 1).Prime :=
  ⟨1129, by norm_num, by norm_num, by rw [show Nat.sqrt (1154 - 1129) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1154 - 1129) = 5 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, p.Prime ∧ p < 1155 ∧ (Nat.sqrt (1155 - p)).Prime ∧ (2 * Nat.sqrt (1155 - p) + 1).Prime :=
  ⟨1151, by norm_num, by norm_num, by rw [show Nat.sqrt (1155 - 1151) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num, by rw [show Nat.sqrt (1155 - 1151) = 2 from le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))]; norm_num⟩
private theorem exists_block_1006_1025 (n : ℕ) (hlo : 1006 ≤ n) (hhi : n ≤ 1025) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem exists_block_1026_1045 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1045) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
private theorem exists_block_1046_1065 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1065) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
private theorem exists_block_1066_1085 (n : ℕ) (hlo : 1066 ≤ n) (hhi : n ≤ 1085) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
private theorem exists_block_1086_1105 (n : ℕ) (hlo : 1086 ≤ n) (hhi : n ≤ 1105) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
private theorem exists_block_1106_1125 (n : ℕ) (hlo : 1106 ≤ n) (hhi : n ≤ 1125) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem exists_block_1126_1145 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1145) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
private theorem exists_block_1146_1155 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1155) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  interval_cases n
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155

private theorem exists_of_range (n : ℕ) (hn : 1005 < n) (hN : n ≤ 1155) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact exists_block_1006_1025 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact exists_block_1026_1045 n h1026 (Nat.lt_succ_iff.mp h1046)
  rcases Nat.lt_or_ge n 1066 with h1066 | h1066
  · exact exists_block_1046_1065 n h1046 (Nat.lt_succ_iff.mp h1066)
  rcases Nat.lt_or_ge n 1086 with h1086 | h1086
  · exact exists_block_1066_1085 n h1066 (Nat.lt_succ_iff.mp h1086)
  rcases Nat.lt_or_ge n 1106 with h1106 | h1106
  · exact exists_block_1086_1105 n h1086 (Nat.lt_succ_iff.mp h1106)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact exists_block_1106_1125 n h1106 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact exists_block_1126_1145 n h1126 (Nat.lt_succ_iff.mp h1146)
  exact exists_block_1146_1155 n h1146 hN

def H1 : Prop :=
  ∀ n : ℕ, 1005 < n → n ≤ 1155 → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1155 < n → n ≤ 10 ^ 21 → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R2.H1 := by
  intro h1 h2 n hn hle
  rcases Nat.lt_or_ge 1155 n with h | h
  · exact h2 n h hle
  · exact h1 n hn h

end OMA.R_oeis_a237819_R1_H2_R2_H1_R1
