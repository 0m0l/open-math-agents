import OMAReductions.R_oeis_a144559_R1
import Mathlib

/-
  Every n with 1004 < n ≤ 1154 satisfies the leftover claim H2 of oeis-a144559.R1, by explicit witnesses.
  The leftover is every n > 1154.
-/

namespace OMA.R_oeis_a144559_R1_H2_R1

private theorem exists_1005 (_h4 : 4 < 1005) (_hlo : 1004 < 1005) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1005 := by
  refine ⟨991, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1006 (_h4 : 4 < 1006) (_hlo : 1004 < 1006) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1006 := by
  refine ⟨997, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1007 (_h4 : 4 < 1007) (_hlo : 1004 < 1007) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1007 := by
  refine ⟨773, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1008 (_h4 : 4 < 1008) (_hlo : 1004 < 1008) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1008 := by
  refine ⟨863, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1009 (_h4 : 4 < 1009) (_hlo : 1004 < 1009) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1009 := by
  refine ⟨953, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1010 (_h4 : 4 < 1010) (_hlo : 1004 < 1010) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1010 := by
  refine ⟨863, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1011 (_h4 : 4 < 1011) (_hlo : 1004 < 1011) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1011 := by
  refine ⟨1009, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1012 (_h4 : 4 < 1012) (_hlo : 1004 < 1012) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1012 := by
  refine ⟨1009, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1013 (_h4 : 4 < 1013) (_hlo : 1004 < 1013) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1013 := by
  refine ⟨1009, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1014 (_h4 : 4 < 1014) (_hlo : 1004 < 1014) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1014 := by
  refine ⟨1009, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1015 (_h4 : 4 < 1015) (_hlo : 1004 < 1015) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1015 := by
  refine ⟨1013, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1016 (_h4 : 4 < 1016) (_hlo : 1004 < 1016) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1016 := by
  refine ⟨1013, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1017 (_h4 : 4 < 1017) (_hlo : 1004 < 1017) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1017 := by
  refine ⟨1013, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1018 (_h4 : 4 < 1018) (_hlo : 1004 < 1018) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1018 := by
  refine ⟨1009, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1019 (_h4 : 4 < 1019) (_hlo : 1004 < 1019) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1019 := by
  refine ⟨1013, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1020 (_h4 : 4 < 1020) (_hlo : 1004 < 1020) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1020 := by
  refine ⟨409, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1021 (_h4 : 4 < 1021) (_hlo : 1004 < 1021) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1021 := by
  refine ⟨1019, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1022 (_h4 : 4 < 1022) (_hlo : 1004 < 1022) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1022 := by
  refine ⟨1019, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1023 (_h4 : 4 < 1023) (_hlo : 1004 < 1023) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1023 := by
  refine ⟨1021, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1024 (_h4 : 4 < 1024) (_hlo : 1004 < 1024) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1024 := by
  refine ⟨1021, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1025 (_h4 : 4 < 1025) (_hlo : 1004 < 1025) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1025 := by
  refine ⟨1021, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1026 (_h4 : 4 < 1026) (_hlo : 1004 < 1026) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1026 := by
  refine ⟨991, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1027 (_h4 : 4 < 1027) (_hlo : 1004 < 1027) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1027 := by
  refine ⟨1021, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1028 (_h4 : 4 < 1028) (_hlo : 1004 < 1028) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1028 := by
  refine ⟨1019, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1029 (_h4 : 4 < 1029) (_hlo : 1004 < 1029) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1029 := by
  refine ⟨41, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1030 (_h4 : 4 < 1030) (_hlo : 1004 < 1030) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1030 := by
  refine ⟨1021, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1031 (_h4 : 4 < 1031) (_hlo : 1004 < 1031) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1031 := by
  refine ⟨1009, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1032 (_h4 : 4 < 1032) (_hlo : 1004 < 1032) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1032 := by
  refine ⟨997, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1033 (_h4 : 4 < 1033) (_hlo : 1004 < 1033) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1033 := by
  refine ⟨1031, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1034 (_h4 : 4 < 1034) (_hlo : 1004 < 1034) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1034 := by
  refine ⟨1031, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1035 (_h4 : 4 < 1035) (_hlo : 1004 < 1035) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1035 := by
  refine ⟨1033, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1036 (_h4 : 4 < 1036) (_hlo : 1004 < 1036) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1036 := by
  refine ⟨1033, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1037 (_h4 : 4 < 1037) (_hlo : 1004 < 1037) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1037 := by
  refine ⟨1033, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1038 (_h4 : 4 < 1038) (_hlo : 1004 < 1038) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1038 := by
  refine ⟨1033, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1039 (_h4 : 4 < 1039) (_hlo : 1004 < 1039) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1039 := by
  refine ⟨1033, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1040 (_h4 : 4 < 1040) (_hlo : 1004 < 1040) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1040 := by
  refine ⟨1031, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1041 (_h4 : 4 < 1041) (_hlo : 1004 < 1041) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1041 := by
  refine ⟨1039, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1042 (_h4 : 4 < 1042) (_hlo : 1004 < 1042) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1042 := by
  refine ⟨1039, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1043 (_h4 : 4 < 1043) (_hlo : 1004 < 1043) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1043 := by
  refine ⟨1039, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1044 (_h4 : 4 < 1044) (_hlo : 1004 < 1044) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1044 := by
  refine ⟨1009, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1045 (_h4 : 4 < 1045) (_hlo : 1004 < 1045) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1045 := by
  refine ⟨1039, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1046 (_h4 : 4 < 1046) (_hlo : 1004 < 1046) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1046 := by
  refine ⟨1009, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1047 (_h4 : 4 < 1047) (_hlo : 1004 < 1047) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1047 := by
  refine ⟨1033, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1048 (_h4 : 4 < 1048) (_hlo : 1004 < 1048) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1048 := by
  refine ⟨1039, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1049 (_h4 : 4 < 1049) (_hlo : 1004 < 1049) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1049 := by
  refine ⟨61, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1050 (_h4 : 4 < 1050) (_hlo : 1004 < 1050) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1050 := by
  refine ⟨439, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1051 (_h4 : 4 < 1051) (_hlo : 1004 < 1051) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1051 := by
  refine ⟨1049, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1052 (_h4 : 4 < 1052) (_hlo : 1004 < 1052) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1052 := by
  refine ⟨1049, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1053 (_h4 : 4 < 1053) (_hlo : 1004 < 1053) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1053 := by
  refine ⟨1051, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1054 (_h4 : 4 < 1054) (_hlo : 1004 < 1054) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1054 := by
  refine ⟨1051, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1055 (_h4 : 4 < 1055) (_hlo : 1004 < 1055) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1055 := by
  refine ⟨1051, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1056 (_h4 : 4 < 1056) (_hlo : 1004 < 1056) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1056 := by
  refine ⟨1021, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1057 (_h4 : 4 < 1057) (_hlo : 1004 < 1057) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1057 := by
  refine ⟨1051, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1058 (_h4 : 4 < 1058) (_hlo : 1004 < 1058) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1058 := by
  refine ⟨1049, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1059 (_h4 : 4 < 1059) (_hlo : 1004 < 1059) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1059 := by
  refine ⟨71, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1060 (_h4 : 4 < 1060) (_hlo : 1004 < 1060) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1060 := by
  refine ⟨1051, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1061 (_h4 : 4 < 1061) (_hlo : 1004 < 1061) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1061 := by
  refine ⟨1039, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1062 (_h4 : 4 < 1062) (_hlo : 1004 < 1062) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1062 := by
  refine ⟨1051, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1063 (_h4 : 4 < 1063) (_hlo : 1004 < 1063) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1063 := by
  refine ⟨1061, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1064 (_h4 : 4 < 1064) (_hlo : 1004 < 1064) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1064 := by
  refine ⟨1061, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1065 (_h4 : 4 < 1065) (_hlo : 1004 < 1065) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1065 := by
  refine ⟨1063, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1066 (_h4 : 4 < 1066) (_hlo : 1004 < 1066) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1066 := by
  refine ⟨1063, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1067 (_h4 : 4 < 1067) (_hlo : 1004 < 1067) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1067 := by
  refine ⟨1063, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1068 (_h4 : 4 < 1068) (_hlo : 1004 < 1068) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1068 := by
  refine ⟨1033, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1069 (_h4 : 4 < 1069) (_hlo : 1004 < 1069) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1069 := by
  refine ⟨1063, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1070 (_h4 : 4 < 1070) (_hlo : 1004 < 1070) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1070 := by
  refine ⟨1061, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1071 (_h4 : 4 < 1071) (_hlo : 1004 < 1071) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1071 := by
  refine ⟨1069, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1072 (_h4 : 4 < 1072) (_hlo : 1004 < 1072) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1072 := by
  refine ⟨1069, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1073 (_h4 : 4 < 1073) (_hlo : 1004 < 1073) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1073 := by
  refine ⟨1069, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1074 (_h4 : 4 < 1074) (_hlo : 1004 < 1074) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1074 := by
  refine ⟨1039, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1075 (_h4 : 4 < 1075) (_hlo : 1004 < 1075) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1075 := by
  refine ⟨1069, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1076 (_h4 : 4 < 1076) (_hlo : 1004 < 1076) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1076 := by
  refine ⟨1039, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1077 (_h4 : 4 < 1077) (_hlo : 1004 < 1077) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1077 := by
  refine ⟨1063, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1078 (_h4 : 4 < 1078) (_hlo : 1004 < 1078) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1078 := by
  refine ⟨1069, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1079 (_h4 : 4 < 1079) (_hlo : 1004 < 1079) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1079 := by
  refine ⟨701, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1080 (_h4 : 4 < 1080) (_hlo : 1004 < 1080) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1080 := by
  refine ⟨1069, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1081 (_h4 : 4 < 1081) (_hlo : 1004 < 1081) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1081 := by
  refine ⟨991, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1082 (_h4 : 4 < 1082) (_hlo : 1004 < 1082) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1082 := by
  refine ⟨937, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1083 (_h4 : 4 < 1083) (_hlo : 1004 < 1083) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1083 := by
  refine ⟨1069, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1084 (_h4 : 4 < 1084) (_hlo : 1004 < 1084) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1084 := by
  refine ⟨1049, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1085 (_h4 : 4 < 1085) (_hlo : 1004 < 1085) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1085 := by
  refine ⟨1063, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1086 (_h4 : 4 < 1086) (_hlo : 1004 < 1086) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1086 := by
  refine ⟨1051, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1087 (_h4 : 4 < 1087) (_hlo : 1004 < 1087) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1087 := by
  refine ⟨1031, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1088 (_h4 : 4 < 1088) (_hlo : 1004 < 1088) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1088 := by
  refine ⟨1051, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1089 (_h4 : 4 < 1089) (_hlo : 1004 < 1089) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1089 := by
  refine ⟨1087, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1090 (_h4 : 4 < 1090) (_hlo : 1004 < 1090) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1090 := by
  refine ⟨1087, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1091 (_h4 : 4 < 1091) (_hlo : 1004 < 1091) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1091 := by
  refine ⟨1087, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1092 (_h4 : 4 < 1092) (_hlo : 1004 < 1092) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1092 := by
  refine ⟨947, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1093 (_h4 : 4 < 1093) (_hlo : 1004 < 1093) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1093 := by
  refine ⟨1091, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1094 (_h4 : 4 < 1094) (_hlo : 1004 < 1094) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1094 := by
  refine ⟨1091, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1095 (_h4 : 4 < 1095) (_hlo : 1004 < 1095) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1095 := by
  refine ⟨1093, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1096 (_h4 : 4 < 1096) (_hlo : 1004 < 1096) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1096 := by
  refine ⟨1093, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1097 (_h4 : 4 < 1097) (_hlo : 1004 < 1097) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1097 := by
  refine ⟨1093, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1098 (_h4 : 4 < 1098) (_hlo : 1004 < 1098) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1098 := by
  refine ⟨1063, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1099 (_h4 : 4 < 1099) (_hlo : 1004 < 1099) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1099 := by
  refine ⟨1097, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1100 (_h4 : 4 < 1100) (_hlo : 1004 < 1100) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1100 := by
  refine ⟨1097, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1101 (_h4 : 4 < 1101) (_hlo : 1004 < 1101) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1101 := by
  refine ⟨1097, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1102 (_h4 : 4 < 1102) (_hlo : 1004 < 1102) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1102 := by
  refine ⟨1093, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1103 (_h4 : 4 < 1103) (_hlo : 1004 < 1103) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1103 := by
  refine ⟨1097, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1104 (_h4 : 4 < 1104) (_hlo : 1004 < 1104) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1104 := by
  refine ⟨1069, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1105 (_h4 : 4 < 1105) (_hlo : 1004 < 1105) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1105 := by
  refine ⟨1103, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1106 (_h4 : 4 < 1106) (_hlo : 1004 < 1106) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1106 := by
  refine ⟨1103, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1107 (_h4 : 4 < 1107) (_hlo : 1004 < 1107) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1107 := by
  refine ⟨1103, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1108 (_h4 : 4 < 1108) (_hlo : 1004 < 1108) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1108 := by
  refine ⟨1103, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1109 (_h4 : 4 < 1109) (_hlo : 1004 < 1109) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1109 := by
  refine ⟨1103, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1110 (_h4 : 4 < 1110) (_hlo : 1004 < 1110) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1110 := by
  refine ⟨499, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1111 (_h4 : 4 < 1111) (_hlo : 1004 < 1111) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1111 := by
  refine ⟨1109, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1112 (_h4 : 4 < 1112) (_hlo : 1004 < 1112) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1112 := by
  refine ⟨1109, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1113 (_h4 : 4 < 1113) (_hlo : 1004 < 1113) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1113 := by
  refine ⟨1109, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1114 (_h4 : 4 < 1114) (_hlo : 1004 < 1114) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1114 := by
  refine ⟨503, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1115 (_h4 : 4 < 1115) (_hlo : 1004 < 1115) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1115 := by
  refine ⟨1109, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1116 (_h4 : 4 < 1116) (_hlo : 1004 < 1116) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1116 := by
  refine ⟨971, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1117 (_h4 : 4 < 1117) (_hlo : 1004 < 1117) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1117 := by
  refine ⟨1103, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1118 (_h4 : 4 < 1118) (_hlo : 1004 < 1118) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1118 := by
  refine ⟨1109, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1119 (_h4 : 4 < 1119) (_hlo : 1004 < 1119) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1119 := by
  refine ⟨1117, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1120 (_h4 : 4 < 1120) (_hlo : 1004 < 1120) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1120 := by
  refine ⟨1117, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1121 (_h4 : 4 < 1121) (_hlo : 1004 < 1121) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1121 := by
  refine ⟨1117, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1122 (_h4 : 4 < 1122) (_hlo : 1004 < 1122) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1122 := by
  refine ⟨1087, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1123 (_h4 : 4 < 1123) (_hlo : 1004 < 1123) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1123 := by
  refine ⟨1117, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1124 (_h4 : 4 < 1124) (_hlo : 1004 < 1124) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1124 := by
  refine ⟨1087, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1125 (_h4 : 4 < 1125) (_hlo : 1004 < 1125) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1125 := by
  refine ⟨1123, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1126 (_h4 : 4 < 1126) (_hlo : 1004 < 1126) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1126 := by
  refine ⟨1123, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1127 (_h4 : 4 < 1127) (_hlo : 1004 < 1127) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1127 := by
  refine ⟨1123, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1128 (_h4 : 4 < 1128) (_hlo : 1004 < 1128) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1128 := by
  refine ⟨1093, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1129 (_h4 : 4 < 1129) (_hlo : 1004 < 1129) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1129 := by
  refine ⟨1123, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1130 (_h4 : 4 < 1130) (_hlo : 1004 < 1130) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1130 := by
  refine ⟨1093, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1131 (_h4 : 4 < 1131) (_hlo : 1004 < 1131) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1131 := by
  refine ⟨1129, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1132 (_h4 : 4 < 1132) (_hlo : 1004 < 1132) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1132 := by
  refine ⟨1129, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1133 (_h4 : 4 < 1133) (_hlo : 1004 < 1133) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1133 := by
  refine ⟨1129, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1134 (_h4 : 4 < 1134) (_hlo : 1004 < 1134) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1134 := by
  refine ⟨523, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1135 (_h4 : 4 < 1135) (_hlo : 1004 < 1135) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1135 := by
  refine ⟨1129, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1136 (_h4 : 4 < 1136) (_hlo : 1004 < 1136) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1136 := by
  refine ⟨991, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1137 (_h4 : 4 < 1137) (_hlo : 1004 < 1137) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1137 := by
  refine ⟨1123, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1138 (_h4 : 4 < 1138) (_hlo : 1004 < 1138) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1138 := by
  refine ⟨1129, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1139 (_h4 : 4 < 1139) (_hlo : 1004 < 1139) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1139 := by
  refine ⟨1117, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1140 (_h4 : 4 < 1140) (_hlo : 1004 < 1140) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1140 := by
  refine ⟨1129, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1141 (_h4 : 4 < 1141) (_hlo : 1004 < 1141) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1141 := by
  refine ⟨1051, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1142 (_h4 : 4 < 1142) (_hlo : 1004 < 1142) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1142 := by
  refine ⟨997, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1143 (_h4 : 4 < 1143) (_hlo : 1004 < 1143) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1143 := by
  refine ⟨1129, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1144 (_h4 : 4 < 1144) (_hlo : 1004 < 1144) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1144 := by
  refine ⟨1109, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1145 (_h4 : 4 < 1145) (_hlo : 1004 < 1145) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1145 := by
  refine ⟨1123, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1146 (_h4 : 4 < 1146) (_hlo : 1004 < 1146) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1146 := by
  refine ⟨1109, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1147 (_h4 : 4 < 1147) (_hlo : 1004 < 1147) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1147 := by
  refine ⟨1091, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1148 (_h4 : 4 < 1148) (_hlo : 1004 < 1148) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1148 := by
  refine ⟨1109, 5, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1149 (_h4 : 4 < 1149) (_hlo : 1004 < 1149) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1149 := by
  refine ⟨1093, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1150 (_h4 : 4 < 1150) (_hlo : 1004 < 1150) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1150 := by
  refine ⟨1129, 7, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 7 = 13 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1151 (_h4 : 4 < 1151) (_hlo : 1004 < 1151) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1151 := by
  refine ⟨1129, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1152 (_h4 : 4 < 1152) (_hlo : 1004 < 1152) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1152 := by
  refine ⟨1117, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1153 (_h4 : 4 < 1153) (_hlo : 1004 < 1153) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1153 := by
  refine ⟨1151, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1154 (_h4 : 4 < 1154) (_hlo : 1004 < 1154) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1154 := by
  refine ⟨1151, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_block_1005_1024 (n : ℕ) (hlo : 1005 ≤ n) (hhi : n ≤ 1024) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1005 _h4 _hlo
  · exact exists_1006 _h4 _hlo
  · exact exists_1007 _h4 _hlo
  · exact exists_1008 _h4 _hlo
  · exact exists_1009 _h4 _hlo
  · exact exists_1010 _h4 _hlo
  · exact exists_1011 _h4 _hlo
  · exact exists_1012 _h4 _hlo
  · exact exists_1013 _h4 _hlo
  · exact exists_1014 _h4 _hlo
  · exact exists_1015 _h4 _hlo
  · exact exists_1016 _h4 _hlo
  · exact exists_1017 _h4 _hlo
  · exact exists_1018 _h4 _hlo
  · exact exists_1019 _h4 _hlo
  · exact exists_1020 _h4 _hlo
  · exact exists_1021 _h4 _hlo
  · exact exists_1022 _h4 _hlo
  · exact exists_1023 _h4 _hlo
  · exact exists_1024 _h4 _hlo
private theorem exists_block_1025_1044 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n ≤ 1044) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1025 _h4 _hlo
  · exact exists_1026 _h4 _hlo
  · exact exists_1027 _h4 _hlo
  · exact exists_1028 _h4 _hlo
  · exact exists_1029 _h4 _hlo
  · exact exists_1030 _h4 _hlo
  · exact exists_1031 _h4 _hlo
  · exact exists_1032 _h4 _hlo
  · exact exists_1033 _h4 _hlo
  · exact exists_1034 _h4 _hlo
  · exact exists_1035 _h4 _hlo
  · exact exists_1036 _h4 _hlo
  · exact exists_1037 _h4 _hlo
  · exact exists_1038 _h4 _hlo
  · exact exists_1039 _h4 _hlo
  · exact exists_1040 _h4 _hlo
  · exact exists_1041 _h4 _hlo
  · exact exists_1042 _h4 _hlo
  · exact exists_1043 _h4 _hlo
  · exact exists_1044 _h4 _hlo
private theorem exists_block_1045_1064 (n : ℕ) (hlo : 1045 ≤ n) (hhi : n ≤ 1064) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1045 _h4 _hlo
  · exact exists_1046 _h4 _hlo
  · exact exists_1047 _h4 _hlo
  · exact exists_1048 _h4 _hlo
  · exact exists_1049 _h4 _hlo
  · exact exists_1050 _h4 _hlo
  · exact exists_1051 _h4 _hlo
  · exact exists_1052 _h4 _hlo
  · exact exists_1053 _h4 _hlo
  · exact exists_1054 _h4 _hlo
  · exact exists_1055 _h4 _hlo
  · exact exists_1056 _h4 _hlo
  · exact exists_1057 _h4 _hlo
  · exact exists_1058 _h4 _hlo
  · exact exists_1059 _h4 _hlo
  · exact exists_1060 _h4 _hlo
  · exact exists_1061 _h4 _hlo
  · exact exists_1062 _h4 _hlo
  · exact exists_1063 _h4 _hlo
  · exact exists_1064 _h4 _hlo
private theorem exists_block_1065_1084 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1084) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1065 _h4 _hlo
  · exact exists_1066 _h4 _hlo
  · exact exists_1067 _h4 _hlo
  · exact exists_1068 _h4 _hlo
  · exact exists_1069 _h4 _hlo
  · exact exists_1070 _h4 _hlo
  · exact exists_1071 _h4 _hlo
  · exact exists_1072 _h4 _hlo
  · exact exists_1073 _h4 _hlo
  · exact exists_1074 _h4 _hlo
  · exact exists_1075 _h4 _hlo
  · exact exists_1076 _h4 _hlo
  · exact exists_1077 _h4 _hlo
  · exact exists_1078 _h4 _hlo
  · exact exists_1079 _h4 _hlo
  · exact exists_1080 _h4 _hlo
  · exact exists_1081 _h4 _hlo
  · exact exists_1082 _h4 _hlo
  · exact exists_1083 _h4 _hlo
  · exact exists_1084 _h4 _hlo
private theorem exists_block_1085_1104 (n : ℕ) (hlo : 1085 ≤ n) (hhi : n ≤ 1104) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1085 _h4 _hlo
  · exact exists_1086 _h4 _hlo
  · exact exists_1087 _h4 _hlo
  · exact exists_1088 _h4 _hlo
  · exact exists_1089 _h4 _hlo
  · exact exists_1090 _h4 _hlo
  · exact exists_1091 _h4 _hlo
  · exact exists_1092 _h4 _hlo
  · exact exists_1093 _h4 _hlo
  · exact exists_1094 _h4 _hlo
  · exact exists_1095 _h4 _hlo
  · exact exists_1096 _h4 _hlo
  · exact exists_1097 _h4 _hlo
  · exact exists_1098 _h4 _hlo
  · exact exists_1099 _h4 _hlo
  · exact exists_1100 _h4 _hlo
  · exact exists_1101 _h4 _hlo
  · exact exists_1102 _h4 _hlo
  · exact exists_1103 _h4 _hlo
  · exact exists_1104 _h4 _hlo
private theorem exists_block_1105_1124 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1124) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1105 _h4 _hlo
  · exact exists_1106 _h4 _hlo
  · exact exists_1107 _h4 _hlo
  · exact exists_1108 _h4 _hlo
  · exact exists_1109 _h4 _hlo
  · exact exists_1110 _h4 _hlo
  · exact exists_1111 _h4 _hlo
  · exact exists_1112 _h4 _hlo
  · exact exists_1113 _h4 _hlo
  · exact exists_1114 _h4 _hlo
  · exact exists_1115 _h4 _hlo
  · exact exists_1116 _h4 _hlo
  · exact exists_1117 _h4 _hlo
  · exact exists_1118 _h4 _hlo
  · exact exists_1119 _h4 _hlo
  · exact exists_1120 _h4 _hlo
  · exact exists_1121 _h4 _hlo
  · exact exists_1122 _h4 _hlo
  · exact exists_1123 _h4 _hlo
  · exact exists_1124 _h4 _hlo
private theorem exists_block_1125_1144 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1144) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1125 _h4 _hlo
  · exact exists_1126 _h4 _hlo
  · exact exists_1127 _h4 _hlo
  · exact exists_1128 _h4 _hlo
  · exact exists_1129 _h4 _hlo
  · exact exists_1130 _h4 _hlo
  · exact exists_1131 _h4 _hlo
  · exact exists_1132 _h4 _hlo
  · exact exists_1133 _h4 _hlo
  · exact exists_1134 _h4 _hlo
  · exact exists_1135 _h4 _hlo
  · exact exists_1136 _h4 _hlo
  · exact exists_1137 _h4 _hlo
  · exact exists_1138 _h4 _hlo
  · exact exists_1139 _h4 _hlo
  · exact exists_1140 _h4 _hlo
  · exact exists_1141 _h4 _hlo
  · exact exists_1142 _h4 _hlo
  · exact exists_1143 _h4 _hlo
  · exact exists_1144 _h4 _hlo
private theorem exists_block_1145_1154 (n : ℕ) (hlo : 1145 ≤ n) (hhi : n ≤ 1154) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1145 _h4 _hlo
  · exact exists_1146 _h4 _hlo
  · exact exists_1147 _h4 _hlo
  · exact exists_1148 _h4 _hlo
  · exact exists_1149 _h4 _hlo
  · exact exists_1150 _h4 _hlo
  · exact exists_1151 _h4 _hlo
  · exact exists_1152 _h4 _hlo
  · exact exists_1153 _h4 _hlo
  · exact exists_1154 _h4 _hlo

private theorem exists_of_range (n : ℕ) (hn : 1004 < n) (hN : n ≤ 1154) (_h4 : 4 < n) (_hlo : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  rcases Nat.lt_or_ge n 1025 with h1025 | h1025
  · exact exists_block_1005_1024 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1025) _h4 _hlo
  rcases Nat.lt_or_ge n 1045 with h1045 | h1045
  · exact exists_block_1025_1044 n h1025 (Nat.lt_succ_iff.mp h1045) _h4 _hlo
  rcases Nat.lt_or_ge n 1065 with h1065 | h1065
  · exact exists_block_1045_1064 n h1045 (Nat.lt_succ_iff.mp h1065) _h4 _hlo
  rcases Nat.lt_or_ge n 1085 with h1085 | h1085
  · exact exists_block_1065_1084 n h1065 (Nat.lt_succ_iff.mp h1085) _h4 _hlo
  rcases Nat.lt_or_ge n 1105 with h1105 | h1105
  · exact exists_block_1085_1104 n h1085 (Nat.lt_succ_iff.mp h1105) _h4 _hlo
  rcases Nat.lt_or_ge n 1125 with h1125 | h1125
  · exact exists_block_1105_1124 n h1105 (Nat.lt_succ_iff.mp h1125) _h4 _hlo
  rcases Nat.lt_or_ge n 1145 with h1145 | h1145
  · exact exists_block_1125_1144 n h1125 (Nat.lt_succ_iff.mp h1145) _h4 _hlo
  exact exists_block_1145_1154 n h1145 hN _h4 _hlo

def H1 : Prop :=
  ∀ n : ℕ, 1004 < n → n ≤ 1154 → 4 < n → 1004 < n →
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

def H2 : Prop :=
  ∀ n : ℕ, 1154 < n → 4 < n → 1004 < n →
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

theorem H1_holds : H1 := by
  intro n hn hN _h4 _hlo
  exact exists_of_range n hn hN _h4 _hlo

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1.H2 := by
  intro h1 h2 n h4 hlo
  rcases Nat.lt_or_ge 1154 n with h | h
  · exact h2 n h h4 hlo
  · exact h1 n hlo h h4 hlo

end OMA.R_oeis_a144559_R1_H2_R1
