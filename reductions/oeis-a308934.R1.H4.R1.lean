import OMAReductions.R_oeis_a308934_R1
import Mathlib

/-
  Every n with 1000000000 < n ≤ 1000000150 is (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + 2*y^2, by explicit witnesses.
  The leftover is every n > 1000000150.
-/

namespace OMA.R_oeis_a308934_R1_H4_R1

private theorem exists_1000000001 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000001 :=
  by exact ⟨0, 0, 4, 0, 31184, 3712, by norm_num⟩
private theorem exists_1000000002 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000002 :=
  by exact ⟨0, 0, 3, 0, 9937, 21228, by norm_num⟩
private theorem exists_1000000003 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000003 :=
  by exact ⟨0, 0, 2, 0, 8928, 21451, by norm_num⟩
private theorem exists_1000000004 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000004 :=
  by exact ⟨0, 0, 2, 0, 19033, 17857, by norm_num⟩
private theorem exists_1000000005 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000005 :=
  by exact ⟨0, 0, 0, 1, 31621, 237, by norm_num⟩
private theorem exists_1000000006 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000006 :=
  by exact ⟨0, 0, 0, 0, 28074, 10292, by norm_num⟩
private theorem exists_1000000007 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000007 :=
  by exact ⟨0, 0, 3, 0, 31318, 3097, by norm_num⟩
private theorem exists_1000000008 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000008 :=
  by exact ⟨0, 0, 0, 0, 31334, 3015, by norm_num⟩
private theorem exists_1000000009 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000009 :=
  by exact ⟨0, 0, 1, 0, 28074, 10292, by norm_num⟩
private theorem exists_1000000010 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000010 :=
  by exact ⟨0, 0, 2, 0, 31349, 2936, by norm_num⟩
private theorem exists_1000000011 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000011 :=
  by exact ⟨0, 0, 0, 0, 29953, 7170, by norm_num⟩
private theorem exists_1000000012 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000012 :=
  by exact ⟨0, 0, 0, 1, 8928, 21451, by norm_num⟩
private theorem exists_1000000013 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000013 :=
  by exact ⟨0, 0, 0, 1, 19033, 17857, by norm_num⟩
private theorem exists_1000000014 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000014 :=
  by exact ⟨0, 0, 1, 0, 29953, 7170, by norm_num⟩
private theorem exists_1000000015 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000015 :=
  by exact ⟨0, 1, 3, 0, 31318, 3097, by norm_num⟩
private theorem exists_1000000016 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000016 :=
  by exact ⟨0, 1, 0, 0, 31334, 3015, by norm_num⟩
private theorem exists_1000000017 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000017 :=
  by exact ⟨0, 0, 2, 2, 26896, 11760, by norm_num⟩
private theorem exists_1000000018 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000018 :=
  by exact ⟨0, 0, 0, 0, 31596, 920, by norm_num⟩
private theorem exists_1000000019 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000019 :=
  by exact ⟨0, 0, 0, 0, 30947, 4598, by norm_num⟩
private theorem exists_1000000020 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000020 :=
  by exact ⟨0, 0, 0, 0, 9584, 21309, by norm_num⟩
private theorem exists_1000000021 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000021 :=
  by exact ⟨0, 0, 0, 0, 25641, 13087, by norm_num⟩
private theorem exists_1000000022 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000022 :=
  by exact ⟨0, 0, 1, 0, 30947, 4598, by norm_num⟩
private theorem exists_1000000023 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000023 :=
  by exact ⟨0, 0, 1, 0, 9584, 21309, by norm_num⟩
private theorem exists_1000000024 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000024 :=
  by exact ⟨0, 0, 1, 0, 25641, 13087, by norm_num⟩
private theorem exists_1000000025 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000025 :=
  by exact ⟨0, 0, 4, 0, 29804, 7474, by norm_num⟩
private theorem exists_1000000026 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000026 :=
  by exact ⟨0, 0, 0, 0, 9436, 21342, by norm_num⟩
private theorem exists_1000000027 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000027 :=
  by exact ⟨0, 0, 1, 2, 31578, 1189, by norm_num⟩
private theorem exists_1000000028 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000028 :=
  by exact ⟨0, 0, 3, 0, 31595, 937, by norm_num⟩
private theorem exists_1000000029 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000029 :=
  by exact ⟨0, 0, 1, 0, 9436, 21342, by norm_num⟩
private theorem exists_1000000030 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000030 :=
  by exact ⟨0, 0, 0, 1, 28074, 10292, by norm_num⟩
private theorem exists_1000000031 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000031 :=
  by exact ⟨0, 1, 1, 0, 9584, 21309, by norm_num⟩
private theorem exists_1000000032 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000032 :=
  by exact ⟨0, 0, 0, 1, 31334, 3015, by norm_num⟩
private theorem exists_1000000033 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000033 :=
  by exact ⟨0, 0, 2, 0, 31596, 920, by norm_num⟩
private theorem exists_1000000034 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000034 :=
  by exact ⟨0, 0, 2, 0, 30947, 4598, by norm_num⟩
private theorem exists_1000000035 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000035 :=
  by exact ⟨0, 0, 0, 0, 30811, 5034, by norm_num⟩
private theorem exists_1000000036 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000036 :=
  by exact ⟨0, 0, 0, 0, 23028, 15325, by norm_num⟩
private theorem exists_1000000037 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000037 :=
  by exact ⟨0, 0, 5, 0, 31618, 388, by norm_num⟩
private theorem exists_1000000038 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000038 :=
  by exact ⟨0, 0, 1, 0, 30811, 5034, by norm_num⟩
private theorem exists_1000000039 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000039 :=
  by exact ⟨0, 0, 1, 0, 23028, 15325, by norm_num⟩
private theorem exists_1000000040 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000040 :=
  by exact ⟨0, 0, 0, 0, 19594, 17551, by norm_num⟩
private theorem exists_1000000041 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000041 :=
  by exact ⟨0, 0, 2, 0, 9436, 21342, by norm_num⟩
private theorem exists_1000000042 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000042 :=
  by exact ⟨0, 0, 0, 1, 31596, 920, by norm_num⟩
private theorem exists_1000000043 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000043 :=
  by exact ⟨0, 0, 0, 0, 31613, 556, by norm_num⟩
private theorem exists_1000000044 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000044 :=
  by exact ⟨0, 0, 0, 1, 9584, 21309, by norm_num⟩
private theorem exists_1000000045 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000045 :=
  by exact ⟨0, 0, 0, 1, 25641, 13087, by norm_num⟩
private theorem exists_1000000046 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000046 :=
  by exact ⟨0, 0, 0, 0, 30662, 5470, by norm_num⟩
private theorem exists_1000000047 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000047 :=
  by exact ⟨0, 1, 1, 0, 23028, 15325, by norm_num⟩
private theorem exists_1000000048 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000048 :=
  by exact ⟨0, 0, 1, 1, 21525, 16381, by norm_num⟩
private theorem exists_1000000049 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000049 :=
  by exact ⟨0, 0, 1, 0, 30662, 5470, by norm_num⟩
private theorem exists_1000000050 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000050 :=
  by exact ⟨0, 0, 0, 0, 31516, 1836, by norm_num⟩
private theorem exists_1000000051 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000051 :=
  by exact ⟨0, 0, 2, 0, 23028, 15325, by norm_num⟩
private theorem exists_1000000052 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000052 :=
  by exact ⟨0, 0, 3, 0, 19033, 17857, by norm_num⟩
private theorem exists_1000000053 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000053 :=
  by exact ⟨0, 0, 1, 0, 31516, 1836, by norm_num⟩
private theorem exists_1000000054 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000054 :=
  by exact ⟨0, 0, 1, 2, 30345, 6292, by norm_num⟩
private theorem exists_1000000055 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000055 :=
  by exact ⟨0, 0, 2, 0, 19594, 17551, by norm_num⟩
private theorem exists_1000000056 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000056 :=
  by exact ⟨0, 0, 0, 0, 31598, 885, by norm_num⟩
private theorem exists_1000000057 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000057 :=
  by exact ⟨0, 1, 1, 0, 30662, 5470, by norm_num⟩
private theorem exists_1000000058 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000058 :=
  by exact ⟨0, 0, 2, 0, 31613, 556, by norm_num⟩
private theorem exists_1000000059 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000059 :=
  by exact ⟨0, 0, 1, 0, 31598, 885, by norm_num⟩
private theorem exists_1000000060 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000060 :=
  by exact ⟨0, 0, 0, 1, 23028, 15325, by norm_num⟩
private theorem exists_1000000061 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000061 :=
  by exact ⟨0, 0, 2, 0, 30662, 5470, by norm_num⟩
private theorem exists_1000000062 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000062 :=
  by exact ⟨0, 0, 1, 1, 29803, 7476, by norm_num⟩
private theorem exists_1000000063 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000063 :=
  by exact ⟨0, 1, 2, 0, 19594, 17551, by norm_num⟩
private theorem exists_1000000064 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000064 :=
  by exact ⟨0, 0, 0, 1, 19594, 17551, by norm_num⟩
private theorem exists_1000000065 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000065 :=
  by exact ⟨0, 0, 2, 0, 31516, 1836, by norm_num⟩
private theorem exists_1000000066 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000066 :=
  by exact ⟨0, 0, 4, 0, 25071, 13628, by norm_num⟩
private theorem exists_1000000067 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000067 :=
  by exact ⟨0, 0, 0, 1, 31613, 556, by norm_num⟩
private theorem exists_1000000068 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000068 :=
  by exact ⟨0, 0, 4, 0, 31481, 2115, by norm_num⟩
private theorem exists_1000000069 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000069 :=
  by exact ⟨0, 0, 3, 0, 28074, 10292, by norm_num⟩
private theorem exists_1000000070 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000070 :=
  by exact ⟨0, 0, 0, 1, 30662, 5470, by norm_num⟩
private theorem exists_1000000071 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000071 :=
  by exact ⟨0, 0, 2, 0, 31598, 885, by norm_num⟩
private theorem exists_1000000072 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000072 :=
  by exact ⟨0, 0, 1, 1, 31527, 1739, by norm_num⟩
private theorem exists_1000000073 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000073 :=
  by exact ⟨0, 0, 4, 0, 31328, 3046, by norm_num⟩
private theorem exists_1000000074 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000074 :=
  by exact ⟨0, 0, 0, 1, 31516, 1836, by norm_num⟩
private theorem exists_1000000075 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000075 :=
  by exact ⟨0, 0, 0, 2, 31593, 970, by norm_num⟩
private theorem exists_1000000076 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000076 :=
  by exact ⟨0, 0, 2, 1, 31485, 2085, by norm_num⟩
private theorem exists_1000000077 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000077 :=
  by exact ⟨0, 0, 0, 0, 24595, 14055, by norm_num⟩
private theorem exists_1000000078 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000078 :=
  by exact ⟨0, 0, 0, 0, 29826, 7430, by norm_num⟩
private theorem exists_1000000079 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000079 :=
  by exact ⟨0, 1, 2, 0, 31598, 885, by norm_num⟩
private theorem exists_1000000080 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000080 :=
  by exact ⟨0, 0, 1, 0, 24595, 14055, by norm_num⟩
private theorem exists_1000000081 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000081 :=
  by exact ⟨0, 0, 1, 0, 29826, 7430, by norm_num⟩
private theorem exists_1000000082 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000082 :=
  by exact ⟨0, 0, 3, 0, 30947, 4598, by norm_num⟩
private theorem exists_1000000083 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000083 :=
  by exact ⟨0, 0, 0, 0, 31609, 660, by norm_num⟩
private theorem exists_1000000084 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000084 :=
  by exact ⟨0, 0, 0, 0, 16020, 19279, by norm_num⟩
private theorem exists_1000000085 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000085 :=
  by exact ⟨0, 0, 0, 0, 29191, 8599, by norm_num⟩
private theorem exists_1000000086 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000086 :=
  by exact ⟨0, 0, 1, 0, 31609, 660, by norm_num⟩
private theorem exists_1000000087 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000087 :=
  by exact ⟨0, 0, 1, 0, 16020, 19279, by norm_num⟩
private theorem exists_1000000088 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000088 :=
  by exact ⟨0, 0, 0, 0, 30722, 5299, by norm_num⟩
private theorem exists_1000000089 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000089 :=
  by exact ⟨0, 0, 3, 0, 9436, 21342, by norm_num⟩
private theorem exists_1000000090 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000090 :=
  by exact ⟨0, 0, 0, 0, 31524, 1766, by norm_num⟩
private theorem exists_1000000091 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000091 :=
  by exact ⟨0, 0, 1, 0, 30722, 5299, by norm_num⟩
private theorem exists_1000000092 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000092 :=
  by exact ⟨0, 0, 2, 0, 24595, 14055, by norm_num⟩
private theorem exists_1000000093 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000093 :=
  by exact ⟨0, 0, 1, 0, 31524, 1766, by norm_num⟩
private theorem exists_1000000094 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000094 :=
  by exact ⟨0, 0, 1, 1, 31349, 2936, by norm_num⟩
private theorem exists_1000000095 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000095 :=
  by exact ⟨0, 1, 1, 0, 16020, 19279, by norm_num⟩
private theorem exists_1000000096 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000096 :=
  by exact ⟨0, 1, 0, 0, 30722, 5299, by norm_num⟩
private theorem exists_1000000097 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000097 :=
  by exact ⟨0, 0, 3, 2, 31312, 3124, by norm_num⟩
private theorem exists_1000000098 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000098 :=
  by exact ⟨0, 0, 2, 0, 31609, 660, by norm_num⟩
private theorem exists_1000000099 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000099 :=
  by exact ⟨0, 0, 0, 0, 27963, 10442, by norm_num⟩
private theorem exists_1000000100 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000100 :=
  by exact ⟨0, 0, 2, 0, 29191, 8599, by norm_num⟩
private theorem exists_1000000101 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000101 :=
  by exact ⟨0, 0, 0, 1, 24595, 14055, by norm_num⟩
private theorem exists_1000000102 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000102 :=
  by exact ⟨0, 0, 0, 0, 29010, 8900, by norm_num⟩
private theorem exists_1000000103 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000103 :=
  by exact ⟨0, 0, 2, 0, 30722, 5299, by norm_num⟩
private theorem exists_1000000104 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000104 :=
  by exact ⟨0, 0, 0, 0, 25238, 13473, by norm_num⟩
private theorem exists_1000000105 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000105 :=
  by exact ⟨0, 0, 1, 0, 29010, 8900, by norm_num⟩
private theorem exists_1000000106 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000106 :=
  by exact ⟨0, 0, 3, 0, 31613, 556, by norm_num⟩
private theorem exists_1000000107 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000107 :=
  by exact ⟨0, 0, 1, 0, 25238, 13473, by norm_num⟩
private theorem exists_1000000108 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000108 :=
  by exact ⟨0, 0, 0, 1, 16020, 19279, by norm_num⟩
private theorem exists_1000000109 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000109 :=
  by exact ⟨0, 0, 0, 0, 31395, 2679, by norm_num⟩
private theorem exists_1000000110 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000110 :=
  by exact ⟨0, 0, 1, 1, 29953, 7170, by norm_num⟩
private theorem exists_1000000111 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000111 :=
  by exact ⟨0, 1, 2, 0, 30722, 5299, by norm_num⟩
private theorem exists_1000000112 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000112 :=
  by exact ⟨0, 0, 1, 0, 31395, 2679, by norm_num⟩
private theorem exists_1000000113 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000113 :=
  by exact ⟨0, 0, 3, 0, 31516, 1836, by norm_num⟩
private theorem exists_1000000114 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000114 :=
  by exact ⟨0, 0, 2, 0, 27963, 10442, by norm_num⟩
private theorem exists_1000000115 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000115 :=
  by exact ⟨0, 0, 6, 0, 23716, 14791, by norm_num⟩
private theorem exists_1000000116 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000116 :=
  by exact ⟨0, 0, 0, 0, 21056, 16683, by norm_num⟩
private theorem exists_1000000117 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000117 :=
  by exact ⟨0, 0, 2, 0, 29010, 8900, by norm_num⟩
private theorem exists_1000000118 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000118 :=
  by exact ⟨0, 0, 1, 1, 30947, 4598, by norm_num⟩
private theorem exists_1000000119 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000119 :=
  by exact ⟨0, 0, 1, 0, 21056, 16683, by norm_num⟩
private theorem exists_1000000120 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000120 :=
  by exact ⟨0, 0, 1, 1, 25641, 13087, by norm_num⟩
private theorem exists_1000000121 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000121 :=
  by exact ⟨0, 1, 3, 0, 31516, 1836, by norm_num⟩
private theorem exists_1000000122 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000122 :=
  by exact ⟨0, 0, 0, 2, 12968, 20394, by norm_num⟩
private theorem exists_1000000123 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000123 :=
  by exact ⟨0, 0, 0, 1, 27963, 10442, by norm_num⟩
private theorem exists_1000000124 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000124 :=
  by exact ⟨0, 0, 2, 0, 31395, 2679, by norm_num⟩
private theorem exists_1000000125 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000125 :=
  by exact ⟨0, 0, 0, 0, 29165, 8643, by norm_num⟩
private theorem exists_1000000126 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000126 :=
  by exact ⟨0, 0, 0, 1, 29010, 8900, by norm_num⟩
private theorem exists_1000000127 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000127 :=
  by exact ⟨0, 1, 1, 0, 21056, 16683, by norm_num⟩
private theorem exists_1000000128 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000128 :=
  by exact ⟨0, 0, 1, 0, 29165, 8643, by norm_num⟩
private theorem exists_1000000129 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000129 :=
  by exact ⟨0, 0, 4, 0, 22992, 15352, by norm_num⟩
private theorem exists_1000000130 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000130 :=
  by exact ⟨0, 0, 4, 0, 29825, 7432, by norm_num⟩
private theorem exists_1000000131 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000131 :=
  by exact ⟨0, 0, 0, 0, 29077, 8790, by norm_num⟩
private theorem exists_1000000132 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000132 :=
  by exact ⟨0, 0, 0, 2, 23484, 14975, by norm_num⟩
private theorem exists_1000000133 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000133 :=
  by exact ⟨0, 0, 0, 1, 31395, 2679, by norm_num⟩
private theorem exists_1000000134 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000134 :=
  by exact ⟨0, 0, 1, 0, 29077, 8790, by norm_num⟩
private theorem exists_1000000135 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000135 :=
  by exact ⟨0, 0, 1, 1, 23028, 15325, by norm_num⟩
private theorem exists_1000000136 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000136 :=
  by exact ⟨0, 0, 0, 0, 30534, 5817, by norm_num⟩
private theorem exists_1000000137 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000137 :=
  by exact ⟨0, 0, 1, 2, 25562, 13164, by norm_num⟩
private theorem exists_1000000138 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000138 :=
  by exact ⟨0, 0, 0, 0, 8952, 21446, by norm_num⟩
private theorem exists_1000000139 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000139 :=
  by exact ⟨0, 0, 0, 0, 22817, 15482, by norm_num⟩
private theorem exists_1000000140 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000140 :=
  by exact ⟨0, 0, 2, 0, 29165, 8643, by norm_num⟩
private theorem exists_1000000141 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000141 :=
  by exact ⟨0, 0, 1, 0, 8952, 21446, by norm_num⟩
private theorem exists_1000000142 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000142 :=
  by exact ⟨0, 0, 1, 0, 22817, 15482, by norm_num⟩
private theorem exists_1000000143 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000143 :=
  by exact ⟨0, 1, 1, 1, 23028, 15325, by norm_num⟩
private theorem exists_1000000144 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000144 :=
  by exact ⟨0, 0, 1, 2, 28149, 10189, by norm_num⟩
private theorem exists_1000000145 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000145 :=
  by exact ⟨0, 0, 1, 1, 30662, 5470, by norm_num⟩
private theorem exists_1000000146 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000146 :=
  by exact ⟨0, 0, 2, 0, 29077, 8790, by norm_num⟩
private theorem exists_1000000147 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000147 :=
  by exact ⟨0, 0, 3, 0, 16020, 19279, by norm_num⟩
private theorem exists_1000000148 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000148 :=
  by exact ⟨0, 0, 0, 0, 29408, 8221, by norm_num⟩
private theorem exists_1000000149 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000149 :=
  by exact ⟨0, 0, 0, 1, 29165, 8643, by norm_num⟩
private theorem exists_1000000150 : ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 1000000150 :=
  by exact ⟨0, 0, 1, 3, 20361, 17108, by norm_num⟩
private theorem exists_block_1000000001_1000000020 (n : ℕ) (hlo : 1000000001 ≤ n) (hhi : n ≤ 1000000020) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000001
  · exact exists_1000000002
  · exact exists_1000000003
  · exact exists_1000000004
  · exact exists_1000000005
  · exact exists_1000000006
  · exact exists_1000000007
  · exact exists_1000000008
  · exact exists_1000000009
  · exact exists_1000000010
  · exact exists_1000000011
  · exact exists_1000000012
  · exact exists_1000000013
  · exact exists_1000000014
  · exact exists_1000000015
  · exact exists_1000000016
  · exact exists_1000000017
  · exact exists_1000000018
  · exact exists_1000000019
  · exact exists_1000000020
private theorem exists_block_1000000021_1000000040 (n : ℕ) (hlo : 1000000021 ≤ n) (hhi : n ≤ 1000000040) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000021
  · exact exists_1000000022
  · exact exists_1000000023
  · exact exists_1000000024
  · exact exists_1000000025
  · exact exists_1000000026
  · exact exists_1000000027
  · exact exists_1000000028
  · exact exists_1000000029
  · exact exists_1000000030
  · exact exists_1000000031
  · exact exists_1000000032
  · exact exists_1000000033
  · exact exists_1000000034
  · exact exists_1000000035
  · exact exists_1000000036
  · exact exists_1000000037
  · exact exists_1000000038
  · exact exists_1000000039
  · exact exists_1000000040
private theorem exists_block_1000000041_1000000060 (n : ℕ) (hlo : 1000000041 ≤ n) (hhi : n ≤ 1000000060) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000041
  · exact exists_1000000042
  · exact exists_1000000043
  · exact exists_1000000044
  · exact exists_1000000045
  · exact exists_1000000046
  · exact exists_1000000047
  · exact exists_1000000048
  · exact exists_1000000049
  · exact exists_1000000050
  · exact exists_1000000051
  · exact exists_1000000052
  · exact exists_1000000053
  · exact exists_1000000054
  · exact exists_1000000055
  · exact exists_1000000056
  · exact exists_1000000057
  · exact exists_1000000058
  · exact exists_1000000059
  · exact exists_1000000060
private theorem exists_block_1000000061_1000000080 (n : ℕ) (hlo : 1000000061 ≤ n) (hhi : n ≤ 1000000080) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000061
  · exact exists_1000000062
  · exact exists_1000000063
  · exact exists_1000000064
  · exact exists_1000000065
  · exact exists_1000000066
  · exact exists_1000000067
  · exact exists_1000000068
  · exact exists_1000000069
  · exact exists_1000000070
  · exact exists_1000000071
  · exact exists_1000000072
  · exact exists_1000000073
  · exact exists_1000000074
  · exact exists_1000000075
  · exact exists_1000000076
  · exact exists_1000000077
  · exact exists_1000000078
  · exact exists_1000000079
  · exact exists_1000000080
private theorem exists_block_1000000081_1000000100 (n : ℕ) (hlo : 1000000081 ≤ n) (hhi : n ≤ 1000000100) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000081
  · exact exists_1000000082
  · exact exists_1000000083
  · exact exists_1000000084
  · exact exists_1000000085
  · exact exists_1000000086
  · exact exists_1000000087
  · exact exists_1000000088
  · exact exists_1000000089
  · exact exists_1000000090
  · exact exists_1000000091
  · exact exists_1000000092
  · exact exists_1000000093
  · exact exists_1000000094
  · exact exists_1000000095
  · exact exists_1000000096
  · exact exists_1000000097
  · exact exists_1000000098
  · exact exists_1000000099
  · exact exists_1000000100
private theorem exists_block_1000000101_1000000120 (n : ℕ) (hlo : 1000000101 ≤ n) (hhi : n ≤ 1000000120) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000101
  · exact exists_1000000102
  · exact exists_1000000103
  · exact exists_1000000104
  · exact exists_1000000105
  · exact exists_1000000106
  · exact exists_1000000107
  · exact exists_1000000108
  · exact exists_1000000109
  · exact exists_1000000110
  · exact exists_1000000111
  · exact exists_1000000112
  · exact exists_1000000113
  · exact exists_1000000114
  · exact exists_1000000115
  · exact exists_1000000116
  · exact exists_1000000117
  · exact exists_1000000118
  · exact exists_1000000119
  · exact exists_1000000120
private theorem exists_block_1000000121_1000000140 (n : ℕ) (hlo : 1000000121 ≤ n) (hhi : n ≤ 1000000140) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000121
  · exact exists_1000000122
  · exact exists_1000000123
  · exact exists_1000000124
  · exact exists_1000000125
  · exact exists_1000000126
  · exact exists_1000000127
  · exact exists_1000000128
  · exact exists_1000000129
  · exact exists_1000000130
  · exact exists_1000000131
  · exact exists_1000000132
  · exact exists_1000000133
  · exact exists_1000000134
  · exact exists_1000000135
  · exact exists_1000000136
  · exact exists_1000000137
  · exact exists_1000000138
  · exact exists_1000000139
  · exact exists_1000000140
private theorem exists_block_1000000141_1000000150 (n : ℕ) (hlo : 1000000141 ≤ n) (hhi : n ≤ 1000000150) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  interval_cases n
  · exact exists_1000000141
  · exact exists_1000000142
  · exact exists_1000000143
  · exact exists_1000000144
  · exact exists_1000000145
  · exact exists_1000000146
  · exact exists_1000000147
  · exact exists_1000000148
  · exact exists_1000000149
  · exact exists_1000000150

private theorem exists_of_range (n : ℕ) (hn : 1000000000 < n) (hN : n ≤ 1000000150) :
    ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n := by
  rcases Nat.lt_or_ge n 1000000021 with h1000000021 | h1000000021
  · exact exists_block_1000000001_1000000020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000000021)
  rcases Nat.lt_or_ge n 1000000041 with h1000000041 | h1000000041
  · exact exists_block_1000000021_1000000040 n h1000000021 (Nat.lt_succ_iff.mp h1000000041)
  rcases Nat.lt_or_ge n 1000000061 with h1000000061 | h1000000061
  · exact exists_block_1000000041_1000000060 n h1000000041 (Nat.lt_succ_iff.mp h1000000061)
  rcases Nat.lt_or_ge n 1000000081 with h1000000081 | h1000000081
  · exact exists_block_1000000061_1000000080 n h1000000061 (Nat.lt_succ_iff.mp h1000000081)
  rcases Nat.lt_or_ge n 1000000101 with h1000000101 | h1000000101
  · exact exists_block_1000000081_1000000100 n h1000000081 (Nat.lt_succ_iff.mp h1000000101)
  rcases Nat.lt_or_ge n 1000000121 with h1000000121 | h1000000121
  · exact exists_block_1000000101_1000000120 n h1000000101 (Nat.lt_succ_iff.mp h1000000121)
  rcases Nat.lt_or_ge n 1000000141 with h1000000141 | h1000000141
  · exact exists_block_1000000121_1000000140 n h1000000121 (Nat.lt_succ_iff.mp h1000000141)
  exact exists_block_1000000141_1000000150 n h1000000141 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000150 → ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 1000000150 < n → ∃ a b c d x y : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a308934_R1.H4 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1000000150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a308934_R1_H4_R1
