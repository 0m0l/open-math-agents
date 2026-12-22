import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-
  Every k with 1000000 < k ≤ 1000150: k = u + v + 1 with 6u + 5 and 12v + 7 prime.
  The leftover is every k > 1000150.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1

private theorem exists_1000001 : ∃ u v : ℕ, u + v + 1 = 1000001 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 999982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000002 : ∃ u v : ℕ, u + v + 1 = 1000002 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 999973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000003 : ∃ u v : ℕ, u + v + 1 = 1000003 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 999973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000004 : ∃ u v : ℕ, u + v + 1 = 1000004 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 999982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000005 : ∃ u v : ℕ, u + v + 1 = 1000005 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 999982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000006 : ∃ u v : ℕ, u + v + 1 = 1000006 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 999976, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000007 : ∃ u v : ℕ, u + v + 1 = 1000007 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 999982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000008 : ∃ u v : ℕ, u + v + 1 = 1000008 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000009 : ∃ u v : ℕ, u + v + 1 = 1000009 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000010 : ∃ u v : ℕ, u + v + 1 = 1000010 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000011 : ∃ u v : ℕ, u + v + 1 = 1000011 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000012 : ∃ u v : ℕ, u + v + 1 = 1000012 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000013 : ∃ u v : ℕ, u + v + 1 = 1000013 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000014 : ∃ u v : ℕ, u + v + 1 = 1000014 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000015 : ∃ u v : ℕ, u + v + 1 = 1000015 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000016 : ∃ u v : ℕ, u + v + 1 = 1000016 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000017 : ∃ u v : ℕ, u + v + 1 = 1000017 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000018 : ∃ u v : ℕ, u + v + 1 = 1000018 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000019 : ∃ u v : ℕ, u + v + 1 = 1000019 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000020 : ∃ u v : ℕ, u + v + 1 = 1000020 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000021 : ∃ u v : ℕ, u + v + 1 = 1000021 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000022 : ∃ u v : ℕ, u + v + 1 = 1000022 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000023 : ∃ u v : ℕ, u + v + 1 = 1000023 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000024 : ∃ u v : ℕ, u + v + 1 = 1000024 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000025 : ∃ u v : ℕ, u + v + 1 = 1000025 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000026 : ∃ u v : ℕ, u + v + 1 = 1000026 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000027 : ∃ u v : ℕ, u + v + 1 = 1000027 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000028 : ∃ u v : ℕ, u + v + 1 = 1000028 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000029 : ∃ u v : ℕ, u + v + 1 = 1000029 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000030 : ∃ u v : ℕ, u + v + 1 = 1000030 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000031 : ∃ u v : ℕ, u + v + 1 = 1000031 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000032 : ∃ u v : ℕ, u + v + 1 = 1000032 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000033 : ∃ u v : ℕ, u + v + 1 = 1000033 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000034 : ∃ u v : ℕ, u + v + 1 = 1000034 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000035 : ∃ u v : ℕ, u + v + 1 = 1000035 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000036 : ∃ u v : ℕ, u + v + 1 = 1000036 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000037 : ∃ u v : ℕ, u + v + 1 = 1000037 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000038 : ∃ u v : ℕ, u + v + 1 = 1000038 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000039 : ∃ u v : ℕ, u + v + 1 = 1000039 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000040 : ∃ u v : ℕ, u + v + 1 = 1000040 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000041 : ∃ u v : ℕ, u + v + 1 = 1000041 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000022, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000042 : ∃ u v : ℕ, u + v + 1 = 1000042 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨31, 1000010, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000043 : ∃ u v : ℕ, u + v + 1 = 1000043 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000042, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000044 : ∃ u v : ℕ, u + v + 1 = 1000044 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000045 : ∃ u v : ℕ, u + v + 1 = 1000045 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000046 : ∃ u v : ℕ, u + v + 1 = 1000046 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000047 : ∃ u v : ℕ, u + v + 1 = 1000047 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000046, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000048 : ∃ u v : ℕ, u + v + 1 = 1000048 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000046, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000049 : ∃ u v : ℕ, u + v + 1 = 1000049 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000046, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000050 : ∃ u v : ℕ, u + v + 1 = 1000050 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000046, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000051 : ∃ u v : ℕ, u + v + 1 = 1000051 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000050, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000052 : ∃ u v : ℕ, u + v + 1 = 1000052 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000053 : ∃ u v : ℕ, u + v + 1 = 1000053 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000054 : ∃ u v : ℕ, u + v + 1 = 1000054 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000055 : ∃ u v : ℕ, u + v + 1 = 1000055 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000056 : ∃ u v : ℕ, u + v + 1 = 1000056 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000057 : ∃ u v : ℕ, u + v + 1 = 1000057 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000056, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000058 : ∃ u v : ℕ, u + v + 1 = 1000058 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000056, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000059 : ∃ u v : ℕ, u + v + 1 = 1000059 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000056, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000060 : ∃ u v : ℕ, u + v + 1 = 1000060 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000056, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000061 : ∃ u v : ℕ, u + v + 1 = 1000061 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000056, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000062 : ∃ u v : ℕ, u + v + 1 = 1000062 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000063 : ∃ u v : ℕ, u + v + 1 = 1000063 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000064 : ∃ u v : ℕ, u + v + 1 = 1000064 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000065 : ∃ u v : ℕ, u + v + 1 = 1000065 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000066 : ∃ u v : ℕ, u + v + 1 = 1000066 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000067 : ∃ u v : ℕ, u + v + 1 = 1000067 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000068 : ∃ u v : ℕ, u + v + 1 = 1000068 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000069 : ∃ u v : ℕ, u + v + 1 = 1000069 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000070 : ∃ u v : ℕ, u + v + 1 = 1000070 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000071 : ∃ u v : ℕ, u + v + 1 = 1000071 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000072 : ∃ u v : ℕ, u + v + 1 = 1000072 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000073 : ∃ u v : ℕ, u + v + 1 = 1000073 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000074 : ∃ u v : ℕ, u + v + 1 = 1000074 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000075 : ∃ u v : ℕ, u + v + 1 = 1000075 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000076 : ∃ u v : ℕ, u + v + 1 = 1000076 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000077 : ∃ u v : ℕ, u + v + 1 = 1000077 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000078 : ∃ u v : ℕ, u + v + 1 = 1000078 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000079 : ∃ u v : ℕ, u + v + 1 = 1000079 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000080 : ∃ u v : ℕ, u + v + 1 = 1000080 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000081 : ∃ u v : ℕ, u + v + 1 = 1000081 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000082 : ∃ u v : ℕ, u + v + 1 = 1000082 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000083 : ∃ u v : ℕ, u + v + 1 = 1000083 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000084 : ∃ u v : ℕ, u + v + 1 = 1000084 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000085 : ∃ u v : ℕ, u + v + 1 = 1000085 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000086 : ∃ u v : ℕ, u + v + 1 = 1000086 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000087 : ∃ u v : ℕ, u + v + 1 = 1000087 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000088 : ∃ u v : ℕ, u + v + 1 = 1000088 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000089 : ∃ u v : ℕ, u + v + 1 = 1000089 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000090 : ∃ u v : ℕ, u + v + 1 = 1000090 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000091 : ∃ u v : ℕ, u + v + 1 = 1000091 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000092 : ∃ u v : ℕ, u + v + 1 = 1000092 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000093 : ∃ u v : ℕ, u + v + 1 = 1000093 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000092, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000094 : ∃ u v : ℕ, u + v + 1 = 1000094 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000092, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000095 : ∃ u v : ℕ, u + v + 1 = 1000095 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000092, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000096 : ∃ u v : ℕ, u + v + 1 = 1000096 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000092, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000097 : ∃ u v : ℕ, u + v + 1 = 1000097 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000098 : ∃ u v : ℕ, u + v + 1 = 1000098 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000099 : ∃ u v : ℕ, u + v + 1 = 1000099 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000100 : ∃ u v : ℕ, u + v + 1 = 1000100 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000101 : ∃ u v : ℕ, u + v + 1 = 1000101 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000102 : ∃ u v : ℕ, u + v + 1 = 1000102 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000103 : ∃ u v : ℕ, u + v + 1 = 1000103 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000104 : ∃ u v : ℕ, u + v + 1 = 1000104 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000105 : ∃ u v : ℕ, u + v + 1 = 1000105 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000106 : ∃ u v : ℕ, u + v + 1 = 1000106 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000107 : ∃ u v : ℕ, u + v + 1 = 1000107 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000106, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000108 : ∃ u v : ℕ, u + v + 1 = 1000108 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000109 : ∃ u v : ℕ, u + v + 1 = 1000109 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000110 : ∃ u v : ℕ, u + v + 1 = 1000110 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000111 : ∃ u v : ℕ, u + v + 1 = 1000111 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000112 : ∃ u v : ℕ, u + v + 1 = 1000112 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000113 : ∃ u v : ℕ, u + v + 1 = 1000113 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000106, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000114 : ∃ u v : ℕ, u + v + 1 = 1000114 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000115 : ∃ u v : ℕ, u + v + 1 = 1000115 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000116 : ∃ u v : ℕ, u + v + 1 = 1000116 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000117 : ∃ u v : ℕ, u + v + 1 = 1000117 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000118 : ∃ u v : ℕ, u + v + 1 = 1000118 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000119 : ∃ u v : ℕ, u + v + 1 = 1000119 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000120 : ∃ u v : ℕ, u + v + 1 = 1000120 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000121 : ∃ u v : ℕ, u + v + 1 = 1000121 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000122 : ∃ u v : ℕ, u + v + 1 = 1000122 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000123 : ∃ u v : ℕ, u + v + 1 = 1000123 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000124 : ∃ u v : ℕ, u + v + 1 = 1000124 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000125 : ∃ u v : ℕ, u + v + 1 = 1000125 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000126 : ∃ u v : ℕ, u + v + 1 = 1000126 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000127 : ∃ u v : ℕ, u + v + 1 = 1000127 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000128 : ∃ u v : ℕ, u + v + 1 = 1000128 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000129 : ∃ u v : ℕ, u + v + 1 = 1000129 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000130 : ∃ u v : ℕ, u + v + 1 = 1000130 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000131 : ∃ u v : ℕ, u + v + 1 = 1000131 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000132 : ∃ u v : ℕ, u + v + 1 = 1000132 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000133 : ∃ u v : ℕ, u + v + 1 = 1000133 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000134 : ∃ u v : ℕ, u + v + 1 = 1000134 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000135 : ∃ u v : ℕ, u + v + 1 = 1000135 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000136 : ∃ u v : ℕ, u + v + 1 = 1000136 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000137 : ∃ u v : ℕ, u + v + 1 = 1000137 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000138 : ∃ u v : ℕ, u + v + 1 = 1000138 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000139 : ∃ u v : ℕ, u + v + 1 = 1000139 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000140 : ∃ u v : ℕ, u + v + 1 = 1000140 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000141 : ∃ u v : ℕ, u + v + 1 = 1000141 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨44, 1000096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000142 : ∃ u v : ℕ, u + v + 1 = 1000142 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000143 : ∃ u v : ℕ, u + v + 1 = 1000143 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000144 : ∃ u v : ℕ, u + v + 1 = 1000144 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000145 : ∃ u v : ℕ, u + v + 1 = 1000145 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000146 : ∃ u v : ℕ, u + v + 1 = 1000146 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000147 : ∃ u v : ℕ, u + v + 1 = 1000147 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000148 : ∃ u v : ℕ, u + v + 1 = 1000148 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000149 : ∃ u v : ℕ, u + v + 1 = 1000149 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000150 : ∃ u v : ℕ, u + v + 1 = 1000150 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1000001_1000020 (k : ℕ) (hlo : 1000001 ≤ k) (hhi : k ≤ 1000020) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000001
  · exact exists_1000002
  · exact exists_1000003
  · exact exists_1000004
  · exact exists_1000005
  · exact exists_1000006
  · exact exists_1000007
  · exact exists_1000008
  · exact exists_1000009
  · exact exists_1000010
  · exact exists_1000011
  · exact exists_1000012
  · exact exists_1000013
  · exact exists_1000014
  · exact exists_1000015
  · exact exists_1000016
  · exact exists_1000017
  · exact exists_1000018
  · exact exists_1000019
  · exact exists_1000020
private theorem exists_block_1000021_1000040 (k : ℕ) (hlo : 1000021 ≤ k) (hhi : k ≤ 1000040) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000021
  · exact exists_1000022
  · exact exists_1000023
  · exact exists_1000024
  · exact exists_1000025
  · exact exists_1000026
  · exact exists_1000027
  · exact exists_1000028
  · exact exists_1000029
  · exact exists_1000030
  · exact exists_1000031
  · exact exists_1000032
  · exact exists_1000033
  · exact exists_1000034
  · exact exists_1000035
  · exact exists_1000036
  · exact exists_1000037
  · exact exists_1000038
  · exact exists_1000039
  · exact exists_1000040
private theorem exists_block_1000041_1000060 (k : ℕ) (hlo : 1000041 ≤ k) (hhi : k ≤ 1000060) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000041
  · exact exists_1000042
  · exact exists_1000043
  · exact exists_1000044
  · exact exists_1000045
  · exact exists_1000046
  · exact exists_1000047
  · exact exists_1000048
  · exact exists_1000049
  · exact exists_1000050
  · exact exists_1000051
  · exact exists_1000052
  · exact exists_1000053
  · exact exists_1000054
  · exact exists_1000055
  · exact exists_1000056
  · exact exists_1000057
  · exact exists_1000058
  · exact exists_1000059
  · exact exists_1000060
private theorem exists_block_1000061_1000080 (k : ℕ) (hlo : 1000061 ≤ k) (hhi : k ≤ 1000080) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000061
  · exact exists_1000062
  · exact exists_1000063
  · exact exists_1000064
  · exact exists_1000065
  · exact exists_1000066
  · exact exists_1000067
  · exact exists_1000068
  · exact exists_1000069
  · exact exists_1000070
  · exact exists_1000071
  · exact exists_1000072
  · exact exists_1000073
  · exact exists_1000074
  · exact exists_1000075
  · exact exists_1000076
  · exact exists_1000077
  · exact exists_1000078
  · exact exists_1000079
  · exact exists_1000080
private theorem exists_block_1000081_1000100 (k : ℕ) (hlo : 1000081 ≤ k) (hhi : k ≤ 1000100) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000081
  · exact exists_1000082
  · exact exists_1000083
  · exact exists_1000084
  · exact exists_1000085
  · exact exists_1000086
  · exact exists_1000087
  · exact exists_1000088
  · exact exists_1000089
  · exact exists_1000090
  · exact exists_1000091
  · exact exists_1000092
  · exact exists_1000093
  · exact exists_1000094
  · exact exists_1000095
  · exact exists_1000096
  · exact exists_1000097
  · exact exists_1000098
  · exact exists_1000099
  · exact exists_1000100
private theorem exists_block_1000101_1000120 (k : ℕ) (hlo : 1000101 ≤ k) (hhi : k ≤ 1000120) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000101
  · exact exists_1000102
  · exact exists_1000103
  · exact exists_1000104
  · exact exists_1000105
  · exact exists_1000106
  · exact exists_1000107
  · exact exists_1000108
  · exact exists_1000109
  · exact exists_1000110
  · exact exists_1000111
  · exact exists_1000112
  · exact exists_1000113
  · exact exists_1000114
  · exact exists_1000115
  · exact exists_1000116
  · exact exists_1000117
  · exact exists_1000118
  · exact exists_1000119
  · exact exists_1000120
private theorem exists_block_1000121_1000140 (k : ℕ) (hlo : 1000121 ≤ k) (hhi : k ≤ 1000140) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000121
  · exact exists_1000122
  · exact exists_1000123
  · exact exists_1000124
  · exact exists_1000125
  · exact exists_1000126
  · exact exists_1000127
  · exact exists_1000128
  · exact exists_1000129
  · exact exists_1000130
  · exact exists_1000131
  · exact exists_1000132
  · exact exists_1000133
  · exact exists_1000134
  · exact exists_1000135
  · exact exists_1000136
  · exact exists_1000137
  · exact exists_1000138
  · exact exists_1000139
  · exact exists_1000140
private theorem exists_block_1000141_1000150 (k : ℕ) (hlo : 1000141 ≤ k) (hhi : k ≤ 1000150) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000141
  · exact exists_1000142
  · exact exists_1000143
  · exact exists_1000144
  · exact exists_1000145
  · exact exists_1000146
  · exact exists_1000147
  · exact exists_1000148
  · exact exists_1000149
  · exact exists_1000150

private theorem exists_of_range (k : ℕ) (hn : 1000000 < k) (hN : k ≤ 1000150) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000021 with h1000021 | h1000021
  · exact exists_block_1000001_1000020 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000021)
  rcases Nat.lt_or_ge k 1000041 with h1000041 | h1000041
  · exact exists_block_1000021_1000040 k h1000021 (Nat.lt_succ_iff.mp h1000041)
  rcases Nat.lt_or_ge k 1000061 with h1000061 | h1000061
  · exact exists_block_1000041_1000060 k h1000041 (Nat.lt_succ_iff.mp h1000061)
  rcases Nat.lt_or_ge k 1000081 with h1000081 | h1000081
  · exact exists_block_1000061_1000080 k h1000061 (Nat.lt_succ_iff.mp h1000081)
  rcases Nat.lt_or_ge k 1000101 with h1000101 | h1000101
  · exact exists_block_1000081_1000100 k h1000081 (Nat.lt_succ_iff.mp h1000101)
  rcases Nat.lt_or_ge k 1000121 with h1000121 | h1000121
  · exact exists_block_1000101_1000120 k h1000101 (Nat.lt_succ_iff.mp h1000121)
  rcases Nat.lt_or_ge k 1000141 with h1000141 | h1000141
  · exact exists_block_1000121_1000140 k h1000121 (Nat.lt_succ_iff.mp h1000141)
  exact exists_block_1000141_1000150 k h1000141 hN

def H1 : Prop :=
  ∀ k : ℕ, 1000000 < k → k ≤ 1000150 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop :=
  ∀ k : ℕ, 1000150 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 1000150 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1
