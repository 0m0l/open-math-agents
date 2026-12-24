import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1
import Mathlib

/-
  Every n with 4000 < n ≤ 4150 is x + y with x, y > 0 and 6x - 1, 12x - 1, 6y + 1, 6y + 5 prime.
  The leftover is every n > 4150.
-/

namespace OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1

private theorem exists_4001 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4001 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4002 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4002 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨120, 3882, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4003 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4003 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4004 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4004 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4005 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4005 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4006 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4006 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 3957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4007 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4007 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4008 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4008 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4009 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4009 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4010 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4010 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4011 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4011 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4012 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4012 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4013 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4013 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 3971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4014 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4014 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨172, 3842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4015 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4015 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4016 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4016 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 3801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4017 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4017 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4018 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4018 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4019 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4019 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4020 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4020 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4021 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4021 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4022 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4022 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4023 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4023 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4024 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4024 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4025 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4025 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4026 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4026 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4027 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4027 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4028 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4028 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4029 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4029 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4030 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4030 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨317, 3713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4031 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4031 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4032 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4032 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4033 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4033 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4034 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4034 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 3927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4035 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4035 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4036 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4036 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4037 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4037 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4038 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4038 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4039 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4039 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4040 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4040 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4041 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4041 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4042 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4042 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4043 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4043 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4044 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4044 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4045 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4045 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4046 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4046 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4047 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4047 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4048 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4048 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4049 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4049 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4050 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4050 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4051 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4051 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4052 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4052 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4053 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4053 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨82, 3971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4054 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4054 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4055 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4055 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4056 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4056 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4057 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4057 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4058 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4058 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4059 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4059 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4060 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4060 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4061 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4061 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4062 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4062 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4063 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4063 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4064 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4064 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4065 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4065 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4066 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4066 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4067 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4067 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4068 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4068 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 3996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4069 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4069 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4070 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4070 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4071 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4071 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4072 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4072 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4073 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4073 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4074 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4074 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4075 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4075 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4076 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4076 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨240, 3836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4077 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4077 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4078 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4078 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4079 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4079 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4080 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4080 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4081 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4081 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4082 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4082 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4083 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4083 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4084 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4084 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨127, 3957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4085 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4085 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4086 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4086 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨159, 3927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4087 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4087 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4088 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4088 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4089 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4089 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4090 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4090 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4091 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4091 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4092 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4092 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4093 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4093 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4094 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4094 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4095 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4095 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4096 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4096 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4097 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4097 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4098 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4098 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4099 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨82, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4100 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4101 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4101 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4102 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4102 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4103 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4104 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4104 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨82, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4105 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4106 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4106 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4107 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4108 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4108 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4109 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨152, 3957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4110 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4110 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4111 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4112 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4113 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4114 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4114 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨317, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4115 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4116 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4116 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨99, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4117 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4118 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4118 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4119 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨322, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4120 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4120 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4121 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4121 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4122 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4122 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4123 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4124 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4124 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4125 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4126 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4126 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨85, 4041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4127 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4128 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4129 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4130 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4131 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4132 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4132 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4133 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4134 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4135 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨334, 3801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4136 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4136 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4137 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨120, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4138 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4138 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4139 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨637, 3502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4140 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4141 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4142 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4142 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4143 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4144 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4144 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨127, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4145 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4146 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4146 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4147 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4148 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4148 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4149 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4150 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4150 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4001_4020 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4020) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4001
  · exact exists_4002
  · exact exists_4003
  · exact exists_4004
  · exact exists_4005
  · exact exists_4006
  · exact exists_4007
  · exact exists_4008
  · exact exists_4009
  · exact exists_4010
  · exact exists_4011
  · exact exists_4012
  · exact exists_4013
  · exact exists_4014
  · exact exists_4015
  · exact exists_4016
  · exact exists_4017
  · exact exists_4018
  · exact exists_4019
  · exact exists_4020
private theorem exists_block_4021_4040 (n : ℕ) (hlo : 4021 ≤ n) (hhi : n ≤ 4040) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4021
  · exact exists_4022
  · exact exists_4023
  · exact exists_4024
  · exact exists_4025
  · exact exists_4026
  · exact exists_4027
  · exact exists_4028
  · exact exists_4029
  · exact exists_4030
  · exact exists_4031
  · exact exists_4032
  · exact exists_4033
  · exact exists_4034
  · exact exists_4035
  · exact exists_4036
  · exact exists_4037
  · exact exists_4038
  · exact exists_4039
  · exact exists_4040
private theorem exists_block_4041_4060 (n : ℕ) (hlo : 4041 ≤ n) (hhi : n ≤ 4060) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4041
  · exact exists_4042
  · exact exists_4043
  · exact exists_4044
  · exact exists_4045
  · exact exists_4046
  · exact exists_4047
  · exact exists_4048
  · exact exists_4049
  · exact exists_4050
  · exact exists_4051
  · exact exists_4052
  · exact exists_4053
  · exact exists_4054
  · exact exists_4055
  · exact exists_4056
  · exact exists_4057
  · exact exists_4058
  · exact exists_4059
  · exact exists_4060
private theorem exists_block_4061_4080 (n : ℕ) (hlo : 4061 ≤ n) (hhi : n ≤ 4080) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4061
  · exact exists_4062
  · exact exists_4063
  · exact exists_4064
  · exact exists_4065
  · exact exists_4066
  · exact exists_4067
  · exact exists_4068
  · exact exists_4069
  · exact exists_4070
  · exact exists_4071
  · exact exists_4072
  · exact exists_4073
  · exact exists_4074
  · exact exists_4075
  · exact exists_4076
  · exact exists_4077
  · exact exists_4078
  · exact exists_4079
  · exact exists_4080
private theorem exists_block_4081_4100 (n : ℕ) (hlo : 4081 ≤ n) (hhi : n ≤ 4100) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4081
  · exact exists_4082
  · exact exists_4083
  · exact exists_4084
  · exact exists_4085
  · exact exists_4086
  · exact exists_4087
  · exact exists_4088
  · exact exists_4089
  · exact exists_4090
  · exact exists_4091
  · exact exists_4092
  · exact exists_4093
  · exact exists_4094
  · exact exists_4095
  · exact exists_4096
  · exact exists_4097
  · exact exists_4098
  · exact exists_4099
  · exact exists_4100
private theorem exists_block_4101_4120 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4120) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4101
  · exact exists_4102
  · exact exists_4103
  · exact exists_4104
  · exact exists_4105
  · exact exists_4106
  · exact exists_4107
  · exact exists_4108
  · exact exists_4109
  · exact exists_4110
  · exact exists_4111
  · exact exists_4112
  · exact exists_4113
  · exact exists_4114
  · exact exists_4115
  · exact exists_4116
  · exact exists_4117
  · exact exists_4118
  · exact exists_4119
  · exact exists_4120
private theorem exists_block_4121_4140 (n : ℕ) (hlo : 4121 ≤ n) (hhi : n ≤ 4140) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4121
  · exact exists_4122
  · exact exists_4123
  · exact exists_4124
  · exact exists_4125
  · exact exists_4126
  · exact exists_4127
  · exact exists_4128
  · exact exists_4129
  · exact exists_4130
  · exact exists_4131
  · exact exists_4132
  · exact exists_4133
  · exact exists_4134
  · exact exists_4135
  · exact exists_4136
  · exact exists_4137
  · exact exists_4138
  · exact exists_4139
  · exact exists_4140
private theorem exists_block_4141_4150 (n : ℕ) (hlo : 4141 ≤ n) (hhi : n ≤ 4150) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4141
  · exact exists_4142
  · exact exists_4143
  · exact exists_4144
  · exact exists_4145
  · exact exists_4146
  · exact exists_4147
  · exact exists_4148
  · exact exists_4149
  · exact exists_4150

private theorem exists_of_range (n : ℕ) (hn : 4000 < n) (hN : n ≤ 4150) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4021 with h4021 | h4021
  · exact exists_block_4001_4020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4021)
  rcases Nat.lt_or_ge n 4041 with h4041 | h4041
  · exact exists_block_4021_4040 n h4021 (Nat.lt_succ_iff.mp h4041)
  rcases Nat.lt_or_ge n 4061 with h4061 | h4061
  · exact exists_block_4041_4060 n h4041 (Nat.lt_succ_iff.mp h4061)
  rcases Nat.lt_or_ge n 4081 with h4081 | h4081
  · exact exists_block_4061_4080 n h4061 (Nat.lt_succ_iff.mp h4081)
  rcases Nat.lt_or_ge n 4101 with h4101 | h4101
  · exact exists_block_4081_4100 n h4081 (Nat.lt_succ_iff.mp h4101)
  rcases Nat.lt_or_ge n 4121 with h4121 | h4121
  · exact exists_block_4101_4120 n h4101 (Nat.lt_succ_iff.mp h4121)
  rcases Nat.lt_or_ge n 4141 with h4141 | h4141
  · exact exists_block_4121_4140 n h4121 (Nat.lt_succ_iff.mp h4141)
  exact exists_block_4141_4150 n h4141 hN

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 4150 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4150 < n → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n hg hl
  rcases Nat.lt_or_ge 4150 n with h | h
  · exact h2 n h hg
  · exact h1 n hl h

end OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1
