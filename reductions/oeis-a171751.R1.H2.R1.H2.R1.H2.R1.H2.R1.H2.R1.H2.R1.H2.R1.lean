import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4120 (cases in [3971, 4120]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3971 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3971 ∧ (3971 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3972 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3972 ∧ (3972 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3973 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3973 ∧ (3973 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3974 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3974 ∧ (3974 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3975 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3975 ∧ (3975 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3976 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3976 ∧ (3976 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3977 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3977 ∧ (3977 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3978 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3978 ∧ (3978 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3979 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3979 ∧ (3979 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3980 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3980 ∧ (3980 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3981 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3981 ∧ (3981 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3982 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3982 ∧ (3982 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3983 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3983 ∧ (3983 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3984 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3984 ∧ (3984 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3985 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3985 ∧ (3985 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3986 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3986 ∧ (3986 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3987 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3987 ∧ (3987 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3988 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3988 ∧ (3988 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3989 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3989 ∧ (3989 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3990 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3990 ∧ (3990 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3991 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3991 ∧ (3991 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3992 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3992 ∧ (3992 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3993 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3993 ∧ (3993 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3994 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3994 ∧ (3994 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3995 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3995 ∧ (3995 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3996 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3996 ∧ (3996 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3997 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3997 ∧ (3997 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3998 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3998 ∧ (3998 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3999 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3999 ∧ (3999 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4000 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4000 ∧ (4000 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4001 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4001 ∧ (4001 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4002 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4002 ∧ (4002 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4003 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4003 ∧ (4003 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4004 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4004 ∧ (4004 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4005 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4005 ∧ (4005 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4006 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4006 ∧ (4006 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4007 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4007 ∧ (4007 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4008 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4008 ∧ (4008 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4009 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4009 ∧ (4009 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4010 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4010 ∧ (4010 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4011 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4011 ∧ (4011 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4012 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4012 ∧ (4012 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4013 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4013 ∧ (4013 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4014 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4014 ∧ (4014 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4015 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4015 ∧ (4015 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4016 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4016 ∧ (4016 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4017 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4017 ∧ (4017 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4018 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4018 ∧ (4018 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4019 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4019 ∧ (4019 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4020 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4020 ∧ (4020 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4021 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4021 ∧ (4021 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4022 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4022 ∧ (4022 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4023 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4023 ∧ (4023 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4024 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4024 ∧ (4024 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4025 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4025 ∧ (4025 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4026 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4026 ∧ (4026 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4027 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4027 ∧ (4027 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4028 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4028 ∧ (4028 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4029 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4029 ∧ (4029 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4030 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4030 ∧ (4030 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4031 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4031 ∧ (4031 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4032 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4032 ∧ (4032 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4033 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4033 ∧ (4033 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4034 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4034 ∧ (4034 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4035 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4035 ∧ (4035 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4036 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4036 ∧ (4036 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4037 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4037 ∧ (4037 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4038 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4038 ∧ (4038 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4039 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4039 ∧ (4039 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4040 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4040 ∧ (4040 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4041 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4041 ∧ (4041 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4042 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4042 ∧ (4042 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4043 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4043 ∧ (4043 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4044 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4044 ∧ (4044 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4045 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4045 ∧ (4045 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4046 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4046 ∧ (4046 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4047 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4047 ∧ (4047 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4048 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4048 ∧ (4048 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4049 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4049 ∧ (4049 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4050 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4050 ∧ (4050 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4051 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4051 ∧ (4051 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4052 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4052 ∧ (4052 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4053 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4053 ∧ (4053 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4054 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4054 ∧ (4054 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4055 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4055 ∧ (4055 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4056 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4056 ∧ (4056 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4057 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4057 ∧ (4057 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4058 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4058 ∧ (4058 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4059 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4059 ∧ (4059 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4060 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4060 ∧ (4060 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4061 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4061 ∧ (4061 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4062 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4062 ∧ (4062 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4063 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4063 ∧ (4063 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4064 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4064 ∧ (4064 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4065 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4065 ∧ (4065 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4066 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4066 ∧ (4066 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4067 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4067 ∧ (4067 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4068 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4068 ∧ (4068 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4069 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4069 ∧ (4069 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4070 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4070 ∧ (4070 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4071 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4071 ∧ (4071 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4072 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4072 ∧ (4072 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4073 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4073 ∧ (4073 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4074 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4074 ∧ (4074 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4075 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4075 ∧ (4075 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4076 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4076 ∧ (4076 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4077 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4077 ∧ (4077 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4078 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4078 ∧ (4078 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4079 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4079 ∧ (4079 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4080 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4080 ∧ (4080 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4081 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4081 ∧ (4081 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4082 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4082 ∧ (4082 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4083 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4083 ∧ (4083 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4084 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4084 ∧ (4084 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4085 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4085 ∧ (4085 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4086 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4086 ∧ (4086 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4087 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4087 ∧ (4087 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4088 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4088 ∧ (4088 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4089 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4089 ∧ (4089 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4090 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4090 ∧ (4090 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4091 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4091 ∧ (4091 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4092 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4092 ∧ (4092 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4093 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4093 ∧ (4093 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4094 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4094 ∧ (4094 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4095 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4095 ∧ (4095 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4096 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4096 ∧ (4096 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4097 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4097 ∧ (4097 * k + 1).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4098 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4098 ∧ (4098 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4099 ∧ (4099 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4100 ∧ (4100 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4101 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4101 ∧ (4101 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4102 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4102 ∧ (4102 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4103 ∧ (4103 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4104 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4104 ∧ (4104 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4105 ∧ (4105 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4106 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4106 ∧ (4106 * k + 1).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4107 ∧ (4107 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4108 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4108 ∧ (4108 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4109 ∧ (4109 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4110 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4110 ∧ (4110 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4111 ∧ (4111 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4112 ∧ (4112 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4113 ∧ (4113 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4114 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4114 ∧ (4114 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4115 ∧ (4115 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4116 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4116 ∧ (4116 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4117 ∧ (4117 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4118 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4118 ∧ (4118 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4119 ∧ (4119 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4120 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4120 ∧ (4120 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem block_3971_3995 (n : ℕ) (hlo : 3971 ≤ n) (hhi : n ≤ 3995) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3971
  · exact exists_3972
  · exact exists_3973
  · exact exists_3974
  · exact exists_3975
  · exact exists_3976
  · exact exists_3977
  · exact exists_3978
  · exact exists_3979
  · exact exists_3980
  · exact exists_3981
  · exact exists_3982
  · exact exists_3983
  · exact exists_3984
  · exact exists_3985
  · exact exists_3986
  · exact exists_3987
  · exact exists_3988
  · exact exists_3989
  · exact exists_3990
  · exact exists_3991
  · exact exists_3992
  · exact exists_3993
  · exact exists_3994
  · exact exists_3995
private theorem block_3996_4020 (n : ℕ) (hlo : 3996 ≤ n) (hhi : n ≤ 4020) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3996
  · exact exists_3997
  · exact exists_3998
  · exact exists_3999
  · exact exists_4000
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
private theorem block_4021_4045 (n : ℕ) (hlo : 4021 ≤ n) (hhi : n ≤ 4045) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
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
  · exact exists_4041
  · exact exists_4042
  · exact exists_4043
  · exact exists_4044
  · exact exists_4045
private theorem block_4046_4070 (n : ℕ) (hlo : 4046 ≤ n) (hhi : n ≤ 4070) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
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
private theorem block_4071_4095 (n : ℕ) (hlo : 4071 ≤ n) (hhi : n ≤ 4095) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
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
private theorem block_4096_4120 (n : ℕ) (hlo : 4096 ≤ n) (hhi : n ≤ 4120) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4096
  · exact exists_4097
  · exact exists_4098
  · exact exists_4099
  · exact exists_4100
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

private theorem of_range (n : ℕ) (hlo : 3971 ≤ n) (hN : n ≤ 4120) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 3996 with h3996 | h3996
  · exact block_3971_3995 n hlo (Nat.lt_succ_iff.mp h3996)
  rcases Nat.lt_or_ge n 4021 with h4021 | h4021
  · exact block_3996_4020 n h3996 (Nat.lt_succ_iff.mp h4021)
  rcases Nat.lt_or_ge n 4046 with h4046 | h4046
  · exact block_4021_4045 n h4021 (Nat.lt_succ_iff.mp h4046)
  rcases Nat.lt_or_ge n 4071 with h4071 | h4071
  · exact block_4046_4070 n h4046 (Nat.lt_succ_iff.mp h4071)
  rcases Nat.lt_or_ge n 4096 with h4096 | h4096
  · exact block_4071_4095 n h4071 (Nat.lt_succ_iff.mp h4096)
  exact block_4096_4120 n h4096 hN

def H1 : Prop := ∀ n : ℕ, 3970 < n → n ≤ 4120 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4120 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3971 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4120
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
