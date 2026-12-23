import OMAReductions.R_oeis_a120397_R1
import Mathlib

/-
  Every d with 4097 ≤ d ≤ 4246: if 6 ∣ d, d = a + b with a, b prime.
  The leftover is every d > 4246.
-/

namespace OMA.R_oeis_a120397_R1_H1_R1

private theorem exists_4097 (h6 : 6 ∣ 4097) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4097 :=
  absurd h6 (by decide)
private theorem exists_4098 (h6 : 6 ∣ 4098) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4098 :=
  ⟨5, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 (h6 : 6 ∣ 4099) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4099 :=
  absurd h6 (by decide)
private theorem exists_4100 (h6 : 6 ∣ 4100) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4100 :=
  absurd h6 (by decide)
private theorem exists_4101 (h6 : 6 ∣ 4101) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4101 :=
  absurd h6 (by decide)
private theorem exists_4102 (h6 : 6 ∣ 4102) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4102 :=
  absurd h6 (by decide)
private theorem exists_4103 (h6 : 6 ∣ 4103) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4103 :=
  absurd h6 (by decide)
private theorem exists_4104 (h6 : 6 ∣ 4104) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4104 :=
  ⟨5, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 (h6 : 6 ∣ 4105) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4105 :=
  absurd h6 (by decide)
private theorem exists_4106 (h6 : 6 ∣ 4106) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4106 :=
  absurd h6 (by decide)
private theorem exists_4107 (h6 : 6 ∣ 4107) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4107 :=
  absurd h6 (by decide)
private theorem exists_4108 (h6 : 6 ∣ 4108) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4108 :=
  absurd h6 (by decide)
private theorem exists_4109 (h6 : 6 ∣ 4109) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4109 :=
  absurd h6 (by decide)
private theorem exists_4110 (h6 : 6 ∣ 4110) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4110 :=
  ⟨11, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 (h6 : 6 ∣ 4111) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4111 :=
  absurd h6 (by decide)
private theorem exists_4112 (h6 : 6 ∣ 4112) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4112 :=
  absurd h6 (by decide)
private theorem exists_4113 (h6 : 6 ∣ 4113) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4113 :=
  absurd h6 (by decide)
private theorem exists_4114 (h6 : 6 ∣ 4114) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4114 :=
  absurd h6 (by decide)
private theorem exists_4115 (h6 : 6 ∣ 4115) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4115 :=
  absurd h6 (by decide)
private theorem exists_4116 (h6 : 6 ∣ 4116) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4116 :=
  ⟨5, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 (h6 : 6 ∣ 4117) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4117 :=
  absurd h6 (by decide)
private theorem exists_4118 (h6 : 6 ∣ 4118) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4118 :=
  absurd h6 (by decide)
private theorem exists_4119 (h6 : 6 ∣ 4119) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4119 :=
  absurd h6 (by decide)
private theorem exists_4120 (h6 : 6 ∣ 4120) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4120 :=
  absurd h6 (by decide)
private theorem exists_4121 (h6 : 6 ∣ 4121) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4121 :=
  absurd h6 (by decide)
private theorem exists_4122 (h6 : 6 ∣ 4122) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4122 :=
  ⟨11, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 (h6 : 6 ∣ 4123) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4123 :=
  absurd h6 (by decide)
private theorem exists_4124 (h6 : 6 ∣ 4124) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4124 :=
  absurd h6 (by decide)
private theorem exists_4125 (h6 : 6 ∣ 4125) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4125 :=
  absurd h6 (by decide)
private theorem exists_4126 (h6 : 6 ∣ 4126) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4126 :=
  absurd h6 (by decide)
private theorem exists_4127 (h6 : 6 ∣ 4127) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4127 :=
  absurd h6 (by decide)
private theorem exists_4128 (h6 : 6 ∣ 4128) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4128 :=
  ⟨17, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 (h6 : 6 ∣ 4129) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4129 :=
  absurd h6 (by decide)
private theorem exists_4130 (h6 : 6 ∣ 4130) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4130 :=
  absurd h6 (by decide)
private theorem exists_4131 (h6 : 6 ∣ 4131) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4131 :=
  absurd h6 (by decide)
private theorem exists_4132 (h6 : 6 ∣ 4132) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4132 :=
  absurd h6 (by decide)
private theorem exists_4133 (h6 : 6 ∣ 4133) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4133 :=
  absurd h6 (by decide)
private theorem exists_4134 (h6 : 6 ∣ 4134) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4134 :=
  ⟨5, 4129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 (h6 : 6 ∣ 4135) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4135 :=
  absurd h6 (by decide)
private theorem exists_4136 (h6 : 6 ∣ 4136) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4136 :=
  absurd h6 (by decide)
private theorem exists_4137 (h6 : 6 ∣ 4137) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4137 :=
  absurd h6 (by decide)
private theorem exists_4138 (h6 : 6 ∣ 4138) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4138 :=
  absurd h6 (by decide)
private theorem exists_4139 (h6 : 6 ∣ 4139) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4139 :=
  absurd h6 (by decide)
private theorem exists_4140 (h6 : 6 ∣ 4140) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4140 :=
  ⟨7, 4133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 (h6 : 6 ∣ 4141) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4141 :=
  absurd h6 (by decide)
private theorem exists_4142 (h6 : 6 ∣ 4142) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4142 :=
  absurd h6 (by decide)
private theorem exists_4143 (h6 : 6 ∣ 4143) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4143 :=
  absurd h6 (by decide)
private theorem exists_4144 (h6 : 6 ∣ 4144) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4144 :=
  absurd h6 (by decide)
private theorem exists_4145 (h6 : 6 ∣ 4145) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4145 :=
  absurd h6 (by decide)
private theorem exists_4146 (h6 : 6 ∣ 4146) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4146 :=
  ⟨7, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 (h6 : 6 ∣ 4147) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4147 :=
  absurd h6 (by decide)
private theorem exists_4148 (h6 : 6 ∣ 4148) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4148 :=
  absurd h6 (by decide)
private theorem exists_4149 (h6 : 6 ∣ 4149) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4149 :=
  absurd h6 (by decide)
private theorem exists_4150 (h6 : 6 ∣ 4150) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4150 :=
  absurd h6 (by decide)
private theorem exists_4151 (h6 : 6 ∣ 4151) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4151 :=
  absurd h6 (by decide)
private theorem exists_4152 (h6 : 6 ∣ 4152) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4152 :=
  ⟨13, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 (h6 : 6 ∣ 4153) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4153 :=
  absurd h6 (by decide)
private theorem exists_4154 (h6 : 6 ∣ 4154) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4154 :=
  absurd h6 (by decide)
private theorem exists_4155 (h6 : 6 ∣ 4155) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4155 :=
  absurd h6 (by decide)
private theorem exists_4156 (h6 : 6 ∣ 4156) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4156 :=
  absurd h6 (by decide)
private theorem exists_4157 (h6 : 6 ∣ 4157) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4157 :=
  absurd h6 (by decide)
private theorem exists_4158 (h6 : 6 ∣ 4158) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4158 :=
  ⟨5, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 (h6 : 6 ∣ 4159) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4159 :=
  absurd h6 (by decide)
private theorem exists_4160 (h6 : 6 ∣ 4160) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4160 :=
  absurd h6 (by decide)
private theorem exists_4161 (h6 : 6 ∣ 4161) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4161 :=
  absurd h6 (by decide)
private theorem exists_4162 (h6 : 6 ∣ 4162) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4162 :=
  absurd h6 (by decide)
private theorem exists_4163 (h6 : 6 ∣ 4163) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4163 :=
  absurd h6 (by decide)
private theorem exists_4164 (h6 : 6 ∣ 4164) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4164 :=
  ⟨5, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 (h6 : 6 ∣ 4165) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4165 :=
  absurd h6 (by decide)
private theorem exists_4166 (h6 : 6 ∣ 4166) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4166 :=
  absurd h6 (by decide)
private theorem exists_4167 (h6 : 6 ∣ 4167) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4167 :=
  absurd h6 (by decide)
private theorem exists_4168 (h6 : 6 ∣ 4168) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4168 :=
  absurd h6 (by decide)
private theorem exists_4169 (h6 : 6 ∣ 4169) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4169 :=
  absurd h6 (by decide)
private theorem exists_4170 (h6 : 6 ∣ 4170) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4170 :=
  ⟨11, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 (h6 : 6 ∣ 4171) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4171 :=
  absurd h6 (by decide)
private theorem exists_4172 (h6 : 6 ∣ 4172) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4172 :=
  absurd h6 (by decide)
private theorem exists_4173 (h6 : 6 ∣ 4173) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4173 :=
  absurd h6 (by decide)
private theorem exists_4174 (h6 : 6 ∣ 4174) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4174 :=
  absurd h6 (by decide)
private theorem exists_4175 (h6 : 6 ∣ 4175) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4175 :=
  absurd h6 (by decide)
private theorem exists_4176 (h6 : 6 ∣ 4176) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4176 :=
  ⟨17, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 (h6 : 6 ∣ 4177) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4177 :=
  absurd h6 (by decide)
private theorem exists_4178 (h6 : 6 ∣ 4178) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4178 :=
  absurd h6 (by decide)
private theorem exists_4179 (h6 : 6 ∣ 4179) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4179 :=
  absurd h6 (by decide)
private theorem exists_4180 (h6 : 6 ∣ 4180) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4180 :=
  absurd h6 (by decide)
private theorem exists_4181 (h6 : 6 ∣ 4181) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4181 :=
  absurd h6 (by decide)
private theorem exists_4182 (h6 : 6 ∣ 4182) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4182 :=
  ⟨5, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 (h6 : 6 ∣ 4183) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4183 :=
  absurd h6 (by decide)
private theorem exists_4184 (h6 : 6 ∣ 4184) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4184 :=
  absurd h6 (by decide)
private theorem exists_4185 (h6 : 6 ∣ 4185) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4185 :=
  absurd h6 (by decide)
private theorem exists_4186 (h6 : 6 ∣ 4186) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4186 :=
  absurd h6 (by decide)
private theorem exists_4187 (h6 : 6 ∣ 4187) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4187 :=
  absurd h6 (by decide)
private theorem exists_4188 (h6 : 6 ∣ 4188) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4188 :=
  ⟨11, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 (h6 : 6 ∣ 4189) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4189 :=
  absurd h6 (by decide)
private theorem exists_4190 (h6 : 6 ∣ 4190) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4190 :=
  absurd h6 (by decide)
private theorem exists_4191 (h6 : 6 ∣ 4191) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4191 :=
  absurd h6 (by decide)
private theorem exists_4192 (h6 : 6 ∣ 4192) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4192 :=
  absurd h6 (by decide)
private theorem exists_4193 (h6 : 6 ∣ 4193) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4193 :=
  absurd h6 (by decide)
private theorem exists_4194 (h6 : 6 ∣ 4194) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4194 :=
  ⟨17, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 (h6 : 6 ∣ 4195) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4195 :=
  absurd h6 (by decide)
private theorem exists_4196 (h6 : 6 ∣ 4196) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4196 :=
  absurd h6 (by decide)
private theorem exists_4197 (h6 : 6 ∣ 4197) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4197 :=
  absurd h6 (by decide)
private theorem exists_4198 (h6 : 6 ∣ 4198) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4198 :=
  absurd h6 (by decide)
private theorem exists_4199 (h6 : 6 ∣ 4199) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4199 :=
  absurd h6 (by decide)
private theorem exists_4200 (h6 : 6 ∣ 4200) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4200 :=
  ⟨23, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 (h6 : 6 ∣ 4201) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4201 :=
  absurd h6 (by decide)
private theorem exists_4202 (h6 : 6 ∣ 4202) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4202 :=
  absurd h6 (by decide)
private theorem exists_4203 (h6 : 6 ∣ 4203) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4203 :=
  absurd h6 (by decide)
private theorem exists_4204 (h6 : 6 ∣ 4204) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4204 :=
  absurd h6 (by decide)
private theorem exists_4205 (h6 : 6 ∣ 4205) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4205 :=
  absurd h6 (by decide)
private theorem exists_4206 (h6 : 6 ∣ 4206) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4206 :=
  ⟨5, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 (h6 : 6 ∣ 4207) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4207 :=
  absurd h6 (by decide)
private theorem exists_4208 (h6 : 6 ∣ 4208) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4208 :=
  absurd h6 (by decide)
private theorem exists_4209 (h6 : 6 ∣ 4209) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4209 :=
  absurd h6 (by decide)
private theorem exists_4210 (h6 : 6 ∣ 4210) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4210 :=
  absurd h6 (by decide)
private theorem exists_4211 (h6 : 6 ∣ 4211) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4211 :=
  absurd h6 (by decide)
private theorem exists_4212 (h6 : 6 ∣ 4212) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4212 :=
  ⟨11, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 (h6 : 6 ∣ 4213) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4213 :=
  absurd h6 (by decide)
private theorem exists_4214 (h6 : 6 ∣ 4214) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4214 :=
  absurd h6 (by decide)
private theorem exists_4215 (h6 : 6 ∣ 4215) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4215 :=
  absurd h6 (by decide)
private theorem exists_4216 (h6 : 6 ∣ 4216) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4216 :=
  absurd h6 (by decide)
private theorem exists_4217 (h6 : 6 ∣ 4217) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4217 :=
  absurd h6 (by decide)
private theorem exists_4218 (h6 : 6 ∣ 4218) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4218 :=
  ⟨7, 4211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 (h6 : 6 ∣ 4219) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4219 :=
  absurd h6 (by decide)
private theorem exists_4220 (h6 : 6 ∣ 4220) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4220 :=
  absurd h6 (by decide)
private theorem exists_4221 (h6 : 6 ∣ 4221) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4221 :=
  absurd h6 (by decide)
private theorem exists_4222 (h6 : 6 ∣ 4222) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4222 :=
  absurd h6 (by decide)
private theorem exists_4223 (h6 : 6 ∣ 4223) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4223 :=
  absurd h6 (by decide)
private theorem exists_4224 (h6 : 6 ∣ 4224) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4224 :=
  ⟨5, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 (h6 : 6 ∣ 4225) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4225 :=
  absurd h6 (by decide)
private theorem exists_4226 (h6 : 6 ∣ 4226) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4226 :=
  absurd h6 (by decide)
private theorem exists_4227 (h6 : 6 ∣ 4227) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4227 :=
  absurd h6 (by decide)
private theorem exists_4228 (h6 : 6 ∣ 4228) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4228 :=
  absurd h6 (by decide)
private theorem exists_4229 (h6 : 6 ∣ 4229) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4229 :=
  absurd h6 (by decide)
private theorem exists_4230 (h6 : 6 ∣ 4230) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4230 :=
  ⟨11, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 (h6 : 6 ∣ 4231) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4231 :=
  absurd h6 (by decide)
private theorem exists_4232 (h6 : 6 ∣ 4232) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4232 :=
  absurd h6 (by decide)
private theorem exists_4233 (h6 : 6 ∣ 4233) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4233 :=
  absurd h6 (by decide)
private theorem exists_4234 (h6 : 6 ∣ 4234) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4234 :=
  absurd h6 (by decide)
private theorem exists_4235 (h6 : 6 ∣ 4235) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4235 :=
  absurd h6 (by decide)
private theorem exists_4236 (h6 : 6 ∣ 4236) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4236 :=
  ⟨5, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 (h6 : 6 ∣ 4237) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4237 :=
  absurd h6 (by decide)
private theorem exists_4238 (h6 : 6 ∣ 4238) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4238 :=
  absurd h6 (by decide)
private theorem exists_4239 (h6 : 6 ∣ 4239) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4239 :=
  absurd h6 (by decide)
private theorem exists_4240 (h6 : 6 ∣ 4240) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4240 :=
  absurd h6 (by decide)
private theorem exists_4241 (h6 : 6 ∣ 4241) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4241 :=
  absurd h6 (by decide)
private theorem exists_4242 (h6 : 6 ∣ 4242) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4242 :=
  ⟨11, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 (h6 : 6 ∣ 4243) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4243 :=
  absurd h6 (by decide)
private theorem exists_4244 (h6 : 6 ∣ 4244) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4244 :=
  absurd h6 (by decide)
private theorem exists_4245 (h6 : 6 ∣ 4245) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4245 :=
  absurd h6 (by decide)
private theorem exists_4246 (h6 : 6 ∣ 4246) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = 4246 :=
  absurd h6 (by decide)
private theorem exists_block_4097_4116 (d : ℕ) (hlo : 4097 ≤ d) (hhi : d ≤ 4116) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4097 h6
  · exact exists_4098 h6
  · exact exists_4099 h6
  · exact exists_4100 h6
  · exact exists_4101 h6
  · exact exists_4102 h6
  · exact exists_4103 h6
  · exact exists_4104 h6
  · exact exists_4105 h6
  · exact exists_4106 h6
  · exact exists_4107 h6
  · exact exists_4108 h6
  · exact exists_4109 h6
  · exact exists_4110 h6
  · exact exists_4111 h6
  · exact exists_4112 h6
  · exact exists_4113 h6
  · exact exists_4114 h6
  · exact exists_4115 h6
  · exact exists_4116 h6
private theorem exists_block_4117_4136 (d : ℕ) (hlo : 4117 ≤ d) (hhi : d ≤ 4136) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4117 h6
  · exact exists_4118 h6
  · exact exists_4119 h6
  · exact exists_4120 h6
  · exact exists_4121 h6
  · exact exists_4122 h6
  · exact exists_4123 h6
  · exact exists_4124 h6
  · exact exists_4125 h6
  · exact exists_4126 h6
  · exact exists_4127 h6
  · exact exists_4128 h6
  · exact exists_4129 h6
  · exact exists_4130 h6
  · exact exists_4131 h6
  · exact exists_4132 h6
  · exact exists_4133 h6
  · exact exists_4134 h6
  · exact exists_4135 h6
  · exact exists_4136 h6
private theorem exists_block_4137_4156 (d : ℕ) (hlo : 4137 ≤ d) (hhi : d ≤ 4156) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4137 h6
  · exact exists_4138 h6
  · exact exists_4139 h6
  · exact exists_4140 h6
  · exact exists_4141 h6
  · exact exists_4142 h6
  · exact exists_4143 h6
  · exact exists_4144 h6
  · exact exists_4145 h6
  · exact exists_4146 h6
  · exact exists_4147 h6
  · exact exists_4148 h6
  · exact exists_4149 h6
  · exact exists_4150 h6
  · exact exists_4151 h6
  · exact exists_4152 h6
  · exact exists_4153 h6
  · exact exists_4154 h6
  · exact exists_4155 h6
  · exact exists_4156 h6
private theorem exists_block_4157_4176 (d : ℕ) (hlo : 4157 ≤ d) (hhi : d ≤ 4176) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4157 h6
  · exact exists_4158 h6
  · exact exists_4159 h6
  · exact exists_4160 h6
  · exact exists_4161 h6
  · exact exists_4162 h6
  · exact exists_4163 h6
  · exact exists_4164 h6
  · exact exists_4165 h6
  · exact exists_4166 h6
  · exact exists_4167 h6
  · exact exists_4168 h6
  · exact exists_4169 h6
  · exact exists_4170 h6
  · exact exists_4171 h6
  · exact exists_4172 h6
  · exact exists_4173 h6
  · exact exists_4174 h6
  · exact exists_4175 h6
  · exact exists_4176 h6
private theorem exists_block_4177_4196 (d : ℕ) (hlo : 4177 ≤ d) (hhi : d ≤ 4196) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4177 h6
  · exact exists_4178 h6
  · exact exists_4179 h6
  · exact exists_4180 h6
  · exact exists_4181 h6
  · exact exists_4182 h6
  · exact exists_4183 h6
  · exact exists_4184 h6
  · exact exists_4185 h6
  · exact exists_4186 h6
  · exact exists_4187 h6
  · exact exists_4188 h6
  · exact exists_4189 h6
  · exact exists_4190 h6
  · exact exists_4191 h6
  · exact exists_4192 h6
  · exact exists_4193 h6
  · exact exists_4194 h6
  · exact exists_4195 h6
  · exact exists_4196 h6
private theorem exists_block_4197_4216 (d : ℕ) (hlo : 4197 ≤ d) (hhi : d ≤ 4216) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4197 h6
  · exact exists_4198 h6
  · exact exists_4199 h6
  · exact exists_4200 h6
  · exact exists_4201 h6
  · exact exists_4202 h6
  · exact exists_4203 h6
  · exact exists_4204 h6
  · exact exists_4205 h6
  · exact exists_4206 h6
  · exact exists_4207 h6
  · exact exists_4208 h6
  · exact exists_4209 h6
  · exact exists_4210 h6
  · exact exists_4211 h6
  · exact exists_4212 h6
  · exact exists_4213 h6
  · exact exists_4214 h6
  · exact exists_4215 h6
  · exact exists_4216 h6
private theorem exists_block_4217_4236 (d : ℕ) (hlo : 4217 ≤ d) (hhi : d ≤ 4236) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4217 h6
  · exact exists_4218 h6
  · exact exists_4219 h6
  · exact exists_4220 h6
  · exact exists_4221 h6
  · exact exists_4222 h6
  · exact exists_4223 h6
  · exact exists_4224 h6
  · exact exists_4225 h6
  · exact exists_4226 h6
  · exact exists_4227 h6
  · exact exists_4228 h6
  · exact exists_4229 h6
  · exact exists_4230 h6
  · exact exists_4231 h6
  · exact exists_4232 h6
  · exact exists_4233 h6
  · exact exists_4234 h6
  · exact exists_4235 h6
  · exact exists_4236 h6
private theorem exists_block_4237_4246 (d : ℕ) (hlo : 4237 ≤ d) (hhi : d ≤ 4246) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  interval_cases d
  · exact exists_4237 h6
  · exact exists_4238 h6
  · exact exists_4239 h6
  · exact exists_4240 h6
  · exact exists_4241 h6
  · exact exists_4242 h6
  · exact exists_4243 h6
  · exact exists_4244 h6
  · exact exists_4245 h6
  · exact exists_4246 h6

private theorem exists_of_range (d : ℕ) (hn : 4096 < d) (hN : d ≤ 4246) (h6 : 6 ∣ d) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d := by
  rcases Nat.lt_or_ge d 4117 with h4117 | h4117
  · exact exists_block_4097_4116 d (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4117) h6
  rcases Nat.lt_or_ge d 4137 with h4137 | h4137
  · exact exists_block_4117_4136 d h4117 (Nat.lt_succ_iff.mp h4137) h6
  rcases Nat.lt_or_ge d 4157 with h4157 | h4157
  · exact exists_block_4137_4156 d h4137 (Nat.lt_succ_iff.mp h4157) h6
  rcases Nat.lt_or_ge d 4177 with h4177 | h4177
  · exact exists_block_4157_4176 d h4157 (Nat.lt_succ_iff.mp h4177) h6
  rcases Nat.lt_or_ge d 4197 with h4197 | h4197
  · exact exists_block_4177_4196 d h4177 (Nat.lt_succ_iff.mp h4197) h6
  rcases Nat.lt_or_ge d 4217 with h4217 | h4217
  · exact exists_block_4197_4216 d h4197 (Nat.lt_succ_iff.mp h4217) h6
  rcases Nat.lt_or_ge d 4237 with h4237 | h4237
  · exact exists_block_4217_4236 d h4217 (Nat.lt_succ_iff.mp h4237) h6
  exact exists_block_4237_4246 d h4237 hN h6

def H1 : Prop :=
  ∀ d : ℕ, 4096 < d → d ≤ 4246 → 6 ∣ d → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

def H2 : Prop :=
  ∀ d : ℕ, 4246 < d → 6 ∣ d → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ p = q+d) → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

theorem H1_holds : H1 := by
  intro d hn hN h6
  exact exists_of_range d hn hN h6

theorem main : H1 → H2 → OMA.R_oeis_a120397_R1.H1 := by
  intro h1 h2 d hl h6 hx
  rcases Nat.lt_or_ge 4246 d with h | h
  · exact h2 d h h6 hx
  · exact h1 d hl h h6

end OMA.R_oeis_a120397_R1_H1_R1
