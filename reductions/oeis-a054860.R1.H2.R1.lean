import OMAReductions.R_oeis_a054860_R1
import Mathlib

/-
  Every even m with 4096 < m ≤ 4246 is a sum of two primes.
  The leftover is every even m with 4246 < m ≤ 4*10^18.
-/

namespace OMA.R_oeis_a054860_R1_H2_R1

private theorem exists_4097 (he : Even 4097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4097 :=
  absurd he (by decide)
private theorem exists_4098 (he : Even 4098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4098 :=
  ⟨5, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 (he : Even 4099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4099 :=
  absurd he (by decide)
private theorem exists_4100 (he : Even 4100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4100 :=
  ⟨7, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4101 (he : Even 4101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4101 :=
  absurd he (by decide)
private theorem exists_4102 (he : Even 4102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4102 :=
  ⟨3, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 (he : Even 4103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4103 :=
  absurd he (by decide)
private theorem exists_4104 (he : Even 4104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4104 :=
  ⟨5, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 (he : Even 4105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4105 :=
  absurd he (by decide)
private theorem exists_4106 (he : Even 4106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4106 :=
  ⟨7, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 (he : Even 4107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4107 :=
  absurd he (by decide)
private theorem exists_4108 (he : Even 4108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4108 :=
  ⟨17, 4091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 (he : Even 4109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4109 :=
  absurd he (by decide)
private theorem exists_4110 (he : Even 4110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4110 :=
  ⟨11, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 (he : Even 4111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4111 :=
  absurd he (by decide)
private theorem exists_4112 (he : Even 4112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4112 :=
  ⟨13, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 (he : Even 4113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4113 :=
  absurd he (by decide)
private theorem exists_4114 (he : Even 4114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4114 :=
  ⟨3, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 (he : Even 4115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4115 :=
  absurd he (by decide)
private theorem exists_4116 (he : Even 4116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4116 :=
  ⟨5, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 (he : Even 4117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4117 :=
  absurd he (by decide)
private theorem exists_4118 (he : Even 4118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4118 :=
  ⟨7, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 (he : Even 4119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4119 :=
  absurd he (by decide)
private theorem exists_4120 (he : Even 4120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4120 :=
  ⟨29, 4091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4121 (he : Even 4121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4121 :=
  absurd he (by decide)
private theorem exists_4122 (he : Even 4122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4122 :=
  ⟨11, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 (he : Even 4123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4123 :=
  absurd he (by decide)
private theorem exists_4124 (he : Even 4124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4124 :=
  ⟨13, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 (he : Even 4125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4125 :=
  absurd he (by decide)
private theorem exists_4126 (he : Even 4126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4126 :=
  ⟨47, 4079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 (he : Even 4127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4127 :=
  absurd he (by decide)
private theorem exists_4128 (he : Even 4128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4128 :=
  ⟨17, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 (he : Even 4129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4129 :=
  absurd he (by decide)
private theorem exists_4130 (he : Even 4130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4130 :=
  ⟨3, 4127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 (he : Even 4131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4131 :=
  absurd he (by decide)
private theorem exists_4132 (he : Even 4132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4132 :=
  ⟨3, 4129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 (he : Even 4133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4133 :=
  absurd he (by decide)
private theorem exists_4134 (he : Even 4134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4134 :=
  ⟨5, 4129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 (he : Even 4135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4135 :=
  absurd he (by decide)
private theorem exists_4136 (he : Even 4136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4136 :=
  ⟨3, 4133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 (he : Even 4137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4137 :=
  absurd he (by decide)
private theorem exists_4138 (he : Even 4138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4138 :=
  ⟨5, 4133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 (he : Even 4139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4139 :=
  absurd he (by decide)
private theorem exists_4140 (he : Even 4140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4140 :=
  ⟨7, 4133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 (he : Even 4141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4141 :=
  absurd he (by decide)
private theorem exists_4142 (he : Even 4142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4142 :=
  ⟨3, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 (he : Even 4143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4143 :=
  absurd he (by decide)
private theorem exists_4144 (he : Even 4144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4144 :=
  ⟨5, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 (he : Even 4145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4145 :=
  absurd he (by decide)
private theorem exists_4146 (he : Even 4146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4146 :=
  ⟨7, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 (he : Even 4147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4147 :=
  absurd he (by decide)
private theorem exists_4148 (he : Even 4148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4148 :=
  ⟨19, 4129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 (he : Even 4149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4149 :=
  absurd he (by decide)
private theorem exists_4150 (he : Even 4150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4150 :=
  ⟨11, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4151 (he : Even 4151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4151 :=
  absurd he (by decide)
private theorem exists_4152 (he : Even 4152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4152 :=
  ⟨13, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 (he : Even 4153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4153 :=
  absurd he (by decide)
private theorem exists_4154 (he : Even 4154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4154 :=
  ⟨43, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 (he : Even 4155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4155 :=
  absurd he (by decide)
private theorem exists_4156 (he : Even 4156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4156 :=
  ⟨3, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 (he : Even 4157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4157 :=
  absurd he (by decide)
private theorem exists_4158 (he : Even 4158) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4158 :=
  ⟨5, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 (he : Even 4159) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4159 :=
  absurd he (by decide)
private theorem exists_4160 (he : Even 4160) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4160 :=
  ⟨3, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 (he : Even 4161) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4161 :=
  absurd he (by decide)
private theorem exists_4162 (he : Even 4162) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4162 :=
  ⟨3, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 (he : Even 4163) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4163 :=
  absurd he (by decide)
private theorem exists_4164 (he : Even 4164) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4164 :=
  ⟨5, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 (he : Even 4165) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4165 :=
  absurd he (by decide)
private theorem exists_4166 (he : Even 4166) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4166 :=
  ⟨7, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 (he : Even 4167) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4167 :=
  absurd he (by decide)
private theorem exists_4168 (he : Even 4168) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4168 :=
  ⟨11, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 (he : Even 4169) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4169 :=
  absurd he (by decide)
private theorem exists_4170 (he : Even 4170) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4170 :=
  ⟨11, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 (he : Even 4171) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4171 :=
  absurd he (by decide)
private theorem exists_4172 (he : Even 4172) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4172 :=
  ⟨13, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 (he : Even 4173) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4173 :=
  absurd he (by decide)
private theorem exists_4174 (he : Even 4174) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4174 :=
  ⟨17, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 (he : Even 4175) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4175 :=
  absurd he (by decide)
private theorem exists_4176 (he : Even 4176) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4176 :=
  ⟨17, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 (he : Even 4177) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4177 :=
  absurd he (by decide)
private theorem exists_4178 (he : Even 4178) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4178 :=
  ⟨19, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 (he : Even 4179) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4179 :=
  absurd he (by decide)
private theorem exists_4180 (he : Even 4180) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4180 :=
  ⟨3, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 (he : Even 4181) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4181 :=
  absurd he (by decide)
private theorem exists_4182 (he : Even 4182) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4182 :=
  ⟨5, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 (he : Even 4183) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4183 :=
  absurd he (by decide)
private theorem exists_4184 (he : Even 4184) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4184 :=
  ⟨7, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 (he : Even 4185) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4185 :=
  absurd he (by decide)
private theorem exists_4186 (he : Even 4186) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4186 :=
  ⟨29, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 (he : Even 4187) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4187 :=
  absurd he (by decide)
private theorem exists_4188 (he : Even 4188) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4188 :=
  ⟨11, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 (he : Even 4189) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4189 :=
  absurd he (by decide)
private theorem exists_4190 (he : Even 4190) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4190 :=
  ⟨13, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 (he : Even 4191) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4191 :=
  absurd he (by decide)
private theorem exists_4192 (he : Even 4192) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4192 :=
  ⟨53, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 (he : Even 4193) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4193 :=
  absurd he (by decide)
private theorem exists_4194 (he : Even 4194) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4194 :=
  ⟨17, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 (he : Even 4195) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4195 :=
  absurd he (by decide)
private theorem exists_4196 (he : Even 4196) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4196 :=
  ⟨19, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 (he : Even 4197) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4197 :=
  absurd he (by decide)
private theorem exists_4198 (he : Even 4198) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4198 :=
  ⟨41, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 (he : Even 4199) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4199 :=
  absurd he (by decide)
private theorem exists_4200 (he : Even 4200) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4200 :=
  ⟨23, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 (he : Even 4201) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4201 :=
  absurd he (by decide)
private theorem exists_4202 (he : Even 4202) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4202 :=
  ⟨43, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4203 (he : Even 4203) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4203 :=
  absurd he (by decide)
private theorem exists_4204 (he : Even 4204) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4204 :=
  ⟨3, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4205 (he : Even 4205) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4205 :=
  absurd he (by decide)
private theorem exists_4206 (he : Even 4206) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4206 :=
  ⟨5, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 (he : Even 4207) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4207 :=
  absurd he (by decide)
private theorem exists_4208 (he : Even 4208) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4208 :=
  ⟨7, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4209 (he : Even 4209) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4209 :=
  absurd he (by decide)
private theorem exists_4210 (he : Even 4210) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4210 :=
  ⟨53, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4211 (he : Even 4211) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4211 :=
  absurd he (by decide)
private theorem exists_4212 (he : Even 4212) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4212 :=
  ⟨11, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 (he : Even 4213) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4213 :=
  absurd he (by decide)
private theorem exists_4214 (he : Even 4214) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4214 :=
  ⟨3, 4211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4215 (he : Even 4215) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4215 :=
  absurd he (by decide)
private theorem exists_4216 (he : Even 4216) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4216 :=
  ⟨5, 4211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4217 (he : Even 4217) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4217 :=
  absurd he (by decide)
private theorem exists_4218 (he : Even 4218) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4218 :=
  ⟨7, 4211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 (he : Even 4219) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4219 :=
  absurd he (by decide)
private theorem exists_4220 (he : Even 4220) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4220 :=
  ⟨3, 4217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4221 (he : Even 4221) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4221 :=
  absurd he (by decide)
private theorem exists_4222 (he : Even 4222) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4222 :=
  ⟨3, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4223 (he : Even 4223) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4223 :=
  absurd he (by decide)
private theorem exists_4224 (he : Even 4224) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4224 :=
  ⟨5, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 (he : Even 4225) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4225 :=
  absurd he (by decide)
private theorem exists_4226 (he : Even 4226) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4226 :=
  ⟨7, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4227 (he : Even 4227) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4227 :=
  absurd he (by decide)
private theorem exists_4228 (he : Even 4228) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4228 :=
  ⟨11, 4217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4229 (he : Even 4229) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4229 :=
  absurd he (by decide)
private theorem exists_4230 (he : Even 4230) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4230 :=
  ⟨11, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 (he : Even 4231) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4231 :=
  absurd he (by decide)
private theorem exists_4232 (he : Even 4232) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4232 :=
  ⟨3, 4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4233 (he : Even 4233) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4233 :=
  absurd he (by decide)
private theorem exists_4234 (he : Even 4234) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4234 :=
  ⟨3, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4235 (he : Even 4235) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4235 :=
  absurd he (by decide)
private theorem exists_4236 (he : Even 4236) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4236 :=
  ⟨5, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 (he : Even 4237) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4237 :=
  absurd he (by decide)
private theorem exists_4238 (he : Even 4238) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4238 :=
  ⟨7, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4239 (he : Even 4239) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4239 :=
  absurd he (by decide)
private theorem exists_4240 (he : Even 4240) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4240 :=
  ⟨11, 4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4241 (he : Even 4241) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4241 :=
  absurd he (by decide)
private theorem exists_4242 (he : Even 4242) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4242 :=
  ⟨11, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 (he : Even 4243) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4243 :=
  absurd he (by decide)
private theorem exists_4244 (he : Even 4244) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4244 :=
  ⟨3, 4241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4245 (he : Even 4245) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4245 :=
  absurd he (by decide)
private theorem exists_4246 (he : Even 4246) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4246 :=
  ⟨3, 4243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4097_4116 (m : ℕ) (hlo : 4097 ≤ m) (hhi : m ≤ 4116) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4097 he
  · exact exists_4098 he
  · exact exists_4099 he
  · exact exists_4100 he
  · exact exists_4101 he
  · exact exists_4102 he
  · exact exists_4103 he
  · exact exists_4104 he
  · exact exists_4105 he
  · exact exists_4106 he
  · exact exists_4107 he
  · exact exists_4108 he
  · exact exists_4109 he
  · exact exists_4110 he
  · exact exists_4111 he
  · exact exists_4112 he
  · exact exists_4113 he
  · exact exists_4114 he
  · exact exists_4115 he
  · exact exists_4116 he
private theorem exists_block_4117_4136 (m : ℕ) (hlo : 4117 ≤ m) (hhi : m ≤ 4136) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4117 he
  · exact exists_4118 he
  · exact exists_4119 he
  · exact exists_4120 he
  · exact exists_4121 he
  · exact exists_4122 he
  · exact exists_4123 he
  · exact exists_4124 he
  · exact exists_4125 he
  · exact exists_4126 he
  · exact exists_4127 he
  · exact exists_4128 he
  · exact exists_4129 he
  · exact exists_4130 he
  · exact exists_4131 he
  · exact exists_4132 he
  · exact exists_4133 he
  · exact exists_4134 he
  · exact exists_4135 he
  · exact exists_4136 he
private theorem exists_block_4137_4156 (m : ℕ) (hlo : 4137 ≤ m) (hhi : m ≤ 4156) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4137 he
  · exact exists_4138 he
  · exact exists_4139 he
  · exact exists_4140 he
  · exact exists_4141 he
  · exact exists_4142 he
  · exact exists_4143 he
  · exact exists_4144 he
  · exact exists_4145 he
  · exact exists_4146 he
  · exact exists_4147 he
  · exact exists_4148 he
  · exact exists_4149 he
  · exact exists_4150 he
  · exact exists_4151 he
  · exact exists_4152 he
  · exact exists_4153 he
  · exact exists_4154 he
  · exact exists_4155 he
  · exact exists_4156 he
private theorem exists_block_4157_4176 (m : ℕ) (hlo : 4157 ≤ m) (hhi : m ≤ 4176) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4157 he
  · exact exists_4158 he
  · exact exists_4159 he
  · exact exists_4160 he
  · exact exists_4161 he
  · exact exists_4162 he
  · exact exists_4163 he
  · exact exists_4164 he
  · exact exists_4165 he
  · exact exists_4166 he
  · exact exists_4167 he
  · exact exists_4168 he
  · exact exists_4169 he
  · exact exists_4170 he
  · exact exists_4171 he
  · exact exists_4172 he
  · exact exists_4173 he
  · exact exists_4174 he
  · exact exists_4175 he
  · exact exists_4176 he
private theorem exists_block_4177_4196 (m : ℕ) (hlo : 4177 ≤ m) (hhi : m ≤ 4196) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4177 he
  · exact exists_4178 he
  · exact exists_4179 he
  · exact exists_4180 he
  · exact exists_4181 he
  · exact exists_4182 he
  · exact exists_4183 he
  · exact exists_4184 he
  · exact exists_4185 he
  · exact exists_4186 he
  · exact exists_4187 he
  · exact exists_4188 he
  · exact exists_4189 he
  · exact exists_4190 he
  · exact exists_4191 he
  · exact exists_4192 he
  · exact exists_4193 he
  · exact exists_4194 he
  · exact exists_4195 he
  · exact exists_4196 he
private theorem exists_block_4197_4216 (m : ℕ) (hlo : 4197 ≤ m) (hhi : m ≤ 4216) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4197 he
  · exact exists_4198 he
  · exact exists_4199 he
  · exact exists_4200 he
  · exact exists_4201 he
  · exact exists_4202 he
  · exact exists_4203 he
  · exact exists_4204 he
  · exact exists_4205 he
  · exact exists_4206 he
  · exact exists_4207 he
  · exact exists_4208 he
  · exact exists_4209 he
  · exact exists_4210 he
  · exact exists_4211 he
  · exact exists_4212 he
  · exact exists_4213 he
  · exact exists_4214 he
  · exact exists_4215 he
  · exact exists_4216 he
private theorem exists_block_4217_4236 (m : ℕ) (hlo : 4217 ≤ m) (hhi : m ≤ 4236) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4217 he
  · exact exists_4218 he
  · exact exists_4219 he
  · exact exists_4220 he
  · exact exists_4221 he
  · exact exists_4222 he
  · exact exists_4223 he
  · exact exists_4224 he
  · exact exists_4225 he
  · exact exists_4226 he
  · exact exists_4227 he
  · exact exists_4228 he
  · exact exists_4229 he
  · exact exists_4230 he
  · exact exists_4231 he
  · exact exists_4232 he
  · exact exists_4233 he
  · exact exists_4234 he
  · exact exists_4235 he
  · exact exists_4236 he
private theorem exists_block_4237_4246 (m : ℕ) (hlo : 4237 ≤ m) (hhi : m ≤ 4246) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4237 he
  · exact exists_4238 he
  · exact exists_4239 he
  · exact exists_4240 he
  · exact exists_4241 he
  · exact exists_4242 he
  · exact exists_4243 he
  · exact exists_4244 he
  · exact exists_4245 he
  · exact exists_4246 he

private theorem exists_of_range (m : ℕ) (hn : 4096 < m) (hN : m ≤ 4246) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  rcases Nat.lt_or_ge m 4117 with h4117 | h4117
  · exact exists_block_4097_4116 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4117) he
  rcases Nat.lt_or_ge m 4137 with h4137 | h4137
  · exact exists_block_4117_4136 m h4117 (Nat.lt_succ_iff.mp h4137) he
  rcases Nat.lt_or_ge m 4157 with h4157 | h4157
  · exact exists_block_4137_4156 m h4137 (Nat.lt_succ_iff.mp h4157) he
  rcases Nat.lt_or_ge m 4177 with h4177 | h4177
  · exact exists_block_4157_4176 m h4157 (Nat.lt_succ_iff.mp h4177) he
  rcases Nat.lt_or_ge m 4197 with h4197 | h4197
  · exact exists_block_4177_4196 m h4177 (Nat.lt_succ_iff.mp h4197) he
  rcases Nat.lt_or_ge m 4217 with h4217 | h4217
  · exact exists_block_4197_4216 m h4197 (Nat.lt_succ_iff.mp h4217) he
  rcases Nat.lt_or_ge m 4237 with h4237 | h4237
  · exact exists_block_4217_4236 m h4217 (Nat.lt_succ_iff.mp h4237) he
  exact exists_block_4237_4246 m h4237 hN he

def H1 : Prop :=
  ∀ m : ℕ, 4096 < m → m ≤ 4246 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 4246 < m → m ≤ 4*10^18 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a054860_R1.H2 := by
  intro h1 h2 m hm hM he
  rcases Nat.lt_or_ge 4246 m with h | h
  · exact h2 m h hM he
  · exact h1 m hm h he

end OMA.R_oeis_a054860_R1_H2_R1
