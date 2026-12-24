import OMAReductions.R_oeis_a120292_R1_H1_R1
import Mathlib

/-
  Every t with 4096 ≤ t ≤ 4245: if t is prime there is a prime q with t ∣ q + 1 and q^2 ≤ 8t^3.
  The leftover is every t > 4245.
-/

namespace OMA.R_oeis_a120292_R1_H1_R1_H1_R1

private theorem exists_4096 (hp : Nat.Prime 4096) : ∃ q : ℕ, q.Prime ∧ 4096 ∣ q+1 ∧ q^2 ≤ 8 * 4096^3 :=
  absurd hp (by norm_num)
private theorem exists_4097 (hp : Nat.Prime 4097) : ∃ q : ℕ, q.Prime ∧ 4097 ∣ q+1 ∧ q^2 ≤ 8 * 4097^3 :=
  absurd hp (by norm_num)
private theorem exists_4098 (hp : Nat.Prime 4098) : ∃ q : ℕ, q.Prime ∧ 4098 ∣ q+1 ∧ q^2 ≤ 8 * 4098^3 :=
  absurd hp (by norm_num)
private theorem exists_4099 (hp : Nat.Prime 4099) : ∃ q : ℕ, q.Prime ∧ 4099 ∣ q+1 ∧ q^2 ≤ 8 * 4099^3 :=
  ⟨24593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 (hp : Nat.Prime 4100) : ∃ q : ℕ, q.Prime ∧ 4100 ∣ q+1 ∧ q^2 ≤ 8 * 4100^3 :=
  absurd hp (by norm_num)
private theorem exists_4101 (hp : Nat.Prime 4101) : ∃ q : ℕ, q.Prime ∧ 4101 ∣ q+1 ∧ q^2 ≤ 8 * 4101^3 :=
  absurd hp (by norm_num)
private theorem exists_4102 (hp : Nat.Prime 4102) : ∃ q : ℕ, q.Prime ∧ 4102 ∣ q+1 ∧ q^2 ≤ 8 * 4102^3 :=
  absurd hp (by norm_num)
private theorem exists_4103 (hp : Nat.Prime 4103) : ∃ q : ℕ, q.Prime ∧ 4103 ∣ q+1 ∧ q^2 ≤ 8 * 4103^3 :=
  absurd hp (by norm_num)
private theorem exists_4104 (hp : Nat.Prime 4104) : ∃ q : ℕ, q.Prime ∧ 4104 ∣ q+1 ∧ q^2 ≤ 8 * 4104^3 :=
  absurd hp (by norm_num)
private theorem exists_4105 (hp : Nat.Prime 4105) : ∃ q : ℕ, q.Prime ∧ 4105 ∣ q+1 ∧ q^2 ≤ 8 * 4105^3 :=
  absurd hp (by norm_num)
private theorem exists_4106 (hp : Nat.Prime 4106) : ∃ q : ℕ, q.Prime ∧ 4106 ∣ q+1 ∧ q^2 ≤ 8 * 4106^3 :=
  absurd hp (by norm_num)
private theorem exists_4107 (hp : Nat.Prime 4107) : ∃ q : ℕ, q.Prime ∧ 4107 ∣ q+1 ∧ q^2 ≤ 8 * 4107^3 :=
  absurd hp (by norm_num)
private theorem exists_4108 (hp : Nat.Prime 4108) : ∃ q : ℕ, q.Prime ∧ 4108 ∣ q+1 ∧ q^2 ≤ 8 * 4108^3 :=
  absurd hp (by norm_num)
private theorem exists_4109 (hp : Nat.Prime 4109) : ∃ q : ℕ, q.Prime ∧ 4109 ∣ q+1 ∧ q^2 ≤ 8 * 4109^3 :=
  absurd hp (by norm_num)
private theorem exists_4110 (hp : Nat.Prime 4110) : ∃ q : ℕ, q.Prime ∧ 4110 ∣ q+1 ∧ q^2 ≤ 8 * 4110^3 :=
  absurd hp (by norm_num)
private theorem exists_4111 (hp : Nat.Prime 4111) : ∃ q : ℕ, q.Prime ∧ 4111 ∣ q+1 ∧ q^2 ≤ 8 * 4111^3 :=
  ⟨8221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 (hp : Nat.Prime 4112) : ∃ q : ℕ, q.Prime ∧ 4112 ∣ q+1 ∧ q^2 ≤ 8 * 4112^3 :=
  absurd hp (by norm_num)
private theorem exists_4113 (hp : Nat.Prime 4113) : ∃ q : ℕ, q.Prime ∧ 4113 ∣ q+1 ∧ q^2 ≤ 8 * 4113^3 :=
  absurd hp (by norm_num)
private theorem exists_4114 (hp : Nat.Prime 4114) : ∃ q : ℕ, q.Prime ∧ 4114 ∣ q+1 ∧ q^2 ≤ 8 * 4114^3 :=
  absurd hp (by norm_num)
private theorem exists_4115 (hp : Nat.Prime 4115) : ∃ q : ℕ, q.Prime ∧ 4115 ∣ q+1 ∧ q^2 ≤ 8 * 4115^3 :=
  absurd hp (by norm_num)
private theorem exists_4116 (hp : Nat.Prime 4116) : ∃ q : ℕ, q.Prime ∧ 4116 ∣ q+1 ∧ q^2 ≤ 8 * 4116^3 :=
  absurd hp (by norm_num)
private theorem exists_4117 (hp : Nat.Prime 4117) : ∃ q : ℕ, q.Prime ∧ 4117 ∣ q+1 ∧ q^2 ≤ 8 * 4117^3 :=
  absurd hp (by norm_num)
private theorem exists_4118 (hp : Nat.Prime 4118) : ∃ q : ℕ, q.Prime ∧ 4118 ∣ q+1 ∧ q^2 ≤ 8 * 4118^3 :=
  absurd hp (by norm_num)
private theorem exists_4119 (hp : Nat.Prime 4119) : ∃ q : ℕ, q.Prime ∧ 4119 ∣ q+1 ∧ q^2 ≤ 8 * 4119^3 :=
  absurd hp (by norm_num)
private theorem exists_4120 (hp : Nat.Prime 4120) : ∃ q : ℕ, q.Prime ∧ 4120 ∣ q+1 ∧ q^2 ≤ 8 * 4120^3 :=
  absurd hp (by norm_num)
private theorem exists_4121 (hp : Nat.Prime 4121) : ∃ q : ℕ, q.Prime ∧ 4121 ∣ q+1 ∧ q^2 ≤ 8 * 4121^3 :=
  absurd hp (by norm_num)
private theorem exists_4122 (hp : Nat.Prime 4122) : ∃ q : ℕ, q.Prime ∧ 4122 ∣ q+1 ∧ q^2 ≤ 8 * 4122^3 :=
  absurd hp (by norm_num)
private theorem exists_4123 (hp : Nat.Prime 4123) : ∃ q : ℕ, q.Prime ∧ 4123 ∣ q+1 ∧ q^2 ≤ 8 * 4123^3 :=
  absurd hp (by norm_num)
private theorem exists_4124 (hp : Nat.Prime 4124) : ∃ q : ℕ, q.Prime ∧ 4124 ∣ q+1 ∧ q^2 ≤ 8 * 4124^3 :=
  absurd hp (by norm_num)
private theorem exists_4125 (hp : Nat.Prime 4125) : ∃ q : ℕ, q.Prime ∧ 4125 ∣ q+1 ∧ q^2 ≤ 8 * 4125^3 :=
  absurd hp (by norm_num)
private theorem exists_4126 (hp : Nat.Prime 4126) : ∃ q : ℕ, q.Prime ∧ 4126 ∣ q+1 ∧ q^2 ≤ 8 * 4126^3 :=
  absurd hp (by norm_num)
private theorem exists_4127 (hp : Nat.Prime 4127) : ∃ q : ℕ, q.Prime ∧ 4127 ∣ q+1 ∧ q^2 ≤ 8 * 4127^3 :=
  ⟨41269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 (hp : Nat.Prime 4128) : ∃ q : ℕ, q.Prime ∧ 4128 ∣ q+1 ∧ q^2 ≤ 8 * 4128^3 :=
  absurd hp (by norm_num)
private theorem exists_4129 (hp : Nat.Prime 4129) : ∃ q : ℕ, q.Prime ∧ 4129 ∣ q+1 ∧ q^2 ≤ 8 * 4129^3 :=
  ⟨49547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 (hp : Nat.Prime 4130) : ∃ q : ℕ, q.Prime ∧ 4130 ∣ q+1 ∧ q^2 ≤ 8 * 4130^3 :=
  absurd hp (by norm_num)
private theorem exists_4131 (hp : Nat.Prime 4131) : ∃ q : ℕ, q.Prime ∧ 4131 ∣ q+1 ∧ q^2 ≤ 8 * 4131^3 :=
  absurd hp (by norm_num)
private theorem exists_4132 (hp : Nat.Prime 4132) : ∃ q : ℕ, q.Prime ∧ 4132 ∣ q+1 ∧ q^2 ≤ 8 * 4132^3 :=
  absurd hp (by norm_num)
private theorem exists_4133 (hp : Nat.Prime 4133) : ∃ q : ℕ, q.Prime ∧ 4133 ∣ q+1 ∧ q^2 ≤ 8 * 4133^3 :=
  ⟨99191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 (hp : Nat.Prime 4134) : ∃ q : ℕ, q.Prime ∧ 4134 ∣ q+1 ∧ q^2 ≤ 8 * 4134^3 :=
  absurd hp (by norm_num)
private theorem exists_4135 (hp : Nat.Prime 4135) : ∃ q : ℕ, q.Prime ∧ 4135 ∣ q+1 ∧ q^2 ≤ 8 * 4135^3 :=
  absurd hp (by norm_num)
private theorem exists_4136 (hp : Nat.Prime 4136) : ∃ q : ℕ, q.Prime ∧ 4136 ∣ q+1 ∧ q^2 ≤ 8 * 4136^3 :=
  absurd hp (by norm_num)
private theorem exists_4137 (hp : Nat.Prime 4137) : ∃ q : ℕ, q.Prime ∧ 4137 ∣ q+1 ∧ q^2 ≤ 8 * 4137^3 :=
  absurd hp (by norm_num)
private theorem exists_4138 (hp : Nat.Prime 4138) : ∃ q : ℕ, q.Prime ∧ 4138 ∣ q+1 ∧ q^2 ≤ 8 * 4138^3 :=
  absurd hp (by norm_num)
private theorem exists_4139 (hp : Nat.Prime 4139) : ∃ q : ℕ, q.Prime ∧ 4139 ∣ q+1 ∧ q^2 ≤ 8 * 4139^3 :=
  ⟨41389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 (hp : Nat.Prime 4140) : ∃ q : ℕ, q.Prime ∧ 4140 ∣ q+1 ∧ q^2 ≤ 8 * 4140^3 :=
  absurd hp (by norm_num)
private theorem exists_4141 (hp : Nat.Prime 4141) : ∃ q : ℕ, q.Prime ∧ 4141 ∣ q+1 ∧ q^2 ≤ 8 * 4141^3 :=
  absurd hp (by norm_num)
private theorem exists_4142 (hp : Nat.Prime 4142) : ∃ q : ℕ, q.Prime ∧ 4142 ∣ q+1 ∧ q^2 ≤ 8 * 4142^3 :=
  absurd hp (by norm_num)
private theorem exists_4143 (hp : Nat.Prime 4143) : ∃ q : ℕ, q.Prime ∧ 4143 ∣ q+1 ∧ q^2 ≤ 8 * 4143^3 :=
  absurd hp (by norm_num)
private theorem exists_4144 (hp : Nat.Prime 4144) : ∃ q : ℕ, q.Prime ∧ 4144 ∣ q+1 ∧ q^2 ≤ 8 * 4144^3 :=
  absurd hp (by norm_num)
private theorem exists_4145 (hp : Nat.Prime 4145) : ∃ q : ℕ, q.Prime ∧ 4145 ∣ q+1 ∧ q^2 ≤ 8 * 4145^3 :=
  absurd hp (by norm_num)
private theorem exists_4146 (hp : Nat.Prime 4146) : ∃ q : ℕ, q.Prime ∧ 4146 ∣ q+1 ∧ q^2 ≤ 8 * 4146^3 :=
  absurd hp (by norm_num)
private theorem exists_4147 (hp : Nat.Prime 4147) : ∃ q : ℕ, q.Prime ∧ 4147 ∣ q+1 ∧ q^2 ≤ 8 * 4147^3 :=
  absurd hp (by norm_num)
private theorem exists_4148 (hp : Nat.Prime 4148) : ∃ q : ℕ, q.Prime ∧ 4148 ∣ q+1 ∧ q^2 ≤ 8 * 4148^3 :=
  absurd hp (by norm_num)
private theorem exists_4149 (hp : Nat.Prime 4149) : ∃ q : ℕ, q.Prime ∧ 4149 ∣ q+1 ∧ q^2 ≤ 8 * 4149^3 :=
  absurd hp (by norm_num)
private theorem exists_4150 (hp : Nat.Prime 4150) : ∃ q : ℕ, q.Prime ∧ 4150 ∣ q+1 ∧ q^2 ≤ 8 * 4150^3 :=
  absurd hp (by norm_num)
private theorem exists_4151 (hp : Nat.Prime 4151) : ∃ q : ℕ, q.Prime ∧ 4151 ∣ q+1 ∧ q^2 ≤ 8 * 4151^3 :=
  absurd hp (by norm_num)
private theorem exists_4152 (hp : Nat.Prime 4152) : ∃ q : ℕ, q.Prime ∧ 4152 ∣ q+1 ∧ q^2 ≤ 8 * 4152^3 :=
  absurd hp (by norm_num)
private theorem exists_4153 (hp : Nat.Prime 4153) : ∃ q : ℕ, q.Prime ∧ 4153 ∣ q+1 ∧ q^2 ≤ 8 * 4153^3 :=
  ⟨24917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 (hp : Nat.Prime 4154) : ∃ q : ℕ, q.Prime ∧ 4154 ∣ q+1 ∧ q^2 ≤ 8 * 4154^3 :=
  absurd hp (by norm_num)
private theorem exists_4155 (hp : Nat.Prime 4155) : ∃ q : ℕ, q.Prime ∧ 4155 ∣ q+1 ∧ q^2 ≤ 8 * 4155^3 :=
  absurd hp (by norm_num)
private theorem exists_4156 (hp : Nat.Prime 4156) : ∃ q : ℕ, q.Prime ∧ 4156 ∣ q+1 ∧ q^2 ≤ 8 * 4156^3 :=
  absurd hp (by norm_num)
private theorem exists_4157 (hp : Nat.Prime 4157) : ∃ q : ℕ, q.Prime ∧ 4157 ∣ q+1 ∧ q^2 ≤ 8 * 4157^3 :=
  ⟨91453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 (hp : Nat.Prime 4158) : ∃ q : ℕ, q.Prime ∧ 4158 ∣ q+1 ∧ q^2 ≤ 8 * 4158^3 :=
  absurd hp (by norm_num)
private theorem exists_4159 (hp : Nat.Prime 4159) : ∃ q : ℕ, q.Prime ∧ 4159 ∣ q+1 ∧ q^2 ≤ 8 * 4159^3 :=
  ⟨8317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 (hp : Nat.Prime 4160) : ∃ q : ℕ, q.Prime ∧ 4160 ∣ q+1 ∧ q^2 ≤ 8 * 4160^3 :=
  absurd hp (by norm_num)
private theorem exists_4161 (hp : Nat.Prime 4161) : ∃ q : ℕ, q.Prime ∧ 4161 ∣ q+1 ∧ q^2 ≤ 8 * 4161^3 :=
  absurd hp (by norm_num)
private theorem exists_4162 (hp : Nat.Prime 4162) : ∃ q : ℕ, q.Prime ∧ 4162 ∣ q+1 ∧ q^2 ≤ 8 * 4162^3 :=
  absurd hp (by norm_num)
private theorem exists_4163 (hp : Nat.Prime 4163) : ∃ q : ℕ, q.Prime ∧ 4163 ∣ q+1 ∧ q^2 ≤ 8 * 4163^3 :=
  absurd hp (by norm_num)
private theorem exists_4164 (hp : Nat.Prime 4164) : ∃ q : ℕ, q.Prime ∧ 4164 ∣ q+1 ∧ q^2 ≤ 8 * 4164^3 :=
  absurd hp (by norm_num)
private theorem exists_4165 (hp : Nat.Prime 4165) : ∃ q : ℕ, q.Prime ∧ 4165 ∣ q+1 ∧ q^2 ≤ 8 * 4165^3 :=
  absurd hp (by norm_num)
private theorem exists_4166 (hp : Nat.Prime 4166) : ∃ q : ℕ, q.Prime ∧ 4166 ∣ q+1 ∧ q^2 ≤ 8 * 4166^3 :=
  absurd hp (by norm_num)
private theorem exists_4167 (hp : Nat.Prime 4167) : ∃ q : ℕ, q.Prime ∧ 4167 ∣ q+1 ∧ q^2 ≤ 8 * 4167^3 :=
  absurd hp (by norm_num)
private theorem exists_4168 (hp : Nat.Prime 4168) : ∃ q : ℕ, q.Prime ∧ 4168 ∣ q+1 ∧ q^2 ≤ 8 * 4168^3 :=
  absurd hp (by norm_num)
private theorem exists_4169 (hp : Nat.Prime 4169) : ∃ q : ℕ, q.Prime ∧ 4169 ∣ q+1 ∧ q^2 ≤ 8 * 4169^3 :=
  absurd hp (by norm_num)
private theorem exists_4170 (hp : Nat.Prime 4170) : ∃ q : ℕ, q.Prime ∧ 4170 ∣ q+1 ∧ q^2 ≤ 8 * 4170^3 :=
  absurd hp (by norm_num)
private theorem exists_4171 (hp : Nat.Prime 4171) : ∃ q : ℕ, q.Prime ∧ 4171 ∣ q+1 ∧ q^2 ≤ 8 * 4171^3 :=
  absurd hp (by norm_num)
private theorem exists_4172 (hp : Nat.Prime 4172) : ∃ q : ℕ, q.Prime ∧ 4172 ∣ q+1 ∧ q^2 ≤ 8 * 4172^3 :=
  absurd hp (by norm_num)
private theorem exists_4173 (hp : Nat.Prime 4173) : ∃ q : ℕ, q.Prime ∧ 4173 ∣ q+1 ∧ q^2 ≤ 8 * 4173^3 :=
  absurd hp (by norm_num)
private theorem exists_4174 (hp : Nat.Prime 4174) : ∃ q : ℕ, q.Prime ∧ 4174 ∣ q+1 ∧ q^2 ≤ 8 * 4174^3 :=
  absurd hp (by norm_num)
private theorem exists_4175 (hp : Nat.Prime 4175) : ∃ q : ℕ, q.Prime ∧ 4175 ∣ q+1 ∧ q^2 ≤ 8 * 4175^3 :=
  absurd hp (by norm_num)
private theorem exists_4176 (hp : Nat.Prime 4176) : ∃ q : ℕ, q.Prime ∧ 4176 ∣ q+1 ∧ q^2 ≤ 8 * 4176^3 :=
  absurd hp (by norm_num)
private theorem exists_4177 (hp : Nat.Prime 4177) : ∃ q : ℕ, q.Prime ∧ 4177 ∣ q+1 ∧ q^2 ≤ 8 * 4177^3 :=
  ⟨8353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 (hp : Nat.Prime 4178) : ∃ q : ℕ, q.Prime ∧ 4178 ∣ q+1 ∧ q^2 ≤ 8 * 4178^3 :=
  absurd hp (by norm_num)
private theorem exists_4179 (hp : Nat.Prime 4179) : ∃ q : ℕ, q.Prime ∧ 4179 ∣ q+1 ∧ q^2 ≤ 8 * 4179^3 :=
  absurd hp (by norm_num)
private theorem exists_4180 (hp : Nat.Prime 4180) : ∃ q : ℕ, q.Prime ∧ 4180 ∣ q+1 ∧ q^2 ≤ 8 * 4180^3 :=
  absurd hp (by norm_num)
private theorem exists_4181 (hp : Nat.Prime 4181) : ∃ q : ℕ, q.Prime ∧ 4181 ∣ q+1 ∧ q^2 ≤ 8 * 4181^3 :=
  absurd hp (by norm_num)
private theorem exists_4182 (hp : Nat.Prime 4182) : ∃ q : ℕ, q.Prime ∧ 4182 ∣ q+1 ∧ q^2 ≤ 8 * 4182^3 :=
  absurd hp (by norm_num)
private theorem exists_4183 (hp : Nat.Prime 4183) : ∃ q : ℕ, q.Prime ∧ 4183 ∣ q+1 ∧ q^2 ≤ 8 * 4183^3 :=
  absurd hp (by norm_num)
private theorem exists_4184 (hp : Nat.Prime 4184) : ∃ q : ℕ, q.Prime ∧ 4184 ∣ q+1 ∧ q^2 ≤ 8 * 4184^3 :=
  absurd hp (by norm_num)
private theorem exists_4185 (hp : Nat.Prime 4185) : ∃ q : ℕ, q.Prime ∧ 4185 ∣ q+1 ∧ q^2 ≤ 8 * 4185^3 :=
  absurd hp (by norm_num)
private theorem exists_4186 (hp : Nat.Prime 4186) : ∃ q : ℕ, q.Prime ∧ 4186 ∣ q+1 ∧ q^2 ≤ 8 * 4186^3 :=
  absurd hp (by norm_num)
private theorem exists_4187 (hp : Nat.Prime 4187) : ∃ q : ℕ, q.Prime ∧ 4187 ∣ q+1 ∧ q^2 ≤ 8 * 4187^3 :=
  absurd hp (by norm_num)
private theorem exists_4188 (hp : Nat.Prime 4188) : ∃ q : ℕ, q.Prime ∧ 4188 ∣ q+1 ∧ q^2 ≤ 8 * 4188^3 :=
  absurd hp (by norm_num)
private theorem exists_4189 (hp : Nat.Prime 4189) : ∃ q : ℕ, q.Prime ∧ 4189 ∣ q+1 ∧ q^2 ≤ 8 * 4189^3 :=
  absurd hp (by norm_num)
private theorem exists_4190 (hp : Nat.Prime 4190) : ∃ q : ℕ, q.Prime ∧ 4190 ∣ q+1 ∧ q^2 ≤ 8 * 4190^3 :=
  absurd hp (by norm_num)
private theorem exists_4191 (hp : Nat.Prime 4191) : ∃ q : ℕ, q.Prime ∧ 4191 ∣ q+1 ∧ q^2 ≤ 8 * 4191^3 :=
  absurd hp (by norm_num)
private theorem exists_4192 (hp : Nat.Prime 4192) : ∃ q : ℕ, q.Prime ∧ 4192 ∣ q+1 ∧ q^2 ≤ 8 * 4192^3 :=
  absurd hp (by norm_num)
private theorem exists_4193 (hp : Nat.Prime 4193) : ∃ q : ℕ, q.Prime ∧ 4193 ∣ q+1 ∧ q^2 ≤ 8 * 4193^3 :=
  absurd hp (by norm_num)
private theorem exists_4194 (hp : Nat.Prime 4194) : ∃ q : ℕ, q.Prime ∧ 4194 ∣ q+1 ∧ q^2 ≤ 8 * 4194^3 :=
  absurd hp (by norm_num)
private theorem exists_4195 (hp : Nat.Prime 4195) : ∃ q : ℕ, q.Prime ∧ 4195 ∣ q+1 ∧ q^2 ≤ 8 * 4195^3 :=
  absurd hp (by norm_num)
private theorem exists_4196 (hp : Nat.Prime 4196) : ∃ q : ℕ, q.Prime ∧ 4196 ∣ q+1 ∧ q^2 ≤ 8 * 4196^3 :=
  absurd hp (by norm_num)
private theorem exists_4197 (hp : Nat.Prime 4197) : ∃ q : ℕ, q.Prime ∧ 4197 ∣ q+1 ∧ q^2 ≤ 8 * 4197^3 :=
  absurd hp (by norm_num)
private theorem exists_4198 (hp : Nat.Prime 4198) : ∃ q : ℕ, q.Prime ∧ 4198 ∣ q+1 ∧ q^2 ≤ 8 * 4198^3 :=
  absurd hp (by norm_num)
private theorem exists_4199 (hp : Nat.Prime 4199) : ∃ q : ℕ, q.Prime ∧ 4199 ∣ q+1 ∧ q^2 ≤ 8 * 4199^3 :=
  absurd hp (by norm_num)
private theorem exists_4200 (hp : Nat.Prime 4200) : ∃ q : ℕ, q.Prime ∧ 4200 ∣ q+1 ∧ q^2 ≤ 8 * 4200^3 :=
  absurd hp (by norm_num)
private theorem exists_4201 (hp : Nat.Prime 4201) : ∃ q : ℕ, q.Prime ∧ 4201 ∣ q+1 ∧ q^2 ≤ 8 * 4201^3 :=
  ⟨50411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4202 (hp : Nat.Prime 4202) : ∃ q : ℕ, q.Prime ∧ 4202 ∣ q+1 ∧ q^2 ≤ 8 * 4202^3 :=
  absurd hp (by norm_num)
private theorem exists_4203 (hp : Nat.Prime 4203) : ∃ q : ℕ, q.Prime ∧ 4203 ∣ q+1 ∧ q^2 ≤ 8 * 4203^3 :=
  absurd hp (by norm_num)
private theorem exists_4204 (hp : Nat.Prime 4204) : ∃ q : ℕ, q.Prime ∧ 4204 ∣ q+1 ∧ q^2 ≤ 8 * 4204^3 :=
  absurd hp (by norm_num)
private theorem exists_4205 (hp : Nat.Prime 4205) : ∃ q : ℕ, q.Prime ∧ 4205 ∣ q+1 ∧ q^2 ≤ 8 * 4205^3 :=
  absurd hp (by norm_num)
private theorem exists_4206 (hp : Nat.Prime 4206) : ∃ q : ℕ, q.Prime ∧ 4206 ∣ q+1 ∧ q^2 ≤ 8 * 4206^3 :=
  absurd hp (by norm_num)
private theorem exists_4207 (hp : Nat.Prime 4207) : ∃ q : ℕ, q.Prime ∧ 4207 ∣ q+1 ∧ q^2 ≤ 8 * 4207^3 :=
  absurd hp (by norm_num)
private theorem exists_4208 (hp : Nat.Prime 4208) : ∃ q : ℕ, q.Prime ∧ 4208 ∣ q+1 ∧ q^2 ≤ 8 * 4208^3 :=
  absurd hp (by norm_num)
private theorem exists_4209 (hp : Nat.Prime 4209) : ∃ q : ℕ, q.Prime ∧ 4209 ∣ q+1 ∧ q^2 ≤ 8 * 4209^3 :=
  absurd hp (by norm_num)
private theorem exists_4210 (hp : Nat.Prime 4210) : ∃ q : ℕ, q.Prime ∧ 4210 ∣ q+1 ∧ q^2 ≤ 8 * 4210^3 :=
  absurd hp (by norm_num)
private theorem exists_4211 (hp : Nat.Prime 4211) : ∃ q : ℕ, q.Prime ∧ 4211 ∣ q+1 ∧ q^2 ≤ 8 * 4211^3 :=
  ⟨16843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4212 (hp : Nat.Prime 4212) : ∃ q : ℕ, q.Prime ∧ 4212 ∣ q+1 ∧ q^2 ≤ 8 * 4212^3 :=
  absurd hp (by norm_num)
private theorem exists_4213 (hp : Nat.Prime 4213) : ∃ q : ℕ, q.Prime ∧ 4213 ∣ q+1 ∧ q^2 ≤ 8 * 4213^3 :=
  absurd hp (by norm_num)
private theorem exists_4214 (hp : Nat.Prime 4214) : ∃ q : ℕ, q.Prime ∧ 4214 ∣ q+1 ∧ q^2 ≤ 8 * 4214^3 :=
  absurd hp (by norm_num)
private theorem exists_4215 (hp : Nat.Prime 4215) : ∃ q : ℕ, q.Prime ∧ 4215 ∣ q+1 ∧ q^2 ≤ 8 * 4215^3 :=
  absurd hp (by norm_num)
private theorem exists_4216 (hp : Nat.Prime 4216) : ∃ q : ℕ, q.Prime ∧ 4216 ∣ q+1 ∧ q^2 ≤ 8 * 4216^3 :=
  absurd hp (by norm_num)
private theorem exists_4217 (hp : Nat.Prime 4217) : ∃ q : ℕ, q.Prime ∧ 4217 ∣ q+1 ∧ q^2 ≤ 8 * 4217^3 :=
  ⟨25301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4218 (hp : Nat.Prime 4218) : ∃ q : ℕ, q.Prime ∧ 4218 ∣ q+1 ∧ q^2 ≤ 8 * 4218^3 :=
  absurd hp (by norm_num)
private theorem exists_4219 (hp : Nat.Prime 4219) : ∃ q : ℕ, q.Prime ∧ 4219 ∣ q+1 ∧ q^2 ≤ 8 * 4219^3 :=
  ⟨33751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4220 (hp : Nat.Prime 4220) : ∃ q : ℕ, q.Prime ∧ 4220 ∣ q+1 ∧ q^2 ≤ 8 * 4220^3 :=
  absurd hp (by norm_num)
private theorem exists_4221 (hp : Nat.Prime 4221) : ∃ q : ℕ, q.Prime ∧ 4221 ∣ q+1 ∧ q^2 ≤ 8 * 4221^3 :=
  absurd hp (by norm_num)
private theorem exists_4222 (hp : Nat.Prime 4222) : ∃ q : ℕ, q.Prime ∧ 4222 ∣ q+1 ∧ q^2 ≤ 8 * 4222^3 :=
  absurd hp (by norm_num)
private theorem exists_4223 (hp : Nat.Prime 4223) : ∃ q : ℕ, q.Prime ∧ 4223 ∣ q+1 ∧ q^2 ≤ 8 * 4223^3 :=
  absurd hp (by norm_num)
private theorem exists_4224 (hp : Nat.Prime 4224) : ∃ q : ℕ, q.Prime ∧ 4224 ∣ q+1 ∧ q^2 ≤ 8 * 4224^3 :=
  absurd hp (by norm_num)
private theorem exists_4225 (hp : Nat.Prime 4225) : ∃ q : ℕ, q.Prime ∧ 4225 ∣ q+1 ∧ q^2 ≤ 8 * 4225^3 :=
  absurd hp (by norm_num)
private theorem exists_4226 (hp : Nat.Prime 4226) : ∃ q : ℕ, q.Prime ∧ 4226 ∣ q+1 ∧ q^2 ≤ 8 * 4226^3 :=
  absurd hp (by norm_num)
private theorem exists_4227 (hp : Nat.Prime 4227) : ∃ q : ℕ, q.Prime ∧ 4227 ∣ q+1 ∧ q^2 ≤ 8 * 4227^3 :=
  absurd hp (by norm_num)
private theorem exists_4228 (hp : Nat.Prime 4228) : ∃ q : ℕ, q.Prime ∧ 4228 ∣ q+1 ∧ q^2 ≤ 8 * 4228^3 :=
  absurd hp (by norm_num)
private theorem exists_4229 (hp : Nat.Prime 4229) : ∃ q : ℕ, q.Prime ∧ 4229 ∣ q+1 ∧ q^2 ≤ 8 * 4229^3 :=
  ⟨25373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4230 (hp : Nat.Prime 4230) : ∃ q : ℕ, q.Prime ∧ 4230 ∣ q+1 ∧ q^2 ≤ 8 * 4230^3 :=
  absurd hp (by norm_num)
private theorem exists_4231 (hp : Nat.Prime 4231) : ∃ q : ℕ, q.Prime ∧ 4231 ∣ q+1 ∧ q^2 ≤ 8 * 4231^3 :=
  ⟨8461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4232 (hp : Nat.Prime 4232) : ∃ q : ℕ, q.Prime ∧ 4232 ∣ q+1 ∧ q^2 ≤ 8 * 4232^3 :=
  absurd hp (by norm_num)
private theorem exists_4233 (hp : Nat.Prime 4233) : ∃ q : ℕ, q.Prime ∧ 4233 ∣ q+1 ∧ q^2 ≤ 8 * 4233^3 :=
  absurd hp (by norm_num)
private theorem exists_4234 (hp : Nat.Prime 4234) : ∃ q : ℕ, q.Prime ∧ 4234 ∣ q+1 ∧ q^2 ≤ 8 * 4234^3 :=
  absurd hp (by norm_num)
private theorem exists_4235 (hp : Nat.Prime 4235) : ∃ q : ℕ, q.Prime ∧ 4235 ∣ q+1 ∧ q^2 ≤ 8 * 4235^3 :=
  absurd hp (by norm_num)
private theorem exists_4236 (hp : Nat.Prime 4236) : ∃ q : ℕ, q.Prime ∧ 4236 ∣ q+1 ∧ q^2 ≤ 8 * 4236^3 :=
  absurd hp (by norm_num)
private theorem exists_4237 (hp : Nat.Prime 4237) : ∃ q : ℕ, q.Prime ∧ 4237 ∣ q+1 ∧ q^2 ≤ 8 * 4237^3 :=
  absurd hp (by norm_num)
private theorem exists_4238 (hp : Nat.Prime 4238) : ∃ q : ℕ, q.Prime ∧ 4238 ∣ q+1 ∧ q^2 ≤ 8 * 4238^3 :=
  absurd hp (by norm_num)
private theorem exists_4239 (hp : Nat.Prime 4239) : ∃ q : ℕ, q.Prime ∧ 4239 ∣ q+1 ∧ q^2 ≤ 8 * 4239^3 :=
  absurd hp (by norm_num)
private theorem exists_4240 (hp : Nat.Prime 4240) : ∃ q : ℕ, q.Prime ∧ 4240 ∣ q+1 ∧ q^2 ≤ 8 * 4240^3 :=
  absurd hp (by norm_num)
private theorem exists_4241 (hp : Nat.Prime 4241) : ∃ q : ℕ, q.Prime ∧ 4241 ∣ q+1 ∧ q^2 ≤ 8 * 4241^3 :=
  ⟨16963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4242 (hp : Nat.Prime 4242) : ∃ q : ℕ, q.Prime ∧ 4242 ∣ q+1 ∧ q^2 ≤ 8 * 4242^3 :=
  absurd hp (by norm_num)
private theorem exists_4243 (hp : Nat.Prime 4243) : ∃ q : ℕ, q.Prime ∧ 4243 ∣ q+1 ∧ q^2 ≤ 8 * 4243^3 :=
  ⟨25457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4244 (hp : Nat.Prime 4244) : ∃ q : ℕ, q.Prime ∧ 4244 ∣ q+1 ∧ q^2 ≤ 8 * 4244^3 :=
  absurd hp (by norm_num)
private theorem exists_4245 (hp : Nat.Prime 4245) : ∃ q : ℕ, q.Prime ∧ 4245 ∣ q+1 ∧ q^2 ≤ 8 * 4245^3 :=
  absurd hp (by norm_num)
private theorem exists_block_4096_4115 (t : ℕ) (hlo : 4096 ≤ t) (hhi : t ≤ 4115) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4096 hp
  · exact exists_4097 hp
  · exact exists_4098 hp
  · exact exists_4099 hp
  · exact exists_4100 hp
  · exact exists_4101 hp
  · exact exists_4102 hp
  · exact exists_4103 hp
  · exact exists_4104 hp
  · exact exists_4105 hp
  · exact exists_4106 hp
  · exact exists_4107 hp
  · exact exists_4108 hp
  · exact exists_4109 hp
  · exact exists_4110 hp
  · exact exists_4111 hp
  · exact exists_4112 hp
  · exact exists_4113 hp
  · exact exists_4114 hp
  · exact exists_4115 hp
private theorem exists_block_4116_4135 (t : ℕ) (hlo : 4116 ≤ t) (hhi : t ≤ 4135) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4116 hp
  · exact exists_4117 hp
  · exact exists_4118 hp
  · exact exists_4119 hp
  · exact exists_4120 hp
  · exact exists_4121 hp
  · exact exists_4122 hp
  · exact exists_4123 hp
  · exact exists_4124 hp
  · exact exists_4125 hp
  · exact exists_4126 hp
  · exact exists_4127 hp
  · exact exists_4128 hp
  · exact exists_4129 hp
  · exact exists_4130 hp
  · exact exists_4131 hp
  · exact exists_4132 hp
  · exact exists_4133 hp
  · exact exists_4134 hp
  · exact exists_4135 hp
private theorem exists_block_4136_4155 (t : ℕ) (hlo : 4136 ≤ t) (hhi : t ≤ 4155) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4136 hp
  · exact exists_4137 hp
  · exact exists_4138 hp
  · exact exists_4139 hp
  · exact exists_4140 hp
  · exact exists_4141 hp
  · exact exists_4142 hp
  · exact exists_4143 hp
  · exact exists_4144 hp
  · exact exists_4145 hp
  · exact exists_4146 hp
  · exact exists_4147 hp
  · exact exists_4148 hp
  · exact exists_4149 hp
  · exact exists_4150 hp
  · exact exists_4151 hp
  · exact exists_4152 hp
  · exact exists_4153 hp
  · exact exists_4154 hp
  · exact exists_4155 hp
private theorem exists_block_4156_4175 (t : ℕ) (hlo : 4156 ≤ t) (hhi : t ≤ 4175) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4156 hp
  · exact exists_4157 hp
  · exact exists_4158 hp
  · exact exists_4159 hp
  · exact exists_4160 hp
  · exact exists_4161 hp
  · exact exists_4162 hp
  · exact exists_4163 hp
  · exact exists_4164 hp
  · exact exists_4165 hp
  · exact exists_4166 hp
  · exact exists_4167 hp
  · exact exists_4168 hp
  · exact exists_4169 hp
  · exact exists_4170 hp
  · exact exists_4171 hp
  · exact exists_4172 hp
  · exact exists_4173 hp
  · exact exists_4174 hp
  · exact exists_4175 hp
private theorem exists_block_4176_4195 (t : ℕ) (hlo : 4176 ≤ t) (hhi : t ≤ 4195) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4176 hp
  · exact exists_4177 hp
  · exact exists_4178 hp
  · exact exists_4179 hp
  · exact exists_4180 hp
  · exact exists_4181 hp
  · exact exists_4182 hp
  · exact exists_4183 hp
  · exact exists_4184 hp
  · exact exists_4185 hp
  · exact exists_4186 hp
  · exact exists_4187 hp
  · exact exists_4188 hp
  · exact exists_4189 hp
  · exact exists_4190 hp
  · exact exists_4191 hp
  · exact exists_4192 hp
  · exact exists_4193 hp
  · exact exists_4194 hp
  · exact exists_4195 hp
private theorem exists_block_4196_4215 (t : ℕ) (hlo : 4196 ≤ t) (hhi : t ≤ 4215) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4196 hp
  · exact exists_4197 hp
  · exact exists_4198 hp
  · exact exists_4199 hp
  · exact exists_4200 hp
  · exact exists_4201 hp
  · exact exists_4202 hp
  · exact exists_4203 hp
  · exact exists_4204 hp
  · exact exists_4205 hp
  · exact exists_4206 hp
  · exact exists_4207 hp
  · exact exists_4208 hp
  · exact exists_4209 hp
  · exact exists_4210 hp
  · exact exists_4211 hp
  · exact exists_4212 hp
  · exact exists_4213 hp
  · exact exists_4214 hp
  · exact exists_4215 hp
private theorem exists_block_4216_4235 (t : ℕ) (hlo : 4216 ≤ t) (hhi : t ≤ 4235) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4216 hp
  · exact exists_4217 hp
  · exact exists_4218 hp
  · exact exists_4219 hp
  · exact exists_4220 hp
  · exact exists_4221 hp
  · exact exists_4222 hp
  · exact exists_4223 hp
  · exact exists_4224 hp
  · exact exists_4225 hp
  · exact exists_4226 hp
  · exact exists_4227 hp
  · exact exists_4228 hp
  · exact exists_4229 hp
  · exact exists_4230 hp
  · exact exists_4231 hp
  · exact exists_4232 hp
  · exact exists_4233 hp
  · exact exists_4234 hp
  · exact exists_4235 hp
private theorem exists_block_4236_4245 (t : ℕ) (hlo : 4236 ≤ t) (hhi : t ≤ 4245) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  interval_cases t
  · exact exists_4236 hp
  · exact exists_4237 hp
  · exact exists_4238 hp
  · exact exists_4239 hp
  · exact exists_4240 hp
  · exact exists_4241 hp
  · exact exists_4242 hp
  · exact exists_4243 hp
  · exact exists_4244 hp
  · exact exists_4245 hp

private theorem exists_of_range (t : ℕ) (hn : 4095 < t) (hN : t ≤ 4245) (hp : t.Prime) :
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3 := by
  rcases Nat.lt_or_ge t 4116 with h4116 | h4116
  · exact exists_block_4096_4115 t (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4116) hp
  rcases Nat.lt_or_ge t 4136 with h4136 | h4136
  · exact exists_block_4116_4135 t h4116 (Nat.lt_succ_iff.mp h4136) hp
  rcases Nat.lt_or_ge t 4156 with h4156 | h4156
  · exact exists_block_4136_4155 t h4136 (Nat.lt_succ_iff.mp h4156) hp
  rcases Nat.lt_or_ge t 4176 with h4176 | h4176
  · exact exists_block_4156_4175 t h4156 (Nat.lt_succ_iff.mp h4176) hp
  rcases Nat.lt_or_ge t 4196 with h4196 | h4196
  · exact exists_block_4176_4195 t h4176 (Nat.lt_succ_iff.mp h4196) hp
  rcases Nat.lt_or_ge t 4216 with h4216 | h4216
  · exact exists_block_4196_4215 t h4196 (Nat.lt_succ_iff.mp h4216) hp
  rcases Nat.lt_or_ge t 4236 with h4236 | h4236
  · exact exists_block_4216_4235 t h4216 (Nat.lt_succ_iff.mp h4236) hp
  exact exists_block_4236_4245 t h4236 hN hp

def H1 : Prop :=
  ∀ t : ℕ, 4096 ≤ t → t ≤ 4245 → t.Prime → ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3

def H2 : Prop :=
  ∀ t : ℕ, 4245 < t → t.Prime → ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3

theorem H1_holds : H1 := by
  intro t hn hN hp
  exact exists_of_range t hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a120292_R1_H1_R1.H1 := by
  intro h1 h2 t hp hl
  rcases Nat.lt_or_ge 4245 t with h | h
  · exact h2 t h hp
  · exact h1 t hl h hp

end OMA.R_oeis_a120292_R1_H1_R1_H1_R1
