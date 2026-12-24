import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 4151 ≤ n ≤ 4300 of H2 of oeis-a187757.R1.H2.R1.H2.R1.
  The leftover is the same statement for n > 4300.
-/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4151 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4151 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4152 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4152 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4153 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4154 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4155 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4156 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4156 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4157 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4158 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4159 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4160 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4161 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4162 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4162 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4163 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4164 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4164 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4165 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4166 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4166 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4167 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4168 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4168 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4169 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4170 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4170 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4171 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4172 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4172 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4173 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4174 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4174 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4175 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4176 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4176 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4177 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4178 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4179 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4180 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4180 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4181 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4182 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4182 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4183 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4184 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4184 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4185 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4186 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4186 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4187 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4188 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4188 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4189 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4190 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4190 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4191 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4192 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4192 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4193 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4194 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4194 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4195 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4196 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4196 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4197 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4198 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4198 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4199 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4200 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4200 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4201 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4202 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4202 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4203 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4203 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4204 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4204 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4205 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4205 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4206 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4206 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4207 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4208 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4208 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4209 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4209 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4210 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4210 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4211 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4211 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4212 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4212 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4213 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4214 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4214 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4215 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4215 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4216 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4216 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4217 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4217 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4218 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4218 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4219 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4220 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4220 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4221 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4221 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4222 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4222 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4223 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4223 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4224 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4224 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4225 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4226 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4226 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4227 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4227 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4228 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4228 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4229 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4229 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4230 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4230 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4231 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4232 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4232 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4233 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4233 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4234 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4234 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4235 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4235 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4236 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4236 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4237 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4238 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4238 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4239 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4239 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4240 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4240 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4241 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4241 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4242 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4242 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4243 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4244 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4244 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4245 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4245 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4246 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4246 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4247 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4247 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4248 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4248 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4249 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4250 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4250 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4251 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4251 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4252 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4252 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4253 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4253 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4254 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4254 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4255 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4255 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4256 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4256 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4257 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4257 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4258 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4258 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4259 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4259 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4260 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4260 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4261 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4261 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4262 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4262 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4263 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4263 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4264 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4264 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4265 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4265 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4266 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4266 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4267 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4268 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4268 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4269 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4269 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4270 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4270 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4271 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4271 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4272 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4272 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4273 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4273 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4274 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4274 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4275 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4275 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4276 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4276 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4277 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4277 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4278 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4278 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4279 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4280 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4280 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4281 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4281 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4282 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4282 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4283 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4283 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4284 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4284 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4285 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4285 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4286 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4286 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4287 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4287 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4288 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4288 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4289 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4289 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4290 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4290 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4291 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4291 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4292 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4292 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4293 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4293 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4294 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4294 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4295 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4295 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4296 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4296 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4297 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4298 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4298 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4299 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4299 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4300 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4300 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4151_4170 (n : ℕ) (hlo : 4151 ≤ n) (hhi : n ≤ 4170) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4151
  · exact exists_4152
  · exact exists_4153
  · exact exists_4154
  · exact exists_4155
  · exact exists_4156
  · exact exists_4157
  · exact exists_4158
  · exact exists_4159
  · exact exists_4160
  · exact exists_4161
  · exact exists_4162
  · exact exists_4163
  · exact exists_4164
  · exact exists_4165
  · exact exists_4166
  · exact exists_4167
  · exact exists_4168
  · exact exists_4169
  · exact exists_4170
private theorem exists_block_4171_4190 (n : ℕ) (hlo : 4171 ≤ n) (hhi : n ≤ 4190) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4171
  · exact exists_4172
  · exact exists_4173
  · exact exists_4174
  · exact exists_4175
  · exact exists_4176
  · exact exists_4177
  · exact exists_4178
  · exact exists_4179
  · exact exists_4180
  · exact exists_4181
  · exact exists_4182
  · exact exists_4183
  · exact exists_4184
  · exact exists_4185
  · exact exists_4186
  · exact exists_4187
  · exact exists_4188
  · exact exists_4189
  · exact exists_4190
private theorem exists_block_4191_4210 (n : ℕ) (hlo : 4191 ≤ n) (hhi : n ≤ 4210) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4191
  · exact exists_4192
  · exact exists_4193
  · exact exists_4194
  · exact exists_4195
  · exact exists_4196
  · exact exists_4197
  · exact exists_4198
  · exact exists_4199
  · exact exists_4200
  · exact exists_4201
  · exact exists_4202
  · exact exists_4203
  · exact exists_4204
  · exact exists_4205
  · exact exists_4206
  · exact exists_4207
  · exact exists_4208
  · exact exists_4209
  · exact exists_4210
private theorem exists_block_4211_4230 (n : ℕ) (hlo : 4211 ≤ n) (hhi : n ≤ 4230) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4211
  · exact exists_4212
  · exact exists_4213
  · exact exists_4214
  · exact exists_4215
  · exact exists_4216
  · exact exists_4217
  · exact exists_4218
  · exact exists_4219
  · exact exists_4220
  · exact exists_4221
  · exact exists_4222
  · exact exists_4223
  · exact exists_4224
  · exact exists_4225
  · exact exists_4226
  · exact exists_4227
  · exact exists_4228
  · exact exists_4229
  · exact exists_4230
private theorem exists_block_4231_4250 (n : ℕ) (hlo : 4231 ≤ n) (hhi : n ≤ 4250) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4231
  · exact exists_4232
  · exact exists_4233
  · exact exists_4234
  · exact exists_4235
  · exact exists_4236
  · exact exists_4237
  · exact exists_4238
  · exact exists_4239
  · exact exists_4240
  · exact exists_4241
  · exact exists_4242
  · exact exists_4243
  · exact exists_4244
  · exact exists_4245
  · exact exists_4246
  · exact exists_4247
  · exact exists_4248
  · exact exists_4249
  · exact exists_4250
private theorem exists_block_4251_4270 (n : ℕ) (hlo : 4251 ≤ n) (hhi : n ≤ 4270) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4251
  · exact exists_4252
  · exact exists_4253
  · exact exists_4254
  · exact exists_4255
  · exact exists_4256
  · exact exists_4257
  · exact exists_4258
  · exact exists_4259
  · exact exists_4260
  · exact exists_4261
  · exact exists_4262
  · exact exists_4263
  · exact exists_4264
  · exact exists_4265
  · exact exists_4266
  · exact exists_4267
  · exact exists_4268
  · exact exists_4269
  · exact exists_4270
private theorem exists_block_4271_4290 (n : ℕ) (hlo : 4271 ≤ n) (hhi : n ≤ 4290) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4271
  · exact exists_4272
  · exact exists_4273
  · exact exists_4274
  · exact exists_4275
  · exact exists_4276
  · exact exists_4277
  · exact exists_4278
  · exact exists_4279
  · exact exists_4280
  · exact exists_4281
  · exact exists_4282
  · exact exists_4283
  · exact exists_4284
  · exact exists_4285
  · exact exists_4286
  · exact exists_4287
  · exact exists_4288
  · exact exists_4289
  · exact exists_4290
private theorem exists_block_4291_4300 (n : ℕ) (hlo : 4291 ≤ n) (hhi : n ≤ 4300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4291
  · exact exists_4292
  · exact exists_4293
  · exact exists_4294
  · exact exists_4295
  · exact exists_4296
  · exact exists_4297
  · exact exists_4298
  · exact exists_4299
  · exact exists_4300

private theorem exists_of_range (n : ℕ) (hlo : 4151 ≤ n) (hN : n ≤ 4300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4171 with h4171 | h4171
  · exact exists_block_4151_4170 n hlo (Nat.lt_succ_iff.mp h4171)
  rcases Nat.lt_or_ge n 4191 with h4191 | h4191
  · exact exists_block_4171_4190 n h4171 (Nat.lt_succ_iff.mp h4191)
  rcases Nat.lt_or_ge n 4211 with h4211 | h4211
  · exact exists_block_4191_4210 n h4191 (Nat.lt_succ_iff.mp h4211)
  rcases Nat.lt_or_ge n 4231 with h4231 | h4231
  · exact exists_block_4211_4230 n h4211 (Nat.lt_succ_iff.mp h4231)
  rcases Nat.lt_or_ge n 4251 with h4251 | h4251
  · exact exists_block_4231_4250 n h4231 (Nat.lt_succ_iff.mp h4251)
  rcases Nat.lt_or_ge n 4271 with h4271 | h4271
  · exact exists_block_4251_4270 n h4251 (Nat.lt_succ_iff.mp h4271)
  rcases Nat.lt_or_ge n 4291 with h4291 | h4291
  · exact exists_block_4271_4290 n h4271 (Nat.lt_succ_iff.mp h4291)
  exact exists_block_4291_4300 n h4291 hN

def H1 : Prop :=
  ∀ n : ℕ, 4150 < n → n ≤ 4300 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4300 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n g1 hl
  rcases Nat.lt_or_ge 4300 n with h | h
  · exact h2 n h hl
  · exact h1 n g1 h

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1
