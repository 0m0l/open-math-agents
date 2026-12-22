import OMAReductions.R_oeis_a330775_R2_H2_R1
import Mathlib

/-
  Every p with 5150 < p ≤ 5300 satisfies the leftover claim of oeis-a330775.R2.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (5000 < p ≤ 5150).
  The leftover is every p > 5300.
-/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1

private theorem exists_5151 (hp : Nat.Prime 5151) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5151 ∧ Nat.Prime (m * 5151 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5152 (hp : Nat.Prime 5152) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5152 ∧ Nat.Prime (m * 5152 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5153 (hp : Nat.Prime 5153) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5153 ∧ Nat.Prime (m * 5153 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 (hp : Nat.Prime 5154) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5154 ∧ Nat.Prime (m * 5154 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5155 (hp : Nat.Prime 5155) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5155 ∧ Nat.Prime (m * 5155 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5156 (hp : Nat.Prime 5156) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5156 ∧ Nat.Prime (m * 5156 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5157 (hp : Nat.Prime 5157) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5157 ∧ Nat.Prime (m * 5157 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5158 (hp : Nat.Prime 5158) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5158 ∧ Nat.Prime (m * 5158 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5159 (hp : Nat.Prime 5159) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5159 ∧ Nat.Prime (m * 5159 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5160 (hp : Nat.Prime 5160) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5160 ∧ Nat.Prime (m * 5160 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5161 (hp : Nat.Prime 5161) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5161 ∧ Nat.Prime (m * 5161 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5162 (hp : Nat.Prime 5162) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5162 ∧ Nat.Prime (m * 5162 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5163 (hp : Nat.Prime 5163) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5163 ∧ Nat.Prime (m * 5163 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5164 (hp : Nat.Prime 5164) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5164 ∧ Nat.Prime (m * 5164 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5165 (hp : Nat.Prime 5165) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5165 ∧ Nat.Prime (m * 5165 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5166 (hp : Nat.Prime 5166) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5166 ∧ Nat.Prime (m * 5166 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5167 (hp : Nat.Prime 5167) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5167 ∧ Nat.Prime (m * 5167 + 1) :=
  ⟨36, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 (hp : Nat.Prime 5168) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5168 ∧ Nat.Prime (m * 5168 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5169 (hp : Nat.Prime 5169) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5169 ∧ Nat.Prime (m * 5169 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5170 (hp : Nat.Prime 5170) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5170 ∧ Nat.Prime (m * 5170 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5171 (hp : Nat.Prime 5171) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5171 ∧ Nat.Prime (m * 5171 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 (hp : Nat.Prime 5172) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5172 ∧ Nat.Prime (m * 5172 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5173 (hp : Nat.Prime 5173) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5173 ∧ Nat.Prime (m * 5173 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5174 (hp : Nat.Prime 5174) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5174 ∧ Nat.Prime (m * 5174 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5175 (hp : Nat.Prime 5175) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5175 ∧ Nat.Prime (m * 5175 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5176 (hp : Nat.Prime 5176) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5176 ∧ Nat.Prime (m * 5176 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5177 (hp : Nat.Prime 5177) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5177 ∧ Nat.Prime (m * 5177 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5178 (hp : Nat.Prime 5178) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5178 ∧ Nat.Prime (m * 5178 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5179 (hp : Nat.Prime 5179) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5179 ∧ Nat.Prime (m * 5179 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 (hp : Nat.Prime 5180) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5180 ∧ Nat.Prime (m * 5180 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5181 (hp : Nat.Prime 5181) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5181 ∧ Nat.Prime (m * 5181 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5182 (hp : Nat.Prime 5182) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5182 ∧ Nat.Prime (m * 5182 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5183 (hp : Nat.Prime 5183) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5183 ∧ Nat.Prime (m * 5183 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5184 (hp : Nat.Prime 5184) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5184 ∧ Nat.Prime (m * 5184 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5185 (hp : Nat.Prime 5185) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5185 ∧ Nat.Prime (m * 5185 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5186 (hp : Nat.Prime 5186) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5186 ∧ Nat.Prime (m * 5186 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5187 (hp : Nat.Prime 5187) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5187 ∧ Nat.Prime (m * 5187 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5188 (hp : Nat.Prime 5188) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5188 ∧ Nat.Prime (m * 5188 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5189 (hp : Nat.Prime 5189) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5189 ∧ Nat.Prime (m * 5189 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 (hp : Nat.Prime 5190) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5190 ∧ Nat.Prime (m * 5190 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5191 (hp : Nat.Prime 5191) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5191 ∧ Nat.Prime (m * 5191 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5192 (hp : Nat.Prime 5192) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5192 ∧ Nat.Prime (m * 5192 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5193 (hp : Nat.Prime 5193) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5193 ∧ Nat.Prime (m * 5193 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5194 (hp : Nat.Prime 5194) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5194 ∧ Nat.Prime (m * 5194 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5195 (hp : Nat.Prime 5195) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5195 ∧ Nat.Prime (m * 5195 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5196 (hp : Nat.Prime 5196) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5196 ∧ Nat.Prime (m * 5196 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5197 (hp : Nat.Prime 5197) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5197 ∧ Nat.Prime (m * 5197 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 (hp : Nat.Prime 5198) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5198 ∧ Nat.Prime (m * 5198 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5199 (hp : Nat.Prime 5199) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5199 ∧ Nat.Prime (m * 5199 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5200 (hp : Nat.Prime 5200) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5200 ∧ Nat.Prime (m * 5200 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5201 (hp : Nat.Prime 5201) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5201 ∧ Nat.Prime (m * 5201 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5202 (hp : Nat.Prime 5202) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5202 ∧ Nat.Prime (m * 5202 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5203 (hp : Nat.Prime 5203) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5203 ∧ Nat.Prime (m * 5203 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5204 (hp : Nat.Prime 5204) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5204 ∧ Nat.Prime (m * 5204 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5205 (hp : Nat.Prime 5205) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5205 ∧ Nat.Prime (m * 5205 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5206 (hp : Nat.Prime 5206) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5206 ∧ Nat.Prime (m * 5206 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5207 (hp : Nat.Prime 5207) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5207 ∧ Nat.Prime (m * 5207 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5208 (hp : Nat.Prime 5208) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5208 ∧ Nat.Prime (m * 5208 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5209 (hp : Nat.Prime 5209) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5209 ∧ Nat.Prime (m * 5209 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5210 (hp : Nat.Prime 5210) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5210 ∧ Nat.Prime (m * 5210 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5211 (hp : Nat.Prime 5211) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5211 ∧ Nat.Prime (m * 5211 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5212 (hp : Nat.Prime 5212) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5212 ∧ Nat.Prime (m * 5212 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5213 (hp : Nat.Prime 5213) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5213 ∧ Nat.Prime (m * 5213 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5214 (hp : Nat.Prime 5214) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5214 ∧ Nat.Prime (m * 5214 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5215 (hp : Nat.Prime 5215) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5215 ∧ Nat.Prime (m * 5215 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5216 (hp : Nat.Prime 5216) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5216 ∧ Nat.Prime (m * 5216 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5217 (hp : Nat.Prime 5217) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5217 ∧ Nat.Prime (m * 5217 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5218 (hp : Nat.Prime 5218) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5218 ∧ Nat.Prime (m * 5218 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5219 (hp : Nat.Prime 5219) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5219 ∧ Nat.Prime (m * 5219 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5220 (hp : Nat.Prime 5220) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5220 ∧ Nat.Prime (m * 5220 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5221 (hp : Nat.Prime 5221) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5221 ∧ Nat.Prime (m * 5221 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5222 (hp : Nat.Prime 5222) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5222 ∧ Nat.Prime (m * 5222 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5223 (hp : Nat.Prime 5223) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5223 ∧ Nat.Prime (m * 5223 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5224 (hp : Nat.Prime 5224) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5224 ∧ Nat.Prime (m * 5224 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5225 (hp : Nat.Prime 5225) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5225 ∧ Nat.Prime (m * 5225 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5226 (hp : Nat.Prime 5226) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5226 ∧ Nat.Prime (m * 5226 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5227 (hp : Nat.Prime 5227) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5227 ∧ Nat.Prime (m * 5227 + 1) :=
  ⟨76, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5228 (hp : Nat.Prime 5228) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5228 ∧ Nat.Prime (m * 5228 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5229 (hp : Nat.Prime 5229) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5229 ∧ Nat.Prime (m * 5229 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5230 (hp : Nat.Prime 5230) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5230 ∧ Nat.Prime (m * 5230 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5231 (hp : Nat.Prime 5231) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5231 ∧ Nat.Prime (m * 5231 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5232 (hp : Nat.Prime 5232) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5232 ∧ Nat.Prime (m * 5232 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5233 (hp : Nat.Prime 5233) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5233 ∧ Nat.Prime (m * 5233 + 1) :=
  ⟨22, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5234 (hp : Nat.Prime 5234) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5234 ∧ Nat.Prime (m * 5234 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5235 (hp : Nat.Prime 5235) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5235 ∧ Nat.Prime (m * 5235 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5236 (hp : Nat.Prime 5236) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5236 ∧ Nat.Prime (m * 5236 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5237 (hp : Nat.Prime 5237) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5237 ∧ Nat.Prime (m * 5237 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5238 (hp : Nat.Prime 5238) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5238 ∧ Nat.Prime (m * 5238 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5239 (hp : Nat.Prime 5239) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5239 ∧ Nat.Prime (m * 5239 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5240 (hp : Nat.Prime 5240) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5240 ∧ Nat.Prime (m * 5240 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5241 (hp : Nat.Prime 5241) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5241 ∧ Nat.Prime (m * 5241 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5242 (hp : Nat.Prime 5242) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5242 ∧ Nat.Prime (m * 5242 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5243 (hp : Nat.Prime 5243) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5243 ∧ Nat.Prime (m * 5243 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5244 (hp : Nat.Prime 5244) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5244 ∧ Nat.Prime (m * 5244 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5245 (hp : Nat.Prime 5245) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5245 ∧ Nat.Prime (m * 5245 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5246 (hp : Nat.Prime 5246) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5246 ∧ Nat.Prime (m * 5246 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5247 (hp : Nat.Prime 5247) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5247 ∧ Nat.Prime (m * 5247 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5248 (hp : Nat.Prime 5248) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5248 ∧ Nat.Prime (m * 5248 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5249 (hp : Nat.Prime 5249) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5249 ∧ Nat.Prime (m * 5249 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5250 (hp : Nat.Prime 5250) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5250 ∧ Nat.Prime (m * 5250 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5251 (hp : Nat.Prime 5251) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5251 ∧ Nat.Prime (m * 5251 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5252 (hp : Nat.Prime 5252) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5252 ∧ Nat.Prime (m * 5252 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5253 (hp : Nat.Prime 5253) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5253 ∧ Nat.Prime (m * 5253 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5254 (hp : Nat.Prime 5254) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5254 ∧ Nat.Prime (m * 5254 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5255 (hp : Nat.Prime 5255) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5255 ∧ Nat.Prime (m * 5255 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5256 (hp : Nat.Prime 5256) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5256 ∧ Nat.Prime (m * 5256 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5257 (hp : Nat.Prime 5257) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5257 ∧ Nat.Prime (m * 5257 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5258 (hp : Nat.Prime 5258) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5258 ∧ Nat.Prime (m * 5258 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5259 (hp : Nat.Prime 5259) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5259 ∧ Nat.Prime (m * 5259 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5260 (hp : Nat.Prime 5260) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5260 ∧ Nat.Prime (m * 5260 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5261 (hp : Nat.Prime 5261) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5261 ∧ Nat.Prime (m * 5261 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5262 (hp : Nat.Prime 5262) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5262 ∧ Nat.Prime (m * 5262 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5263 (hp : Nat.Prime 5263) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5263 ∧ Nat.Prime (m * 5263 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5264 (hp : Nat.Prime 5264) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5264 ∧ Nat.Prime (m * 5264 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5265 (hp : Nat.Prime 5265) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5265 ∧ Nat.Prime (m * 5265 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5266 (hp : Nat.Prime 5266) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5266 ∧ Nat.Prime (m * 5266 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5267 (hp : Nat.Prime 5267) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5267 ∧ Nat.Prime (m * 5267 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5268 (hp : Nat.Prime 5268) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5268 ∧ Nat.Prime (m * 5268 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5269 (hp : Nat.Prime 5269) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5269 ∧ Nat.Prime (m * 5269 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5270 (hp : Nat.Prime 5270) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5270 ∧ Nat.Prime (m * 5270 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5271 (hp : Nat.Prime 5271) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5271 ∧ Nat.Prime (m * 5271 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5272 (hp : Nat.Prime 5272) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5272 ∧ Nat.Prime (m * 5272 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5273 (hp : Nat.Prime 5273) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5273 ∧ Nat.Prime (m * 5273 + 1) :=
  ⟨12, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5274 (hp : Nat.Prime 5274) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5274 ∧ Nat.Prime (m * 5274 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5275 (hp : Nat.Prime 5275) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5275 ∧ Nat.Prime (m * 5275 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5276 (hp : Nat.Prime 5276) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5276 ∧ Nat.Prime (m * 5276 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5277 (hp : Nat.Prime 5277) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5277 ∧ Nat.Prime (m * 5277 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5278 (hp : Nat.Prime 5278) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5278 ∧ Nat.Prime (m * 5278 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5279 (hp : Nat.Prime 5279) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5279 ∧ Nat.Prime (m * 5279 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5280 (hp : Nat.Prime 5280) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5280 ∧ Nat.Prime (m * 5280 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5281 (hp : Nat.Prime 5281) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5281 ∧ Nat.Prime (m * 5281 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5282 (hp : Nat.Prime 5282) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5282 ∧ Nat.Prime (m * 5282 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5283 (hp : Nat.Prime 5283) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5283 ∧ Nat.Prime (m * 5283 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5284 (hp : Nat.Prime 5284) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5284 ∧ Nat.Prime (m * 5284 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5285 (hp : Nat.Prime 5285) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5285 ∧ Nat.Prime (m * 5285 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5286 (hp : Nat.Prime 5286) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5286 ∧ Nat.Prime (m * 5286 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5287 (hp : Nat.Prime 5287) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5287 ∧ Nat.Prime (m * 5287 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5288 (hp : Nat.Prime 5288) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5288 ∧ Nat.Prime (m * 5288 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5289 (hp : Nat.Prime 5289) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5289 ∧ Nat.Prime (m * 5289 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5290 (hp : Nat.Prime 5290) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5290 ∧ Nat.Prime (m * 5290 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5291 (hp : Nat.Prime 5291) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5291 ∧ Nat.Prime (m * 5291 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5292 (hp : Nat.Prime 5292) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5292 ∧ Nat.Prime (m * 5292 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5293 (hp : Nat.Prime 5293) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5293 ∧ Nat.Prime (m * 5293 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5294 (hp : Nat.Prime 5294) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5294 ∧ Nat.Prime (m * 5294 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5295 (hp : Nat.Prime 5295) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5295 ∧ Nat.Prime (m * 5295 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5296 (hp : Nat.Prime 5296) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5296 ∧ Nat.Prime (m * 5296 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5297 (hp : Nat.Prime 5297) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5297 ∧ Nat.Prime (m * 5297 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5298 (hp : Nat.Prime 5298) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5298 ∧ Nat.Prime (m * 5298 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5299 (hp : Nat.Prime 5299) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5299 ∧ Nat.Prime (m * 5299 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5300 (hp : Nat.Prime 5300) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5300 ∧ Nat.Prime (m * 5300 + 1) :=
  absurd hp (by norm_num)
private theorem exists_block_5151_5170 (p : ℕ) (hlo : 5151 ≤ p) (hhi : p ≤ 5170) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5151 hp
  · exact exists_5152 hp
  · exact exists_5153 hp
  · exact exists_5154 hp
  · exact exists_5155 hp
  · exact exists_5156 hp
  · exact exists_5157 hp
  · exact exists_5158 hp
  · exact exists_5159 hp
  · exact exists_5160 hp
  · exact exists_5161 hp
  · exact exists_5162 hp
  · exact exists_5163 hp
  · exact exists_5164 hp
  · exact exists_5165 hp
  · exact exists_5166 hp
  · exact exists_5167 hp
  · exact exists_5168 hp
  · exact exists_5169 hp
  · exact exists_5170 hp
private theorem exists_block_5171_5190 (p : ℕ) (hlo : 5171 ≤ p) (hhi : p ≤ 5190) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5171 hp
  · exact exists_5172 hp
  · exact exists_5173 hp
  · exact exists_5174 hp
  · exact exists_5175 hp
  · exact exists_5176 hp
  · exact exists_5177 hp
  · exact exists_5178 hp
  · exact exists_5179 hp
  · exact exists_5180 hp
  · exact exists_5181 hp
  · exact exists_5182 hp
  · exact exists_5183 hp
  · exact exists_5184 hp
  · exact exists_5185 hp
  · exact exists_5186 hp
  · exact exists_5187 hp
  · exact exists_5188 hp
  · exact exists_5189 hp
  · exact exists_5190 hp
private theorem exists_block_5191_5210 (p : ℕ) (hlo : 5191 ≤ p) (hhi : p ≤ 5210) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5191 hp
  · exact exists_5192 hp
  · exact exists_5193 hp
  · exact exists_5194 hp
  · exact exists_5195 hp
  · exact exists_5196 hp
  · exact exists_5197 hp
  · exact exists_5198 hp
  · exact exists_5199 hp
  · exact exists_5200 hp
  · exact exists_5201 hp
  · exact exists_5202 hp
  · exact exists_5203 hp
  · exact exists_5204 hp
  · exact exists_5205 hp
  · exact exists_5206 hp
  · exact exists_5207 hp
  · exact exists_5208 hp
  · exact exists_5209 hp
  · exact exists_5210 hp
private theorem exists_block_5211_5230 (p : ℕ) (hlo : 5211 ≤ p) (hhi : p ≤ 5230) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5211 hp
  · exact exists_5212 hp
  · exact exists_5213 hp
  · exact exists_5214 hp
  · exact exists_5215 hp
  · exact exists_5216 hp
  · exact exists_5217 hp
  · exact exists_5218 hp
  · exact exists_5219 hp
  · exact exists_5220 hp
  · exact exists_5221 hp
  · exact exists_5222 hp
  · exact exists_5223 hp
  · exact exists_5224 hp
  · exact exists_5225 hp
  · exact exists_5226 hp
  · exact exists_5227 hp
  · exact exists_5228 hp
  · exact exists_5229 hp
  · exact exists_5230 hp
private theorem exists_block_5231_5250 (p : ℕ) (hlo : 5231 ≤ p) (hhi : p ≤ 5250) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5231 hp
  · exact exists_5232 hp
  · exact exists_5233 hp
  · exact exists_5234 hp
  · exact exists_5235 hp
  · exact exists_5236 hp
  · exact exists_5237 hp
  · exact exists_5238 hp
  · exact exists_5239 hp
  · exact exists_5240 hp
  · exact exists_5241 hp
  · exact exists_5242 hp
  · exact exists_5243 hp
  · exact exists_5244 hp
  · exact exists_5245 hp
  · exact exists_5246 hp
  · exact exists_5247 hp
  · exact exists_5248 hp
  · exact exists_5249 hp
  · exact exists_5250 hp
private theorem exists_block_5251_5270 (p : ℕ) (hlo : 5251 ≤ p) (hhi : p ≤ 5270) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5251 hp
  · exact exists_5252 hp
  · exact exists_5253 hp
  · exact exists_5254 hp
  · exact exists_5255 hp
  · exact exists_5256 hp
  · exact exists_5257 hp
  · exact exists_5258 hp
  · exact exists_5259 hp
  · exact exists_5260 hp
  · exact exists_5261 hp
  · exact exists_5262 hp
  · exact exists_5263 hp
  · exact exists_5264 hp
  · exact exists_5265 hp
  · exact exists_5266 hp
  · exact exists_5267 hp
  · exact exists_5268 hp
  · exact exists_5269 hp
  · exact exists_5270 hp
private theorem exists_block_5271_5290 (p : ℕ) (hlo : 5271 ≤ p) (hhi : p ≤ 5290) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5271 hp
  · exact exists_5272 hp
  · exact exists_5273 hp
  · exact exists_5274 hp
  · exact exists_5275 hp
  · exact exists_5276 hp
  · exact exists_5277 hp
  · exact exists_5278 hp
  · exact exists_5279 hp
  · exact exists_5280 hp
  · exact exists_5281 hp
  · exact exists_5282 hp
  · exact exists_5283 hp
  · exact exists_5284 hp
  · exact exists_5285 hp
  · exact exists_5286 hp
  · exact exists_5287 hp
  · exact exists_5288 hp
  · exact exists_5289 hp
  · exact exists_5290 hp
private theorem exists_block_5291_5300 (p : ℕ) (hlo : 5291 ≤ p) (hhi : p ≤ 5300) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5291 hp
  · exact exists_5292 hp
  · exact exists_5293 hp
  · exact exists_5294 hp
  · exact exists_5295 hp
  · exact exists_5296 hp
  · exact exists_5297 hp
  · exact exists_5298 hp
  · exact exists_5299 hp
  · exact exists_5300 hp

private theorem exists_of_range (p : ℕ) (hn : 5150 < p) (hN : p ≤ 5300) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 5171 with h5171 | h5171
  · exact exists_block_5151_5170 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5171) hp
  rcases Nat.lt_or_ge p 5191 with h5191 | h5191
  · exact exists_block_5171_5190 p h5171 (Nat.lt_succ_iff.mp h5191) hp
  rcases Nat.lt_or_ge p 5211 with h5211 | h5211
  · exact exists_block_5191_5210 p h5191 (Nat.lt_succ_iff.mp h5211) hp
  rcases Nat.lt_or_ge p 5231 with h5231 | h5231
  · exact exists_block_5211_5230 p h5211 (Nat.lt_succ_iff.mp h5231) hp
  rcases Nat.lt_or_ge p 5251 with h5251 | h5251
  · exact exists_block_5231_5250 p h5231 (Nat.lt_succ_iff.mp h5251) hp
  rcases Nat.lt_or_ge p 5271 with h5271 | h5271
  · exact exists_block_5251_5270 p h5251 (Nat.lt_succ_iff.mp h5271) hp
  rcases Nat.lt_or_ge p 5291 with h5291 | h5291
  · exact exists_block_5271_5290 p h5271 (Nat.lt_succ_iff.mp h5291) hp
  exact exists_block_5291_5300 p h5291 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 5150 < p → p ≤ 5300 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop :=
  ∀ p : ℕ, 5300 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1.H2 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 5300 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1
