import OMAReductions.R_oeis_a195901_R1
import Mathlib

/-
  Every n with 150 < n ≤ 300 has a residue k coprime to n whose continued-fraction
  partial quotients are at most 5. The leftover is the same claim for every n > 300.
-/

namespace OMA.R_oeis_a195901_R1_H2_R1

open OMA.S_oeis_a195901

private theorem exists_151 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 151 ∧ Nat.Coprime k 151 ∧ (quots 151 k).foldr max 0 ≤ 5 := by
  refine ⟨26, by decide, by decide, by decide, by decide⟩
private theorem exists_152 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 152 ∧ Nat.Coprime k 152 ∧ (quots 152 k).foldr max 0 ≤ 5 := by
  refine ⟨27, by decide, by decide, by decide, by decide⟩
private theorem exists_153 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 153 ∧ Nat.Coprime k 153 ∧ (quots 153 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_154 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 154 ∧ Nat.Coprime k 154 ∧ (quots 154 k).foldr max 0 ≤ 5 := by
  refine ⟨27, by decide, by decide, by decide, by decide⟩
private theorem exists_155 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 155 ∧ Nat.Coprime k 155 ∧ (quots 155 k).foldr max 0 ≤ 5 := by
  refine ⟨32, by decide, by decide, by decide, by decide⟩
private theorem exists_156 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 156 ∧ Nat.Coprime k 156 ∧ (quots 156 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_157 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 157 ∧ Nat.Coprime k 157 ∧ (quots 157 k).foldr max 0 ≤ 5 := by
  refine ⟨27, by decide, by decide, by decide, by decide⟩
private theorem exists_158 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 158 ∧ Nat.Coprime k 158 ∧ (quots 158 k).foldr max 0 ≤ 5 := by
  refine ⟨27, by decide, by decide, by decide, by decide⟩
private theorem exists_159 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 159 ∧ Nat.Coprime k 159 ∧ (quots 159 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_160 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 160 ∧ Nat.Coprime k 160 ∧ (quots 160 k).foldr max 0 ≤ 5 := by
  refine ⟨33, by decide, by decide, by decide, by decide⟩
private theorem exists_161 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 161 ∧ Nat.Coprime k 161 ∧ (quots 161 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_162 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 162 ∧ Nat.Coprime k 162 ∧ (quots 162 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_163 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 163 ∧ Nat.Coprime k 163 ∧ (quots 163 k).foldr max 0 ≤ 5 := by
  refine ⟨28, by decide, by decide, by decide, by decide⟩
private theorem exists_164 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 164 ∧ Nat.Coprime k 164 ∧ (quots 164 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_165 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 165 ∧ Nat.Coprime k 165 ∧ (quots 165 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_166 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 166 ∧ Nat.Coprime k 166 ∧ (quots 166 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_167 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 167 ∧ Nat.Coprime k 167 ∧ (quots 167 k).foldr max 0 ≤ 5 := by
  refine ⟨30, by decide, by decide, by decide, by decide⟩
private theorem exists_168 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 168 ∧ Nat.Coprime k 168 ∧ (quots 168 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_169 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 169 ∧ Nat.Coprime k 169 ∧ (quots 169 k).foldr max 0 ≤ 5 := by
  refine ⟨29, by decide, by decide, by decide, by decide⟩
private theorem exists_170 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 170 ∧ Nat.Coprime k 170 ∧ (quots 170 k).foldr max 0 ≤ 5 := by
  refine ⟨39, by decide, by decide, by decide, by decide⟩
private theorem exists_171 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 171 ∧ Nat.Coprime k 171 ∧ (quots 171 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_172 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 172 ∧ Nat.Coprime k 172 ∧ (quots 172 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_173 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 173 ∧ Nat.Coprime k 173 ∧ (quots 173 k).foldr max 0 ≤ 5 := by
  refine ⟨30, by decide, by decide, by decide, by decide⟩
private theorem exists_174 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 174 ∧ Nat.Coprime k 174 ∧ (quots 174 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_175 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 175 ∧ Nat.Coprime k 175 ∧ (quots 175 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_176 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 176 ∧ Nat.Coprime k 176 ∧ (quots 176 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_177 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 177 ∧ Nat.Coprime k 177 ∧ (quots 177 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_178 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 178 ∧ Nat.Coprime k 178 ∧ (quots 178 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_179 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 179 ∧ Nat.Coprime k 179 ∧ (quots 179 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_180 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 180 ∧ Nat.Coprime k 180 ∧ (quots 180 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_181 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 181 ∧ Nat.Coprime k 181 ∧ (quots 181 k).foldr max 0 ≤ 5 := by
  refine ⟨31, by decide, by decide, by decide, by decide⟩
private theorem exists_182 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 182 ∧ Nat.Coprime k 182 ∧ (quots 182 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_183 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 183 ∧ Nat.Coprime k 183 ∧ (quots 183 k).foldr max 0 ≤ 5 := by
  refine ⟨32, by decide, by decide, by decide, by decide⟩
private theorem exists_184 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 184 ∧ Nat.Coprime k 184 ∧ (quots 184 k).foldr max 0 ≤ 5 := by
  refine ⟨33, by decide, by decide, by decide, by decide⟩
private theorem exists_185 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 185 ∧ Nat.Coprime k 185 ∧ (quots 185 k).foldr max 0 ≤ 5 := by
  refine ⟨32, by decide, by decide, by decide, by decide⟩
private theorem exists_186 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 186 ∧ Nat.Coprime k 186 ∧ (quots 186 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_187 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 187 ∧ Nat.Coprime k 187 ∧ (quots 187 k).foldr max 0 ≤ 5 := by
  refine ⟨32, by decide, by decide, by decide, by decide⟩
private theorem exists_188 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 188 ∧ Nat.Coprime k 188 ∧ (quots 188 k).foldr max 0 ≤ 5 := by
  refine ⟨33, by decide, by decide, by decide, by decide⟩
private theorem exists_189 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 189 ∧ Nat.Coprime k 189 ∧ (quots 189 k).foldr max 0 ≤ 5 := by
  refine ⟨34, by decide, by decide, by decide, by decide⟩
private theorem exists_190 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 190 ∧ Nat.Coprime k 190 ∧ (quots 190 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_191 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 191 ∧ Nat.Coprime k 191 ∧ (quots 191 k).foldr max 0 ≤ 5 := by
  refine ⟨33, by decide, by decide, by decide, by decide⟩
private theorem exists_192 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 192 ∧ Nat.Coprime k 192 ∧ (quots 192 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_193 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 193 ∧ Nat.Coprime k 193 ∧ (quots 193 k).foldr max 0 ≤ 5 := by
  refine ⟨33, by decide, by decide, by decide, by decide⟩
private theorem exists_194 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 194 ∧ Nat.Coprime k 194 ∧ (quots 194 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_195 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 195 ∧ Nat.Coprime k 195 ∧ (quots 195 k).foldr max 0 ≤ 5 := by
  refine ⟨34, by decide, by decide, by decide, by decide⟩
private theorem exists_196 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 196 ∧ Nat.Coprime k 196 ∧ (quots 196 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_197 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 197 ∧ Nat.Coprime k 197 ∧ (quots 197 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_198 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 198 ∧ Nat.Coprime k 198 ∧ (quots 198 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_199 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 199 ∧ Nat.Coprime k 199 ∧ (quots 199 k).foldr max 0 ≤ 5 := by
  refine ⟨34, by decide, by decide, by decide, by decide⟩
private theorem exists_200 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 200 ∧ Nat.Coprime k 200 ∧ (quots 200 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_201 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 201 ∧ Nat.Coprime k 201 ∧ (quots 201 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 202 ∧ Nat.Coprime k 202 ∧ (quots 202 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 203 ∧ Nat.Coprime k 203 ∧ (quots 203 k).foldr max 0 ≤ 5 := by
  refine ⟨36, by decide, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 204 ∧ Nat.Coprime k 204 ∧ (quots 204 k).foldr max 0 ≤ 5 := by
  refine ⟨35, by decide, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 205 ∧ Nat.Coprime k 205 ∧ (quots 205 k).foldr max 0 ≤ 5 := by
  refine ⟨36, by decide, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 206 ∧ Nat.Coprime k 206 ∧ (quots 206 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 207 ∧ Nat.Coprime k 207 ∧ (quots 207 k).foldr max 0 ≤ 5 := by
  refine ⟨38, by decide, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 208 ∧ Nat.Coprime k 208 ∧ (quots 208 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 209 ∧ Nat.Coprime k 209 ∧ (quots 209 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 210 ∧ Nat.Coprime k 210 ∧ (quots 210 k).foldr max 0 ≤ 5 := by
  refine ⟨59, by decide, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 211 ∧ Nat.Coprime k 211 ∧ (quots 211 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 212 ∧ Nat.Coprime k 212 ∧ (quots 212 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 213 ∧ Nat.Coprime k 213 ∧ (quots 213 k).foldr max 0 ≤ 5 := by
  refine ⟨44, by decide, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 214 ∧ Nat.Coprime k 214 ∧ (quots 214 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 215 ∧ Nat.Coprime k 215 ∧ (quots 215 k).foldr max 0 ≤ 5 := by
  refine ⟨37, by decide, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 216 ∧ Nat.Coprime k 216 ∧ (quots 216 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 217 ∧ Nat.Coprime k 217 ∧ (quots 217 k).foldr max 0 ≤ 5 := by
  refine ⟨38, by decide, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 218 ∧ Nat.Coprime k 218 ∧ (quots 218 k).foldr max 0 ≤ 5 := by
  refine ⟨39, by decide, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 219 ∧ Nat.Coprime k 219 ∧ (quots 219 k).foldr max 0 ≤ 5 := by
  refine ⟨38, by decide, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 220 ∧ Nat.Coprime k 220 ∧ (quots 220 k).foldr max 0 ≤ 5 := by
  refine ⟨39, by decide, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 221 ∧ Nat.Coprime k 221 ∧ (quots 221 k).foldr max 0 ≤ 5 := by
  refine ⟨38, by decide, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 222 ∧ Nat.Coprime k 222 ∧ (quots 222 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 223 ∧ Nat.Coprime k 223 ∧ (quots 223 k).foldr max 0 ≤ 5 := by
  refine ⟨39, by decide, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 224 ∧ Nat.Coprime k 224 ∧ (quots 224 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 225 ∧ Nat.Coprime k 225 ∧ (quots 225 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 226 ∧ Nat.Coprime k 226 ∧ (quots 226 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 227 ∧ Nat.Coprime k 227 ∧ (quots 227 k).foldr max 0 ≤ 5 := by
  refine ⟨39, by decide, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 228 ∧ Nat.Coprime k 228 ∧ (quots 228 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 229 ∧ Nat.Coprime k 229 ∧ (quots 229 k).foldr max 0 ≤ 5 := by
  refine ⟨40, by decide, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 230 ∧ Nat.Coprime k 230 ∧ (quots 230 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 231 ∧ Nat.Coprime k 231 ∧ (quots 231 k).foldr max 0 ≤ 5 := by
  refine ⟨40, by decide, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 232 ∧ Nat.Coprime k 232 ∧ (quots 232 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 233 ∧ Nat.Coprime k 233 ∧ (quots 233 k).foldr max 0 ≤ 5 := by
  refine ⟨40, by decide, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 234 ∧ Nat.Coprime k 234 ∧ (quots 234 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 235 ∧ Nat.Coprime k 235 ∧ (quots 235 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 236 ∧ Nat.Coprime k 236 ∧ (quots 236 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 237 ∧ Nat.Coprime k 237 ∧ (quots 237 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 238 ∧ Nat.Coprime k 238 ∧ (quots 238 k).foldr max 0 ≤ 5 := by
  refine ⟨57, by decide, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 239 ∧ Nat.Coprime k 239 ∧ (quots 239 k).foldr max 0 ≤ 5 := by
  refine ⟨42, by decide, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 240 ∧ Nat.Coprime k 240 ∧ (quots 240 k).foldr max 0 ≤ 5 := by
  refine ⟨41, by decide, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 241 ∧ Nat.Coprime k 241 ∧ (quots 241 k).foldr max 0 ≤ 5 := by
  refine ⟨42, by decide, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 242 ∧ Nat.Coprime k 242 ∧ (quots 242 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 243 ∧ Nat.Coprime k 243 ∧ (quots 243 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 244 ∧ Nat.Coprime k 244 ∧ (quots 244 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 245 ∧ Nat.Coprime k 245 ∧ (quots 245 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 246 ∧ Nat.Coprime k 246 ∧ (quots 246 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 247 ∧ Nat.Coprime k 247 ∧ (quots 247 k).foldr max 0 ≤ 5 := by
  refine ⟨44, by decide, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 248 ∧ Nat.Coprime k 248 ∧ (quots 248 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 249 ∧ Nat.Coprime k 249 ∧ (quots 249 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 250 ∧ Nat.Coprime k 250 ∧ (quots 250 k).foldr max 0 ≤ 5 := by
  refine ⟨43, by decide, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 251 ∧ Nat.Coprime k 251 ∧ (quots 251 k).foldr max 0 ≤ 5 := by
  refine ⟨44, by decide, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 252 ∧ Nat.Coprime k 252 ∧ (quots 252 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 253 ∧ Nat.Coprime k 253 ∧ (quots 253 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 254 ∧ Nat.Coprime k 254 ∧ (quots 254 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 255 ∧ Nat.Coprime k 255 ∧ (quots 255 k).foldr max 0 ≤ 5 := by
  refine ⟨46, by decide, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 256 ∧ Nat.Coprime k 256 ∧ (quots 256 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 257 ∧ Nat.Coprime k 257 ∧ (quots 257 k).foldr max 0 ≤ 5 := by
  refine ⟨44, by decide, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 258 ∧ Nat.Coprime k 258 ∧ (quots 258 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 259 ∧ Nat.Coprime k 259 ∧ (quots 259 k).foldr max 0 ≤ 5 := by
  refine ⟨46, by decide, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 260 ∧ Nat.Coprime k 260 ∧ (quots 260 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 261 ∧ Nat.Coprime k 261 ∧ (quots 261 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 262 ∧ Nat.Coprime k 262 ∧ (quots 262 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 263 ∧ Nat.Coprime k 263 ∧ (quots 263 k).foldr max 0 ≤ 5 := by
  refine ⟨45, by decide, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 264 ∧ Nat.Coprime k 264 ∧ (quots 264 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 265 ∧ Nat.Coprime k 265 ∧ (quots 265 k).foldr max 0 ≤ 5 := by
  refine ⟨46, by decide, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 266 ∧ Nat.Coprime k 266 ∧ (quots 266 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 267 ∧ Nat.Coprime k 267 ∧ (quots 267 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 268 ∧ Nat.Coprime k 268 ∧ (quots 268 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 269 ∧ Nat.Coprime k 269 ∧ (quots 269 k).foldr max 0 ≤ 5 := by
  refine ⟨46, by decide, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 270 ∧ Nat.Coprime k 270 ∧ (quots 270 k).foldr max 0 ≤ 5 := by
  refine ⟨59, by decide, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 271 ∧ Nat.Coprime k 271 ∧ (quots 271 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 272 ∧ Nat.Coprime k 272 ∧ (quots 272 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 273 ∧ Nat.Coprime k 273 ∧ (quots 273 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 274 ∧ Nat.Coprime k 274 ∧ (quots 274 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 275 ∧ Nat.Coprime k 275 ∧ (quots 275 k).foldr max 0 ≤ 5 := by
  refine ⟨47, by decide, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 276 ∧ Nat.Coprime k 276 ∧ (quots 276 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 277 ∧ Nat.Coprime k 277 ∧ (quots 277 k).foldr max 0 ≤ 5 := by
  refine ⟨48, by decide, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 278 ∧ Nat.Coprime k 278 ∧ (quots 278 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 279 ∧ Nat.Coprime k 279 ∧ (quots 279 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 280 ∧ Nat.Coprime k 280 ∧ (quots 280 k).foldr max 0 ≤ 5 := by
  refine ⟨61, by decide, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 281 ∧ Nat.Coprime k 281 ∧ (quots 281 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 282 ∧ Nat.Coprime k 282 ∧ (quots 282 k).foldr max 0 ≤ 5 := by
  refine ⟨67, by decide, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 283 ∧ Nat.Coprime k 283 ∧ (quots 283 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 284 ∧ Nat.Coprime k 284 ∧ (quots 284 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 285 ∧ Nat.Coprime k 285 ∧ (quots 285 k).foldr max 0 ≤ 5 := by
  refine ⟨49, by decide, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 286 ∧ Nat.Coprime k 286 ∧ (quots 286 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 287 ∧ Nat.Coprime k 287 ∧ (quots 287 k).foldr max 0 ≤ 5 := by
  refine ⟨50, by decide, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 288 ∧ Nat.Coprime k 288 ∧ (quots 288 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 289 ∧ Nat.Coprime k 289 ∧ (quots 289 k).foldr max 0 ≤ 5 := by
  refine ⟨50, by decide, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 290 ∧ Nat.Coprime k 290 ∧ (quots 290 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 291 ∧ Nat.Coprime k 291 ∧ (quots 291 k).foldr max 0 ≤ 5 := by
  refine ⟨50, by decide, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 292 ∧ Nat.Coprime k 292 ∧ (quots 292 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 293 ∧ Nat.Coprime k 293 ∧ (quots 293 k).foldr max 0 ≤ 5 := by
  refine ⟨52, by decide, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 294 ∧ Nat.Coprime k 294 ∧ (quots 294 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 295 ∧ Nat.Coprime k 295 ∧ (quots 295 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 296 ∧ Nat.Coprime k 296 ∧ (quots 296 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 297 ∧ Nat.Coprime k 297 ∧ (quots 297 k).foldr max 0 ≤ 5 := by
  refine ⟨56, by decide, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 298 ∧ Nat.Coprime k 298 ∧ (quots 298 k).foldr max 0 ≤ 5 := by
  refine ⟨51, by decide, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 299 ∧ Nat.Coprime k 299 ∧ (quots 299 k).foldr max 0 ≤ 5 := by
  refine ⟨53, by decide, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 300 ∧ Nat.Coprime k 300 ∧ (quots 300 k).foldr max 0 ≤ 5 := by
  refine ⟨71, by decide, by decide, by decide, by decide⟩

private theorem exists_block_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
private theorem exists_block_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
private theorem exists_block_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
private theorem exists_block_211_230 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 230) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
private theorem exists_block_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_300 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 300) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem exists_of_range (n : ℕ) (hn : 150 < n) (hN : n ≤ 300) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  have hlo : 151 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 300 := hN
  rcases Nat.lt_or_ge n 171 with hcut171 | hcut171
  · exact exists_block_151_170 n hlo (Nat.lt_succ_iff.mp hcut171)
  rcases Nat.lt_or_ge n 191 with hcut191 | hcut191
  · exact exists_block_171_190 n hcut171 (Nat.lt_succ_iff.mp hcut191)
  rcases Nat.lt_or_ge n 211 with hcut211 | hcut211
  · exact exists_block_191_210 n hcut191 (Nat.lt_succ_iff.mp hcut211)
  rcases Nat.lt_or_ge n 231 with hcut231 | hcut231
  · exact exists_block_211_230 n hcut211 (Nat.lt_succ_iff.mp hcut231)
  rcases Nat.lt_or_ge n 251 with hcut251 | hcut251
  · exact exists_block_231_250 n hcut231 (Nat.lt_succ_iff.mp hcut251)
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hcut251 (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  exact exists_block_291_300 n hcut291 hhi

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a195901_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a195901_R1_H2_R1

