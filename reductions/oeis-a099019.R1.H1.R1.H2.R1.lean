import OMAReductions.R_oeis_a099019_R1_H1_R1
import Mathlib

/-
  Every k with 153 < k ≤ 303 satisfies the leftover claim of oeis-a099019.R1.H1.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (3 < k ≤ 153).
  The leftover is every k > 303.
-/

namespace OMA.R_oeis_a099019_R1_H1_R1_H2_R1

private theorem exists_154 (hm : 154 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 154 ∨ p - q = 154) :=
  absurd hm (by norm_num)
private theorem exists_155 (hm : 155 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 155 ∨ p - q = 155) :=
  absurd hm (by norm_num)
private theorem exists_156 (hm : 156 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 156 ∨ p - q = 156) :=
  ⟨5, 151, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_157 (hm : 157 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 157 ∨ p - q = 157) :=
  absurd hm (by norm_num)
private theorem exists_158 (hm : 158 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 158 ∨ p - q = 158) :=
  absurd hm (by norm_num)
private theorem exists_159 (hm : 159 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 159 ∨ p - q = 159) :=
  absurd hm (by norm_num)
private theorem exists_160 (hm : 160 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 160 ∨ p - q = 160) :=
  ⟨3, 157, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_161 (hm : 161 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 161 ∨ p - q = 161) :=
  absurd hm (by norm_num)
private theorem exists_162 (hm : 162 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 162 ∨ p - q = 162) :=
  absurd hm (by norm_num)
private theorem exists_163 (hm : 163 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 163 ∨ p - q = 163) :=
  absurd hm (by norm_num)
private theorem exists_164 (hm : 164 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 164 ∨ p - q = 164) :=
  ⟨7, 157, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_165 (hm : 165 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 165 ∨ p - q = 165) :=
  absurd hm (by norm_num)
private theorem exists_166 (hm : 166 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 166 ∨ p - q = 166) :=
  absurd hm (by norm_num)
private theorem exists_167 (hm : 167 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 167 ∨ p - q = 167) :=
  absurd hm (by norm_num)
private theorem exists_168 (hm : 168 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 168 ∨ p - q = 168) :=
  ⟨5, 163, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_169 (hm : 169 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 169 ∨ p - q = 169) :=
  absurd hm (by norm_num)
private theorem exists_170 (hm : 170 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 170 ∨ p - q = 170) :=
  absurd hm (by norm_num)
private theorem exists_171 (hm : 171 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 171 ∨ p - q = 171) :=
  absurd hm (by norm_num)
private theorem exists_172 (hm : 172 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 172 ∨ p - q = 172) :=
  ⟨5, 167, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_173 (hm : 173 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 173 ∨ p - q = 173) :=
  absurd hm (by norm_num)
private theorem exists_174 (hm : 174 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 174 ∨ p - q = 174) :=
  absurd hm (by norm_num)
private theorem exists_175 (hm : 175 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 175 ∨ p - q = 175) :=
  absurd hm (by norm_num)
private theorem exists_176 (hm : 176 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 176 ∨ p - q = 176) :=
  ⟨3, 173, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_177 (hm : 177 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 177 ∨ p - q = 177) :=
  absurd hm (by norm_num)
private theorem exists_178 (hm : 178 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 178 ∨ p - q = 178) :=
  absurd hm (by norm_num)
private theorem exists_179 (hm : 179 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 179 ∨ p - q = 179) :=
  absurd hm (by norm_num)
private theorem exists_180 (hm : 180 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 180 ∨ p - q = 180) :=
  ⟨7, 173, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_181 (hm : 181 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 181 ∨ p - q = 181) :=
  absurd hm (by norm_num)
private theorem exists_182 (hm : 182 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 182 ∨ p - q = 182) :=
  absurd hm (by norm_num)
private theorem exists_183 (hm : 183 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 183 ∨ p - q = 183) :=
  absurd hm (by norm_num)
private theorem exists_184 (hm : 184 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 184 ∨ p - q = 184) :=
  ⟨3, 181, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_185 (hm : 185 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 185 ∨ p - q = 185) :=
  absurd hm (by norm_num)
private theorem exists_186 (hm : 186 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 186 ∨ p - q = 186) :=
  absurd hm (by norm_num)
private theorem exists_187 (hm : 187 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 187 ∨ p - q = 187) :=
  absurd hm (by norm_num)
private theorem exists_188 (hm : 188 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 188 ∨ p - q = 188) :=
  ⟨7, 181, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_189 (hm : 189 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 189 ∨ p - q = 189) :=
  absurd hm (by norm_num)
private theorem exists_190 (hm : 190 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 190 ∨ p - q = 190) :=
  absurd hm (by norm_num)
private theorem exists_191 (hm : 191 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 191 ∨ p - q = 191) :=
  absurd hm (by norm_num)
private theorem exists_192 (hm : 192 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 192 ∨ p - q = 192) :=
  ⟨11, 181, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_193 (hm : 193 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 193 ∨ p - q = 193) :=
  absurd hm (by norm_num)
private theorem exists_194 (hm : 194 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 194 ∨ p - q = 194) :=
  absurd hm (by norm_num)
private theorem exists_195 (hm : 195 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 195 ∨ p - q = 195) :=
  absurd hm (by norm_num)
private theorem exists_196 (hm : 196 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 196 ∨ p - q = 196) :=
  ⟨3, 193, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_197 (hm : 197 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 197 ∨ p - q = 197) :=
  absurd hm (by norm_num)
private theorem exists_198 (hm : 198 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 198 ∨ p - q = 198) :=
  absurd hm (by norm_num)
private theorem exists_199 (hm : 199 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 199 ∨ p - q = 199) :=
  absurd hm (by norm_num)
private theorem exists_200 (hm : 200 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 200 ∨ p - q = 200) :=
  ⟨3, 197, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_201 (hm : 201 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 201 ∨ p - q = 201) :=
  absurd hm (by norm_num)
private theorem exists_202 (hm : 202 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 202 ∨ p - q = 202) :=
  absurd hm (by norm_num)
private theorem exists_203 (hm : 203 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 203 ∨ p - q = 203) :=
  absurd hm (by norm_num)
private theorem exists_204 (hm : 204 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 204 ∨ p - q = 204) :=
  ⟨5, 199, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_205 (hm : 205 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 205 ∨ p - q = 205) :=
  absurd hm (by norm_num)
private theorem exists_206 (hm : 206 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 206 ∨ p - q = 206) :=
  absurd hm (by norm_num)
private theorem exists_207 (hm : 207 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 207 ∨ p - q = 207) :=
  absurd hm (by norm_num)
private theorem exists_208 (hm : 208 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 208 ∨ p - q = 208) :=
  ⟨11, 197, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_209 (hm : 209 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 209 ∨ p - q = 209) :=
  absurd hm (by norm_num)
private theorem exists_210 (hm : 210 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 210 ∨ p - q = 210) :=
  absurd hm (by norm_num)
private theorem exists_211 (hm : 211 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 211 ∨ p - q = 211) :=
  absurd hm (by norm_num)
private theorem exists_212 (hm : 212 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 212 ∨ p - q = 212) :=
  ⟨13, 199, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_213 (hm : 213 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 213 ∨ p - q = 213) :=
  absurd hm (by norm_num)
private theorem exists_214 (hm : 214 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 214 ∨ p - q = 214) :=
  absurd hm (by norm_num)
private theorem exists_215 (hm : 215 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 215 ∨ p - q = 215) :=
  absurd hm (by norm_num)
private theorem exists_216 (hm : 216 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 216 ∨ p - q = 216) :=
  ⟨5, 211, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_217 (hm : 217 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 217 ∨ p - q = 217) :=
  absurd hm (by norm_num)
private theorem exists_218 (hm : 218 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 218 ∨ p - q = 218) :=
  absurd hm (by norm_num)
private theorem exists_219 (hm : 219 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 219 ∨ p - q = 219) :=
  absurd hm (by norm_num)
private theorem exists_220 (hm : 220 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 220 ∨ p - q = 220) :=
  ⟨23, 197, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_221 (hm : 221 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 221 ∨ p - q = 221) :=
  absurd hm (by norm_num)
private theorem exists_222 (hm : 222 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 222 ∨ p - q = 222) :=
  absurd hm (by norm_num)
private theorem exists_223 (hm : 223 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 223 ∨ p - q = 223) :=
  absurd hm (by norm_num)
private theorem exists_224 (hm : 224 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 224 ∨ p - q = 224) :=
  ⟨13, 211, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_225 (hm : 225 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 225 ∨ p - q = 225) :=
  absurd hm (by norm_num)
private theorem exists_226 (hm : 226 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 226 ∨ p - q = 226) :=
  absurd hm (by norm_num)
private theorem exists_227 (hm : 227 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 227 ∨ p - q = 227) :=
  absurd hm (by norm_num)
private theorem exists_228 (hm : 228 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 228 ∨ p - q = 228) :=
  ⟨5, 223, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_229 (hm : 229 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 229 ∨ p - q = 229) :=
  absurd hm (by norm_num)
private theorem exists_230 (hm : 230 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 230 ∨ p - q = 230) :=
  absurd hm (by norm_num)
private theorem exists_231 (hm : 231 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 231 ∨ p - q = 231) :=
  absurd hm (by norm_num)
private theorem exists_232 (hm : 232 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 232 ∨ p - q = 232) :=
  ⟨3, 229, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_233 (hm : 233 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 233 ∨ p - q = 233) :=
  absurd hm (by norm_num)
private theorem exists_234 (hm : 234 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 234 ∨ p - q = 234) :=
  absurd hm (by norm_num)
private theorem exists_235 (hm : 235 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 235 ∨ p - q = 235) :=
  absurd hm (by norm_num)
private theorem exists_236 (hm : 236 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 236 ∨ p - q = 236) :=
  ⟨3, 233, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_237 (hm : 237 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 237 ∨ p - q = 237) :=
  absurd hm (by norm_num)
private theorem exists_238 (hm : 238 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 238 ∨ p - q = 238) :=
  absurd hm (by norm_num)
private theorem exists_239 (hm : 239 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 239 ∨ p - q = 239) :=
  absurd hm (by norm_num)
private theorem exists_240 (hm : 240 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 240 ∨ p - q = 240) :=
  ⟨7, 233, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_241 (hm : 241 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 241 ∨ p - q = 241) :=
  absurd hm (by norm_num)
private theorem exists_242 (hm : 242 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 242 ∨ p - q = 242) :=
  absurd hm (by norm_num)
private theorem exists_243 (hm : 243 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 243 ∨ p - q = 243) :=
  absurd hm (by norm_num)
private theorem exists_244 (hm : 244 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 244 ∨ p - q = 244) :=
  ⟨3, 241, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_245 (hm : 245 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 245 ∨ p - q = 245) :=
  absurd hm (by norm_num)
private theorem exists_246 (hm : 246 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 246 ∨ p - q = 246) :=
  absurd hm (by norm_num)
private theorem exists_247 (hm : 247 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 247 ∨ p - q = 247) :=
  absurd hm (by norm_num)
private theorem exists_248 (hm : 248 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 248 ∨ p - q = 248) :=
  ⟨7, 241, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_249 (hm : 249 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 249 ∨ p - q = 249) :=
  absurd hm (by norm_num)
private theorem exists_250 (hm : 250 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 250 ∨ p - q = 250) :=
  absurd hm (by norm_num)
private theorem exists_251 (hm : 251 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 251 ∨ p - q = 251) :=
  absurd hm (by norm_num)
private theorem exists_252 (hm : 252 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 252 ∨ p - q = 252) :=
  ⟨11, 241, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_253 (hm : 253 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 253 ∨ p - q = 253) :=
  absurd hm (by norm_num)
private theorem exists_254 (hm : 254 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 254 ∨ p - q = 254) :=
  absurd hm (by norm_num)
private theorem exists_255 (hm : 255 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 255 ∨ p - q = 255) :=
  absurd hm (by norm_num)
private theorem exists_256 (hm : 256 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 256 ∨ p - q = 256) :=
  ⟨5, 251, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_257 (hm : 257 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 257 ∨ p - q = 257) :=
  absurd hm (by norm_num)
private theorem exists_258 (hm : 258 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 258 ∨ p - q = 258) :=
  absurd hm (by norm_num)
private theorem exists_259 (hm : 259 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 259 ∨ p - q = 259) :=
  absurd hm (by norm_num)
private theorem exists_260 (hm : 260 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 260 ∨ p - q = 260) :=
  ⟨3, 257, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_261 (hm : 261 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 261 ∨ p - q = 261) :=
  absurd hm (by norm_num)
private theorem exists_262 (hm : 262 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 262 ∨ p - q = 262) :=
  absurd hm (by norm_num)
private theorem exists_263 (hm : 263 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 263 ∨ p - q = 263) :=
  absurd hm (by norm_num)
private theorem exists_264 (hm : 264 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 264 ∨ p - q = 264) :=
  ⟨7, 257, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_265 (hm : 265 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 265 ∨ p - q = 265) :=
  absurd hm (by norm_num)
private theorem exists_266 (hm : 266 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 266 ∨ p - q = 266) :=
  absurd hm (by norm_num)
private theorem exists_267 (hm : 267 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 267 ∨ p - q = 267) :=
  absurd hm (by norm_num)
private theorem exists_268 (hm : 268 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 268 ∨ p - q = 268) :=
  ⟨5, 263, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_269 (hm : 269 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 269 ∨ p - q = 269) :=
  absurd hm (by norm_num)
private theorem exists_270 (hm : 270 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 270 ∨ p - q = 270) :=
  absurd hm (by norm_num)
private theorem exists_271 (hm : 271 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 271 ∨ p - q = 271) :=
  absurd hm (by norm_num)
private theorem exists_272 (hm : 272 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 272 ∨ p - q = 272) :=
  ⟨3, 269, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_273 (hm : 273 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 273 ∨ p - q = 273) :=
  absurd hm (by norm_num)
private theorem exists_274 (hm : 274 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 274 ∨ p - q = 274) :=
  absurd hm (by norm_num)
private theorem exists_275 (hm : 275 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 275 ∨ p - q = 275) :=
  absurd hm (by norm_num)
private theorem exists_276 (hm : 276 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 276 ∨ p - q = 276) :=
  ⟨5, 271, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_277 (hm : 277 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 277 ∨ p - q = 277) :=
  absurd hm (by norm_num)
private theorem exists_278 (hm : 278 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 278 ∨ p - q = 278) :=
  absurd hm (by norm_num)
private theorem exists_279 (hm : 279 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 279 ∨ p - q = 279) :=
  absurd hm (by norm_num)
private theorem exists_280 (hm : 280 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 280 ∨ p - q = 280) :=
  ⟨3, 277, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_281 (hm : 281 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 281 ∨ p - q = 281) :=
  absurd hm (by norm_num)
private theorem exists_282 (hm : 282 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 282 ∨ p - q = 282) :=
  absurd hm (by norm_num)
private theorem exists_283 (hm : 283 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 283 ∨ p - q = 283) :=
  absurd hm (by norm_num)
private theorem exists_284 (hm : 284 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 284 ∨ p - q = 284) :=
  ⟨3, 281, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_285 (hm : 285 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 285 ∨ p - q = 285) :=
  absurd hm (by norm_num)
private theorem exists_286 (hm : 286 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 286 ∨ p - q = 286) :=
  absurd hm (by norm_num)
private theorem exists_287 (hm : 287 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 287 ∨ p - q = 287) :=
  absurd hm (by norm_num)
private theorem exists_288 (hm : 288 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 288 ∨ p - q = 288) :=
  ⟨5, 283, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_289 (hm : 289 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 289 ∨ p - q = 289) :=
  absurd hm (by norm_num)
private theorem exists_290 (hm : 290 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 290 ∨ p - q = 290) :=
  absurd hm (by norm_num)
private theorem exists_291 (hm : 291 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 291 ∨ p - q = 291) :=
  absurd hm (by norm_num)
private theorem exists_292 (hm : 292 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 292 ∨ p - q = 292) :=
  ⟨11, 281, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_293 (hm : 293 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 293 ∨ p - q = 293) :=
  absurd hm (by norm_num)
private theorem exists_294 (hm : 294 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 294 ∨ p - q = 294) :=
  absurd hm (by norm_num)
private theorem exists_295 (hm : 295 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 295 ∨ p - q = 295) :=
  absurd hm (by norm_num)
private theorem exists_296 (hm : 296 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 296 ∨ p - q = 296) :=
  ⟨3, 293, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_297 (hm : 297 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 297 ∨ p - q = 297) :=
  absurd hm (by norm_num)
private theorem exists_298 (hm : 298 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 298 ∨ p - q = 298) :=
  absurd hm (by norm_num)
private theorem exists_299 (hm : 299 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 299 ∨ p - q = 299) :=
  absurd hm (by norm_num)
private theorem exists_300 (hm : 300 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 300 ∨ p - q = 300) :=
  ⟨7, 293, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_301 (hm : 301 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 301 ∨ p - q = 301) :=
  absurd hm (by norm_num)
private theorem exists_302 (hm : 302 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 302 ∨ p - q = 302) :=
  absurd hm (by norm_num)
private theorem exists_303 (hm : 303 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 303 ∨ p - q = 303) :=
  absurd hm (by norm_num)
private theorem exists_block_154_173 (k : ℕ) (hlo : 154 ≤ k) (hhi : k ≤ 173) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
  · exact exists_161 hm
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
private theorem exists_block_174_193 (k : ℕ) (hlo : 174 ≤ k) (hhi : k ≤ 193) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
  · exact exists_181 hm
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
private theorem exists_block_194_213 (k : ℕ) (hlo : 194 ≤ k) (hhi : k ≤ 213) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
  · exact exists_201 hm
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
private theorem exists_block_214_233 (k : ℕ) (hlo : 214 ≤ k) (hhi : k ≤ 233) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
  · exact exists_221 hm
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
private theorem exists_block_234_253 (k : ℕ) (hlo : 234 ≤ k) (hhi : k ≤ 253) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
  · exact exists_241 hm
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
private theorem exists_block_254_273 (k : ℕ) (hlo : 254 ≤ k) (hhi : k ≤ 273) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
private theorem exists_block_274_293 (k : ℕ) (hlo : 274 ≤ k) (hhi : k ≤ 293) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
private theorem exists_block_294_303 (k : ℕ) (hlo : 294 ≤ k) (hhi : k ≤ 303) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm

private theorem exists_of_range (k : ℕ) (hn : 153 < k) (hN : k ≤ 303) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  rcases Nat.lt_or_ge k 174 with h174 | h174
  · exact exists_block_154_173 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h174) hm
  rcases Nat.lt_or_ge k 194 with h194 | h194
  · exact exists_block_174_193 k h174 (Nat.lt_succ_iff.mp h194) hm
  rcases Nat.lt_or_ge k 214 with h214 | h214
  · exact exists_block_194_213 k h194 (Nat.lt_succ_iff.mp h214) hm
  rcases Nat.lt_or_ge k 234 with h234 | h234
  · exact exists_block_214_233 k h214 (Nat.lt_succ_iff.mp h234) hm
  rcases Nat.lt_or_ge k 254 with h254 | h254
  · exact exists_block_234_253 k h234 (Nat.lt_succ_iff.mp h254) hm
  rcases Nat.lt_or_ge k 274 with h274 | h274
  · exact exists_block_254_273 k h254 (Nat.lt_succ_iff.mp h274) hm
  rcases Nat.lt_or_ge k 294 with h294 | h294
  · exact exists_block_274_293 k h274 (Nat.lt_succ_iff.mp h294) hm
  exact exists_block_294_303 k h294 hN hm

def H1 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 303 → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

theorem H1_holds : H1 := by
  intro k hn hN hm
  exact exists_of_range k hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1_H1_R1.H2 := by
  intro h1 h2 k hl hm
  rcases Nat.lt_or_ge 303 k with h | h
  · exact h2 k h hm
  · exact h1 k hl h hm

end OMA.R_oeis_a099019_R1_H1_R1_H2_R1
