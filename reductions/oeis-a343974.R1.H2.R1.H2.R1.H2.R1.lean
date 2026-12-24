import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1 at n = 350 (cases in [201, 350]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1

private theorem exists_201 (hnp : ¬ (6 * 201 + 7).Prime) :
    ∃ a b : ℕ, a + b = 201 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_202 (hnp : ¬ (6 * 202 + 7).Prime) :
    ∃ a b : ℕ, a + b = 202 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 202, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hnp : ¬ (6 * 203 + 7).Prime) :
    ∃ a b : ℕ, a + b = 203 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hnp : ¬ (6 * 204 + 7).Prime) :
    ∃ a b : ℕ, a + b = 204 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_205 (hnp : ¬ (6 * 205 + 7).Prime) :
    ∃ a b : ℕ, a + b = 205 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_206 (hnp : ¬ (6 * 206 + 7).Prime) :
    ∃ a b : ℕ, a + b = 206 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hnp : ¬ (6 * 207 + 7).Prime) :
    ∃ a b : ℕ, a + b = 207 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_208 (hnp : ¬ (6 * 208 + 7).Prime) :
    ∃ a b : ℕ, a + b = 208 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (hnp : ¬ (6 * 209 + 7).Prime) :
    ∃ a b : ℕ, a + b = 209 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hnp : ¬ (6 * 210 + 7).Prime) :
    ∃ a b : ℕ, a + b = 210 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hnp : ¬ (6 * 211 + 7).Prime) :
    ∃ a b : ℕ, a + b = 211 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hnp : ¬ (6 * 212 + 7).Prime) :
    ∃ a b : ℕ, a + b = 212 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_213 (hnp : ¬ (6 * 213 + 7).Prime) :
    ∃ a b : ℕ, a + b = 213 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (hnp : ¬ (6 * 214 + 7).Prime) :
    ∃ a b : ℕ, a + b = 214 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_215 (hnp : ¬ (6 * 215 + 7).Prime) :
    ∃ a b : ℕ, a + b = 215 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_216 (hnp : ¬ (6 * 216 + 7).Prime) :
    ∃ a b : ℕ, a + b = 216 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_217 (hnp : ¬ (6 * 217 + 7).Prime) :
    ∃ a b : ℕ, a + b = 217 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hnp : ¬ (6 * 218 + 7).Prime) :
    ∃ a b : ℕ, a + b = 218 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hnp : ¬ (6 * 219 + 7).Prime) :
    ∃ a b : ℕ, a + b = 219 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_220 (hnp : ¬ (6 * 220 + 7).Prime) :
    ∃ a b : ℕ, a + b = 220 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_221 (hnp : ¬ (6 * 221 + 7).Prime) :
    ∃ a b : ℕ, a + b = 221 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hnp : ¬ (6 * 222 + 7).Prime) :
    ∃ a b : ℕ, a + b = 222 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hnp : ¬ (6 * 223 + 7).Prime) :
    ∃ a b : ℕ, a + b = 223 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hnp : ¬ (6 * 224 + 7).Prime) :
    ∃ a b : ℕ, a + b = 224 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (hnp : ¬ (6 * 225 + 7).Prime) :
    ∃ a b : ℕ, a + b = 225 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (hnp : ¬ (6 * 226 + 7).Prime) :
    ∃ a b : ℕ, a + b = 226 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hnp : ¬ (6 * 227 + 7).Prime) :
    ∃ a b : ℕ, a + b = 227 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hnp : ¬ (6 * 228 + 7).Prime) :
    ∃ a b : ℕ, a + b = 228 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hnp : ¬ (6 * 229 + 7).Prime) :
    ∃ a b : ℕ, a + b = 229 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_230 (hnp : ¬ (6 * 230 + 7).Prime) :
    ∃ a b : ℕ, a + b = 230 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hnp : ¬ (6 * 231 + 7).Prime) :
    ∃ a b : ℕ, a + b = 231 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hnp : ¬ (6 * 232 + 7).Prime) :
    ∃ a b : ℕ, a + b = 232 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_233 (hnp : ¬ (6 * 233 + 7).Prime) :
    ∃ a b : ℕ, a + b = 233 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hnp : ¬ (6 * 234 + 7).Prime) :
    ∃ a b : ℕ, a + b = 234 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hnp : ¬ (6 * 235 + 7).Prime) :
    ∃ a b : ℕ, a + b = 235 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hnp : ¬ (6 * 236 + 7).Prime) :
    ∃ a b : ℕ, a + b = 236 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_237 (hnp : ¬ (6 * 237 + 7).Prime) :
    ∃ a b : ℕ, a + b = 237 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_238 (hnp : ¬ (6 * 238 + 7).Prime) :
    ∃ a b : ℕ, a + b = 238 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hnp : ¬ (6 * 239 + 7).Prime) :
    ∃ a b : ℕ, a + b = 239 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hnp : ¬ (6 * 240 + 7).Prime) :
    ∃ a b : ℕ, a + b = 240 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_241 (hnp : ¬ (6 * 241 + 7).Prime) :
    ∃ a b : ℕ, a + b = 241 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_242 (hnp : ¬ (6 * 242 + 7).Prime) :
    ∃ a b : ℕ, a + b = 242 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_243 (hnp : ¬ (6 * 243 + 7).Prime) :
    ∃ a b : ℕ, a + b = 243 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hnp : ¬ (6 * 244 + 7).Prime) :
    ∃ a b : ℕ, a + b = 244 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_245 (hnp : ¬ (6 * 245 + 7).Prime) :
    ∃ a b : ℕ, a + b = 245 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hnp : ¬ (6 * 246 + 7).Prime) :
    ∃ a b : ℕ, a + b = 246 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_247 (hnp : ¬ (6 * 247 + 7).Prime) :
    ∃ a b : ℕ, a + b = 247 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_248 (hnp : ¬ (6 * 248 + 7).Prime) :
    ∃ a b : ℕ, a + b = 248 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hnp : ¬ (6 * 249 + 7).Prime) :
    ∃ a b : ℕ, a + b = 249 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hnp : ¬ (6 * 250 + 7).Prime) :
    ∃ a b : ℕ, a + b = 250 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hnp : ¬ (6 * 251 + 7).Prime) :
    ∃ a b : ℕ, a + b = 251 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hnp : ¬ (6 * 252 + 7).Prime) :
    ∃ a b : ℕ, a + b = 252 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hnp : ¬ (6 * 253 + 7).Prime) :
    ∃ a b : ℕ, a + b = 253 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (hnp : ¬ (6 * 254 + 7).Prime) :
    ∃ a b : ℕ, a + b = 254 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_255 (hnp : ¬ (6 * 255 + 7).Prime) :
    ∃ a b : ℕ, a + b = 255 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hnp : ¬ (6 * 256 + 7).Prime) :
    ∃ a b : ℕ, a + b = 256 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_257 (hnp : ¬ (6 * 257 + 7).Prime) :
    ∃ a b : ℕ, a + b = 257 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_258 (hnp : ¬ (6 * 258 + 7).Prime) :
    ∃ a b : ℕ, a + b = 258 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hnp : ¬ (6 * 259 + 7).Prime) :
    ∃ a b : ℕ, a + b = 259 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hnp : ¬ (6 * 260 + 7).Prime) :
    ∃ a b : ℕ, a + b = 260 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_261 (hnp : ¬ (6 * 261 + 7).Prime) :
    ∃ a b : ℕ, a + b = 261 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (hnp : ¬ (6 * 262 + 7).Prime) :
    ∃ a b : ℕ, a + b = 262 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_263 (hnp : ¬ (6 * 263 + 7).Prime) :
    ∃ a b : ℕ, a + b = 263 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hnp : ¬ (6 * 264 + 7).Prime) :
    ∃ a b : ℕ, a + b = 264 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (hnp : ¬ (6 * 265 + 7).Prime) :
    ∃ a b : ℕ, a + b = 265 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_266 (hnp : ¬ (6 * 266 + 7).Prime) :
    ∃ a b : ℕ, a + b = 266 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 266, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hnp : ¬ (6 * 267 + 7).Prime) :
    ∃ a b : ℕ, a + b = 267 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_268 (hnp : ¬ (6 * 268 + 7).Prime) :
    ∃ a b : ℕ, a + b = 268 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 268, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hnp : ¬ (6 * 269 + 7).Prime) :
    ∃ a b : ℕ, a + b = 269 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_270 (hnp : ¬ (6 * 270 + 7).Prime) :
    ∃ a b : ℕ, a + b = 270 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_271 (hnp : ¬ (6 * 271 + 7).Prime) :
    ∃ a b : ℕ, a + b = 271 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hnp : ¬ (6 * 272 + 7).Prime) :
    ∃ a b : ℕ, a + b = 272 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 272, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (hnp : ¬ (6 * 273 + 7).Prime) :
    ∃ a b : ℕ, a + b = 273 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 272, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (hnp : ¬ (6 * 274 + 7).Prime) :
    ∃ a b : ℕ, a + b = 274 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 272, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hnp : ¬ (6 * 275 + 7).Prime) :
    ∃ a b : ℕ, a + b = 275 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_276 (hnp : ¬ (6 * 276 + 7).Prime) :
    ∃ a b : ℕ, a + b = 276 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_277 (hnp : ¬ (6 * 277 + 7).Prime) :
    ∃ a b : ℕ, a + b = 277 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_278 (hnp : ¬ (6 * 278 + 7).Prime) :
    ∃ a b : ℕ, a + b = 278 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hnp : ¬ (6 * 279 + 7).Prime) :
    ∃ a b : ℕ, a + b = 279 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hnp : ¬ (6 * 280 + 7).Prime) :
    ∃ a b : ℕ, a + b = 280 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hnp : ¬ (6 * 281 + 7).Prime) :
    ∃ a b : ℕ, a + b = 281 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_282 (hnp : ¬ (6 * 282 + 7).Prime) :
    ∃ a b : ℕ, a + b = 282 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_283 (hnp : ¬ (6 * 283 + 7).Prime) :
    ∃ a b : ℕ, a + b = 283 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hnp : ¬ (6 * 284 + 7).Prime) :
    ∃ a b : ℕ, a + b = 284 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hnp : ¬ (6 * 285 + 7).Prime) :
    ∃ a b : ℕ, a + b = 285 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (hnp : ¬ (6 * 286 + 7).Prime) :
    ∃ a b : ℕ, a + b = 286 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_287 (hnp : ¬ (6 * 287 + 7).Prime) :
    ∃ a b : ℕ, a + b = 287 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hnp : ¬ (6 * 288 + 7).Prime) :
    ∃ a b : ℕ, a + b = 288 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (hnp : ¬ (6 * 289 + 7).Prime) :
    ∃ a b : ℕ, a + b = 289 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_290 (hnp : ¬ (6 * 290 + 7).Prime) :
    ∃ a b : ℕ, a + b = 290 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_291 (hnp : ¬ (6 * 291 + 7).Prime) :
    ∃ a b : ℕ, a + b = 291 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_292 (hnp : ¬ (6 * 292 + 7).Prime) :
    ∃ a b : ℕ, a + b = 292 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_293 (hnp : ¬ (6 * 293 + 7).Prime) :
    ∃ a b : ℕ, a + b = 293 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hnp : ¬ (6 * 294 + 7).Prime) :
    ∃ a b : ℕ, a + b = 294 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hnp : ¬ (6 * 295 + 7).Prime) :
    ∃ a b : ℕ, a + b = 295 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_296 (hnp : ¬ (6 * 296 + 7).Prime) :
    ∃ a b : ℕ, a + b = 296 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_297 (hnp : ¬ (6 * 297 + 7).Prime) :
    ∃ a b : ℕ, a + b = 297 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_298 (hnp : ¬ (6 * 298 + 7).Prime) :
    ∃ a b : ℕ, a + b = 298 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hnp : ¬ (6 * 299 + 7).Prime) :
    ∃ a b : ℕ, a + b = 299 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_300 (hnp : ¬ (6 * 300 + 7).Prime) :
    ∃ a b : ℕ, a + b = 300 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (hnp : ¬ (6 * 301 + 7).Prime) :
    ∃ a b : ℕ, a + b = 301 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hnp : ¬ (6 * 302 + 7).Prime) :
    ∃ a b : ℕ, a + b = 302 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hnp : ¬ (6 * 303 + 7).Prime) :
    ∃ a b : ℕ, a + b = 303 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hnp : ¬ (6 * 304 + 7).Prime) :
    ∃ a b : ℕ, a + b = 304 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_305 (hnp : ¬ (6 * 305 + 7).Prime) :
    ∃ a b : ℕ, a + b = 305 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (hnp : ¬ (6 * 306 + 7).Prime) :
    ∃ a b : ℕ, a + b = 306 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hnp : ¬ (6 * 307 + 7).Prime) :
    ∃ a b : ℕ, a + b = 307 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hnp : ¬ (6 * 308 + 7).Prime) :
    ∃ a b : ℕ, a + b = 308 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hnp : ¬ (6 * 309 + 7).Prime) :
    ∃ a b : ℕ, a + b = 309 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_310 (hnp : ¬ (6 * 310 + 7).Prime) :
    ∃ a b : ℕ, a + b = 310 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_311 (hnp : ¬ (6 * 311 + 7).Prime) :
    ∃ a b : ℕ, a + b = 311 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_312 (hnp : ¬ (6 * 312 + 7).Prime) :
    ∃ a b : ℕ, a + b = 312 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_313 (hnp : ¬ (6 * 313 + 7).Prime) :
    ∃ a b : ℕ, a + b = 313 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hnp : ¬ (6 * 314 + 7).Prime) :
    ∃ a b : ℕ, a + b = 314 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hnp : ¬ (6 * 315 + 7).Prime) :
    ∃ a b : ℕ, a + b = 315 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hnp : ¬ (6 * 316 + 7).Prime) :
    ∃ a b : ℕ, a + b = 316 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hnp : ¬ (6 * 317 + 7).Prime) :
    ∃ a b : ℕ, a + b = 317 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hnp : ¬ (6 * 318 + 7).Prime) :
    ∃ a b : ℕ, a + b = 318 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hnp : ¬ (6 * 319 + 7).Prime) :
    ∃ a b : ℕ, a + b = 319 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hnp : ¬ (6 * 320 + 7).Prime) :
    ∃ a b : ℕ, a + b = 320 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (hnp : ¬ (6 * 321 + 7).Prime) :
    ∃ a b : ℕ, a + b = 321 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_322 (hnp : ¬ (6 * 322 + 7).Prime) :
    ∃ a b : ℕ, a + b = 322 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hnp : ¬ (6 * 323 + 7).Prime) :
    ∃ a b : ℕ, a + b = 323 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hnp : ¬ (6 * 324 + 7).Prime) :
    ∃ a b : ℕ, a + b = 324 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_325 (hnp : ¬ (6 * 325 + 7).Prime) :
    ∃ a b : ℕ, a + b = 325 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hnp : ¬ (6 * 326 + 7).Prime) :
    ∃ a b : ℕ, a + b = 326 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hnp : ¬ (6 * 327 + 7).Prime) :
    ∃ a b : ℕ, a + b = 327 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hnp : ¬ (6 * 328 + 7).Prime) :
    ∃ a b : ℕ, a + b = 328 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hnp : ¬ (6 * 329 + 7).Prime) :
    ∃ a b : ℕ, a + b = 329 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hnp : ¬ (6 * 330 + 7).Prime) :
    ∃ a b : ℕ, a + b = 330 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_331 (hnp : ¬ (6 * 331 + 7).Prime) :
    ∃ a b : ℕ, a + b = 331 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_332 (hnp : ¬ (6 * 332 + 7).Prime) :
    ∃ a b : ℕ, a + b = 332 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_333 (hnp : ¬ (6 * 333 + 7).Prime) :
    ∃ a b : ℕ, a + b = 333 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hnp : ¬ (6 * 334 + 7).Prime) :
    ∃ a b : ℕ, a + b = 334 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_335 (hnp : ¬ (6 * 335 + 7).Prime) :
    ∃ a b : ℕ, a + b = 335 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_336 (hnp : ¬ (6 * 336 + 7).Prime) :
    ∃ a b : ℕ, a + b = 336 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hnp : ¬ (6 * 337 + 7).Prime) :
    ∃ a b : ℕ, a + b = 337 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_338 (hnp : ¬ (6 * 338 + 7).Prime) :
    ∃ a b : ℕ, a + b = 338 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hnp : ¬ (6 * 339 + 7).Prime) :
    ∃ a b : ℕ, a + b = 339 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hnp : ¬ (6 * 340 + 7).Prime) :
    ∃ a b : ℕ, a + b = 340 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hnp : ¬ (6 * 341 + 7).Prime) :
    ∃ a b : ℕ, a + b = 341 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_342 (hnp : ¬ (6 * 342 + 7).Prime) :
    ∃ a b : ℕ, a + b = 342 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hnp : ¬ (6 * 343 + 7).Prime) :
    ∃ a b : ℕ, a + b = 343 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hnp : ¬ (6 * 344 + 7).Prime) :
    ∃ a b : ℕ, a + b = 344 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hnp : ¬ (6 * 345 + 7).Prime) :
    ∃ a b : ℕ, a + b = 345 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hnp : ¬ (6 * 346 + 7).Prime) :
    ∃ a b : ℕ, a + b = 346 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_347 (hnp : ¬ (6 * 347 + 7).Prime) :
    ∃ a b : ℕ, a + b = 347 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_348 (hnp : ¬ (6 * 348 + 7).Prime) :
    ∃ a b : ℕ, a + b = 348 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hnp : ¬ (6 * 349 + 7).Prime) :
    ∃ a b : ℕ, a + b = 349 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hnp : ¬ (6 * 350 + 7).Prime) :
    ∃ a b : ℕ, a + b = 350 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_201 h0
  · exact exists_202 h0
  · exact exists_203 h0
  · exact exists_204 h0
  · exact exists_205 h0
  · exact exists_206 h0
  · exact exists_207 h0
  · exact exists_208 h0
  · exact exists_209 h0
  · exact exists_210 h0
  · exact exists_211 h0
  · exact exists_212 h0
  · exact exists_213 h0
  · exact exists_214 h0
  · exact exists_215 h0
  · exact exists_216 h0
  · exact exists_217 h0
  · exact exists_218 h0
  · exact exists_219 h0
  · exact exists_220 h0
  · exact exists_221 h0
  · exact exists_222 h0
  · exact exists_223 h0
  · exact exists_224 h0
  · exact exists_225 h0
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_226 h0
  · exact exists_227 h0
  · exact exists_228 h0
  · exact exists_229 h0
  · exact exists_230 h0
  · exact exists_231 h0
  · exact exists_232 h0
  · exact exists_233 h0
  · exact exists_234 h0
  · exact exists_235 h0
  · exact exists_236 h0
  · exact exists_237 h0
  · exact exists_238 h0
  · exact exists_239 h0
  · exact exists_240 h0
  · exact exists_241 h0
  · exact exists_242 h0
  · exact exists_243 h0
  · exact exists_244 h0
  · exact exists_245 h0
  · exact exists_246 h0
  · exact exists_247 h0
  · exact exists_248 h0
  · exact exists_249 h0
  · exact exists_250 h0
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_251 h0
  · exact exists_252 h0
  · exact exists_253 h0
  · exact exists_254 h0
  · exact exists_255 h0
  · exact exists_256 h0
  · exact exists_257 h0
  · exact exists_258 h0
  · exact exists_259 h0
  · exact exists_260 h0
  · exact exists_261 h0
  · exact exists_262 h0
  · exact exists_263 h0
  · exact exists_264 h0
  · exact exists_265 h0
  · exact exists_266 h0
  · exact exists_267 h0
  · exact exists_268 h0
  · exact exists_269 h0
  · exact exists_270 h0
  · exact exists_271 h0
  · exact exists_272 h0
  · exact exists_273 h0
  · exact exists_274 h0
  · exact exists_275 h0
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_276 h0
  · exact exists_277 h0
  · exact exists_278 h0
  · exact exists_279 h0
  · exact exists_280 h0
  · exact exists_281 h0
  · exact exists_282 h0
  · exact exists_283 h0
  · exact exists_284 h0
  · exact exists_285 h0
  · exact exists_286 h0
  · exact exists_287 h0
  · exact exists_288 h0
  · exact exists_289 h0
  · exact exists_290 h0
  · exact exists_291 h0
  · exact exists_292 h0
  · exact exists_293 h0
  · exact exists_294 h0
  · exact exists_295 h0
  · exact exists_296 h0
  · exact exists_297 h0
  · exact exists_298 h0
  · exact exists_299 h0
  · exact exists_300 h0
private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0

private theorem of_range (n : ℕ) (hlo : 201 ≤ n) (hN : n ≤ 350) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n hlo (Nat.lt_succ_iff.mp h226) h0
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact block_276_300 n h276 (Nat.lt_succ_iff.mp h301) h0
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n h301 (Nat.lt_succ_iff.mp h326) h0
  exact block_326_350 n h326 hN h0

def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 350 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 350 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1
