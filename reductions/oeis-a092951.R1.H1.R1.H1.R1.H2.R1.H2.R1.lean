import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
  Next 150 values of the leftover of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.
-/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1

private theorem exists_201 (he : 201 % 2 = 0) (hc : ¬ Nat.Prime (2 * 201 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 201 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 201 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_202 (he : 202 % 2 = 0) (hc : ¬ Nat.Prime (2 * 202 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 202 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 202 + k ^ 2) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : 203 % 2 = 0) (hc : ¬ Nat.Prime (2 * 203 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 203 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 203 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_204 (he : 204 % 2 = 0) (hc : ¬ Nat.Prime (2 * 204 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 204 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 204 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_205 (he : 205 % 2 = 0) (hc : ¬ Nat.Prime (2 * 205 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 205 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 205 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_206 (he : 206 % 2 = 0) (hc : ¬ Nat.Prime (2 * 206 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 206 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 206 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : 207 % 2 = 0) (hc : ¬ Nat.Prime (2 * 207 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 207 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 207 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_208 (he : 208 % 2 = 0) (hc : ¬ Nat.Prime (2 * 208 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 208 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 208 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : 209 % 2 = 0) (hc : ¬ Nat.Prime (2 * 209 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 209 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 209 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_210 (he : 210 % 2 = 0) (hc : ¬ Nat.Prime (2 * 210 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 210 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 210 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_211 (he : 211 % 2 = 0) (hc : ¬ Nat.Prime (2 * 211 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 211 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 211 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_212 (he : 212 % 2 = 0) (hc : ¬ Nat.Prime (2 * 212 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 212 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 212 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : 213 % 2 = 0) (hc : ¬ Nat.Prime (2 * 213 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 213 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 213 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_214 (he : 214 % 2 = 0) (hc : ¬ Nat.Prime (2 * 214 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 214 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 214 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : 215 % 2 = 0) (hc : ¬ Nat.Prime (2 * 215 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 215 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 215 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_216 (he : 216 % 2 = 0) (hc : ¬ Nat.Prime (2 * 216 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 216 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 216 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_217 (he : 217 % 2 = 0) (hc : ¬ Nat.Prime (2 * 217 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 217 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 217 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_218 (he : 218 % 2 = 0) (hc : ¬ Nat.Prime (2 * 218 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 218 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 218 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : 219 % 2 = 0) (hc : ¬ Nat.Prime (2 * 219 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 219 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 219 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_220 (he : 220 % 2 = 0) (hc : ¬ Nat.Prime (2 * 220 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 220 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 220 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : 221 % 2 = 0) (hc : ¬ Nat.Prime (2 * 221 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 221 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 221 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_222 (he : 222 % 2 = 0) (hc : ¬ Nat.Prime (2 * 222 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 222 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 222 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : 223 % 2 = 0) (hc : ¬ Nat.Prime (2 * 223 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 223 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 223 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_224 (he : 224 % 2 = 0) (hc : ¬ Nat.Prime (2 * 224 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 224 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 224 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_225 (he : 225 % 2 = 0) (hc : ¬ Nat.Prime (2 * 225 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 225 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 225 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_226 (he : 226 % 2 = 0) (hc : ¬ Nat.Prime (2 * 226 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 226 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 226 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : 227 % 2 = 0) (hc : ¬ Nat.Prime (2 * 227 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 227 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 227 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_228 (he : 228 % 2 = 0) (hc : ¬ Nat.Prime (2 * 228 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 228 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 228 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_229 (he : 229 % 2 = 0) (hc : ¬ Nat.Prime (2 * 229 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 229 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 229 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_230 (he : 230 % 2 = 0) (hc : ¬ Nat.Prime (2 * 230 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 230 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 230 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_231 (he : 231 % 2 = 0) (hc : ¬ Nat.Prime (2 * 231 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 231 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 231 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_232 (he : 232 % 2 = 0) (hc : ¬ Nat.Prime (2 * 232 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 232 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 232 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : 233 % 2 = 0) (hc : ¬ Nat.Prime (2 * 233 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 233 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 233 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_234 (he : 234 % 2 = 0) (hc : ¬ Nat.Prime (2 * 234 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 234 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 234 + k ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : 235 % 2 = 0) (hc : ¬ Nat.Prime (2 * 235 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 235 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 235 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_236 (he : 236 % 2 = 0) (hc : ¬ Nat.Prime (2 * 236 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 236 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 236 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : 237 % 2 = 0) (hc : ¬ Nat.Prime (2 * 237 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 237 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 237 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_238 (he : 238 % 2 = 0) (hc : ¬ Nat.Prime (2 * 238 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 238 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 238 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : 239 % 2 = 0) (hc : ¬ Nat.Prime (2 * 239 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 239 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 239 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_240 (he : 240 % 2 = 0) (hc : ¬ Nat.Prime (2 * 240 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 240 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 240 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : 241 % 2 = 0) (hc : ¬ Nat.Prime (2 * 241 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 241 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 241 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_242 (he : 242 % 2 = 0) (hc : ¬ Nat.Prime (2 * 242 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 242 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 242 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : 243 % 2 = 0) (hc : ¬ Nat.Prime (2 * 243 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 243 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 243 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_244 (he : 244 % 2 = 0) (hc : ¬ Nat.Prime (2 * 244 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 244 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 244 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : 245 % 2 = 0) (hc : ¬ Nat.Prime (2 * 245 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 245 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 245 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_246 (he : 246 % 2 = 0) (hc : ¬ Nat.Prime (2 * 246 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 246 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 246 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : 247 % 2 = 0) (hc : ¬ Nat.Prime (2 * 247 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 247 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 247 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_248 (he : 248 % 2 = 0) (hc : ¬ Nat.Prime (2 * 248 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 248 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 248 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : 249 % 2 = 0) (hc : ¬ Nat.Prime (2 * 249 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 249 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 249 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_250 (he : 250 % 2 = 0) (hc : ¬ Nat.Prime (2 * 250 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 250 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 250 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : 251 % 2 = 0) (hc : ¬ Nat.Prime (2 * 251 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 251 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 251 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_252 (he : 252 % 2 = 0) (hc : ¬ Nat.Prime (2 * 252 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 252 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 252 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : 253 % 2 = 0) (hc : ¬ Nat.Prime (2 * 253 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 253 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 253 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_254 (he : 254 % 2 = 0) (hc : ¬ Nat.Prime (2 * 254 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 254 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 254 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_255 (he : 255 % 2 = 0) (hc : ¬ Nat.Prime (2 * 255 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 255 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 255 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_256 (he : 256 % 2 = 0) (hc : ¬ Nat.Prime (2 * 256 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 256 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 256 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : 257 % 2 = 0) (hc : ¬ Nat.Prime (2 * 257 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 257 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 257 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_258 (he : 258 % 2 = 0) (hc : ¬ Nat.Prime (2 * 258 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 258 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 258 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : 259 % 2 = 0) (hc : ¬ Nat.Prime (2 * 259 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 259 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 259 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_260 (he : 260 % 2 = 0) (hc : ¬ Nat.Prime (2 * 260 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 260 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 260 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_261 (he : 261 % 2 = 0) (hc : ¬ Nat.Prime (2 * 261 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 261 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 261 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_262 (he : 262 % 2 = 0) (hc : ¬ Nat.Prime (2 * 262 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 262 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 262 + k ^ 2) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : 263 % 2 = 0) (hc : ¬ Nat.Prime (2 * 263 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 263 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 263 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_264 (he : 264 % 2 = 0) (hc : ¬ Nat.Prime (2 * 264 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 264 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 264 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : 265 % 2 = 0) (hc : ¬ Nat.Prime (2 * 265 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 265 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 265 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_266 (he : 266 % 2 = 0) (hc : ¬ Nat.Prime (2 * 266 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 266 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 266 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : 267 % 2 = 0) (hc : ¬ Nat.Prime (2 * 267 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 267 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 267 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_268 (he : 268 % 2 = 0) (hc : ¬ Nat.Prime (2 * 268 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 268 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 268 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : 269 % 2 = 0) (hc : ¬ Nat.Prime (2 * 269 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 269 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 269 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_270 (he : 270 % 2 = 0) (hc : ¬ Nat.Prime (2 * 270 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 270 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 270 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_271 (he : 271 % 2 = 0) (hc : ¬ Nat.Prime (2 * 271 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 271 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 271 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_272 (he : 272 % 2 = 0) (hc : ¬ Nat.Prime (2 * 272 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 272 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 272 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : 273 % 2 = 0) (hc : ¬ Nat.Prime (2 * 273 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 273 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 273 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_274 (he : 274 % 2 = 0) (hc : ¬ Nat.Prime (2 * 274 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 274 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 274 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : 275 % 2 = 0) (hc : ¬ Nat.Prime (2 * 275 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 275 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 275 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_276 (he : 276 % 2 = 0) (hc : ¬ Nat.Prime (2 * 276 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 276 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 276 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : 277 % 2 = 0) (hc : ¬ Nat.Prime (2 * 277 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 277 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 277 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_278 (he : 278 % 2 = 0) (hc : ¬ Nat.Prime (2 * 278 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 278 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 278 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_279 (he : 279 % 2 = 0) (hc : ¬ Nat.Prime (2 * 279 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 279 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 279 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_280 (he : 280 % 2 = 0) (hc : ¬ Nat.Prime (2 * 280 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 280 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 280 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : 281 % 2 = 0) (hc : ¬ Nat.Prime (2 * 281 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 281 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 281 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_282 (he : 282 % 2 = 0) (hc : ¬ Nat.Prime (2 * 282 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 282 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 282 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : 283 % 2 = 0) (hc : ¬ Nat.Prime (2 * 283 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 283 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 283 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_284 (he : 284 % 2 = 0) (hc : ¬ Nat.Prime (2 * 284 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 284 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 284 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_285 (he : 285 % 2 = 0) (hc : ¬ Nat.Prime (2 * 285 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 285 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 285 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_286 (he : 286 % 2 = 0) (hc : ¬ Nat.Prime (2 * 286 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 286 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 286 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : 287 % 2 = 0) (hc : ¬ Nat.Prime (2 * 287 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 287 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 287 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_288 (he : 288 % 2 = 0) (hc : ¬ Nat.Prime (2 * 288 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 288 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 288 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_289 (he : 289 % 2 = 0) (hc : ¬ Nat.Prime (2 * 289 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 289 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 289 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_290 (he : 290 % 2 = 0) (hc : ¬ Nat.Prime (2 * 290 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 290 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 290 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : 291 % 2 = 0) (hc : ¬ Nat.Prime (2 * 291 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 291 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 291 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_292 (he : 292 % 2 = 0) (hc : ¬ Nat.Prime (2 * 292 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 292 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 292 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : 293 % 2 = 0) (hc : ¬ Nat.Prime (2 * 293 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 293 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 293 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_294 (he : 294 % 2 = 0) (hc : ¬ Nat.Prime (2 * 294 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 294 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 294 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : 295 % 2 = 0) (hc : ¬ Nat.Prime (2 * 295 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 295 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 295 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_296 (he : 296 % 2 = 0) (hc : ¬ Nat.Prime (2 * 296 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 296 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 296 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_297 (he : 297 % 2 = 0) (hc : ¬ Nat.Prime (2 * 297 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 297 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 297 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_298 (he : 298 % 2 = 0) (hc : ¬ Nat.Prime (2 * 298 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 298 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 298 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : 299 % 2 = 0) (hc : ¬ Nat.Prime (2 * 299 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 299 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 299 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_300 (he : 300 % 2 = 0) (hc : ¬ Nat.Prime (2 * 300 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 300 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 300 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_301 (he : 301 % 2 = 0) (hc : ¬ Nat.Prime (2 * 301 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 301 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 301 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_302 (he : 302 % 2 = 0) (hc : ¬ Nat.Prime (2 * 302 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 302 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 302 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : 303 % 2 = 0) (hc : ¬ Nat.Prime (2 * 303 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 303 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 303 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_304 (he : 304 % 2 = 0) (hc : ¬ Nat.Prime (2 * 304 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 304 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 304 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : 305 % 2 = 0) (hc : ¬ Nat.Prime (2 * 305 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 305 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 305 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_306 (he : 306 % 2 = 0) (hc : ¬ Nat.Prime (2 * 306 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 306 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 306 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_307 (he : 307 % 2 = 0) (hc : ¬ Nat.Prime (2 * 307 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 307 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 307 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_308 (he : 308 % 2 = 0) (hc : ¬ Nat.Prime (2 * 308 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 308 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 308 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_309 (he : 309 % 2 = 0) (hc : ¬ Nat.Prime (2 * 309 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 309 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 309 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_310 (he : 310 % 2 = 0) (hc : ¬ Nat.Prime (2 * 310 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 310 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 310 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : 311 % 2 = 0) (hc : ¬ Nat.Prime (2 * 311 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 311 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 311 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_312 (he : 312 % 2 = 0) (hc : ¬ Nat.Prime (2 * 312 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 312 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 312 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : 313 % 2 = 0) (hc : ¬ Nat.Prime (2 * 313 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 313 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 313 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_314 (he : 314 % 2 = 0) (hc : ¬ Nat.Prime (2 * 314 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 314 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 314 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : 315 % 2 = 0) (hc : ¬ Nat.Prime (2 * 315 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 315 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 315 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_316 (he : 316 % 2 = 0) (hc : ¬ Nat.Prime (2 * 316 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 316 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 316 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : 317 % 2 = 0) (hc : ¬ Nat.Prime (2 * 317 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 317 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 317 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_318 (he : 318 % 2 = 0) (hc : ¬ Nat.Prime (2 * 318 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 318 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 318 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : 319 % 2 = 0) (hc : ¬ Nat.Prime (2 * 319 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 319 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 319 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_320 (he : 320 % 2 = 0) (hc : ¬ Nat.Prime (2 * 320 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 320 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 320 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_321 (he : 321 % 2 = 0) (hc : ¬ Nat.Prime (2 * 321 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 321 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 321 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_322 (he : 322 % 2 = 0) (hc : ¬ Nat.Prime (2 * 322 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 322 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 322 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : 323 % 2 = 0) (hc : ¬ Nat.Prime (2 * 323 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 323 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 323 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_324 (he : 324 % 2 = 0) (hc : ¬ Nat.Prime (2 * 324 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 324 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 324 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : 325 % 2 = 0) (hc : ¬ Nat.Prime (2 * 325 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 325 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 325 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_326 (he : 326 % 2 = 0) (hc : ¬ Nat.Prime (2 * 326 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 326 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 326 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_327 (he : 327 % 2 = 0) (hc : ¬ Nat.Prime (2 * 327 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 327 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 327 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_328 (he : 328 % 2 = 0) (hc : ¬ Nat.Prime (2 * 328 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 328 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 328 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : 329 % 2 = 0) (hc : ¬ Nat.Prime (2 * 329 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 329 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 329 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_330 (he : 330 % 2 = 0) (hc : ¬ Nat.Prime (2 * 330 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 330 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 330 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_331 (he : 331 % 2 = 0) (hc : ¬ Nat.Prime (2 * 331 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 331 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 331 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_332 (he : 332 % 2 = 0) (hc : ¬ Nat.Prime (2 * 332 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 332 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 332 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : 333 % 2 = 0) (hc : ¬ Nat.Prime (2 * 333 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 333 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 333 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_334 (he : 334 % 2 = 0) (hc : ¬ Nat.Prime (2 * 334 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 334 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 334 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : 335 % 2 = 0) (hc : ¬ Nat.Prime (2 * 335 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 335 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 335 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_336 (he : 336 % 2 = 0) (hc : ¬ Nat.Prime (2 * 336 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 336 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 336 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_337 (he : 337 % 2 = 0) (hc : ¬ Nat.Prime (2 * 337 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 337 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 337 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_338 (he : 338 % 2 = 0) (hc : ¬ Nat.Prime (2 * 338 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 338 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 338 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_339 (he : 339 % 2 = 0) (hc : ¬ Nat.Prime (2 * 339 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 339 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 339 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_340 (he : 340 % 2 = 0) (hc : ¬ Nat.Prime (2 * 340 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 340 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 340 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : 341 % 2 = 0) (hc : ¬ Nat.Prime (2 * 341 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 341 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 341 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_342 (he : 342 % 2 = 0) (hc : ¬ Nat.Prime (2 * 342 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 342 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 342 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : 343 % 2 = 0) (hc : ¬ Nat.Prime (2 * 343 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 343 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 343 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_344 (he : 344 % 2 = 0) (hc : ¬ Nat.Prime (2 * 344 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 344 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 344 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : 345 % 2 = 0) (hc : ¬ Nat.Prime (2 * 345 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 345 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 345 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_346 (he : 346 % 2 = 0) (hc : ¬ Nat.Prime (2 * 346 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 346 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 346 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : 347 % 2 = 0) (hc : ¬ Nat.Prime (2 * 347 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 347 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 347 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_348 (he : 348 % 2 = 0) (hc : ¬ Nat.Prime (2 * 348 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 348 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 348 + k ^ 2) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : 349 % 2 = 0) (hc : ¬ Nat.Prime (2 * 349 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 349 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 349 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_350 (he : 350 % 2 = 0) (hc : ¬ Nat.Prime (2 * 350 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 350 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 350 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_201 he hc
  · exact exists_202 he hc
  · exact exists_203 he hc
  · exact exists_204 he hc
  · exact exists_205 he hc
  · exact exists_206 he hc
  · exact exists_207 he hc
  · exact exists_208 he hc
  · exact exists_209 he hc
  · exact exists_210 he hc
  · exact exists_211 he hc
  · exact exists_212 he hc
  · exact exists_213 he hc
  · exact exists_214 he hc
  · exact exists_215 he hc
  · exact exists_216 he hc
  · exact exists_217 he hc
  · exact exists_218 he hc
  · exact exists_219 he hc
  · exact exists_220 he hc
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_221 he hc
  · exact exists_222 he hc
  · exact exists_223 he hc
  · exact exists_224 he hc
  · exact exists_225 he hc
  · exact exists_226 he hc
  · exact exists_227 he hc
  · exact exists_228 he hc
  · exact exists_229 he hc
  · exact exists_230 he hc
  · exact exists_231 he hc
  · exact exists_232 he hc
  · exact exists_233 he hc
  · exact exists_234 he hc
  · exact exists_235 he hc
  · exact exists_236 he hc
  · exact exists_237 he hc
  · exact exists_238 he hc
  · exact exists_239 he hc
  · exact exists_240 he hc
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_241 he hc
  · exact exists_242 he hc
  · exact exists_243 he hc
  · exact exists_244 he hc
  · exact exists_245 he hc
  · exact exists_246 he hc
  · exact exists_247 he hc
  · exact exists_248 he hc
  · exact exists_249 he hc
  · exact exists_250 he hc
  · exact exists_251 he hc
  · exact exists_252 he hc
  · exact exists_253 he hc
  · exact exists_254 he hc
  · exact exists_255 he hc
  · exact exists_256 he hc
  · exact exists_257 he hc
  · exact exists_258 he hc
  · exact exists_259 he hc
  · exact exists_260 he hc
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_261 he hc
  · exact exists_262 he hc
  · exact exists_263 he hc
  · exact exists_264 he hc
  · exact exists_265 he hc
  · exact exists_266 he hc
  · exact exists_267 he hc
  · exact exists_268 he hc
  · exact exists_269 he hc
  · exact exists_270 he hc
  · exact exists_271 he hc
  · exact exists_272 he hc
  · exact exists_273 he hc
  · exact exists_274 he hc
  · exact exists_275 he hc
  · exact exists_276 he hc
  · exact exists_277 he hc
  · exact exists_278 he hc
  · exact exists_279 he hc
  · exact exists_280 he hc
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_281 he hc
  · exact exists_282 he hc
  · exact exists_283 he hc
  · exact exists_284 he hc
  · exact exists_285 he hc
  · exact exists_286 he hc
  · exact exists_287 he hc
  · exact exists_288 he hc
  · exact exists_289 he hc
  · exact exists_290 he hc
  · exact exists_291 he hc
  · exact exists_292 he hc
  · exact exists_293 he hc
  · exact exists_294 he hc
  · exact exists_295 he hc
  · exact exists_296 he hc
  · exact exists_297 he hc
  · exact exists_298 he hc
  · exact exists_299 he hc
  · exact exists_300 he hc
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_301 he hc
  · exact exists_302 he hc
  · exact exists_303 he hc
  · exact exists_304 he hc
  · exact exists_305 he hc
  · exact exists_306 he hc
  · exact exists_307 he hc
  · exact exists_308 he hc
  · exact exists_309 he hc
  · exact exists_310 he hc
  · exact exists_311 he hc
  · exact exists_312 he hc
  · exact exists_313 he hc
  · exact exists_314 he hc
  · exact exists_315 he hc
  · exact exists_316 he hc
  · exact exists_317 he hc
  · exact exists_318 he hc
  · exact exists_319 he hc
  · exact exists_320 he hc
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_321 he hc
  · exact exists_322 he hc
  · exact exists_323 he hc
  · exact exists_324 he hc
  · exact exists_325 he hc
  · exact exists_326 he hc
  · exact exists_327 he hc
  · exact exists_328 he hc
  · exact exists_329 he hc
  · exact exists_330 he hc
  · exact exists_331 he hc
  · exact exists_332 he hc
  · exact exists_333 he hc
  · exact exists_334 he hc
  · exact exists_335 he hc
  · exact exists_336 he hc
  · exact exists_337 he hc
  · exact exists_338 he hc
  · exact exists_339 he hc
  · exact exists_340 he hc
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_341 he hc
  · exact exists_342 he hc
  · exact exists_343 he hc
  · exact exists_344 he hc
  · exact exists_345 he hc
  · exact exists_346 he hc
  · exact exists_347 he hc
  · exact exists_348 he hc
  · exact exists_349 he hc
  · exact exists_350 he hc

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221) he hc
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) he hc
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) he hc
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) he hc
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301) he hc
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321) he hc
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) he hc
  exact exists_block_341_350 n h341 hN he hc

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN he hc
  exact exists_of_range n hn hN he hc

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hgt he hc
  by_cases hle : n ≤ 350
  · exact h1 n hgt hle he hc
  · exact h2 n (Nat.lt_of_not_ge hle) he hc

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1
