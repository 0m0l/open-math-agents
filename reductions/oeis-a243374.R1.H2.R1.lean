import OMAReductions.R_oeis_a243374_R1
import Mathlib

/-
  Every n with 200 < n ≤ 500 ending in 1,3,7,9 has k > 0 with cat n k and cat k n both prime.
  The leftover is every n > 500.
-/

namespace OMA.R_oeis_a243374_R1_H2_R1

open OMA.S_oeis_a243374

private theorem exists_201 (_ : 201 % 10 = 1 ∨ 201 % 10 = 3 ∨ 201 % 10 = 7 ∨ 201 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 201 k).Prime ∧ (cat k 201).Prime :=
  ⟨1, by norm_num, by rw [show cat 201 1 = 2011 by decide]; norm_num, by rw [show cat 1 201 = 1201 by decide]; norm_num⟩
private theorem exists_202 (hd : 202 % 10 = 1 ∨ 202 % 10 = 3 ∨ 202 % 10 = 7 ∨ 202 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 202 k).Prime ∧ (cat k 202).Prime := by
  omega
private theorem exists_203 (_ : 203 % 10 = 1 ∨ 203 % 10 = 3 ∨ 203 % 10 = 7 ∨ 203 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 203 k).Prime ∧ (cat k 203).Prime :=
  ⟨9, by norm_num, by rw [show cat 203 9 = 2039 by decide]; norm_num, by rw [show cat 9 203 = 9203 by decide]; norm_num⟩
private theorem exists_204 (hd : 204 % 10 = 1 ∨ 204 % 10 = 3 ∨ 204 % 10 = 7 ∨ 204 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 204 k).Prime ∧ (cat k 204).Prime := by
  omega
private theorem exists_205 (hd : 205 % 10 = 1 ∨ 205 % 10 = 3 ∨ 205 % 10 = 7 ∨ 205 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 205 k).Prime ∧ (cat k 205).Prime := by
  omega
private theorem exists_206 (hd : 206 % 10 = 1 ∨ 206 % 10 = 3 ∨ 206 % 10 = 7 ∨ 206 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 206 k).Prime ∧ (cat k 206).Prime := by
  omega
private theorem exists_207 (_ : 207 % 10 = 1 ∨ 207 % 10 = 3 ∨ 207 % 10 = 7 ∨ 207 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 207 k).Prime ∧ (cat k 207).Prime :=
  ⟨17, by norm_num, by rw [show cat 207 17 = 20717 by decide]; norm_num, by rw [show cat 17 207 = 17207 by decide]; norm_num⟩
private theorem exists_208 (hd : 208 % 10 = 1 ∨ 208 % 10 = 3 ∨ 208 % 10 = 7 ∨ 208 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 208 k).Prime ∧ (cat k 208).Prime := by
  omega
private theorem exists_209 (_ : 209 % 10 = 1 ∨ 209 % 10 = 3 ∨ 209 % 10 = 7 ∨ 209 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 209 k).Prime ∧ (cat k 209).Prime :=
  ⟨9, by norm_num, by rw [show cat 209 9 = 2099 by decide]; norm_num, by rw [show cat 9 209 = 9209 by decide]; norm_num⟩
private theorem exists_210 (hd : 210 % 10 = 1 ∨ 210 % 10 = 3 ∨ 210 % 10 = 7 ∨ 210 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 210 k).Prime ∧ (cat k 210).Prime := by
  omega
private theorem exists_211 (_ : 211 % 10 = 1 ∨ 211 % 10 = 3 ∨ 211 % 10 = 7 ∨ 211 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 211 k).Prime ∧ (cat k 211).Prime :=
  ⟨21, by norm_num, by rw [show cat 211 21 = 21121 by decide]; norm_num, by rw [show cat 21 211 = 21211 by decide]; norm_num⟩
private theorem exists_212 (hd : 212 % 10 = 1 ∨ 212 % 10 = 3 ∨ 212 % 10 = 7 ∨ 212 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 212 k).Prime ∧ (cat k 212).Prime := by
  omega
private theorem exists_213 (_ : 213 % 10 = 1 ∨ 213 % 10 = 3 ∨ 213 % 10 = 7 ∨ 213 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 213 k).Prime ∧ (cat k 213).Prime :=
  ⟨1, by norm_num, by rw [show cat 213 1 = 2131 by decide]; norm_num, by rw [show cat 1 213 = 1213 by decide]; norm_num⟩
private theorem exists_214 (hd : 214 % 10 = 1 ∨ 214 % 10 = 3 ∨ 214 % 10 = 7 ∨ 214 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 214 k).Prime ∧ (cat k 214).Prime := by
  omega
private theorem exists_215 (hd : 215 % 10 = 1 ∨ 215 % 10 = 3 ∨ 215 % 10 = 7 ∨ 215 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 215 k).Prime ∧ (cat k 215).Prime := by
  omega
private theorem exists_216 (hd : 216 % 10 = 1 ∨ 216 % 10 = 3 ∨ 216 % 10 = 7 ∨ 216 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 216 k).Prime ∧ (cat k 216).Prime := by
  omega
private theorem exists_217 (_ : 217 % 10 = 1 ∨ 217 % 10 = 3 ∨ 217 % 10 = 7 ∨ 217 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 217 k).Prime ∧ (cat k 217).Prime :=
  ⟨13, by norm_num, by rw [show cat 217 13 = 21713 by decide]; norm_num, by rw [show cat 13 217 = 13217 by decide]; norm_num⟩
private theorem exists_218 (hd : 218 % 10 = 1 ∨ 218 % 10 = 3 ∨ 218 % 10 = 7 ∨ 218 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 218 k).Prime ∧ (cat k 218).Prime := by
  omega
private theorem exists_219 (_ : 219 % 10 = 1 ∨ 219 % 10 = 3 ∨ 219 % 10 = 7 ∨ 219 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 219 k).Prime ∧ (cat k 219).Prime :=
  ⟨169, by norm_num, by rw [show cat 219 169 = 219169 by decide]; norm_num, by rw [show cat 169 219 = 169219 by decide]; norm_num⟩
private theorem exists_220 (hd : 220 % 10 = 1 ∨ 220 % 10 = 3 ∨ 220 % 10 = 7 ∨ 220 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 220 k).Prime ∧ (cat k 220).Prime := by
  omega
private theorem exists_221 (_ : 221 % 10 = 1 ∨ 221 % 10 = 3 ∨ 221 % 10 = 7 ∨ 221 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 221 k).Prime ∧ (cat k 221).Prime :=
  ⟨3, by norm_num, by rw [show cat 221 3 = 2213 by decide]; norm_num, by rw [show cat 3 221 = 3221 by decide]; norm_num⟩
private theorem exists_222 (hd : 222 % 10 = 1 ∨ 222 % 10 = 3 ∨ 222 % 10 = 7 ∨ 222 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 222 k).Prime ∧ (cat k 222).Prime := by
  omega
private theorem exists_223 (_ : 223 % 10 = 1 ∨ 223 % 10 = 3 ∨ 223 % 10 = 7 ∨ 223 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 223 k).Prime ∧ (cat k 223).Prime :=
  ⟨43, by norm_num, by rw [show cat 223 43 = 22343 by decide]; norm_num, by rw [show cat 43 223 = 43223 by decide]; norm_num⟩
private theorem exists_224 (hd : 224 % 10 = 1 ∨ 224 % 10 = 3 ∨ 224 % 10 = 7 ∨ 224 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 224 k).Prime ∧ (cat k 224).Prime := by
  omega
private theorem exists_225 (hd : 225 % 10 = 1 ∨ 225 % 10 = 3 ∨ 225 % 10 = 7 ∨ 225 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 225 k).Prime ∧ (cat k 225).Prime := by
  omega
private theorem exists_226 (hd : 226 % 10 = 1 ∨ 226 % 10 = 3 ∨ 226 % 10 = 7 ∨ 226 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 226 k).Prime ∧ (cat k 226).Prime := by
  omega
private theorem exists_227 (_ : 227 % 10 = 1 ∨ 227 % 10 = 3 ∨ 227 % 10 = 7 ∨ 227 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 227 k).Prime ∧ (cat k 227).Prime :=
  ⟨21, by norm_num, by rw [show cat 227 21 = 22721 by decide]; norm_num, by rw [show cat 21 227 = 21227 by decide]; norm_num⟩
private theorem exists_228 (hd : 228 % 10 = 1 ∨ 228 % 10 = 3 ∨ 228 % 10 = 7 ∨ 228 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 228 k).Prime ∧ (cat k 228).Prime := by
  omega
private theorem exists_229 (_ : 229 % 10 = 1 ∨ 229 % 10 = 3 ∨ 229 % 10 = 7 ∨ 229 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 229 k).Prime ∧ (cat k 229).Prime :=
  ⟨3, by norm_num, by rw [show cat 229 3 = 2293 by decide]; norm_num, by rw [show cat 3 229 = 3229 by decide]; norm_num⟩
private theorem exists_230 (hd : 230 % 10 = 1 ∨ 230 % 10 = 3 ∨ 230 % 10 = 7 ∨ 230 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 230 k).Prime ∧ (cat k 230).Prime := by
  omega
private theorem exists_231 (_ : 231 % 10 = 1 ∨ 231 % 10 = 3 ∨ 231 % 10 = 7 ∨ 231 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 231 k).Prime ∧ (cat k 231).Prime :=
  ⟨1, by norm_num, by rw [show cat 231 1 = 2311 by decide]; norm_num, by rw [show cat 1 231 = 1231 by decide]; norm_num⟩
private theorem exists_232 (hd : 232 % 10 = 1 ∨ 232 % 10 = 3 ∨ 232 % 10 = 7 ∨ 232 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 232 k).Prime ∧ (cat k 232).Prime := by
  omega
private theorem exists_233 (_ : 233 % 10 = 1 ∨ 233 % 10 = 3 ∨ 233 % 10 = 7 ∨ 233 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 233 k).Prime ∧ (cat k 233).Prime :=
  ⟨39, by norm_num, by rw [show cat 233 39 = 23339 by decide]; norm_num, by rw [show cat 39 233 = 39233 by decide]; norm_num⟩
private theorem exists_234 (hd : 234 % 10 = 1 ∨ 234 % 10 = 3 ∨ 234 % 10 = 7 ∨ 234 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 234 k).Prime ∧ (cat k 234).Prime := by
  omega
private theorem exists_235 (hd : 235 % 10 = 1 ∨ 235 % 10 = 3 ∨ 235 % 10 = 7 ∨ 235 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 235 k).Prime ∧ (cat k 235).Prime := by
  omega
private theorem exists_236 (hd : 236 % 10 = 1 ∨ 236 % 10 = 3 ∨ 236 % 10 = 7 ∨ 236 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 236 k).Prime ∧ (cat k 236).Prime := by
  omega
private theorem exists_237 (_ : 237 % 10 = 1 ∨ 237 % 10 = 3 ∨ 237 % 10 = 7 ∨ 237 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 237 k).Prime ∧ (cat k 237).Prime :=
  ⟨1, by norm_num, by rw [show cat 237 1 = 2371 by decide]; norm_num, by rw [show cat 1 237 = 1237 by decide]; norm_num⟩
private theorem exists_238 (hd : 238 % 10 = 1 ∨ 238 % 10 = 3 ∨ 238 % 10 = 7 ∨ 238 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 238 k).Prime ∧ (cat k 238).Prime := by
  omega
private theorem exists_239 (_ : 239 % 10 = 1 ∨ 239 % 10 = 3 ∨ 239 % 10 = 7 ∨ 239 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 239 k).Prime ∧ (cat k 239).Prime :=
  ⟨9, by norm_num, by rw [show cat 239 9 = 2399 by decide]; norm_num, by rw [show cat 9 239 = 9239 by decide]; norm_num⟩
private theorem exists_240 (hd : 240 % 10 = 1 ∨ 240 % 10 = 3 ∨ 240 % 10 = 7 ∨ 240 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 240 k).Prime ∧ (cat k 240).Prime := by
  omega
private theorem exists_241 (_ : 241 % 10 = 1 ∨ 241 % 10 = 3 ∨ 241 % 10 = 7 ∨ 241 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 241 k).Prime ∧ (cat k 241).Prime :=
  ⟨13, by norm_num, by rw [show cat 241 13 = 24113 by decide]; norm_num, by rw [show cat 13 241 = 13241 by decide]; norm_num⟩
private theorem exists_242 (hd : 242 % 10 = 1 ∨ 242 % 10 = 3 ∨ 242 % 10 = 7 ∨ 242 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 242 k).Prime ∧ (cat k 242).Prime := by
  omega
private theorem exists_243 (_ : 243 % 10 = 1 ∨ 243 % 10 = 3 ∨ 243 % 10 = 7 ∨ 243 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 243 k).Prime ∧ (cat k 243).Prime :=
  ⟨7, by norm_num, by rw [show cat 243 7 = 2437 by decide]; norm_num, by rw [show cat 7 243 = 7243 by decide]; norm_num⟩
private theorem exists_244 (hd : 244 % 10 = 1 ∨ 244 % 10 = 3 ∨ 244 % 10 = 7 ∨ 244 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 244 k).Prime ∧ (cat k 244).Prime := by
  omega
private theorem exists_245 (hd : 245 % 10 = 1 ∨ 245 % 10 = 3 ∨ 245 % 10 = 7 ∨ 245 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 245 k).Prime ∧ (cat k 245).Prime := by
  omega
private theorem exists_246 (hd : 246 % 10 = 1 ∨ 246 % 10 = 3 ∨ 246 % 10 = 7 ∨ 246 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 246 k).Prime ∧ (cat k 246).Prime := by
  omega
private theorem exists_247 (_ : 247 % 10 = 1 ∨ 247 % 10 = 3 ∨ 247 % 10 = 7 ∨ 247 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 247 k).Prime ∧ (cat k 247).Prime :=
  ⟨7, by norm_num, by rw [show cat 247 7 = 2477 by decide]; norm_num, by rw [show cat 7 247 = 7247 by decide]; norm_num⟩
private theorem exists_248 (hd : 248 % 10 = 1 ∨ 248 % 10 = 3 ∨ 248 % 10 = 7 ∨ 248 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 248 k).Prime ∧ (cat k 248).Prime := by
  omega
private theorem exists_249 (_ : 249 % 10 = 1 ∨ 249 % 10 = 3 ∨ 249 % 10 = 7 ∨ 249 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 249 k).Prime ∧ (cat k 249).Prime :=
  ⟨19, by norm_num, by rw [show cat 249 19 = 24919 by decide]; norm_num, by rw [show cat 19 249 = 19249 by decide]; norm_num⟩
private theorem exists_250 (hd : 250 % 10 = 1 ∨ 250 % 10 = 3 ∨ 250 % 10 = 7 ∨ 250 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 250 k).Prime ∧ (cat k 250).Prime := by
  omega
private theorem exists_251 (_ : 251 % 10 = 1 ∨ 251 % 10 = 3 ∨ 251 % 10 = 7 ∨ 251 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 251 k).Prime ∧ (cat k 251).Prime :=
  ⟨11, by norm_num, by rw [show cat 251 11 = 25111 by decide]; norm_num, by rw [show cat 11 251 = 11251 by decide]; norm_num⟩
private theorem exists_252 (hd : 252 % 10 = 1 ∨ 252 % 10 = 3 ∨ 252 % 10 = 7 ∨ 252 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 252 k).Prime ∧ (cat k 252).Prime := by
  omega
private theorem exists_253 (_ : 253 % 10 = 1 ∨ 253 % 10 = 3 ∨ 253 % 10 = 7 ∨ 253 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 253 k).Prime ∧ (cat k 253).Prime :=
  ⟨49, by norm_num, by rw [show cat 253 49 = 25349 by decide]; norm_num, by rw [show cat 49 253 = 49253 by decide]; norm_num⟩
private theorem exists_254 (hd : 254 % 10 = 1 ∨ 254 % 10 = 3 ∨ 254 % 10 = 7 ∨ 254 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 254 k).Prime ∧ (cat k 254).Prime := by
  omega
private theorem exists_255 (hd : 255 % 10 = 1 ∨ 255 % 10 = 3 ∨ 255 % 10 = 7 ∨ 255 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 255 k).Prime ∧ (cat k 255).Prime := by
  omega
private theorem exists_256 (hd : 256 % 10 = 1 ∨ 256 % 10 = 3 ∨ 256 % 10 = 7 ∨ 256 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 256 k).Prime ∧ (cat k 256).Prime := by
  omega
private theorem exists_257 (_ : 257 % 10 = 1 ∨ 257 % 10 = 3 ∨ 257 % 10 = 7 ∨ 257 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 257 k).Prime ∧ (cat k 257).Prime :=
  ⟨9, by norm_num, by rw [show cat 257 9 = 2579 by decide]; norm_num, by rw [show cat 9 257 = 9257 by decide]; norm_num⟩
private theorem exists_258 (hd : 258 % 10 = 1 ∨ 258 % 10 = 3 ∨ 258 % 10 = 7 ∨ 258 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 258 k).Prime ∧ (cat k 258).Prime := by
  omega
private theorem exists_259 (_ : 259 % 10 = 1 ∨ 259 % 10 = 3 ∨ 259 % 10 = 7 ∨ 259 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 259 k).Prime ∧ (cat k 259).Prime :=
  ⟨1, by norm_num, by rw [show cat 259 1 = 2591 by decide]; norm_num, by rw [show cat 1 259 = 1259 by decide]; norm_num⟩
private theorem exists_260 (hd : 260 % 10 = 1 ∨ 260 % 10 = 3 ∨ 260 % 10 = 7 ∨ 260 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 260 k).Prime ∧ (cat k 260).Prime := by
  omega
private theorem exists_261 (_ : 261 % 10 = 1 ∨ 261 % 10 = 3 ∨ 261 % 10 = 7 ∨ 261 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 261 k).Prime ∧ (cat k 261).Prime :=
  ⟨11, by norm_num, by rw [show cat 261 11 = 26111 by decide]; norm_num, by rw [show cat 11 261 = 11261 by decide]; norm_num⟩
private theorem exists_262 (hd : 262 % 10 = 1 ∨ 262 % 10 = 3 ∨ 262 % 10 = 7 ∨ 262 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 262 k).Prime ∧ (cat k 262).Prime := by
  omega
private theorem exists_263 (_ : 263 % 10 = 1 ∨ 263 % 10 = 3 ∨ 263 % 10 = 7 ∨ 263 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 263 k).Prime ∧ (cat k 263).Prime :=
  ⟨71, by norm_num, by rw [show cat 263 71 = 26371 by decide]; norm_num, by rw [show cat 71 263 = 71263 by decide]; norm_num⟩
private theorem exists_264 (hd : 264 % 10 = 1 ∨ 264 % 10 = 3 ∨ 264 % 10 = 7 ∨ 264 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 264 k).Prime ∧ (cat k 264).Prime := by
  omega
private theorem exists_265 (hd : 265 % 10 = 1 ∨ 265 % 10 = 3 ∨ 265 % 10 = 7 ∨ 265 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 265 k).Prime ∧ (cat k 265).Prime := by
  omega
private theorem exists_266 (hd : 266 % 10 = 1 ∨ 266 % 10 = 3 ∨ 266 % 10 = 7 ∨ 266 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 266 k).Prime ∧ (cat k 266).Prime := by
  omega
private theorem exists_267 (_ : 267 % 10 = 1 ∨ 267 % 10 = 3 ∨ 267 % 10 = 7 ∨ 267 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 267 k).Prime ∧ (cat k 267).Prime :=
  ⟨13, by norm_num, by rw [show cat 267 13 = 26713 by decide]; norm_num, by rw [show cat 13 267 = 13267 by decide]; norm_num⟩
private theorem exists_268 (hd : 268 % 10 = 1 ∨ 268 % 10 = 3 ∨ 268 % 10 = 7 ∨ 268 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 268 k).Prime ∧ (cat k 268).Prime := by
  omega
private theorem exists_269 (_ : 269 % 10 = 1 ∨ 269 % 10 = 3 ∨ 269 % 10 = 7 ∨ 269 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 269 k).Prime ∧ (cat k 269).Prime :=
  ⟨21, by norm_num, by rw [show cat 269 21 = 26921 by decide]; norm_num, by rw [show cat 21 269 = 21269 by decide]; norm_num⟩
private theorem exists_270 (hd : 270 % 10 = 1 ∨ 270 % 10 = 3 ∨ 270 % 10 = 7 ∨ 270 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 270 k).Prime ∧ (cat k 270).Prime := by
  omega
private theorem exists_271 (_ : 271 % 10 = 1 ∨ 271 % 10 = 3 ∨ 271 % 10 = 7 ∨ 271 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 271 k).Prime ∧ (cat k 271).Prime :=
  ⟨3, by norm_num, by rw [show cat 271 3 = 2713 by decide]; norm_num, by rw [show cat 3 271 = 3271 by decide]; norm_num⟩
private theorem exists_272 (hd : 272 % 10 = 1 ∨ 272 % 10 = 3 ∨ 272 % 10 = 7 ∨ 272 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 272 k).Prime ∧ (cat k 272).Prime := by
  omega
private theorem exists_273 (_ : 273 % 10 = 1 ∨ 273 % 10 = 3 ∨ 273 % 10 = 7 ∨ 273 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 273 k).Prime ∧ (cat k 273).Prime :=
  ⟨37, by norm_num, by rw [show cat 273 37 = 27337 by decide]; norm_num, by rw [show cat 37 273 = 37273 by decide]; norm_num⟩
private theorem exists_274 (hd : 274 % 10 = 1 ∨ 274 % 10 = 3 ∨ 274 % 10 = 7 ∨ 274 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 274 k).Prime ∧ (cat k 274).Prime := by
  omega
private theorem exists_275 (hd : 275 % 10 = 1 ∨ 275 % 10 = 3 ∨ 275 % 10 = 7 ∨ 275 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 275 k).Prime ∧ (cat k 275).Prime := by
  omega
private theorem exists_276 (hd : 276 % 10 = 1 ∨ 276 % 10 = 3 ∨ 276 % 10 = 7 ∨ 276 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 276 k).Prime ∧ (cat k 276).Prime := by
  omega
private theorem exists_277 (_ : 277 % 10 = 1 ∨ 277 % 10 = 3 ∨ 277 % 10 = 7 ∨ 277 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 277 k).Prime ∧ (cat k 277).Prime :=
  ⟨37, by norm_num, by rw [show cat 277 37 = 27737 by decide]; norm_num, by rw [show cat 37 277 = 37277 by decide]; norm_num⟩
private theorem exists_278 (hd : 278 % 10 = 1 ∨ 278 % 10 = 3 ∨ 278 % 10 = 7 ∨ 278 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 278 k).Prime ∧ (cat k 278).Prime := by
  omega
private theorem exists_279 (_ : 279 % 10 = 1 ∨ 279 % 10 = 3 ∨ 279 % 10 = 7 ∨ 279 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 279 k).Prime ∧ (cat k 279).Prime :=
  ⟨1, by norm_num, by rw [show cat 279 1 = 2791 by decide]; norm_num, by rw [show cat 1 279 = 1279 by decide]; norm_num⟩
private theorem exists_280 (hd : 280 % 10 = 1 ∨ 280 % 10 = 3 ∨ 280 % 10 = 7 ∨ 280 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 280 k).Prime ∧ (cat k 280).Prime := by
  omega
private theorem exists_281 (_ : 281 % 10 = 1 ∨ 281 % 10 = 3 ∨ 281 % 10 = 7 ∨ 281 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 281 k).Prime ∧ (cat k 281).Prime :=
  ⟨9, by norm_num, by rw [show cat 281 9 = 2819 by decide]; norm_num, by rw [show cat 9 281 = 9281 by decide]; norm_num⟩
private theorem exists_282 (hd : 282 % 10 = 1 ∨ 282 % 10 = 3 ∨ 282 % 10 = 7 ∨ 282 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 282 k).Prime ∧ (cat k 282).Prime := by
  omega
private theorem exists_283 (_ : 283 % 10 = 1 ∨ 283 % 10 = 3 ∨ 283 % 10 = 7 ∨ 283 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 283 k).Prime ∧ (cat k 283).Prime :=
  ⟨7, by norm_num, by rw [show cat 283 7 = 2837 by decide]; norm_num, by rw [show cat 7 283 = 7283 by decide]; norm_num⟩
private theorem exists_284 (hd : 284 % 10 = 1 ∨ 284 % 10 = 3 ∨ 284 % 10 = 7 ∨ 284 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 284 k).Prime ∧ (cat k 284).Prime := by
  omega
private theorem exists_285 (hd : 285 % 10 = 1 ∨ 285 % 10 = 3 ∨ 285 % 10 = 7 ∨ 285 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 285 k).Prime ∧ (cat k 285).Prime := by
  omega
private theorem exists_286 (hd : 286 % 10 = 1 ∨ 286 % 10 = 3 ∨ 286 % 10 = 7 ∨ 286 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 286 k).Prime ∧ (cat k 286).Prime := by
  omega
private theorem exists_287 (_ : 287 % 10 = 1 ∨ 287 % 10 = 3 ∨ 287 % 10 = 7 ∨ 287 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 287 k).Prime ∧ (cat k 287).Prime :=
  ⟨11, by norm_num, by rw [show cat 287 11 = 28711 by decide]; norm_num, by rw [show cat 11 287 = 11287 by decide]; norm_num⟩
private theorem exists_288 (hd : 288 % 10 = 1 ∨ 288 % 10 = 3 ∨ 288 % 10 = 7 ∨ 288 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 288 k).Prime ∧ (cat k 288).Prime := by
  omega
private theorem exists_289 (_ : 289 % 10 = 1 ∨ 289 % 10 = 3 ∨ 289 % 10 = 7 ∨ 289 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 289 k).Prime ∧ (cat k 289).Prime :=
  ⟨33, by norm_num, by rw [show cat 289 33 = 28933 by decide]; norm_num, by rw [show cat 33 289 = 33289 by decide]; norm_num⟩
private theorem exists_290 (hd : 290 % 10 = 1 ∨ 290 % 10 = 3 ∨ 290 % 10 = 7 ∨ 290 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 290 k).Prime ∧ (cat k 290).Prime := by
  omega
private theorem exists_291 (_ : 291 % 10 = 1 ∨ 291 % 10 = 3 ∨ 291 % 10 = 7 ∨ 291 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 291 k).Prime ∧ (cat k 291).Prime :=
  ⟨23, by norm_num, by rw [show cat 291 23 = 29123 by decide]; norm_num, by rw [show cat 23 291 = 23291 by decide]; norm_num⟩
private theorem exists_292 (hd : 292 % 10 = 1 ∨ 292 % 10 = 3 ∨ 292 % 10 = 7 ∨ 292 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 292 k).Prime ∧ (cat k 292).Prime := by
  omega
private theorem exists_293 (_ : 293 % 10 = 1 ∨ 293 % 10 = 3 ∨ 293 % 10 = 7 ∨ 293 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 293 k).Prime ∧ (cat k 293).Prime :=
  ⟨9, by norm_num, by rw [show cat 293 9 = 2939 by decide]; norm_num, by rw [show cat 9 293 = 9293 by decide]; norm_num⟩
private theorem exists_294 (hd : 294 % 10 = 1 ∨ 294 % 10 = 3 ∨ 294 % 10 = 7 ∨ 294 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 294 k).Prime ∧ (cat k 294).Prime := by
  omega
private theorem exists_295 (hd : 295 % 10 = 1 ∨ 295 % 10 = 3 ∨ 295 % 10 = 7 ∨ 295 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 295 k).Prime ∧ (cat k 295).Prime := by
  omega
private theorem exists_296 (hd : 296 % 10 = 1 ∨ 296 % 10 = 3 ∨ 296 % 10 = 7 ∨ 296 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 296 k).Prime ∧ (cat k 296).Prime := by
  omega
private theorem exists_297 (_ : 297 % 10 = 1 ∨ 297 % 10 = 3 ∨ 297 % 10 = 7 ∨ 297 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 297 k).Prime ∧ (cat k 297).Prime :=
  ⟨1, by norm_num, by rw [show cat 297 1 = 2971 by decide]; norm_num, by rw [show cat 1 297 = 1297 by decide]; norm_num⟩
private theorem exists_298 (hd : 298 % 10 = 1 ∨ 298 % 10 = 3 ∨ 298 % 10 = 7 ∨ 298 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 298 k).Prime ∧ (cat k 298).Prime := by
  omega
private theorem exists_299 (_ : 299 % 10 = 1 ∨ 299 % 10 = 3 ∨ 299 % 10 = 7 ∨ 299 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 299 k).Prime ∧ (cat k 299).Prime :=
  ⟨17, by norm_num, by rw [show cat 299 17 = 29917 by decide]; norm_num, by rw [show cat 17 299 = 17299 by decide]; norm_num⟩
private theorem exists_300 (hd : 300 % 10 = 1 ∨ 300 % 10 = 3 ∨ 300 % 10 = 7 ∨ 300 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 300 k).Prime ∧ (cat k 300).Prime := by
  omega
private theorem exists_301 (_ : 301 % 10 = 1 ∨ 301 % 10 = 3 ∨ 301 % 10 = 7 ∨ 301 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 301 k).Prime ∧ (cat k 301).Prime :=
  ⟨1, by norm_num, by rw [show cat 301 1 = 3011 by decide]; norm_num, by rw [show cat 1 301 = 1301 by decide]; norm_num⟩
private theorem exists_302 (hd : 302 % 10 = 1 ∨ 302 % 10 = 3 ∨ 302 % 10 = 7 ∨ 302 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 302 k).Prime ∧ (cat k 302).Prime := by
  omega
private theorem exists_303 (_ : 303 % 10 = 1 ∨ 303 % 10 = 3 ∨ 303 % 10 = 7 ∨ 303 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 303 k).Prime ∧ (cat k 303).Prime :=
  ⟨47, by norm_num, by rw [show cat 303 47 = 30347 by decide]; norm_num, by rw [show cat 47 303 = 47303 by decide]; norm_num⟩
private theorem exists_304 (hd : 304 % 10 = 1 ∨ 304 % 10 = 3 ∨ 304 % 10 = 7 ∨ 304 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 304 k).Prime ∧ (cat k 304).Prime := by
  omega
private theorem exists_305 (hd : 305 % 10 = 1 ∨ 305 % 10 = 3 ∨ 305 % 10 = 7 ∨ 305 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 305 k).Prime ∧ (cat k 305).Prime := by
  omega
private theorem exists_306 (hd : 306 % 10 = 1 ∨ 306 % 10 = 3 ∨ 306 % 10 = 7 ∨ 306 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 306 k).Prime ∧ (cat k 306).Prime := by
  omega
private theorem exists_307 (_ : 307 % 10 = 1 ∨ 307 % 10 = 3 ∨ 307 % 10 = 7 ∨ 307 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 307 k).Prime ∧ (cat k 307).Prime :=
  ⟨81, by norm_num, by rw [show cat 307 81 = 30781 by decide]; norm_num, by rw [show cat 81 307 = 81307 by decide]; norm_num⟩
private theorem exists_308 (hd : 308 % 10 = 1 ∨ 308 % 10 = 3 ∨ 308 % 10 = 7 ∨ 308 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 308 k).Prime ∧ (cat k 308).Prime := by
  omega
private theorem exists_309 (_ : 309 % 10 = 1 ∨ 309 % 10 = 3 ∨ 309 % 10 = 7 ∨ 309 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 309 k).Prime ∧ (cat k 309).Prime :=
  ⟨37, by norm_num, by rw [show cat 309 37 = 30937 by decide]; norm_num, by rw [show cat 37 309 = 37309 by decide]; norm_num⟩
private theorem exists_310 (hd : 310 % 10 = 1 ∨ 310 % 10 = 3 ∨ 310 % 10 = 7 ∨ 310 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 310 k).Prime ∧ (cat k 310).Prime := by
  omega
private theorem exists_311 (_ : 311 % 10 = 1 ∨ 311 % 10 = 3 ∨ 311 % 10 = 7 ∨ 311 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 311 k).Prime ∧ (cat k 311).Prime :=
  ⟨9, by norm_num, by rw [show cat 311 9 = 3119 by decide]; norm_num, by rw [show cat 9 311 = 9311 by decide]; norm_num⟩
private theorem exists_312 (hd : 312 % 10 = 1 ∨ 312 % 10 = 3 ∨ 312 % 10 = 7 ∨ 312 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 312 k).Prime ∧ (cat k 312).Prime := by
  omega
private theorem exists_313 (_ : 313 % 10 = 1 ∨ 313 % 10 = 3 ∨ 313 % 10 = 7 ∨ 313 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 313 k).Prime ∧ (cat k 313).Prime :=
  ⟨21, by norm_num, by rw [show cat 313 21 = 31321 by decide]; norm_num, by rw [show cat 21 313 = 21313 by decide]; norm_num⟩
private theorem exists_314 (hd : 314 % 10 = 1 ∨ 314 % 10 = 3 ∨ 314 % 10 = 7 ∨ 314 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 314 k).Prime ∧ (cat k 314).Prime := by
  omega
private theorem exists_315 (hd : 315 % 10 = 1 ∨ 315 % 10 = 3 ∨ 315 % 10 = 7 ∨ 315 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 315 k).Prime ∧ (cat k 315).Prime := by
  omega
private theorem exists_316 (hd : 316 % 10 = 1 ∨ 316 % 10 = 3 ∨ 316 % 10 = 7 ∨ 316 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 316 k).Prime ∧ (cat k 316).Prime := by
  omega
private theorem exists_317 (_ : 317 % 10 = 1 ∨ 317 % 10 = 3 ∨ 317 % 10 = 7 ∨ 317 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 317 k).Prime ∧ (cat k 317).Prime :=
  ⟨21, by norm_num, by rw [show cat 317 21 = 31721 by decide]; norm_num, by rw [show cat 21 317 = 21317 by decide]; norm_num⟩
private theorem exists_318 (hd : 318 % 10 = 1 ∨ 318 % 10 = 3 ∨ 318 % 10 = 7 ∨ 318 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 318 k).Prime ∧ (cat k 318).Prime := by
  omega
private theorem exists_319 (_ : 319 % 10 = 1 ∨ 319 % 10 = 3 ∨ 319 % 10 = 7 ∨ 319 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 319 k).Prime ∧ (cat k 319).Prime :=
  ⟨1, by norm_num, by rw [show cat 319 1 = 3191 by decide]; norm_num, by rw [show cat 1 319 = 1319 by decide]; norm_num⟩
private theorem exists_320 (hd : 320 % 10 = 1 ∨ 320 % 10 = 3 ∨ 320 % 10 = 7 ∨ 320 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 320 k).Prime ∧ (cat k 320).Prime := by
  omega
private theorem exists_321 (_ : 321 % 10 = 1 ∨ 321 % 10 = 3 ∨ 321 % 10 = 7 ∨ 321 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 321 k).Prime ∧ (cat k 321).Prime :=
  ⟨7, by norm_num, by rw [show cat 321 7 = 3217 by decide]; norm_num, by rw [show cat 7 321 = 7321 by decide]; norm_num⟩
private theorem exists_322 (hd : 322 % 10 = 1 ∨ 322 % 10 = 3 ∨ 322 % 10 = 7 ∨ 322 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 322 k).Prime ∧ (cat k 322).Prime := by
  omega
private theorem exists_323 (_ : 323 % 10 = 1 ∨ 323 % 10 = 3 ∨ 323 % 10 = 7 ∨ 323 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 323 k).Prime ∧ (cat k 323).Prime :=
  ⟨21, by norm_num, by rw [show cat 323 21 = 32321 by decide]; norm_num, by rw [show cat 21 323 = 21323 by decide]; norm_num⟩
private theorem exists_324 (hd : 324 % 10 = 1 ∨ 324 % 10 = 3 ∨ 324 % 10 = 7 ∨ 324 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 324 k).Prime ∧ (cat k 324).Prime := by
  omega
private theorem exists_325 (hd : 325 % 10 = 1 ∨ 325 % 10 = 3 ∨ 325 % 10 = 7 ∨ 325 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 325 k).Prime ∧ (cat k 325).Prime := by
  omega
private theorem exists_326 (hd : 326 % 10 = 1 ∨ 326 % 10 = 3 ∨ 326 % 10 = 7 ∨ 326 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 326 k).Prime ∧ (cat k 326).Prime := by
  omega
private theorem exists_327 (_ : 327 % 10 = 1 ∨ 327 % 10 = 3 ∨ 327 % 10 = 7 ∨ 327 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 327 k).Prime ∧ (cat k 327).Prime :=
  ⟨1, by norm_num, by rw [show cat 327 1 = 3271 by decide]; norm_num, by rw [show cat 1 327 = 1327 by decide]; norm_num⟩
private theorem exists_328 (hd : 328 % 10 = 1 ∨ 328 % 10 = 3 ∨ 328 % 10 = 7 ∨ 328 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 328 k).Prime ∧ (cat k 328).Prime := by
  omega
private theorem exists_329 (_ : 329 % 10 = 1 ∨ 329 % 10 = 3 ∨ 329 % 10 = 7 ∨ 329 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 329 k).Prime ∧ (cat k 329).Prime :=
  ⟨11, by norm_num, by rw [show cat 329 11 = 32911 by decide]; norm_num, by rw [show cat 11 329 = 11329 by decide]; norm_num⟩
private theorem exists_330 (hd : 330 % 10 = 1 ∨ 330 % 10 = 3 ∨ 330 % 10 = 7 ∨ 330 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 330 k).Prime ∧ (cat k 330).Prime := by
  omega
private theorem exists_331 (_ : 331 % 10 = 1 ∨ 331 % 10 = 3 ∨ 331 % 10 = 7 ∨ 331 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 331 k).Prime ∧ (cat k 331).Prime :=
  ⟨3, by norm_num, by rw [show cat 331 3 = 3313 by decide]; norm_num, by rw [show cat 3 331 = 3331 by decide]; norm_num⟩
private theorem exists_332 (hd : 332 % 10 = 1 ∨ 332 % 10 = 3 ∨ 332 % 10 = 7 ∨ 332 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 332 k).Prime ∧ (cat k 332).Prime := by
  omega
private theorem exists_333 (_ : 333 % 10 = 1 ∨ 333 % 10 = 3 ∨ 333 % 10 = 7 ∨ 333 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 333 k).Prime ∧ (cat k 333).Prime :=
  ⟨17, by norm_num, by rw [show cat 333 17 = 33317 by decide]; norm_num, by rw [show cat 17 333 = 17333 by decide]; norm_num⟩
private theorem exists_334 (hd : 334 % 10 = 1 ∨ 334 % 10 = 3 ∨ 334 % 10 = 7 ∨ 334 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 334 k).Prime ∧ (cat k 334).Prime := by
  omega
private theorem exists_335 (hd : 335 % 10 = 1 ∨ 335 % 10 = 3 ∨ 335 % 10 = 7 ∨ 335 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 335 k).Prime ∧ (cat k 335).Prime := by
  omega
private theorem exists_336 (hd : 336 % 10 = 1 ∨ 336 % 10 = 3 ∨ 336 % 10 = 7 ∨ 336 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 336 k).Prime ∧ (cat k 336).Prime := by
  omega
private theorem exists_337 (_ : 337 % 10 = 1 ∨ 337 % 10 = 3 ∨ 337 % 10 = 7 ∨ 337 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 337 k).Prime ∧ (cat k 337).Prime :=
  ⟨13, by norm_num, by rw [show cat 337 13 = 33713 by decide]; norm_num, by rw [show cat 13 337 = 13337 by decide]; norm_num⟩
private theorem exists_338 (hd : 338 % 10 = 1 ∨ 338 % 10 = 3 ∨ 338 % 10 = 7 ∨ 338 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 338 k).Prime ∧ (cat k 338).Prime := by
  omega
private theorem exists_339 (_ : 339 % 10 = 1 ∨ 339 % 10 = 3 ∨ 339 % 10 = 7 ∨ 339 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 339 k).Prime ∧ (cat k 339).Prime :=
  ⟨23, by norm_num, by rw [show cat 339 23 = 33923 by decide]; norm_num, by rw [show cat 23 339 = 23339 by decide]; norm_num⟩
private theorem exists_340 (hd : 340 % 10 = 1 ∨ 340 % 10 = 3 ∨ 340 % 10 = 7 ∨ 340 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 340 k).Prime ∧ (cat k 340).Prime := by
  omega
private theorem exists_341 (_ : 341 % 10 = 1 ∨ 341 % 10 = 3 ∨ 341 % 10 = 7 ∨ 341 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 341 k).Prime ∧ (cat k 341).Prime :=
  ⟨41, by norm_num, by rw [show cat 341 41 = 34141 by decide]; norm_num, by rw [show cat 41 341 = 41341 by decide]; norm_num⟩
private theorem exists_342 (hd : 342 % 10 = 1 ∨ 342 % 10 = 3 ∨ 342 % 10 = 7 ∨ 342 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 342 k).Prime ∧ (cat k 342).Prime := by
  omega
private theorem exists_343 (_ : 343 % 10 = 1 ∨ 343 % 10 = 3 ∨ 343 % 10 = 7 ∨ 343 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 343 k).Prime ∧ (cat k 343).Prime :=
  ⟨3, by norm_num, by rw [show cat 343 3 = 3433 by decide]; norm_num, by rw [show cat 3 343 = 3343 by decide]; norm_num⟩
private theorem exists_344 (hd : 344 % 10 = 1 ∨ 344 % 10 = 3 ∨ 344 % 10 = 7 ∨ 344 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 344 k).Prime ∧ (cat k 344).Prime := by
  omega
private theorem exists_345 (hd : 345 % 10 = 1 ∨ 345 % 10 = 3 ∨ 345 % 10 = 7 ∨ 345 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 345 k).Prime ∧ (cat k 345).Prime := by
  omega
private theorem exists_346 (hd : 346 % 10 = 1 ∨ 346 % 10 = 3 ∨ 346 % 10 = 7 ∨ 346 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 346 k).Prime ∧ (cat k 346).Prime := by
  omega
private theorem exists_347 (_ : 347 % 10 = 1 ∨ 347 % 10 = 3 ∨ 347 % 10 = 7 ∨ 347 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 347 k).Prime ∧ (cat k 347).Prime :=
  ⟨21, by norm_num, by rw [show cat 347 21 = 34721 by decide]; norm_num, by rw [show cat 21 347 = 21347 by decide]; norm_num⟩
private theorem exists_348 (hd : 348 % 10 = 1 ∨ 348 % 10 = 3 ∨ 348 % 10 = 7 ∨ 348 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 348 k).Prime ∧ (cat k 348).Prime := by
  omega
private theorem exists_349 (_ : 349 % 10 = 1 ∨ 349 % 10 = 3 ∨ 349 % 10 = 7 ∨ 349 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 349 k).Prime ∧ (cat k 349).Prime :=
  ⟨9, by norm_num, by rw [show cat 349 9 = 3499 by decide]; norm_num, by rw [show cat 9 349 = 9349 by decide]; norm_num⟩
private theorem exists_350 (hd : 350 % 10 = 1 ∨ 350 % 10 = 3 ∨ 350 % 10 = 7 ∨ 350 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 350 k).Prime ∧ (cat k 350).Prime := by
  omega
private theorem exists_351 (_ : 351 % 10 = 1 ∨ 351 % 10 = 3 ∨ 351 % 10 = 7 ∨ 351 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 351 k).Prime ∧ (cat k 351).Prime :=
  ⟨7, by norm_num, by rw [show cat 351 7 = 3517 by decide]; norm_num, by rw [show cat 7 351 = 7351 by decide]; norm_num⟩
private theorem exists_352 (hd : 352 % 10 = 1 ∨ 352 % 10 = 3 ∨ 352 % 10 = 7 ∨ 352 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 352 k).Prime ∧ (cat k 352).Prime := by
  omega
private theorem exists_353 (_ : 353 % 10 = 1 ∨ 353 % 10 = 3 ∨ 353 % 10 = 7 ∨ 353 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 353 k).Prime ∧ (cat k 353).Prime :=
  ⟨11, by norm_num, by rw [show cat 353 11 = 35311 by decide]; norm_num, by rw [show cat 11 353 = 11353 by decide]; norm_num⟩
private theorem exists_354 (hd : 354 % 10 = 1 ∨ 354 % 10 = 3 ∨ 354 % 10 = 7 ∨ 354 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 354 k).Prime ∧ (cat k 354).Prime := by
  omega
private theorem exists_355 (hd : 355 % 10 = 1 ∨ 355 % 10 = 3 ∨ 355 % 10 = 7 ∨ 355 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 355 k).Prime ∧ (cat k 355).Prime := by
  omega
private theorem exists_356 (hd : 356 % 10 = 1 ∨ 356 % 10 = 3 ∨ 356 % 10 = 7 ∨ 356 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 356 k).Prime ∧ (cat k 356).Prime := by
  omega
private theorem exists_357 (_ : 357 % 10 = 1 ∨ 357 % 10 = 3 ∨ 357 % 10 = 7 ∨ 357 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 357 k).Prime ∧ (cat k 357).Prime :=
  ⟨31, by norm_num, by rw [show cat 357 31 = 35731 by decide]; norm_num, by rw [show cat 31 357 = 31357 by decide]; norm_num⟩
private theorem exists_358 (hd : 358 % 10 = 1 ∨ 358 % 10 = 3 ∨ 358 % 10 = 7 ∨ 358 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 358 k).Prime ∧ (cat k 358).Prime := by
  omega
private theorem exists_359 (_ : 359 % 10 = 1 ∨ 359 % 10 = 3 ∨ 359 % 10 = 7 ∨ 359 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 359 k).Prime ∧ (cat k 359).Prime :=
  ⟨3, by norm_num, by rw [show cat 359 3 = 3593 by decide]; norm_num, by rw [show cat 3 359 = 3359 by decide]; norm_num⟩
private theorem exists_360 (hd : 360 % 10 = 1 ∨ 360 % 10 = 3 ∨ 360 % 10 = 7 ∨ 360 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 360 k).Prime ∧ (cat k 360).Prime := by
  omega
private theorem exists_361 (_ : 361 % 10 = 1 ∨ 361 % 10 = 3 ∨ 361 % 10 = 7 ∨ 361 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 361 k).Prime ∧ (cat k 361).Prime :=
  ⟨3, by norm_num, by rw [show cat 361 3 = 3613 by decide]; norm_num, by rw [show cat 3 361 = 3361 by decide]; norm_num⟩
private theorem exists_362 (hd : 362 % 10 = 1 ∨ 362 % 10 = 3 ∨ 362 % 10 = 7 ∨ 362 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 362 k).Prime ∧ (cat k 362).Prime := by
  omega
private theorem exists_363 (_ : 363 % 10 = 1 ∨ 363 % 10 = 3 ∨ 363 % 10 = 7 ∨ 363 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 363 k).Prime ∧ (cat k 363).Prime :=
  ⟨73, by norm_num, by rw [show cat 363 73 = 36373 by decide]; norm_num, by rw [show cat 73 363 = 73363 by decide]; norm_num⟩
private theorem exists_364 (hd : 364 % 10 = 1 ∨ 364 % 10 = 3 ∨ 364 % 10 = 7 ∨ 364 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 364 k).Prime ∧ (cat k 364).Prime := by
  omega
private theorem exists_365 (hd : 365 % 10 = 1 ∨ 365 % 10 = 3 ∨ 365 % 10 = 7 ∨ 365 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 365 k).Prime ∧ (cat k 365).Prime := by
  omega
private theorem exists_366 (hd : 366 % 10 = 1 ∨ 366 % 10 = 3 ∨ 366 % 10 = 7 ∨ 366 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 366 k).Prime ∧ (cat k 366).Prime := by
  omega
private theorem exists_367 (_ : 367 % 10 = 1 ∨ 367 % 10 = 3 ∨ 367 % 10 = 7 ∨ 367 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 367 k).Prime ∧ (cat k 367).Prime :=
  ⟨1, by norm_num, by rw [show cat 367 1 = 3671 by decide]; norm_num, by rw [show cat 1 367 = 1367 by decide]; norm_num⟩
private theorem exists_368 (hd : 368 % 10 = 1 ∨ 368 % 10 = 3 ∨ 368 % 10 = 7 ∨ 368 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 368 k).Prime ∧ (cat k 368).Prime := by
  omega
private theorem exists_369 (_ : 369 % 10 = 1 ∨ 369 % 10 = 3 ∨ 369 % 10 = 7 ∨ 369 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 369 k).Prime ∧ (cat k 369).Prime :=
  ⟨7, by norm_num, by rw [show cat 369 7 = 3697 by decide]; norm_num, by rw [show cat 7 369 = 7369 by decide]; norm_num⟩
private theorem exists_370 (hd : 370 % 10 = 1 ∨ 370 % 10 = 3 ∨ 370 % 10 = 7 ∨ 370 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 370 k).Prime ∧ (cat k 370).Prime := by
  omega
private theorem exists_371 (_ : 371 % 10 = 1 ∨ 371 % 10 = 3 ∨ 371 % 10 = 7 ∨ 371 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 371 k).Prime ∧ (cat k 371).Prime :=
  ⟨9, by norm_num, by rw [show cat 371 9 = 3719 by decide]; norm_num, by rw [show cat 9 371 = 9371 by decide]; norm_num⟩
private theorem exists_372 (hd : 372 % 10 = 1 ∨ 372 % 10 = 3 ∨ 372 % 10 = 7 ∨ 372 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 372 k).Prime ∧ (cat k 372).Prime := by
  omega
private theorem exists_373 (_ : 373 % 10 = 1 ∨ 373 % 10 = 3 ∨ 373 % 10 = 7 ∨ 373 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 373 k).Prime ∧ (cat k 373).Prime :=
  ⟨3, by norm_num, by rw [show cat 373 3 = 3733 by decide]; norm_num, by rw [show cat 3 373 = 3373 by decide]; norm_num⟩
private theorem exists_374 (hd : 374 % 10 = 1 ∨ 374 % 10 = 3 ∨ 374 % 10 = 7 ∨ 374 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 374 k).Prime ∧ (cat k 374).Prime := by
  omega
private theorem exists_375 (hd : 375 % 10 = 1 ∨ 375 % 10 = 3 ∨ 375 % 10 = 7 ∨ 375 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 375 k).Prime ∧ (cat k 375).Prime := by
  omega
private theorem exists_376 (hd : 376 % 10 = 1 ∨ 376 % 10 = 3 ∨ 376 % 10 = 7 ∨ 376 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 376 k).Prime ∧ (cat k 376).Prime := by
  omega
private theorem exists_377 (_ : 377 % 10 = 1 ∨ 377 % 10 = 3 ∨ 377 % 10 = 7 ∨ 377 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 377 k).Prime ∧ (cat k 377).Prime :=
  ⟨9, by norm_num, by rw [show cat 377 9 = 3779 by decide]; norm_num, by rw [show cat 9 377 = 9377 by decide]; norm_num⟩
private theorem exists_378 (hd : 378 % 10 = 1 ∨ 378 % 10 = 3 ∨ 378 % 10 = 7 ∨ 378 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 378 k).Prime ∧ (cat k 378).Prime := by
  omega
private theorem exists_379 (_ : 379 % 10 = 1 ∨ 379 % 10 = 3 ∨ 379 % 10 = 7 ∨ 379 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 379 k).Prime ∧ (cat k 379).Prime :=
  ⟨97, by norm_num, by rw [show cat 379 97 = 37997 by decide]; norm_num, by rw [show cat 97 379 = 97379 by decide]; norm_num⟩
private theorem exists_380 (hd : 380 % 10 = 1 ∨ 380 % 10 = 3 ∨ 380 % 10 = 7 ∨ 380 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 380 k).Prime ∧ (cat k 380).Prime := by
  omega
private theorem exists_381 (_ : 381 % 10 = 1 ∨ 381 % 10 = 3 ∨ 381 % 10 = 7 ∨ 381 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 381 k).Prime ∧ (cat k 381).Prime :=
  ⟨13, by norm_num, by rw [show cat 381 13 = 38113 by decide]; norm_num, by rw [show cat 13 381 = 13381 by decide]; norm_num⟩
private theorem exists_382 (hd : 382 % 10 = 1 ∨ 382 % 10 = 3 ∨ 382 % 10 = 7 ∨ 382 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 382 k).Prime ∧ (cat k 382).Prime := by
  omega
private theorem exists_383 (_ : 383 % 10 = 1 ∨ 383 % 10 = 3 ∨ 383 % 10 = 7 ∨ 383 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 383 k).Prime ∧ (cat k 383).Prime :=
  ⟨17, by norm_num, by rw [show cat 383 17 = 38317 by decide]; norm_num, by rw [show cat 17 383 = 17383 by decide]; norm_num⟩
private theorem exists_384 (hd : 384 % 10 = 1 ∨ 384 % 10 = 3 ∨ 384 % 10 = 7 ∨ 384 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 384 k).Prime ∧ (cat k 384).Prime := by
  omega
private theorem exists_385 (hd : 385 % 10 = 1 ∨ 385 % 10 = 3 ∨ 385 % 10 = 7 ∨ 385 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 385 k).Prime ∧ (cat k 385).Prime := by
  omega
private theorem exists_386 (hd : 386 % 10 = 1 ∨ 386 % 10 = 3 ∨ 386 % 10 = 7 ∨ 386 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 386 k).Prime ∧ (cat k 386).Prime := by
  omega
private theorem exists_387 (_ : 387 % 10 = 1 ∨ 387 % 10 = 3 ∨ 387 % 10 = 7 ∨ 387 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 387 k).Prime ∧ (cat k 387).Prime :=
  ⟨29, by norm_num, by rw [show cat 387 29 = 38729 by decide]; norm_num, by rw [show cat 29 387 = 29387 by decide]; norm_num⟩
private theorem exists_388 (hd : 388 % 10 = 1 ∨ 388 % 10 = 3 ∨ 388 % 10 = 7 ∨ 388 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 388 k).Prime ∧ (cat k 388).Prime := by
  omega
private theorem exists_389 (_ : 389 % 10 = 1 ∨ 389 % 10 = 3 ∨ 389 % 10 = 7 ∨ 389 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 389 k).Prime ∧ (cat k 389).Prime :=
  ⟨17, by norm_num, by rw [show cat 389 17 = 38917 by decide]; norm_num, by rw [show cat 17 389 = 17389 by decide]; norm_num⟩
private theorem exists_390 (hd : 390 % 10 = 1 ∨ 390 % 10 = 3 ∨ 390 % 10 = 7 ∨ 390 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 390 k).Prime ∧ (cat k 390).Prime := by
  omega
private theorem exists_391 (_ : 391 % 10 = 1 ∨ 391 % 10 = 3 ∨ 391 % 10 = 7 ∨ 391 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 391 k).Prime ∧ (cat k 391).Prime :=
  ⟨9, by norm_num, by rw [show cat 391 9 = 3919 by decide]; norm_num, by rw [show cat 9 391 = 9391 by decide]; norm_num⟩
private theorem exists_392 (hd : 392 % 10 = 1 ∨ 392 % 10 = 3 ∨ 392 % 10 = 7 ∨ 392 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 392 k).Prime ∧ (cat k 392).Prime := by
  omega
private theorem exists_393 (_ : 393 % 10 = 1 ∨ 393 % 10 = 3 ∨ 393 % 10 = 7 ∨ 393 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 393 k).Prime ∧ (cat k 393).Prime :=
  ⟨17, by norm_num, by rw [show cat 393 17 = 39317 by decide]; norm_num, by rw [show cat 17 393 = 17393 by decide]; norm_num⟩
private theorem exists_394 (hd : 394 % 10 = 1 ∨ 394 % 10 = 3 ∨ 394 % 10 = 7 ∨ 394 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 394 k).Prime ∧ (cat k 394).Prime := by
  omega
private theorem exists_395 (hd : 395 % 10 = 1 ∨ 395 % 10 = 3 ∨ 395 % 10 = 7 ∨ 395 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 395 k).Prime ∧ (cat k 395).Prime := by
  omega
private theorem exists_396 (hd : 396 % 10 = 1 ∨ 396 % 10 = 3 ∨ 396 % 10 = 7 ∨ 396 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 396 k).Prime ∧ (cat k 396).Prime := by
  omega
private theorem exists_397 (_ : 397 % 10 = 1 ∨ 397 % 10 = 3 ∨ 397 % 10 = 7 ∨ 397 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 397 k).Prime ∧ (cat k 397).Prime :=
  ⟨27, by norm_num, by rw [show cat 397 27 = 39727 by decide]; norm_num, by rw [show cat 27 397 = 27397 by decide]; norm_num⟩
private theorem exists_398 (hd : 398 % 10 = 1 ∨ 398 % 10 = 3 ∨ 398 % 10 = 7 ∨ 398 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 398 k).Prime ∧ (cat k 398).Prime := by
  omega
private theorem exists_399 (_ : 399 % 10 = 1 ∨ 399 % 10 = 3 ∨ 399 % 10 = 7 ∨ 399 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 399 k).Prime ∧ (cat k 399).Prime :=
  ⟨29, by norm_num, by rw [show cat 399 29 = 39929 by decide]; norm_num, by rw [show cat 29 399 = 29399 by decide]; norm_num⟩
private theorem exists_400 (hd : 400 % 10 = 1 ∨ 400 % 10 = 3 ∨ 400 % 10 = 7 ∨ 400 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 400 k).Prime ∧ (cat k 400).Prime := by
  omega
private theorem exists_401 (_ : 401 % 10 = 1 ∨ 401 % 10 = 3 ∨ 401 % 10 = 7 ∨ 401 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 401 k).Prime ∧ (cat k 401).Prime :=
  ⟨29, by norm_num, by rw [show cat 401 29 = 40129 by decide]; norm_num, by rw [show cat 29 401 = 29401 by decide]; norm_num⟩
private theorem exists_402 (hd : 402 % 10 = 1 ∨ 402 % 10 = 3 ∨ 402 % 10 = 7 ∨ 402 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 402 k).Prime ∧ (cat k 402).Prime := by
  omega
private theorem exists_403 (_ : 403 % 10 = 1 ∨ 403 % 10 = 3 ∨ 403 % 10 = 7 ∨ 403 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 403 k).Prime ∧ (cat k 403).Prime :=
  ⟨43, by norm_num, by rw [show cat 403 43 = 40343 by decide]; norm_num, by rw [show cat 43 403 = 43403 by decide]; norm_num⟩
private theorem exists_404 (hd : 404 % 10 = 1 ∨ 404 % 10 = 3 ∨ 404 % 10 = 7 ∨ 404 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 404 k).Prime ∧ (cat k 404).Prime := by
  omega
private theorem exists_405 (hd : 405 % 10 = 1 ∨ 405 % 10 = 3 ∨ 405 % 10 = 7 ∨ 405 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 405 k).Prime ∧ (cat k 405).Prime := by
  omega
private theorem exists_406 (hd : 406 % 10 = 1 ∨ 406 % 10 = 3 ∨ 406 % 10 = 7 ∨ 406 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 406 k).Prime ∧ (cat k 406).Prime := by
  omega
private theorem exists_407 (_ : 407 % 10 = 1 ∨ 407 % 10 = 3 ∨ 407 % 10 = 7 ∨ 407 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 407 k).Prime ∧ (cat k 407).Prime :=
  ⟨3, by norm_num, by rw [show cat 407 3 = 4073 by decide]; norm_num, by rw [show cat 3 407 = 3407 by decide]; norm_num⟩
private theorem exists_408 (hd : 408 % 10 = 1 ∨ 408 % 10 = 3 ∨ 408 % 10 = 7 ∨ 408 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 408 k).Prime ∧ (cat k 408).Prime := by
  omega
private theorem exists_409 (_ : 409 % 10 = 1 ∨ 409 % 10 = 3 ∨ 409 % 10 = 7 ∨ 409 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 409 k).Prime ∧ (cat k 409).Prime :=
  ⟨1, by norm_num, by rw [show cat 409 1 = 4091 by decide]; norm_num, by rw [show cat 1 409 = 1409 by decide]; norm_num⟩
private theorem exists_410 (hd : 410 % 10 = 1 ∨ 410 % 10 = 3 ∨ 410 % 10 = 7 ∨ 410 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 410 k).Prime ∧ (cat k 410).Prime := by
  omega
private theorem exists_411 (_ : 411 % 10 = 1 ∨ 411 % 10 = 3 ∨ 411 % 10 = 7 ∨ 411 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 411 k).Prime ∧ (cat k 411).Prime :=
  ⟨13, by norm_num, by rw [show cat 411 13 = 41113 by decide]; norm_num, by rw [show cat 13 411 = 13411 by decide]; norm_num⟩
private theorem exists_412 (hd : 412 % 10 = 1 ∨ 412 % 10 = 3 ∨ 412 % 10 = 7 ∨ 412 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 412 k).Prime ∧ (cat k 412).Prime := by
  omega
private theorem exists_413 (_ : 413 % 10 = 1 ∨ 413 % 10 = 3 ∨ 413 % 10 = 7 ∨ 413 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 413 k).Prime ∧ (cat k 413).Prime :=
  ⟨3, by norm_num, by rw [show cat 413 3 = 4133 by decide]; norm_num, by rw [show cat 3 413 = 3413 by decide]; norm_num⟩
private theorem exists_414 (hd : 414 % 10 = 1 ∨ 414 % 10 = 3 ∨ 414 % 10 = 7 ∨ 414 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 414 k).Prime ∧ (cat k 414).Prime := by
  omega
private theorem exists_415 (hd : 415 % 10 = 1 ∨ 415 % 10 = 3 ∨ 415 % 10 = 7 ∨ 415 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 415 k).Prime ∧ (cat k 415).Prime := by
  omega
private theorem exists_416 (hd : 416 % 10 = 1 ∨ 416 % 10 = 3 ∨ 416 % 10 = 7 ∨ 416 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 416 k).Prime ∧ (cat k 416).Prime := by
  omega
private theorem exists_417 (_ : 417 % 10 = 1 ∨ 417 % 10 = 3 ∨ 417 % 10 = 7 ∨ 417 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 417 k).Prime ∧ (cat k 417).Prime :=
  ⟨7, by norm_num, by rw [show cat 417 7 = 4177 by decide]; norm_num, by rw [show cat 7 417 = 7417 by decide]; norm_num⟩
private theorem exists_418 (hd : 418 % 10 = 1 ∨ 418 % 10 = 3 ∨ 418 % 10 = 7 ∨ 418 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 418 k).Prime ∧ (cat k 418).Prime := by
  omega
private theorem exists_419 (_ : 419 % 10 = 1 ∨ 419 % 10 = 3 ∨ 419 % 10 = 7 ∨ 419 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 419 k).Prime ∧ (cat k 419).Prime :=
  ⟨47, by norm_num, by rw [show cat 419 47 = 41947 by decide]; norm_num, by rw [show cat 47 419 = 47419 by decide]; norm_num⟩
private theorem exists_420 (hd : 420 % 10 = 1 ∨ 420 % 10 = 3 ∨ 420 % 10 = 7 ∨ 420 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 420 k).Prime ∧ (cat k 420).Prime := by
  omega
private theorem exists_421 (_ : 421 % 10 = 1 ∨ 421 % 10 = 3 ∨ 421 % 10 = 7 ∨ 421 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 421 k).Prime ∧ (cat k 421).Prime :=
  ⟨9, by norm_num, by rw [show cat 421 9 = 4219 by decide]; norm_num, by rw [show cat 9 421 = 9421 by decide]; norm_num⟩
private theorem exists_422 (hd : 422 % 10 = 1 ∨ 422 % 10 = 3 ∨ 422 % 10 = 7 ∨ 422 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 422 k).Prime ∧ (cat k 422).Prime := by
  omega
private theorem exists_423 (_ : 423 % 10 = 1 ∨ 423 % 10 = 3 ∨ 423 % 10 = 7 ∨ 423 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 423 k).Prime ∧ (cat k 423).Prime :=
  ⟨1, by norm_num, by rw [show cat 423 1 = 4231 by decide]; norm_num, by rw [show cat 1 423 = 1423 by decide]; norm_num⟩
private theorem exists_424 (hd : 424 % 10 = 1 ∨ 424 % 10 = 3 ∨ 424 % 10 = 7 ∨ 424 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 424 k).Prime ∧ (cat k 424).Prime := by
  omega
private theorem exists_425 (hd : 425 % 10 = 1 ∨ 425 % 10 = 3 ∨ 425 % 10 = 7 ∨ 425 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 425 k).Prime ∧ (cat k 425).Prime := by
  omega
private theorem exists_426 (hd : 426 % 10 = 1 ∨ 426 % 10 = 3 ∨ 426 % 10 = 7 ∨ 426 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 426 k).Prime ∧ (cat k 426).Prime := by
  omega
private theorem exists_427 (_ : 427 % 10 = 1 ∨ 427 % 10 = 3 ∨ 427 % 10 = 7 ∨ 427 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 427 k).Prime ∧ (cat k 427).Prime :=
  ⟨1, by norm_num, by rw [show cat 427 1 = 4271 by decide]; norm_num, by rw [show cat 1 427 = 1427 by decide]; norm_num⟩
private theorem exists_428 (hd : 428 % 10 = 1 ∨ 428 % 10 = 3 ∨ 428 % 10 = 7 ∨ 428 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 428 k).Prime ∧ (cat k 428).Prime := by
  omega
private theorem exists_429 (_ : 429 % 10 = 1 ∨ 429 % 10 = 3 ∨ 429 % 10 = 7 ∨ 429 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 429 k).Prime ∧ (cat k 429).Prime :=
  ⟨29, by norm_num, by rw [show cat 429 29 = 42929 by decide]; norm_num, by rw [show cat 29 429 = 29429 by decide]; norm_num⟩
private theorem exists_430 (hd : 430 % 10 = 1 ∨ 430 % 10 = 3 ∨ 430 % 10 = 7 ∨ 430 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 430 k).Prime ∧ (cat k 430).Prime := by
  omega
private theorem exists_431 (_ : 431 % 10 = 1 ∨ 431 % 10 = 3 ∨ 431 % 10 = 7 ∨ 431 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 431 k).Prime ∧ (cat k 431).Prime :=
  ⟨17, by norm_num, by rw [show cat 431 17 = 43117 by decide]; norm_num, by rw [show cat 17 431 = 17431 by decide]; norm_num⟩
private theorem exists_432 (hd : 432 % 10 = 1 ∨ 432 % 10 = 3 ∨ 432 % 10 = 7 ∨ 432 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 432 k).Prime ∧ (cat k 432).Prime := by
  omega
private theorem exists_433 (_ : 433 % 10 = 1 ∨ 433 % 10 = 3 ∨ 433 % 10 = 7 ∨ 433 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 433 k).Prime ∧ (cat k 433).Prime :=
  ⟨7, by norm_num, by rw [show cat 433 7 = 4337 by decide]; norm_num, by rw [show cat 7 433 = 7433 by decide]; norm_num⟩
private theorem exists_434 (hd : 434 % 10 = 1 ∨ 434 % 10 = 3 ∨ 434 % 10 = 7 ∨ 434 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 434 k).Prime ∧ (cat k 434).Prime := by
  omega
private theorem exists_435 (hd : 435 % 10 = 1 ∨ 435 % 10 = 3 ∨ 435 % 10 = 7 ∨ 435 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 435 k).Prime ∧ (cat k 435).Prime := by
  omega
private theorem exists_436 (hd : 436 % 10 = 1 ∨ 436 % 10 = 3 ∨ 436 % 10 = 7 ∨ 436 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 436 k).Prime ∧ (cat k 436).Prime := by
  omega
private theorem exists_437 (_ : 437 % 10 = 1 ∨ 437 % 10 = 3 ∨ 437 % 10 = 7 ∨ 437 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 437 k).Prime ∧ (cat k 437).Prime :=
  ⟨11, by norm_num, by rw [show cat 437 11 = 43711 by decide]; norm_num, by rw [show cat 11 437 = 11437 by decide]; norm_num⟩
private theorem exists_438 (hd : 438 % 10 = 1 ∨ 438 % 10 = 3 ∨ 438 % 10 = 7 ∨ 438 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 438 k).Prime ∧ (cat k 438).Prime := by
  omega
private theorem exists_439 (_ : 439 % 10 = 1 ∨ 439 % 10 = 3 ∨ 439 % 10 = 7 ∨ 439 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 439 k).Prime ∧ (cat k 439).Prime :=
  ⟨1, by norm_num, by rw [show cat 439 1 = 4391 by decide]; norm_num, by rw [show cat 1 439 = 1439 by decide]; norm_num⟩
private theorem exists_440 (hd : 440 % 10 = 1 ∨ 440 % 10 = 3 ∨ 440 % 10 = 7 ∨ 440 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 440 k).Prime ∧ (cat k 440).Prime := by
  omega
private theorem exists_441 (_ : 441 % 10 = 1 ∨ 441 % 10 = 3 ∨ 441 % 10 = 7 ∨ 441 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 441 k).Prime ∧ (cat k 441).Prime :=
  ⟨19, by norm_num, by rw [show cat 441 19 = 44119 by decide]; norm_num, by rw [show cat 19 441 = 19441 by decide]; norm_num⟩
private theorem exists_442 (hd : 442 % 10 = 1 ∨ 442 % 10 = 3 ∨ 442 % 10 = 7 ∨ 442 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 442 k).Prime ∧ (cat k 442).Prime := by
  omega
private theorem exists_443 (_ : 443 % 10 = 1 ∨ 443 % 10 = 3 ∨ 443 % 10 = 7 ∨ 443 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 443 k).Prime ∧ (cat k 443).Prime :=
  ⟨71, by norm_num, by rw [show cat 443 71 = 44371 by decide]; norm_num, by rw [show cat 71 443 = 71443 by decide]; norm_num⟩
private theorem exists_444 (hd : 444 % 10 = 1 ∨ 444 % 10 = 3 ∨ 444 % 10 = 7 ∨ 444 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 444 k).Prime ∧ (cat k 444).Prime := by
  omega
private theorem exists_445 (hd : 445 % 10 = 1 ∨ 445 % 10 = 3 ∨ 445 % 10 = 7 ∨ 445 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 445 k).Prime ∧ (cat k 445).Prime := by
  omega
private theorem exists_446 (hd : 446 % 10 = 1 ∨ 446 % 10 = 3 ∨ 446 % 10 = 7 ∨ 446 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 446 k).Prime ∧ (cat k 446).Prime := by
  omega
private theorem exists_447 (_ : 447 % 10 = 1 ∨ 447 % 10 = 3 ∨ 447 % 10 = 7 ∨ 447 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 447 k).Prime ∧ (cat k 447).Prime :=
  ⟨11, by norm_num, by rw [show cat 447 11 = 44711 by decide]; norm_num, by rw [show cat 11 447 = 11447 by decide]; norm_num⟩
private theorem exists_448 (hd : 448 % 10 = 1 ∨ 448 % 10 = 3 ∨ 448 % 10 = 7 ∨ 448 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 448 k).Prime ∧ (cat k 448).Prime := by
  omega
private theorem exists_449 (_ : 449 % 10 = 1 ∨ 449 % 10 = 3 ∨ 449 % 10 = 7 ∨ 449 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 449 k).Prime ∧ (cat k 449).Prime :=
  ⟨3, by norm_num, by rw [show cat 449 3 = 4493 by decide]; norm_num, by rw [show cat 3 449 = 3449 by decide]; norm_num⟩
private theorem exists_450 (hd : 450 % 10 = 1 ∨ 450 % 10 = 3 ∨ 450 % 10 = 7 ∨ 450 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 450 k).Prime ∧ (cat k 450).Prime := by
  omega
private theorem exists_451 (_ : 451 % 10 = 1 ∨ 451 % 10 = 3 ∨ 451 % 10 = 7 ∨ 451 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 451 k).Prime ∧ (cat k 451).Prime :=
  ⟨7, by norm_num, by rw [show cat 451 7 = 4517 by decide]; norm_num, by rw [show cat 7 451 = 7451 by decide]; norm_num⟩
private theorem exists_452 (hd : 452 % 10 = 1 ∨ 452 % 10 = 3 ∨ 452 % 10 = 7 ∨ 452 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 452 k).Prime ∧ (cat k 452).Prime := by
  omega
private theorem exists_453 (_ : 453 % 10 = 1 ∨ 453 % 10 = 3 ∨ 453 % 10 = 7 ∨ 453 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 453 k).Prime ∧ (cat k 453).Prime :=
  ⟨29, by norm_num, by rw [show cat 453 29 = 45329 by decide]; norm_num, by rw [show cat 29 453 = 29453 by decide]; norm_num⟩
private theorem exists_454 (hd : 454 % 10 = 1 ∨ 454 % 10 = 3 ∨ 454 % 10 = 7 ∨ 454 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 454 k).Prime ∧ (cat k 454).Prime := by
  omega
private theorem exists_455 (hd : 455 % 10 = 1 ∨ 455 % 10 = 3 ∨ 455 % 10 = 7 ∨ 455 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 455 k).Prime ∧ (cat k 455).Prime := by
  omega
private theorem exists_456 (hd : 456 % 10 = 1 ∨ 456 % 10 = 3 ∨ 456 % 10 = 7 ∨ 456 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 456 k).Prime ∧ (cat k 456).Prime := by
  omega
private theorem exists_457 (_ : 457 % 10 = 1 ∨ 457 % 10 = 3 ∨ 457 % 10 = 7 ∨ 457 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 457 k).Prime ∧ (cat k 457).Prime :=
  ⟨57, by norm_num, by rw [show cat 457 57 = 45757 by decide]; norm_num, by rw [show cat 57 457 = 57457 by decide]; norm_num⟩
private theorem exists_458 (hd : 458 % 10 = 1 ∨ 458 % 10 = 3 ∨ 458 % 10 = 7 ∨ 458 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 458 k).Prime ∧ (cat k 458).Prime := by
  omega
private theorem exists_459 (_ : 459 % 10 = 1 ∨ 459 % 10 = 3 ∨ 459 % 10 = 7 ∨ 459 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 459 k).Prime ∧ (cat k 459).Prime :=
  ⟨1, by norm_num, by rw [show cat 459 1 = 4591 by decide]; norm_num, by rw [show cat 1 459 = 1459 by decide]; norm_num⟩
private theorem exists_460 (hd : 460 % 10 = 1 ∨ 460 % 10 = 3 ∨ 460 % 10 = 7 ∨ 460 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 460 k).Prime ∧ (cat k 460).Prime := by
  omega
private theorem exists_461 (_ : 461 % 10 = 1 ∨ 461 % 10 = 3 ∨ 461 % 10 = 7 ∨ 461 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 461 k).Prime ∧ (cat k 461).Prime :=
  ⟨33, by norm_num, by rw [show cat 461 33 = 46133 by decide]; norm_num, by rw [show cat 33 461 = 33461 by decide]; norm_num⟩
private theorem exists_462 (hd : 462 % 10 = 1 ∨ 462 % 10 = 3 ∨ 462 % 10 = 7 ∨ 462 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 462 k).Prime ∧ (cat k 462).Prime := by
  omega
private theorem exists_463 (_ : 463 % 10 = 1 ∨ 463 % 10 = 3 ∨ 463 % 10 = 7 ∨ 463 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 463 k).Prime ∧ (cat k 463).Prime :=
  ⟨9, by norm_num, by rw [show cat 463 9 = 4639 by decide]; norm_num, by rw [show cat 9 463 = 9463 by decide]; norm_num⟩
private theorem exists_464 (hd : 464 % 10 = 1 ∨ 464 % 10 = 3 ∨ 464 % 10 = 7 ∨ 464 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 464 k).Prime ∧ (cat k 464).Prime := by
  omega
private theorem exists_465 (hd : 465 % 10 = 1 ∨ 465 % 10 = 3 ∨ 465 % 10 = 7 ∨ 465 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 465 k).Prime ∧ (cat k 465).Prime := by
  omega
private theorem exists_466 (hd : 466 % 10 = 1 ∨ 466 % 10 = 3 ∨ 466 % 10 = 7 ∨ 466 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 466 k).Prime ∧ (cat k 466).Prime := by
  omega
private theorem exists_467 (_ : 467 % 10 = 1 ∨ 467 % 10 = 3 ∨ 467 % 10 = 7 ∨ 467 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 467 k).Prime ∧ (cat k 467).Prime :=
  ⟨3, by norm_num, by rw [show cat 467 3 = 4673 by decide]; norm_num, by rw [show cat 3 467 = 3467 by decide]; norm_num⟩
private theorem exists_468 (hd : 468 % 10 = 1 ∨ 468 % 10 = 3 ∨ 468 % 10 = 7 ∨ 468 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 468 k).Prime ∧ (cat k 468).Prime := by
  omega
private theorem exists_469 (_ : 469 % 10 = 1 ∨ 469 % 10 = 3 ∨ 469 % 10 = 7 ∨ 469 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 469 k).Prime ∧ (cat k 469).Prime :=
  ⟨19, by norm_num, by rw [show cat 469 19 = 46919 by decide]; norm_num, by rw [show cat 19 469 = 19469 by decide]; norm_num⟩
private theorem exists_470 (hd : 470 % 10 = 1 ∨ 470 % 10 = 3 ∨ 470 % 10 = 7 ∨ 470 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 470 k).Prime ∧ (cat k 470).Prime := by
  omega
private theorem exists_471 (_ : 471 % 10 = 1 ∨ 471 % 10 = 3 ∨ 471 % 10 = 7 ∨ 471 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 471 k).Prime ∧ (cat k 471).Prime :=
  ⟨11, by norm_num, by rw [show cat 471 11 = 47111 by decide]; norm_num, by rw [show cat 11 471 = 11471 by decide]; norm_num⟩
private theorem exists_472 (hd : 472 % 10 = 1 ∨ 472 % 10 = 3 ∨ 472 % 10 = 7 ∨ 472 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 472 k).Prime ∧ (cat k 472).Prime := by
  omega
private theorem exists_473 (_ : 473 % 10 = 1 ∨ 473 % 10 = 3 ∨ 473 % 10 = 7 ∨ 473 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 473 k).Prime ∧ (cat k 473).Prime :=
  ⟨51, by norm_num, by rw [show cat 473 51 = 47351 by decide]; norm_num, by rw [show cat 51 473 = 51473 by decide]; norm_num⟩
private theorem exists_474 (hd : 474 % 10 = 1 ∨ 474 % 10 = 3 ∨ 474 % 10 = 7 ∨ 474 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 474 k).Prime ∧ (cat k 474).Prime := by
  omega
private theorem exists_475 (hd : 475 % 10 = 1 ∨ 475 % 10 = 3 ∨ 475 % 10 = 7 ∨ 475 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 475 k).Prime ∧ (cat k 475).Prime := by
  omega
private theorem exists_476 (hd : 476 % 10 = 1 ∨ 476 % 10 = 3 ∨ 476 % 10 = 7 ∨ 476 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 476 k).Prime ∧ (cat k 476).Prime := by
  omega
private theorem exists_477 (_ : 477 % 10 = 1 ∨ 477 % 10 = 3 ∨ 477 % 10 = 7 ∨ 477 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 477 k).Prime ∧ (cat k 477).Prime :=
  ⟨13, by norm_num, by rw [show cat 477 13 = 47713 by decide]; norm_num, by rw [show cat 13 477 = 13477 by decide]; norm_num⟩
private theorem exists_478 (hd : 478 % 10 = 1 ∨ 478 % 10 = 3 ∨ 478 % 10 = 7 ∨ 478 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 478 k).Prime ∧ (cat k 478).Prime := by
  omega
private theorem exists_479 (_ : 479 % 10 = 1 ∨ 479 % 10 = 3 ∨ 479 % 10 = 7 ∨ 479 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 479 k).Prime ∧ (cat k 479).Prime :=
  ⟨9, by norm_num, by rw [show cat 479 9 = 4799 by decide]; norm_num, by rw [show cat 9 479 = 9479 by decide]; norm_num⟩
private theorem exists_480 (hd : 480 % 10 = 1 ∨ 480 % 10 = 3 ∨ 480 % 10 = 7 ∨ 480 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 480 k).Prime ∧ (cat k 480).Prime := by
  omega
private theorem exists_481 (_ : 481 % 10 = 1 ∨ 481 % 10 = 3 ∨ 481 % 10 = 7 ∨ 481 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 481 k).Prime ∧ (cat k 481).Prime :=
  ⟨7, by norm_num, by rw [show cat 481 7 = 4817 by decide]; norm_num, by rw [show cat 7 481 = 7481 by decide]; norm_num⟩
private theorem exists_482 (hd : 482 % 10 = 1 ∨ 482 % 10 = 3 ∨ 482 % 10 = 7 ∨ 482 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 482 k).Prime ∧ (cat k 482).Prime := by
  omega
private theorem exists_483 (_ : 483 % 10 = 1 ∨ 483 % 10 = 3 ∨ 483 % 10 = 7 ∨ 483 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 483 k).Prime ∧ (cat k 483).Prime :=
  ⟨1, by norm_num, by rw [show cat 483 1 = 4831 by decide]; norm_num, by rw [show cat 1 483 = 1483 by decide]; norm_num⟩
private theorem exists_484 (hd : 484 % 10 = 1 ∨ 484 % 10 = 3 ∨ 484 % 10 = 7 ∨ 484 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 484 k).Prime ∧ (cat k 484).Prime := by
  omega
private theorem exists_485 (hd : 485 % 10 = 1 ∨ 485 % 10 = 3 ∨ 485 % 10 = 7 ∨ 485 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 485 k).Prime ∧ (cat k 485).Prime := by
  omega
private theorem exists_486 (hd : 486 % 10 = 1 ∨ 486 % 10 = 3 ∨ 486 % 10 = 7 ∨ 486 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 486 k).Prime ∧ (cat k 486).Prime := by
  omega
private theorem exists_487 (_ : 487 % 10 = 1 ∨ 487 % 10 = 3 ∨ 487 % 10 = 7 ∨ 487 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 487 k).Prime ∧ (cat k 487).Prime :=
  ⟨1, by norm_num, by rw [show cat 487 1 = 4871 by decide]; norm_num, by rw [show cat 1 487 = 1487 by decide]; norm_num⟩
private theorem exists_488 (hd : 488 % 10 = 1 ∨ 488 % 10 = 3 ∨ 488 % 10 = 7 ∨ 488 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 488 k).Prime ∧ (cat k 488).Prime := by
  omega
private theorem exists_489 (_ : 489 % 10 = 1 ∨ 489 % 10 = 3 ∨ 489 % 10 = 7 ∨ 489 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 489 k).Prime ∧ (cat k 489).Prime :=
  ⟨101, by norm_num, by rw [show cat 489 101 = 489101 by decide]; norm_num, by rw [show cat 101 489 = 101489 by decide]; norm_num⟩
private theorem exists_490 (hd : 490 % 10 = 1 ∨ 490 % 10 = 3 ∨ 490 % 10 = 7 ∨ 490 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 490 k).Prime ∧ (cat k 490).Prime := by
  omega
private theorem exists_491 (_ : 491 % 10 = 1 ∨ 491 % 10 = 3 ∨ 491 % 10 = 7 ∨ 491 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 491 k).Prime ∧ (cat k 491).Prime :=
  ⟨9, by norm_num, by rw [show cat 491 9 = 4919 by decide]; norm_num, by rw [show cat 9 491 = 9491 by decide]; norm_num⟩
private theorem exists_492 (hd : 492 % 10 = 1 ∨ 492 % 10 = 3 ∨ 492 % 10 = 7 ∨ 492 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 492 k).Prime ∧ (cat k 492).Prime := by
  omega
private theorem exists_493 (_ : 493 % 10 = 1 ∨ 493 % 10 = 3 ∨ 493 % 10 = 7 ∨ 493 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 493 k).Prime ∧ (cat k 493).Prime :=
  ⟨1, by norm_num, by rw [show cat 493 1 = 4931 by decide]; norm_num, by rw [show cat 1 493 = 1493 by decide]; norm_num⟩
private theorem exists_494 (hd : 494 % 10 = 1 ∨ 494 % 10 = 3 ∨ 494 % 10 = 7 ∨ 494 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 494 k).Prime ∧ (cat k 494).Prime := by
  omega
private theorem exists_495 (hd : 495 % 10 = 1 ∨ 495 % 10 = 3 ∨ 495 % 10 = 7 ∨ 495 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 495 k).Prime ∧ (cat k 495).Prime := by
  omega
private theorem exists_496 (hd : 496 % 10 = 1 ∨ 496 % 10 = 3 ∨ 496 % 10 = 7 ∨ 496 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 496 k).Prime ∧ (cat k 496).Prime := by
  omega
private theorem exists_497 (_ : 497 % 10 = 1 ∨ 497 % 10 = 3 ∨ 497 % 10 = 7 ∨ 497 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 497 k).Prime ∧ (cat k 497).Prime :=
  ⟨11, by norm_num, by rw [show cat 497 11 = 49711 by decide]; norm_num, by rw [show cat 11 497 = 11497 by decide]; norm_num⟩
private theorem exists_498 (hd : 498 % 10 = 1 ∨ 498 % 10 = 3 ∨ 498 % 10 = 7 ∨ 498 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 498 k).Prime ∧ (cat k 498).Prime := by
  omega
private theorem exists_499 (_ : 499 % 10 = 1 ∨ 499 % 10 = 3 ∨ 499 % 10 = 7 ∨ 499 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 499 k).Prime ∧ (cat k 499).Prime :=
  ⟨3, by norm_num, by rw [show cat 499 3 = 4993 by decide]; norm_num, by rw [show cat 3 499 = 3499 by decide]; norm_num⟩
private theorem exists_500 (hd : 500 % 10 = 1 ∨ 500 % 10 = 3 ∨ 500 % 10 = 7 ∨ 500 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 500 k).Prime ∧ (cat k 500).Prime := by
  omega
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_201 hd
  · exact exists_202 hd
  · exact exists_203 hd
  · exact exists_204 hd
  · exact exists_205 hd
  · exact exists_206 hd
  · exact exists_207 hd
  · exact exists_208 hd
  · exact exists_209 hd
  · exact exists_210 hd
  · exact exists_211 hd
  · exact exists_212 hd
  · exact exists_213 hd
  · exact exists_214 hd
  · exact exists_215 hd
  · exact exists_216 hd
  · exact exists_217 hd
  · exact exists_218 hd
  · exact exists_219 hd
  · exact exists_220 hd
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_221 hd
  · exact exists_222 hd
  · exact exists_223 hd
  · exact exists_224 hd
  · exact exists_225 hd
  · exact exists_226 hd
  · exact exists_227 hd
  · exact exists_228 hd
  · exact exists_229 hd
  · exact exists_230 hd
  · exact exists_231 hd
  · exact exists_232 hd
  · exact exists_233 hd
  · exact exists_234 hd
  · exact exists_235 hd
  · exact exists_236 hd
  · exact exists_237 hd
  · exact exists_238 hd
  · exact exists_239 hd
  · exact exists_240 hd
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_241 hd
  · exact exists_242 hd
  · exact exists_243 hd
  · exact exists_244 hd
  · exact exists_245 hd
  · exact exists_246 hd
  · exact exists_247 hd
  · exact exists_248 hd
  · exact exists_249 hd
  · exact exists_250 hd
  · exact exists_251 hd
  · exact exists_252 hd
  · exact exists_253 hd
  · exact exists_254 hd
  · exact exists_255 hd
  · exact exists_256 hd
  · exact exists_257 hd
  · exact exists_258 hd
  · exact exists_259 hd
  · exact exists_260 hd
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_261 hd
  · exact exists_262 hd
  · exact exists_263 hd
  · exact exists_264 hd
  · exact exists_265 hd
  · exact exists_266 hd
  · exact exists_267 hd
  · exact exists_268 hd
  · exact exists_269 hd
  · exact exists_270 hd
  · exact exists_271 hd
  · exact exists_272 hd
  · exact exists_273 hd
  · exact exists_274 hd
  · exact exists_275 hd
  · exact exists_276 hd
  · exact exists_277 hd
  · exact exists_278 hd
  · exact exists_279 hd
  · exact exists_280 hd
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_281 hd
  · exact exists_282 hd
  · exact exists_283 hd
  · exact exists_284 hd
  · exact exists_285 hd
  · exact exists_286 hd
  · exact exists_287 hd
  · exact exists_288 hd
  · exact exists_289 hd
  · exact exists_290 hd
  · exact exists_291 hd
  · exact exists_292 hd
  · exact exists_293 hd
  · exact exists_294 hd
  · exact exists_295 hd
  · exact exists_296 hd
  · exact exists_297 hd
  · exact exists_298 hd
  · exact exists_299 hd
  · exact exists_300 hd
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_301 hd
  · exact exists_302 hd
  · exact exists_303 hd
  · exact exists_304 hd
  · exact exists_305 hd
  · exact exists_306 hd
  · exact exists_307 hd
  · exact exists_308 hd
  · exact exists_309 hd
  · exact exists_310 hd
  · exact exists_311 hd
  · exact exists_312 hd
  · exact exists_313 hd
  · exact exists_314 hd
  · exact exists_315 hd
  · exact exists_316 hd
  · exact exists_317 hd
  · exact exists_318 hd
  · exact exists_319 hd
  · exact exists_320 hd
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_321 hd
  · exact exists_322 hd
  · exact exists_323 hd
  · exact exists_324 hd
  · exact exists_325 hd
  · exact exists_326 hd
  · exact exists_327 hd
  · exact exists_328 hd
  · exact exists_329 hd
  · exact exists_330 hd
  · exact exists_331 hd
  · exact exists_332 hd
  · exact exists_333 hd
  · exact exists_334 hd
  · exact exists_335 hd
  · exact exists_336 hd
  · exact exists_337 hd
  · exact exists_338 hd
  · exact exists_339 hd
  · exact exists_340 hd
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_341 hd
  · exact exists_342 hd
  · exact exists_343 hd
  · exact exists_344 hd
  · exact exists_345 hd
  · exact exists_346 hd
  · exact exists_347 hd
  · exact exists_348 hd
  · exact exists_349 hd
  · exact exists_350 hd
  · exact exists_351 hd
  · exact exists_352 hd
  · exact exists_353 hd
  · exact exists_354 hd
  · exact exists_355 hd
  · exact exists_356 hd
  · exact exists_357 hd
  · exact exists_358 hd
  · exact exists_359 hd
  · exact exists_360 hd
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_361 hd
  · exact exists_362 hd
  · exact exists_363 hd
  · exact exists_364 hd
  · exact exists_365 hd
  · exact exists_366 hd
  · exact exists_367 hd
  · exact exists_368 hd
  · exact exists_369 hd
  · exact exists_370 hd
  · exact exists_371 hd
  · exact exists_372 hd
  · exact exists_373 hd
  · exact exists_374 hd
  · exact exists_375 hd
  · exact exists_376 hd
  · exact exists_377 hd
  · exact exists_378 hd
  · exact exists_379 hd
  · exact exists_380 hd
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_381 hd
  · exact exists_382 hd
  · exact exists_383 hd
  · exact exists_384 hd
  · exact exists_385 hd
  · exact exists_386 hd
  · exact exists_387 hd
  · exact exists_388 hd
  · exact exists_389 hd
  · exact exists_390 hd
  · exact exists_391 hd
  · exact exists_392 hd
  · exact exists_393 hd
  · exact exists_394 hd
  · exact exists_395 hd
  · exact exists_396 hd
  · exact exists_397 hd
  · exact exists_398 hd
  · exact exists_399 hd
  · exact exists_400 hd
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_401 hd
  · exact exists_402 hd
  · exact exists_403 hd
  · exact exists_404 hd
  · exact exists_405 hd
  · exact exists_406 hd
  · exact exists_407 hd
  · exact exists_408 hd
  · exact exists_409 hd
  · exact exists_410 hd
  · exact exists_411 hd
  · exact exists_412 hd
  · exact exists_413 hd
  · exact exists_414 hd
  · exact exists_415 hd
  · exact exists_416 hd
  · exact exists_417 hd
  · exact exists_418 hd
  · exact exists_419 hd
  · exact exists_420 hd
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_421 hd
  · exact exists_422 hd
  · exact exists_423 hd
  · exact exists_424 hd
  · exact exists_425 hd
  · exact exists_426 hd
  · exact exists_427 hd
  · exact exists_428 hd
  · exact exists_429 hd
  · exact exists_430 hd
  · exact exists_431 hd
  · exact exists_432 hd
  · exact exists_433 hd
  · exact exists_434 hd
  · exact exists_435 hd
  · exact exists_436 hd
  · exact exists_437 hd
  · exact exists_438 hd
  · exact exists_439 hd
  · exact exists_440 hd
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_441 hd
  · exact exists_442 hd
  · exact exists_443 hd
  · exact exists_444 hd
  · exact exists_445 hd
  · exact exists_446 hd
  · exact exists_447 hd
  · exact exists_448 hd
  · exact exists_449 hd
  · exact exists_450 hd
  · exact exists_451 hd
  · exact exists_452 hd
  · exact exists_453 hd
  · exact exists_454 hd
  · exact exists_455 hd
  · exact exists_456 hd
  · exact exists_457 hd
  · exact exists_458 hd
  · exact exists_459 hd
  · exact exists_460 hd
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_461 hd
  · exact exists_462 hd
  · exact exists_463 hd
  · exact exists_464 hd
  · exact exists_465 hd
  · exact exists_466 hd
  · exact exists_467 hd
  · exact exists_468 hd
  · exact exists_469 hd
  · exact exists_470 hd
  · exact exists_471 hd
  · exact exists_472 hd
  · exact exists_473 hd
  · exact exists_474 hd
  · exact exists_475 hd
  · exact exists_476 hd
  · exact exists_477 hd
  · exact exists_478 hd
  · exact exists_479 hd
  · exact exists_480 hd
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_481 hd
  · exact exists_482 hd
  · exact exists_483 hd
  · exact exists_484 hd
  · exact exists_485 hd
  · exact exists_486 hd
  · exact exists_487 hd
  · exact exists_488 hd
  · exact exists_489 hd
  · exact exists_490 hd
  · exact exists_491 hd
  · exact exists_492 hd
  · exact exists_493 hd
  · exact exists_494 hd
  · exact exists_495 hd
  · exact exists_496 hd
  · exact exists_497 hd
  · exact exists_498 hd
  · exact exists_499 hd
  · exact exists_500 hd

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 500) (hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221) hd
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) hd
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) hd
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) hd
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301) hd
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321) hd
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) hd
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) hd
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) hd
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) hd
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) hd
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hd
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hd
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hd
  exact exists_block_481_500 n h481 hN hd

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hn hN hd
  exact exists_of_range n hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1.H2 := by
  intro h1 h2 n hn h0 hd
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h h0 hd
  · exact h1 n hn h hd

end OMA.R_oeis_a243374_R1_H2_R1
