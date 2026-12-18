import OMAReductions.R_oeis_a188542_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 has a prime in the interval [n^3 - n, n^3 + n].
  The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a188542_R1_H2_R1

private theorem exists_201 :
    ∃ p : ℕ, p.Prime ∧ 201 ^ 3 - 201 ≤ p ∧ p ≤ 201 ^ 3 + 201 := by
  refine ⟨8120459, by norm_num, by decide, by decide⟩
private theorem exists_202 :
    ∃ p : ℕ, p.Prime ∧ 202 ^ 3 - 202 ≤ p ∧ p ≤ 202 ^ 3 + 202 := by
  refine ⟨8242207, by norm_num, by decide, by decide⟩
private theorem exists_203 :
    ∃ p : ℕ, p.Prime ∧ 203 ^ 3 - 203 ≤ p ∧ p ≤ 203 ^ 3 + 203 := by
  refine ⟨8365229, by norm_num, by decide, by decide⟩
private theorem exists_204 :
    ∃ p : ℕ, p.Prime ∧ 204 ^ 3 - 204 ≤ p ∧ p ≤ 204 ^ 3 + 204 := by
  refine ⟨8489473, by norm_num, by decide, by decide⟩
private theorem exists_205 :
    ∃ p : ℕ, p.Prime ∧ 205 ^ 3 - 205 ≤ p ∧ p ≤ 205 ^ 3 + 205 := by
  refine ⟨8614939, by norm_num, by decide, by decide⟩
private theorem exists_206 :
    ∃ p : ℕ, p.Prime ∧ 206 ^ 3 - 206 ≤ p ∧ p ≤ 206 ^ 3 + 206 := by
  refine ⟨8741639, by norm_num, by decide, by decide⟩
private theorem exists_207 :
    ∃ p : ℕ, p.Prime ∧ 207 ^ 3 - 207 ≤ p ∧ p ≤ 207 ^ 3 + 207 := by
  refine ⟨8869547, by norm_num, by decide, by decide⟩
private theorem exists_208 :
    ∃ p : ℕ, p.Prime ∧ 208 ^ 3 - 208 ≤ p ∧ p ≤ 208 ^ 3 + 208 := by
  refine ⟨8998709, by norm_num, by decide, by decide⟩
private theorem exists_209 :
    ∃ p : ℕ, p.Prime ∧ 209 ^ 3 - 209 ≤ p ∧ p ≤ 209 ^ 3 + 209 := by
  refine ⟨9129149, by norm_num, by decide, by decide⟩
private theorem exists_210 :
    ∃ p : ℕ, p.Prime ∧ 210 ^ 3 - 210 ≤ p ∧ p ≤ 210 ^ 3 + 210 := by
  refine ⟨9260803, by norm_num, by decide, by decide⟩
private theorem exists_211 :
    ∃ p : ℕ, p.Prime ∧ 211 ^ 3 - 211 ≤ p ∧ p ≤ 211 ^ 3 + 211 := by
  refine ⟨9393739, by norm_num, by decide, by decide⟩
private theorem exists_212 :
    ∃ p : ℕ, p.Prime ∧ 212 ^ 3 - 212 ≤ p ∧ p ≤ 212 ^ 3 + 212 := by
  refine ⟨9527933, by norm_num, by decide, by decide⟩
private theorem exists_213 :
    ∃ p : ℕ, p.Prime ∧ 213 ^ 3 - 213 ≤ p ∧ p ≤ 213 ^ 3 + 213 := by
  refine ⟨9663391, by norm_num, by decide, by decide⟩
private theorem exists_214 :
    ∃ p : ℕ, p.Prime ∧ 214 ^ 3 - 214 ≤ p ∧ p ≤ 214 ^ 3 + 214 := by
  refine ⟨9800137, by norm_num, by decide, by decide⟩
private theorem exists_215 :
    ∃ p : ℕ, p.Prime ∧ 215 ^ 3 - 215 ≤ p ∧ p ≤ 215 ^ 3 + 215 := by
  refine ⟨9938179, by norm_num, by decide, by decide⟩
private theorem exists_216 :
    ∃ p : ℕ, p.Prime ∧ 216 ^ 3 - 216 ≤ p ∧ p ≤ 216 ^ 3 + 216 := by
  refine ⟨10077493, by norm_num, by decide, by decide⟩
private theorem exists_217 :
    ∃ p : ℕ, p.Prime ∧ 217 ^ 3 - 217 ≤ p ∧ p ≤ 217 ^ 3 + 217 := by
  refine ⟨10218101, by norm_num, by decide, by decide⟩
private theorem exists_218 :
    ∃ p : ℕ, p.Prime ∧ 218 ^ 3 - 218 ≤ p ∧ p ≤ 218 ^ 3 + 218 := by
  refine ⟨10360019, by norm_num, by decide, by decide⟩
private theorem exists_219 :
    ∃ p : ℕ, p.Prime ∧ 219 ^ 3 - 219 ≤ p ∧ p ≤ 219 ^ 3 + 219 := by
  refine ⟨10503277, by norm_num, by decide, by decide⟩
private theorem exists_220 :
    ∃ p : ℕ, p.Prime ∧ 220 ^ 3 - 220 ≤ p ∧ p ≤ 220 ^ 3 + 220 := by
  refine ⟨10647829, by norm_num, by decide, by decide⟩
private theorem exists_221 :
    ∃ p : ℕ, p.Prime ∧ 221 ^ 3 - 221 ≤ p ∧ p ≤ 221 ^ 3 + 221 := by
  refine ⟨10793641, by norm_num, by decide, by decide⟩
private theorem exists_222 :
    ∃ p : ℕ, p.Prime ∧ 222 ^ 3 - 222 ≤ p ∧ p ≤ 222 ^ 3 + 222 := by
  refine ⟨10940837, by norm_num, by decide, by decide⟩
private theorem exists_223 :
    ∃ p : ℕ, p.Prime ∧ 223 ^ 3 - 223 ≤ p ∧ p ≤ 223 ^ 3 + 223 := by
  refine ⟨11089367, by norm_num, by decide, by decide⟩
private theorem exists_224 :
    ∃ p : ℕ, p.Prime ∧ 224 ^ 3 - 224 ≤ p ∧ p ≤ 224 ^ 3 + 224 := by
  refine ⟨11239223, by norm_num, by decide, by decide⟩
private theorem exists_225 :
    ∃ p : ℕ, p.Prime ∧ 225 ^ 3 - 225 ≤ p ∧ p ≤ 225 ^ 3 + 225 := by
  refine ⟨11390411, by norm_num, by decide, by decide⟩
private theorem exists_226 :
    ∃ p : ℕ, p.Prime ∧ 226 ^ 3 - 226 ≤ p ∧ p ≤ 226 ^ 3 + 226 := by
  refine ⟨11542997, by norm_num, by decide, by decide⟩
private theorem exists_227 :
    ∃ p : ℕ, p.Prime ∧ 227 ^ 3 - 227 ≤ p ∧ p ≤ 227 ^ 3 + 227 := by
  refine ⟨11696887, by norm_num, by decide, by decide⟩
private theorem exists_228 :
    ∃ p : ℕ, p.Prime ∧ 228 ^ 3 - 228 ≤ p ∧ p ≤ 228 ^ 3 + 228 := by
  refine ⟨11852129, by norm_num, by decide, by decide⟩
private theorem exists_229 :
    ∃ p : ℕ, p.Prime ∧ 229 ^ 3 - 229 ≤ p ∧ p ≤ 229 ^ 3 + 229 := by
  refine ⟨12008771, by norm_num, by decide, by decide⟩
private theorem exists_230 :
    ∃ p : ℕ, p.Prime ∧ 230 ^ 3 - 230 ≤ p ∧ p ≤ 230 ^ 3 + 230 := by
  refine ⟨12166771, by norm_num, by decide, by decide⟩
private theorem exists_231 :
    ∃ p : ℕ, p.Prime ∧ 231 ^ 3 - 231 ≤ p ∧ p ≤ 231 ^ 3 + 231 := by
  refine ⟨12326179, by norm_num, by decide, by decide⟩
private theorem exists_232 :
    ∃ p : ℕ, p.Prime ∧ 232 ^ 3 - 232 ≤ p ∧ p ≤ 232 ^ 3 + 232 := by
  refine ⟨12486997, by norm_num, by decide, by decide⟩
private theorem exists_233 :
    ∃ p : ℕ, p.Prime ∧ 233 ^ 3 - 233 ≤ p ∧ p ≤ 233 ^ 3 + 233 := by
  refine ⟨12649111, by norm_num, by decide, by decide⟩
private theorem exists_234 :
    ∃ p : ℕ, p.Prime ∧ 234 ^ 3 - 234 ≤ p ∧ p ≤ 234 ^ 3 + 234 := by
  refine ⟨12812687, by norm_num, by decide, by decide⟩
private theorem exists_235 :
    ∃ p : ℕ, p.Prime ∧ 235 ^ 3 - 235 ≤ p ∧ p ≤ 235 ^ 3 + 235 := by
  refine ⟨12977651, by norm_num, by decide, by decide⟩
private theorem exists_236 :
    ∃ p : ℕ, p.Prime ∧ 236 ^ 3 - 236 ≤ p ∧ p ≤ 236 ^ 3 + 236 := by
  refine ⟨13144049, by norm_num, by decide, by decide⟩
private theorem exists_237 :
    ∃ p : ℕ, p.Prime ∧ 237 ^ 3 - 237 ≤ p ∧ p ≤ 237 ^ 3 + 237 := by
  refine ⟨13311817, by norm_num, by decide, by decide⟩
private theorem exists_238 :
    ∃ p : ℕ, p.Prime ∧ 238 ^ 3 - 238 ≤ p ∧ p ≤ 238 ^ 3 + 238 := by
  refine ⟨13481047, by norm_num, by decide, by decide⟩
private theorem exists_239 :
    ∃ p : ℕ, p.Prime ∧ 239 ^ 3 - 239 ≤ p ∧ p ≤ 239 ^ 3 + 239 := by
  refine ⟨13651681, by norm_num, by decide, by decide⟩
private theorem exists_240 :
    ∃ p : ℕ, p.Prime ∧ 240 ^ 3 - 240 ≤ p ∧ p ≤ 240 ^ 3 + 240 := by
  refine ⟨13823767, by norm_num, by decide, by decide⟩
private theorem exists_241 :
    ∃ p : ℕ, p.Prime ∧ 241 ^ 3 - 241 ≤ p ∧ p ≤ 241 ^ 3 + 241 := by
  refine ⟨13997303, by norm_num, by decide, by decide⟩
private theorem exists_242 :
    ∃ p : ℕ, p.Prime ∧ 242 ^ 3 - 242 ≤ p ∧ p ≤ 242 ^ 3 + 242 := by
  refine ⟨14172247, by norm_num, by decide, by decide⟩
private theorem exists_243 :
    ∃ p : ℕ, p.Prime ∧ 243 ^ 3 - 243 ≤ p ∧ p ≤ 243 ^ 3 + 243 := by
  refine ⟨14348671, by norm_num, by decide, by decide⟩
private theorem exists_244 :
    ∃ p : ℕ, p.Prime ∧ 244 ^ 3 - 244 ≤ p ∧ p ≤ 244 ^ 3 + 244 := by
  refine ⟨14526541, by norm_num, by decide, by decide⟩
private theorem exists_245 :
    ∃ p : ℕ, p.Prime ∧ 245 ^ 3 - 245 ≤ p ∧ p ≤ 245 ^ 3 + 245 := by
  refine ⟨14705881, by norm_num, by decide, by decide⟩
private theorem exists_246 :
    ∃ p : ℕ, p.Prime ∧ 246 ^ 3 - 246 ≤ p ∧ p ≤ 246 ^ 3 + 246 := by
  refine ⟨14886701, by norm_num, by decide, by decide⟩
private theorem exists_247 :
    ∃ p : ℕ, p.Prime ∧ 247 ^ 3 - 247 ≤ p ∧ p ≤ 247 ^ 3 + 247 := by
  refine ⟨15068981, by norm_num, by decide, by decide⟩
private theorem exists_248 :
    ∃ p : ℕ, p.Prime ∧ 248 ^ 3 - 248 ≤ p ∧ p ≤ 248 ^ 3 + 248 := by
  refine ⟨15252761, by norm_num, by decide, by decide⟩
private theorem exists_249 :
    ∃ p : ℕ, p.Prime ∧ 249 ^ 3 - 249 ≤ p ∧ p ≤ 249 ^ 3 + 249 := by
  refine ⟨15438019, by norm_num, by decide, by decide⟩
private theorem exists_250 :
    ∃ p : ℕ, p.Prime ∧ 250 ^ 3 - 250 ≤ p ∧ p ≤ 250 ^ 3 + 250 := by
  refine ⟨15624769, by norm_num, by decide, by decide⟩
private theorem exists_251 :
    ∃ p : ℕ, p.Prime ∧ 251 ^ 3 - 251 ≤ p ∧ p ≤ 251 ^ 3 + 251 := by
  refine ⟨15813013, by norm_num, by decide, by decide⟩
private theorem exists_252 :
    ∃ p : ℕ, p.Prime ∧ 252 ^ 3 - 252 ≤ p ∧ p ≤ 252 ^ 3 + 252 := by
  refine ⟨16002757, by norm_num, by decide, by decide⟩
private theorem exists_253 :
    ∃ p : ℕ, p.Prime ∧ 253 ^ 3 - 253 ≤ p ∧ p ≤ 253 ^ 3 + 253 := by
  refine ⟨16194029, by norm_num, by decide, by decide⟩
private theorem exists_254 :
    ∃ p : ℕ, p.Prime ∧ 254 ^ 3 - 254 ≤ p ∧ p ≤ 254 ^ 3 + 254 := by
  refine ⟨16386841, by norm_num, by decide, by decide⟩
private theorem exists_255 :
    ∃ p : ℕ, p.Prime ∧ 255 ^ 3 - 255 ≤ p ∧ p ≤ 255 ^ 3 + 255 := by
  refine ⟨16581139, by norm_num, by decide, by decide⟩
private theorem exists_256 :
    ∃ p : ℕ, p.Prime ∧ 256 ^ 3 - 256 ≤ p ∧ p ≤ 256 ^ 3 + 256 := by
  refine ⟨16776961, by norm_num, by decide, by decide⟩
private theorem exists_257 :
    ∃ p : ℕ, p.Prime ∧ 257 ^ 3 - 257 ≤ p ∧ p ≤ 257 ^ 3 + 257 := by
  refine ⟨16974341, by norm_num, by decide, by decide⟩
private theorem exists_258 :
    ∃ p : ℕ, p.Prime ∧ 258 ^ 3 - 258 ≤ p ∧ p ≤ 258 ^ 3 + 258 := by
  refine ⟨17173259, by norm_num, by decide, by decide⟩
private theorem exists_259 :
    ∃ p : ℕ, p.Prime ∧ 259 ^ 3 - 259 ≤ p ∧ p ≤ 259 ^ 3 + 259 := by
  refine ⟨17373721, by norm_num, by decide, by decide⟩
private theorem exists_260 :
    ∃ p : ℕ, p.Prime ∧ 260 ^ 3 - 260 ≤ p ∧ p ≤ 260 ^ 3 + 260 := by
  refine ⟨17575781, by norm_num, by decide, by decide⟩
private theorem exists_261 :
    ∃ p : ℕ, p.Prime ∧ 261 ^ 3 - 261 ≤ p ∧ p ≤ 261 ^ 3 + 261 := by
  refine ⟨17779343, by norm_num, by decide, by decide⟩
private theorem exists_262 :
    ∃ p : ℕ, p.Prime ∧ 262 ^ 3 - 262 ≤ p ∧ p ≤ 262 ^ 3 + 262 := by
  refine ⟨17984467, by norm_num, by decide, by decide⟩
private theorem exists_263 :
    ∃ p : ℕ, p.Prime ∧ 263 ^ 3 - 263 ≤ p ∧ p ≤ 263 ^ 3 + 263 := by
  refine ⟨18191213, by norm_num, by decide, by decide⟩
private theorem exists_264 :
    ∃ p : ℕ, p.Prime ∧ 264 ^ 3 - 264 ≤ p ∧ p ≤ 264 ^ 3 + 264 := by
  refine ⟨18399481, by norm_num, by decide, by decide⟩
private theorem exists_265 :
    ∃ p : ℕ, p.Prime ∧ 265 ^ 3 - 265 ≤ p ∧ p ≤ 265 ^ 3 + 265 := by
  refine ⟨18609361, by norm_num, by decide, by decide⟩
private theorem exists_266 :
    ∃ p : ℕ, p.Prime ∧ 266 ^ 3 - 266 ≤ p ∧ p ≤ 266 ^ 3 + 266 := by
  refine ⟨18820847, by norm_num, by decide, by decide⟩
private theorem exists_267 :
    ∃ p : ℕ, p.Prime ∧ 267 ^ 3 - 267 ≤ p ∧ p ≤ 267 ^ 3 + 267 := by
  refine ⟨19033921, by norm_num, by decide, by decide⟩
private theorem exists_268 :
    ∃ p : ℕ, p.Prime ∧ 268 ^ 3 - 268 ≤ p ∧ p ≤ 268 ^ 3 + 268 := by
  refine ⟨19248569, by norm_num, by decide, by decide⟩
private theorem exists_269 :
    ∃ p : ℕ, p.Prime ∧ 269 ^ 3 - 269 ≤ p ∧ p ≤ 269 ^ 3 + 269 := by
  refine ⟨19464857, by norm_num, by decide, by decide⟩
private theorem exists_270 :
    ∃ p : ℕ, p.Prime ∧ 270 ^ 3 - 270 ≤ p ∧ p ≤ 270 ^ 3 + 270 := by
  refine ⟨19682743, by norm_num, by decide, by decide⟩
private theorem exists_271 :
    ∃ p : ℕ, p.Prime ∧ 271 ^ 3 - 271 ≤ p ∧ p ≤ 271 ^ 3 + 271 := by
  refine ⟨19902241, by norm_num, by decide, by decide⟩
private theorem exists_272 :
    ∃ p : ℕ, p.Prime ∧ 272 ^ 3 - 272 ≤ p ∧ p ≤ 272 ^ 3 + 272 := by
  refine ⟨20123377, by norm_num, by decide, by decide⟩
private theorem exists_273 :
    ∃ p : ℕ, p.Prime ∧ 273 ^ 3 - 273 ≤ p ∧ p ≤ 273 ^ 3 + 273 := by
  refine ⟨20346187, by norm_num, by decide, by decide⟩
private theorem exists_274 :
    ∃ p : ℕ, p.Prime ∧ 274 ^ 3 - 274 ≤ p ∧ p ≤ 274 ^ 3 + 274 := by
  refine ⟨20570551, by norm_num, by decide, by decide⟩
private theorem exists_275 :
    ∃ p : ℕ, p.Prime ∧ 275 ^ 3 - 275 ≤ p ∧ p ≤ 275 ^ 3 + 275 := by
  refine ⟨20796619, by norm_num, by decide, by decide⟩
private theorem exists_276 :
    ∃ p : ℕ, p.Prime ∧ 276 ^ 3 - 276 ≤ p ∧ p ≤ 276 ^ 3 + 276 := by
  refine ⟨21024313, by norm_num, by decide, by decide⟩
private theorem exists_277 :
    ∃ p : ℕ, p.Prime ∧ 277 ^ 3 - 277 ≤ p ∧ p ≤ 277 ^ 3 + 277 := by
  refine ⟨21253657, by norm_num, by decide, by decide⟩
private theorem exists_278 :
    ∃ p : ℕ, p.Prime ∧ 278 ^ 3 - 278 ≤ p ∧ p ≤ 278 ^ 3 + 278 := by
  refine ⟨21484681, by norm_num, by decide, by decide⟩
private theorem exists_279 :
    ∃ p : ℕ, p.Prime ∧ 279 ^ 3 - 279 ≤ p ∧ p ≤ 279 ^ 3 + 279 := by
  refine ⟨21717373, by norm_num, by decide, by decide⟩
private theorem exists_280 :
    ∃ p : ℕ, p.Prime ∧ 280 ^ 3 - 280 ≤ p ∧ p ≤ 280 ^ 3 + 280 := by
  refine ⟨21951731, by norm_num, by decide, by decide⟩
private theorem exists_281 :
    ∃ p : ℕ, p.Prime ∧ 281 ^ 3 - 281 ≤ p ∧ p ≤ 281 ^ 3 + 281 := by
  refine ⟨22187773, by norm_num, by decide, by decide⟩
private theorem exists_282 :
    ∃ p : ℕ, p.Prime ∧ 282 ^ 3 - 282 ≤ p ∧ p ≤ 282 ^ 3 + 282 := by
  refine ⟨22425517, by norm_num, by decide, by decide⟩
private theorem exists_283 :
    ∃ p : ℕ, p.Prime ∧ 283 ^ 3 - 283 ≤ p ∧ p ≤ 283 ^ 3 + 283 := by
  refine ⟨22664933, by norm_num, by decide, by decide⟩
private theorem exists_284 :
    ∃ p : ℕ, p.Prime ∧ 284 ^ 3 - 284 ≤ p ∧ p ≤ 284 ^ 3 + 284 := by
  refine ⟨22906033, by norm_num, by decide, by decide⟩
private theorem exists_285 :
    ∃ p : ℕ, p.Prime ∧ 285 ^ 3 - 285 ≤ p ∧ p ≤ 285 ^ 3 + 285 := by
  refine ⟨23148857, by norm_num, by decide, by decide⟩
private theorem exists_286 :
    ∃ p : ℕ, p.Prime ∧ 286 ^ 3 - 286 ≤ p ∧ p ≤ 286 ^ 3 + 286 := by
  refine ⟨23393371, by norm_num, by decide, by decide⟩
private theorem exists_287 :
    ∃ p : ℕ, p.Prime ∧ 287 ^ 3 - 287 ≤ p ∧ p ≤ 287 ^ 3 + 287 := by
  refine ⟨23639659, by norm_num, by decide, by decide⟩
private theorem exists_288 :
    ∃ p : ℕ, p.Prime ∧ 288 ^ 3 - 288 ≤ p ∧ p ≤ 288 ^ 3 + 288 := by
  refine ⟨23887597, by norm_num, by decide, by decide⟩
private theorem exists_289 :
    ∃ p : ℕ, p.Prime ∧ 289 ^ 3 - 289 ≤ p ∧ p ≤ 289 ^ 3 + 289 := by
  refine ⟨24137299, by norm_num, by decide, by decide⟩
private theorem exists_290 :
    ∃ p : ℕ, p.Prime ∧ 290 ^ 3 - 290 ≤ p ∧ p ≤ 290 ^ 3 + 290 := by
  refine ⟨24388711, by norm_num, by decide, by decide⟩
private theorem exists_291 :
    ∃ p : ℕ, p.Prime ∧ 291 ^ 3 - 291 ≤ p ∧ p ≤ 291 ^ 3 + 291 := by
  refine ⟨24641893, by norm_num, by decide, by decide⟩
private theorem exists_292 :
    ∃ p : ℕ, p.Prime ∧ 292 ^ 3 - 292 ≤ p ∧ p ≤ 292 ^ 3 + 292 := by
  refine ⟨24896797, by norm_num, by decide, by decide⟩
private theorem exists_293 :
    ∃ p : ℕ, p.Prime ∧ 293 ^ 3 - 293 ≤ p ∧ p ≤ 293 ^ 3 + 293 := by
  refine ⟨25153483, by norm_num, by decide, by decide⟩
private theorem exists_294 :
    ∃ p : ℕ, p.Prime ∧ 294 ^ 3 - 294 ≤ p ∧ p ≤ 294 ^ 3 + 294 := by
  refine ⟨25411891, by norm_num, by decide, by decide⟩
private theorem exists_295 :
    ∃ p : ℕ, p.Prime ∧ 295 ^ 3 - 295 ≤ p ∧ p ≤ 295 ^ 3 + 295 := by
  refine ⟨25672081, by norm_num, by decide, by decide⟩
private theorem exists_296 :
    ∃ p : ℕ, p.Prime ∧ 296 ^ 3 - 296 ≤ p ∧ p ≤ 296 ^ 3 + 296 := by
  refine ⟨25934047, by norm_num, by decide, by decide⟩
private theorem exists_297 :
    ∃ p : ℕ, p.Prime ∧ 297 ^ 3 - 297 ≤ p ∧ p ≤ 297 ^ 3 + 297 := by
  refine ⟨26197777, by norm_num, by decide, by decide⟩
private theorem exists_298 :
    ∃ p : ℕ, p.Prime ∧ 298 ^ 3 - 298 ≤ p ∧ p ≤ 298 ^ 3 + 298 := by
  refine ⟨26463337, by norm_num, by decide, by decide⟩
private theorem exists_299 :
    ∃ p : ℕ, p.Prime ∧ 299 ^ 3 - 299 ≤ p ∧ p ≤ 299 ^ 3 + 299 := by
  refine ⟨26730601, by norm_num, by decide, by decide⟩
private theorem exists_300 :
    ∃ p : ℕ, p.Prime ∧ 300 ^ 3 - 300 ≤ p ∧ p ≤ 300 ^ 3 + 300 := by
  refine ⟨26999711, by norm_num, by decide, by decide⟩
private theorem exists_301 :
    ∃ p : ℕ, p.Prime ∧ 301 ^ 3 - 301 ≤ p ∧ p ≤ 301 ^ 3 + 301 := by
  refine ⟨27270611, by norm_num, by decide, by decide⟩
private theorem exists_302 :
    ∃ p : ℕ, p.Prime ∧ 302 ^ 3 - 302 ≤ p ∧ p ≤ 302 ^ 3 + 302 := by
  refine ⟨27543311, by norm_num, by decide, by decide⟩
private theorem exists_303 :
    ∃ p : ℕ, p.Prime ∧ 303 ^ 3 - 303 ≤ p ∧ p ≤ 303 ^ 3 + 303 := by
  refine ⟨27817837, by norm_num, by decide, by decide⟩
private theorem exists_304 :
    ∃ p : ℕ, p.Prime ∧ 304 ^ 3 - 304 ≤ p ∧ p ≤ 304 ^ 3 + 304 := by
  refine ⟨28094167, by norm_num, by decide, by decide⟩
private theorem exists_305 :
    ∃ p : ℕ, p.Prime ∧ 305 ^ 3 - 305 ≤ p ∧ p ≤ 305 ^ 3 + 305 := by
  refine ⟨28372321, by norm_num, by decide, by decide⟩
private theorem exists_306 :
    ∃ p : ℕ, p.Prime ∧ 306 ^ 3 - 306 ≤ p ∧ p ≤ 306 ^ 3 + 306 := by
  refine ⟨28652329, by norm_num, by decide, by decide⟩
private theorem exists_307 :
    ∃ p : ℕ, p.Prime ∧ 307 ^ 3 - 307 ≤ p ∧ p ≤ 307 ^ 3 + 307 := by
  refine ⟨28934137, by norm_num, by decide, by decide⟩
private theorem exists_308 :
    ∃ p : ℕ, p.Prime ∧ 308 ^ 3 - 308 ≤ p ∧ p ≤ 308 ^ 3 + 308 := by
  refine ⟨29217823, by norm_num, by decide, by decide⟩
private theorem exists_309 :
    ∃ p : ℕ, p.Prime ∧ 309 ^ 3 - 309 ≤ p ∧ p ≤ 309 ^ 3 + 309 := by
  refine ⟨29503337, by norm_num, by decide, by decide⟩
private theorem exists_310 :
    ∃ p : ℕ, p.Prime ∧ 310 ^ 3 - 310 ≤ p ∧ p ≤ 310 ^ 3 + 310 := by
  refine ⟨29790697, by norm_num, by decide, by decide⟩
private theorem exists_311 :
    ∃ p : ℕ, p.Prime ∧ 311 ^ 3 - 311 ≤ p ∧ p ≤ 311 ^ 3 + 311 := by
  refine ⟨30079943, by norm_num, by decide, by decide⟩
private theorem exists_312 :
    ∃ p : ℕ, p.Prime ∧ 312 ^ 3 - 312 ≤ p ∧ p ≤ 312 ^ 3 + 312 := by
  refine ⟨30371023, by norm_num, by decide, by decide⟩
private theorem exists_313 :
    ∃ p : ℕ, p.Prime ∧ 313 ^ 3 - 313 ≤ p ∧ p ≤ 313 ^ 3 + 313 := by
  refine ⟨30664001, by norm_num, by decide, by decide⟩
private theorem exists_314 :
    ∃ p : ℕ, p.Prime ∧ 314 ^ 3 - 314 ≤ p ∧ p ≤ 314 ^ 3 + 314 := by
  refine ⟨30958841, by norm_num, by decide, by decide⟩
private theorem exists_315 :
    ∃ p : ℕ, p.Prime ∧ 315 ^ 3 - 315 ≤ p ∧ p ≤ 315 ^ 3 + 315 := by
  refine ⟨31255573, by norm_num, by decide, by decide⟩
private theorem exists_316 :
    ∃ p : ℕ, p.Prime ∧ 316 ^ 3 - 316 ≤ p ∧ p ≤ 316 ^ 3 + 316 := by
  refine ⟨31554181, by norm_num, by decide, by decide⟩
private theorem exists_317 :
    ∃ p : ℕ, p.Prime ∧ 317 ^ 3 - 317 ≤ p ∧ p ≤ 317 ^ 3 + 317 := by
  refine ⟨31854721, by norm_num, by decide, by decide⟩
private theorem exists_318 :
    ∃ p : ℕ, p.Prime ∧ 318 ^ 3 - 318 ≤ p ∧ p ≤ 318 ^ 3 + 318 := by
  refine ⟨32157121, by norm_num, by decide, by decide⟩
private theorem exists_319 :
    ∃ p : ℕ, p.Prime ∧ 319 ^ 3 - 319 ≤ p ∧ p ≤ 319 ^ 3 + 319 := by
  refine ⟨32461453, by norm_num, by decide, by decide⟩
private theorem exists_320 :
    ∃ p : ℕ, p.Prime ∧ 320 ^ 3 - 320 ≤ p ∧ p ≤ 320 ^ 3 + 320 := by
  refine ⟨32767703, by norm_num, by decide, by decide⟩
private theorem exists_321 :
    ∃ p : ℕ, p.Prime ∧ 321 ^ 3 - 321 ≤ p ∧ p ≤ 321 ^ 3 + 321 := by
  refine ⟨33075841, by norm_num, by decide, by decide⟩
private theorem exists_322 :
    ∃ p : ℕ, p.Prime ∧ 322 ^ 3 - 322 ≤ p ∧ p ≤ 322 ^ 3 + 322 := by
  refine ⟨33385927, by norm_num, by decide, by decide⟩
private theorem exists_323 :
    ∃ p : ℕ, p.Prime ∧ 323 ^ 3 - 323 ≤ p ∧ p ≤ 323 ^ 3 + 323 := by
  refine ⟨33697991, by norm_num, by decide, by decide⟩
private theorem exists_324 :
    ∃ p : ℕ, p.Prime ∧ 324 ^ 3 - 324 ≤ p ∧ p ≤ 324 ^ 3 + 324 := by
  refine ⟨34011931, by norm_num, by decide, by decide⟩
private theorem exists_325 :
    ∃ p : ℕ, p.Prime ∧ 325 ^ 3 - 325 ≤ p ∧ p ≤ 325 ^ 3 + 325 := by
  refine ⟨34327829, by norm_num, by decide, by decide⟩
private theorem exists_326 :
    ∃ p : ℕ, p.Prime ∧ 326 ^ 3 - 326 ≤ p ∧ p ≤ 326 ^ 3 + 326 := by
  refine ⟨34645669, by norm_num, by decide, by decide⟩
private theorem exists_327 :
    ∃ p : ℕ, p.Prime ∧ 327 ^ 3 - 327 ≤ p ∧ p ≤ 327 ^ 3 + 327 := by
  refine ⟨34965457, by norm_num, by decide, by decide⟩
private theorem exists_328 :
    ∃ p : ℕ, p.Prime ∧ 328 ^ 3 - 328 ≤ p ∧ p ≤ 328 ^ 3 + 328 := by
  refine ⟨35287243, by norm_num, by decide, by decide⟩
private theorem exists_329 :
    ∃ p : ℕ, p.Prime ∧ 329 ^ 3 - 329 ≤ p ∧ p ≤ 329 ^ 3 + 329 := by
  refine ⟨35610961, by norm_num, by decide, by decide⟩
private theorem exists_330 :
    ∃ p : ℕ, p.Prime ∧ 330 ^ 3 - 330 ≤ p ∧ p ≤ 330 ^ 3 + 330 := by
  refine ⟨35936689, by norm_num, by decide, by decide⟩
private theorem exists_331 :
    ∃ p : ℕ, p.Prime ∧ 331 ^ 3 - 331 ≤ p ∧ p ≤ 331 ^ 3 + 331 := by
  refine ⟨36264373, by norm_num, by decide, by decide⟩
private theorem exists_332 :
    ∃ p : ℕ, p.Prime ∧ 332 ^ 3 - 332 ≤ p ∧ p ≤ 332 ^ 3 + 332 := by
  refine ⟨36594053, by norm_num, by decide, by decide⟩
private theorem exists_333 :
    ∃ p : ℕ, p.Prime ∧ 333 ^ 3 - 333 ≤ p ∧ p ≤ 333 ^ 3 + 333 := by
  refine ⟨36925709, by norm_num, by decide, by decide⟩
private theorem exists_334 :
    ∃ p : ℕ, p.Prime ∧ 334 ^ 3 - 334 ≤ p ∧ p ≤ 334 ^ 3 + 334 := by
  refine ⟨37259381, by norm_num, by decide, by decide⟩
private theorem exists_335 :
    ∃ p : ℕ, p.Prime ∧ 335 ^ 3 - 335 ≤ p ∧ p ≤ 335 ^ 3 + 335 := by
  refine ⟨37595069, by norm_num, by decide, by decide⟩
private theorem exists_336 :
    ∃ p : ℕ, p.Prime ∧ 336 ^ 3 - 336 ≤ p ∧ p ≤ 336 ^ 3 + 336 := by
  refine ⟨37932731, by norm_num, by decide, by decide⟩
private theorem exists_337 :
    ∃ p : ℕ, p.Prime ∧ 337 ^ 3 - 337 ≤ p ∧ p ≤ 337 ^ 3 + 337 := by
  refine ⟨38272433, by norm_num, by decide, by decide⟩
private theorem exists_338 :
    ∃ p : ℕ, p.Prime ∧ 338 ^ 3 - 338 ≤ p ∧ p ≤ 338 ^ 3 + 338 := by
  refine ⟨38614139, by norm_num, by decide, by decide⟩
private theorem exists_339 :
    ∃ p : ℕ, p.Prime ∧ 339 ^ 3 - 339 ≤ p ∧ p ≤ 339 ^ 3 + 339 := by
  refine ⟨38957909, by norm_num, by decide, by decide⟩
private theorem exists_340 :
    ∃ p : ℕ, p.Prime ∧ 340 ^ 3 - 340 ≤ p ∧ p ≤ 340 ^ 3 + 340 := by
  refine ⟨39303661, by norm_num, by decide, by decide⟩
private theorem exists_341 :
    ∃ p : ℕ, p.Prime ∧ 341 ^ 3 - 341 ≤ p ∧ p ≤ 341 ^ 3 + 341 := by
  refine ⟨39651487, by norm_num, by decide, by decide⟩
private theorem exists_342 :
    ∃ p : ℕ, p.Prime ∧ 342 ^ 3 - 342 ≤ p ∧ p ≤ 342 ^ 3 + 342 := by
  refine ⟨40001359, by norm_num, by decide, by decide⟩
private theorem exists_343 :
    ∃ p : ℕ, p.Prime ∧ 343 ^ 3 - 343 ≤ p ∧ p ≤ 343 ^ 3 + 343 := by
  refine ⟨40353277, by norm_num, by decide, by decide⟩
private theorem exists_344 :
    ∃ p : ℕ, p.Prime ∧ 344 ^ 3 - 344 ≤ p ∧ p ≤ 344 ^ 3 + 344 := by
  refine ⟨40707341, by norm_num, by decide, by decide⟩
private theorem exists_345 :
    ∃ p : ℕ, p.Prime ∧ 345 ^ 3 - 345 ≤ p ∧ p ≤ 345 ^ 3 + 345 := by
  refine ⟨41063329, by norm_num, by decide, by decide⟩
private theorem exists_346 :
    ∃ p : ℕ, p.Prime ∧ 346 ^ 3 - 346 ≤ p ∧ p ≤ 346 ^ 3 + 346 := by
  refine ⟨41421403, by norm_num, by decide, by decide⟩
private theorem exists_347 :
    ∃ p : ℕ, p.Prime ∧ 347 ^ 3 - 347 ≤ p ∧ p ≤ 347 ^ 3 + 347 := by
  refine ⟨41781577, by norm_num, by decide, by decide⟩
private theorem exists_348 :
    ∃ p : ℕ, p.Prime ∧ 348 ^ 3 - 348 ≤ p ∧ p ≤ 348 ^ 3 + 348 := by
  refine ⟨42143861, by norm_num, by decide, by decide⟩
private theorem exists_349 :
    ∃ p : ℕ, p.Prime ∧ 349 ^ 3 - 349 ≤ p ∧ p ≤ 349 ^ 3 + 349 := by
  refine ⟨42508243, by norm_num, by decide, by decide⟩
private theorem exists_350 :
    ∃ p : ℕ, p.Prime ∧ 350 ^ 3 - 350 ≤ p ∧ p ≤ 350 ^ 3 + 350 := by
  refine ⟨42874661, by norm_num, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h1 : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h1
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h1
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h1
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h1
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h1
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1
  exact exists_block_341_350 n hcut341 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 ≤ n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 ≤ n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a188542_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a188542_R1_H2_R1
