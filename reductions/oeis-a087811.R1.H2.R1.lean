import OMAReductions.R_oeis_a087811_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 has a prime in (n(n-1), n^2) and a prime in
  (n^2, n(n+1)). The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a087811_R1_H2_R1

private theorem exists_201 :
    (∃ p : ℕ, p.Prime ∧ 201 * (201 - 1) < p ∧ p < 201 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 201 ^ 2 < p ∧ p < 201 * (201 + 1)) := by
  refine ⟨⟨40213, by norm_num, by decide, by decide⟩, ⟨40423, by norm_num, by decide, by decide⟩⟩
private theorem exists_202 :
    (∃ p : ℕ, p.Prime ∧ 202 * (202 - 1) < p ∧ p < 202 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 202 ^ 2 < p ∧ p < 202 * (202 + 1)) := by
  refine ⟨⟨40609, by norm_num, by decide, by decide⟩, ⟨40813, by norm_num, by decide, by decide⟩⟩
private theorem exists_203 :
    (∃ p : ℕ, p.Prime ∧ 203 * (203 - 1) < p ∧ p < 203 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 203 ^ 2 < p ∧ p < 203 * (203 + 1)) := by
  refine ⟨⟨41011, by norm_num, by decide, by decide⟩, ⟨41213, by norm_num, by decide, by decide⟩⟩
private theorem exists_204 :
    (∃ p : ℕ, p.Prime ∧ 204 * (204 - 1) < p ∧ p < 204 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 204 ^ 2 < p ∧ p < 204 * (204 + 1)) := by
  refine ⟨⟨41413, by norm_num, by decide, by decide⟩, ⟨41617, by norm_num, by decide, by decide⟩⟩
private theorem exists_205 :
    (∃ p : ℕ, p.Prime ∧ 205 * (205 - 1) < p ∧ p < 205 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 205 ^ 2 < p ∧ p < 205 * (205 + 1)) := by
  refine ⟨⟨41843, by norm_num, by decide, by decide⟩, ⟨42043, by norm_num, by decide, by decide⟩⟩
private theorem exists_206 :
    (∃ p : ℕ, p.Prime ∧ 206 * (206 - 1) < p ∧ p < 206 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 206 ^ 2 < p ∧ p < 206 * (206 + 1)) := by
  refine ⟨⟨42239, by norm_num, by decide, by decide⟩, ⟨42437, by norm_num, by decide, by decide⟩⟩
private theorem exists_207 :
    (∃ p : ℕ, p.Prime ∧ 207 * (207 - 1) < p ∧ p < 207 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 207 ^ 2 < p ∧ p < 207 * (207 + 1)) := by
  refine ⟨⟨42643, by norm_num, by decide, by decide⟩, ⟨42853, by norm_num, by decide, by decide⟩⟩
private theorem exists_208 :
    (∃ p : ℕ, p.Prime ∧ 208 * (208 - 1) < p ∧ p < 208 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 208 ^ 2 < p ∧ p < 208 * (208 + 1)) := by
  refine ⟨⟨43063, by norm_num, by decide, by decide⟩, ⟨43271, by norm_num, by decide, by decide⟩⟩
private theorem exists_209 :
    (∃ p : ℕ, p.Prime ∧ 209 * (209 - 1) < p ∧ p < 209 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 209 ^ 2 < p ∧ p < 209 * (209 + 1)) := by
  refine ⟨⟨43481, by norm_num, by decide, by decide⟩, ⟨43691, by norm_num, by decide, by decide⟩⟩
private theorem exists_210 :
    (∃ p : ℕ, p.Prime ∧ 210 * (210 - 1) < p ∧ p < 210 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 210 ^ 2 < p ∧ p < 210 * (210 + 1)) := by
  refine ⟨⟨43891, by norm_num, by decide, by decide⟩, ⟨44101, by norm_num, by decide, by decide⟩⟩
private theorem exists_211 :
    (∃ p : ℕ, p.Prime ∧ 211 * (211 - 1) < p ∧ p < 211 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 211 ^ 2 < p ∧ p < 211 * (211 + 1)) := by
  refine ⟨⟨44351, by norm_num, by decide, by decide⟩, ⟨44531, by norm_num, by decide, by decide⟩⟩
private theorem exists_212 :
    (∃ p : ℕ, p.Prime ∧ 212 * (212 - 1) < p ∧ p < 212 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 212 ^ 2 < p ∧ p < 212 * (212 + 1)) := by
  refine ⟨⟨44741, by norm_num, by decide, by decide⟩, ⟨44953, by norm_num, by decide, by decide⟩⟩
private theorem exists_213 :
    (∃ p : ℕ, p.Prime ∧ 213 * (213 - 1) < p ∧ p < 213 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 213 ^ 2 < p ∧ p < 213 * (213 + 1)) := by
  refine ⟨⟨45161, by norm_num, by decide, by decide⟩, ⟨45377, by norm_num, by decide, by decide⟩⟩
private theorem exists_214 :
    (∃ p : ℕ, p.Prime ∧ 214 * (214 - 1) < p ∧ p < 214 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 214 ^ 2 < p ∧ p < 214 * (214 + 1)) := by
  refine ⟨⟨45587, by norm_num, by decide, by decide⟩, ⟨45817, by norm_num, by decide, by decide⟩⟩
private theorem exists_215 :
    (∃ p : ℕ, p.Prime ∧ 215 * (215 - 1) < p ∧ p < 215 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 215 ^ 2 < p ∧ p < 215 * (215 + 1)) := by
  refine ⟨⟨46021, by norm_num, by decide, by decide⟩, ⟨46229, by norm_num, by decide, by decide⟩⟩
private theorem exists_216 :
    (∃ p : ℕ, p.Prime ∧ 216 * (216 - 1) < p ∧ p < 216 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 216 ^ 2 < p ∧ p < 216 * (216 + 1)) := by
  refine ⟨⟨46441, by norm_num, by decide, by decide⟩, ⟨46663, by norm_num, by decide, by decide⟩⟩
private theorem exists_217 :
    (∃ p : ℕ, p.Prime ∧ 217 * (217 - 1) < p ∧ p < 217 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 217 ^ 2 < p ∧ p < 217 * (217 + 1)) := by
  refine ⟨⟨46877, by norm_num, by decide, by decide⟩, ⟨47093, by norm_num, by decide, by decide⟩⟩
private theorem exists_218 :
    (∃ p : ℕ, p.Prime ∧ 218 * (218 - 1) < p ∧ p < 218 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 218 ^ 2 < p ∧ p < 218 * (218 + 1)) := by
  refine ⟨⟨47309, by norm_num, by decide, by decide⟩, ⟨47527, by norm_num, by decide, by decide⟩⟩
private theorem exists_219 :
    (∃ p : ℕ, p.Prime ∧ 219 * (219 - 1) < p ∧ p < 219 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 219 ^ 2 < p ∧ p < 219 * (219 + 1)) := by
  refine ⟨⟨47743, by norm_num, by decide, by decide⟩, ⟨47963, by norm_num, by decide, by decide⟩⟩
private theorem exists_220 :
    (∃ p : ℕ, p.Prime ∧ 220 * (220 - 1) < p ∧ p < 220 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 220 ^ 2 < p ∧ p < 220 * (220 + 1)) := by
  refine ⟨⟨48187, by norm_num, by decide, by decide⟩, ⟨48407, by norm_num, by decide, by decide⟩⟩
private theorem exists_221 :
    (∃ p : ℕ, p.Prime ∧ 221 * (221 - 1) < p ∧ p < 221 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 221 ^ 2 < p ∧ p < 221 * (221 + 1)) := by
  refine ⟨⟨48623, by norm_num, by decide, by decide⟩, ⟨48847, by norm_num, by decide, by decide⟩⟩
private theorem exists_222 :
    (∃ p : ℕ, p.Prime ∧ 222 * (222 - 1) < p ∧ p < 222 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 222 ^ 2 < p ∧ p < 222 * (222 + 1)) := by
  refine ⟨⟨49069, by norm_num, by decide, by decide⟩, ⟨49297, by norm_num, by decide, by decide⟩⟩
private theorem exists_223 :
    (∃ p : ℕ, p.Prime ∧ 223 * (223 - 1) < p ∧ p < 223 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 223 ^ 2 < p ∧ p < 223 * (223 + 1)) := by
  refine ⟨⟨49523, by norm_num, by decide, by decide⟩, ⟨49739, by norm_num, by decide, by decide⟩⟩
private theorem exists_224 :
    (∃ p : ℕ, p.Prime ∧ 224 * (224 - 1) < p ∧ p < 224 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 224 ^ 2 < p ∧ p < 224 * (224 + 1)) := by
  refine ⟨⟨49957, by norm_num, by decide, by decide⟩, ⟨50177, by norm_num, by decide, by decide⟩⟩
private theorem exists_225 :
    (∃ p : ℕ, p.Prime ∧ 225 * (225 - 1) < p ∧ p < 225 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 225 ^ 2 < p ∧ p < 225 * (225 + 1)) := by
  refine ⟨⟨50411, by norm_num, by decide, by decide⟩, ⟨50627, by norm_num, by decide, by decide⟩⟩
private theorem exists_226 :
    (∃ p : ℕ, p.Prime ∧ 226 * (226 - 1) < p ∧ p < 226 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 226 ^ 2 < p ∧ p < 226 * (226 + 1)) := by
  refine ⟨⟨50857, by norm_num, by decide, by decide⟩, ⟨51109, by norm_num, by decide, by decide⟩⟩
private theorem exists_227 :
    (∃ p : ℕ, p.Prime ∧ 227 * (227 - 1) < p ∧ p < 227 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 227 ^ 2 < p ∧ p < 227 * (227 + 1)) := by
  refine ⟨⟨51307, by norm_num, by decide, by decide⟩, ⟨51539, by norm_num, by decide, by decide⟩⟩
private theorem exists_228 :
    (∃ p : ℕ, p.Prime ∧ 228 * (228 - 1) < p ∧ p < 228 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 228 ^ 2 < p ∧ p < 228 * (228 + 1)) := by
  refine ⟨⟨51767, by norm_num, by decide, by decide⟩, ⟨51991, by norm_num, by decide, by decide⟩⟩
private theorem exists_229 :
    (∃ p : ℕ, p.Prime ∧ 229 * (229 - 1) < p ∧ p < 229 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 229 ^ 2 < p ∧ p < 229 * (229 + 1)) := by
  refine ⟨⟨52223, by norm_num, by decide, by decide⟩, ⟨52453, by norm_num, by decide, by decide⟩⟩
private theorem exists_230 :
    (∃ p : ℕ, p.Prime ∧ 230 * (230 - 1) < p ∧ p < 230 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 230 ^ 2 < p ∧ p < 230 * (230 + 1)) := by
  refine ⟨⟨52673, by norm_num, by decide, by decide⟩, ⟨52901, by norm_num, by decide, by decide⟩⟩
private theorem exists_231 :
    (∃ p : ℕ, p.Prime ∧ 231 * (231 - 1) < p ∧ p < 231 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 231 ^ 2 < p ∧ p < 231 * (231 + 1)) := by
  refine ⟨⟨53147, by norm_num, by decide, by decide⟩, ⟨53377, by norm_num, by decide, by decide⟩⟩
private theorem exists_232 :
    (∃ p : ℕ, p.Prime ∧ 232 * (232 - 1) < p ∧ p < 232 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 232 ^ 2 < p ∧ p < 232 * (232 + 1)) := by
  refine ⟨⟨53593, by norm_num, by decide, by decide⟩, ⟨53831, by norm_num, by decide, by decide⟩⟩
private theorem exists_233 :
    (∃ p : ℕ, p.Prime ∧ 233 * (233 - 1) < p ∧ p < 233 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 233 ^ 2 < p ∧ p < 233 * (233 + 1)) := by
  refine ⟨⟨54059, by norm_num, by decide, by decide⟩, ⟨54293, by norm_num, by decide, by decide⟩⟩
private theorem exists_234 :
    (∃ p : ℕ, p.Prime ∧ 234 * (234 - 1) < p ∧ p < 234 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 234 ^ 2 < p ∧ p < 234 * (234 + 1)) := by
  refine ⟨⟨54539, by norm_num, by decide, by decide⟩, ⟨54767, by norm_num, by decide, by decide⟩⟩
private theorem exists_235 :
    (∃ p : ℕ, p.Prime ∧ 235 * (235 - 1) < p ∧ p < 235 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 235 ^ 2 < p ∧ p < 235 * (235 + 1)) := by
  refine ⟨⟨55001, by norm_num, by decide, by decide⟩, ⟨55229, by norm_num, by decide, by decide⟩⟩
private theorem exists_236 :
    (∃ p : ℕ, p.Prime ∧ 236 * (236 - 1) < p ∧ p < 236 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 236 ^ 2 < p ∧ p < 236 * (236 + 1)) := by
  refine ⟨⟨55469, by norm_num, by decide, by decide⟩, ⟨55697, by norm_num, by decide, by decide⟩⟩
private theorem exists_237 :
    (∃ p : ℕ, p.Prime ∧ 237 * (237 - 1) < p ∧ p < 237 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 237 ^ 2 < p ∧ p < 237 * (237 + 1)) := by
  refine ⟨⟨55933, by norm_num, by decide, by decide⟩, ⟨56171, by norm_num, by decide, by decide⟩⟩
private theorem exists_238 :
    (∃ p : ℕ, p.Prime ∧ 238 * (238 - 1) < p ∧ p < 238 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 238 ^ 2 < p ∧ p < 238 * (238 + 1)) := by
  refine ⟨⟨56417, by norm_num, by decide, by decide⟩, ⟨56659, by norm_num, by decide, by decide⟩⟩
private theorem exists_239 :
    (∃ p : ℕ, p.Prime ∧ 239 * (239 - 1) < p ∧ p < 239 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 239 ^ 2 < p ∧ p < 239 * (239 + 1)) := by
  refine ⟨⟨56891, by norm_num, by decide, by decide⟩, ⟨57131, by norm_num, by decide, by decide⟩⟩
private theorem exists_240 :
    (∃ p : ℕ, p.Prime ∧ 240 * (240 - 1) < p ∧ p < 240 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 240 ^ 2 < p ∧ p < 240 * (240 + 1)) := by
  refine ⟨⟨57367, by norm_num, by decide, by decide⟩, ⟨57601, by norm_num, by decide, by decide⟩⟩
private theorem exists_241 :
    (∃ p : ℕ, p.Prime ∧ 241 * (241 - 1) < p ∧ p < 241 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 241 ^ 2 < p ∧ p < 241 * (241 + 1)) := by
  refine ⟨⟨57847, by norm_num, by decide, by decide⟩, ⟨58099, by norm_num, by decide, by decide⟩⟩
private theorem exists_242 :
    (∃ p : ℕ, p.Prime ∧ 242 * (242 - 1) < p ∧ p < 242 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 242 ^ 2 < p ∧ p < 242 * (242 + 1)) := by
  refine ⟨⟨58337, by norm_num, by decide, by decide⟩, ⟨58567, by norm_num, by decide, by decide⟩⟩
private theorem exists_243 :
    (∃ p : ℕ, p.Prime ∧ 243 * (243 - 1) < p ∧ p < 243 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 243 ^ 2 < p ∧ p < 243 * (243 + 1)) := by
  refine ⟨⟨58831, by norm_num, by decide, by decide⟩, ⟨59051, by norm_num, by decide, by decide⟩⟩
private theorem exists_244 :
    (∃ p : ℕ, p.Prime ∧ 244 * (244 - 1) < p ∧ p < 244 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 244 ^ 2 < p ∧ p < 244 * (244 + 1)) := by
  refine ⟨⟨59333, by norm_num, by decide, by decide⟩, ⟨59539, by norm_num, by decide, by decide⟩⟩
private theorem exists_245 :
    (∃ p : ℕ, p.Prime ∧ 245 * (245 - 1) < p ∧ p < 245 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 245 ^ 2 < p ∧ p < 245 * (245 + 1)) := by
  refine ⟨⟨59791, by norm_num, by decide, by decide⟩, ⟨60029, by norm_num, by decide, by decide⟩⟩
private theorem exists_246 :
    (∃ p : ℕ, p.Prime ∧ 246 * (246 - 1) < p ∧ p < 246 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 246 ^ 2 < p ∧ p < 246 * (246 + 1)) := by
  refine ⟨⟨60271, by norm_num, by decide, by decide⟩, ⟨60521, by norm_num, by decide, by decide⟩⟩
private theorem exists_247 :
    (∃ p : ℕ, p.Prime ∧ 247 * (247 - 1) < p ∧ p < 247 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 247 ^ 2 < p ∧ p < 247 * (247 + 1)) := by
  refine ⟨⟨60763, by norm_num, by decide, by decide⟩, ⟨61027, by norm_num, by decide, by decide⟩⟩
private theorem exists_248 :
    (∃ p : ℕ, p.Prime ∧ 248 * (248 - 1) < p ∧ p < 248 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 248 ^ 2 < p ∧ p < 248 * (248 + 1)) := by
  refine ⟨⟨61261, by norm_num, by decide, by decide⟩, ⟨61507, by norm_num, by decide, by decide⟩⟩
private theorem exists_249 :
    (∃ p : ℕ, p.Prime ∧ 249 * (249 - 1) < p ∧ p < 249 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 249 ^ 2 < p ∧ p < 249 * (249 + 1)) := by
  refine ⟨⟨61757, by norm_num, by decide, by decide⟩, ⟨62003, by norm_num, by decide, by decide⟩⟩
private theorem exists_250 :
    (∃ p : ℕ, p.Prime ∧ 250 * (250 - 1) < p ∧ p < 250 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 250 ^ 2 < p ∧ p < 250 * (250 + 1)) := by
  refine ⟨⟨62273, by norm_num, by decide, by decide⟩, ⟨62501, by norm_num, by decide, by decide⟩⟩
private theorem exists_251 :
    (∃ p : ℕ, p.Prime ∧ 251 * (251 - 1) < p ∧ p < 251 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 251 ^ 2 < p ∧ p < 251 * (251 + 1)) := by
  refine ⟨⟨62753, by norm_num, by decide, by decide⟩, ⟨63029, by norm_num, by decide, by decide⟩⟩
private theorem exists_252 :
    (∃ p : ℕ, p.Prime ∧ 252 * (252 - 1) < p ∧ p < 252 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 252 ^ 2 < p ∧ p < 252 * (252 + 1)) := by
  refine ⟨⟨63277, by norm_num, by decide, by decide⟩, ⟨63521, by norm_num, by decide, by decide⟩⟩
private theorem exists_253 :
    (∃ p : ℕ, p.Prime ∧ 253 * (253 - 1) < p ∧ p < 253 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 253 ^ 2 < p ∧ p < 253 * (253 + 1)) := by
  refine ⟨⟨63761, by norm_num, by decide, by decide⟩, ⟨64013, by norm_num, by decide, by decide⟩⟩
private theorem exists_254 :
    (∃ p : ℕ, p.Prime ∧ 254 * (254 - 1) < p ∧ p < 254 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 254 ^ 2 < p ∧ p < 254 * (254 + 1)) := by
  refine ⟨⟨64271, by norm_num, by decide, by decide⟩, ⟨64553, by norm_num, by decide, by decide⟩⟩
private theorem exists_255 :
    (∃ p : ℕ, p.Prime ∧ 255 * (255 - 1) < p ∧ p < 255 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 255 ^ 2 < p ∧ p < 255 * (255 + 1)) := by
  refine ⟨⟨64781, by norm_num, by decide, by decide⟩, ⟨65027, by norm_num, by decide, by decide⟩⟩
private theorem exists_256 :
    (∃ p : ℕ, p.Prime ∧ 256 * (256 - 1) < p ∧ p < 256 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 256 ^ 2 < p ∧ p < 256 * (256 + 1)) := by
  refine ⟨⟨65287, by norm_num, by decide, by decide⟩, ⟨65537, by norm_num, by decide, by decide⟩⟩
private theorem exists_257 :
    (∃ p : ℕ, p.Prime ∧ 257 * (257 - 1) < p ∧ p < 257 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 257 ^ 2 < p ∧ p < 257 * (257 + 1)) := by
  refine ⟨⟨65809, by norm_num, by decide, by decide⟩, ⟨66067, by norm_num, by decide, by decide⟩⟩
private theorem exists_258 :
    (∃ p : ℕ, p.Prime ∧ 258 * (258 - 1) < p ∧ p < 258 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 258 ^ 2 < p ∧ p < 258 * (258 + 1)) := by
  refine ⟨⟨66337, by norm_num, by decide, by decide⟩, ⟨66569, by norm_num, by decide, by decide⟩⟩
private theorem exists_259 :
    (∃ p : ℕ, p.Prime ∧ 259 * (259 - 1) < p ∧ p < 259 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 259 ^ 2 < p ∧ p < 259 * (259 + 1)) := by
  refine ⟨⟨66841, by norm_num, by decide, by decide⟩, ⟨67103, by norm_num, by decide, by decide⟩⟩
private theorem exists_260 :
    (∃ p : ℕ, p.Prime ∧ 260 * (260 - 1) < p ∧ p < 260 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 260 ^ 2 < p ∧ p < 260 * (260 + 1)) := by
  refine ⟨⟨67343, by norm_num, by decide, by decide⟩, ⟨67601, by norm_num, by decide, by decide⟩⟩
private theorem exists_261 :
    (∃ p : ℕ, p.Prime ∧ 261 * (261 - 1) < p ∧ p < 261 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 261 ^ 2 < p ∧ p < 261 * (261 + 1)) := by
  refine ⟨⟨67867, by norm_num, by decide, by decide⟩, ⟨68141, by norm_num, by decide, by decide⟩⟩
private theorem exists_262 :
    (∃ p : ℕ, p.Prime ∧ 262 * (262 - 1) < p ∧ p < 262 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 262 ^ 2 < p ∧ p < 262 * (262 + 1)) := by
  refine ⟨⟨68389, by norm_num, by decide, by decide⟩, ⟨68659, by norm_num, by decide, by decide⟩⟩
private theorem exists_263 :
    (∃ p : ℕ, p.Prime ∧ 263 * (263 - 1) < p ∧ p < 263 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 263 ^ 2 < p ∧ p < 263 * (263 + 1)) := by
  refine ⟨⟨68909, by norm_num, by decide, by decide⟩, ⟨69191, by norm_num, by decide, by decide⟩⟩
private theorem exists_264 :
    (∃ p : ℕ, p.Prime ∧ 264 * (264 - 1) < p ∧ p < 264 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 264 ^ 2 < p ∧ p < 264 * (264 + 1)) := by
  refine ⟨⟨69439, by norm_num, by decide, by decide⟩, ⟨69697, by norm_num, by decide, by decide⟩⟩
private theorem exists_265 :
    (∃ p : ℕ, p.Prime ∧ 265 * (265 - 1) < p ∧ p < 265 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 265 ^ 2 < p ∧ p < 265 * (265 + 1)) := by
  refine ⟨⟨69991, by norm_num, by decide, by decide⟩, ⟨70229, by norm_num, by decide, by decide⟩⟩
private theorem exists_266 :
    (∃ p : ℕ, p.Prime ∧ 266 * (266 - 1) < p ∧ p < 266 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 266 ^ 2 < p ∧ p < 266 * (266 + 1)) := by
  refine ⟨⟨70501, by norm_num, by decide, by decide⟩, ⟨70769, by norm_num, by decide, by decide⟩⟩
private theorem exists_267 :
    (∃ p : ℕ, p.Prime ∧ 267 * (267 - 1) < p ∧ p < 267 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 267 ^ 2 < p ∧ p < 267 * (267 + 1)) := by
  refine ⟨⟨71023, by norm_num, by decide, by decide⟩, ⟨71293, by norm_num, by decide, by decide⟩⟩
private theorem exists_268 :
    (∃ p : ℕ, p.Prime ∧ 268 * (268 - 1) < p ∧ p < 268 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 268 ^ 2 < p ∧ p < 268 * (268 + 1)) := by
  refine ⟨⟨71563, by norm_num, by decide, by decide⟩, ⟨71837, by norm_num, by decide, by decide⟩⟩
private theorem exists_269 :
    (∃ p : ℕ, p.Prime ∧ 269 * (269 - 1) < p ∧ p < 269 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 269 ^ 2 < p ∧ p < 269 * (269 + 1)) := by
  refine ⟨⟨72101, by norm_num, by decide, by decide⟩, ⟨72367, by norm_num, by decide, by decide⟩⟩
private theorem exists_270 :
    (∃ p : ℕ, p.Prime ∧ 270 * (270 - 1) < p ∧ p < 270 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 270 ^ 2 < p ∧ p < 270 * (270 + 1)) := by
  refine ⟨⟨72643, by norm_num, by decide, by decide⟩, ⟨72901, by norm_num, by decide, by decide⟩⟩
private theorem exists_271 :
    (∃ p : ℕ, p.Prime ∧ 271 * (271 - 1) < p ∧ p < 271 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 271 ^ 2 < p ∧ p < 271 * (271 + 1)) := by
  refine ⟨⟨73181, by norm_num, by decide, by decide⟩, ⟨73453, by norm_num, by decide, by decide⟩⟩
private theorem exists_272 :
    (∃ p : ℕ, p.Prime ∧ 272 * (272 - 1) < p ∧ p < 272 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 272 ^ 2 < p ∧ p < 272 * (272 + 1)) := by
  refine ⟨⟨73721, by norm_num, by decide, by decide⟩, ⟨73999, by norm_num, by decide, by decide⟩⟩
private theorem exists_273 :
    (∃ p : ℕ, p.Prime ∧ 273 * (273 - 1) < p ∧ p < 273 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 273 ^ 2 < p ∧ p < 273 * (273 + 1)) := by
  refine ⟨⟨74257, by norm_num, by decide, by decide⟩, ⟨74531, by norm_num, by decide, by decide⟩⟩
private theorem exists_274 :
    (∃ p : ℕ, p.Prime ∧ 274 * (274 - 1) < p ∧ p < 274 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 274 ^ 2 < p ∧ p < 274 * (274 + 1)) := by
  refine ⟨⟨74821, by norm_num, by decide, by decide⟩, ⟨75079, by norm_num, by decide, by decide⟩⟩
private theorem exists_275 :
    (∃ p : ℕ, p.Prime ∧ 275 * (275 - 1) < p ∧ p < 275 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 275 ^ 2 < p ∧ p < 275 * (275 + 1)) := by
  refine ⟨⟨75353, by norm_num, by decide, by decide⟩, ⟨75629, by norm_num, by decide, by decide⟩⟩
private theorem exists_276 :
    (∃ p : ℕ, p.Prime ∧ 276 * (276 - 1) < p ∧ p < 276 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 276 ^ 2 < p ∧ p < 276 * (276 + 1)) := by
  refine ⟨⟨75913, by norm_num, by decide, by decide⟩, ⟨76207, by norm_num, by decide, by decide⟩⟩
private theorem exists_277 :
    (∃ p : ℕ, p.Prime ∧ 277 * (277 - 1) < p ∧ p < 277 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 277 ^ 2 < p ∧ p < 277 * (277 + 1)) := by
  refine ⟨⟨76463, by norm_num, by decide, by decide⟩, ⟨76733, by norm_num, by decide, by decide⟩⟩
private theorem exists_278 :
    (∃ p : ℕ, p.Prime ∧ 278 * (278 - 1) < p ∧ p < 278 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 278 ^ 2 < p ∧ p < 278 * (278 + 1)) := by
  refine ⟨⟨77017, by norm_num, by decide, by decide⟩, ⟨77291, by norm_num, by decide, by decide⟩⟩
private theorem exists_279 :
    (∃ p : ℕ, p.Prime ∧ 279 * (279 - 1) < p ∧ p < 279 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 279 ^ 2 < p ∧ p < 279 * (279 + 1)) := by
  refine ⟨⟨77563, by norm_num, by decide, by decide⟩, ⟨77849, by norm_num, by decide, by decide⟩⟩
private theorem exists_280 :
    (∃ p : ℕ, p.Prime ∧ 280 * (280 - 1) < p ∧ p < 280 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 280 ^ 2 < p ∧ p < 280 * (280 + 1)) := by
  refine ⟨⟨78121, by norm_num, by decide, by decide⟩, ⟨78401, by norm_num, by decide, by decide⟩⟩
private theorem exists_281 :
    (∃ p : ℕ, p.Prime ∧ 281 * (281 - 1) < p ∧ p < 281 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 281 ^ 2 < p ∧ p < 281 * (281 + 1)) := by
  refine ⟨⟨78691, by norm_num, by decide, by decide⟩, ⟨78977, by norm_num, by decide, by decide⟩⟩
private theorem exists_282 :
    (∃ p : ℕ, p.Prime ∧ 282 * (282 - 1) < p ∧ p < 282 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 282 ^ 2 < p ∧ p < 282 * (282 + 1)) := by
  refine ⟨⟨79259, by norm_num, by decide, by decide⟩, ⟨79531, by norm_num, by decide, by decide⟩⟩
private theorem exists_283 :
    (∃ p : ℕ, p.Prime ∧ 283 * (283 - 1) < p ∧ p < 283 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 283 ^ 2 < p ∧ p < 283 * (283 + 1)) := by
  refine ⟨⟨79811, by norm_num, by decide, by decide⟩, ⟨80107, by norm_num, by decide, by decide⟩⟩
private theorem exists_284 :
    (∃ p : ℕ, p.Prime ∧ 284 * (284 - 1) < p ∧ p < 284 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 284 ^ 2 < p ∧ p < 284 * (284 + 1)) := by
  refine ⟨⟨80387, by norm_num, by decide, by decide⟩, ⟨80657, by norm_num, by decide, by decide⟩⟩
private theorem exists_285 :
    (∃ p : ℕ, p.Prime ∧ 285 * (285 - 1) < p ∧ p < 285 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 285 ^ 2 < p ∧ p < 285 * (285 + 1)) := by
  refine ⟨⟨80953, by norm_num, by decide, by decide⟩, ⟨81233, by norm_num, by decide, by decide⟩⟩
private theorem exists_286 :
    (∃ p : ℕ, p.Prime ∧ 286 * (286 - 1) < p ∧ p < 286 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 286 ^ 2 < p ∧ p < 286 * (286 + 1)) := by
  refine ⟨⟨81517, by norm_num, by decide, by decide⟩, ⟨81799, by norm_num, by decide, by decide⟩⟩
private theorem exists_287 :
    (∃ p : ℕ, p.Prime ∧ 287 * (287 - 1) < p ∧ p < 287 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 287 ^ 2 < p ∧ p < 287 * (287 + 1)) := by
  refine ⟨⟨82129, by norm_num, by decide, by decide⟩, ⟨82373, by norm_num, by decide, by decide⟩⟩
private theorem exists_288 :
    (∃ p : ℕ, p.Prime ∧ 288 * (288 - 1) < p ∧ p < 288 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 288 ^ 2 < p ∧ p < 288 * (288 + 1)) := by
  refine ⟨⟨82657, by norm_num, by decide, by decide⟩, ⟨82963, by norm_num, by decide, by decide⟩⟩
private theorem exists_289 :
    (∃ p : ℕ, p.Prime ∧ 289 * (289 - 1) < p ∧ p < 289 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 289 ^ 2 < p ∧ p < 289 * (289 + 1)) := by
  refine ⟨⟨83233, by norm_num, by decide, by decide⟩, ⟨83537, by norm_num, by decide, by decide⟩⟩
private theorem exists_290 :
    (∃ p : ℕ, p.Prime ∧ 290 * (290 - 1) < p ∧ p < 290 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 290 ^ 2 < p ∧ p < 290 * (290 + 1)) := by
  refine ⟨⟨83813, by norm_num, by decide, by decide⟩, ⟨84121, by norm_num, by decide, by decide⟩⟩
private theorem exists_291 :
    (∃ p : ℕ, p.Prime ∧ 291 * (291 - 1) < p ∧ p < 291 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 291 ^ 2 < p ∧ p < 291 * (291 + 1)) := by
  refine ⟨⟨84391, by norm_num, by decide, by decide⟩, ⟨84691, by norm_num, by decide, by decide⟩⟩
private theorem exists_292 :
    (∃ p : ℕ, p.Prime ∧ 292 * (292 - 1) < p ∧ p < 292 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 292 ^ 2 < p ∧ p < 292 * (292 + 1)) := by
  refine ⟨⟨84977, by norm_num, by decide, by decide⟩, ⟨85297, by norm_num, by decide, by decide⟩⟩
private theorem exists_293 :
    (∃ p : ℕ, p.Prime ∧ 293 * (293 - 1) < p ∧ p < 293 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 293 ^ 2 < p ∧ p < 293 * (293 + 1)) := by
  refine ⟨⟨85571, by norm_num, by decide, by decide⟩, ⟨85853, by norm_num, by decide, by decide⟩⟩
private theorem exists_294 :
    (∃ p : ℕ, p.Prime ∧ 294 * (294 - 1) < p ∧ p < 294 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 294 ^ 2 < p ∧ p < 294 * (294 + 1)) := by
  refine ⟨⟨86143, by norm_num, by decide, by decide⟩, ⟨86441, by norm_num, by decide, by decide⟩⟩
private theorem exists_295 :
    (∃ p : ℕ, p.Prime ∧ 295 * (295 - 1) < p ∧ p < 295 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 295 ^ 2 < p ∧ p < 295 * (295 + 1)) := by
  refine ⟨⟨86743, by norm_num, by decide, by decide⟩, ⟨87037, by norm_num, by decide, by decide⟩⟩
private theorem exists_296 :
    (∃ p : ℕ, p.Prime ∧ 296 * (296 - 1) < p ∧ p < 296 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 296 ^ 2 < p ∧ p < 296 * (296 + 1)) := by
  refine ⟨⟨87323, by norm_num, by decide, by decide⟩, ⟨87623, by norm_num, by decide, by decide⟩⟩
private theorem exists_297 :
    (∃ p : ℕ, p.Prime ∧ 297 * (297 - 1) < p ∧ p < 297 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 297 ^ 2 < p ∧ p < 297 * (297 + 1)) := by
  refine ⟨⟨87917, by norm_num, by decide, by decide⟩, ⟨88211, by norm_num, by decide, by decide⟩⟩
private theorem exists_298 :
    (∃ p : ℕ, p.Prime ∧ 298 * (298 - 1) < p ∧ p < 298 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 298 ^ 2 < p ∧ p < 298 * (298 + 1)) := by
  refine ⟨⟨88513, by norm_num, by decide, by decide⟩, ⟨88807, by norm_num, by decide, by decide⟩⟩
private theorem exists_299 :
    (∃ p : ℕ, p.Prime ∧ 299 * (299 - 1) < p ∧ p < 299 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 299 ^ 2 < p ∧ p < 299 * (299 + 1)) := by
  refine ⟨⟨89107, by norm_num, by decide, by decide⟩, ⟨89413, by norm_num, by decide, by decide⟩⟩
private theorem exists_300 :
    (∃ p : ℕ, p.Prime ∧ 300 * (300 - 1) < p ∧ p < 300 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 300 ^ 2 < p ∧ p < 300 * (300 + 1)) := by
  refine ⟨⟨89753, by norm_num, by decide, by decide⟩, ⟨90001, by norm_num, by decide, by decide⟩⟩
private theorem exists_301 :
    (∃ p : ℕ, p.Prime ∧ 301 * (301 - 1) < p ∧ p < 301 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 301 ^ 2 < p ∧ p < 301 * (301 + 1)) := by
  refine ⟨⟨90313, by norm_num, by decide, by decide⟩, ⟨90617, by norm_num, by decide, by decide⟩⟩
private theorem exists_302 :
    (∃ p : ℕ, p.Prime ∧ 302 * (302 - 1) < p ∧ p < 302 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 302 ^ 2 < p ∧ p < 302 * (302 + 1)) := by
  refine ⟨⟨90907, by norm_num, by decide, by decide⟩, ⟨91229, by norm_num, by decide, by decide⟩⟩
private theorem exists_303 :
    (∃ p : ℕ, p.Prime ∧ 303 * (303 - 1) < p ∧ p < 303 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 303 ^ 2 < p ∧ p < 303 * (303 + 1)) := by
  refine ⟨⟨91513, by norm_num, by decide, by decide⟩, ⟨91811, by norm_num, by decide, by decide⟩⟩
private theorem exists_304 :
    (∃ p : ℕ, p.Prime ∧ 304 * (304 - 1) < p ∧ p < 304 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 304 ^ 2 < p ∧ p < 304 * (304 + 1)) := by
  refine ⟨⟨92119, by norm_num, by decide, by decide⟩, ⟨92419, by norm_num, by decide, by decide⟩⟩
private theorem exists_305 :
    (∃ p : ℕ, p.Prime ∧ 305 * (305 - 1) < p ∧ p < 305 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 305 ^ 2 < p ∧ p < 305 * (305 + 1)) := by
  refine ⟨⟨92723, by norm_num, by decide, by decide⟩, ⟨93047, by norm_num, by decide, by decide⟩⟩
private theorem exists_306 :
    (∃ p : ℕ, p.Prime ∧ 306 * (306 - 1) < p ∧ p < 306 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 306 ^ 2 < p ∧ p < 306 * (306 + 1)) := by
  refine ⟨⟨93337, by norm_num, by decide, by decide⟩, ⟨93637, by norm_num, by decide, by decide⟩⟩
private theorem exists_307 :
    (∃ p : ℕ, p.Prime ∧ 307 * (307 - 1) < p ∧ p < 307 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 307 ^ 2 < p ∧ p < 307 * (307 + 1)) := by
  refine ⟨⟨93949, by norm_num, by decide, by decide⟩, ⟨94253, by norm_num, by decide, by decide⟩⟩
private theorem exists_308 :
    (∃ p : ℕ, p.Prime ∧ 308 * (308 - 1) < p ∧ p < 308 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 308 ^ 2 < p ∧ p < 308 * (308 + 1)) := by
  refine ⟨⟨94559, by norm_num, by decide, by decide⟩, ⟨94873, by norm_num, by decide, by decide⟩⟩
private theorem exists_309 :
    (∃ p : ℕ, p.Prime ∧ 309 * (309 - 1) < p ∧ p < 309 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 309 ^ 2 < p ∧ p < 309 * (309 + 1)) := by
  refine ⟨⟨95177, by norm_num, by decide, by decide⟩, ⟨95483, by norm_num, by decide, by decide⟩⟩
private theorem exists_310 :
    (∃ p : ℕ, p.Prime ∧ 310 * (310 - 1) < p ∧ p < 310 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 310 ^ 2 < p ∧ p < 310 * (310 + 1)) := by
  refine ⟨⟨95791, by norm_num, by decide, by decide⟩, ⟨96137, by norm_num, by decide, by decide⟩⟩
private theorem exists_311 :
    (∃ p : ℕ, p.Prime ∧ 311 * (311 - 1) < p ∧ p < 311 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 311 ^ 2 < p ∧ p < 311 * (311 + 1)) := by
  refine ⟨⟨96419, by norm_num, by decide, by decide⟩, ⟨96731, by norm_num, by decide, by decide⟩⟩
private theorem exists_312 :
    (∃ p : ℕ, p.Prime ∧ 312 * (312 - 1) < p ∧ p < 312 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 312 ^ 2 < p ∧ p < 312 * (312 + 1)) := by
  refine ⟨⟨97039, by norm_num, by decide, by decide⟩, ⟨97367, by norm_num, by decide, by decide⟩⟩
private theorem exists_313 :
    (∃ p : ℕ, p.Prime ∧ 313 * (313 - 1) < p ∧ p < 313 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 313 ^ 2 < p ∧ p < 313 * (313 + 1)) := by
  refine ⟨⟨97673, by norm_num, by decide, by decide⟩, ⟨97973, by norm_num, by decide, by decide⟩⟩
private theorem exists_314 :
    (∃ p : ℕ, p.Prime ∧ 314 * (314 - 1) < p ∧ p < 314 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 314 ^ 2 < p ∧ p < 314 * (314 + 1)) := by
  refine ⟨⟨98297, by norm_num, by decide, by decide⟩, ⟨98597, by norm_num, by decide, by decide⟩⟩
private theorem exists_315 :
    (∃ p : ℕ, p.Prime ∧ 315 * (315 - 1) < p ∧ p < 315 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 315 ^ 2 < p ∧ p < 315 * (315 + 1)) := by
  refine ⟨⟨98911, by norm_num, by decide, by decide⟩, ⟨99233, by norm_num, by decide, by decide⟩⟩
private theorem exists_316 :
    (∃ p : ℕ, p.Prime ∧ 316 * (316 - 1) < p ∧ p < 316 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 316 ^ 2 < p ∧ p < 316 * (316 + 1)) := by
  refine ⟨⟨99551, by norm_num, by decide, by decide⟩, ⟨99859, by norm_num, by decide, by decide⟩⟩
private theorem exists_317 :
    (∃ p : ℕ, p.Prime ∧ 317 * (317 - 1) < p ∧ p < 317 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 317 ^ 2 < p ∧ p < 317 * (317 + 1)) := by
  refine ⟨⟨100183, by norm_num, by decide, by decide⟩, ⟨100493, by norm_num, by decide, by decide⟩⟩
private theorem exists_318 :
    (∃ p : ℕ, p.Prime ∧ 318 * (318 - 1) < p ∧ p < 318 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 318 ^ 2 < p ∧ p < 318 * (318 + 1)) := by
  refine ⟨⟨100811, by norm_num, by decide, by decide⟩, ⟨101141, by norm_num, by decide, by decide⟩⟩
private theorem exists_319 :
    (∃ p : ℕ, p.Prime ∧ 319 * (319 - 1) < p ∧ p < 319 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 319 ^ 2 < p ∧ p < 319 * (319 + 1)) := by
  refine ⟨⟨101449, by norm_num, by decide, by decide⟩, ⟨101771, by norm_num, by decide, by decide⟩⟩
private theorem exists_320 :
    (∃ p : ℕ, p.Prime ∧ 320 * (320 - 1) < p ∧ p < 320 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 320 ^ 2 < p ∧ p < 320 * (320 + 1)) := by
  refine ⟨⟨102101, by norm_num, by decide, by decide⟩, ⟨102407, by norm_num, by decide, by decide⟩⟩
private theorem exists_321 :
    (∃ p : ℕ, p.Prime ∧ 321 * (321 - 1) < p ∧ p < 321 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 321 ^ 2 < p ∧ p < 321 * (321 + 1)) := by
  refine ⟨⟨102761, by norm_num, by decide, by decide⟩, ⟨103043, by norm_num, by decide, by decide⟩⟩
private theorem exists_322 :
    (∃ p : ℕ, p.Prime ∧ 322 * (322 - 1) < p ∧ p < 322 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 322 ^ 2 < p ∧ p < 322 * (322 + 1)) := by
  refine ⟨⟨103387, by norm_num, by decide, by decide⟩, ⟨103687, by norm_num, by decide, by decide⟩⟩
private theorem exists_323 :
    (∃ p : ℕ, p.Prime ∧ 323 * (323 - 1) < p ∧ p < 323 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 323 ^ 2 < p ∧ p < 323 * (323 + 1)) := by
  refine ⟨⟨104009, by norm_num, by decide, by decide⟩, ⟨104347, by norm_num, by decide, by decide⟩⟩
private theorem exists_324 :
    (∃ p : ℕ, p.Prime ∧ 324 * (324 - 1) < p ∧ p < 324 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 324 ^ 2 < p ∧ p < 324 * (324 + 1)) := by
  refine ⟨⟨104659, by norm_num, by decide, by decide⟩, ⟨104987, by norm_num, by decide, by decide⟩⟩
private theorem exists_325 :
    (∃ p : ℕ, p.Prime ∧ 325 * (325 - 1) < p ∧ p < 325 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 325 ^ 2 < p ∧ p < 325 * (325 + 1)) := by
  refine ⟨⟨105319, by norm_num, by decide, by decide⟩, ⟨105649, by norm_num, by decide, by decide⟩⟩
private theorem exists_326 :
    (∃ p : ℕ, p.Prime ∧ 326 * (326 - 1) < p ∧ p < 326 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 326 ^ 2 < p ∧ p < 326 * (326 + 1)) := by
  refine ⟨⟨105953, by norm_num, by decide, by decide⟩, ⟨106277, by norm_num, by decide, by decide⟩⟩
private theorem exists_327 :
    (∃ p : ℕ, p.Prime ∧ 327 * (327 - 1) < p ∧ p < 327 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 327 ^ 2 < p ∧ p < 327 * (327 + 1)) := by
  refine ⟨⟨106619, by norm_num, by decide, by decide⟩, ⟨106937, by norm_num, by decide, by decide⟩⟩
private theorem exists_328 :
    (∃ p : ℕ, p.Prime ∧ 328 * (328 - 1) < p ∧ p < 328 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 328 ^ 2 < p ∧ p < 328 * (328 + 1)) := by
  refine ⟨⟨107269, by norm_num, by decide, by decide⟩, ⟨107599, by norm_num, by decide, by decide⟩⟩
private theorem exists_329 :
    (∃ p : ℕ, p.Prime ∧ 329 * (329 - 1) < p ∧ p < 329 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 329 ^ 2 < p ∧ p < 329 * (329 + 1)) := by
  refine ⟨⟨107923, by norm_num, by decide, by decide⟩, ⟨108247, by norm_num, by decide, by decide⟩⟩
private theorem exists_330 :
    (∃ p : ℕ, p.Prime ∧ 330 * (330 - 1) < p ∧ p < 330 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 330 ^ 2 < p ∧ p < 330 * (330 + 1)) := by
  refine ⟨⟨108571, by norm_num, by decide, by decide⟩, ⟨108907, by norm_num, by decide, by decide⟩⟩
private theorem exists_331 :
    (∃ p : ℕ, p.Prime ∧ 331 * (331 - 1) < p ∧ p < 331 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 331 ^ 2 < p ∧ p < 331 * (331 + 1)) := by
  refine ⟨⟨109253, by norm_num, by decide, by decide⟩, ⟨109567, by norm_num, by decide, by decide⟩⟩
private theorem exists_332 :
    (∃ p : ℕ, p.Prime ∧ 332 * (332 - 1) < p ∧ p < 332 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 332 ^ 2 < p ∧ p < 332 * (332 + 1)) := by
  refine ⟨⟨109897, by norm_num, by decide, by decide⟩, ⟨110233, by norm_num, by decide, by decide⟩⟩
private theorem exists_333 :
    (∃ p : ℕ, p.Prime ∧ 333 * (333 - 1) < p ∧ p < 333 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 333 ^ 2 < p ∧ p < 333 * (333 + 1)) := by
  refine ⟨⟨110557, by norm_num, by decide, by decide⟩, ⟨110899, by norm_num, by decide, by decide⟩⟩
private theorem exists_334 :
    (∃ p : ℕ, p.Prime ∧ 334 * (334 - 1) < p ∧ p < 334 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 334 ^ 2 < p ∧ p < 334 * (334 + 1)) := by
  refine ⟨⟨111227, by norm_num, by decide, by decide⟩, ⟨111577, by norm_num, by decide, by decide⟩⟩
private theorem exists_335 :
    (∃ p : ℕ, p.Prime ∧ 335 * (335 - 1) < p ∧ p < 335 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 335 ^ 2 < p ∧ p < 335 * (335 + 1)) := by
  refine ⟨⟨111893, by norm_num, by decide, by decide⟩, ⟨112237, by norm_num, by decide, by decide⟩⟩
private theorem exists_336 :
    (∃ p : ℕ, p.Prime ∧ 336 * (336 - 1) < p ∧ p < 336 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 336 ^ 2 < p ∧ p < 336 * (336 + 1)) := by
  refine ⟨⟨112571, by norm_num, by decide, by decide⟩, ⟨112901, by norm_num, by decide, by decide⟩⟩
private theorem exists_337 :
    (∃ p : ℕ, p.Prime ∧ 337 * (337 - 1) < p ∧ p < 337 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 337 ^ 2 < p ∧ p < 337 * (337 + 1)) := by
  refine ⟨⟨113233, by norm_num, by decide, by decide⟩, ⟨113591, by norm_num, by decide, by decide⟩⟩
private theorem exists_338 :
    (∃ p : ℕ, p.Prime ∧ 338 * (338 - 1) < p ∧ p < 338 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 338 ^ 2 < p ∧ p < 338 * (338 + 1)) := by
  refine ⟨⟨113909, by norm_num, by decide, by decide⟩, ⟨114259, by norm_num, by decide, by decide⟩⟩
private theorem exists_339 :
    (∃ p : ℕ, p.Prime ∧ 339 * (339 - 1) < p ∧ p < 339 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 339 ^ 2 < p ∧ p < 339 * (339 + 1)) := by
  refine ⟨⟨114593, by norm_num, by decide, by decide⟩, ⟨114941, by norm_num, by decide, by decide⟩⟩
private theorem exists_340 :
    (∃ p : ℕ, p.Prime ∧ 340 * (340 - 1) < p ∧ p < 340 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 340 ^ 2 < p ∧ p < 340 * (340 + 1)) := by
  refine ⟨⟨115279, by norm_num, by decide, by decide⟩, ⟨115601, by norm_num, by decide, by decide⟩⟩
private theorem exists_341 :
    (∃ p : ℕ, p.Prime ∧ 341 * (341 - 1) < p ∧ p < 341 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 341 ^ 2 < p ∧ p < 341 * (341 + 1)) := by
  refine ⟨⟨115963, by norm_num, by decide, by decide⟩, ⟨116293, by norm_num, by decide, by decide⟩⟩
private theorem exists_342 :
    (∃ p : ℕ, p.Prime ∧ 342 * (342 - 1) < p ∧ p < 342 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 342 ^ 2 < p ∧ p < 342 * (342 + 1)) := by
  refine ⟨⟨116639, by norm_num, by decide, by decide⟩, ⟨116969, by norm_num, by decide, by decide⟩⟩
private theorem exists_343 :
    (∃ p : ℕ, p.Prime ∧ 343 * (343 - 1) < p ∧ p < 343 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 343 ^ 2 < p ∧ p < 343 * (343 + 1)) := by
  refine ⟨⟨117307, by norm_num, by decide, by decide⟩, ⟨117659, by norm_num, by decide, by decide⟩⟩
private theorem exists_344 :
    (∃ p : ℕ, p.Prime ∧ 344 * (344 - 1) < p ∧ p < 344 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 344 ^ 2 < p ∧ p < 344 * (344 + 1)) := by
  refine ⟨⟨118033, by norm_num, by decide, by decide⟩, ⟨118343, by norm_num, by decide, by decide⟩⟩
private theorem exists_345 :
    (∃ p : ℕ, p.Prime ∧ 345 * (345 - 1) < p ∧ p < 345 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 345 ^ 2 < p ∧ p < 345 * (345 + 1)) := by
  refine ⟨⟨118681, by norm_num, by decide, by decide⟩, ⟨119027, by norm_num, by decide, by decide⟩⟩
private theorem exists_346 :
    (∃ p : ℕ, p.Prime ∧ 346 * (346 - 1) < p ∧ p < 346 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 346 ^ 2 < p ∧ p < 346 * (346 + 1)) := by
  refine ⟨⟨119389, by norm_num, by decide, by decide⟩, ⟨119723, by norm_num, by decide, by decide⟩⟩
private theorem exists_347 :
    (∃ p : ℕ, p.Prime ∧ 347 * (347 - 1) < p ∧ p < 347 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 347 ^ 2 < p ∧ p < 347 * (347 + 1)) := by
  refine ⟨⟨120067, by norm_num, by decide, by decide⟩, ⟨120413, by norm_num, by decide, by decide⟩⟩
private theorem exists_348 :
    (∃ p : ℕ, p.Prime ∧ 348 * (348 - 1) < p ∧ p < 348 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 348 ^ 2 < p ∧ p < 348 * (348 + 1)) := by
  refine ⟨⟨120763, by norm_num, by decide, by decide⟩, ⟨121123, by norm_num, by decide, by decide⟩⟩
private theorem exists_349 :
    (∃ p : ℕ, p.Prime ∧ 349 * (349 - 1) < p ∧ p < 349 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 349 ^ 2 < p ∧ p < 349 * (349 + 1)) := by
  refine ⟨⟨121453, by norm_num, by decide, by decide⟩, ⟨121843, by norm_num, by decide, by decide⟩⟩
private theorem exists_350 :
    (∃ p : ℕ, p.Prime ∧ 350 * (350 - 1) < p ∧ p < 350 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 350 ^ 2 < p ∧ p < 350 * (350 + 1)) := by
  refine ⟨⟨122167, by norm_num, by decide, by decide⟩, ⟨122501, by norm_num, by decide, by decide⟩⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h1 : 1 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a087811_R1.H2 := by
  intro h1 h2 n hn hgt
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hgt
  · exact h1 n hn h hgt

end OMA.R_oeis_a087811_R1_H2_R1
