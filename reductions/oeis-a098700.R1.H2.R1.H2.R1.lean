import OMAReductions.R_oeis_a098700_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1 at k = 312 (cases in [163, 312]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_163 (he : Even 163) :
    ∃ x : ℕ, arithDeriv x = 163 :=
  absurd he (by decide)
private theorem exists_164 (he : Even 164) :
    ∃ x : ℕ, arithDeriv x = 164 :=
  ⟨1099, by rw [show (1099:ℕ) = 7*157 by norm_num, ad_semiprime (p := 7) (q := 157) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_165 (he : Even 165) :
    ∃ x : ℕ, arithDeriv x = 165 :=
  absurd he (by decide)
private theorem exists_166 (he : Even 166) :
    ∃ x : ℕ, arithDeriv x = 166 :=
  ⟨489, by rw [show (489:ℕ) = 3*163 by norm_num, ad_semiprime (p := 3) (q := 163) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_167 (he : Even 167) :
    ∃ x : ℕ, arithDeriv x = 167 :=
  absurd he (by decide)
private theorem exists_168 (he : Even 168) :
    ∃ x : ℕ, arithDeriv x = 168 :=
  ⟨815, by rw [show (815:ℕ) = 5*163 by norm_num, ad_semiprime (p := 5) (q := 163) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_169 (he : Even 169) :
    ∃ x : ℕ, arithDeriv x = 169 :=
  absurd he (by decide)
private theorem exists_170 (he : Even 170) :
    ∃ x : ℕ, arithDeriv x = 170 :=
  ⟨501, by rw [show (501:ℕ) = 3*167 by norm_num, ad_semiprime (p := 3) (q := 167) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_171 (he : Even 171) :
    ∃ x : ℕ, arithDeriv x = 171 :=
  absurd he (by decide)
private theorem exists_172 (he : Even 172) :
    ∃ x : ℕ, arithDeriv x = 172 :=
  ⟨835, by rw [show (835:ℕ) = 5*167 by norm_num, ad_semiprime (p := 5) (q := 167) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_173 (he : Even 173) :
    ∃ x : ℕ, arithDeriv x = 173 :=
  absurd he (by decide)
private theorem exists_174 (he : Even 174) :
    ∃ x : ℕ, arithDeriv x = 174 :=
  ⟨1169, by rw [show (1169:ℕ) = 7*167 by norm_num, ad_semiprime (p := 7) (q := 167) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_175 (he : Even 175) :
    ∃ x : ℕ, arithDeriv x = 175 :=
  absurd he (by decide)
private theorem exists_176 (he : Even 176) :
    ∃ x : ℕ, arithDeriv x = 176 :=
  ⟨519, by rw [show (519:ℕ) = 3*173 by norm_num, ad_semiprime (p := 3) (q := 173) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_177 (he : Even 177) :
    ∃ x : ℕ, arithDeriv x = 177 :=
  absurd he (by decide)
private theorem exists_178 (he : Even 178) :
    ∃ x : ℕ, arithDeriv x = 178 :=
  ⟨865, by rw [show (865:ℕ) = 5*173 by norm_num, ad_semiprime (p := 5) (q := 173) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_179 (he : Even 179) :
    ∃ x : ℕ, arithDeriv x = 179 :=
  absurd he (by decide)
private theorem exists_180 (he : Even 180) :
    ∃ x : ℕ, arithDeriv x = 180 :=
  ⟨1211, by rw [show (1211:ℕ) = 7*173 by norm_num, ad_semiprime (p := 7) (q := 173) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_181 (he : Even 181) :
    ∃ x : ℕ, arithDeriv x = 181 :=
  absurd he (by decide)
private theorem exists_182 (he : Even 182) :
    ∃ x : ℕ, arithDeriv x = 182 :=
  ⟨537, by rw [show (537:ℕ) = 3*179 by norm_num, ad_semiprime (p := 3) (q := 179) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_183 (he : Even 183) :
    ∃ x : ℕ, arithDeriv x = 183 :=
  absurd he (by decide)
private theorem exists_184 (he : Even 184) :
    ∃ x : ℕ, arithDeriv x = 184 :=
  ⟨543, by rw [show (543:ℕ) = 3*181 by norm_num, ad_semiprime (p := 3) (q := 181) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_185 (he : Even 185) :
    ∃ x : ℕ, arithDeriv x = 185 :=
  absurd he (by decide)
private theorem exists_186 (he : Even 186) :
    ∃ x : ℕ, arithDeriv x = 186 :=
  ⟨905, by rw [show (905:ℕ) = 5*181 by norm_num, ad_semiprime (p := 5) (q := 181) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_187 (he : Even 187) :
    ∃ x : ℕ, arithDeriv x = 187 :=
  absurd he (by decide)
private theorem exists_188 (he : Even 188) :
    ∃ x : ℕ, arithDeriv x = 188 :=
  ⟨1267, by rw [show (1267:ℕ) = 7*181 by norm_num, ad_semiprime (p := 7) (q := 181) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_189 (he : Even 189) :
    ∃ x : ℕ, arithDeriv x = 189 :=
  absurd he (by decide)
private theorem exists_190 (he : Even 190) :
    ∃ x : ℕ, arithDeriv x = 190 :=
  ⟨1969, by rw [show (1969:ℕ) = 11*179 by norm_num, ad_semiprime (p := 11) (q := 179) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_191 (he : Even 191) :
    ∃ x : ℕ, arithDeriv x = 191 :=
  absurd he (by decide)
private theorem exists_192 (he : Even 192) :
    ∃ x : ℕ, arithDeriv x = 192 :=
  ⟨1991, by rw [show (1991:ℕ) = 11*181 by norm_num, ad_semiprime (p := 11) (q := 181) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_193 (he : Even 193) :
    ∃ x : ℕ, arithDeriv x = 193 :=
  absurd he (by decide)
private theorem exists_194 (he : Even 194) :
    ∃ x : ℕ, arithDeriv x = 194 :=
  ⟨573, by rw [show (573:ℕ) = 3*191 by norm_num, ad_semiprime (p := 3) (q := 191) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_195 (he : Even 195) :
    ∃ x : ℕ, arithDeriv x = 195 :=
  absurd he (by decide)
private theorem exists_196 (he : Even 196) :
    ∃ x : ℕ, arithDeriv x = 196 :=
  ⟨579, by rw [show (579:ℕ) = 3*193 by norm_num, ad_semiprime (p := 3) (q := 193) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_197 (he : Even 197) :
    ∃ x : ℕ, arithDeriv x = 197 :=
  absurd he (by decide)
private theorem exists_198 (he : Even 198) :
    ∃ x : ℕ, arithDeriv x = 198 :=
  ⟨965, by rw [show (965:ℕ) = 5*193 by norm_num, ad_semiprime (p := 5) (q := 193) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_199 (he : Even 199) :
    ∃ x : ℕ, arithDeriv x = 199 :=
  absurd he (by decide)
private theorem exists_200 (he : Even 200) :
    ∃ x : ℕ, arithDeriv x = 200 :=
  ⟨591, by rw [show (591:ℕ) = 3*197 by norm_num, ad_semiprime (p := 3) (q := 197) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_201 (he : Even 201) :
    ∃ x : ℕ, arithDeriv x = 201 :=
  absurd he (by decide)
private theorem exists_202 (he : Even 202) :
    ∃ x : ℕ, arithDeriv x = 202 :=
  ⟨597, by rw [show (597:ℕ) = 3*199 by norm_num, ad_semiprime (p := 3) (q := 199) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_203 (he : Even 203) :
    ∃ x : ℕ, arithDeriv x = 203 :=
  absurd he (by decide)
private theorem exists_204 (he : Even 204) :
    ∃ x : ℕ, arithDeriv x = 204 :=
  ⟨995, by rw [show (995:ℕ) = 5*199 by norm_num, ad_semiprime (p := 5) (q := 199) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_205 (he : Even 205) :
    ∃ x : ℕ, arithDeriv x = 205 :=
  absurd he (by decide)
private theorem exists_206 (he : Even 206) :
    ∃ x : ℕ, arithDeriv x = 206 :=
  ⟨1393, by rw [show (1393:ℕ) = 7*199 by norm_num, ad_semiprime (p := 7) (q := 199) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_207 (he : Even 207) :
    ∃ x : ℕ, arithDeriv x = 207 :=
  absurd he (by decide)
private theorem exists_208 (he : Even 208) :
    ∃ x : ℕ, arithDeriv x = 208 :=
  ⟨2167, by rw [show (2167:ℕ) = 11*197 by norm_num, ad_semiprime (p := 11) (q := 197) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_209 (he : Even 209) :
    ∃ x : ℕ, arithDeriv x = 209 :=
  absurd he (by decide)
private theorem exists_210 (he : Even 210) :
    ∃ x : ℕ, arithDeriv x = 210 :=
  ⟨2189, by rw [show (2189:ℕ) = 11*199 by norm_num, ad_semiprime (p := 11) (q := 199) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_211 (he : Even 211) :
    ∃ x : ℕ, arithDeriv x = 211 :=
  absurd he (by decide)
private theorem exists_212 (he : Even 212) :
    ∃ x : ℕ, arithDeriv x = 212 :=
  ⟨2587, by rw [show (2587:ℕ) = 13*199 by norm_num, ad_semiprime (p := 13) (q := 199) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_213 (he : Even 213) :
    ∃ x : ℕ, arithDeriv x = 213 :=
  absurd he (by decide)
private theorem exists_214 (he : Even 214) :
    ∃ x : ℕ, arithDeriv x = 214 :=
  ⟨633, by rw [show (633:ℕ) = 3*211 by norm_num, ad_semiprime (p := 3) (q := 211) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_215 (he : Even 215) :
    ∃ x : ℕ, arithDeriv x = 215 :=
  absurd he (by decide)
private theorem exists_216 (he : Even 216) :
    ∃ x : ℕ, arithDeriv x = 216 :=
  ⟨1055, by rw [show (1055:ℕ) = 5*211 by norm_num, ad_semiprime (p := 5) (q := 211) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_217 (he : Even 217) :
    ∃ x : ℕ, arithDeriv x = 217 :=
  absurd he (by decide)
private theorem exists_218 (he : Even 218) :
    ∃ x : ℕ, arithDeriv x = 218 :=
  ⟨1477, by rw [show (1477:ℕ) = 7*211 by norm_num, ad_semiprime (p := 7) (q := 211) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_219 (he : Even 219) :
    ∃ x : ℕ, arithDeriv x = 219 :=
  absurd he (by decide)
private theorem exists_220 (he : Even 220) :
    ∃ x : ℕ, arithDeriv x = 220 :=
  ⟨4531, by rw [show (4531:ℕ) = 23*197 by norm_num, ad_semiprime (p := 23) (q := 197) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_221 (he : Even 221) :
    ∃ x : ℕ, arithDeriv x = 221 :=
  absurd he (by decide)
private theorem exists_222 (he : Even 222) :
    ∃ x : ℕ, arithDeriv x = 222 :=
  ⟨2321, by rw [show (2321:ℕ) = 11*211 by norm_num, ad_semiprime (p := 11) (q := 211) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_223 (he : Even 223) :
    ∃ x : ℕ, arithDeriv x = 223 :=
  absurd he (by decide)
private theorem exists_224 (he : Even 224) :
    ∃ x : ℕ, arithDeriv x = 224 :=
  ⟨2743, by rw [show (2743:ℕ) = 13*211 by norm_num, ad_semiprime (p := 13) (q := 211) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_225 (he : Even 225) :
    ∃ x : ℕ, arithDeriv x = 225 :=
  absurd he (by decide)
private theorem exists_226 (he : Even 226) :
    ∃ x : ℕ, arithDeriv x = 226 :=
  ⟨669, by rw [show (669:ℕ) = 3*223 by norm_num, ad_semiprime (p := 3) (q := 223) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_227 (he : Even 227) :
    ∃ x : ℕ, arithDeriv x = 227 :=
  absurd he (by decide)
private theorem exists_228 (he : Even 228) :
    ∃ x : ℕ, arithDeriv x = 228 :=
  ⟨1115, by rw [show (1115:ℕ) = 5*223 by norm_num, ad_semiprime (p := 5) (q := 223) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_229 (he : Even 229) :
    ∃ x : ℕ, arithDeriv x = 229 :=
  absurd he (by decide)
private theorem exists_230 (he : Even 230) :
    ∃ x : ℕ, arithDeriv x = 230 :=
  ⟨681, by rw [show (681:ℕ) = 3*227 by norm_num, ad_semiprime (p := 3) (q := 227) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_231 (he : Even 231) :
    ∃ x : ℕ, arithDeriv x = 231 :=
  absurd he (by decide)
private theorem exists_232 (he : Even 232) :
    ∃ x : ℕ, arithDeriv x = 232 :=
  ⟨687, by rw [show (687:ℕ) = 3*229 by norm_num, ad_semiprime (p := 3) (q := 229) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_233 (he : Even 233) :
    ∃ x : ℕ, arithDeriv x = 233 :=
  absurd he (by decide)
private theorem exists_234 (he : Even 234) :
    ∃ x : ℕ, arithDeriv x = 234 :=
  ⟨1145, by rw [show (1145:ℕ) = 5*229 by norm_num, ad_semiprime (p := 5) (q := 229) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_235 (he : Even 235) :
    ∃ x : ℕ, arithDeriv x = 235 :=
  absurd he (by decide)
private theorem exists_236 (he : Even 236) :
    ∃ x : ℕ, arithDeriv x = 236 :=
  ⟨699, by rw [show (699:ℕ) = 3*233 by norm_num, ad_semiprime (p := 3) (q := 233) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_237 (he : Even 237) :
    ∃ x : ℕ, arithDeriv x = 237 :=
  absurd he (by decide)
private theorem exists_238 (he : Even 238) :
    ∃ x : ℕ, arithDeriv x = 238 :=
  ⟨1165, by rw [show (1165:ℕ) = 5*233 by norm_num, ad_semiprime (p := 5) (q := 233) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_239 (he : Even 239) :
    ∃ x : ℕ, arithDeriv x = 239 :=
  absurd he (by decide)
private theorem exists_240 (he : Even 240) :
    ∃ x : ℕ, arithDeriv x = 240 :=
  ⟨1631, by rw [show (1631:ℕ) = 7*233 by norm_num, ad_semiprime (p := 7) (q := 233) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_241 (he : Even 241) :
    ∃ x : ℕ, arithDeriv x = 241 :=
  absurd he (by decide)
private theorem exists_242 (he : Even 242) :
    ∃ x : ℕ, arithDeriv x = 242 :=
  ⟨717, by rw [show (717:ℕ) = 3*239 by norm_num, ad_semiprime (p := 3) (q := 239) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_243 (he : Even 243) :
    ∃ x : ℕ, arithDeriv x = 243 :=
  absurd he (by decide)
private theorem exists_244 (he : Even 244) :
    ∃ x : ℕ, arithDeriv x = 244 :=
  ⟨723, by rw [show (723:ℕ) = 3*241 by norm_num, ad_semiprime (p := 3) (q := 241) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_245 (he : Even 245) :
    ∃ x : ℕ, arithDeriv x = 245 :=
  absurd he (by decide)
private theorem exists_246 (he : Even 246) :
    ∃ x : ℕ, arithDeriv x = 246 :=
  ⟨1205, by rw [show (1205:ℕ) = 5*241 by norm_num, ad_semiprime (p := 5) (q := 241) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_247 (he : Even 247) :
    ∃ x : ℕ, arithDeriv x = 247 :=
  absurd he (by decide)
private theorem exists_248 (he : Even 248) :
    ∃ x : ℕ, arithDeriv x = 248 :=
  ⟨1687, by rw [show (1687:ℕ) = 7*241 by norm_num, ad_semiprime (p := 7) (q := 241) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_249 (he : Even 249) :
    ∃ x : ℕ, arithDeriv x = 249 :=
  absurd he (by decide)
private theorem exists_250 (he : Even 250) :
    ∃ x : ℕ, arithDeriv x = 250 :=
  ⟨2629, by rw [show (2629:ℕ) = 11*239 by norm_num, ad_semiprime (p := 11) (q := 239) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_251 (he : Even 251) :
    ∃ x : ℕ, arithDeriv x = 251 :=
  absurd he (by decide)
private theorem exists_252 (he : Even 252) :
    ∃ x : ℕ, arithDeriv x = 252 :=
  ⟨2651, by rw [show (2651:ℕ) = 11*241 by norm_num, ad_semiprime (p := 11) (q := 241) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_253 (he : Even 253) :
    ∃ x : ℕ, arithDeriv x = 253 :=
  absurd he (by decide)
private theorem exists_254 (he : Even 254) :
    ∃ x : ℕ, arithDeriv x = 254 :=
  ⟨753, by rw [show (753:ℕ) = 3*251 by norm_num, ad_semiprime (p := 3) (q := 251) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_255 (he : Even 255) :
    ∃ x : ℕ, arithDeriv x = 255 :=
  absurd he (by decide)
private theorem exists_256 (he : Even 256) :
    ∃ x : ℕ, arithDeriv x = 256 :=
  ⟨1255, by rw [show (1255:ℕ) = 5*251 by norm_num, ad_semiprime (p := 5) (q := 251) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_257 (he : Even 257) :
    ∃ x : ℕ, arithDeriv x = 257 :=
  absurd he (by decide)
private theorem exists_258 (he : Even 258) :
    ∃ x : ℕ, arithDeriv x = 258 :=
  ⟨1757, by rw [show (1757:ℕ) = 7*251 by norm_num, ad_semiprime (p := 7) (q := 251) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_259 (he : Even 259) :
    ∃ x : ℕ, arithDeriv x = 259 :=
  absurd he (by decide)
private theorem exists_260 (he : Even 260) :
    ∃ x : ℕ, arithDeriv x = 260 :=
  ⟨771, by rw [show (771:ℕ) = 3*257 by norm_num, ad_semiprime (p := 3) (q := 257) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_261 (he : Even 261) :
    ∃ x : ℕ, arithDeriv x = 261 :=
  absurd he (by decide)
private theorem exists_262 (he : Even 262) :
    ∃ x : ℕ, arithDeriv x = 262 :=
  ⟨1285, by rw [show (1285:ℕ) = 5*257 by norm_num, ad_semiprime (p := 5) (q := 257) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_263 (he : Even 263) :
    ∃ x : ℕ, arithDeriv x = 263 :=
  absurd he (by decide)
private theorem exists_264 (he : Even 264) :
    ∃ x : ℕ, arithDeriv x = 264 :=
  ⟨1799, by rw [show (1799:ℕ) = 7*257 by norm_num, ad_semiprime (p := 7) (q := 257) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_265 (he : Even 265) :
    ∃ x : ℕ, arithDeriv x = 265 :=
  absurd he (by decide)
private theorem exists_266 (he : Even 266) :
    ∃ x : ℕ, arithDeriv x = 266 :=
  ⟨789, by rw [show (789:ℕ) = 3*263 by norm_num, ad_semiprime (p := 3) (q := 263) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_267 (he : Even 267) :
    ∃ x : ℕ, arithDeriv x = 267 :=
  absurd he (by decide)
private theorem exists_268 (he : Even 268) :
    ∃ x : ℕ, arithDeriv x = 268 :=
  ⟨1315, by rw [show (1315:ℕ) = 5*263 by norm_num, ad_semiprime (p := 5) (q := 263) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_269 (he : Even 269) :
    ∃ x : ℕ, arithDeriv x = 269 :=
  absurd he (by decide)
private theorem exists_270 (he : Even 270) :
    ∃ x : ℕ, arithDeriv x = 270 :=
  ⟨1841, by rw [show (1841:ℕ) = 7*263 by norm_num, ad_semiprime (p := 7) (q := 263) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_271 (he : Even 271) :
    ∃ x : ℕ, arithDeriv x = 271 :=
  absurd he (by decide)
private theorem exists_272 (he : Even 272) :
    ∃ x : ℕ, arithDeriv x = 272 :=
  ⟨807, by rw [show (807:ℕ) = 3*269 by norm_num, ad_semiprime (p := 3) (q := 269) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_273 (he : Even 273) :
    ∃ x : ℕ, arithDeriv x = 273 :=
  absurd he (by decide)
private theorem exists_274 (he : Even 274) :
    ∃ x : ℕ, arithDeriv x = 274 :=
  ⟨813, by rw [show (813:ℕ) = 3*271 by norm_num, ad_semiprime (p := 3) (q := 271) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_275 (he : Even 275) :
    ∃ x : ℕ, arithDeriv x = 275 :=
  absurd he (by decide)
private theorem exists_276 (he : Even 276) :
    ∃ x : ℕ, arithDeriv x = 276 :=
  ⟨1355, by rw [show (1355:ℕ) = 5*271 by norm_num, ad_semiprime (p := 5) (q := 271) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_277 (he : Even 277) :
    ∃ x : ℕ, arithDeriv x = 277 :=
  absurd he (by decide)
private theorem exists_278 (he : Even 278) :
    ∃ x : ℕ, arithDeriv x = 278 :=
  ⟨1897, by rw [show (1897:ℕ) = 7*271 by norm_num, ad_semiprime (p := 7) (q := 271) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_279 (he : Even 279) :
    ∃ x : ℕ, arithDeriv x = 279 :=
  absurd he (by decide)
private theorem exists_280 (he : Even 280) :
    ∃ x : ℕ, arithDeriv x = 280 :=
  ⟨831, by rw [show (831:ℕ) = 3*277 by norm_num, ad_semiprime (p := 3) (q := 277) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_281 (he : Even 281) :
    ∃ x : ℕ, arithDeriv x = 281 :=
  absurd he (by decide)
private theorem exists_282 (he : Even 282) :
    ∃ x : ℕ, arithDeriv x = 282 :=
  ⟨1385, by rw [show (1385:ℕ) = 5*277 by norm_num, ad_semiprime (p := 5) (q := 277) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_283 (he : Even 283) :
    ∃ x : ℕ, arithDeriv x = 283 :=
  absurd he (by decide)
private theorem exists_284 (he : Even 284) :
    ∃ x : ℕ, arithDeriv x = 284 :=
  ⟨843, by rw [show (843:ℕ) = 3*281 by norm_num, ad_semiprime (p := 3) (q := 281) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_285 (he : Even 285) :
    ∃ x : ℕ, arithDeriv x = 285 :=
  absurd he (by decide)
private theorem exists_286 (he : Even 286) :
    ∃ x : ℕ, arithDeriv x = 286 :=
  ⟨849, by rw [show (849:ℕ) = 3*283 by norm_num, ad_semiprime (p := 3) (q := 283) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_287 (he : Even 287) :
    ∃ x : ℕ, arithDeriv x = 287 :=
  absurd he (by decide)
private theorem exists_288 (he : Even 288) :
    ∃ x : ℕ, arithDeriv x = 288 :=
  ⟨1415, by rw [show (1415:ℕ) = 5*283 by norm_num, ad_semiprime (p := 5) (q := 283) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_289 (he : Even 289) :
    ∃ x : ℕ, arithDeriv x = 289 :=
  absurd he (by decide)
private theorem exists_290 (he : Even 290) :
    ∃ x : ℕ, arithDeriv x = 290 :=
  ⟨1981, by rw [show (1981:ℕ) = 7*283 by norm_num, ad_semiprime (p := 7) (q := 283) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_291 (he : Even 291) :
    ∃ x : ℕ, arithDeriv x = 291 :=
  absurd he (by decide)
private theorem exists_292 (he : Even 292) :
    ∃ x : ℕ, arithDeriv x = 292 :=
  ⟨3091, by rw [show (3091:ℕ) = 11*281 by norm_num, ad_semiprime (p := 11) (q := 281) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_293 (he : Even 293) :
    ∃ x : ℕ, arithDeriv x = 293 :=
  absurd he (by decide)
private theorem exists_294 (he : Even 294) :
    ∃ x : ℕ, arithDeriv x = 294 :=
  ⟨3113, by rw [show (3113:ℕ) = 11*283 by norm_num, ad_semiprime (p := 11) (q := 283) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_295 (he : Even 295) :
    ∃ x : ℕ, arithDeriv x = 295 :=
  absurd he (by decide)
private theorem exists_296 (he : Even 296) :
    ∃ x : ℕ, arithDeriv x = 296 :=
  ⟨879, by rw [show (879:ℕ) = 3*293 by norm_num, ad_semiprime (p := 3) (q := 293) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_297 (he : Even 297) :
    ∃ x : ℕ, arithDeriv x = 297 :=
  absurd he (by decide)
private theorem exists_298 (he : Even 298) :
    ∃ x : ℕ, arithDeriv x = 298 :=
  ⟨1465, by rw [show (1465:ℕ) = 5*293 by norm_num, ad_semiprime (p := 5) (q := 293) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_299 (he : Even 299) :
    ∃ x : ℕ, arithDeriv x = 299 :=
  absurd he (by decide)
private theorem exists_300 (he : Even 300) :
    ∃ x : ℕ, arithDeriv x = 300 :=
  ⟨2051, by rw [show (2051:ℕ) = 7*293 by norm_num, ad_semiprime (p := 7) (q := 293) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_301 (he : Even 301) :
    ∃ x : ℕ, arithDeriv x = 301 :=
  absurd he (by decide)
private theorem exists_302 (he : Even 302) :
    ∃ x : ℕ, arithDeriv x = 302 :=
  ⟨5377, by rw [show (5377:ℕ) = 19*283 by norm_num, ad_semiprime (p := 19) (q := 283) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_303 (he : Even 303) :
    ∃ x : ℕ, arithDeriv x = 303 :=
  absurd he (by decide)
private theorem exists_304 (he : Even 304) :
    ∃ x : ℕ, arithDeriv x = 304 :=
  ⟨3223, by rw [show (3223:ℕ) = 11*293 by norm_num, ad_semiprime (p := 11) (q := 293) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_305 (he : Even 305) :
    ∃ x : ℕ, arithDeriv x = 305 :=
  absurd he (by decide)
private theorem exists_306 (he : Even 306) :
    ∃ x : ℕ, arithDeriv x = 306 :=
  ⟨3809, by rw [show (3809:ℕ) = 13*293 by norm_num, ad_semiprime (p := 13) (q := 293) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_307 (he : Even 307) :
    ∃ x : ℕ, arithDeriv x = 307 :=
  absurd he (by decide)
private theorem exists_308 (he : Even 308) :
    ∃ x : ℕ, arithDeriv x = 308 :=
  ⟨8587, by rw [show (8587:ℕ) = 31*277 by norm_num, ad_semiprime (p := 31) (q := 277) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_309 (he : Even 309) :
    ∃ x : ℕ, arithDeriv x = 309 :=
  absurd he (by decide)
private theorem exists_310 (he : Even 310) :
    ∃ x : ℕ, arithDeriv x = 310 :=
  ⟨921, by rw [show (921:ℕ) = 3*307 by norm_num, ad_semiprime (p := 3) (q := 307) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_311 (he : Even 311) :
    ∃ x : ℕ, arithDeriv x = 311 :=
  absurd he (by decide)
private theorem exists_312 (he : Even 312) :
    ∃ x : ℕ, arithDeriv x = 312 :=
  ⟨1535, by rw [show (1535:ℕ) = 5*307 by norm_num, ad_semiprime (p := 5) (q := 307) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_163_187 (k : ℕ) (hlo : 163 ≤ k) (hhi : k ≤ 187) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_163 h0
  · exact exists_164 h0
  · exact exists_165 h0
  · exact exists_166 h0
  · exact exists_167 h0
  · exact exists_168 h0
  · exact exists_169 h0
  · exact exists_170 h0
  · exact exists_171 h0
  · exact exists_172 h0
  · exact exists_173 h0
  · exact exists_174 h0
  · exact exists_175 h0
  · exact exists_176 h0
  · exact exists_177 h0
  · exact exists_178 h0
  · exact exists_179 h0
  · exact exists_180 h0
  · exact exists_181 h0
  · exact exists_182 h0
  · exact exists_183 h0
  · exact exists_184 h0
  · exact exists_185 h0
  · exact exists_186 h0
  · exact exists_187 h0
private theorem block_188_212 (k : ℕ) (hlo : 188 ≤ k) (hhi : k ≤ 212) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_188 h0
  · exact exists_189 h0
  · exact exists_190 h0
  · exact exists_191 h0
  · exact exists_192 h0
  · exact exists_193 h0
  · exact exists_194 h0
  · exact exists_195 h0
  · exact exists_196 h0
  · exact exists_197 h0
  · exact exists_198 h0
  · exact exists_199 h0
  · exact exists_200 h0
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
private theorem block_213_237 (k : ℕ) (hlo : 213 ≤ k) (hhi : k ≤ 237) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_238_262 (k : ℕ) (hlo : 238 ≤ k) (hhi : k ≤ 262) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_263_287 (k : ℕ) (hlo : 263 ≤ k) (hhi : k ≤ 287) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_288_312 (k : ℕ) (hlo : 288 ≤ k) (hhi : k ≤ 312) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 163 ≤ k) (hN : k ≤ 312) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 188 with h188 | h188
  · exact block_163_187 k hlo (Nat.lt_succ_iff.mp h188) h0
  rcases Nat.lt_or_ge k 213 with h213 | h213
  · exact block_188_212 k h188 (Nat.lt_succ_iff.mp h213) h0
  rcases Nat.lt_or_ge k 238 with h238 | h238
  · exact block_213_237 k h213 (Nat.lt_succ_iff.mp h238) h0
  rcases Nat.lt_or_ge k 263 with h263 | h263
  · exact block_238_262 k h238 (Nat.lt_succ_iff.mp h263) h0
  rcases Nat.lt_or_ge k 288 with h288 | h288
  · exact block_263_287 k h263 (Nat.lt_succ_iff.mp h288) h0
  exact block_288_312 k h288 hN h0

def H1 : Prop := ∀ k : ℕ, 162 < k → k ≤ 312 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 312 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 163 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 312
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1
