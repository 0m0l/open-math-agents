import OMAReductions.R_oeis_a346643_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a346643.R1.H2.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a346643_R1_H2_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_151 (he : Even 151) (h16 : ¬ (16 ∣ 151)) (hne : 151 ≠ 158) : ∃ w x y z : ℕ, P 151 w x y z :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) (h16 : ¬ (16 ∣ 152)) (hne : 152 ≠ 158) : ∃ w x y z : ℕ, P 152 w x y z :=
  ⟨12, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_153 (he : Even 153) (h16 : ¬ (16 ∣ 153)) (hne : 153 ≠ 158) : ∃ w x y z : ℕ, P 153 w x y z :=
  absurd he (by decide)
private theorem exists_154 (he : Even 154) (h16 : ¬ (16 ∣ 154)) (hne : 154 ≠ 158) : ∃ w x y z : ℕ, P 154 w x y z :=
  ⟨10, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_155 (he : Even 155) (h16 : ¬ (16 ∣ 155)) (hne : 155 ≠ 158) : ∃ w x y z : ℕ, P 155 w x y z :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) (h16 : ¬ (16 ∣ 156)) (hne : 156 ≠ 158) : ∃ w x y z : ℕ, P 156 w x y z :=
  ⟨11, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_157 (he : Even 157) (h16 : ¬ (16 ∣ 157)) (hne : 157 ≠ 158) : ∃ w x y z : ℕ, P 157 w x y z :=
  absurd he (by decide)
private theorem exists_158 (he : Even 158) (h16 : ¬ (16 ∣ 158)) (hne : 158 ≠ 158) : ∃ w x y z : ℕ, P 158 w x y z :=
  absurd rfl hne
private theorem exists_159 (he : Even 159) (h16 : ¬ (16 ∣ 159)) (hne : 159 ≠ 158) : ∃ w x y z : ℕ, P 159 w x y z :=
  absurd he (by decide)
private theorem exists_160 (he : Even 160) (h16 : ¬ (16 ∣ 160)) (hne : 160 ≠ 158) : ∃ w x y z : ℕ, P 160 w x y z :=
  absurd (by decide) h16
private theorem exists_161 (he : Even 161) (h16 : ¬ (16 ∣ 161)) (hne : 161 ≠ 158) : ∃ w x y z : ℕ, P 161 w x y z :=
  absurd he (by decide)
private theorem exists_162 (he : Even 162) (h16 : ¬ (16 ∣ 162)) (hne : 162 ≠ 158) : ∃ w x y z : ℕ, P 162 w x y z :=
  ⟨12, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_163 (he : Even 163) (h16 : ¬ (16 ∣ 163)) (hne : 163 ≠ 158) : ∃ w x y z : ℕ, P 163 w x y z :=
  absurd he (by decide)
private theorem exists_164 (he : Even 164) (h16 : ¬ (16 ∣ 164)) (hne : 164 ≠ 158) : ∃ w x y z : ℕ, P 164 w x y z :=
  ⟨6, 8, 0, 0, by unfold P; norm_num⟩
private theorem exists_165 (he : Even 165) (h16 : ¬ (16 ∣ 165)) (hne : 165 ≠ 158) : ∃ w x y z : ℕ, P 165 w x y z :=
  absurd he (by decide)
private theorem exists_166 (he : Even 166) (h16 : ¬ (16 ∣ 166)) (hne : 166 ≠ 158) : ∃ w x y z : ℕ, P 166 w x y z :=
  ⟨2, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_167 (he : Even 167) (h16 : ¬ (16 ∣ 167)) (hne : 167 ≠ 158) : ∃ w x y z : ℕ, P 167 w x y z :=
  absurd he (by decide)
private theorem exists_168 (he : Even 168) (h16 : ¬ (16 ∣ 168)) (hne : 168 ≠ 158) : ∃ w x y z : ℕ, P 168 w x y z :=
  ⟨6, 8, 0, 1, by unfold P; norm_num⟩
private theorem exists_169 (he : Even 169) (h16 : ¬ (16 ∣ 169)) (hne : 169 ≠ 158) : ∃ w x y z : ℕ, P 169 w x y z :=
  absurd he (by decide)
private theorem exists_170 (he : Even 170) (h16 : ¬ (16 ∣ 170)) (hne : 170 ≠ 158) : ∃ w x y z : ℕ, P 170 w x y z :=
  ⟨2, 9, 0, 1, by unfold P; norm_num⟩
private theorem exists_171 (he : Even 171) (h16 : ¬ (16 ∣ 171)) (hne : 171 ≠ 158) : ∃ w x y z : ℕ, P 171 w x y z :=
  absurd he (by decide)
private theorem exists_172 (he : Even 172) (h16 : ¬ (16 ∣ 172)) (hne : 172 ≠ 158) : ∃ w x y z : ℕ, P 172 w x y z :=
  ⟨10, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_173 (he : Even 173) (h16 : ¬ (16 ∣ 173)) (hne : 173 ≠ 158) : ∃ w x y z : ℕ, P 173 w x y z :=
  absurd he (by decide)
private theorem exists_174 (he : Even 174) (h16 : ¬ (16 ∣ 174)) (hne : 174 ≠ 158) : ∃ w x y z : ℕ, P 174 w x y z :=
  ⟨13, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_175 (he : Even 175) (h16 : ¬ (16 ∣ 175)) (hne : 175 ≠ 158) : ∃ w x y z : ℕ, P 175 w x y z :=
  absurd he (by decide)
private theorem exists_176 (he : Even 176) (h16 : ¬ (16 ∣ 176)) (hne : 176 ≠ 158) : ∃ w x y z : ℕ, P 176 w x y z :=
  absurd (by decide) h16
private theorem exists_177 (he : Even 177) (h16 : ¬ (16 ∣ 177)) (hne : 177 ≠ 158) : ∃ w x y z : ℕ, P 177 w x y z :=
  absurd he (by decide)
private theorem exists_178 (he : Even 178) (h16 : ¬ (16 ∣ 178)) (hne : 178 ≠ 158) : ∃ w x y z : ℕ, P 178 w x y z :=
  ⟨4, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_179 (he : Even 179) (h16 : ¬ (16 ∣ 179)) (hne : 179 ≠ 158) : ∃ w x y z : ℕ, P 179 w x y z :=
  absurd he (by decide)
private theorem exists_180 (he : Even 180) (h16 : ¬ (16 ∣ 180)) (hne : 180 ≠ 158) : ∃ w x y z : ℕ, P 180 w x y z :=
  ⟨13, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_181 (he : Even 181) (h16 : ¬ (16 ∣ 181)) (hne : 181 ≠ 158) : ∃ w x y z : ℕ, P 181 w x y z :=
  absurd he (by decide)
private theorem exists_182 (he : Even 182) (h16 : ¬ (16 ∣ 182)) (hne : 182 ≠ 158) : ∃ w x y z : ℕ, P 182 w x y z :=
  ⟨9, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_183 (he : Even 183) (h16 : ¬ (16 ∣ 183)) (hne : 183 ≠ 158) : ∃ w x y z : ℕ, P 183 w x y z :=
  absurd he (by decide)
private theorem exists_184 (he : Even 184) (h16 : ¬ (16 ∣ 184)) (hne : 184 ≠ 158) : ∃ w x y z : ℕ, P 184 w x y z :=
  ⟨8, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_185 (he : Even 185) (h16 : ¬ (16 ∣ 185)) (hne : 185 ≠ 158) : ∃ w x y z : ℕ, P 185 w x y z :=
  absurd he (by decide)
private theorem exists_186 (he : Even 186) (h16 : ¬ (16 ∣ 186)) (hne : 186 ≠ 158) : ∃ w x y z : ℕ, P 186 w x y z :=
  ⟨9, 7, 1, 1, by unfold P; norm_num⟩
private theorem exists_187 (he : Even 187) (h16 : ¬ (16 ∣ 187)) (hne : 187 ≠ 158) : ∃ w x y z : ℕ, P 187 w x y z :=
  absurd he (by decide)
private theorem exists_188 (he : Even 188) (h16 : ¬ (16 ∣ 188)) (hne : 188 ≠ 158) : ∃ w x y z : ℕ, P 188 w x y z :=
  ⟨8, 6, 2, 1, by unfold P; norm_num⟩
private theorem exists_189 (he : Even 189) (h16 : ¬ (16 ∣ 189)) (hne : 189 ≠ 158) : ∃ w x y z : ℕ, P 189 w x y z :=
  absurd he (by decide)
private theorem exists_190 (he : Even 190) (h16 : ¬ (16 ∣ 190)) (hne : 190 ≠ 158) : ∃ w x y z : ℕ, P 190 w x y z :=
  ⟨13, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_191 (he : Even 191) (h16 : ¬ (16 ∣ 191)) (hne : 191 ≠ 158) : ∃ w x y z : ℕ, P 191 w x y z :=
  absurd he (by decide)
private theorem exists_192 (he : Even 192) (h16 : ¬ (16 ∣ 192)) (hne : 192 ≠ 158) : ∃ w x y z : ℕ, P 192 w x y z :=
  absurd (by decide) h16
private theorem exists_193 (he : Even 193) (h16 : ¬ (16 ∣ 193)) (hne : 193 ≠ 158) : ∃ w x y z : ℕ, P 193 w x y z :=
  absurd he (by decide)
private theorem exists_194 (he : Even 194) (h16 : ¬ (16 ∣ 194)) (hne : 194 ≠ 158) : ∃ w x y z : ℕ, P 194 w x y z :=
  ⟨12, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_195 (he : Even 195) (h16 : ¬ (16 ∣ 195)) (hne : 195 ≠ 158) : ∃ w x y z : ℕ, P 195 w x y z :=
  absurd he (by decide)
private theorem exists_196 (he : Even 196) (h16 : ¬ (16 ∣ 196)) (hne : 196 ≠ 158) : ∃ w x y z : ℕ, P 196 w x y z :=
  ⟨14, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_197 (he : Even 197) (h16 : ¬ (16 ∣ 197)) (hne : 197 ≠ 158) : ∃ w x y z : ℕ, P 197 w x y z :=
  absurd he (by decide)
private theorem exists_198 (he : Even 198) (h16 : ¬ (16 ∣ 198)) (hne : 198 ≠ 158) : ∃ w x y z : ℕ, P 198 w x y z :=
  ⟨14, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_199 (he : Even 199) (h16 : ¬ (16 ∣ 199)) (hne : 199 ≠ 158) : ∃ w x y z : ℕ, P 199 w x y z :=
  absurd he (by decide)
private theorem exists_200 (he : Even 200) (h16 : ¬ (16 ∣ 200)) (hne : 200 ≠ 158) : ∃ w x y z : ℕ, P 200 w x y z :=
  ⟨0, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_201 (he : Even 201) (h16 : ¬ (16 ∣ 201)) (hne : 201 ≠ 158) : ∃ w x y z : ℕ, P 201 w x y z :=
  absurd he (by decide)
private theorem exists_202 (he : Even 202) (h16 : ¬ (16 ∣ 202)) (hne : 202 ≠ 158) : ∃ w x y z : ℕ, P 202 w x y z :=
  ⟨14, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_203 (he : Even 203) (h16 : ¬ (16 ∣ 203)) (hne : 203 ≠ 158) : ∃ w x y z : ℕ, P 203 w x y z :=
  absurd he (by decide)
private theorem exists_204 (he : Even 204) (h16 : ¬ (16 ∣ 204)) (hne : 204 ≠ 158) : ∃ w x y z : ℕ, P 204 w x y z :=
  ⟨14, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_205 (he : Even 205) (h16 : ¬ (16 ∣ 205)) (hne : 205 ≠ 158) : ∃ w x y z : ℕ, P 205 w x y z :=
  absurd he (by decide)
private theorem exists_206 (he : Even 206) (h16 : ¬ (16 ∣ 206)) (hne : 206 ≠ 158) : ∃ w x y z : ℕ, P 206 w x y z :=
  ⟨11, 3, 1, 2, by unfold P; norm_num⟩
private theorem exists_207 (he : Even 207) (h16 : ¬ (16 ∣ 207)) (hne : 207 ≠ 158) : ∃ w x y z : ℕ, P 207 w x y z :=
  absurd he (by decide)
private theorem exists_208 (he : Even 208) (h16 : ¬ (16 ∣ 208)) (hne : 208 ≠ 158) : ∃ w x y z : ℕ, P 208 w x y z :=
  absurd (by decide) h16
private theorem exists_209 (he : Even 209) (h16 : ¬ (16 ∣ 209)) (hne : 209 ≠ 158) : ∃ w x y z : ℕ, P 209 w x y z :=
  absurd he (by decide)
private theorem exists_210 (he : Even 210) (h16 : ¬ (16 ∣ 210)) (hne : 210 ≠ 158) : ∃ w x y z : ℕ, P 210 w x y z :=
  ⟨12, 3, 2, 0, by unfold P; norm_num⟩
private theorem exists_211 (he : Even 211) (h16 : ¬ (16 ∣ 211)) (hne : 211 ≠ 158) : ∃ w x y z : ℕ, P 211 w x y z :=
  absurd he (by decide)
private theorem exists_212 (he : Even 212) (h16 : ¬ (16 ∣ 212)) (hne : 212 ≠ 158) : ∃ w x y z : ℕ, P 212 w x y z :=
  ⟨9, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_213 (he : Even 213) (h16 : ¬ (16 ∣ 213)) (hne : 213 ≠ 158) : ∃ w x y z : ℕ, P 213 w x y z :=
  absurd he (by decide)
private theorem exists_214 (he : Even 214) (h16 : ¬ (16 ∣ 214)) (hne : 214 ≠ 158) : ∃ w x y z : ℕ, P 214 w x y z :=
  ⟨14, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_215 (he : Even 215) (h16 : ¬ (16 ∣ 215)) (hne : 215 ≠ 158) : ∃ w x y z : ℕ, P 215 w x y z :=
  absurd he (by decide)
private theorem exists_216 (he : Even 216) (h16 : ¬ (16 ∣ 216)) (hne : 216 ≠ 158) : ∃ w x y z : ℕ, P 216 w x y z :=
  ⟨12, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_217 (he : Even 217) (h16 : ¬ (16 ∣ 217)) (hne : 217 ≠ 158) : ∃ w x y z : ℕ, P 217 w x y z :=
  absurd he (by decide)
private theorem exists_218 (he : Even 218) (h16 : ¬ (16 ∣ 218)) (hne : 218 ≠ 158) : ∃ w x y z : ℕ, P 218 w x y z :=
  ⟨14, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_219 (he : Even 219) (h16 : ¬ (16 ∣ 219)) (hne : 219 ≠ 158) : ∃ w x y z : ℕ, P 219 w x y z :=
  absurd he (by decide)
private theorem exists_220 (he : Even 220) (h16 : ¬ (16 ∣ 220)) (hne : 220 ≠ 158) : ∃ w x y z : ℕ, P 220 w x y z :=
  ⟨10, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_221 (he : Even 221) (h16 : ¬ (16 ∣ 221)) (hne : 221 ≠ 158) : ∃ w x y z : ℕ, P 221 w x y z :=
  absurd he (by decide)
private theorem exists_222 (he : Even 222) (h16 : ¬ (16 ∣ 222)) (hne : 222 ≠ 158) : ∃ w x y z : ℕ, P 222 w x y z :=
  ⟨13, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_223 (he : Even 223) (h16 : ¬ (16 ∣ 223)) (hne : 223 ≠ 158) : ∃ w x y z : ℕ, P 223 w x y z :=
  absurd he (by decide)
private theorem exists_224 (he : Even 224) (h16 : ¬ (16 ∣ 224)) (hne : 224 ≠ 158) : ∃ w x y z : ℕ, P 224 w x y z :=
  absurd (by decide) h16
private theorem exists_225 (he : Even 225) (h16 : ¬ (16 ∣ 225)) (hne : 225 ≠ 158) : ∃ w x y z : ℕ, P 225 w x y z :=
  absurd he (by decide)
private theorem exists_226 (he : Even 226) (h16 : ¬ (16 ∣ 226)) (hne : 226 ≠ 158) : ∃ w x y z : ℕ, P 226 w x y z :=
  ⟨8, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_227 (he : Even 227) (h16 : ¬ (16 ∣ 227)) (hne : 227 ≠ 158) : ∃ w x y z : ℕ, P 227 w x y z :=
  absurd he (by decide)
private theorem exists_228 (he : Even 228) (h16 : ¬ (16 ∣ 228)) (hne : 228 ≠ 158) : ∃ w x y z : ℕ, P 228 w x y z :=
  ⟨14, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_229 (he : Even 229) (h16 : ¬ (16 ∣ 229)) (hne : 229 ≠ 158) : ∃ w x y z : ℕ, P 229 w x y z :=
  absurd he (by decide)
private theorem exists_230 (he : Even 230) (h16 : ¬ (16 ∣ 230)) (hne : 230 ≠ 158) : ∃ w x y z : ℕ, P 230 w x y z :=
  ⟨15, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_231 (he : Even 231) (h16 : ¬ (16 ∣ 231)) (hne : 231 ≠ 158) : ∃ w x y z : ℕ, P 231 w x y z :=
  absurd he (by decide)
private theorem exists_232 (he : Even 232) (h16 : ¬ (16 ∣ 232)) (hne : 232 ≠ 158) : ∃ w x y z : ℕ, P 232 w x y z :=
  ⟨14, 4, 0, 1, by unfold P; norm_num⟩
private theorem exists_233 (he : Even 233) (h16 : ¬ (16 ∣ 233)) (hne : 233 ≠ 158) : ∃ w x y z : ℕ, P 233 w x y z :=
  absurd he (by decide)
private theorem exists_234 (he : Even 234) (h16 : ¬ (16 ∣ 234)) (hne : 234 ≠ 158) : ∃ w x y z : ℕ, P 234 w x y z :=
  ⟨15, 1, 1, 1, by unfold P; norm_num⟩
private theorem exists_235 (he : Even 235) (h16 : ¬ (16 ∣ 235)) (hne : 235 ≠ 158) : ∃ w x y z : ℕ, P 235 w x y z :=
  absurd he (by decide)
private theorem exists_236 (he : Even 236) (h16 : ¬ (16 ∣ 236)) (hne : 236 ≠ 158) : ∃ w x y z : ℕ, P 236 w x y z :=
  ⟨6, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_237 (he : Even 237) (h16 : ¬ (16 ∣ 237)) (hne : 237 ≠ 158) : ∃ w x y z : ℕ, P 237 w x y z :=
  absurd he (by decide)
private theorem exists_238 (he : Even 238) (h16 : ¬ (16 ∣ 238)) (hne : 238 ≠ 158) : ∃ w x y z : ℕ, P 238 w x y z :=
  ⟨13, 1, 1, 2, by unfold P; norm_num⟩
private theorem exists_239 (he : Even 239) (h16 : ¬ (16 ∣ 239)) (hne : 239 ≠ 158) : ∃ w x y z : ℕ, P 239 w x y z :=
  absurd he (by decide)
private theorem exists_240 (he : Even 240) (h16 : ¬ (16 ∣ 240)) (hne : 240 ≠ 158) : ∃ w x y z : ℕ, P 240 w x y z :=
  absurd (by decide) h16
private theorem exists_241 (he : Even 241) (h16 : ¬ (16 ∣ 241)) (hne : 241 ≠ 158) : ∃ w x y z : ℕ, P 241 w x y z :=
  absurd he (by decide)
private theorem exists_242 (he : Even 242) (h16 : ¬ (16 ∣ 242)) (hne : 242 ≠ 158) : ∃ w x y z : ℕ, P 242 w x y z :=
  ⟨12, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_243 (he : Even 243) (h16 : ¬ (16 ∣ 243)) (hne : 243 ≠ 158) : ∃ w x y z : ℕ, P 243 w x y z :=
  absurd he (by decide)
private theorem exists_244 (he : Even 244) (h16 : ¬ (16 ∣ 244)) (hne : 244 ≠ 158) : ∃ w x y z : ℕ, P 244 w x y z :=
  ⟨13, 6, 1, 0, by unfold P; norm_num⟩
private theorem exists_245 (he : Even 245) (h16 : ¬ (16 ∣ 245)) (hne : 245 ≠ 158) : ∃ w x y z : ℕ, P 245 w x y z :=
  absurd he (by decide)
private theorem exists_246 (he : Even 246) (h16 : ¬ (16 ∣ 246)) (hne : 246 ≠ 158) : ∃ w x y z : ℕ, P 246 w x y z :=
  ⟨14, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_247 (he : Even 247) (h16 : ¬ (16 ∣ 247)) (hne : 247 ≠ 158) : ∃ w x y z : ℕ, P 247 w x y z :=
  absurd he (by decide)
private theorem exists_248 (he : Even 248) (h16 : ¬ (16 ∣ 248)) (hne : 248 ≠ 158) : ∃ w x y z : ℕ, P 248 w x y z :=
  ⟨0, 10, 2, 0, by unfold P; norm_num⟩
private theorem exists_249 (he : Even 249) (h16 : ¬ (16 ∣ 249)) (hne : 249 ≠ 158) : ∃ w x y z : ℕ, P 249 w x y z :=
  absurd he (by decide)
private theorem exists_250 (he : Even 250) (h16 : ¬ (16 ∣ 250)) (hne : 250 ≠ 158) : ∃ w x y z : ℕ, P 250 w x y z :=
  ⟨14, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_251 (he : Even 251) (h16 : ¬ (16 ∣ 251)) (hne : 251 ≠ 158) : ∃ w x y z : ℕ, P 251 w x y z :=
  absurd he (by decide)
private theorem exists_252 (he : Even 252) (h16 : ¬ (16 ∣ 252)) (hne : 252 ≠ 158) : ∃ w x y z : ℕ, P 252 w x y z :=
  ⟨11, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_253 (he : Even 253) (h16 : ¬ (16 ∣ 253)) (hne : 253 ≠ 158) : ∃ w x y z : ℕ, P 253 w x y z :=
  absurd he (by decide)
private theorem exists_254 (he : Even 254) (h16 : ¬ (16 ∣ 254)) (hne : 254 ≠ 158) : ∃ w x y z : ℕ, P 254 w x y z :=
  ⟨3, 11, 1, 0, by unfold P; norm_num⟩
private theorem exists_255 (he : Even 255) (h16 : ¬ (16 ∣ 255)) (hne : 255 ≠ 158) : ∃ w x y z : ℕ, P 255 w x y z :=
  absurd he (by decide)
private theorem exists_256 (he : Even 256) (h16 : ¬ (16 ∣ 256)) (hne : 256 ≠ 158) : ∃ w x y z : ℕ, P 256 w x y z :=
  absurd (by decide) h16
private theorem exists_257 (he : Even 257) (h16 : ¬ (16 ∣ 257)) (hne : 257 ≠ 158) : ∃ w x y z : ℕ, P 257 w x y z :=
  absurd he (by decide)
private theorem exists_258 (he : Even 258) (h16 : ¬ (16 ∣ 258)) (hne : 258 ≠ 158) : ∃ w x y z : ℕ, P 258 w x y z :=
  ⟨16, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_259 (he : Even 259) (h16 : ¬ (16 ∣ 259)) (hne : 259 ≠ 158) : ∃ w x y z : ℕ, P 259 w x y z :=
  absurd he (by decide)
private theorem exists_260 (he : Even 260) (h16 : ¬ (16 ∣ 260)) (hne : 260 ≠ 158) : ∃ w x y z : ℕ, P 260 w x y z :=
  ⟨15, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_261 (he : Even 261) (h16 : ¬ (16 ∣ 261)) (hne : 261 ≠ 158) : ∃ w x y z : ℕ, P 261 w x y z :=
  absurd he (by decide)
private theorem exists_262 (he : Even 262) (h16 : ¬ (16 ∣ 262)) (hne : 262 ≠ 158) : ∃ w x y z : ℕ, P 262 w x y z :=
  ⟨10, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_263 (he : Even 263) (h16 : ¬ (16 ∣ 263)) (hne : 263 ≠ 158) : ∃ w x y z : ℕ, P 263 w x y z :=
  absurd he (by decide)
private theorem exists_264 (he : Even 264) (h16 : ¬ (16 ∣ 264)) (hne : 264 ≠ 158) : ∃ w x y z : ℕ, P 264 w x y z :=
  ⟨16, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_265 (he : Even 265) (h16 : ¬ (16 ∣ 265)) (hne : 265 ≠ 158) : ∃ w x y z : ℕ, P 265 w x y z :=
  absurd he (by decide)
private theorem exists_266 (he : Even 266) (h16 : ¬ (16 ∣ 266)) (hne : 266 ≠ 158) : ∃ w x y z : ℕ, P 266 w x y z :=
  ⟨10, 9, 0, 1, by unfold P; norm_num⟩
private theorem exists_267 (he : Even 267) (h16 : ¬ (16 ∣ 267)) (hne : 267 ≠ 158) : ∃ w x y z : ℕ, P 267 w x y z :=
  absurd he (by decide)
private theorem exists_268 (he : Even 268) (h16 : ¬ (16 ∣ 268)) (hne : 268 ≠ 158) : ∃ w x y z : ℕ, P 268 w x y z :=
  ⟨14, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_269 (he : Even 269) (h16 : ¬ (16 ∣ 269)) (hne : 269 ≠ 158) : ∃ w x y z : ℕ, P 269 w x y z :=
  absurd he (by decide)
private theorem exists_270 (he : Even 270) (h16 : ¬ (16 ∣ 270)) (hne : 270 ≠ 158) : ∃ w x y z : ℕ, P 270 w x y z :=
  ⟨13, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_271 (he : Even 271) (h16 : ¬ (16 ∣ 271)) (hne : 271 ≠ 158) : ∃ w x y z : ℕ, P 271 w x y z :=
  absurd he (by decide)
private theorem exists_272 (he : Even 272) (h16 : ¬ (16 ∣ 272)) (hne : 272 ≠ 158) : ∃ w x y z : ℕ, P 272 w x y z :=
  absurd (by decide) h16
private theorem exists_273 (he : Even 273) (h16 : ¬ (16 ∣ 273)) (hne : 273 ≠ 158) : ∃ w x y z : ℕ, P 273 w x y z :=
  absurd he (by decide)
private theorem exists_274 (he : Even 274) (h16 : ¬ (16 ∣ 274)) (hne : 274 ≠ 158) : ∃ w x y z : ℕ, P 274 w x y z :=
  ⟨16, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_275 (he : Even 275) (h16 : ¬ (16 ∣ 275)) (hne : 275 ≠ 158) : ∃ w x y z : ℕ, P 275 w x y z :=
  absurd he (by decide)
private theorem exists_276 (he : Even 276) (h16 : ¬ (16 ∣ 276)) (hne : 276 ≠ 158) : ∃ w x y z : ℕ, P 276 w x y z :=
  ⟨14, 4, 2, 0, by unfold P; norm_num⟩
private theorem exists_277 (he : Even 277) (h16 : ¬ (16 ∣ 277)) (hne : 277 ≠ 158) : ∃ w x y z : ℕ, P 277 w x y z :=
  absurd he (by decide)
private theorem exists_278 (he : Even 278) (h16 : ¬ (16 ∣ 278)) (hne : 278 ≠ 158) : ∃ w x y z : ℕ, P 278 w x y z :=
  ⟨6, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_279 (he : Even 279) (h16 : ¬ (16 ∣ 279)) (hne : 279 ≠ 158) : ∃ w x y z : ℕ, P 279 w x y z :=
  absurd he (by decide)
private theorem exists_280 (he : Even 280) (h16 : ¬ (16 ∣ 280)) (hne : 280 ≠ 158) : ∃ w x y z : ℕ, P 280 w x y z :=
  ⟨14, 4, 2, 1, by unfold P; norm_num⟩
private theorem exists_281 (he : Even 281) (h16 : ¬ (16 ∣ 281)) (hne : 281 ≠ 158) : ∃ w x y z : ℕ, P 281 w x y z :=
  absurd he (by decide)
private theorem exists_282 (he : Even 282) (h16 : ¬ (16 ∣ 282)) (hne : 282 ≠ 158) : ∃ w x y z : ℕ, P 282 w x y z :=
  ⟨6, 11, 0, 1, by unfold P; norm_num⟩
private theorem exists_283 (he : Even 283) (h16 : ¬ (16 ∣ 283)) (hne : 283 ≠ 158) : ∃ w x y z : ℕ, P 283 w x y z :=
  absurd he (by decide)
private theorem exists_284 (he : Even 284) (h16 : ¬ (16 ∣ 284)) (hne : 284 ≠ 158) : ∃ w x y z : ℕ, P 284 w x y z :=
  ⟨9, 10, 1, 0, by unfold P; norm_num⟩
private theorem exists_285 (he : Even 285) (h16 : ¬ (16 ∣ 285)) (hne : 285 ≠ 158) : ∃ w x y z : ℕ, P 285 w x y z :=
  absurd he (by decide)
private theorem exists_286 (he : Even 286) (h16 : ¬ (16 ∣ 286)) (hne : 286 ≠ 158) : ∃ w x y z : ℕ, P 286 w x y z :=
  ⟨11, 9, 1, 0, by unfold P; norm_num⟩
private theorem exists_287 (he : Even 287) (h16 : ¬ (16 ∣ 287)) (hne : 287 ≠ 158) : ∃ w x y z : ℕ, P 287 w x y z :=
  absurd he (by decide)
private theorem exists_288 (he : Even 288) (h16 : ¬ (16 ∣ 288)) (hne : 288 ≠ 158) : ∃ w x y z : ℕ, P 288 w x y z :=
  absurd (by decide) h16
private theorem exists_289 (he : Even 289) (h16 : ¬ (16 ∣ 289)) (hne : 289 ≠ 158) : ∃ w x y z : ℕ, P 289 w x y z :=
  absurd he (by decide)
private theorem exists_290 (he : Even 290) (h16 : ¬ (16 ∣ 290)) (hne : 290 ≠ 158) : ∃ w x y z : ℕ, P 290 w x y z :=
  ⟨12, 7, 2, 0, by unfold P; norm_num⟩
private theorem exists_291 (he : Even 291) (h16 : ¬ (16 ∣ 291)) (hne : 291 ≠ 158) : ∃ w x y z : ℕ, P 291 w x y z :=
  absurd he (by decide)
private theorem exists_292 (he : Even 292) (h16 : ¬ (16 ∣ 292)) (hne : 292 ≠ 158) : ∃ w x y z : ℕ, P 292 w x y z :=
  ⟨2, 12, 0, 0, by unfold P; norm_num⟩
private theorem exists_293 (he : Even 293) (h16 : ¬ (16 ∣ 293)) (hne : 293 ≠ 158) : ∃ w x y z : ℕ, P 293 w x y z :=
  absurd he (by decide)
private theorem exists_294 (he : Even 294) (h16 : ¬ (16 ∣ 294)) (hne : 294 ≠ 158) : ∃ w x y z : ℕ, P 294 w x y z :=
  ⟨14, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_295 (he : Even 295) (h16 : ¬ (16 ∣ 295)) (hne : 295 ≠ 158) : ∃ w x y z : ℕ, P 295 w x y z :=
  absurd he (by decide)
private theorem exists_296 (he : Even 296) (h16 : ¬ (16 ∣ 296)) (hne : 296 ≠ 158) : ∃ w x y z : ℕ, P 296 w x y z :=
  ⟨2, 12, 0, 1, by unfold P; norm_num⟩
private theorem exists_297 (he : Even 297) (h16 : ¬ (16 ∣ 297)) (hne : 297 ≠ 158) : ∃ w x y z : ℕ, P 297 w x y z :=
  absurd he (by decide)
private theorem exists_298 (he : Even 298) (h16 : ¬ (16 ∣ 298)) (hne : 298 ≠ 158) : ∃ w x y z : ℕ, P 298 w x y z :=
  ⟨14, 7, 0, 1, by unfold P; norm_num⟩
private theorem exists_299 (he : Even 299) (h16 : ¬ (16 ∣ 299)) (hne : 299 ≠ 158) : ∃ w x y z : ℕ, P 299 w x y z :=
  absurd he (by decide)
private theorem exists_300 (he : Even 300) (h16 : ¬ (16 ∣ 300)) (hne : 300 ≠ 158) : ∃ w x y z : ℕ, P 300 w x y z :=
  ⟨10, 10, 0, 0, by unfold P; norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_151 h0 h1 h2
  · exact exists_152 h0 h1 h2
  · exact exists_153 h0 h1 h2
  · exact exists_154 h0 h1 h2
  · exact exists_155 h0 h1 h2
  · exact exists_156 h0 h1 h2
  · exact exists_157 h0 h1 h2
  · exact exists_158 h0 h1 h2
  · exact exists_159 h0 h1 h2
  · exact exists_160 h0 h1 h2
  · exact exists_161 h0 h1 h2
  · exact exists_162 h0 h1 h2
  · exact exists_163 h0 h1 h2
  · exact exists_164 h0 h1 h2
  · exact exists_165 h0 h1 h2
  · exact exists_166 h0 h1 h2
  · exact exists_167 h0 h1 h2
  · exact exists_168 h0 h1 h2
  · exact exists_169 h0 h1 h2
  · exact exists_170 h0 h1 h2
  · exact exists_171 h0 h1 h2
  · exact exists_172 h0 h1 h2
  · exact exists_173 h0 h1 h2
  · exact exists_174 h0 h1 h2
  · exact exists_175 h0 h1 h2
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_176 h0 h1 h2
  · exact exists_177 h0 h1 h2
  · exact exists_178 h0 h1 h2
  · exact exists_179 h0 h1 h2
  · exact exists_180 h0 h1 h2
  · exact exists_181 h0 h1 h2
  · exact exists_182 h0 h1 h2
  · exact exists_183 h0 h1 h2
  · exact exists_184 h0 h1 h2
  · exact exists_185 h0 h1 h2
  · exact exists_186 h0 h1 h2
  · exact exists_187 h0 h1 h2
  · exact exists_188 h0 h1 h2
  · exact exists_189 h0 h1 h2
  · exact exists_190 h0 h1 h2
  · exact exists_191 h0 h1 h2
  · exact exists_192 h0 h1 h2
  · exact exists_193 h0 h1 h2
  · exact exists_194 h0 h1 h2
  · exact exists_195 h0 h1 h2
  · exact exists_196 h0 h1 h2
  · exact exists_197 h0 h1 h2
  · exact exists_198 h0 h1 h2
  · exact exists_199 h0 h1 h2
  · exact exists_200 h0 h1 h2
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_201 h0 h1 h2
  · exact exists_202 h0 h1 h2
  · exact exists_203 h0 h1 h2
  · exact exists_204 h0 h1 h2
  · exact exists_205 h0 h1 h2
  · exact exists_206 h0 h1 h2
  · exact exists_207 h0 h1 h2
  · exact exists_208 h0 h1 h2
  · exact exists_209 h0 h1 h2
  · exact exists_210 h0 h1 h2
  · exact exists_211 h0 h1 h2
  · exact exists_212 h0 h1 h2
  · exact exists_213 h0 h1 h2
  · exact exists_214 h0 h1 h2
  · exact exists_215 h0 h1 h2
  · exact exists_216 h0 h1 h2
  · exact exists_217 h0 h1 h2
  · exact exists_218 h0 h1 h2
  · exact exists_219 h0 h1 h2
  · exact exists_220 h0 h1 h2
  · exact exists_221 h0 h1 h2
  · exact exists_222 h0 h1 h2
  · exact exists_223 h0 h1 h2
  · exact exists_224 h0 h1 h2
  · exact exists_225 h0 h1 h2
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_226 h0 h1 h2
  · exact exists_227 h0 h1 h2
  · exact exists_228 h0 h1 h2
  · exact exists_229 h0 h1 h2
  · exact exists_230 h0 h1 h2
  · exact exists_231 h0 h1 h2
  · exact exists_232 h0 h1 h2
  · exact exists_233 h0 h1 h2
  · exact exists_234 h0 h1 h2
  · exact exists_235 h0 h1 h2
  · exact exists_236 h0 h1 h2
  · exact exists_237 h0 h1 h2
  · exact exists_238 h0 h1 h2
  · exact exists_239 h0 h1 h2
  · exact exists_240 h0 h1 h2
  · exact exists_241 h0 h1 h2
  · exact exists_242 h0 h1 h2
  · exact exists_243 h0 h1 h2
  · exact exists_244 h0 h1 h2
  · exact exists_245 h0 h1 h2
  · exact exists_246 h0 h1 h2
  · exact exists_247 h0 h1 h2
  · exact exists_248 h0 h1 h2
  · exact exists_249 h0 h1 h2
  · exact exists_250 h0 h1 h2
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_251 h0 h1 h2
  · exact exists_252 h0 h1 h2
  · exact exists_253 h0 h1 h2
  · exact exists_254 h0 h1 h2
  · exact exists_255 h0 h1 h2
  · exact exists_256 h0 h1 h2
  · exact exists_257 h0 h1 h2
  · exact exists_258 h0 h1 h2
  · exact exists_259 h0 h1 h2
  · exact exists_260 h0 h1 h2
  · exact exists_261 h0 h1 h2
  · exact exists_262 h0 h1 h2
  · exact exists_263 h0 h1 h2
  · exact exists_264 h0 h1 h2
  · exact exists_265 h0 h1 h2
  · exact exists_266 h0 h1 h2
  · exact exists_267 h0 h1 h2
  · exact exists_268 h0 h1 h2
  · exact exists_269 h0 h1 h2
  · exact exists_270 h0 h1 h2
  · exact exists_271 h0 h1 h2
  · exact exists_272 h0 h1 h2
  · exact exists_273 h0 h1 h2
  · exact exists_274 h0 h1 h2
  · exact exists_275 h0 h1 h2
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_276 h0 h1 h2
  · exact exists_277 h0 h1 h2
  · exact exists_278 h0 h1 h2
  · exact exists_279 h0 h1 h2
  · exact exists_280 h0 h1 h2
  · exact exists_281 h0 h1 h2
  · exact exists_282 h0 h1 h2
  · exact exists_283 h0 h1 h2
  · exact exists_284 h0 h1 h2
  · exact exists_285 h0 h1 h2
  · exact exists_286 h0 h1 h2
  · exact exists_287 h0 h1 h2
  · exact exists_288 h0 h1 h2
  · exact exists_289 h0 h1 h2
  · exact exists_290 h0 h1 h2
  · exact exists_291 h0 h1 h2
  · exact exists_292 h0 h1 h2
  · exact exists_293 h0 h1 h2
  · exact exists_294 h0 h1 h2
  · exact exists_295 h0 h1 h2
  · exact exists_296 h0 h1 h2
  · exact exists_297 h0 h1 h2
  · exact exists_298 h0 h1 h2
  · exact exists_299 h0 h1 h2
  · exact exists_300 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0 h1 h2
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0 h1 h2
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0 h1 h2
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0 h1 h2
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0 h1 h2
  exact block_276_300 n h276 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 300 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a346643_R1_H2_R1_H2_R1
