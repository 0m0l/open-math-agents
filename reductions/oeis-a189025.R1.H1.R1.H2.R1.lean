import OMAReductions.R_oeis_a189025_R1_H1_R1
import Mathlib

/-
  Every n with 153 < n ≤ 303 satisfies the leftover claim H2 of oeis-a189025.R1.H1.R1, by explicit witnesses.
  The leftover is every n > 303.
-/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1

private theorem exists_154 (he : Even 154) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 154 ∧ (154 - p) ^ 2 < 4 * 154 :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 155 ∧ (155 - p) ^ 2 < 4 * 155 :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 156 ∧ (156 - p) ^ 2 < 4 * 156 :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 157 ∧ (157 - p) ^ 2 < 4 * 157 :=
  absurd he (by decide)
private theorem exists_158 (he : Even 158) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 158 ∧ (158 - p) ^ 2 < 4 * 158 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 159 ∧ (159 - p) ^ 2 < 4 * 159 :=
  absurd he (by decide)
private theorem exists_160 (he : Even 160) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 160 ∧ (160 - p) ^ 2 < 4 * 160 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 161 ∧ (161 - p) ^ 2 < 4 * 161 :=
  absurd he (by decide)
private theorem exists_162 (he : Even 162) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 162 ∧ (162 - p) ^ 2 < 4 * 162 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 163 ∧ (163 - p) ^ 2 < 4 * 163 :=
  absurd he (by decide)
private theorem exists_164 (he : Even 164) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 164 ∧ (164 - p) ^ 2 < 4 * 164 :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 165 ∧ (165 - p) ^ 2 < 4 * 165 :=
  absurd he (by decide)
private theorem exists_166 (he : Even 166) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 166 ∧ (166 - p) ^ 2 < 4 * 166 :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 167 ∧ (167 - p) ^ 2 < 4 * 167 :=
  absurd he (by decide)
private theorem exists_168 (he : Even 168) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 168 ∧ (168 - p) ^ 2 < 4 * 168 :=
  ⟨167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 169 ∧ (169 - p) ^ 2 < 4 * 169 :=
  absurd he (by decide)
private theorem exists_170 (he : Even 170) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 170 ∧ (170 - p) ^ 2 < 4 * 170 :=
  ⟨167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 171 ∧ (171 - p) ^ 2 < 4 * 171 :=
  absurd he (by decide)
private theorem exists_172 (he : Even 172) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 172 ∧ (172 - p) ^ 2 < 4 * 172 :=
  ⟨167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 173 ∧ (173 - p) ^ 2 < 4 * 173 :=
  absurd he (by decide)
private theorem exists_174 (he : Even 174) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 174 ∧ (174 - p) ^ 2 < 4 * 174 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 175 ∧ (175 - p) ^ 2 < 4 * 175 :=
  absurd he (by decide)
private theorem exists_176 (he : Even 176) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 176 ∧ (176 - p) ^ 2 < 4 * 176 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 177 ∧ (177 - p) ^ 2 < 4 * 177 :=
  absurd he (by decide)
private theorem exists_178 (he : Even 178) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 178 ∧ (178 - p) ^ 2 < 4 * 178 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 179 ∧ (179 - p) ^ 2 < 4 * 179 :=
  absurd he (by decide)
private theorem exists_180 (he : Even 180) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 180 ∧ (180 - p) ^ 2 < 4 * 180 :=
  ⟨179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 181 ∧ (181 - p) ^ 2 < 4 * 181 :=
  absurd he (by decide)
private theorem exists_182 (he : Even 182) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 182 ∧ (182 - p) ^ 2 < 4 * 182 :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 183 ∧ (183 - p) ^ 2 < 4 * 183 :=
  absurd he (by decide)
private theorem exists_184 (he : Even 184) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 184 ∧ (184 - p) ^ 2 < 4 * 184 :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 185 ∧ (185 - p) ^ 2 < 4 * 185 :=
  absurd he (by decide)
private theorem exists_186 (he : Even 186) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 186 ∧ (186 - p) ^ 2 < 4 * 186 :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 187 ∧ (187 - p) ^ 2 < 4 * 187 :=
  absurd he (by decide)
private theorem exists_188 (he : Even 188) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 188 ∧ (188 - p) ^ 2 < 4 * 188 :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 189 ∧ (189 - p) ^ 2 < 4 * 189 :=
  absurd he (by decide)
private theorem exists_190 (he : Even 190) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 190 ∧ (190 - p) ^ 2 < 4 * 190 :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 191 ∧ (191 - p) ^ 2 < 4 * 191 :=
  absurd he (by decide)
private theorem exists_192 (he : Even 192) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 192 ∧ (192 - p) ^ 2 < 4 * 192 :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 193 ∧ (193 - p) ^ 2 < 4 * 193 :=
  absurd he (by decide)
private theorem exists_194 (he : Even 194) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 194 ∧ (194 - p) ^ 2 < 4 * 194 :=
  ⟨193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 195 ∧ (195 - p) ^ 2 < 4 * 195 :=
  absurd he (by decide)
private theorem exists_196 (he : Even 196) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 196 ∧ (196 - p) ^ 2 < 4 * 196 :=
  ⟨193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 197 ∧ (197 - p) ^ 2 < 4 * 197 :=
  absurd he (by decide)
private theorem exists_198 (he : Even 198) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 198 ∧ (198 - p) ^ 2 < 4 * 198 :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 199 ∧ (199 - p) ^ 2 < 4 * 199 :=
  absurd he (by decide)
private theorem exists_200 (he : Even 200) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 200 ∧ (200 - p) ^ 2 < 4 * 200 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 201 ∧ (201 - p) ^ 2 < 4 * 201 :=
  absurd he (by decide)
private theorem exists_202 (he : Even 202) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 202 ∧ (202 - p) ^ 2 < 4 * 202 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 203 ∧ (203 - p) ^ 2 < 4 * 203 :=
  absurd he (by decide)
private theorem exists_204 (he : Even 204) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 204 ∧ (204 - p) ^ 2 < 4 * 204 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 205 ∧ (205 - p) ^ 2 < 4 * 205 :=
  absurd he (by decide)
private theorem exists_206 (he : Even 206) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 206 ∧ (206 - p) ^ 2 < 4 * 206 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 207 ∧ (207 - p) ^ 2 < 4 * 207 :=
  absurd he (by decide)
private theorem exists_208 (he : Even 208) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 208 ∧ (208 - p) ^ 2 < 4 * 208 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 209 ∧ (209 - p) ^ 2 < 4 * 209 :=
  absurd he (by decide)
private theorem exists_210 (he : Even 210) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 210 ∧ (210 - p) ^ 2 < 4 * 210 :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 211 ∧ (211 - p) ^ 2 < 4 * 211 :=
  absurd he (by decide)
private theorem exists_212 (he : Even 212) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 212 ∧ (212 - p) ^ 2 < 4 * 212 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 213 ∧ (213 - p) ^ 2 < 4 * 213 :=
  absurd he (by decide)
private theorem exists_214 (he : Even 214) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 214 ∧ (214 - p) ^ 2 < 4 * 214 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 215 ∧ (215 - p) ^ 2 < 4 * 215 :=
  absurd he (by decide)
private theorem exists_216 (he : Even 216) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 216 ∧ (216 - p) ^ 2 < 4 * 216 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 217 ∧ (217 - p) ^ 2 < 4 * 217 :=
  absurd he (by decide)
private theorem exists_218 (he : Even 218) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 218 ∧ (218 - p) ^ 2 < 4 * 218 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 219 ∧ (219 - p) ^ 2 < 4 * 219 :=
  absurd he (by decide)
private theorem exists_220 (he : Even 220) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 220 ∧ (220 - p) ^ 2 < 4 * 220 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 221 ∧ (221 - p) ^ 2 < 4 * 221 :=
  absurd he (by decide)
private theorem exists_222 (he : Even 222) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 222 ∧ (222 - p) ^ 2 < 4 * 222 :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 223 ∧ (223 - p) ^ 2 < 4 * 223 :=
  absurd he (by decide)
private theorem exists_224 (he : Even 224) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 224 ∧ (224 - p) ^ 2 < 4 * 224 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 225 ∧ (225 - p) ^ 2 < 4 * 225 :=
  absurd he (by decide)
private theorem exists_226 (he : Even 226) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 226 ∧ (226 - p) ^ 2 < 4 * 226 :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 227 ∧ (227 - p) ^ 2 < 4 * 227 :=
  absurd he (by decide)
private theorem exists_228 (he : Even 228) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 228 ∧ (228 - p) ^ 2 < 4 * 228 :=
  ⟨227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 229 ∧ (229 - p) ^ 2 < 4 * 229 :=
  absurd he (by decide)
private theorem exists_230 (he : Even 230) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 230 ∧ (230 - p) ^ 2 < 4 * 230 :=
  ⟨229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 231 ∧ (231 - p) ^ 2 < 4 * 231 :=
  absurd he (by decide)
private theorem exists_232 (he : Even 232) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 232 ∧ (232 - p) ^ 2 < 4 * 232 :=
  ⟨229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 233 ∧ (233 - p) ^ 2 < 4 * 233 :=
  absurd he (by decide)
private theorem exists_234 (he : Even 234) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 234 ∧ (234 - p) ^ 2 < 4 * 234 :=
  ⟨233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 235 ∧ (235 - p) ^ 2 < 4 * 235 :=
  absurd he (by decide)
private theorem exists_236 (he : Even 236) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 236 ∧ (236 - p) ^ 2 < 4 * 236 :=
  ⟨233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 237 ∧ (237 - p) ^ 2 < 4 * 237 :=
  absurd he (by decide)
private theorem exists_238 (he : Even 238) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 238 ∧ (238 - p) ^ 2 < 4 * 238 :=
  ⟨233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 239 ∧ (239 - p) ^ 2 < 4 * 239 :=
  absurd he (by decide)
private theorem exists_240 (he : Even 240) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 240 ∧ (240 - p) ^ 2 < 4 * 240 :=
  ⟨239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 241 ∧ (241 - p) ^ 2 < 4 * 241 :=
  absurd he (by decide)
private theorem exists_242 (he : Even 242) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 242 ∧ (242 - p) ^ 2 < 4 * 242 :=
  ⟨241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 243 ∧ (243 - p) ^ 2 < 4 * 243 :=
  absurd he (by decide)
private theorem exists_244 (he : Even 244) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 244 ∧ (244 - p) ^ 2 < 4 * 244 :=
  ⟨241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 245 ∧ (245 - p) ^ 2 < 4 * 245 :=
  absurd he (by decide)
private theorem exists_246 (he : Even 246) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 246 ∧ (246 - p) ^ 2 < 4 * 246 :=
  ⟨241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 247 ∧ (247 - p) ^ 2 < 4 * 247 :=
  absurd he (by decide)
private theorem exists_248 (he : Even 248) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 248 ∧ (248 - p) ^ 2 < 4 * 248 :=
  ⟨241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 249 ∧ (249 - p) ^ 2 < 4 * 249 :=
  absurd he (by decide)
private theorem exists_250 (he : Even 250) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 250 ∧ (250 - p) ^ 2 < 4 * 250 :=
  ⟨241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 251 ∧ (251 - p) ^ 2 < 4 * 251 :=
  absurd he (by decide)
private theorem exists_252 (he : Even 252) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 252 ∧ (252 - p) ^ 2 < 4 * 252 :=
  ⟨251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 253 ∧ (253 - p) ^ 2 < 4 * 253 :=
  absurd he (by decide)
private theorem exists_254 (he : Even 254) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 254 ∧ (254 - p) ^ 2 < 4 * 254 :=
  ⟨251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 255 ∧ (255 - p) ^ 2 < 4 * 255 :=
  absurd he (by decide)
private theorem exists_256 (he : Even 256) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 256 ∧ (256 - p) ^ 2 < 4 * 256 :=
  ⟨251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 257 ∧ (257 - p) ^ 2 < 4 * 257 :=
  absurd he (by decide)
private theorem exists_258 (he : Even 258) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 258 ∧ (258 - p) ^ 2 < 4 * 258 :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 259 ∧ (259 - p) ^ 2 < 4 * 259 :=
  absurd he (by decide)
private theorem exists_260 (he : Even 260) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 260 ∧ (260 - p) ^ 2 < 4 * 260 :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 261 ∧ (261 - p) ^ 2 < 4 * 261 :=
  absurd he (by decide)
private theorem exists_262 (he : Even 262) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 262 ∧ (262 - p) ^ 2 < 4 * 262 :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 263 ∧ (263 - p) ^ 2 < 4 * 263 :=
  absurd he (by decide)
private theorem exists_264 (he : Even 264) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 264 ∧ (264 - p) ^ 2 < 4 * 264 :=
  ⟨263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 265 ∧ (265 - p) ^ 2 < 4 * 265 :=
  absurd he (by decide)
private theorem exists_266 (he : Even 266) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 266 ∧ (266 - p) ^ 2 < 4 * 266 :=
  ⟨263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 267 ∧ (267 - p) ^ 2 < 4 * 267 :=
  absurd he (by decide)
private theorem exists_268 (he : Even 268) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 268 ∧ (268 - p) ^ 2 < 4 * 268 :=
  ⟨263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 269 ∧ (269 - p) ^ 2 < 4 * 269 :=
  absurd he (by decide)
private theorem exists_270 (he : Even 270) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 270 ∧ (270 - p) ^ 2 < 4 * 270 :=
  ⟨269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 271 ∧ (271 - p) ^ 2 < 4 * 271 :=
  absurd he (by decide)
private theorem exists_272 (he : Even 272) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 272 ∧ (272 - p) ^ 2 < 4 * 272 :=
  ⟨271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 273 ∧ (273 - p) ^ 2 < 4 * 273 :=
  absurd he (by decide)
private theorem exists_274 (he : Even 274) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 274 ∧ (274 - p) ^ 2 < 4 * 274 :=
  ⟨271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 275 ∧ (275 - p) ^ 2 < 4 * 275 :=
  absurd he (by decide)
private theorem exists_276 (he : Even 276) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 276 ∧ (276 - p) ^ 2 < 4 * 276 :=
  ⟨271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 277 ∧ (277 - p) ^ 2 < 4 * 277 :=
  absurd he (by decide)
private theorem exists_278 (he : Even 278) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 278 ∧ (278 - p) ^ 2 < 4 * 278 :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 279 ∧ (279 - p) ^ 2 < 4 * 279 :=
  absurd he (by decide)
private theorem exists_280 (he : Even 280) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 280 ∧ (280 - p) ^ 2 < 4 * 280 :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 281 ∧ (281 - p) ^ 2 < 4 * 281 :=
  absurd he (by decide)
private theorem exists_282 (he : Even 282) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 282 ∧ (282 - p) ^ 2 < 4 * 282 :=
  ⟨281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 283 ∧ (283 - p) ^ 2 < 4 * 283 :=
  absurd he (by decide)
private theorem exists_284 (he : Even 284) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 284 ∧ (284 - p) ^ 2 < 4 * 284 :=
  ⟨283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 285 ∧ (285 - p) ^ 2 < 4 * 285 :=
  absurd he (by decide)
private theorem exists_286 (he : Even 286) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 286 ∧ (286 - p) ^ 2 < 4 * 286 :=
  ⟨283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 287 ∧ (287 - p) ^ 2 < 4 * 287 :=
  absurd he (by decide)
private theorem exists_288 (he : Even 288) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 288 ∧ (288 - p) ^ 2 < 4 * 288 :=
  ⟨283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 289 ∧ (289 - p) ^ 2 < 4 * 289 :=
  absurd he (by decide)
private theorem exists_290 (he : Even 290) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 290 ∧ (290 - p) ^ 2 < 4 * 290 :=
  ⟨283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 291 ∧ (291 - p) ^ 2 < 4 * 291 :=
  absurd he (by decide)
private theorem exists_292 (he : Even 292) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 292 ∧ (292 - p) ^ 2 < 4 * 292 :=
  ⟨283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 293 ∧ (293 - p) ^ 2 < 4 * 293 :=
  absurd he (by decide)
private theorem exists_294 (he : Even 294) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 294 ∧ (294 - p) ^ 2 < 4 * 294 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 295 ∧ (295 - p) ^ 2 < 4 * 295 :=
  absurd he (by decide)
private theorem exists_296 (he : Even 296) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 296 ∧ (296 - p) ^ 2 < 4 * 296 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 297 ∧ (297 - p) ^ 2 < 4 * 297 :=
  absurd he (by decide)
private theorem exists_298 (he : Even 298) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 298 ∧ (298 - p) ^ 2 < 4 * 298 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 299 ∧ (299 - p) ^ 2 < 4 * 299 :=
  absurd he (by decide)
private theorem exists_300 (he : Even 300) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 300 ∧ (300 - p) ^ 2 < 4 * 300 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 301 ∧ (301 - p) ^ 2 < 4 * 301 :=
  absurd he (by decide)
private theorem exists_302 (he : Even 302) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 302 ∧ (302 - p) ^ 2 < 4 * 302 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 303 ∧ (303 - p) ^ 2 < 4 * 303 :=
  absurd he (by decide)
private theorem exists_block_154_173 (n : ℕ) (hlo : 154 ≤ n) (hhi : n ≤ 173) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he
  · exact exists_163 he
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
  · exact exists_168 he
  · exact exists_169 he
  · exact exists_170 he
  · exact exists_171 he
  · exact exists_172 he
  · exact exists_173 he
private theorem exists_block_174_193 (n : ℕ) (hlo : 174 ≤ n) (hhi : n ≤ 193) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_174 he
  · exact exists_175 he
  · exact exists_176 he
  · exact exists_177 he
  · exact exists_178 he
  · exact exists_179 he
  · exact exists_180 he
  · exact exists_181 he
  · exact exists_182 he
  · exact exists_183 he
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
  · exact exists_188 he
  · exact exists_189 he
  · exact exists_190 he
  · exact exists_191 he
  · exact exists_192 he
  · exact exists_193 he
private theorem exists_block_194_213 (n : ℕ) (hlo : 194 ≤ n) (hhi : n ≤ 213) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_194 he
  · exact exists_195 he
  · exact exists_196 he
  · exact exists_197 he
  · exact exists_198 he
  · exact exists_199 he
  · exact exists_200 he
  · exact exists_201 he
  · exact exists_202 he
  · exact exists_203 he
  · exact exists_204 he
  · exact exists_205 he
  · exact exists_206 he
  · exact exists_207 he
  · exact exists_208 he
  · exact exists_209 he
  · exact exists_210 he
  · exact exists_211 he
  · exact exists_212 he
  · exact exists_213 he
private theorem exists_block_214_233 (n : ℕ) (hlo : 214 ≤ n) (hhi : n ≤ 233) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_214 he
  · exact exists_215 he
  · exact exists_216 he
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
private theorem exists_block_234_253 (n : ℕ) (hlo : 234 ≤ n) (hhi : n ≤ 253) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
private theorem exists_block_254_273 (n : ℕ) (hlo : 254 ≤ n) (hhi : n ≤ 273) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
private theorem exists_block_274_293 (n : ℕ) (hlo : 274 ≤ n) (hhi : n ≤ 293) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
private theorem exists_block_294_303 (n : ℕ) (hlo : 294 ≤ n) (hhi : n ≤ 303) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he

private theorem exists_of_range (n : ℕ) (hn : 153 < n) (hN : n ≤ 303) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 174 with h174 | h174
  · exact exists_block_154_173 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h174) he
  rcases Nat.lt_or_ge n 194 with h194 | h194
  · exact exists_block_174_193 n h174 (Nat.lt_succ_iff.mp h194) he
  rcases Nat.lt_or_ge n 214 with h214 | h214
  · exact exists_block_194_213 n h194 (Nat.lt_succ_iff.mp h214) he
  rcases Nat.lt_or_ge n 234 with h234 | h234
  · exact exists_block_214_233 n h214 (Nat.lt_succ_iff.mp h234) he
  rcases Nat.lt_or_ge n 254 with h254 | h254
  · exact exists_block_234_253 n h234 (Nat.lt_succ_iff.mp h254) he
  rcases Nat.lt_or_ge n 274 with h274 | h274
  · exact exists_block_254_273 n h254 (Nat.lt_succ_iff.mp h274) he
  rcases Nat.lt_or_ge n 294 with h294 | h294
  · exact exists_block_274_293 n h274 (Nat.lt_succ_iff.mp h294) he
  exact exists_block_294_303 n h294 hN he

def H1 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → Even n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Even n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 303 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1
