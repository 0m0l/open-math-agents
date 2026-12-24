import OMAReductions.R_oeis_a053001_R3_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a053001.R3.H1.R1 at N = 310 (cases in [161, 310]). -/

namespace OMA.R_oeis_a053001_R3_H1_R1_H2_R1

private theorem exists_161 : ∃ p : ℕ, p.Prime ∧ 161 ^ 2 < p ∧ p < (161 + 1) ^ 2 :=
  ⟨25931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p : ℕ, p.Prime ∧ 162 ^ 2 < p ∧ p < (162 + 1) ^ 2 :=
  ⟨26249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p : ℕ, p.Prime ∧ 163 ^ 2 < p ∧ p < (163 + 1) ^ 2 :=
  ⟨26573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p : ℕ, p.Prime ∧ 164 ^ 2 < p ∧ p < (164 + 1) ^ 2 :=
  ⟨26903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ p : ℕ, p.Prime ∧ 165 ^ 2 < p ∧ p < (165 + 1) ^ 2 :=
  ⟨27239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ p : ℕ, p.Prime ∧ 166 ^ 2 < p ∧ p < (166 + 1) ^ 2 :=
  ⟨27581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ p : ℕ, p.Prime ∧ 167 ^ 2 < p ∧ p < (167 + 1) ^ 2 :=
  ⟨27893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ p : ℕ, p.Prime ∧ 168 ^ 2 < p ∧ p < (168 + 1) ^ 2 :=
  ⟨28229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ p : ℕ, p.Prime ∧ 169 ^ 2 < p ∧ p < (169 + 1) ^ 2 :=
  ⟨28571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ p : ℕ, p.Prime ∧ 170 ^ 2 < p ∧ p < (170 + 1) ^ 2 :=
  ⟨28901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ p : ℕ, p.Prime ∧ 171 ^ 2 < p ∧ p < (171 + 1) ^ 2 :=
  ⟨29243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ p : ℕ, p.Prime ∧ 172 ^ 2 < p ∧ p < (172 + 1) ^ 2 :=
  ⟨29587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ p : ℕ, p.Prime ∧ 173 ^ 2 < p ∧ p < (173 + 1) ^ 2 :=
  ⟨29947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ p : ℕ, p.Prime ∧ 174 ^ 2 < p ∧ p < (174 + 1) ^ 2 :=
  ⟨30293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ p : ℕ, p.Prime ∧ 175 ^ 2 < p ∧ p < (175 + 1) ^ 2 :=
  ⟨30631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ p : ℕ, p.Prime ∧ 176 ^ 2 < p ∧ p < (176 + 1) ^ 2 :=
  ⟨30977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ p : ℕ, p.Prime ∧ 177 ^ 2 < p ∧ p < (177 + 1) ^ 2 :=
  ⟨31333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ p : ℕ, p.Prime ∧ 178 ^ 2 < p ∧ p < (178 + 1) ^ 2 :=
  ⟨31687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ p : ℕ, p.Prime ∧ 179 ^ 2 < p ∧ p < (179 + 1) ^ 2 :=
  ⟨32051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ p : ℕ, p.Prime ∧ 180 ^ 2 < p ∧ p < (180 + 1) ^ 2 :=
  ⟨32401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ p : ℕ, p.Prime ∧ 181 ^ 2 < p ∧ p < (181 + 1) ^ 2 :=
  ⟨32771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ p : ℕ, p.Prime ∧ 182 ^ 2 < p ∧ p < (182 + 1) ^ 2 :=
  ⟨33149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ p : ℕ, p.Prime ∧ 183 ^ 2 < p ∧ p < (183 + 1) ^ 2 :=
  ⟨33493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ p : ℕ, p.Prime ∧ 184 ^ 2 < p ∧ p < (184 + 1) ^ 2 :=
  ⟨33857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ p : ℕ, p.Prime ∧ 185 ^ 2 < p ∧ p < (185 + 1) ^ 2 :=
  ⟨34231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ p : ℕ, p.Prime ∧ 186 ^ 2 < p ∧ p < (186 + 1) ^ 2 :=
  ⟨34603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ p : ℕ, p.Prime ∧ 187 ^ 2 < p ∧ p < (187 + 1) ^ 2 :=
  ⟨34981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ p : ℕ, p.Prime ∧ 188 ^ 2 < p ∧ p < (188 + 1) ^ 2 :=
  ⟨35353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ p : ℕ, p.Prime ∧ 189 ^ 2 < p ∧ p < (189 + 1) ^ 2 :=
  ⟨35729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ p : ℕ, p.Prime ∧ 190 ^ 2 < p ∧ p < (190 + 1) ^ 2 :=
  ⟨36107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ p : ℕ, p.Prime ∧ 191 ^ 2 < p ∧ p < (191 + 1) ^ 2 :=
  ⟨36493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ p : ℕ, p.Prime ∧ 192 ^ 2 < p ∧ p < (192 + 1) ^ 2 :=
  ⟨36871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ p : ℕ, p.Prime ∧ 193 ^ 2 < p ∧ p < (193 + 1) ^ 2 :=
  ⟨37253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ p : ℕ, p.Prime ∧ 194 ^ 2 < p ∧ p < (194 + 1) ^ 2 :=
  ⟨37643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ p : ℕ, p.Prime ∧ 195 ^ 2 < p ∧ p < (195 + 1) ^ 2 :=
  ⟨38039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ p : ℕ, p.Prime ∧ 196 ^ 2 < p ∧ p < (196 + 1) ^ 2 :=
  ⟨38431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ p : ℕ, p.Prime ∧ 197 ^ 2 < p ∧ p < (197 + 1) ^ 2 :=
  ⟨38821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ p : ℕ, p.Prime ∧ 198 ^ 2 < p ∧ p < (198 + 1) ^ 2 :=
  ⟨39209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ p : ℕ, p.Prime ∧ 199 ^ 2 < p ∧ p < (199 + 1) ^ 2 :=
  ⟨39607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ p : ℕ, p.Prime ∧ 200 ^ 2 < p ∧ p < (200 + 1) ^ 2 :=
  ⟨40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ p : ℕ, p.Prime ∧ 201 ^ 2 < p ∧ p < (201 + 1) ^ 2 :=
  ⟨40423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ p : ℕ, p.Prime ∧ 202 ^ 2 < p ∧ p < (202 + 1) ^ 2 :=
  ⟨40813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ p : ℕ, p.Prime ∧ 203 ^ 2 < p ∧ p < (203 + 1) ^ 2 :=
  ⟨41213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ p : ℕ, p.Prime ∧ 204 ^ 2 < p ∧ p < (204 + 1) ^ 2 :=
  ⟨41617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ p : ℕ, p.Prime ∧ 205 ^ 2 < p ∧ p < (205 + 1) ^ 2 :=
  ⟨42043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ p : ℕ, p.Prime ∧ 206 ^ 2 < p ∧ p < (206 + 1) ^ 2 :=
  ⟨42437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ p : ℕ, p.Prime ∧ 207 ^ 2 < p ∧ p < (207 + 1) ^ 2 :=
  ⟨42853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ p : ℕ, p.Prime ∧ 208 ^ 2 < p ∧ p < (208 + 1) ^ 2 :=
  ⟨43271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ p : ℕ, p.Prime ∧ 209 ^ 2 < p ∧ p < (209 + 1) ^ 2 :=
  ⟨43691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ p : ℕ, p.Prime ∧ 210 ^ 2 < p ∧ p < (210 + 1) ^ 2 :=
  ⟨44101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ p : ℕ, p.Prime ∧ 211 ^ 2 < p ∧ p < (211 + 1) ^ 2 :=
  ⟨44531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ p : ℕ, p.Prime ∧ 212 ^ 2 < p ∧ p < (212 + 1) ^ 2 :=
  ⟨44953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ p : ℕ, p.Prime ∧ 213 ^ 2 < p ∧ p < (213 + 1) ^ 2 :=
  ⟨45377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ p : ℕ, p.Prime ∧ 214 ^ 2 < p ∧ p < (214 + 1) ^ 2 :=
  ⟨45817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ p : ℕ, p.Prime ∧ 215 ^ 2 < p ∧ p < (215 + 1) ^ 2 :=
  ⟨46229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ p : ℕ, p.Prime ∧ 216 ^ 2 < p ∧ p < (216 + 1) ^ 2 :=
  ⟨46663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ p : ℕ, p.Prime ∧ 217 ^ 2 < p ∧ p < (217 + 1) ^ 2 :=
  ⟨47093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ p : ℕ, p.Prime ∧ 218 ^ 2 < p ∧ p < (218 + 1) ^ 2 :=
  ⟨47527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ p : ℕ, p.Prime ∧ 219 ^ 2 < p ∧ p < (219 + 1) ^ 2 :=
  ⟨47963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ p : ℕ, p.Prime ∧ 220 ^ 2 < p ∧ p < (220 + 1) ^ 2 :=
  ⟨48407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ p : ℕ, p.Prime ∧ 221 ^ 2 < p ∧ p < (221 + 1) ^ 2 :=
  ⟨48847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ p : ℕ, p.Prime ∧ 222 ^ 2 < p ∧ p < (222 + 1) ^ 2 :=
  ⟨49297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ p : ℕ, p.Prime ∧ 223 ^ 2 < p ∧ p < (223 + 1) ^ 2 :=
  ⟨49739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ p : ℕ, p.Prime ∧ 224 ^ 2 < p ∧ p < (224 + 1) ^ 2 :=
  ⟨50177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ p : ℕ, p.Prime ∧ 225 ^ 2 < p ∧ p < (225 + 1) ^ 2 :=
  ⟨50627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ p : ℕ, p.Prime ∧ 226 ^ 2 < p ∧ p < (226 + 1) ^ 2 :=
  ⟨51109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ p : ℕ, p.Prime ∧ 227 ^ 2 < p ∧ p < (227 + 1) ^ 2 :=
  ⟨51539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ p : ℕ, p.Prime ∧ 228 ^ 2 < p ∧ p < (228 + 1) ^ 2 :=
  ⟨51991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ p : ℕ, p.Prime ∧ 229 ^ 2 < p ∧ p < (229 + 1) ^ 2 :=
  ⟨52453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ p : ℕ, p.Prime ∧ 230 ^ 2 < p ∧ p < (230 + 1) ^ 2 :=
  ⟨52901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ p : ℕ, p.Prime ∧ 231 ^ 2 < p ∧ p < (231 + 1) ^ 2 :=
  ⟨53377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p : ℕ, p.Prime ∧ 232 ^ 2 < p ∧ p < (232 + 1) ^ 2 :=
  ⟨53831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p : ℕ, p.Prime ∧ 233 ^ 2 < p ∧ p < (233 + 1) ^ 2 :=
  ⟨54293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p : ℕ, p.Prime ∧ 234 ^ 2 < p ∧ p < (234 + 1) ^ 2 :=
  ⟨54767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p : ℕ, p.Prime ∧ 235 ^ 2 < p ∧ p < (235 + 1) ^ 2 :=
  ⟨55229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p : ℕ, p.Prime ∧ 236 ^ 2 < p ∧ p < (236 + 1) ^ 2 :=
  ⟨55697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p : ℕ, p.Prime ∧ 237 ^ 2 < p ∧ p < (237 + 1) ^ 2 :=
  ⟨56171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p : ℕ, p.Prime ∧ 238 ^ 2 < p ∧ p < (238 + 1) ^ 2 :=
  ⟨56659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p : ℕ, p.Prime ∧ 239 ^ 2 < p ∧ p < (239 + 1) ^ 2 :=
  ⟨57131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p : ℕ, p.Prime ∧ 240 ^ 2 < p ∧ p < (240 + 1) ^ 2 :=
  ⟨57601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p : ℕ, p.Prime ∧ 241 ^ 2 < p ∧ p < (241 + 1) ^ 2 :=
  ⟨58099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p : ℕ, p.Prime ∧ 242 ^ 2 < p ∧ p < (242 + 1) ^ 2 :=
  ⟨58567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p : ℕ, p.Prime ∧ 243 ^ 2 < p ∧ p < (243 + 1) ^ 2 :=
  ⟨59051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p : ℕ, p.Prime ∧ 244 ^ 2 < p ∧ p < (244 + 1) ^ 2 :=
  ⟨59539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p : ℕ, p.Prime ∧ 245 ^ 2 < p ∧ p < (245 + 1) ^ 2 :=
  ⟨60029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p : ℕ, p.Prime ∧ 246 ^ 2 < p ∧ p < (246 + 1) ^ 2 :=
  ⟨60521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p : ℕ, p.Prime ∧ 247 ^ 2 < p ∧ p < (247 + 1) ^ 2 :=
  ⟨61027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p : ℕ, p.Prime ∧ 248 ^ 2 < p ∧ p < (248 + 1) ^ 2 :=
  ⟨61507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p : ℕ, p.Prime ∧ 249 ^ 2 < p ∧ p < (249 + 1) ^ 2 :=
  ⟨62003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p : ℕ, p.Prime ∧ 250 ^ 2 < p ∧ p < (250 + 1) ^ 2 :=
  ⟨62501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ p : ℕ, p.Prime ∧ 251 ^ 2 < p ∧ p < (251 + 1) ^ 2 :=
  ⟨63029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p : ℕ, p.Prime ∧ 252 ^ 2 < p ∧ p < (252 + 1) ^ 2 :=
  ⟨63521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p : ℕ, p.Prime ∧ 253 ^ 2 < p ∧ p < (253 + 1) ^ 2 :=
  ⟨64013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p : ℕ, p.Prime ∧ 254 ^ 2 < p ∧ p < (254 + 1) ^ 2 :=
  ⟨64553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p : ℕ, p.Prime ∧ 255 ^ 2 < p ∧ p < (255 + 1) ^ 2 :=
  ⟨65027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p : ℕ, p.Prime ∧ 256 ^ 2 < p ∧ p < (256 + 1) ^ 2 :=
  ⟨65537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p : ℕ, p.Prime ∧ 257 ^ 2 < p ∧ p < (257 + 1) ^ 2 :=
  ⟨66067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p : ℕ, p.Prime ∧ 258 ^ 2 < p ∧ p < (258 + 1) ^ 2 :=
  ⟨66569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p : ℕ, p.Prime ∧ 259 ^ 2 < p ∧ p < (259 + 1) ^ 2 :=
  ⟨67103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p : ℕ, p.Prime ∧ 260 ^ 2 < p ∧ p < (260 + 1) ^ 2 :=
  ⟨67601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p : ℕ, p.Prime ∧ 261 ^ 2 < p ∧ p < (261 + 1) ^ 2 :=
  ⟨68141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p : ℕ, p.Prime ∧ 262 ^ 2 < p ∧ p < (262 + 1) ^ 2 :=
  ⟨68659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p : ℕ, p.Prime ∧ 263 ^ 2 < p ∧ p < (263 + 1) ^ 2 :=
  ⟨69191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p : ℕ, p.Prime ∧ 264 ^ 2 < p ∧ p < (264 + 1) ^ 2 :=
  ⟨69697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p : ℕ, p.Prime ∧ 265 ^ 2 < p ∧ p < (265 + 1) ^ 2 :=
  ⟨70229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p : ℕ, p.Prime ∧ 266 ^ 2 < p ∧ p < (266 + 1) ^ 2 :=
  ⟨70769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p : ℕ, p.Prime ∧ 267 ^ 2 < p ∧ p < (267 + 1) ^ 2 :=
  ⟨71293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p : ℕ, p.Prime ∧ 268 ^ 2 < p ∧ p < (268 + 1) ^ 2 :=
  ⟨71837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p : ℕ, p.Prime ∧ 269 ^ 2 < p ∧ p < (269 + 1) ^ 2 :=
  ⟨72367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p : ℕ, p.Prime ∧ 270 ^ 2 < p ∧ p < (270 + 1) ^ 2 :=
  ⟨72901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p : ℕ, p.Prime ∧ 271 ^ 2 < p ∧ p < (271 + 1) ^ 2 :=
  ⟨73453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p : ℕ, p.Prime ∧ 272 ^ 2 < p ∧ p < (272 + 1) ^ 2 :=
  ⟨73999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p : ℕ, p.Prime ∧ 273 ^ 2 < p ∧ p < (273 + 1) ^ 2 :=
  ⟨74531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p : ℕ, p.Prime ∧ 274 ^ 2 < p ∧ p < (274 + 1) ^ 2 :=
  ⟨75079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p : ℕ, p.Prime ∧ 275 ^ 2 < p ∧ p < (275 + 1) ^ 2 :=
  ⟨75629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p : ℕ, p.Prime ∧ 276 ^ 2 < p ∧ p < (276 + 1) ^ 2 :=
  ⟨76207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p : ℕ, p.Prime ∧ 277 ^ 2 < p ∧ p < (277 + 1) ^ 2 :=
  ⟨76733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p : ℕ, p.Prime ∧ 278 ^ 2 < p ∧ p < (278 + 1) ^ 2 :=
  ⟨77291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p : ℕ, p.Prime ∧ 279 ^ 2 < p ∧ p < (279 + 1) ^ 2 :=
  ⟨77849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p : ℕ, p.Prime ∧ 280 ^ 2 < p ∧ p < (280 + 1) ^ 2 :=
  ⟨78401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p : ℕ, p.Prime ∧ 281 ^ 2 < p ∧ p < (281 + 1) ^ 2 :=
  ⟨78977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p : ℕ, p.Prime ∧ 282 ^ 2 < p ∧ p < (282 + 1) ^ 2 :=
  ⟨79531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p : ℕ, p.Prime ∧ 283 ^ 2 < p ∧ p < (283 + 1) ^ 2 :=
  ⟨80107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p : ℕ, p.Prime ∧ 284 ^ 2 < p ∧ p < (284 + 1) ^ 2 :=
  ⟨80657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p : ℕ, p.Prime ∧ 285 ^ 2 < p ∧ p < (285 + 1) ^ 2 :=
  ⟨81233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p : ℕ, p.Prime ∧ 286 ^ 2 < p ∧ p < (286 + 1) ^ 2 :=
  ⟨81799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p : ℕ, p.Prime ∧ 287 ^ 2 < p ∧ p < (287 + 1) ^ 2 :=
  ⟨82373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p : ℕ, p.Prime ∧ 288 ^ 2 < p ∧ p < (288 + 1) ^ 2 :=
  ⟨82963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p : ℕ, p.Prime ∧ 289 ^ 2 < p ∧ p < (289 + 1) ^ 2 :=
  ⟨83537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p : ℕ, p.Prime ∧ 290 ^ 2 < p ∧ p < (290 + 1) ^ 2 :=
  ⟨84121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p : ℕ, p.Prime ∧ 291 ^ 2 < p ∧ p < (291 + 1) ^ 2 :=
  ⟨84691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p : ℕ, p.Prime ∧ 292 ^ 2 < p ∧ p < (292 + 1) ^ 2 :=
  ⟨85297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p : ℕ, p.Prime ∧ 293 ^ 2 < p ∧ p < (293 + 1) ^ 2 :=
  ⟨85853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p : ℕ, p.Prime ∧ 294 ^ 2 < p ∧ p < (294 + 1) ^ 2 :=
  ⟨86441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p : ℕ, p.Prime ∧ 295 ^ 2 < p ∧ p < (295 + 1) ^ 2 :=
  ⟨87037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p : ℕ, p.Prime ∧ 296 ^ 2 < p ∧ p < (296 + 1) ^ 2 :=
  ⟨87623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p : ℕ, p.Prime ∧ 297 ^ 2 < p ∧ p < (297 + 1) ^ 2 :=
  ⟨88211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p : ℕ, p.Prime ∧ 298 ^ 2 < p ∧ p < (298 + 1) ^ 2 :=
  ⟨88807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p : ℕ, p.Prime ∧ 299 ^ 2 < p ∧ p < (299 + 1) ^ 2 :=
  ⟨89413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p : ℕ, p.Prime ∧ 300 ^ 2 < p ∧ p < (300 + 1) ^ 2 :=
  ⟨90001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ p : ℕ, p.Prime ∧ 301 ^ 2 < p ∧ p < (301 + 1) ^ 2 :=
  ⟨90617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, p.Prime ∧ 302 ^ 2 < p ∧ p < (302 + 1) ^ 2 :=
  ⟨91229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, p.Prime ∧ 303 ^ 2 < p ∧ p < (303 + 1) ^ 2 :=
  ⟨91811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, p.Prime ∧ 304 ^ 2 < p ∧ p < (304 + 1) ^ 2 :=
  ⟨92419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, p.Prime ∧ 305 ^ 2 < p ∧ p < (305 + 1) ^ 2 :=
  ⟨93047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, p.Prime ∧ 306 ^ 2 < p ∧ p < (306 + 1) ^ 2 :=
  ⟨93637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, p.Prime ∧ 307 ^ 2 < p ∧ p < (307 + 1) ^ 2 :=
  ⟨94253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, p.Prime ∧ 308 ^ 2 < p ∧ p < (308 + 1) ^ 2 :=
  ⟨94873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, p.Prime ∧ 309 ^ 2 < p ∧ p < (309 + 1) ^ 2 :=
  ⟨95483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, p.Prime ∧ 310 ^ 2 < p ∧ p < (310 + 1) ^ 2 :=
  ⟨96137, by norm_num, by norm_num, by norm_num⟩

private theorem block_161_185 (N : ℕ) (hlo : 161 ≤ N) (hhi : N ≤ 185) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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
private theorem block_186_210 (N : ℕ) (hlo : 186 ≤ N) (hhi : N ≤ 210) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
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
private theorem block_211_235 (N : ℕ) (hlo : 211 ≤ N) (hhi : N ≤ 235) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
private theorem block_236_260 (N : ℕ) (hlo : 236 ≤ N) (hhi : N ≤ 260) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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
private theorem block_261_285 (N : ℕ) (hlo : 261 ≤ N) (hhi : N ≤ 285) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
private theorem block_286_310 (N : ℕ) (hlo : 286 ≤ N) (hhi : N ≤ 310) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem of_range (N : ℕ) (hlo : 161 ≤ N) (hN : N ≤ 310) (h0 : N < 10 ^ 12) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 186 with h186 | h186
  · exact block_161_185 N hlo (Nat.lt_succ_iff.mp h186) h0
  rcases Nat.lt_or_ge N 211 with h211 | h211
  · exact block_186_210 N h186 (Nat.lt_succ_iff.mp h211) h0
  rcases Nat.lt_or_ge N 236 with h236 | h236
  · exact block_211_235 N h211 (Nat.lt_succ_iff.mp h236) h0
  rcases Nat.lt_or_ge N 261 with h261 | h261
  · exact block_236_260 N h236 (Nat.lt_succ_iff.mp h261) h0
  rcases Nat.lt_or_ge N 286 with h286 | h286
  · exact block_261_285 N h261 (Nat.lt_succ_iff.mp h286) h0
  exact block_286_310 N h286 hN h0

def H1 : Prop := ∀ N : ℕ, 160 < N → N ≤ 310 → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop := ∀ N : ℕ, 310 < N → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem H1_holds : H1 := by
  intro N hlo hhi h0
  have hl : 161 ≤ N := by omega
  exact of_range N hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a053001_R3_H1_R1.H2 := by
  intro h1 h2 N hlo a0
  by_cases hle : N ≤ 310
  · exact h1 N hlo hle a0
  · exact h2 N (by omega) a0

end OMA.R_oeis_a053001_R3_H1_R1_H2_R1
