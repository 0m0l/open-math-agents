import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1
import Mathlib

/-
  Every k with 162 ≤ k ≤ 311 satisfies oeis-a071636.R1.H2.R1.H3.R1.H2.
  The leftover is every k > 311.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1

private theorem exists_162 : ∃ a ≤ 162, (24 * a + 17).Prime ∧ (24 * (162 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ a ≤ 163, (24 * a + 17).Prime ∧ (24 * (163 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ a ≤ 164, (24 * a + 17).Prime ∧ (24 * (164 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ a ≤ 165, (24 * a + 17).Prime ∧ (24 * (165 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ a ≤ 166, (24 * a + 17).Prime ∧ (24 * (166 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ a ≤ 167, (24 * a + 17).Prime ∧ (24 * (167 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ a ≤ 168, (24 * a + 17).Prime ∧ (24 * (168 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ a ≤ 169, (24 * a + 17).Prime ∧ (24 * (169 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ a ≤ 170, (24 * a + 17).Prime ∧ (24 * (170 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ a ≤ 171, (24 * a + 17).Prime ∧ (24 * (171 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ a ≤ 172, (24 * a + 17).Prime ∧ (24 * (172 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ a ≤ 173, (24 * a + 17).Prime ∧ (24 * (173 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ a ≤ 174, (24 * a + 17).Prime ∧ (24 * (174 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ a ≤ 175, (24 * a + 17).Prime ∧ (24 * (175 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ a ≤ 176, (24 * a + 17).Prime ∧ (24 * (176 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ a ≤ 177, (24 * a + 17).Prime ∧ (24 * (177 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ a ≤ 178, (24 * a + 17).Prime ∧ (24 * (178 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ a ≤ 179, (24 * a + 17).Prime ∧ (24 * (179 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ a ≤ 180, (24 * a + 17).Prime ∧ (24 * (180 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ a ≤ 181, (24 * a + 17).Prime ∧ (24 * (181 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ a ≤ 182, (24 * a + 17).Prime ∧ (24 * (182 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ a ≤ 183, (24 * a + 17).Prime ∧ (24 * (183 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ a ≤ 184, (24 * a + 17).Prime ∧ (24 * (184 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ a ≤ 185, (24 * a + 17).Prime ∧ (24 * (185 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ a ≤ 186, (24 * a + 17).Prime ∧ (24 * (186 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ a ≤ 187, (24 * a + 17).Prime ∧ (24 * (187 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ a ≤ 188, (24 * a + 17).Prime ∧ (24 * (188 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ a ≤ 189, (24 * a + 17).Prime ∧ (24 * (189 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ a ≤ 190, (24 * a + 17).Prime ∧ (24 * (190 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ a ≤ 191, (24 * a + 17).Prime ∧ (24 * (191 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ a ≤ 192, (24 * a + 17).Prime ∧ (24 * (192 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ a ≤ 193, (24 * a + 17).Prime ∧ (24 * (193 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ a ≤ 194, (24 * a + 17).Prime ∧ (24 * (194 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ a ≤ 195, (24 * a + 17).Prime ∧ (24 * (195 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ a ≤ 196, (24 * a + 17).Prime ∧ (24 * (196 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ a ≤ 197, (24 * a + 17).Prime ∧ (24 * (197 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ a ≤ 198, (24 * a + 17).Prime ∧ (24 * (198 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ a ≤ 199, (24 * a + 17).Prime ∧ (24 * (199 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ a ≤ 200, (24 * a + 17).Prime ∧ (24 * (200 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ a ≤ 201, (24 * a + 17).Prime ∧ (24 * (201 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ a ≤ 202, (24 * a + 17).Prime ∧ (24 * (202 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ a ≤ 203, (24 * a + 17).Prime ∧ (24 * (203 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ a ≤ 204, (24 * a + 17).Prime ∧ (24 * (204 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ a ≤ 205, (24 * a + 17).Prime ∧ (24 * (205 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ a ≤ 206, (24 * a + 17).Prime ∧ (24 * (206 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ a ≤ 207, (24 * a + 17).Prime ∧ (24 * (207 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ a ≤ 208, (24 * a + 17).Prime ∧ (24 * (208 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ a ≤ 209, (24 * a + 17).Prime ∧ (24 * (209 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ a ≤ 210, (24 * a + 17).Prime ∧ (24 * (210 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ a ≤ 211, (24 * a + 17).Prime ∧ (24 * (211 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ a ≤ 212, (24 * a + 17).Prime ∧ (24 * (212 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ a ≤ 213, (24 * a + 17).Prime ∧ (24 * (213 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ a ≤ 214, (24 * a + 17).Prime ∧ (24 * (214 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ a ≤ 215, (24 * a + 17).Prime ∧ (24 * (215 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ a ≤ 216, (24 * a + 17).Prime ∧ (24 * (216 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ a ≤ 217, (24 * a + 17).Prime ∧ (24 * (217 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ a ≤ 218, (24 * a + 17).Prime ∧ (24 * (218 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ a ≤ 219, (24 * a + 17).Prime ∧ (24 * (219 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ a ≤ 220, (24 * a + 17).Prime ∧ (24 * (220 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ a ≤ 221, (24 * a + 17).Prime ∧ (24 * (221 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ a ≤ 222, (24 * a + 17).Prime ∧ (24 * (222 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ a ≤ 223, (24 * a + 17).Prime ∧ (24 * (223 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ a ≤ 224, (24 * a + 17).Prime ∧ (24 * (224 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ a ≤ 225, (24 * a + 17).Prime ∧ (24 * (225 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ a ≤ 226, (24 * a + 17).Prime ∧ (24 * (226 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ a ≤ 227, (24 * a + 17).Prime ∧ (24 * (227 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ a ≤ 228, (24 * a + 17).Prime ∧ (24 * (228 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ a ≤ 229, (24 * a + 17).Prime ∧ (24 * (229 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ a ≤ 230, (24 * a + 17).Prime ∧ (24 * (230 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ a ≤ 231, (24 * a + 17).Prime ∧ (24 * (231 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ a ≤ 232, (24 * a + 17).Prime ∧ (24 * (232 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ a ≤ 233, (24 * a + 17).Prime ∧ (24 * (233 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ a ≤ 234, (24 * a + 17).Prime ∧ (24 * (234 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ a ≤ 235, (24 * a + 17).Prime ∧ (24 * (235 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ a ≤ 236, (24 * a + 17).Prime ∧ (24 * (236 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ a ≤ 237, (24 * a + 17).Prime ∧ (24 * (237 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ a ≤ 238, (24 * a + 17).Prime ∧ (24 * (238 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ a ≤ 239, (24 * a + 17).Prime ∧ (24 * (239 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ a ≤ 240, (24 * a + 17).Prime ∧ (24 * (240 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ a ≤ 241, (24 * a + 17).Prime ∧ (24 * (241 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ a ≤ 242, (24 * a + 17).Prime ∧ (24 * (242 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ a ≤ 243, (24 * a + 17).Prime ∧ (24 * (243 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ a ≤ 244, (24 * a + 17).Prime ∧ (24 * (244 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ a ≤ 245, (24 * a + 17).Prime ∧ (24 * (245 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ a ≤ 246, (24 * a + 17).Prime ∧ (24 * (246 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ a ≤ 247, (24 * a + 17).Prime ∧ (24 * (247 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ a ≤ 248, (24 * a + 17).Prime ∧ (24 * (248 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ a ≤ 249, (24 * a + 17).Prime ∧ (24 * (249 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ a ≤ 250, (24 * a + 17).Prime ∧ (24 * (250 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ a ≤ 251, (24 * a + 17).Prime ∧ (24 * (251 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ a ≤ 252, (24 * a + 17).Prime ∧ (24 * (252 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ a ≤ 253, (24 * a + 17).Prime ∧ (24 * (253 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ a ≤ 254, (24 * a + 17).Prime ∧ (24 * (254 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ a ≤ 255, (24 * a + 17).Prime ∧ (24 * (255 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ a ≤ 256, (24 * a + 17).Prime ∧ (24 * (256 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ a ≤ 257, (24 * a + 17).Prime ∧ (24 * (257 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ a ≤ 258, (24 * a + 17).Prime ∧ (24 * (258 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ a ≤ 259, (24 * a + 17).Prime ∧ (24 * (259 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ a ≤ 260, (24 * a + 17).Prime ∧ (24 * (260 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ a ≤ 261, (24 * a + 17).Prime ∧ (24 * (261 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ a ≤ 262, (24 * a + 17).Prime ∧ (24 * (262 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ a ≤ 263, (24 * a + 17).Prime ∧ (24 * (263 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ a ≤ 264, (24 * a + 17).Prime ∧ (24 * (264 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ a ≤ 265, (24 * a + 17).Prime ∧ (24 * (265 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ a ≤ 266, (24 * a + 17).Prime ∧ (24 * (266 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ a ≤ 267, (24 * a + 17).Prime ∧ (24 * (267 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ a ≤ 268, (24 * a + 17).Prime ∧ (24 * (268 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ a ≤ 269, (24 * a + 17).Prime ∧ (24 * (269 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ a ≤ 270, (24 * a + 17).Prime ∧ (24 * (270 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ a ≤ 271, (24 * a + 17).Prime ∧ (24 * (271 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ a ≤ 272, (24 * a + 17).Prime ∧ (24 * (272 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ a ≤ 273, (24 * a + 17).Prime ∧ (24 * (273 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ a ≤ 274, (24 * a + 17).Prime ∧ (24 * (274 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ a ≤ 275, (24 * a + 17).Prime ∧ (24 * (275 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ a ≤ 276, (24 * a + 17).Prime ∧ (24 * (276 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ a ≤ 277, (24 * a + 17).Prime ∧ (24 * (277 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ a ≤ 278, (24 * a + 17).Prime ∧ (24 * (278 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ a ≤ 279, (24 * a + 17).Prime ∧ (24 * (279 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ a ≤ 280, (24 * a + 17).Prime ∧ (24 * (280 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ a ≤ 281, (24 * a + 17).Prime ∧ (24 * (281 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ a ≤ 282, (24 * a + 17).Prime ∧ (24 * (282 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ a ≤ 283, (24 * a + 17).Prime ∧ (24 * (283 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ a ≤ 284, (24 * a + 17).Prime ∧ (24 * (284 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ a ≤ 285, (24 * a + 17).Prime ∧ (24 * (285 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ a ≤ 286, (24 * a + 17).Prime ∧ (24 * (286 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ a ≤ 287, (24 * a + 17).Prime ∧ (24 * (287 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ a ≤ 288, (24 * a + 17).Prime ∧ (24 * (288 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ a ≤ 289, (24 * a + 17).Prime ∧ (24 * (289 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ a ≤ 290, (24 * a + 17).Prime ∧ (24 * (290 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ a ≤ 291, (24 * a + 17).Prime ∧ (24 * (291 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ a ≤ 292, (24 * a + 17).Prime ∧ (24 * (292 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ a ≤ 293, (24 * a + 17).Prime ∧ (24 * (293 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ a ≤ 294, (24 * a + 17).Prime ∧ (24 * (294 - a) + 5).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ a ≤ 295, (24 * a + 17).Prime ∧ (24 * (295 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ a ≤ 296, (24 * a + 17).Prime ∧ (24 * (296 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ a ≤ 297, (24 * a + 17).Prime ∧ (24 * (297 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ a ≤ 298, (24 * a + 17).Prime ∧ (24 * (298 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ a ≤ 299, (24 * a + 17).Prime ∧ (24 * (299 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ a ≤ 300, (24 * a + 17).Prime ∧ (24 * (300 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ a ≤ 301, (24 * a + 17).Prime ∧ (24 * (301 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ a ≤ 302, (24 * a + 17).Prime ∧ (24 * (302 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ a ≤ 303, (24 * a + 17).Prime ∧ (24 * (303 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ a ≤ 304, (24 * a + 17).Prime ∧ (24 * (304 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ a ≤ 305, (24 * a + 17).Prime ∧ (24 * (305 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ a ≤ 306, (24 * a + 17).Prime ∧ (24 * (306 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ a ≤ 307, (24 * a + 17).Prime ∧ (24 * (307 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ a ≤ 308, (24 * a + 17).Prime ∧ (24 * (308 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ a ≤ 309, (24 * a + 17).Prime ∧ (24 * (309 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ a ≤ 310, (24 * a + 17).Prime ∧ (24 * (310 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ a ≤ 311, (24 * a + 17).Prime ∧ (24 * (311 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_162_181 (k : ℕ) (hlo : 162 ≤ k) (hhi : k ≤ 181) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem exists_block_182_201 (k : ℕ) (hlo : 182 ≤ k) (hhi : k ≤ 201) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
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
private theorem exists_block_202_221 (k : ℕ) (hlo : 202 ≤ k) (hhi : k ≤ 221) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_221
private theorem exists_block_222_241 (k : ℕ) (hlo : 222 ≤ k) (hhi : k ≤ 241) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_241
private theorem exists_block_242_261 (k : ℕ) (hlo : 242 ≤ k) (hhi : k ≤ 261) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_261
private theorem exists_block_262_281 (k : ℕ) (hlo : 262 ≤ k) (hhi : k ≤ 281) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem exists_block_282_301 (k : ℕ) (hlo : 282 ≤ k) (hhi : k ≤ 301) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_301
private theorem exists_block_302_311 (k : ℕ) (hlo : 302 ≤ k) (hhi : k ≤ 311) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 161 < k) (hN : k ≤ 311) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 182 with h182 | h182
  · exact exists_block_162_181 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h182)
  rcases Nat.lt_or_ge k 202 with h202 | h202
  · exact exists_block_182_201 k h182 (Nat.lt_succ_iff.mp h202)
  rcases Nat.lt_or_ge k 222 with h222 | h222
  · exact exists_block_202_221 k h202 (Nat.lt_succ_iff.mp h222)
  rcases Nat.lt_or_ge k 242 with h242 | h242
  · exact exists_block_222_241 k h222 (Nat.lt_succ_iff.mp h242)
  rcases Nat.lt_or_ge k 262 with h262 | h262
  · exact exists_block_242_261 k h242 (Nat.lt_succ_iff.mp h262)
  rcases Nat.lt_or_ge k 282 with h282 | h282
  · exact exists_block_262_281 k h262 (Nat.lt_succ_iff.mp h282)
  rcases Nat.lt_or_ge k 302 with h302 | h302
  · exact exists_block_282_301 k h282 (Nat.lt_succ_iff.mp h302)
  exact exists_block_302_311 k h302 hN

def H1 : Prop :=
  ∀ k : ℕ, 161 < k → k ≤ 311 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 311 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hk hK
  exact exists_of_range k hk hK

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 311 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1
