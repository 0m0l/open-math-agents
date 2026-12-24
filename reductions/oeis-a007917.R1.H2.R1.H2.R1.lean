import OMAReductions.R_oeis_a007917_R1_H2_R1
import Mathlib

/-
  Every m with 151 < m ≤ 301 has a prime r in (m^2, m(m+1)), by explicit prime witnesses.
  The leftover is every m > 301.
-/

namespace OMA.R_oeis_a007917_R1_H2_R1_H2_R1

private theorem exists_152 : ∃ r ∈ Finset.Ioo (152 ^ 2) (152 * (152 + 1)), r.Prime :=
  by exact ⟨23117, by simp, by norm_num⟩
private theorem exists_153 : ∃ r ∈ Finset.Ioo (153 ^ 2) (153 * (153 + 1)), r.Prime :=
  by exact ⟨23417, by simp, by norm_num⟩
private theorem exists_154 : ∃ r ∈ Finset.Ioo (154 ^ 2) (154 * (154 + 1)), r.Prime :=
  by exact ⟨23719, by simp, by norm_num⟩
private theorem exists_155 : ∃ r ∈ Finset.Ioo (155 ^ 2) (155 * (155 + 1)), r.Prime :=
  by exact ⟨24029, by simp, by norm_num⟩
private theorem exists_156 : ∃ r ∈ Finset.Ioo (156 ^ 2) (156 * (156 + 1)), r.Prime :=
  by exact ⟨24337, by simp, by norm_num⟩
private theorem exists_157 : ∃ r ∈ Finset.Ioo (157 ^ 2) (157 * (157 + 1)), r.Prime :=
  by exact ⟨24659, by simp, by norm_num⟩
private theorem exists_158 : ∃ r ∈ Finset.Ioo (158 ^ 2) (158 * (158 + 1)), r.Prime :=
  by exact ⟨24967, by simp, by norm_num⟩
private theorem exists_159 : ∃ r ∈ Finset.Ioo (159 ^ 2) (159 * (159 + 1)), r.Prime :=
  by exact ⟨25301, by simp, by norm_num⟩
private theorem exists_160 : ∃ r ∈ Finset.Ioo (160 ^ 2) (160 * (160 + 1)), r.Prime :=
  by exact ⟨25601, by simp, by norm_num⟩
private theorem exists_161 : ∃ r ∈ Finset.Ioo (161 ^ 2) (161 * (161 + 1)), r.Prime :=
  by exact ⟨25931, by simp, by norm_num⟩
private theorem exists_162 : ∃ r ∈ Finset.Ioo (162 ^ 2) (162 * (162 + 1)), r.Prime :=
  by exact ⟨26249, by simp, by norm_num⟩
private theorem exists_163 : ∃ r ∈ Finset.Ioo (163 ^ 2) (163 * (163 + 1)), r.Prime :=
  by exact ⟨26573, by simp, by norm_num⟩
private theorem exists_164 : ∃ r ∈ Finset.Ioo (164 ^ 2) (164 * (164 + 1)), r.Prime :=
  by exact ⟨26903, by simp, by norm_num⟩
private theorem exists_165 : ∃ r ∈ Finset.Ioo (165 ^ 2) (165 * (165 + 1)), r.Prime :=
  by exact ⟨27239, by simp, by norm_num⟩
private theorem exists_166 : ∃ r ∈ Finset.Ioo (166 ^ 2) (166 * (166 + 1)), r.Prime :=
  by exact ⟨27581, by simp, by norm_num⟩
private theorem exists_167 : ∃ r ∈ Finset.Ioo (167 ^ 2) (167 * (167 + 1)), r.Prime :=
  by exact ⟨27893, by simp, by norm_num⟩
private theorem exists_168 : ∃ r ∈ Finset.Ioo (168 ^ 2) (168 * (168 + 1)), r.Prime :=
  by exact ⟨28229, by simp, by norm_num⟩
private theorem exists_169 : ∃ r ∈ Finset.Ioo (169 ^ 2) (169 * (169 + 1)), r.Prime :=
  by exact ⟨28571, by simp, by norm_num⟩
private theorem exists_170 : ∃ r ∈ Finset.Ioo (170 ^ 2) (170 * (170 + 1)), r.Prime :=
  by exact ⟨28901, by simp, by norm_num⟩
private theorem exists_171 : ∃ r ∈ Finset.Ioo (171 ^ 2) (171 * (171 + 1)), r.Prime :=
  by exact ⟨29243, by simp, by norm_num⟩
private theorem exists_172 : ∃ r ∈ Finset.Ioo (172 ^ 2) (172 * (172 + 1)), r.Prime :=
  by exact ⟨29587, by simp, by norm_num⟩
private theorem exists_173 : ∃ r ∈ Finset.Ioo (173 ^ 2) (173 * (173 + 1)), r.Prime :=
  by exact ⟨29947, by simp, by norm_num⟩
private theorem exists_174 : ∃ r ∈ Finset.Ioo (174 ^ 2) (174 * (174 + 1)), r.Prime :=
  by exact ⟨30293, by simp, by norm_num⟩
private theorem exists_175 : ∃ r ∈ Finset.Ioo (175 ^ 2) (175 * (175 + 1)), r.Prime :=
  by exact ⟨30631, by simp, by norm_num⟩
private theorem exists_176 : ∃ r ∈ Finset.Ioo (176 ^ 2) (176 * (176 + 1)), r.Prime :=
  by exact ⟨30977, by simp, by norm_num⟩
private theorem exists_177 : ∃ r ∈ Finset.Ioo (177 ^ 2) (177 * (177 + 1)), r.Prime :=
  by exact ⟨31333, by simp, by norm_num⟩
private theorem exists_178 : ∃ r ∈ Finset.Ioo (178 ^ 2) (178 * (178 + 1)), r.Prime :=
  by exact ⟨31687, by simp, by norm_num⟩
private theorem exists_179 : ∃ r ∈ Finset.Ioo (179 ^ 2) (179 * (179 + 1)), r.Prime :=
  by exact ⟨32051, by simp, by norm_num⟩
private theorem exists_180 : ∃ r ∈ Finset.Ioo (180 ^ 2) (180 * (180 + 1)), r.Prime :=
  by exact ⟨32401, by simp, by norm_num⟩
private theorem exists_181 : ∃ r ∈ Finset.Ioo (181 ^ 2) (181 * (181 + 1)), r.Prime :=
  by exact ⟨32771, by simp, by norm_num⟩
private theorem exists_182 : ∃ r ∈ Finset.Ioo (182 ^ 2) (182 * (182 + 1)), r.Prime :=
  by exact ⟨33149, by simp, by norm_num⟩
private theorem exists_183 : ∃ r ∈ Finset.Ioo (183 ^ 2) (183 * (183 + 1)), r.Prime :=
  by exact ⟨33493, by simp, by norm_num⟩
private theorem exists_184 : ∃ r ∈ Finset.Ioo (184 ^ 2) (184 * (184 + 1)), r.Prime :=
  by exact ⟨33857, by simp, by norm_num⟩
private theorem exists_185 : ∃ r ∈ Finset.Ioo (185 ^ 2) (185 * (185 + 1)), r.Prime :=
  by exact ⟨34231, by simp, by norm_num⟩
private theorem exists_186 : ∃ r ∈ Finset.Ioo (186 ^ 2) (186 * (186 + 1)), r.Prime :=
  by exact ⟨34603, by simp, by norm_num⟩
private theorem exists_187 : ∃ r ∈ Finset.Ioo (187 ^ 2) (187 * (187 + 1)), r.Prime :=
  by exact ⟨34981, by simp, by norm_num⟩
private theorem exists_188 : ∃ r ∈ Finset.Ioo (188 ^ 2) (188 * (188 + 1)), r.Prime :=
  by exact ⟨35353, by simp, by norm_num⟩
private theorem exists_189 : ∃ r ∈ Finset.Ioo (189 ^ 2) (189 * (189 + 1)), r.Prime :=
  by exact ⟨35729, by simp, by norm_num⟩
private theorem exists_190 : ∃ r ∈ Finset.Ioo (190 ^ 2) (190 * (190 + 1)), r.Prime :=
  by exact ⟨36107, by simp, by norm_num⟩
private theorem exists_191 : ∃ r ∈ Finset.Ioo (191 ^ 2) (191 * (191 + 1)), r.Prime :=
  by exact ⟨36493, by simp, by norm_num⟩
private theorem exists_192 : ∃ r ∈ Finset.Ioo (192 ^ 2) (192 * (192 + 1)), r.Prime :=
  by exact ⟨36871, by simp, by norm_num⟩
private theorem exists_193 : ∃ r ∈ Finset.Ioo (193 ^ 2) (193 * (193 + 1)), r.Prime :=
  by exact ⟨37253, by simp, by norm_num⟩
private theorem exists_194 : ∃ r ∈ Finset.Ioo (194 ^ 2) (194 * (194 + 1)), r.Prime :=
  by exact ⟨37643, by simp, by norm_num⟩
private theorem exists_195 : ∃ r ∈ Finset.Ioo (195 ^ 2) (195 * (195 + 1)), r.Prime :=
  by exact ⟨38039, by simp, by norm_num⟩
private theorem exists_196 : ∃ r ∈ Finset.Ioo (196 ^ 2) (196 * (196 + 1)), r.Prime :=
  by exact ⟨38431, by simp, by norm_num⟩
private theorem exists_197 : ∃ r ∈ Finset.Ioo (197 ^ 2) (197 * (197 + 1)), r.Prime :=
  by exact ⟨38821, by simp, by norm_num⟩
private theorem exists_198 : ∃ r ∈ Finset.Ioo (198 ^ 2) (198 * (198 + 1)), r.Prime :=
  by exact ⟨39209, by simp, by norm_num⟩
private theorem exists_199 : ∃ r ∈ Finset.Ioo (199 ^ 2) (199 * (199 + 1)), r.Prime :=
  by exact ⟨39607, by simp, by norm_num⟩
private theorem exists_200 : ∃ r ∈ Finset.Ioo (200 ^ 2) (200 * (200 + 1)), r.Prime :=
  by exact ⟨40009, by simp, by norm_num⟩
private theorem exists_201 : ∃ r ∈ Finset.Ioo (201 ^ 2) (201 * (201 + 1)), r.Prime :=
  by exact ⟨40423, by simp, by norm_num⟩
private theorem exists_202 : ∃ r ∈ Finset.Ioo (202 ^ 2) (202 * (202 + 1)), r.Prime :=
  by exact ⟨40813, by simp, by norm_num⟩
private theorem exists_203 : ∃ r ∈ Finset.Ioo (203 ^ 2) (203 * (203 + 1)), r.Prime :=
  by exact ⟨41213, by simp, by norm_num⟩
private theorem exists_204 : ∃ r ∈ Finset.Ioo (204 ^ 2) (204 * (204 + 1)), r.Prime :=
  by exact ⟨41617, by simp, by norm_num⟩
private theorem exists_205 : ∃ r ∈ Finset.Ioo (205 ^ 2) (205 * (205 + 1)), r.Prime :=
  by exact ⟨42043, by simp, by norm_num⟩
private theorem exists_206 : ∃ r ∈ Finset.Ioo (206 ^ 2) (206 * (206 + 1)), r.Prime :=
  by exact ⟨42437, by simp, by norm_num⟩
private theorem exists_207 : ∃ r ∈ Finset.Ioo (207 ^ 2) (207 * (207 + 1)), r.Prime :=
  by exact ⟨42853, by simp, by norm_num⟩
private theorem exists_208 : ∃ r ∈ Finset.Ioo (208 ^ 2) (208 * (208 + 1)), r.Prime :=
  by exact ⟨43271, by simp, by norm_num⟩
private theorem exists_209 : ∃ r ∈ Finset.Ioo (209 ^ 2) (209 * (209 + 1)), r.Prime :=
  by exact ⟨43691, by simp, by norm_num⟩
private theorem exists_210 : ∃ r ∈ Finset.Ioo (210 ^ 2) (210 * (210 + 1)), r.Prime :=
  by exact ⟨44101, by simp, by norm_num⟩
private theorem exists_211 : ∃ r ∈ Finset.Ioo (211 ^ 2) (211 * (211 + 1)), r.Prime :=
  by exact ⟨44531, by simp, by norm_num⟩
private theorem exists_212 : ∃ r ∈ Finset.Ioo (212 ^ 2) (212 * (212 + 1)), r.Prime :=
  by exact ⟨44953, by simp, by norm_num⟩
private theorem exists_213 : ∃ r ∈ Finset.Ioo (213 ^ 2) (213 * (213 + 1)), r.Prime :=
  by exact ⟨45377, by simp, by norm_num⟩
private theorem exists_214 : ∃ r ∈ Finset.Ioo (214 ^ 2) (214 * (214 + 1)), r.Prime :=
  by exact ⟨45817, by simp, by norm_num⟩
private theorem exists_215 : ∃ r ∈ Finset.Ioo (215 ^ 2) (215 * (215 + 1)), r.Prime :=
  by exact ⟨46229, by simp, by norm_num⟩
private theorem exists_216 : ∃ r ∈ Finset.Ioo (216 ^ 2) (216 * (216 + 1)), r.Prime :=
  by exact ⟨46663, by simp, by norm_num⟩
private theorem exists_217 : ∃ r ∈ Finset.Ioo (217 ^ 2) (217 * (217 + 1)), r.Prime :=
  by exact ⟨47093, by simp, by norm_num⟩
private theorem exists_218 : ∃ r ∈ Finset.Ioo (218 ^ 2) (218 * (218 + 1)), r.Prime :=
  by exact ⟨47527, by simp, by norm_num⟩
private theorem exists_219 : ∃ r ∈ Finset.Ioo (219 ^ 2) (219 * (219 + 1)), r.Prime :=
  by exact ⟨47963, by simp, by norm_num⟩
private theorem exists_220 : ∃ r ∈ Finset.Ioo (220 ^ 2) (220 * (220 + 1)), r.Prime :=
  by exact ⟨48407, by simp, by norm_num⟩
private theorem exists_221 : ∃ r ∈ Finset.Ioo (221 ^ 2) (221 * (221 + 1)), r.Prime :=
  by exact ⟨48847, by simp, by norm_num⟩
private theorem exists_222 : ∃ r ∈ Finset.Ioo (222 ^ 2) (222 * (222 + 1)), r.Prime :=
  by exact ⟨49297, by simp, by norm_num⟩
private theorem exists_223 : ∃ r ∈ Finset.Ioo (223 ^ 2) (223 * (223 + 1)), r.Prime :=
  by exact ⟨49739, by simp, by norm_num⟩
private theorem exists_224 : ∃ r ∈ Finset.Ioo (224 ^ 2) (224 * (224 + 1)), r.Prime :=
  by exact ⟨50177, by simp, by norm_num⟩
private theorem exists_225 : ∃ r ∈ Finset.Ioo (225 ^ 2) (225 * (225 + 1)), r.Prime :=
  by exact ⟨50627, by simp, by norm_num⟩
private theorem exists_226 : ∃ r ∈ Finset.Ioo (226 ^ 2) (226 * (226 + 1)), r.Prime :=
  by exact ⟨51109, by simp, by norm_num⟩
private theorem exists_227 : ∃ r ∈ Finset.Ioo (227 ^ 2) (227 * (227 + 1)), r.Prime :=
  by exact ⟨51539, by simp, by norm_num⟩
private theorem exists_228 : ∃ r ∈ Finset.Ioo (228 ^ 2) (228 * (228 + 1)), r.Prime :=
  by exact ⟨51991, by simp, by norm_num⟩
private theorem exists_229 : ∃ r ∈ Finset.Ioo (229 ^ 2) (229 * (229 + 1)), r.Prime :=
  by exact ⟨52453, by simp, by norm_num⟩
private theorem exists_230 : ∃ r ∈ Finset.Ioo (230 ^ 2) (230 * (230 + 1)), r.Prime :=
  by exact ⟨52901, by simp, by norm_num⟩
private theorem exists_231 : ∃ r ∈ Finset.Ioo (231 ^ 2) (231 * (231 + 1)), r.Prime :=
  by exact ⟨53377, by simp, by norm_num⟩
private theorem exists_232 : ∃ r ∈ Finset.Ioo (232 ^ 2) (232 * (232 + 1)), r.Prime :=
  by exact ⟨53831, by simp, by norm_num⟩
private theorem exists_233 : ∃ r ∈ Finset.Ioo (233 ^ 2) (233 * (233 + 1)), r.Prime :=
  by exact ⟨54293, by simp, by norm_num⟩
private theorem exists_234 : ∃ r ∈ Finset.Ioo (234 ^ 2) (234 * (234 + 1)), r.Prime :=
  by exact ⟨54767, by simp, by norm_num⟩
private theorem exists_235 : ∃ r ∈ Finset.Ioo (235 ^ 2) (235 * (235 + 1)), r.Prime :=
  by exact ⟨55229, by simp, by norm_num⟩
private theorem exists_236 : ∃ r ∈ Finset.Ioo (236 ^ 2) (236 * (236 + 1)), r.Prime :=
  by exact ⟨55697, by simp, by norm_num⟩
private theorem exists_237 : ∃ r ∈ Finset.Ioo (237 ^ 2) (237 * (237 + 1)), r.Prime :=
  by exact ⟨56171, by simp, by norm_num⟩
private theorem exists_238 : ∃ r ∈ Finset.Ioo (238 ^ 2) (238 * (238 + 1)), r.Prime :=
  by exact ⟨56659, by simp, by norm_num⟩
private theorem exists_239 : ∃ r ∈ Finset.Ioo (239 ^ 2) (239 * (239 + 1)), r.Prime :=
  by exact ⟨57131, by simp, by norm_num⟩
private theorem exists_240 : ∃ r ∈ Finset.Ioo (240 ^ 2) (240 * (240 + 1)), r.Prime :=
  by exact ⟨57601, by simp, by norm_num⟩
private theorem exists_241 : ∃ r ∈ Finset.Ioo (241 ^ 2) (241 * (241 + 1)), r.Prime :=
  by exact ⟨58099, by simp, by norm_num⟩
private theorem exists_242 : ∃ r ∈ Finset.Ioo (242 ^ 2) (242 * (242 + 1)), r.Prime :=
  by exact ⟨58567, by simp, by norm_num⟩
private theorem exists_243 : ∃ r ∈ Finset.Ioo (243 ^ 2) (243 * (243 + 1)), r.Prime :=
  by exact ⟨59051, by simp, by norm_num⟩
private theorem exists_244 : ∃ r ∈ Finset.Ioo (244 ^ 2) (244 * (244 + 1)), r.Prime :=
  by exact ⟨59539, by simp, by norm_num⟩
private theorem exists_245 : ∃ r ∈ Finset.Ioo (245 ^ 2) (245 * (245 + 1)), r.Prime :=
  by exact ⟨60029, by simp, by norm_num⟩
private theorem exists_246 : ∃ r ∈ Finset.Ioo (246 ^ 2) (246 * (246 + 1)), r.Prime :=
  by exact ⟨60521, by simp, by norm_num⟩
private theorem exists_247 : ∃ r ∈ Finset.Ioo (247 ^ 2) (247 * (247 + 1)), r.Prime :=
  by exact ⟨61027, by simp, by norm_num⟩
private theorem exists_248 : ∃ r ∈ Finset.Ioo (248 ^ 2) (248 * (248 + 1)), r.Prime :=
  by exact ⟨61507, by simp, by norm_num⟩
private theorem exists_249 : ∃ r ∈ Finset.Ioo (249 ^ 2) (249 * (249 + 1)), r.Prime :=
  by exact ⟨62003, by simp, by norm_num⟩
private theorem exists_250 : ∃ r ∈ Finset.Ioo (250 ^ 2) (250 * (250 + 1)), r.Prime :=
  by exact ⟨62501, by simp, by norm_num⟩
private theorem exists_251 : ∃ r ∈ Finset.Ioo (251 ^ 2) (251 * (251 + 1)), r.Prime :=
  by exact ⟨63029, by simp, by norm_num⟩
private theorem exists_252 : ∃ r ∈ Finset.Ioo (252 ^ 2) (252 * (252 + 1)), r.Prime :=
  by exact ⟨63521, by simp, by norm_num⟩
private theorem exists_253 : ∃ r ∈ Finset.Ioo (253 ^ 2) (253 * (253 + 1)), r.Prime :=
  by exact ⟨64013, by simp, by norm_num⟩
private theorem exists_254 : ∃ r ∈ Finset.Ioo (254 ^ 2) (254 * (254 + 1)), r.Prime :=
  by exact ⟨64553, by simp, by norm_num⟩
private theorem exists_255 : ∃ r ∈ Finset.Ioo (255 ^ 2) (255 * (255 + 1)), r.Prime :=
  by exact ⟨65027, by simp, by norm_num⟩
private theorem exists_256 : ∃ r ∈ Finset.Ioo (256 ^ 2) (256 * (256 + 1)), r.Prime :=
  by exact ⟨65537, by simp, by norm_num⟩
private theorem exists_257 : ∃ r ∈ Finset.Ioo (257 ^ 2) (257 * (257 + 1)), r.Prime :=
  by exact ⟨66067, by simp, by norm_num⟩
private theorem exists_258 : ∃ r ∈ Finset.Ioo (258 ^ 2) (258 * (258 + 1)), r.Prime :=
  by exact ⟨66569, by simp, by norm_num⟩
private theorem exists_259 : ∃ r ∈ Finset.Ioo (259 ^ 2) (259 * (259 + 1)), r.Prime :=
  by exact ⟨67103, by simp, by norm_num⟩
private theorem exists_260 : ∃ r ∈ Finset.Ioo (260 ^ 2) (260 * (260 + 1)), r.Prime :=
  by exact ⟨67601, by simp, by norm_num⟩
private theorem exists_261 : ∃ r ∈ Finset.Ioo (261 ^ 2) (261 * (261 + 1)), r.Prime :=
  by exact ⟨68141, by simp, by norm_num⟩
private theorem exists_262 : ∃ r ∈ Finset.Ioo (262 ^ 2) (262 * (262 + 1)), r.Prime :=
  by exact ⟨68659, by simp, by norm_num⟩
private theorem exists_263 : ∃ r ∈ Finset.Ioo (263 ^ 2) (263 * (263 + 1)), r.Prime :=
  by exact ⟨69191, by simp, by norm_num⟩
private theorem exists_264 : ∃ r ∈ Finset.Ioo (264 ^ 2) (264 * (264 + 1)), r.Prime :=
  by exact ⟨69697, by simp, by norm_num⟩
private theorem exists_265 : ∃ r ∈ Finset.Ioo (265 ^ 2) (265 * (265 + 1)), r.Prime :=
  by exact ⟨70229, by simp, by norm_num⟩
private theorem exists_266 : ∃ r ∈ Finset.Ioo (266 ^ 2) (266 * (266 + 1)), r.Prime :=
  by exact ⟨70769, by simp, by norm_num⟩
private theorem exists_267 : ∃ r ∈ Finset.Ioo (267 ^ 2) (267 * (267 + 1)), r.Prime :=
  by exact ⟨71293, by simp, by norm_num⟩
private theorem exists_268 : ∃ r ∈ Finset.Ioo (268 ^ 2) (268 * (268 + 1)), r.Prime :=
  by exact ⟨71837, by simp, by norm_num⟩
private theorem exists_269 : ∃ r ∈ Finset.Ioo (269 ^ 2) (269 * (269 + 1)), r.Prime :=
  by exact ⟨72367, by simp, by norm_num⟩
private theorem exists_270 : ∃ r ∈ Finset.Ioo (270 ^ 2) (270 * (270 + 1)), r.Prime :=
  by exact ⟨72901, by simp, by norm_num⟩
private theorem exists_271 : ∃ r ∈ Finset.Ioo (271 ^ 2) (271 * (271 + 1)), r.Prime :=
  by exact ⟨73453, by simp, by norm_num⟩
private theorem exists_272 : ∃ r ∈ Finset.Ioo (272 ^ 2) (272 * (272 + 1)), r.Prime :=
  by exact ⟨73999, by simp, by norm_num⟩
private theorem exists_273 : ∃ r ∈ Finset.Ioo (273 ^ 2) (273 * (273 + 1)), r.Prime :=
  by exact ⟨74531, by simp, by norm_num⟩
private theorem exists_274 : ∃ r ∈ Finset.Ioo (274 ^ 2) (274 * (274 + 1)), r.Prime :=
  by exact ⟨75079, by simp, by norm_num⟩
private theorem exists_275 : ∃ r ∈ Finset.Ioo (275 ^ 2) (275 * (275 + 1)), r.Prime :=
  by exact ⟨75629, by simp, by norm_num⟩
private theorem exists_276 : ∃ r ∈ Finset.Ioo (276 ^ 2) (276 * (276 + 1)), r.Prime :=
  by exact ⟨76207, by simp, by norm_num⟩
private theorem exists_277 : ∃ r ∈ Finset.Ioo (277 ^ 2) (277 * (277 + 1)), r.Prime :=
  by exact ⟨76733, by simp, by norm_num⟩
private theorem exists_278 : ∃ r ∈ Finset.Ioo (278 ^ 2) (278 * (278 + 1)), r.Prime :=
  by exact ⟨77291, by simp, by norm_num⟩
private theorem exists_279 : ∃ r ∈ Finset.Ioo (279 ^ 2) (279 * (279 + 1)), r.Prime :=
  by exact ⟨77849, by simp, by norm_num⟩
private theorem exists_280 : ∃ r ∈ Finset.Ioo (280 ^ 2) (280 * (280 + 1)), r.Prime :=
  by exact ⟨78401, by simp, by norm_num⟩
private theorem exists_281 : ∃ r ∈ Finset.Ioo (281 ^ 2) (281 * (281 + 1)), r.Prime :=
  by exact ⟨78977, by simp, by norm_num⟩
private theorem exists_282 : ∃ r ∈ Finset.Ioo (282 ^ 2) (282 * (282 + 1)), r.Prime :=
  by exact ⟨79531, by simp, by norm_num⟩
private theorem exists_283 : ∃ r ∈ Finset.Ioo (283 ^ 2) (283 * (283 + 1)), r.Prime :=
  by exact ⟨80107, by simp, by norm_num⟩
private theorem exists_284 : ∃ r ∈ Finset.Ioo (284 ^ 2) (284 * (284 + 1)), r.Prime :=
  by exact ⟨80657, by simp, by norm_num⟩
private theorem exists_285 : ∃ r ∈ Finset.Ioo (285 ^ 2) (285 * (285 + 1)), r.Prime :=
  by exact ⟨81233, by simp, by norm_num⟩
private theorem exists_286 : ∃ r ∈ Finset.Ioo (286 ^ 2) (286 * (286 + 1)), r.Prime :=
  by exact ⟨81799, by simp, by norm_num⟩
private theorem exists_287 : ∃ r ∈ Finset.Ioo (287 ^ 2) (287 * (287 + 1)), r.Prime :=
  by exact ⟨82373, by simp, by norm_num⟩
private theorem exists_288 : ∃ r ∈ Finset.Ioo (288 ^ 2) (288 * (288 + 1)), r.Prime :=
  by exact ⟨82963, by simp, by norm_num⟩
private theorem exists_289 : ∃ r ∈ Finset.Ioo (289 ^ 2) (289 * (289 + 1)), r.Prime :=
  by exact ⟨83537, by simp, by norm_num⟩
private theorem exists_290 : ∃ r ∈ Finset.Ioo (290 ^ 2) (290 * (290 + 1)), r.Prime :=
  by exact ⟨84121, by simp, by norm_num⟩
private theorem exists_291 : ∃ r ∈ Finset.Ioo (291 ^ 2) (291 * (291 + 1)), r.Prime :=
  by exact ⟨84691, by simp, by norm_num⟩
private theorem exists_292 : ∃ r ∈ Finset.Ioo (292 ^ 2) (292 * (292 + 1)), r.Prime :=
  by exact ⟨85297, by simp, by norm_num⟩
private theorem exists_293 : ∃ r ∈ Finset.Ioo (293 ^ 2) (293 * (293 + 1)), r.Prime :=
  by exact ⟨85853, by simp, by norm_num⟩
private theorem exists_294 : ∃ r ∈ Finset.Ioo (294 ^ 2) (294 * (294 + 1)), r.Prime :=
  by exact ⟨86441, by simp, by norm_num⟩
private theorem exists_295 : ∃ r ∈ Finset.Ioo (295 ^ 2) (295 * (295 + 1)), r.Prime :=
  by exact ⟨87037, by simp, by norm_num⟩
private theorem exists_296 : ∃ r ∈ Finset.Ioo (296 ^ 2) (296 * (296 + 1)), r.Prime :=
  by exact ⟨87623, by simp, by norm_num⟩
private theorem exists_297 : ∃ r ∈ Finset.Ioo (297 ^ 2) (297 * (297 + 1)), r.Prime :=
  by exact ⟨88211, by simp, by norm_num⟩
private theorem exists_298 : ∃ r ∈ Finset.Ioo (298 ^ 2) (298 * (298 + 1)), r.Prime :=
  by exact ⟨88807, by simp, by norm_num⟩
private theorem exists_299 : ∃ r ∈ Finset.Ioo (299 ^ 2) (299 * (299 + 1)), r.Prime :=
  by exact ⟨89413, by simp, by norm_num⟩
private theorem exists_300 : ∃ r ∈ Finset.Ioo (300 ^ 2) (300 * (300 + 1)), r.Prime :=
  by exact ⟨90001, by simp, by norm_num⟩
private theorem exists_301 : ∃ r ∈ Finset.Ioo (301 ^ 2) (301 * (301 + 1)), r.Prime :=
  by exact ⟨90617, by simp, by norm_num⟩
private theorem exists_block_152_171 (m : ℕ) (hlo : 152 ≤ m) (hhi : m ≤ 171) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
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
private theorem exists_block_172_191 (m : ℕ) (hlo : 172 ≤ m) (hhi : m ≤ 191) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
private theorem exists_block_192_211 (m : ℕ) (hlo : 192 ≤ m) (hhi : m ≤ 211) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
  · exact exists_211
private theorem exists_block_212_231 (m : ℕ) (hlo : 212 ≤ m) (hhi : m ≤ 231) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
private theorem exists_block_232_251 (m : ℕ) (hlo : 232 ≤ m) (hhi : m ≤ 251) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
private theorem exists_block_252_271 (m : ℕ) (hlo : 252 ≤ m) (hhi : m ≤ 271) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
private theorem exists_block_272_291 (m : ℕ) (hlo : 272 ≤ m) (hhi : m ≤ 291) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
private theorem exists_block_292_301 (m : ℕ) (hlo : 292 ≤ m) (hhi : m ≤ 301) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 151 < m) (hN : m ≤ 301) :
    ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime := by
  rcases Nat.lt_or_ge m 172 with h172 | h172
  · exact exists_block_152_171 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h172)
  rcases Nat.lt_or_ge m 192 with h192 | h192
  · exact exists_block_172_191 m h172 (Nat.lt_succ_iff.mp h192)
  rcases Nat.lt_or_ge m 212 with h212 | h212
  · exact exists_block_192_211 m h192 (Nat.lt_succ_iff.mp h212)
  rcases Nat.lt_or_ge m 232 with h232 | h232
  · exact exists_block_212_231 m h212 (Nat.lt_succ_iff.mp h232)
  rcases Nat.lt_or_ge m 252 with h252 | h252
  · exact exists_block_232_251 m h232 (Nat.lt_succ_iff.mp h252)
  rcases Nat.lt_or_ge m 272 with h272 | h272
  · exact exists_block_252_271 m h252 (Nat.lt_succ_iff.mp h272)
  rcases Nat.lt_or_ge m 292 with h292 | h292
  · exact exists_block_272_291 m h272 (Nat.lt_succ_iff.mp h292)
  exact exists_block_292_301 m h292 hN

def H1 : Prop :=
  ∀ m : ℕ, 151 < m → m ≤ 301 → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a007917_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 301 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a007917_R1_H2_R1_H2_R1
