import OMAReductions.R_oeis_a217157_R3_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a217157.R3.H1.R1 at n = 302 (cases in [153, 302]). -/

namespace OMA.R_oeis_a217157_R3_H1_R1_H2_R1

open OMA.S_oeis_a217157

private theorem exists_153 (h5 : ¬ 5 ∣ 153) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (153^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_154 (h5 : ¬ 5 ∣ 154) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (154^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_155 (h5 : ¬ 5 ∣ 155) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (155^k) :=
  absurd (by decide) h5
private theorem exists_156 (h5 : ¬ 5 ∣ 156) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (156^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_157 (h5 : ¬ 5 ∣ 157) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (157^k) :=
  ⟨5, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_158 (h5 : ¬ 5 ∣ 158) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (158^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_159 (h5 : ¬ 5 ∣ 159) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (159^k) :=
  ⟨5, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_160 (h5 : ¬ 5 ∣ 160) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (160^k) :=
  absurd (by decide) h5
private theorem exists_161 (h5 : ¬ 5 ∣ 161) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (161^k) :=
  ⟨8, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_162 (h5 : ¬ 5 ∣ 162) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (162^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_163 (h5 : ¬ 5 ∣ 163) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (163^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_164 (h5 : ¬ 5 ∣ 164) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (164^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_165 (h5 : ¬ 5 ∣ 165) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (165^k) :=
  absurd (by decide) h5
private theorem exists_166 (h5 : ¬ 5 ∣ 166) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (166^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_167 (h5 : ¬ 5 ∣ 167) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (167^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_168 (h5 : ¬ 5 ∣ 168) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (168^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_169 (h5 : ¬ 5 ∣ 169) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (169^k) :=
  ⟨6, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_170 (h5 : ¬ 5 ∣ 170) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (170^k) :=
  absurd (by decide) h5
private theorem exists_171 (h5 : ¬ 5 ∣ 171) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (171^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_172 (h5 : ¬ 5 ∣ 172) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (172^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_173 (h5 : ¬ 5 ∣ 173) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (173^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_174 (h5 : ¬ 5 ∣ 174) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (174^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_175 (h5 : ¬ 5 ∣ 175) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (175^k) :=
  absurd (by decide) h5
private theorem exists_176 (h5 : ¬ 5 ∣ 176) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (176^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_177 (h5 : ¬ 5 ∣ 177) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (177^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_178 (h5 : ¬ 5 ∣ 178) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (178^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_179 (h5 : ¬ 5 ∣ 179) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (179^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_180 (h5 : ¬ 5 ∣ 180) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (180^k) :=
  absurd (by decide) h5
private theorem exists_181 (h5 : ¬ 5 ∣ 181) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (181^k) :=
  ⟨5, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_182 (h5 : ¬ 5 ∣ 182) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (182^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_183 (h5 : ¬ 5 ∣ 183) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (183^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_184 (h5 : ¬ 5 ∣ 184) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (184^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_185 (h5 : ¬ 5 ∣ 185) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (185^k) :=
  absurd (by decide) h5
private theorem exists_186 (h5 : ¬ 5 ∣ 186) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (186^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_187 (h5 : ¬ 5 ∣ 187) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (187^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_188 (h5 : ¬ 5 ∣ 188) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (188^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_189 (h5 : ¬ 5 ∣ 189) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (189^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_190 (h5 : ¬ 5 ∣ 190) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (190^k) :=
  absurd (by decide) h5
private theorem exists_191 (h5 : ¬ 5 ∣ 191) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (191^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_192 (h5 : ¬ 5 ∣ 192) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (192^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_193 (h5 : ¬ 5 ∣ 193) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (193^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_194 (h5 : ¬ 5 ∣ 194) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (194^k) :=
  ⟨5, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_195 (h5 : ¬ 5 ∣ 195) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (195^k) :=
  absurd (by decide) h5
private theorem exists_196 (h5 : ¬ 5 ∣ 196) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (196^k) :=
  ⟨6, by norm_num, by norm_num, ⟨11, by decide, by decide⟩⟩
private theorem exists_197 (h5 : ¬ 5 ∣ 197) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (197^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_198 (h5 : ¬ 5 ∣ 198) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (198^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_199 (h5 : ¬ 5 ∣ 199) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (199^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_200 (h5 : ¬ 5 ∣ 200) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (200^k) :=
  absurd (by decide) h5
private theorem exists_201 (h5 : ¬ 5 ∣ 201) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (201^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_202 (h5 : ¬ 5 ∣ 202) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (202^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_203 (h5 : ¬ 5 ∣ 203) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (203^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_204 (h5 : ¬ 5 ∣ 204) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (204^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_205 (h5 : ¬ 5 ∣ 205) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (205^k) :=
  absurd (by decide) h5
private theorem exists_206 (h5 : ¬ 5 ∣ 206) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (206^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_207 (h5 : ¬ 5 ∣ 207) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (207^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_208 (h5 : ¬ 5 ∣ 208) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (208^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_209 (h5 : ¬ 5 ∣ 209) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (209^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_210 (h5 : ¬ 5 ∣ 210) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (210^k) :=
  absurd (by decide) h5
private theorem exists_211 (h5 : ¬ 5 ∣ 211) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (211^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_212 (h5 : ¬ 5 ∣ 212) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (212^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_213 (h5 : ¬ 5 ∣ 213) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (213^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_214 (h5 : ¬ 5 ∣ 214) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (214^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_215 (h5 : ¬ 5 ∣ 215) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (215^k) :=
  absurd (by decide) h5
private theorem exists_216 (h5 : ¬ 5 ∣ 216) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (216^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_217 (h5 : ¬ 5 ∣ 217) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (217^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_218 (h5 : ¬ 5 ∣ 218) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (218^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_219 (h5 : ¬ 5 ∣ 219) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (219^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_220 (h5 : ¬ 5 ∣ 220) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (220^k) :=
  absurd (by decide) h5
private theorem exists_221 (h5 : ¬ 5 ∣ 221) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (221^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_222 (h5 : ¬ 5 ∣ 222) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (222^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_223 (h5 : ¬ 5 ∣ 223) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (223^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_224 (h5 : ¬ 5 ∣ 224) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (224^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_225 (h5 : ¬ 5 ∣ 225) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (225^k) :=
  absurd (by decide) h5
private theorem exists_226 (h5 : ¬ 5 ∣ 226) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (226^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_227 (h5 : ¬ 5 ∣ 227) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (227^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_228 (h5 : ¬ 5 ∣ 228) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (228^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_229 (h5 : ¬ 5 ∣ 229) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (229^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_230 (h5 : ¬ 5 ∣ 230) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (230^k) :=
  absurd (by decide) h5
private theorem exists_231 (h5 : ¬ 5 ∣ 231) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (231^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_232 (h5 : ¬ 5 ∣ 232) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (232^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_233 (h5 : ¬ 5 ∣ 233) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (233^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_234 (h5 : ¬ 5 ∣ 234) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (234^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_235 (h5 : ¬ 5 ∣ 235) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (235^k) :=
  absurd (by decide) h5
private theorem exists_236 (h5 : ¬ 5 ∣ 236) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (236^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_237 (h5 : ¬ 5 ∣ 237) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (237^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_238 (h5 : ¬ 5 ∣ 238) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (238^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_239 (h5 : ¬ 5 ∣ 239) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (239^k) :=
  ⟨5, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_240 (h5 : ¬ 5 ∣ 240) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (240^k) :=
  absurd (by decide) h5
private theorem exists_241 (h5 : ¬ 5 ∣ 241) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (241^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_242 (h5 : ¬ 5 ∣ 242) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (242^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_243 (h5 : ¬ 5 ∣ 243) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (243^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_244 (h5 : ¬ 5 ∣ 244) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (244^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_245 (h5 : ¬ 5 ∣ 245) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (245^k) :=
  absurd (by decide) h5
private theorem exists_246 (h5 : ¬ 5 ∣ 246) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (246^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_247 (h5 : ¬ 5 ∣ 247) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (247^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_248 (h5 : ¬ 5 ∣ 248) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (248^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_249 (h5 : ¬ 5 ∣ 249) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (249^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_250 (h5 : ¬ 5 ∣ 250) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (250^k) :=
  absurd (by decide) h5
private theorem exists_251 (h5 : ¬ 5 ∣ 251) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (251^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_252 (h5 : ¬ 5 ∣ 252) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (252^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_253 (h5 : ¬ 5 ∣ 253) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (253^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_254 (h5 : ¬ 5 ∣ 254) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (254^k) :=
  ⟨5, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_255 (h5 : ¬ 5 ∣ 255) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (255^k) :=
  absurd (by decide) h5
private theorem exists_256 (h5 : ¬ 5 ∣ 256) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (256^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_257 (h5 : ¬ 5 ∣ 257) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (257^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_258 (h5 : ¬ 5 ∣ 258) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (258^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_259 (h5 : ¬ 5 ∣ 259) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (259^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_260 (h5 : ¬ 5 ∣ 260) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (260^k) :=
  absurd (by decide) h5
private theorem exists_261 (h5 : ¬ 5 ∣ 261) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (261^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_262 (h5 : ¬ 5 ∣ 262) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (262^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_263 (h5 : ¬ 5 ∣ 263) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (263^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_264 (h5 : ¬ 5 ∣ 264) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (264^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_265 (h5 : ¬ 5 ∣ 265) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (265^k) :=
  absurd (by decide) h5
private theorem exists_266 (h5 : ¬ 5 ∣ 266) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (266^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_267 (h5 : ¬ 5 ∣ 267) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (267^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_268 (h5 : ¬ 5 ∣ 268) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (268^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_269 (h5 : ¬ 5 ∣ 269) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (269^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_270 (h5 : ¬ 5 ∣ 270) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (270^k) :=
  absurd (by decide) h5
private theorem exists_271 (h5 : ¬ 5 ∣ 271) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (271^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_272 (h5 : ¬ 5 ∣ 272) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (272^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_273 (h5 : ¬ 5 ∣ 273) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (273^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_274 (h5 : ¬ 5 ∣ 274) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (274^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_275 (h5 : ¬ 5 ∣ 275) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (275^k) :=
  absurd (by decide) h5
private theorem exists_276 (h5 : ¬ 5 ∣ 276) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (276^k) :=
  ⟨6, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_277 (h5 : ¬ 5 ∣ 277) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (277^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_278 (h5 : ¬ 5 ∣ 278) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (278^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_279 (h5 : ¬ 5 ∣ 279) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (279^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_280 (h5 : ¬ 5 ∣ 280) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (280^k) :=
  absurd (by decide) h5
private theorem exists_281 (h5 : ¬ 5 ∣ 281) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (281^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_282 (h5 : ¬ 5 ∣ 282) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (282^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_283 (h5 : ¬ 5 ∣ 283) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (283^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_284 (h5 : ¬ 5 ∣ 284) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (284^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_285 (h5 : ¬ 5 ∣ 285) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (285^k) :=
  absurd (by decide) h5
private theorem exists_286 (h5 : ¬ 5 ∣ 286) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (286^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_287 (h5 : ¬ 5 ∣ 287) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (287^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_288 (h5 : ¬ 5 ∣ 288) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (288^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_289 (h5 : ¬ 5 ∣ 289) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (289^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_290 (h5 : ¬ 5 ∣ 290) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (290^k) :=
  absurd (by decide) h5
private theorem exists_291 (h5 : ¬ 5 ∣ 291) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (291^k) :=
  ⟨7, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_292 (h5 : ¬ 5 ∣ 292) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (292^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_293 (h5 : ¬ 5 ∣ 293) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (293^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_294 (h5 : ¬ 5 ∣ 294) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (294^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_295 (h5 : ¬ 5 ∣ 295) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (295^k) :=
  absurd (by decide) h5
private theorem exists_296 (h5 : ¬ 5 ∣ 296) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (296^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_297 (h5 : ¬ 5 ∣ 297) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (297^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_298 (h5 : ¬ 5 ∣ 298) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (298^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_299 (h5 : ¬ 5 ∣ 299) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (299^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_300 (h5 : ¬ 5 ∣ 300) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (300^k) :=
  absurd (by decide) h5
private theorem exists_301 (h5 : ¬ 5 ∣ 301) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (301^k) :=
  ⟨5, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_302 (h5 : ¬ 5 ∣ 302) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (302^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩

private theorem block_153_177 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 177) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_153 h0
  · exact exists_154 h0
  · exact exists_155 h0
  · exact exists_156 h0
  · exact exists_157 h0
  · exact exists_158 h0
  · exact exists_159 h0
  · exact exists_160 h0
  · exact exists_161 h0
  · exact exists_162 h0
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
private theorem block_178_202 (n : ℕ) (hlo : 178 ≤ n) (hhi : n ≤ 202) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
private theorem block_203_227 (n : ℕ) (hlo : 203 ≤ n) (hhi : n ≤ 227) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
private theorem block_228_252 (n : ℕ) (hlo : 228 ≤ n) (hhi : n ≤ 252) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
private theorem block_253_277 (n : ℕ) (hlo : 253 ≤ n) (hhi : n ≤ 277) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
private theorem block_278_302 (n : ℕ) (hlo : 278 ≤ n) (hhi : n ≤ 302) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 153 ≤ n) (hN : n ≤ 302) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  rcases Nat.lt_or_ge n 178 with h178 | h178
  · exact block_153_177 n hlo (Nat.lt_succ_iff.mp h178) h0
  rcases Nat.lt_or_ge n 203 with h203 | h203
  · exact block_178_202 n h178 (Nat.lt_succ_iff.mp h203) h0
  rcases Nat.lt_or_ge n 228 with h228 | h228
  · exact block_203_227 n h203 (Nat.lt_succ_iff.mp h228) h0
  rcases Nat.lt_or_ge n 253 with h253 | h253
  · exact block_228_252 n h228 (Nat.lt_succ_iff.mp h253) h0
  rcases Nat.lt_or_ge n 278 with h278 | h278
  · exact block_253_277 n h253 (Nat.lt_succ_iff.mp h278) h0
  exact block_278_302 n h278 hN h0

def H1 : Prop := ∀ n : ℕ, 152 < n → n ≤ 302 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop := ∀ n : ℕ, 302 < n → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 153 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a217157_R3_H1_R1_H2_R1
