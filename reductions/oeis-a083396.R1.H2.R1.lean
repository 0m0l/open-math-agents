import OMAReductions.R_oeis_a083396_R1
import Mathlib

/-
  Every k with 151 ≤ k ≤ 300 satisfies oeis-a083396.
  The leftover is every k > 300.
-/

namespace OMA.R_oeis_a083396_R1_H2_R1

private theorem exists_151 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 151) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_152 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 152) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_153 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 153) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_154 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 154) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_155 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 155) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_156 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 156) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_157 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 157) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_158 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 158) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_159 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 159) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_160 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 160) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_161 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 161) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_162 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 162) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_163 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 163) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_164 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 164) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_165 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 165) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_166 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 166) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_167 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 167) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_168 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 168) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_169 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 169) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_170 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 170) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_171 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 171) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_172 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 172) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_173 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 173) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_174 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 174) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_175 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 175) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_176 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 176) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_177 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 177) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_178 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 178) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_179 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 179) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_180 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 180) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_181 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 181) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_182 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 182) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_183 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 183) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_184 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 184) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_185 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 185) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_186 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 186) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_187 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 187) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_188 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 188) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_189 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 189) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_190 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 190) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_191 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 191) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_192 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 192) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_193 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 193) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_194 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 194) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_195 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 195) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_196 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 196) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_197 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 197) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_198 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 198) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_199 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 199) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_200 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 200) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_201 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 201) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_202 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 202) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_203 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 203) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_204 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 204) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_205 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 205) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_206 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 206) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_207 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 207) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_208 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 208) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_209 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 209) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_210 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 210) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_211 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 211) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_212 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 212) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_213 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 213) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_214 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 214) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_215 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 215) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_216 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 216) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_217 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 217) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_218 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 218) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_219 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 219) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_220 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 220) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_221 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 221) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_222 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 222) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_223 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 223) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_224 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 224) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_225 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 225) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_226 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 226) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_227 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 227) :=
  ⟨583, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_228 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 228) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_229 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 229) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_230 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 230) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_231 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 231) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_232 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 232) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_233 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 233) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_234 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 234) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_235 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 235) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_236 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 236) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_237 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 237) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_238 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 238) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_239 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 239) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_240 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 240) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_241 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 241) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_242 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 242) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_243 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 243) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_244 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 244) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_245 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 245) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_246 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 246) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_247 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 247) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_248 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 248) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_249 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 249) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_250 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 250) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_251 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 251) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_252 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 252) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_253 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 253) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_254 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 254) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_255 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 255) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_256 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 256) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_257 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 257) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_258 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 258) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_259 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 259) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_260 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 260) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_261 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 261) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_262 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 262) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_263 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 263) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_264 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 264) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_265 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 265) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_266 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 266) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_267 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 267) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_268 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 268) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_269 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 269) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_270 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 270) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_271 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 271) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_272 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 272) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_273 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 273) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_274 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 274) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_275 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 275) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_276 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 276) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_277 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 277) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_278 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 278) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_279 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 279) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_280 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 280) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_281 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 281) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_282 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 282) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_283 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 283) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_284 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 284) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_285 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 285) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_286 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 286) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_287 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 287) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_288 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 288) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_289 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 289) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_290 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 290) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_291 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 291) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_292 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 292) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_293 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 293) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_294 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 294) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_295 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 295) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_296 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 296) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_297 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 297) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_298 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 298) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_299 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 299) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_300 : ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 300) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_block_151_170 (k : ℕ) (hlo : 151 ≤ k) (hhi : k ≤ 170) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_151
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
private theorem exists_block_171_190 (k : ℕ) (hlo : 171 ≤ k) (hhi : k ≤ 190) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
private theorem exists_block_191_210 (k : ℕ) (hlo : 191 ≤ k) (hhi : k ≤ 210) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem exists_block_211_230 (k : ℕ) (hlo : 211 ≤ k) (hhi : k ≤ 230) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem exists_block_231_250 (k : ℕ) (hlo : 231 ≤ k) (hhi : k ≤ 250) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
private theorem exists_block_251_270 (k : ℕ) (hlo : 251 ≤ k) (hhi : k ≤ 270) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (k : ℕ) (hlo : 271 ≤ k) (hhi : k ≤ 290) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_300 (k : ℕ) (hlo : 291 ≤ k) (hhi : k ≤ 300) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 150 < k) (hN : k ≤ 300) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 171 with h171 | h171
  · exact exists_block_151_170 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h171)
  rcases Nat.lt_or_ge k 191 with h191 | h191
  · exact exists_block_171_190 k h171 (Nat.lt_succ_iff.mp h191)
  rcases Nat.lt_or_ge k 211 with h211 | h211
  · exact exists_block_191_210 k h191 (Nat.lt_succ_iff.mp h211)
  rcases Nat.lt_or_ge k 231 with h231 | h231
  · exact exists_block_211_230 k h211 (Nat.lt_succ_iff.mp h231)
  rcases Nat.lt_or_ge k 251 with h251 | h251
  · exact exists_block_231_250 k h231 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge k 271 with h271 | h271
  · exact exists_block_251_270 k h251 (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge k 291 with h291 | h291
  · exact exists_block_271_290 k h271 (Nat.lt_succ_iff.mp h291)
  exact exists_block_291_300 k h291 hN

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (1 ≤ k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k))

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k hk hN

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1.H2 := by
  intro h1 h2 k hk h1k
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h h1k
  · exact h1 k hk h

end OMA.R_oeis_a083396_R1_H2_R1
