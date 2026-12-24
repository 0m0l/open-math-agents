import OMAReductions.R_oeis_a387865_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387865.R2.H2.R1 at n = 314 (cases in [165, 314]). -/

namespace OMA.R_oeis_a387865_R2_H2_R1_H2_R1

open OMA.S_oeis_a387865

private theorem exists_165 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 165 :=
  ⟨19, 23, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_166 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 166 :=
  ⟨5, 7, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_167 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 167 :=
  ⟨13, 17, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_168 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 168 :=
  ⟨53, 59, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_169 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 169 :=
  ⟨7, 11, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_170 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 170 :=
  ⟨17, 19, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_171 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 171 :=
  ⟨97, 101, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_172 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 172 :=
  ⟨3, 5, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_173 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 173 :=
  ⟨19, 23, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_174 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 174 :=
  ⟨5, 7, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_175 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 175 :=
  ⟨13, 17, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_176 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 176 :=
  ⟨53, 59, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_177 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 177 :=
  ⟨7, 11, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_178 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 178 :=
  ⟨17, 19, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_179 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 179 :=
  ⟨97, 101, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_180 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 180 :=
  ⟨3, 5, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_181 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 181 :=
  ⟨19, 23, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_182 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 182 :=
  ⟨5, 7, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_183 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 183 :=
  ⟨13, 17, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_184 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 184 :=
  ⟨53, 59, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_185 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 185 :=
  ⟨7, 11, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_186 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 186 :=
  ⟨17, 19, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_187 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 187 :=
  ⟨97, 101, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_188 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 188 :=
  ⟨3, 5, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_189 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 189 :=
  ⟨19, 23, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_190 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 190 :=
  ⟨5, 7, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_191 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 191 :=
  ⟨13, 17, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_192 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 192 :=
  ⟨53, 59, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_193 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 193 :=
  ⟨7, 11, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_194 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 194 :=
  ⟨17, 19, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_195 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 195 :=
  ⟨97, 101, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_196 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 196 :=
  ⟨3, 5, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_197 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 197 :=
  ⟨19, 23, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_198 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 198 :=
  ⟨5, 7, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_199 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 199 :=
  ⟨13, 17, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_200 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 200 :=
  ⟨53, 59, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_201 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 201 :=
  ⟨7, 11, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_202 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 202 :=
  ⟨17, 19, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_203 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 203 :=
  ⟨97, 101, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_204 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 204 :=
  ⟨3, 5, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_205 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 205 :=
  ⟨19, 23, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_206 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 206 :=
  ⟨5, 7, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_207 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 207 :=
  ⟨13, 17, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_208 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 208 :=
  ⟨53, 59, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_209 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 209 :=
  ⟨7, 11, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_210 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 210 :=
  ⟨17, 19, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_211 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 211 :=
  ⟨97, 101, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_212 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 212 :=
  ⟨3, 5, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_213 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 213 :=
  ⟨19, 23, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_214 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 214 :=
  ⟨5, 7, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_215 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 215 :=
  ⟨13, 17, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_216 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 216 :=
  ⟨53, 59, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_217 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 217 :=
  ⟨7, 11, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_218 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 218 :=
  ⟨17, 19, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_219 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 219 :=
  ⟨97, 101, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_220 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 220 :=
  ⟨3, 5, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_221 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 221 :=
  ⟨19, 23, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_222 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 222 :=
  ⟨5, 7, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_223 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 223 :=
  ⟨13, 17, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_224 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 224 :=
  ⟨53, 59, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_225 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 225 :=
  ⟨7, 11, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_226 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 226 :=
  ⟨17, 19, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_227 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 227 :=
  ⟨97, 101, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_228 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 228 :=
  ⟨3, 5, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_229 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 229 :=
  ⟨19, 23, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_230 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 230 :=
  ⟨5, 7, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_231 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 231 :=
  ⟨13, 17, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_232 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 232 :=
  ⟨53, 59, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_233 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 233 :=
  ⟨7, 11, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_234 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 234 :=
  ⟨17, 19, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_235 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 235 :=
  ⟨97, 101, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_236 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 236 :=
  ⟨3, 5, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_237 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 237 :=
  ⟨19, 23, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_238 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 238 :=
  ⟨5, 7, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_239 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 239 :=
  ⟨13, 17, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_240 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 240 :=
  ⟨53, 59, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_241 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 241 :=
  ⟨7, 11, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_242 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 242 :=
  ⟨17, 19, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_243 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 243 :=
  ⟨97, 101, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_244 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 244 :=
  ⟨3, 5, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_245 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 245 :=
  ⟨19, 23, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_246 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 246 :=
  ⟨5, 7, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_247 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 247 :=
  ⟨13, 17, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_248 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 248 :=
  ⟨53, 59, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_249 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 249 :=
  ⟨7, 11, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_250 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 250 :=
  ⟨17, 19, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_251 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 251 :=
  ⟨97, 101, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_252 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 252 :=
  ⟨3, 5, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_253 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 253 :=
  ⟨19, 23, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_254 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 254 :=
  ⟨5, 7, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_255 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 255 :=
  ⟨13, 17, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_256 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 256 :=
  ⟨53, 59, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_257 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 257 :=
  ⟨7, 11, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_258 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 258 :=
  ⟨17, 19, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_259 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 259 :=
  ⟨97, 101, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_260 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 260 :=
  ⟨3, 5, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_261 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 261 :=
  ⟨19, 23, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_262 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 262 :=
  ⟨5, 7, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_263 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 263 :=
  ⟨13, 17, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_264 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 264 :=
  ⟨53, 59, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_265 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 265 :=
  ⟨7, 11, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_266 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 266 :=
  ⟨17, 19, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_267 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 267 :=
  ⟨97, 101, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_268 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 268 :=
  ⟨11, 13, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_269 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 269 :=
  ⟨19, 23, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_270 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 270 :=
  ⟨29, 31, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_271 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 271 :=
  ⟨13, 17, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_272 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 272 :=
  ⟨53, 59, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_273 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 273 :=
  ⟨79, 83, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_274 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 274 :=
  ⟨17, 19, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_275 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 275 :=
  ⟨97, 101, 5, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_276 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 276 :=
  ⟨3, 5, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_277 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 277 :=
  ⟨19, 23, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_278 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 278 :=
  ⟨5, 7, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_279 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 279 :=
  ⟨37, 41, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_280 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 280 :=
  ⟨53, 59, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_281 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 281 :=
  ⟨7, 11, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_282 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 282 :=
  ⟨23, 29, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_283 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 283 :=
  ⟨97, 101, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_284 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 284 :=
  ⟨11, 13, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_285 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 285 :=
  ⟨43, 47, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_286 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 286 :=
  ⟨29, 31, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_287 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 287 :=
  ⟨13, 17, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_288 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 288 :=
  ⟨53, 59, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_289 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 289 :=
  ⟨79, 83, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_290 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 290 :=
  ⟨17, 19, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_291 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 291 :=
  ⟨97, 101, 7, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_292 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 292 :=
  ⟨3, 5, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_293 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 293 :=
  ⟨19, 23, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_294 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 294 :=
  ⟨5, 7, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_295 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 295 :=
  ⟨37, 41, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_296 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 296 :=
  ⟨53, 59, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_297 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 297 :=
  ⟨7, 11, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_298 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 298 :=
  ⟨23, 29, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_299 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 299 :=
  ⟨97, 101, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_300 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 300 :=
  ⟨11, 13, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_301 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 301 :=
  ⟨43, 47, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 302 :=
  ⟨29, 31, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 303 :=
  ⟨13, 17, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 304 :=
  ⟨53, 59, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 305 :=
  ⟨79, 83, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 306 :=
  ⟨17, 19, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 307 :=
  ⟨97, 101, 5, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 308 :=
  ⟨3, 5, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 309 :=
  ⟨19, 23, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 310 :=
  ⟨5, 7, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 311 :=
  ⟨37, 41, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 312 :=
  ⟨53, 59, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 313 :=
  ⟨7, 11, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 314 :=
  ⟨23, 29, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩

private theorem block_165_189 (n : ℕ) (hlo : 165 ≤ n) (hhi : n ≤ 189) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
private theorem block_190_214 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 214) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
private theorem block_215_239 (n : ℕ) (hlo : 215 ≤ n) (hhi : n ≤ 239) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
private theorem block_240_264 (n : ℕ) (hlo : 240 ≤ n) (hhi : n ≤ 264) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
private theorem block_265_289 (n : ℕ) (hlo : 265 ≤ n) (hhi : n ≤ 289) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
private theorem block_290_314 (n : ℕ) (hlo : 290 ≤ n) (hhi : n ≤ 314) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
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
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314

private theorem of_range (n : ℕ) (hlo : 165 ≤ n) (hN : n ≤ 314) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  rcases Nat.lt_or_ge n 190 with h190 | h190
  · exact block_165_189 n hlo (Nat.lt_succ_iff.mp h190) h0
  rcases Nat.lt_or_ge n 215 with h215 | h215
  · exact block_190_214 n h190 (Nat.lt_succ_iff.mp h215) h0
  rcases Nat.lt_or_ge n 240 with h240 | h240
  · exact block_215_239 n h215 (Nat.lt_succ_iff.mp h240) h0
  rcases Nat.lt_or_ge n 265 with h265 | h265
  · exact block_240_264 n h240 (Nat.lt_succ_iff.mp h265) h0
  rcases Nat.lt_or_ge n 290 with h290 | h290
  · exact block_265_289 n h265 (Nat.lt_succ_iff.mp h290) h0
  exact block_290_314 n h290 hN h0

def H1 : Prop := ∀ n : ℕ, 164 < n → n ≤ 314 → 4 < n → ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

def H2 : Prop := ∀ n : ℕ, 314 < n → 4 < n → ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 165 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a387865_R2_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 314
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a387865_R2_H2_R1_H2_R1
