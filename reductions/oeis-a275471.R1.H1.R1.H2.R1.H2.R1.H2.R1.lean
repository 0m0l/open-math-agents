import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1 at b = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_151 (hs : ¬ (∃ u v : ℕ, 151 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 151 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 151 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 24, 31, by decide⟩ hb
private theorem exists_152 (hs : ¬ (∃ u v : ℕ, 152 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 152 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 152 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 24, 33, by decide⟩ hb
private theorem exists_153 (hs : ¬ (∃ u v : ℕ, 153 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 153 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 153 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 12, by decide⟩ hs
private theorem exists_154 (hs : ¬ (∃ u v : ℕ, 154 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 154 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 154 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 24, 15, by decide⟩ hb
private theorem exists_155 (hs : ¬ (∃ u v : ℕ, 155 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 155 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 155 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 23, 31, by decide⟩ hb
private theorem exists_156 (hs : ¬ (∃ u v : ℕ, 156 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 156 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 156 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 23, 33, by decide⟩ hb
private theorem exists_157 (hs : ¬ (∃ u v : ℕ, 157 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 157 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 157 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 11, by decide⟩ hs
private theorem exists_158 (hs : ¬ (∃ u v : ℕ, 158 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 158 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 158 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 22, 15, by decide⟩ hb
private theorem exists_159 (hs : ¬ (∃ u v : ℕ, 159 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 159 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 159 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 22, 33, by decide⟩ hb
private theorem exists_160 (hs : ¬ (∃ u v : ℕ, 160 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 160 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 160 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 12, by decide⟩ hs
private theorem exists_161 (hs : ¬ (∃ u v : ℕ, 161 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 161 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 161 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 24, 15, by decide⟩ hb
private theorem exists_162 (hs : ¬ (∃ u v : ℕ, 162 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 162 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 162 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 9, by decide⟩ hs
private theorem exists_163 (hs : ¬ (∃ u v : ℕ, 163 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 163 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 163 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 18, 15, by decide⟩ hb
private theorem exists_164 (hs : ¬ (∃ u v : ℕ, 164 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 164 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 164 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 10, by decide⟩ hs
private theorem exists_165 (hs : ¬ (∃ u v : ℕ, 165 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 165 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 165 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 20, 15, by decide⟩ hb
private theorem exists_166 (hs : ¬ (∃ u v : ℕ, 166 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 166 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 166 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 21, 31, by decide⟩ hb
private theorem exists_167 (hs : ¬ (∃ u v : ℕ, 167 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 167 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 167 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 25, 31, by decide⟩ hb
private theorem exists_168 (hs : ¬ (∃ u v : ℕ, 168 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 168 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 168 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 21, 17, by decide⟩ hb
private theorem exists_169 (hs : ¬ (∃ u v : ℕ, 169 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 169 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 169 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 13, by decide⟩ hs
private theorem exists_170 (hs : ¬ (∃ u v : ℕ, 170 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 170 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 170 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 13, by decide⟩ hs
private theorem exists_171 (hs : ¬ (∃ u v : ℕ, 171 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 171 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 171 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 26, 15, by decide⟩ hb
private theorem exists_172 (hs : ¬ (∃ u v : ℕ, 172 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 172 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 172 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 25, 31, by decide⟩ hb
private theorem exists_173 (hs : ¬ (∃ u v : ℕ, 173 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 173 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 173 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 13, by decide⟩ hs
private theorem exists_174 (hs : ¬ (∃ u v : ℕ, 174 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 174 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 174 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 26, 15, by decide⟩ hb
private theorem exists_175 (hs : ¬ (∃ u v : ℕ, 175 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 175 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 175 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 23, 31, by decide⟩ hb
private theorem exists_176 (hs : ¬ (∃ u v : ℕ, 176 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 176 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 176 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 23, 17, by decide⟩ hb
private theorem exists_177 (hs : ¬ (∃ u v : ℕ, 177 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 177 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 177 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 26, 33, by decide⟩ hb
private theorem exists_178 (hs : ¬ (∃ u v : ℕ, 178 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 178 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 178 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 13, by decide⟩ hs
private theorem exists_179 (hs : ¬ (∃ u v : ℕ, 179 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 179 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 179 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 26, 15, by decide⟩ hb
private theorem exists_180 (hs : ¬ (∃ u v : ℕ, 180 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 180 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 180 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 12, by decide⟩ hs
private theorem exists_181 (hs : ¬ (∃ u v : ℕ, 181 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 181 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 181 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 10, by decide⟩ hs
private theorem exists_182 (hs : ¬ (∃ u v : ℕ, 182 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 182 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 182 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 20, 15, by decide⟩ hb
private theorem exists_183 (hs : ¬ (∃ u v : ℕ, 183 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 183 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 183 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 26, 33, by decide⟩ hb
private theorem exists_184 (hs : ¬ (∃ u v : ℕ, 184 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 184 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 184 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 27, 17, by decide⟩ hb
private theorem exists_185 (hs : ¬ (∃ u v : ℕ, 185 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 185 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 185 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 13, by decide⟩ hs
private theorem exists_186 (hs : ¬ (∃ u v : ℕ, 186 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 186 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 186 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 26, 15, by decide⟩ hb
private theorem exists_187 (hs : ¬ (∃ u v : ℕ, 187 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 187 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 187 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 26, 49, by decide⟩ hb
private theorem exists_188 (hs : ¬ (∃ u v : ℕ, 188 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 188 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 188 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 25, 17, by decide⟩ hb
private theorem exists_189 (hs : ¬ (∃ u v : ℕ, 189 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 189 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 189 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 27, 31, by decide⟩ hb
private theorem exists_190 (hs : ¬ (∃ u v : ℕ, 190 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 190 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 190 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 27, 17, by decide⟩ hb
private theorem exists_191 (hs : ¬ (∃ u v : ℕ, 191 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 191 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 191 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 27, 33, by decide⟩ hb
private theorem exists_192 (hs : ¬ (∃ u v : ℕ, 192 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 192 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 192 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 24, 79, by decide⟩ hb
private theorem exists_193 (hs : ¬ (∃ u v : ℕ, 193 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 193 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 193 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 12, by decide⟩ hs
private theorem exists_194 (hs : ¬ (∃ u v : ℕ, 194 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 194 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 194 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 13, by decide⟩ hs
private theorem exists_195 (hs : ¬ (∃ u v : ℕ, 195 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 195 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 195 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 26, 15, by decide⟩ hb
private theorem exists_196 (hs : ¬ (∃ u v : ℕ, 196 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 196 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 196 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 14, by decide⟩ hs
private theorem exists_197 (hs : ¬ (∃ u v : ℕ, 197 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 197 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 197 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 14, by decide⟩ hs
private theorem exists_198 (hs : ¬ (∃ u v : ℕ, 198 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 198 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 198 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 28, 15, by decide⟩ hb
private theorem exists_199 (hs : ¬ (∃ u v : ℕ, 199 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 199 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 199 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 25, 31, by decide⟩ hb
private theorem exists_200 (hs : ¬ (∃ u v : ℕ, 200 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 200 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 200 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 14, by decide⟩ hs
private theorem exists_201 (hs : ¬ (∃ u v : ℕ, 201 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 201 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 201 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 28, 15, by decide⟩ hb
private theorem exists_202 (hs : ¬ (∃ u v : ℕ, 202 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 202 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 202 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 11, by decide⟩ hs
private theorem exists_203 (hs : ¬ (∃ u v : ℕ, 203 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 203 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 203 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 22, 15, by decide⟩ hb
private theorem exists_204 (hs : ¬ (∃ u v : ℕ, 204 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 204 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 204 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 27, 17, by decide⟩ hb
private theorem exists_205 (hs : ¬ (∃ u v : ℕ, 205 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 205 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 205 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 14, by decide⟩ hs
private theorem exists_206 (hs : ¬ (∃ u v : ℕ, 206 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 206 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 206 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 28, 15, by decide⟩ hb
private theorem exists_207 (hs : ¬ (∃ u v : ℕ, 207 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 207 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 207 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 24, 31, by decide⟩ hb
private theorem exists_208 (hs : ¬ (∃ u v : ℕ, 208 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 208 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 208 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 12, by decide⟩ hs
private theorem exists_209 (hs : ¬ (∃ u v : ℕ, 209 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 209 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 209 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 24, 15, by decide⟩ hb
private theorem exists_210 (hs : ¬ (∃ u v : ℕ, 210 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 210 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 210 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 28, 33, by decide⟩ hb
private theorem exists_211 (hs : ¬ (∃ u v : ℕ, 211 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 211 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 211 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 27, 47, by decide⟩ hb
private theorem exists_212 (hs : ¬ (∃ u v : ℕ, 212 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 212 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 212 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 14, by decide⟩ hs
private theorem exists_213 (hs : ¬ (∃ u v : ℕ, 213 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 213 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 213 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 28, 15, by decide⟩ hb
private theorem exists_214 (hs : ¬ (∃ u v : ℕ, 214 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 214 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 214 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 29, 17, by decide⟩ hb
private theorem exists_215 (hs : ¬ (∃ u v : ℕ, 215 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 215 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 215 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 28, 31, by decide⟩ hb
private theorem exists_216 (hs : ¬ (∃ u v : ℕ, 216 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 216 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 216 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 28, 33, by decide⟩ hb
private theorem exists_217 (hs : ¬ (∃ u v : ℕ, 217 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 217 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 217 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 29, 31, by decide⟩ hb
private theorem exists_218 (hs : ¬ (∃ u v : ℕ, 218 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 218 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 218 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 13, by decide⟩ hs
private theorem exists_219 (hs : ¬ (∃ u v : ℕ, 219 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 219 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 219 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 26, 15, by decide⟩ hb
private theorem exists_220 (hs : ¬ (∃ u v : ℕ, 220 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 220 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 220 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 23, 31, by decide⟩ hb
private theorem exists_221 (hs : ¬ (∃ u v : ℕ, 221 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 221 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 221 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 14, by decide⟩ hs
private theorem exists_222 (hs : ¬ (∃ u v : ℕ, 222 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 222 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 222 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 28, 15, by decide⟩ hb
private theorem exists_223 (hs : ¬ (∃ u v : ℕ, 223 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 223 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 223 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 28, 31, by decide⟩ hb
private theorem exists_224 (hs : ¬ (∃ u v : ℕ, 224 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 224 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 224 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 29, 17, by decide⟩ hb
private theorem exists_225 (hs : ¬ (∃ u v : ℕ, 225 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 225 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 225 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 15, by decide⟩ hs
private theorem exists_226 (hs : ¬ (∃ u v : ℕ, 226 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 226 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 226 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 15, by decide⟩ hs
private theorem exists_227 (hs : ¬ (∃ u v : ℕ, 227 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 227 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 227 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 30, 15, by decide⟩ hb
private theorem exists_228 (hs : ¬ (∃ u v : ℕ, 228 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 228 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 228 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 25, 33, by decide⟩ hb
private theorem exists_229 (hs : ¬ (∃ u v : ℕ, 229 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 229 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 229 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 15, by decide⟩ hs
private theorem exists_230 (hs : ¬ (∃ u v : ℕ, 230 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 230 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 230 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 30, 15, by decide⟩ hb
private theorem exists_231 (hs : ¬ (∃ u v : ℕ, 231 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 231 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 231 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 19, 81, by decide⟩ hb
private theorem exists_232 (hs : ¬ (∃ u v : ℕ, 232 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 232 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 232 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 14, by decide⟩ hs
private theorem exists_233 (hs : ¬ (∃ u v : ℕ, 233 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 233 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 233 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 13, by decide⟩ hs
private theorem exists_234 (hs : ¬ (∃ u v : ℕ, 234 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 234 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 234 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 15, by decide⟩ hs
private theorem exists_235 (hs : ¬ (∃ u v : ℕ, 235 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 235 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 235 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 30, 15, by decide⟩ hb
private theorem exists_236 (hs : ¬ (∃ u v : ℕ, 236 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 236 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 236 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 26, 49, by decide⟩ hb
private theorem exists_237 (hs : ¬ (∃ u v : ℕ, 237 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 237 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 237 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 21, 47, by decide⟩ hb
private theorem exists_238 (hs : ¬ (∃ u v : ℕ, 238 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 238 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 238 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 30, 31, by decide⟩ hb
private theorem exists_239 (hs : ¬ (∃ u v : ℕ, 239 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 239 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 239 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 23, 31, by decide⟩ hb
private theorem exists_240 (hs : ¬ (∃ u v : ℕ, 240 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 240 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 240 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 27, 17, by decide⟩ hb
private theorem exists_241 (hs : ¬ (∃ u v : ℕ, 241 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 241 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 241 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 15, by decide⟩ hs
private theorem exists_242 (hs : ¬ (∃ u v : ℕ, 242 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 242 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 242 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 11, by decide⟩ hs
private theorem exists_243 (hs : ¬ (∃ u v : ℕ, 243 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 243 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 243 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 22, 15, by decide⟩ hb
private theorem exists_244 (hs : ¬ (∃ u v : ℕ, 244 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 244 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 244 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 12, by decide⟩ hs
private theorem exists_245 (hs : ¬ (∃ u v : ℕ, 245 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 245 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 245 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 14, by decide⟩ hs
private theorem exists_246 (hs : ¬ (∃ u v : ℕ, 246 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 246 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 246 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 28, 15, by decide⟩ hb
private theorem exists_247 (hs : ¬ (∃ u v : ℕ, 247 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 247 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 247 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 31, 31, by decide⟩ hb
private theorem exists_248 (hs : ¬ (∃ u v : ℕ, 248 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 248 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 248 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 31, 17, by decide⟩ hb
private theorem exists_249 (hs : ¬ (∃ u v : ℕ, 249 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 249 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 249 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 31, 33, by decide⟩ hb
private theorem exists_250 (hs : ¬ (∃ u v : ℕ, 250 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 250 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 250 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 15, by decide⟩ hs
private theorem exists_251 (hs : ¬ (∃ u v : ℕ, 251 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 251 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 251 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 30, 15, by decide⟩ hb
private theorem exists_252 (hs : ¬ (∃ u v : ℕ, 252 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 252 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 252 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 30, 31, by decide⟩ hb
private theorem exists_253 (hs : ¬ (∃ u v : ℕ, 253 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 253 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 253 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 29, 31, by decide⟩ hb
private theorem exists_254 (hs : ¬ (∃ u v : ℕ, 254 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 254 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 254 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 31, 17, by decide⟩ hb
private theorem exists_255 (hs : ¬ (∃ u v : ℕ, 255 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 255 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 255 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 27, 47, by decide⟩ hb
private theorem exists_256 (hs : ¬ (∃ u v : ℕ, 256 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 256 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 256 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 16, by decide⟩ hs
private theorem exists_257 (hs : ¬ (∃ u v : ℕ, 257 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 257 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 257 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 16, by decide⟩ hs
private theorem exists_258 (hs : ¬ (∃ u v : ℕ, 258 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 258 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 258 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 32, 15, by decide⟩ hb
private theorem exists_259 (hs : ¬ (∃ u v : ℕ, 259 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 259 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 259 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 28, 31, by decide⟩ hb
private theorem exists_260 (hs : ¬ (∃ u v : ℕ, 260 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 260 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 260 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 16, by decide⟩ hs
private theorem exists_261 (hs : ¬ (∃ u v : ℕ, 261 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 261 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 261 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 15, by decide⟩ hs
private theorem exists_262 (hs : ¬ (∃ u v : ℕ, 262 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 262 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 262 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 30, 15, by decide⟩ hb
private theorem exists_263 (hs : ¬ (∃ u v : ℕ, 263 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 263 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 263 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 32, 31, by decide⟩ hb
private theorem exists_264 (hs : ¬ (∃ u v : ℕ, 264 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 264 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 264 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 32, 33, by decide⟩ hb
private theorem exists_265 (hs : ¬ (∃ u v : ℕ, 265 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 265 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 265 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 16, by decide⟩ hs
private theorem exists_266 (hs : ¬ (∃ u v : ℕ, 266 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 266 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 266 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 32, 15, by decide⟩ hb
private theorem exists_267 (hs : ¬ (∃ u v : ℕ, 267 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 267 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 267 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 29, 33, by decide⟩ hb
private theorem exists_268 (hs : ¬ (∃ u v : ℕ, 268 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 268 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 268 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 29, 17, by decide⟩ hb
private theorem exists_269 (hs : ¬ (∃ u v : ℕ, 269 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 269 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 269 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 13, by decide⟩ hs
private theorem exists_270 (hs : ¬ (∃ u v : ℕ, 270 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 270 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 270 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 26, 15, by decide⟩ hb
private theorem exists_271 (hs : ¬ (∃ u v : ℕ, 271 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 271 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 271 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 27, 33, by decide⟩ hb
private theorem exists_272 (hs : ¬ (∃ u v : ℕ, 272 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 272 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 272 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 16, by decide⟩ hs
private theorem exists_273 (hs : ¬ (∃ u v : ℕ, 273 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 273 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 273 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 32, 15, by decide⟩ hb
private theorem exists_274 (hs : ¬ (∃ u v : ℕ, 274 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 274 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 274 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 15, by decide⟩ hs
private theorem exists_275 (hs : ¬ (∃ u v : ℕ, 275 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 275 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 275 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 30, 15, by decide⟩ hb
private theorem exists_276 (hs : ¬ (∃ u v : ℕ, 276 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 276 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 276 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 33, 17, by decide⟩ hb
private theorem exists_277 (hs : ¬ (∃ u v : ℕ, 277 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 277 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 277 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 14, by decide⟩ hs
private theorem exists_278 (hs : ¬ (∃ u v : ℕ, 278 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 278 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 278 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 28, 15, by decide⟩ hb
private theorem exists_279 (hs : ¬ (∃ u v : ℕ, 279 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 279 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 279 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 33, 31, by decide⟩ hb
private theorem exists_280 (hs : ¬ (∃ u v : ℕ, 280 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 280 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 280 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 33, 17, by decide⟩ hb
private theorem exists_281 (hs : ¬ (∃ u v : ℕ, 281 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 281 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 281 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 16, by decide⟩ hs
private theorem exists_282 (hs : ¬ (∃ u v : ℕ, 282 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 282 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 282 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 32, 15, by decide⟩ hb
private theorem exists_283 (hs : ¬ (∃ u v : ℕ, 283 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 283 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 283 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 33, 31, by decide⟩ hb
private theorem exists_284 (hs : ¬ (∃ u v : ℕ, 284 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 284 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 284 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 31, 17, by decide⟩ hb
private theorem exists_285 (hs : ¬ (∃ u v : ℕ, 285 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 285 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 285 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 25, 33, by decide⟩ hb
private theorem exists_286 (hs : ¬ (∃ u v : ℕ, 286 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 286 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 286 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 33, 17, by decide⟩ hb
private theorem exists_287 (hs : ¬ (∃ u v : ℕ, 287 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 287 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 287 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 26, 33, by decide⟩ hb
private theorem exists_288 (hs : ¬ (∃ u v : ℕ, 288 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 288 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 288 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 12, by decide⟩ hs
private theorem exists_289 (hs : ¬ (∃ u v : ℕ, 289 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 289 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 289 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 17, by decide⟩ hs
private theorem exists_290 (hs : ¬ (∃ u v : ℕ, 290 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 290 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 290 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 17, by decide⟩ hs
private theorem exists_291 (hs : ¬ (∃ u v : ℕ, 291 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 291 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 291 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 34, 15, by decide⟩ hb
private theorem exists_292 (hs : ¬ (∃ u v : ℕ, 292 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 292 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 292 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 16, by decide⟩ hs
private theorem exists_293 (hs : ¬ (∃ u v : ℕ, 293 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 293 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 293 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 17, by decide⟩ hs
private theorem exists_294 (hs : ¬ (∃ u v : ℕ, 294 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 294 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 294 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 34, 15, by decide⟩ hb
private theorem exists_295 (hs : ¬ (∃ u v : ℕ, 295 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 295 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 295 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 33, 31, by decide⟩ hb
private theorem exists_296 (hs : ¬ (∃ u v : ℕ, 296 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 296 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 296 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 14, by decide⟩ hs
private theorem exists_297 (hs : ¬ (∃ u v : ℕ, 297 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 297 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 297 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 28, 15, by decide⟩ hb
private theorem exists_298 (hs : ¬ (∃ u v : ℕ, 298 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 298 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 298 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 17, by decide⟩ hs
private theorem exists_299 (hs : ¬ (∃ u v : ℕ, 299 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 299 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 299 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 34, 15, by decide⟩ hb
private theorem exists_300 (hs : ¬ (∃ u v : ℕ, 300 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 300 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 300 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 30, 97, by decide⟩ hb

private theorem block_151_175 (b : ℕ) (hlo : 151 ≤ b) (hhi : b ≤ 175) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_151 h0 h1
  · exact exists_152 h0 h1
  · exact exists_153 h0 h1
  · exact exists_154 h0 h1
  · exact exists_155 h0 h1
  · exact exists_156 h0 h1
  · exact exists_157 h0 h1
  · exact exists_158 h0 h1
  · exact exists_159 h0 h1
  · exact exists_160 h0 h1
  · exact exists_161 h0 h1
  · exact exists_162 h0 h1
  · exact exists_163 h0 h1
  · exact exists_164 h0 h1
  · exact exists_165 h0 h1
  · exact exists_166 h0 h1
  · exact exists_167 h0 h1
  · exact exists_168 h0 h1
  · exact exists_169 h0 h1
  · exact exists_170 h0 h1
  · exact exists_171 h0 h1
  · exact exists_172 h0 h1
  · exact exists_173 h0 h1
  · exact exists_174 h0 h1
  · exact exists_175 h0 h1
private theorem block_176_200 (b : ℕ) (hlo : 176 ≤ b) (hhi : b ≤ 200) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_176 h0 h1
  · exact exists_177 h0 h1
  · exact exists_178 h0 h1
  · exact exists_179 h0 h1
  · exact exists_180 h0 h1
  · exact exists_181 h0 h1
  · exact exists_182 h0 h1
  · exact exists_183 h0 h1
  · exact exists_184 h0 h1
  · exact exists_185 h0 h1
  · exact exists_186 h0 h1
  · exact exists_187 h0 h1
  · exact exists_188 h0 h1
  · exact exists_189 h0 h1
  · exact exists_190 h0 h1
  · exact exists_191 h0 h1
  · exact exists_192 h0 h1
  · exact exists_193 h0 h1
  · exact exists_194 h0 h1
  · exact exists_195 h0 h1
  · exact exists_196 h0 h1
  · exact exists_197 h0 h1
  · exact exists_198 h0 h1
  · exact exists_199 h0 h1
  · exact exists_200 h0 h1
private theorem block_201_225 (b : ℕ) (hlo : 201 ≤ b) (hhi : b ≤ 225) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_201 h0 h1
  · exact exists_202 h0 h1
  · exact exists_203 h0 h1
  · exact exists_204 h0 h1
  · exact exists_205 h0 h1
  · exact exists_206 h0 h1
  · exact exists_207 h0 h1
  · exact exists_208 h0 h1
  · exact exists_209 h0 h1
  · exact exists_210 h0 h1
  · exact exists_211 h0 h1
  · exact exists_212 h0 h1
  · exact exists_213 h0 h1
  · exact exists_214 h0 h1
  · exact exists_215 h0 h1
  · exact exists_216 h0 h1
  · exact exists_217 h0 h1
  · exact exists_218 h0 h1
  · exact exists_219 h0 h1
  · exact exists_220 h0 h1
  · exact exists_221 h0 h1
  · exact exists_222 h0 h1
  · exact exists_223 h0 h1
  · exact exists_224 h0 h1
  · exact exists_225 h0 h1
private theorem block_226_250 (b : ℕ) (hlo : 226 ≤ b) (hhi : b ≤ 250) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_226 h0 h1
  · exact exists_227 h0 h1
  · exact exists_228 h0 h1
  · exact exists_229 h0 h1
  · exact exists_230 h0 h1
  · exact exists_231 h0 h1
  · exact exists_232 h0 h1
  · exact exists_233 h0 h1
  · exact exists_234 h0 h1
  · exact exists_235 h0 h1
  · exact exists_236 h0 h1
  · exact exists_237 h0 h1
  · exact exists_238 h0 h1
  · exact exists_239 h0 h1
  · exact exists_240 h0 h1
  · exact exists_241 h0 h1
  · exact exists_242 h0 h1
  · exact exists_243 h0 h1
  · exact exists_244 h0 h1
  · exact exists_245 h0 h1
  · exact exists_246 h0 h1
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
private theorem block_251_275 (b : ℕ) (hlo : 251 ≤ b) (hhi : b ≤ 275) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_251 h0 h1
  · exact exists_252 h0 h1
  · exact exists_253 h0 h1
  · exact exists_254 h0 h1
  · exact exists_255 h0 h1
  · exact exists_256 h0 h1
  · exact exists_257 h0 h1
  · exact exists_258 h0 h1
  · exact exists_259 h0 h1
  · exact exists_260 h0 h1
  · exact exists_261 h0 h1
  · exact exists_262 h0 h1
  · exact exists_263 h0 h1
  · exact exists_264 h0 h1
  · exact exists_265 h0 h1
  · exact exists_266 h0 h1
  · exact exists_267 h0 h1
  · exact exists_268 h0 h1
  · exact exists_269 h0 h1
  · exact exists_270 h0 h1
  · exact exists_271 h0 h1
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
private theorem block_276_300 (b : ℕ) (hlo : 276 ≤ b) (hhi : b ≤ 300) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_276 h0 h1
  · exact exists_277 h0 h1
  · exact exists_278 h0 h1
  · exact exists_279 h0 h1
  · exact exists_280 h0 h1
  · exact exists_281 h0 h1
  · exact exists_282 h0 h1
  · exact exists_283 h0 h1
  · exact exists_284 h0 h1
  · exact exists_285 h0 h1
  · exact exists_286 h0 h1
  · exact exists_287 h0 h1
  · exact exists_288 h0 h1
  · exact exists_289 h0 h1
  · exact exists_290 h0 h1
  · exact exists_291 h0 h1
  · exact exists_292 h0 h1
  · exact exists_293 h0 h1
  · exact exists_294 h0 h1
  · exact exists_295 h0 h1
  · exact exists_296 h0 h1
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1

private theorem of_range (b : ℕ) (hlo : 151 ≤ b) (hN : b ≤ 300) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 176 with h176 | h176
  · exact block_151_175 b hlo (Nat.lt_succ_iff.mp h176) h0 h1
  rcases Nat.lt_or_ge b 201 with h201 | h201
  · exact block_176_200 b h176 (Nat.lt_succ_iff.mp h201) h0 h1
  rcases Nat.lt_or_ge b 226 with h226 | h226
  · exact block_201_225 b h201 (Nat.lt_succ_iff.mp h226) h0 h1
  rcases Nat.lt_or_ge b 251 with h251 | h251
  · exact block_226_250 b h226 (Nat.lt_succ_iff.mp h251) h0 h1
  rcases Nat.lt_or_ge b 276 with h276 | h276
  · exact block_251_275 b h251 (Nat.lt_succ_iff.mp h276) h0 h1
  exact block_276_300 b h276 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 150 < b → b ≤ 300 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 300 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 151 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 300
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1
