import OMAReductions.R_oeis_a283170_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H2.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a283170_R1_H2_R1_H2_R1

private theorem exists_151 (hc : ¬ (16 ∣ 151)) : ∃ a t b s : ℤ, 10 * (151 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-25 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hc : ¬ (16 ∣ 152)) : ∃ a t b s : ℤ, 10 * (152 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hc : ¬ (16 ∣ 153)) : ∃ a t b s : ℤ, 10 * (153 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hc : ¬ (16 ∣ 154)) : ∃ a t b s : ℤ, 10 * (154 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hc : ¬ (16 ∣ 155)) : ∃ a t b s : ℤ, 10 * (155 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hc : ¬ (16 ∣ 156)) : ∃ a t b s : ℤ, 10 * (156 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hc : ¬ (16 ∣ 157)) : ∃ a t b s : ℤ, 10 * (157 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hc : ¬ (16 ∣ 158)) : ∃ a t b s : ℤ, 10 * (158 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-15 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hc : ¬ (16 ∣ 159)) : ∃ a t b s : ℤ, 10 * (159 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hc : ¬ (16 ∣ 160)) : ∃ a t b s : ℤ, 10 * (160 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_161 (hc : ¬ (16 ∣ 161)) : ∃ a t b s : ℤ, 10 * (161 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hc : ¬ (16 ∣ 162)) : ∃ a t b s : ℤ, 10 * (162 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hc : ¬ (16 ∣ 163)) : ∃ a t b s : ℤ, 10 * (163 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hc : ¬ (16 ∣ 164)) : ∃ a t b s : ℤ, 10 * (164 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hc : ¬ (16 ∣ 165)) : ∃ a t b s : ℤ, 10 * (165 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hc : ¬ (16 ∣ 166)) : ∃ a t b s : ℤ, 10 * (166 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-15 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hc : ¬ (16 ∣ 167)) : ∃ a t b s : ℤ, 10 * (167 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hc : ¬ (16 ∣ 168)) : ∃ a t b s : ℤ, 10 * (168 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hc : ¬ (16 ∣ 169)) : ∃ a t b s : ℤ, 10 * (169 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hc : ¬ (16 ∣ 170)) : ∃ a t b s : ℤ, 10 * (170 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hc : ¬ (16 ∣ 171)) : ∃ a t b s : ℤ, 10 * (171 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hc : ¬ (16 ∣ 172)) : ∃ a t b s : ℤ, 10 * (172 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hc : ¬ (16 ∣ 173)) : ∃ a t b s : ℤ, 10 * (173 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hc : ¬ (16 ∣ 174)) : ∃ a t b s : ℤ, 10 * (174 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-37 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hc : ¬ (16 ∣ 175)) : ∃ a t b s : ℤ, 10 * (175 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hc : ¬ (16 ∣ 176)) : ∃ a t b s : ℤ, 10 * (176 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_177 (hc : ¬ (16 ∣ 177)) : ∃ a t b s : ℤ, 10 * (177 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), (-28 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (hc : ¬ (16 ∣ 178)) : ∃ a t b s : ℤ, 10 * (178 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hc : ¬ (16 ∣ 179)) : ∃ a t b s : ℤ, 10 * (179 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hc : ¬ (16 ∣ 180)) : ∃ a t b s : ℤ, 10 * (180 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hc : ¬ (16 ∣ 181)) : ∃ a t b s : ℤ, 10 * (181 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hc : ¬ (16 ∣ 182)) : ∃ a t b s : ℤ, 10 * (182 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-5 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hc : ¬ (16 ∣ 183)) : ∃ a t b s : ℤ, 10 * (183 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hc : ¬ (16 ∣ 184)) : ∃ a t b s : ℤ, 10 * (184 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hc : ¬ (16 ∣ 185)) : ∃ a t b s : ℤ, 10 * (185 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-35 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (hc : ¬ (16 ∣ 186)) : ∃ a t b s : ℤ, 10 * (186 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hc : ¬ (16 ∣ 187)) : ∃ a t b s : ℤ, 10 * (187 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hc : ¬ (16 ∣ 188)) : ∃ a t b s : ℤ, 10 * (188 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hc : ¬ (16 ∣ 189)) : ∃ a t b s : ℤ, 10 * (189 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-15 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (hc : ¬ (16 ∣ 190)) : ∃ a t b s : ℤ, 10 * (190 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-25 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hc : ¬ (16 ∣ 191)) : ∃ a t b s : ℤ, 10 * (191 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hc : ¬ (16 ∣ 192)) : ∃ a t b s : ℤ, 10 * (192 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_193 (hc : ¬ (16 ∣ 193)) : ∃ a t b s : ℤ, 10 * (193 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-5 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hc : ¬ (16 ∣ 194)) : ∃ a t b s : ℤ, 10 * (194 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hc : ¬ (16 ∣ 195)) : ∃ a t b s : ℤ, 10 * (195 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hc : ¬ (16 ∣ 196)) : ∃ a t b s : ℤ, 10 * (196 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hc : ¬ (16 ∣ 197)) : ∃ a t b s : ℤ, 10 * (197 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hc : ¬ (16 ∣ 198)) : ∃ a t b s : ℤ, 10 * (198 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-35 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hc : ¬ (16 ∣ 199)) : ∃ a t b s : ℤ, 10 * (199 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hc : ¬ (16 ∣ 200)) : ∃ a t b s : ℤ, 10 * (200 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), (-12 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (hc : ¬ (16 ∣ 201)) : ∃ a t b s : ℤ, 10 * (201 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (hc : ¬ (16 ∣ 202)) : ∃ a t b s : ℤ, 10 * (202 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hc : ¬ (16 ∣ 203)) : ∃ a t b s : ℤ, 10 * (203 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hc : ¬ (16 ∣ 204)) : ∃ a t b s : ℤ, 10 * (204 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hc : ¬ (16 ∣ 205)) : ∃ a t b s : ℤ, 10 * (205 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (hc : ¬ (16 ∣ 206)) : ∃ a t b s : ℤ, 10 * (206 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-25 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hc : ¬ (16 ∣ 207)) : ∃ a t b s : ℤ, 10 * (207 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hc : ¬ (16 ∣ 208)) : ∃ a t b s : ℤ, 10 * (208 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_209 (hc : ¬ (16 ∣ 209)) : ∃ a t b s : ℤ, 10 * (209 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hc : ¬ (16 ∣ 210)) : ∃ a t b s : ℤ, 10 * (210 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hc : ¬ (16 ∣ 211)) : ∃ a t b s : ℤ, 10 * (211 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hc : ¬ (16 ∣ 212)) : ∃ a t b s : ℤ, 10 * (212 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hc : ¬ (16 ∣ 213)) : ∃ a t b s : ℤ, 10 * (213 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (hc : ¬ (16 ∣ 214)) : ∃ a t b s : ℤ, 10 * (214 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-35 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hc : ¬ (16 ∣ 215)) : ∃ a t b s : ℤ, 10 * (215 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hc : ¬ (16 ∣ 216)) : ∃ a t b s : ℤ, 10 * (216 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (hc : ¬ (16 ∣ 217)) : ∃ a t b s : ℤ, 10 * (217 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hc : ¬ (16 ∣ 218)) : ∃ a t b s : ℤ, 10 * (218 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hc : ¬ (16 ∣ 219)) : ∃ a t b s : ℤ, 10 * (219 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-35 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hc : ¬ (16 ∣ 220)) : ∃ a t b s : ℤ, 10 * (220 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hc : ¬ (16 ∣ 221)) : ∃ a t b s : ℤ, 10 * (221 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hc : ¬ (16 ∣ 222)) : ∃ a t b s : ℤ, 10 * (222 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-35 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hc : ¬ (16 ∣ 223)) : ∃ a t b s : ℤ, 10 * (223 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hc : ¬ (16 ∣ 224)) : ∃ a t b s : ℤ, 10 * (224 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_225 (hc : ¬ (16 ∣ 225)) : ∃ a t b s : ℤ, 10 * (225 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (hc : ¬ (16 ∣ 226)) : ∃ a t b s : ℤ, 10 * (226 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hc : ¬ (16 ∣ 227)) : ∃ a t b s : ℤ, 10 * (227 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hc : ¬ (16 ∣ 228)) : ∃ a t b s : ℤ, 10 * (228 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), (-42 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hc : ¬ (16 ∣ 229)) : ∃ a t b s : ℤ, 10 * (229 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hc : ¬ (16 ∣ 230)) : ∃ a t b s : ℤ, 10 * (230 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-37 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hc : ¬ (16 ∣ 231)) : ∃ a t b s : ℤ, 10 * (231 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-5 : ℤ), (-15 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hc : ¬ (16 ∣ 232)) : ∃ a t b s : ℤ, 10 * (232 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-32 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (hc : ¬ (16 ∣ 233)) : ∃ a t b s : ℤ, 10 * (233 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hc : ¬ (16 ∣ 234)) : ∃ a t b s : ℤ, 10 * (234 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hc : ¬ (16 ∣ 235)) : ∃ a t b s : ℤ, 10 * (235 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hc : ¬ (16 ∣ 236)) : ∃ a t b s : ℤ, 10 * (236 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hc : ¬ (16 ∣ 237)) : ∃ a t b s : ℤ, 10 * (237 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-32 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (hc : ¬ (16 ∣ 238)) : ∃ a t b s : ℤ, 10 * (238 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-47 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hc : ¬ (16 ∣ 239)) : ∃ a t b s : ℤ, 10 * (239 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hc : ¬ (16 ∣ 240)) : ∃ a t b s : ℤ, 10 * (240 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_241 (hc : ¬ (16 ∣ 241)) : ∃ a t b s : ℤ, 10 * (241 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hc : ¬ (16 ∣ 242)) : ∃ a t b s : ℤ, 10 * (242 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hc : ¬ (16 ∣ 243)) : ∃ a t b s : ℤ, 10 * (243 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hc : ¬ (16 ∣ 244)) : ∃ a t b s : ℤ, 10 * (244 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), (-38 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hc : ¬ (16 ∣ 245)) : ∃ a t b s : ℤ, 10 * (245 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hc : ¬ (16 ∣ 246)) : ∃ a t b s : ℤ, 10 * (246 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (hc : ¬ (16 ∣ 247)) : ∃ a t b s : ℤ, 10 * (247 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hc : ¬ (16 ∣ 248)) : ∃ a t b s : ℤ, 10 * (248 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-28 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hc : ¬ (16 ∣ 249)) : ∃ a t b s : ℤ, 10 * (249 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hc : ¬ (16 ∣ 250)) : ∃ a t b s : ℤ, 10 * (250 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hc : ¬ (16 ∣ 251)) : ∃ a t b s : ℤ, 10 * (251 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hc : ¬ (16 ∣ 252)) : ∃ a t b s : ℤ, 10 * (252 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hc : ¬ (16 ∣ 253)) : ∃ a t b s : ℤ, 10 * (253 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (hc : ¬ (16 ∣ 254)) : ∃ a t b s : ℤ, 10 * (254 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hc : ¬ (16 ∣ 255)) : ∃ a t b s : ℤ, 10 * (255 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hc : ¬ (16 ∣ 256)) : ∃ a t b s : ℤ, 10 * (256 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_257 (hc : ¬ (16 ∣ 257)) : ∃ a t b s : ℤ, 10 * (257 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hc : ¬ (16 ∣ 258)) : ∃ a t b s : ℤ, 10 * (258 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hc : ¬ (16 ∣ 259)) : ∃ a t b s : ℤ, 10 * (259 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hc : ¬ (16 ∣ 260)) : ∃ a t b s : ℤ, 10 * (260 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-2 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hc : ¬ (16 ∣ 261)) : ∃ a t b s : ℤ, 10 * (261 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (hc : ¬ (16 ∣ 262)) : ∃ a t b s : ℤ, 10 * (262 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hc : ¬ (16 ∣ 263)) : ∃ a t b s : ℤ, 10 * (263 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hc : ¬ (16 ∣ 264)) : ∃ a t b s : ℤ, 10 * (264 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-32 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (hc : ¬ (16 ∣ 265)) : ∃ a t b s : ℤ, 10 * (265 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (hc : ¬ (16 ∣ 266)) : ∃ a t b s : ℤ, 10 * (266 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hc : ¬ (16 ∣ 267)) : ∃ a t b s : ℤ, 10 * (267 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hc : ¬ (16 ∣ 268)) : ∃ a t b s : ℤ, 10 * (268 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-22 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hc : ¬ (16 ∣ 269)) : ∃ a t b s : ℤ, 10 * (269 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hc : ¬ (16 ∣ 270)) : ∃ a t b s : ℤ, 10 * (270 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (hc : ¬ (16 ∣ 271)) : ∃ a t b s : ℤ, 10 * (271 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hc : ¬ (16 ∣ 272)) : ∃ a t b s : ℤ, 10 * (272 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_273 (hc : ¬ (16 ∣ 273)) : ∃ a t b s : ℤ, 10 * (273 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (hc : ¬ (16 ∣ 274)) : ∃ a t b s : ℤ, 10 * (274 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hc : ¬ (16 ∣ 275)) : ∃ a t b s : ℤ, 10 * (275 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hc : ¬ (16 ∣ 276)) : ∃ a t b s : ℤ, 10 * (276 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-38 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (hc : ¬ (16 ∣ 277)) : ∃ a t b s : ℤ, 10 * (277 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hc : ¬ (16 ∣ 278)) : ∃ a t b s : ℤ, 10 * (278 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hc : ¬ (16 ∣ 279)) : ∃ a t b s : ℤ, 10 * (279 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hc : ¬ (16 ∣ 280)) : ∃ a t b s : ℤ, 10 * (280 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-12 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hc : ¬ (16 ∣ 281)) : ∃ a t b s : ℤ, 10 * (281 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hc : ¬ (16 ∣ 282)) : ∃ a t b s : ℤ, 10 * (282 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (hc : ¬ (16 ∣ 283)) : ∃ a t b s : ℤ, 10 * (283 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hc : ¬ (16 ∣ 284)) : ∃ a t b s : ℤ, 10 * (284 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-38 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hc : ¬ (16 ∣ 285)) : ∃ a t b s : ℤ, 10 * (285 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (hc : ¬ (16 ∣ 286)) : ∃ a t b s : ℤ, 10 * (286 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hc : ¬ (16 ∣ 287)) : ∃ a t b s : ℤ, 10 * (287 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hc : ¬ (16 ∣ 288)) : ∃ a t b s : ℤ, 10 * (288 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_289 (hc : ¬ (16 ∣ 289)) : ∃ a t b s : ℤ, 10 * (289 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (hc : ¬ (16 ∣ 290)) : ∃ a t b s : ℤ, 10 * (290 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-32 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hc : ¬ (16 ∣ 291)) : ∃ a t b s : ℤ, 10 * (291 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hc : ¬ (16 ∣ 292)) : ∃ a t b s : ℤ, 10 * (292 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hc : ¬ (16 ∣ 293)) : ∃ a t b s : ℤ, 10 * (293 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-23 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hc : ¬ (16 ∣ 294)) : ∃ a t b s : ℤ, 10 * (294 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hc : ¬ (16 ∣ 295)) : ∃ a t b s : ℤ, 10 * (295 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hc : ¬ (16 ∣ 296)) : ∃ a t b s : ℤ, 10 * (296 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-8 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hc : ¬ (16 ∣ 297)) : ∃ a t b s : ℤ, 10 * (297 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (hc : ¬ (16 ∣ 298)) : ∃ a t b s : ℤ, 10 * (298 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-23 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hc : ¬ (16 ∣ 299)) : ∃ a t b s : ℤ, 10 * (299 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hc : ¬ (16 ∣ 300)) : ∃ a t b s : ℤ, 10 * (300 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-38 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_151 h0
  · exact exists_152 h0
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
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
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
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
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
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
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
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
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
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0
  exact block_276_300 n h276 hN h0

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop := ∀ n : ℕ, 300 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H2_R1_H2_R1
