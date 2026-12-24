import OMAReductions.R_oeis_a283617_R1_H4_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283617.R1.H4.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a283617_R1_H4_R1_H2_R1

private theorem exists_151 (hc : 151%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=151) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=151) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=151 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_152 (hc : 152%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=152) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=152) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=152 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_153 (hc : 153%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=153) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=153) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=153 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_154 (hc : 154%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=154) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=154) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=154 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_155 (hc : 155%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=155) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=155) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=155 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_156 (hc : 156%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=156) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=156) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=156 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_157 (hc : 157%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=157) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=157) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=157 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_158 (hc : 158%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=158) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=158) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=158 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-3 : ℤ), (-8 : ℤ), 9, 2, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hc : 159%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=159) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=159) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=159 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_160 (hc : 160%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=160) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=160) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=160 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_161 (hc : 161%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=161) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=161) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=161 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_162 (hc : 162%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=162) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=162) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=162 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_163 (hc : 163%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=163) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=163) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=163 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_164 (hc : 164%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=164) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=164) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=164 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_165 (hc : 165%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=165) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=165) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=165 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_166 (hc : 166%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=166) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=166) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=166 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_167 (hc : 167%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=167) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=167) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=167 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_168 (hc : 168%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=168) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=168) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=168 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_169 (hc : 169%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=169) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=169) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=169 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_170 (hc : 170%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=170) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=170) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=170 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_171 (hc : 171%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=171) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=171) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=171 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_172 (hc : 172%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=172) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=172) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=172 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_173 (hc : 173%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=173) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=173) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=173 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_174 (hc : 174%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=174) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=174) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=174 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 13, by norm_num, by norm_num⟩ h5
private theorem exists_175 (hc : 175%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=175) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=175) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=175 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_176 (hc : 176%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=176) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=176) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=176 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_177 (hc : 177%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=177) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=177) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=177 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_178 (hc : 178%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=178) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=178) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=178 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_179 (hc : 179%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=179) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=179) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=179 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_180 (hc : 180%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=180) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=180) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=180 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_181 (hc : 181%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=181) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=181) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=181 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_182 (hc : 182%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=182) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=182) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=182 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_183 (hc : 183%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=183) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=183) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=183 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_184 (hc : 184%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=184) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=184) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=184 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_185 (hc : 185%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=185) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=185) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=185 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_186 (hc : 186%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=186) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=186) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=186 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_187 (hc : 187%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=187) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=187) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=187 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_188 (hc : 188%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=188) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=188) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=188 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_189 (hc : 189%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=189) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=189) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=189 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_190 (hc : 190%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=190) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=190) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=190 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 10, by norm_num, by norm_num⟩ h10
private theorem exists_191 (hc : 191%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=191) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=191) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=191 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_192 (hc : 192%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=192) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=192) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=192 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_193 (hc : 193%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=193) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=193) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=193 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_194 (hc : 194%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=194) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=194) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=194 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_195 (hc : 195%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=195) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=195) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=195 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_196 (hc : 196%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=196) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=196) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=196 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_197 (hc : 197%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=197) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=197) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=197 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_198 (hc : 198%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=198) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=198) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=198 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_199 (hc : 199%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=199) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=199) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=199 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_200 (hc : 200%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=200) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=200) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=200 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_201 (hc : 201%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=201) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=201) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=201 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_202 (hc : 202%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=202) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=202) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=202 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_203 (hc : 203%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=203) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=203) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=203 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_204 (hc : 204%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=204) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=204) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=204 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_205 (hc : 205%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=205) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=205) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=205 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_206 (hc : 206%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=206) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=206) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=206 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 9, by norm_num, by norm_num⟩ h5
private theorem exists_207 (hc : 207%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=207) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=207) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=207 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_208 (hc : 208%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=208) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=208) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=208 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_209 (hc : 209%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=209) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=209) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=209 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_210 (hc : 210%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=210) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=210) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=210 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_211 (hc : 211%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=211) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=211) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=211 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_212 (hc : 212%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=212) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=212) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=212 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_213 (hc : 213%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=213) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=213) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=213 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_214 (hc : 214%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=214) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=214) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=214 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_215 (hc : 215%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=215) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=215) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=215 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_216 (hc : 216%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=216) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=216) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=216 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_217 (hc : 217%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=217) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=217) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=217 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_218 (hc : 218%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=218) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=218) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=218 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_219 (hc : 219%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=219) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=219) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=219 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_220 (hc : 220%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=220) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=220) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=220 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_221 (hc : 221%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=221) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=221) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=221 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_222 (hc : 222%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=222) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=222) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=222 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-13 : ℤ), (-1 : ℤ), 4, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hc : 223%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=223) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=223) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=223 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_224 (hc : 224%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=224) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=224) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=224 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_225 (hc : 225%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=225) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=225) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=225 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_226 (hc : 226%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=226) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=226) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=226 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_227 (hc : 227%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=227) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=227) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=227 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_228 (hc : 228%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=228) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=228) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=228 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_229 (hc : 229%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=229) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=229) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=229 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_230 (hc : 230%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=230) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=230) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=230 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_231 (hc : 231%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=231) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=231) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=231 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_232 (hc : 232%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=232) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=232) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=232 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_233 (hc : 233%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=233) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=233) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=233 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_234 (hc : 234%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=234) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=234) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=234 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_235 (hc : 235%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=235) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=235) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=235 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_236 (hc : 236%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=236) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=236) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=236 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_237 (hc : 237%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=237) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=237) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=237 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_238 (hc : 238%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=238) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=238) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=238 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-11 : ℤ), (-8 : ℤ), (-7 : ℤ), 2, (-26 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hc : 239%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=239) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=239) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=239 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_240 (hc : 240%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=240) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=240) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=240 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_241 (hc : 241%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=241) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=241) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=241 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_242 (hc : 242%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=242) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=242) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=242 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_243 (hc : 243%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=243) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=243) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=243 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_244 (hc : 244%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=244) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=244) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=244 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_245 (hc : 245%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=245) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=245) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=245 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_246 (hc : 246%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=246) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=246) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=246 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_247 (hc : 247%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=247) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=247) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=247 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_248 (hc : 248%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=248) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=248) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=248 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_249 (hc : 249%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=249) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=249) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=249 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_250 (hc : 250%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=250) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=250) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=250 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_251 (hc : 251%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=251) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=251) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=251 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_252 (hc : 252%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=252) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=252) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=252 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_253 (hc : 253%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=253) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=253) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=253 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_254 (hc : 254%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=254) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=254) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=254 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨7, 3, by norm_num, by norm_num⟩ h5
private theorem exists_255 (hc : 255%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=255) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=255) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=255 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_256 (hc : 256%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=256) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=256) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=256 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_257 (hc : 257%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=257) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=257) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=257 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_258 (hc : 258%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=258) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=258) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=258 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_259 (hc : 259%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=259) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=259) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=259 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_260 (hc : 260%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=260) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=260) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=260 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_261 (hc : 261%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=261) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=261) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=261 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_262 (hc : 262%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=262) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=262) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=262 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_263 (hc : 263%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=263) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=263) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=263 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_264 (hc : 264%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=264) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=264) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=264 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_265 (hc : 265%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=265) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=265) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=265 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_266 (hc : 266%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=266) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=266) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=266 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_267 (hc : 267%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=267) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=267) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=267 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_268 (hc : 268%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=268) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=268) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=268 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_269 (hc : 269%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=269) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=269) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=269 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_270 (hc : 270%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=270) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=270) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=270 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 15, by norm_num, by norm_num⟩ h5
private theorem exists_271 (hc : 271%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=271) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=271) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=271 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_272 (hc : 272%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=272) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=272) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=272 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_273 (hc : 273%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=273) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=273) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=273 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_274 (hc : 274%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=274) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=274) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=274 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_275 (hc : 275%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=275) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=275) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=275 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_276 (hc : 276%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=276) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=276) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=276 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_277 (hc : 277%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=277) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=277) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=277 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_278 (hc : 278%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=278) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=278) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=278 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_279 (hc : 279%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=279) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=279) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=279 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_280 (hc : 280%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=280) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=280) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=280 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_281 (hc : 281%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=281) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=281) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=281 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_282 (hc : 282%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=282) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=282) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=282 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_283 (hc : 283%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=283) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=283) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=283 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_284 (hc : 284%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=284) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=284) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=284 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_285 (hc : 285%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=285) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=285) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=285 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_286 (hc : 286%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=286) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=286) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=286 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 14, by norm_num, by norm_num⟩ h10
private theorem exists_287 (hc : 287%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=287) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=287) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=287 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_288 (hc : 288%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=288) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=288) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=288 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_289 (hc : 289%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=289) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=289) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=289 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_290 (hc : 290%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=290) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=290) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=290 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_291 (hc : 291%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=291) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=291) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=291 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_292 (hc : 292%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=292) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=292) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=292 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_293 (hc : 293%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=293) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=293) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=293 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_294 (hc : 294%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=294) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=294) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=294 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_295 (hc : 295%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=295) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=295) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=295 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_296 (hc : 296%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=296) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=296) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=296 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_297 (hc : 297%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=297) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=297) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=297 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_298 (hc : 298%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=298) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=298) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=298 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_299 (hc : 299%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=299) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=299) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=299 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_300 (hc : 300%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=300) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=300) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=300 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : n%16=14) (h1 : (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n)) (h2 : (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n)) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

def H2 : Prop := ∀ n : ℕ, 300 < n → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a283617_R1_H4_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a283617_R1_H4_R1_H2_R1
