import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_151 (hpos : 0<151) (h4 : ¬4∣151) (hc : (∀ u v : ℕ, 0<u → 151≠u^2+v^2 ∧ 151≠2*u^2+v^2 ∧ 151≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 151 w x y z :=
  ⟨2, 11, 5, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨133, by norm_num⟩⟩⟩
private theorem exists_152 (hpos : 0<152) (h4 : ¬4∣152) (hc : (∀ u v : ℕ, 0<u → 152≠u^2+v^2 ∧ 152≠2*u^2+v^2 ∧ 152≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 152 w x y z :=
  absurd (by decide) h4
private theorem exists_153 (hpos : 0<153) (h4 : ¬4∣153) (hc : (∀ u v : ℕ, 0<u → 153≠u^2+v^2 ∧ 153≠2*u^2+v^2 ∧ 153≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 153 w x y z :=
  have h := hc 3 12 (by decide)
  absurd rfl (h.1 : 153≠1*3^2+12^2)
private theorem exists_154 (hpos : 0<154) (h4 : ¬4∣154) (hc : (∀ u v : ℕ, 0<u → 154≠u^2+v^2 ∧ 154≠2*u^2+v^2 ∧ 154≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 154 w x y z :=
  ⟨1, 12, 0, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨18, by norm_num⟩⟩⟩
private theorem exists_155 (hpos : 0<155) (h4 : ¬4∣155) (hc : (∀ u v : ℕ, 0<u → 155≠u^2+v^2 ∧ 155≠2*u^2+v^2 ∧ 155≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 155 w x y z :=
  ⟨1, 12, 1, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨42, by norm_num⟩⟩⟩
private theorem exists_156 (hpos : 0<156) (h4 : ¬4∣156) (hc : (∀ u v : ℕ, 0<u → 156≠u^2+v^2 ∧ 156≠2*u^2+v^2 ∧ 156≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 156 w x y z :=
  absurd (by decide) h4
private theorem exists_157 (hpos : 0<157) (h4 : ¬4∣157) (hc : (∀ u v : ℕ, 0<u → 157≠u^2+v^2 ∧ 157≠2*u^2+v^2 ∧ 157≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 157 w x y z :=
  have h := hc 6 11 (by decide)
  absurd rfl (h.1 : 157≠1*6^2+11^2)
private theorem exists_158 (hpos : 0<158) (h4 : ¬4∣158) (hc : (∀ u v : ℕ, 0<u → 158≠u^2+v^2 ∧ 158≠2*u^2+v^2 ∧ 158≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 158 w x y z :=
  ⟨1, 11, 0, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨29, by norm_num⟩⟩⟩
private theorem exists_159 (hpos : 0<159) (h4 : ¬4∣159) (hc : (∀ u v : ℕ, 0<u → 159≠u^2+v^2 ∧ 159≠2*u^2+v^2 ∧ 159≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 159 w x y z :=
  ⟨2, 7, 9, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨429, by norm_num⟩⟩⟩
private theorem exists_160 (hpos : 0<160) (h4 : ¬4∣160) (hc : (∀ u v : ℕ, 0<u → 160≠u^2+v^2 ∧ 160≠2*u^2+v^2 ∧ 160≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 160 w x y z :=
  absurd (by decide) h4
private theorem exists_161 (hpos : 0<161) (h4 : ¬4∣161) (hc : (∀ u v : ℕ, 0<u → 161≠u^2+v^2 ∧ 161≠2*u^2+v^2 ∧ 161≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 161 w x y z :=
  have h := hc 4 9 (by decide)
  absurd rfl (h.2.2 : 161≠5*4^2+9^2)
private theorem exists_162 (hpos : 0<162) (h4 : ¬4∣162) (hc : (∀ u v : ℕ, 0<u → 162≠u^2+v^2 ∧ 162≠2*u^2+v^2 ∧ 162≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 162 w x y z :=
  have h := hc 3 12 (by decide)
  absurd rfl (h.2.1 : 162≠2*3^2+12^2)
private theorem exists_163 (hpos : 0<163) (h4 : ¬4∣163) (hc : (∀ u v : ℕ, 0<u → 163≠u^2+v^2 ∧ 163≠2*u^2+v^2 ∧ 163≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 163 w x y z :=
  have h := hc 9 1 (by decide)
  absurd rfl (h.2.1 : 163≠2*9^2+1^2)
private theorem exists_164 (hpos : 0<164) (h4 : ¬4∣164) (hc : (∀ u v : ℕ, 0<u → 164≠u^2+v^2 ∧ 164≠2*u^2+v^2 ∧ 164≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 164 w x y z :=
  absurd (by decide) h4
private theorem exists_165 (hpos : 0<165) (h4 : ¬4∣165) (hc : (∀ u v : ℕ, 0<u → 165≠u^2+v^2 ∧ 165≠2*u^2+v^2 ∧ 165≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 165 w x y z :=
  ⟨1, 12, 2, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨92, by norm_num⟩⟩⟩
private theorem exists_166 (hpos : 0<166) (h4 : ¬4∣166) (hc : (∀ u v : ℕ, 0<u → 166≠u^2+v^2 ∧ 166≠2*u^2+v^2 ∧ 166≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 166 w x y z :=
  have h := hc 3 11 (by decide)
  absurd rfl (h.2.2 : 166≠5*3^2+11^2)
private theorem exists_167 (hpos : 0<167) (h4 : ¬4∣167) (hc : (∀ u v : ℕ, 0<u → 167≠u^2+v^2 ∧ 167≠2*u^2+v^2 ∧ 167≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 167 w x y z :=
  ⟨1, 9, 2, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨171, by norm_num⟩⟩⟩
private theorem exists_168 (hpos : 0<168) (h4 : ¬4∣168) (hc : (∀ u v : ℕ, 0<u → 168≠u^2+v^2 ∧ 168≠2*u^2+v^2 ∧ 168≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 168 w x y z :=
  absurd (by decide) h4
private theorem exists_169 (hpos : 0<169) (h4 : ¬4∣169) (hc : (∀ u v : ℕ, 0<u → 169≠u^2+v^2 ∧ 169≠2*u^2+v^2 ∧ 169≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 169 w x y z :=
  have h := hc 5 12 (by decide)
  absurd rfl (h.1 : 169≠1*5^2+12^2)
private theorem exists_170 (hpos : 0<170) (h4 : ¬4∣170) (hc : (∀ u v : ℕ, 0<u → 170≠u^2+v^2 ∧ 170≠2*u^2+v^2 ∧ 170≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 170 w x y z :=
  have h := hc 1 13 (by decide)
  absurd rfl (h.1 : 170≠1*1^2+13^2)
private theorem exists_171 (hpos : 0<171) (h4 : ¬4∣171) (hc : (∀ u v : ℕ, 0<u → 171≠u^2+v^2 ∧ 171≠2*u^2+v^2 ∧ 171≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 171 w x y z :=
  have h := hc 1 13 (by decide)
  absurd rfl (h.2.1 : 171≠2*1^2+13^2)
private theorem exists_172 (hpos : 0<172) (h4 : ¬4∣172) (hc : (∀ u v : ℕ, 0<u → 172≠u^2+v^2 ∧ 172≠2*u^2+v^2 ∧ 172≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 172 w x y z :=
  absurd (by decide) h4
private theorem exists_173 (hpos : 0<173) (h4 : ¬4∣173) (hc : (∀ u v : ℕ, 0<u → 173≠u^2+v^2 ∧ 173≠2*u^2+v^2 ∧ 173≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 173 w x y z :=
  have h := hc 2 13 (by decide)
  absurd rfl (h.1 : 173≠1*2^2+13^2)
private theorem exists_174 (hpos : 0<174) (h4 : ¬4∣174) (hc : (∀ u v : ℕ, 0<u → 174≠u^2+v^2 ∧ 174≠2*u^2+v^2 ∧ 174≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 174 w x y z :=
  have h := hc 1 13 (by decide)
  absurd rfl (h.2.2 : 174≠5*1^2+13^2)
private theorem exists_175 (hpos : 0<175) (h4 : ¬4∣175) (hc : (∀ u v : ℕ, 0<u → 175≠u^2+v^2 ∧ 175≠2*u^2+v^2 ∧ 175≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 175 w x y z :=
  ⟨2, 7, 11, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨199, by norm_num⟩⟩⟩
private theorem exists_176 (hpos : 0<176) (h4 : ¬4∣176) (hc : (∀ u v : ℕ, 0<u → 176≠u^2+v^2 ∧ 176≠2*u^2+v^2 ∧ 176≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 176 w x y z :=
  absurd (by decide) h4
private theorem exists_177 (hpos : 0<177) (h4 : ¬4∣177) (hc : (∀ u v : ℕ, 0<u → 177≠u^2+v^2 ∧ 177≠2*u^2+v^2 ∧ 177≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 177 w x y z :=
  have h := hc 2 13 (by decide)
  absurd rfl (h.2.1 : 177≠2*2^2+13^2)
private theorem exists_178 (hpos : 0<178) (h4 : ¬4∣178) (hc : (∀ u v : ℕ, 0<u → 178≠u^2+v^2 ∧ 178≠2*u^2+v^2 ∧ 178≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 178 w x y z :=
  have h := hc 3 13 (by decide)
  absurd rfl (h.1 : 178≠1*3^2+13^2)
private theorem exists_179 (hpos : 0<179) (h4 : ¬4∣179) (hc : (∀ u v : ℕ, 0<u → 179≠u^2+v^2 ∧ 179≠2*u^2+v^2 ∧ 179≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 179 w x y z :=
  have h := hc 7 9 (by decide)
  absurd rfl (h.2.1 : 179≠2*7^2+9^2)
private theorem exists_180 (hpos : 0<180) (h4 : ¬4∣180) (hc : (∀ u v : ℕ, 0<u → 180≠u^2+v^2 ∧ 180≠2*u^2+v^2 ∧ 180≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 180 w x y z :=
  absurd (by decide) h4
private theorem exists_181 (hpos : 0<181) (h4 : ¬4∣181) (hc : (∀ u v : ℕ, 0<u → 181≠u^2+v^2 ∧ 181≠2*u^2+v^2 ∧ 181≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 181 w x y z :=
  have h := hc 6 1 (by decide)
  absurd rfl (h.2.2 : 181≠5*6^2+1^2)
private theorem exists_182 (hpos : 0<182) (h4 : ¬4∣182) (hc : (∀ u v : ℕ, 0<u → 182≠u^2+v^2 ∧ 182≠2*u^2+v^2 ∧ 182≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 182 w x y z :=
  ⟨2, 5, 12, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨350, by norm_num⟩⟩⟩
private theorem exists_183 (hpos : 0<183) (h4 : ¬4∣183) (hc : (∀ u v : ℕ, 0<u → 183≠u^2+v^2 ∧ 183≠2*u^2+v^2 ∧ 183≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 183 w x y z :=
  ⟨3, 7, 10, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨479, by norm_num⟩⟩⟩
private theorem exists_184 (hpos : 0<184) (h4 : ¬4∣184) (hc : (∀ u v : ℕ, 0<u → 184≠u^2+v^2 ∧ 184≠2*u^2+v^2 ∧ 184≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 184 w x y z :=
  absurd (by decide) h4
private theorem exists_185 (hpos : 0<185) (h4 : ¬4∣185) (hc : (∀ u v : ℕ, 0<u → 185≠u^2+v^2 ∧ 185≠2*u^2+v^2 ∧ 185≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 185 w x y z :=
  have h := hc 4 13 (by decide)
  absurd rfl (h.1 : 185≠1*4^2+13^2)
private theorem exists_186 (hpos : 0<186) (h4 : ¬4∣186) (hc : (∀ u v : ℕ, 0<u → 186≠u^2+v^2 ∧ 186≠2*u^2+v^2 ∧ 186≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 186 w x y z :=
  ⟨1, 5, 4, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨435, by norm_num⟩⟩⟩
private theorem exists_187 (hpos : 0<187) (h4 : ¬4∣187) (hc : (∀ u v : ℕ, 0<u → 187≠u^2+v^2 ∧ 187≠2*u^2+v^2 ∧ 187≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 187 w x y z :=
  have h := hc 3 13 (by decide)
  absurd rfl (h.2.1 : 187≠2*3^2+13^2)
private theorem exists_188 (hpos : 0<188) (h4 : ¬4∣188) (hc : (∀ u v : ℕ, 0<u → 188≠u^2+v^2 ∧ 188≠2*u^2+v^2 ∧ 188≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 188 w x y z :=
  absurd (by decide) h4
private theorem exists_189 (hpos : 0<189) (h4 : ¬4∣189) (hc : (∀ u v : ℕ, 0<u → 189≠u^2+v^2 ∧ 189≠2*u^2+v^2 ∧ 189≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 189 w x y z :=
  have h := hc 2 13 (by decide)
  absurd rfl (h.2.2 : 189≠5*2^2+13^2)
private theorem exists_190 (hpos : 0<190) (h4 : ¬4∣190) (hc : (∀ u v : ℕ, 0<u → 190≠u^2+v^2 ∧ 190≠2*u^2+v^2 ∧ 190≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 190 w x y z :=
  ⟨3, 8, 9, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨516, by norm_num⟩⟩⟩
private theorem exists_191 (hpos : 0<191) (h4 : ¬4∣191) (hc : (∀ u v : ℕ, 0<u → 191≠u^2+v^2 ∧ 191≠2*u^2+v^2 ∧ 191≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 191 w x y z :=
  ⟨2, 9, 5, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨423, by norm_num⟩⟩⟩
private theorem exists_192 (hpos : 0<192) (h4 : ¬4∣192) (hc : (∀ u v : ℕ, 0<u → 192≠u^2+v^2 ∧ 192≠2*u^2+v^2 ∧ 192≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 192 w x y z :=
  absurd (by decide) h4
private theorem exists_193 (hpos : 0<193) (h4 : ¬4∣193) (hc : (∀ u v : ℕ, 0<u → 193≠u^2+v^2 ∧ 193≠2*u^2+v^2 ∧ 193≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 193 w x y z :=
  have h := hc 6 11 (by decide)
  absurd rfl (h.2.1 : 193≠2*6^2+11^2)
private theorem exists_194 (hpos : 0<194) (h4 : ¬4∣194) (hc : (∀ u v : ℕ, 0<u → 194≠u^2+v^2 ∧ 194≠2*u^2+v^2 ∧ 194≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 194 w x y z :=
  have h := hc 5 13 (by decide)
  absurd rfl (h.1 : 194≠1*5^2+13^2)
private theorem exists_195 (hpos : 0<195) (h4 : ¬4∣195) (hc : (∀ u v : ℕ, 0<u → 195≠u^2+v^2 ∧ 195≠2*u^2+v^2 ∧ 195≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 195 w x y z :=
  ⟨1, 12, 5, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨262, by norm_num⟩⟩⟩
private theorem exists_196 (hpos : 0<196) (h4 : ¬4∣196) (hc : (∀ u v : ℕ, 0<u → 196≠u^2+v^2 ∧ 196≠2*u^2+v^2 ∧ 196≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 196 w x y z :=
  absurd (by decide) h4
private theorem exists_197 (hpos : 0<197) (h4 : ¬4∣197) (hc : (∀ u v : ℕ, 0<u → 197≠u^2+v^2 ∧ 197≠2*u^2+v^2 ∧ 197≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 197 w x y z :=
  have h := hc 1 14 (by decide)
  absurd rfl (h.1 : 197≠1*1^2+14^2)
private theorem exists_198 (hpos : 0<198) (h4 : ¬4∣198) (hc : (∀ u v : ℕ, 0<u → 198≠u^2+v^2 ∧ 198≠2*u^2+v^2 ∧ 198≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 198 w x y z :=
  have h := hc 1 14 (by decide)
  absurd rfl (h.2.1 : 198≠2*1^2+14^2)
private theorem exists_199 (hpos : 0<199) (h4 : ¬4∣199) (hc : (∀ u v : ℕ, 0<u → 199≠u^2+v^2 ∧ 199≠2*u^2+v^2 ∧ 199≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 199 w x y z :=
  ⟨2, 1, 5, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨593, by norm_num⟩⟩⟩
private theorem exists_200 (hpos : 0<200) (h4 : ¬4∣200) (hc : (∀ u v : ℕ, 0<u → 200≠u^2+v^2 ∧ 200≠2*u^2+v^2 ∧ 200≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 200 w x y z :=
  absurd (by decide) h4
private theorem exists_201 (hpos : 0<201) (h4 : ¬4∣201) (hc : (∀ u v : ℕ, 0<u → 201≠u^2+v^2 ∧ 201≠2*u^2+v^2 ∧ 201≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 201 w x y z :=
  have h := hc 1 14 (by decide)
  absurd rfl (h.2.2 : 201≠5*1^2+14^2)
private theorem exists_202 (hpos : 0<202) (h4 : ¬4∣202) (hc : (∀ u v : ℕ, 0<u → 202≠u^2+v^2 ∧ 202≠2*u^2+v^2 ∧ 202≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 202 w x y z :=
  have h := hc 9 11 (by decide)
  absurd rfl (h.1 : 202≠1*9^2+11^2)
private theorem exists_203 (hpos : 0<203) (h4 : ¬4∣203) (hc : (∀ u v : ℕ, 0<u → 203≠u^2+v^2 ∧ 203≠2*u^2+v^2 ∧ 203≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 203 w x y z :=
  ⟨3, 8, 9, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨594, by norm_num⟩⟩⟩
private theorem exists_204 (hpos : 0<204) (h4 : ¬4∣204) (hc : (∀ u v : ℕ, 0<u → 204≠u^2+v^2 ∧ 204≠2*u^2+v^2 ∧ 204≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 204 w x y z :=
  absurd (by decide) h4
private theorem exists_205 (hpos : 0<205) (h4 : ¬4∣205) (hc : (∀ u v : ℕ, 0<u → 205≠u^2+v^2 ∧ 205≠2*u^2+v^2 ∧ 205≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 205 w x y z :=
  have h := hc 3 14 (by decide)
  absurd rfl (h.1 : 205≠1*3^2+14^2)
private theorem exists_206 (hpos : 0<206) (h4 : ¬4∣206) (hc : (∀ u v : ℕ, 0<u → 206≠u^2+v^2 ∧ 206≠2*u^2+v^2 ∧ 206≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 206 w x y z :=
  have h := hc 5 9 (by decide)
  absurd rfl (h.2.2 : 206≠5*5^2+9^2)
private theorem exists_207 (hpos : 0<207) (h4 : ¬4∣207) (hc : (∀ u v : ℕ, 0<u → 207≠u^2+v^2 ∧ 207≠2*u^2+v^2 ∧ 207≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 207 w x y z :=
  ⟨1, 9, 10, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨491, by norm_num⟩⟩⟩
private theorem exists_208 (hpos : 0<208) (h4 : ¬4∣208) (hc : (∀ u v : ℕ, 0<u → 208≠u^2+v^2 ∧ 208≠2*u^2+v^2 ∧ 208≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 208 w x y z :=
  absurd (by decide) h4
private theorem exists_209 (hpos : 0<209) (h4 : ¬4∣209) (hc : (∀ u v : ℕ, 0<u → 209≠u^2+v^2 ∧ 209≠2*u^2+v^2 ∧ 209≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 209 w x y z :=
  have h := hc 8 9 (by decide)
  absurd rfl (h.2.1 : 209≠2*8^2+9^2)
private theorem exists_210 (hpos : 0<210) (h4 : ¬4∣210) (hc : (∀ u v : ℕ, 0<u → 210≠u^2+v^2 ∧ 210≠2*u^2+v^2 ∧ 210≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 210 w x y z :=
  ⟨2, 14, 3, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨102, by norm_num⟩⟩⟩
private theorem exists_211 (hpos : 0<211) (h4 : ¬4∣211) (hc : (∀ u v : ℕ, 0<u → 211≠u^2+v^2 ∧ 211≠2*u^2+v^2 ∧ 211≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 211 w x y z :=
  have h := hc 9 7 (by decide)
  absurd rfl (h.2.1 : 211≠2*9^2+7^2)
private theorem exists_212 (hpos : 0<212) (h4 : ¬4∣212) (hc : (∀ u v : ℕ, 0<u → 212≠u^2+v^2 ∧ 212≠2*u^2+v^2 ∧ 212≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 212 w x y z :=
  absurd (by decide) h4
private theorem exists_213 (hpos : 0<213) (h4 : ¬4∣213) (hc : (∀ u v : ℕ, 0<u → 213≠u^2+v^2 ∧ 213≠2*u^2+v^2 ∧ 213≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 213 w x y z :=
  ⟨1, 14, 4, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨126, by norm_num⟩⟩⟩
private theorem exists_214 (hpos : 0<214) (h4 : ¬4∣214) (hc : (∀ u v : ℕ, 0<u → 214≠u^2+v^2 ∧ 214≠2*u^2+v^2 ∧ 214≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 214 w x y z :=
  have h := hc 3 14 (by decide)
  absurd rfl (h.2.1 : 214≠2*3^2+14^2)
private theorem exists_215 (hpos : 0<215) (h4 : ¬4∣215) (hc : (∀ u v : ℕ, 0<u → 215≠u^2+v^2 ∧ 215≠2*u^2+v^2 ∧ 215≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 215 w x y z :=
  ⟨5, 9, 10, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨345, by norm_num⟩⟩⟩
private theorem exists_216 (hpos : 0<216) (h4 : ¬4∣216) (hc : (∀ u v : ℕ, 0<u → 216≠u^2+v^2 ∧ 216≠2*u^2+v^2 ∧ 216≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 216 w x y z :=
  absurd (by decide) h4
private theorem exists_217 (hpos : 0<217) (h4 : ¬4∣217) (hc : (∀ u v : ℕ, 0<u → 217≠u^2+v^2 ∧ 217≠2*u^2+v^2 ∧ 217≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 217 w x y z :=
  ⟨2, 10, 7, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨530, by norm_num⟩⟩⟩
private theorem exists_218 (hpos : 0<218) (h4 : ¬4∣218) (hc : (∀ u v : ℕ, 0<u → 218≠u^2+v^2 ∧ 218≠2*u^2+v^2 ∧ 218≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 218 w x y z :=
  have h := hc 7 13 (by decide)
  absurd rfl (h.1 : 218≠1*7^2+13^2)
private theorem exists_219 (hpos : 0<219) (h4 : ¬4∣219) (hc : (∀ u v : ℕ, 0<u → 219≠u^2+v^2 ∧ 219≠2*u^2+v^2 ∧ 219≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 219 w x y z :=
  have h := hc 5 13 (by decide)
  absurd rfl (h.2.1 : 219≠2*5^2+13^2)
private theorem exists_220 (hpos : 0<220) (h4 : ¬4∣220) (hc : (∀ u v : ℕ, 0<u → 220≠u^2+v^2 ∧ 220≠2*u^2+v^2 ∧ 220≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 220 w x y z :=
  absurd (by decide) h4
private theorem exists_221 (hpos : 0<221) (h4 : ¬4∣221) (hc : (∀ u v : ℕ, 0<u → 221≠u^2+v^2 ∧ 221≠2*u^2+v^2 ∧ 221≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 221 w x y z :=
  have h := hc 5 14 (by decide)
  absurd rfl (h.1 : 221≠1*5^2+14^2)
private theorem exists_222 (hpos : 0<222) (h4 : ¬4∣222) (hc : (∀ u v : ℕ, 0<u → 222≠u^2+v^2 ∧ 222≠2*u^2+v^2 ∧ 222≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 222 w x y z :=
  ⟨2, 11, 9, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨393, by norm_num⟩⟩⟩
private theorem exists_223 (hpos : 0<223) (h4 : ¬4∣223) (hc : (∀ u v : ℕ, 0<u → 223≠u^2+v^2 ∧ 223≠2*u^2+v^2 ∧ 223≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 223 w x y z :=
  ⟨5, 7, 10, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨665, by norm_num⟩⟩⟩
private theorem exists_224 (hpos : 0<224) (h4 : ¬4∣224) (hc : (∀ u v : ℕ, 0<u → 224≠u^2+v^2 ∧ 224≠2*u^2+v^2 ∧ 224≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 224 w x y z :=
  absurd (by decide) h4
private theorem exists_225 (hpos : 0<225) (h4 : ¬4∣225) (hc : (∀ u v : ℕ, 0<u → 225≠u^2+v^2 ∧ 225≠2*u^2+v^2 ∧ 225≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 225 w x y z :=
  have h := hc 5 10 (by decide)
  absurd rfl (h.2.2 : 225≠5*5^2+10^2)
private theorem exists_226 (hpos : 0<226) (h4 : ¬4∣226) (hc : (∀ u v : ℕ, 0<u → 226≠u^2+v^2 ∧ 226≠2*u^2+v^2 ∧ 226≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 226 w x y z :=
  have h := hc 1 15 (by decide)
  absurd rfl (h.1 : 226≠1*1^2+15^2)
private theorem exists_227 (hpos : 0<227) (h4 : ¬4∣227) (hc : (∀ u v : ℕ, 0<u → 227≠u^2+v^2 ∧ 227≠2*u^2+v^2 ∧ 227≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 227 w x y z :=
  have h := hc 1 15 (by decide)
  absurd rfl (h.2.1 : 227≠2*1^2+15^2)
private theorem exists_228 (hpos : 0<228) (h4 : ¬4∣228) (hc : (∀ u v : ℕ, 0<u → 228≠u^2+v^2 ∧ 228≠2*u^2+v^2 ∧ 228≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 228 w x y z :=
  absurd (by decide) h4
private theorem exists_229 (hpos : 0<229) (h4 : ¬4∣229) (hc : (∀ u v : ℕ, 0<u → 229≠u^2+v^2 ∧ 229≠2*u^2+v^2 ∧ 229≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 229 w x y z :=
  have h := hc 2 15 (by decide)
  absurd rfl (h.1 : 229≠1*2^2+15^2)
private theorem exists_230 (hpos : 0<230) (h4 : ¬4∣230) (hc : (∀ u v : ℕ, 0<u → 230≠u^2+v^2 ∧ 230≠2*u^2+v^2 ∧ 230≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 230 w x y z :=
  have h := hc 1 15 (by decide)
  absurd rfl (h.2.2 : 230≠5*1^2+15^2)
private theorem exists_231 (hpos : 0<231) (h4 : ¬4∣231) (hc : (∀ u v : ℕ, 0<u → 231≠u^2+v^2 ∧ 231≠2*u^2+v^2 ∧ 231≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 231 w x y z :=
  ⟨2, 3, 13, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨821, by norm_num⟩⟩⟩
private theorem exists_232 (hpos : 0<232) (h4 : ¬4∣232) (hc : (∀ u v : ℕ, 0<u → 232≠u^2+v^2 ∧ 232≠2*u^2+v^2 ∧ 232≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 232 w x y z :=
  absurd (by decide) h4
private theorem exists_233 (hpos : 0<233) (h4 : ¬4∣233) (hc : (∀ u v : ℕ, 0<u → 233≠u^2+v^2 ∧ 233≠2*u^2+v^2 ∧ 233≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 233 w x y z :=
  have h := hc 2 15 (by decide)
  absurd rfl (h.2.1 : 233≠2*2^2+15^2)
private theorem exists_234 (hpos : 0<234) (h4 : ¬4∣234) (hc : (∀ u v : ℕ, 0<u → 234≠u^2+v^2 ∧ 234≠2*u^2+v^2 ∧ 234≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 234 w x y z :=
  have h := hc 3 15 (by decide)
  absurd rfl (h.1 : 234≠1*3^2+15^2)
private theorem exists_235 (hpos : 0<235) (h4 : ¬4∣235) (hc : (∀ u v : ℕ, 0<u → 235≠u^2+v^2 ∧ 235≠2*u^2+v^2 ∧ 235≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 235 w x y z :=
  ⟨1, 12, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨258, by norm_num⟩⟩⟩
private theorem exists_236 (hpos : 0<236) (h4 : ¬4∣236) (hc : (∀ u v : ℕ, 0<u → 236≠u^2+v^2 ∧ 236≠2*u^2+v^2 ∧ 236≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 236 w x y z :=
  absurd (by decide) h4
private theorem exists_237 (hpos : 0<237) (h4 : ¬4∣237) (hc : (∀ u v : ℕ, 0<u → 237≠u^2+v^2 ∧ 237≠2*u^2+v^2 ∧ 237≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 237 w x y z :=
  ⟨2, 5, 8, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨870, by norm_num⟩⟩⟩
private theorem exists_238 (hpos : 0<238) (h4 : ¬4∣238) (hc : (∀ u v : ℕ, 0<u → 238≠u^2+v^2 ∧ 238≠2*u^2+v^2 ∧ 238≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 238 w x y z :=
  ⟨2, 7, 11, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨809, by norm_num⟩⟩⟩
private theorem exists_239 (hpos : 0<239) (h4 : ¬4∣239) (hc : (∀ u v : ℕ, 0<u → 239≠u^2+v^2 ∧ 239≠2*u^2+v^2 ∧ 239≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 239 w x y z :=
  ⟨10, 9, 7, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨285, by norm_num⟩⟩⟩
private theorem exists_240 (hpos : 0<240) (h4 : ¬4∣240) (hc : (∀ u v : ℕ, 0<u → 240≠u^2+v^2 ∧ 240≠2*u^2+v^2 ∧ 240≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 240 w x y z :=
  absurd (by decide) h4
private theorem exists_241 (hpos : 0<241) (h4 : ¬4∣241) (hc : (∀ u v : ℕ, 0<u → 241≠u^2+v^2 ∧ 241≠2*u^2+v^2 ∧ 241≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 241 w x y z :=
  have h := hc 3 14 (by decide)
  absurd rfl (h.2.2 : 241≠5*3^2+14^2)
private theorem exists_242 (hpos : 0<242) (h4 : ¬4∣242) (hc : (∀ u v : ℕ, 0<u → 242≠u^2+v^2 ∧ 242≠2*u^2+v^2 ∧ 242≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 242 w x y z :=
  have h := hc 7 12 (by decide)
  absurd rfl (h.2.1 : 242≠2*7^2+12^2)
private theorem exists_243 (hpos : 0<243) (h4 : ¬4∣243) (hc : (∀ u v : ℕ, 0<u → 243≠u^2+v^2 ∧ 243≠2*u^2+v^2 ∧ 243≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 243 w x y z :=
  have h := hc 3 15 (by decide)
  absurd rfl (h.2.1 : 243≠2*3^2+15^2)
private theorem exists_244 (hpos : 0<244) (h4 : ¬4∣244) (hc : (∀ u v : ℕ, 0<u → 244≠u^2+v^2 ∧ 244≠2*u^2+v^2 ∧ 244≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 244 w x y z :=
  absurd (by decide) h4
private theorem exists_245 (hpos : 0<245) (h4 : ¬4∣245) (hc : (∀ u v : ℕ, 0<u → 245≠u^2+v^2 ∧ 245≠2*u^2+v^2 ∧ 245≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 245 w x y z :=
  have h := hc 2 15 (by decide)
  absurd rfl (h.2.2 : 245≠5*2^2+15^2)
private theorem exists_246 (hpos : 0<246) (h4 : ¬4∣246) (hc : (∀ u v : ℕ, 0<u → 246≠u^2+v^2 ∧ 246≠2*u^2+v^2 ∧ 246≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 246 w x y z :=
  have h := hc 5 14 (by decide)
  absurd rfl (h.2.1 : 246≠2*5^2+14^2)
private theorem exists_247 (hpos : 0<247) (h4 : ¬4∣247) (hc : (∀ u v : ℕ, 0<u → 247≠u^2+v^2 ∧ 247≠2*u^2+v^2 ∧ 247≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 247 w x y z :=
  ⟨1, 11, 2, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨209, by norm_num⟩⟩⟩
private theorem exists_248 (hpos : 0<248) (h4 : ¬4∣248) (hc : (∀ u v : ℕ, 0<u → 248≠u^2+v^2 ∧ 248≠2*u^2+v^2 ∧ 248≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 248 w x y z :=
  absurd (by decide) h4
private theorem exists_249 (hpos : 0<249) (h4 : ¬4∣249) (hc : (∀ u v : ℕ, 0<u → 249≠u^2+v^2 ∧ 249≠2*u^2+v^2 ∧ 249≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 249 w x y z :=
  have h := hc 4 13 (by decide)
  absurd rfl (h.2.2 : 249≠5*4^2+13^2)
private theorem exists_250 (hpos : 0<250) (h4 : ¬4∣250) (hc : (∀ u v : ℕ, 0<u → 250≠u^2+v^2 ∧ 250≠2*u^2+v^2 ∧ 250≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 250 w x y z :=
  have h := hc 5 15 (by decide)
  absurd rfl (h.1 : 250≠1*5^2+15^2)
private theorem exists_251 (hpos : 0<251) (h4 : ¬4∣251) (hc : (∀ u v : ℕ, 0<u → 251≠u^2+v^2 ∧ 251≠2*u^2+v^2 ∧ 251≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 251 w x y z :=
  have h := hc 11 3 (by decide)
  absurd rfl (h.2.1 : 251≠2*11^2+3^2)
private theorem exists_252 (hpos : 0<252) (h4 : ¬4∣252) (hc : (∀ u v : ℕ, 0<u → 252≠u^2+v^2 ∧ 252≠2*u^2+v^2 ∧ 252≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 252 w x y z :=
  absurd (by decide) h4
private theorem exists_253 (hpos : 0<253) (h4 : ¬4∣253) (hc : (∀ u v : ℕ, 0<u → 253≠u^2+v^2 ∧ 253≠2*u^2+v^2 ∧ 253≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 253 w x y z :=
  ⟨2, 2, 7, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨886, by norm_num⟩⟩⟩
private theorem exists_254 (hpos : 0<254) (h4 : ¬4∣254) (hc : (∀ u v : ℕ, 0<u → 254≠u^2+v^2 ∧ 254≠2*u^2+v^2 ∧ 254≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 254 w x y z :=
  have h := hc 7 3 (by decide)
  absurd rfl (h.2.2 : 254≠5*7^2+3^2)
private theorem exists_255 (hpos : 0<255) (h4 : ¬4∣255) (hc : (∀ u v : ℕ, 0<u → 255≠u^2+v^2 ∧ 255≠2*u^2+v^2 ∧ 255≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 255 w x y z :=
  ⟨1, 15, 2, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨115, by norm_num⟩⟩⟩
private theorem exists_256 (hpos : 0<256) (h4 : ¬4∣256) (hc : (∀ u v : ℕ, 0<u → 256≠u^2+v^2 ∧ 256≠2*u^2+v^2 ∧ 256≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 256 w x y z :=
  absurd (by decide) h4
private theorem exists_257 (hpos : 0<257) (h4 : ¬4∣257) (hc : (∀ u v : ℕ, 0<u → 257≠u^2+v^2 ∧ 257≠2*u^2+v^2 ∧ 257≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 257 w x y z :=
  have h := hc 1 16 (by decide)
  absurd rfl (h.1 : 257≠1*1^2+16^2)
private theorem exists_258 (hpos : 0<258) (h4 : ¬4∣258) (hc : (∀ u v : ℕ, 0<u → 258≠u^2+v^2 ∧ 258≠2*u^2+v^2 ∧ 258≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 258 w x y z :=
  have h := hc 1 16 (by decide)
  absurd rfl (h.2.1 : 258≠2*1^2+16^2)
private theorem exists_259 (hpos : 0<259) (h4 : ¬4∣259) (hc : (∀ u v : ℕ, 0<u → 259≠u^2+v^2 ∧ 259≠2*u^2+v^2 ∧ 259≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 259 w x y z :=
  ⟨5, 12, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨330, by norm_num⟩⟩⟩
private theorem exists_260 (hpos : 0<260) (h4 : ¬4∣260) (hc : (∀ u v : ℕ, 0<u → 260≠u^2+v^2 ∧ 260≠2*u^2+v^2 ∧ 260≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 260 w x y z :=
  absurd (by decide) h4
private theorem exists_261 (hpos : 0<261) (h4 : ¬4∣261) (hc : (∀ u v : ℕ, 0<u → 261≠u^2+v^2 ∧ 261≠2*u^2+v^2 ∧ 261≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 261 w x y z :=
  have h := hc 1 16 (by decide)
  absurd rfl (h.2.2 : 261≠5*1^2+16^2)
private theorem exists_262 (hpos : 0<262) (h4 : ¬4∣262) (hc : (∀ u v : ℕ, 0<u → 262≠u^2+v^2 ∧ 262≠2*u^2+v^2 ∧ 262≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 262 w x y z :=
  have h := hc 9 10 (by decide)
  absurd rfl (h.2.1 : 262≠2*9^2+10^2)
private theorem exists_263 (hpos : 0<263) (h4 : ¬4∣263) (hc : (∀ u v : ℕ, 0<u → 263≠u^2+v^2 ∧ 263≠2*u^2+v^2 ∧ 263≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 263 w x y z :=
  ⟨6, 1, 15, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨141, by norm_num⟩⟩⟩
private theorem exists_264 (hpos : 0<264) (h4 : ¬4∣264) (hc : (∀ u v : ℕ, 0<u → 264≠u^2+v^2 ∧ 264≠2*u^2+v^2 ∧ 264≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 264 w x y z :=
  absurd (by decide) h4
private theorem exists_265 (hpos : 0<265) (h4 : ¬4∣265) (hc : (∀ u v : ℕ, 0<u → 265≠u^2+v^2 ∧ 265≠2*u^2+v^2 ∧ 265≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 265 w x y z :=
  have h := hc 3 16 (by decide)
  absurd rfl (h.1 : 265≠1*3^2+16^2)
private theorem exists_266 (hpos : 0<266) (h4 : ¬4∣266) (hc : (∀ u v : ℕ, 0<u → 266≠u^2+v^2 ∧ 266≠2*u^2+v^2 ∧ 266≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 266 w x y z :=
  ⟨6, 10, 9, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨630, by norm_num⟩⟩⟩
private theorem exists_267 (hpos : 0<267) (h4 : ¬4∣267) (hc : (∀ u v : ℕ, 0<u → 267≠u^2+v^2 ∧ 267≠2*u^2+v^2 ∧ 267≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 267 w x y z :=
  have h := hc 7 13 (by decide)
  absurd rfl (h.2.1 : 267≠2*7^2+13^2)
private theorem exists_268 (hpos : 0<268) (h4 : ¬4∣268) (hc : (∀ u v : ℕ, 0<u → 268≠u^2+v^2 ∧ 268≠2*u^2+v^2 ∧ 268≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 268 w x y z :=
  absurd (by decide) h4
private theorem exists_269 (hpos : 0<269) (h4 : ¬4∣269) (hc : (∀ u v : ℕ, 0<u → 269≠u^2+v^2 ∧ 269≠2*u^2+v^2 ∧ 269≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 269 w x y z :=
  have h := hc 5 12 (by decide)
  absurd rfl (h.2.2 : 269≠5*5^2+12^2)
private theorem exists_270 (hpos : 0<270) (h4 : ¬4∣270) (hc : (∀ u v : ℕ, 0<u → 270≠u^2+v^2 ∧ 270≠2*u^2+v^2 ∧ 270≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 270 w x y z :=
  have h := hc 3 15 (by decide)
  absurd rfl (h.2.2 : 270≠5*3^2+15^2)
private theorem exists_271 (hpos : 0<271) (h4 : ¬4∣271) (hc : (∀ u v : ℕ, 0<u → 271≠u^2+v^2 ∧ 271≠2*u^2+v^2 ∧ 271≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 271 w x y z :=
  ⟨2, 11, 5, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨517, by norm_num⟩⟩⟩
private theorem exists_272 (hpos : 0<272) (h4 : ¬4∣272) (hc : (∀ u v : ℕ, 0<u → 272≠u^2+v^2 ∧ 272≠2*u^2+v^2 ∧ 272≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 272 w x y z :=
  absurd (by decide) h4
private theorem exists_273 (hpos : 0<273) (h4 : ¬4∣273) (hc : (∀ u v : ℕ, 0<u → 273≠u^2+v^2 ∧ 273≠2*u^2+v^2 ∧ 273≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 273 w x y z :=
  ⟨1, 16, 0, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨24, by norm_num⟩⟩⟩
private theorem exists_274 (hpos : 0<274) (h4 : ¬4∣274) (hc : (∀ u v : ℕ, 0<u → 274≠u^2+v^2 ∧ 274≠2*u^2+v^2 ∧ 274≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 274 w x y z :=
  have h := hc 3 16 (by decide)
  absurd rfl (h.2.1 : 274≠2*3^2+16^2)
private theorem exists_275 (hpos : 0<275) (h4 : ¬4∣275) (hc : (∀ u v : ℕ, 0<u → 275≠u^2+v^2 ∧ 275≠2*u^2+v^2 ∧ 275≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 275 w x y z :=
  have h := hc 5 15 (by decide)
  absurd rfl (h.2.1 : 275≠2*5^2+15^2)
private theorem exists_276 (hpos : 0<276) (h4 : ¬4∣276) (hc : (∀ u v : ℕ, 0<u → 276≠u^2+v^2 ∧ 276≠2*u^2+v^2 ∧ 276≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 276 w x y z :=
  absurd (by decide) h4
private theorem exists_277 (hpos : 0<277) (h4 : ¬4∣277) (hc : (∀ u v : ℕ, 0<u → 277≠u^2+v^2 ∧ 277≠2*u^2+v^2 ∧ 277≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 277 w x y z :=
  have h := hc 9 14 (by decide)
  absurd rfl (h.1 : 277≠1*9^2+14^2)
private theorem exists_278 (hpos : 0<278) (h4 : ¬4∣278) (hc : (∀ u v : ℕ, 0<u → 278≠u^2+v^2 ∧ 278≠2*u^2+v^2 ∧ 278≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 278 w x y z :=
  have h := hc 11 6 (by decide)
  absurd rfl (h.2.1 : 278≠2*11^2+6^2)
private theorem exists_279 (hpos : 0<279) (h4 : ¬4∣279) (hc : (∀ u v : ℕ, 0<u → 279≠u^2+v^2 ∧ 279≠2*u^2+v^2 ∧ 279≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 279 w x y z :=
  ⟨2, 15, 7, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨245, by norm_num⟩⟩⟩
private theorem exists_280 (hpos : 0<280) (h4 : ¬4∣280) (hc : (∀ u v : ℕ, 0<u → 280≠u^2+v^2 ∧ 280≠2*u^2+v^2 ∧ 280≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 280 w x y z :=
  absurd (by decide) h4
private theorem exists_281 (hpos : 0<281) (h4 : ¬4∣281) (hc : (∀ u v : ℕ, 0<u → 281≠u^2+v^2 ∧ 281≠2*u^2+v^2 ∧ 281≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 281 w x y z :=
  have h := hc 5 16 (by decide)
  absurd rfl (h.1 : 281≠1*5^2+16^2)
private theorem exists_282 (hpos : 0<282) (h4 : ¬4∣282) (hc : (∀ u v : ℕ, 0<u → 282≠u^2+v^2 ∧ 282≠2*u^2+v^2 ∧ 282≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 282 w x y z :=
  ⟨3, 16, 1, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨88, by norm_num⟩⟩⟩
private theorem exists_283 (hpos : 0<283) (h4 : ¬4∣283) (hc : (∀ u v : ℕ, 0<u → 283≠u^2+v^2 ∧ 283≠2*u^2+v^2 ∧ 283≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 283 w x y z :=
  have h := hc 9 11 (by decide)
  absurd rfl (h.2.1 : 283≠2*9^2+11^2)
private theorem exists_284 (hpos : 0<284) (h4 : ¬4∣284) (hc : (∀ u v : ℕ, 0<u → 284≠u^2+v^2 ∧ 284≠2*u^2+v^2 ∧ 284≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 284 w x y z :=
  absurd (by decide) h4
private theorem exists_285 (hpos : 0<285) (h4 : ¬4∣285) (hc : (∀ u v : ℕ, 0<u → 285≠u^2+v^2 ∧ 285≠2*u^2+v^2 ∧ 285≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 285 w x y z :=
  ⟨4, 3, 16, 2, by unfold P; exact ⟨by norm_num, by norm_num, ⟨308, by norm_num⟩⟩⟩
private theorem exists_286 (hpos : 0<286) (h4 : ¬4∣286) (hc : (∀ u v : ℕ, 0<u → 286≠u^2+v^2 ∧ 286≠2*u^2+v^2 ∧ 286≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 286 w x y z :=
  ⟨4, 1, 10, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1186, by norm_num⟩⟩⟩
private theorem exists_287 (hpos : 0<287) (h4 : ¬4∣287) (hc : (∀ u v : ℕ, 0<u → 287≠u^2+v^2 ∧ 287≠2*u^2+v^2 ∧ 287≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 287 w x y z :=
  ⟨3, 11, 6, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨627, by norm_num⟩⟩⟩
private theorem exists_288 (hpos : 0<288) (h4 : ¬4∣288) (hc : (∀ u v : ℕ, 0<u → 288≠u^2+v^2 ∧ 288≠2*u^2+v^2 ∧ 288≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 288 w x y z :=
  absurd (by decide) h4
private theorem exists_289 (hpos : 0<289) (h4 : ¬4∣289) (hc : (∀ u v : ℕ, 0<u → 289≠u^2+v^2 ∧ 289≠2*u^2+v^2 ∧ 289≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 289 w x y z :=
  have h := hc 8 15 (by decide)
  absurd rfl (h.1 : 289≠1*8^2+15^2)
private theorem exists_290 (hpos : 0<290) (h4 : ¬4∣290) (hc : (∀ u v : ℕ, 0<u → 290≠u^2+v^2 ∧ 290≠2*u^2+v^2 ∧ 290≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 290 w x y z :=
  have h := hc 1 17 (by decide)
  absurd rfl (h.1 : 290≠1*1^2+17^2)
private theorem exists_291 (hpos : 0<291) (h4 : ¬4∣291) (hc : (∀ u v : ℕ, 0<u → 291≠u^2+v^2 ∧ 291≠2*u^2+v^2 ∧ 291≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 291 w x y z :=
  have h := hc 1 17 (by decide)
  absurd rfl (h.2.1 : 291≠2*1^2+17^2)
private theorem exists_292 (hpos : 0<292) (h4 : ¬4∣292) (hc : (∀ u v : ℕ, 0<u → 292≠u^2+v^2 ∧ 292≠2*u^2+v^2 ∧ 292≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 292 w x y z :=
  absurd (by decide) h4
private theorem exists_293 (hpos : 0<293) (h4 : ¬4∣293) (hc : (∀ u v : ℕ, 0<u → 293≠u^2+v^2 ∧ 293≠2*u^2+v^2 ∧ 293≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 293 w x y z :=
  have h := hc 2 17 (by decide)
  absurd rfl (h.1 : 293≠1*2^2+17^2)
private theorem exists_294 (hpos : 0<294) (h4 : ¬4∣294) (hc : (∀ u v : ℕ, 0<u → 294≠u^2+v^2 ∧ 294≠2*u^2+v^2 ∧ 294≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 294 w x y z :=
  have h := hc 1 17 (by decide)
  absurd rfl (h.2.2 : 294≠5*1^2+17^2)
private theorem exists_295 (hpos : 0<295) (h4 : ¬4∣295) (hc : (∀ u v : ℕ, 0<u → 295≠u^2+v^2 ∧ 295≠2*u^2+v^2 ∧ 295≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 295 w x y z :=
  ⟨2, 1, 17, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨157, by norm_num⟩⟩⟩
private theorem exists_296 (hpos : 0<296) (h4 : ¬4∣296) (hc : (∀ u v : ℕ, 0<u → 296≠u^2+v^2 ∧ 296≠2*u^2+v^2 ∧ 296≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 296 w x y z :=
  absurd (by decide) h4
private theorem exists_297 (hpos : 0<297) (h4 : ¬4∣297) (hc : (∀ u v : ℕ, 0<u → 297≠u^2+v^2 ∧ 297≠2*u^2+v^2 ∧ 297≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 297 w x y z :=
  have h := hc 2 17 (by decide)
  absurd rfl (h.2.1 : 297≠2*2^2+17^2)
private theorem exists_298 (hpos : 0<298) (h4 : ¬4∣298) (hc : (∀ u v : ℕ, 0<u → 298≠u^2+v^2 ∧ 298≠2*u^2+v^2 ∧ 298≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 298 w x y z :=
  have h := hc 3 17 (by decide)
  absurd rfl (h.1 : 298≠1*3^2+17^2)
private theorem exists_299 (hpos : 0<299) (h4 : ¬4∣299) (hc : (∀ u v : ℕ, 0<u → 299≠u^2+v^2 ∧ 299≠2*u^2+v^2 ∧ 299≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 299 w x y z :=
  ⟨5, 12, 7, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨630, by norm_num⟩⟩⟩
private theorem exists_300 (hpos : 0<300) (h4 : ¬4∣300) (hc : (∀ u v : ℕ, 0<u → 300≠u^2+v^2 ∧ 300≠2*u^2+v^2 ∧ 300≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 300 w x y z :=
  absurd (by decide) h4

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 300 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1
