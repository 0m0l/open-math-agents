import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H1.R1 at i = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_151 :
    ∃ t : ℕ, step^[t] (2 * (27 * 151 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8180 = 8736) (by decide : step^[15] 8736 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_152 :
    ∃ t : ℕ, step^[t] (2 * (27 * 152 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8234 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_153 :
    ∃ t : ℕ, step^[t] (2 * (27 * 153 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8288 = 4427) (by decide : step^[15] 4427 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_154 :
    ∃ t : ℕ, step^[t] (2 * (27 * 154 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8342 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_155 :
    ∃ t : ℕ, step^[t] (2 * (27 * 155 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8396 = 4486) (by decide : step^[15] 4486 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_156 :
    ∃ t : ℕ, step^[t] (2 * (27 * 156 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8450 = 2258) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_157 :
    ∃ t : ℕ, step^[t] (2 * (27 * 157 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8504 = 190) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_158 :
    ∃ t : ℕ, step^[t] (2 * (27 * 158 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8558 = 18286) (by decide : step^[15] 18286 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_159 :
    ∃ t : ℕ, step^[t] (2 * (27 * 159 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8612 = 383) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_160 :
    ∃ t : ℕ, step^[t] (2 * (27 * 160 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8666 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_161 :
    ∃ t : ℕ, step^[t] (2 * (27 * 161 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8720 = 9314) (by decide : step^[15] 9314 = 207)) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_162 :
    ∃ t : ℕ, step^[t] (2 * (27 * 162 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8774 = 782) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_163 :
    ∃ t : ℕ, step^[t] (2 * (27 * 163 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8828 = 9430) (by decide : step^[15] 9430 = 5038)) (by decide : step^[15] 5038 = 5386)) (by decide : step^[15] 5386 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_164 :
    ∃ t : ℕ, step^[t] (2 * (27 * 164 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8882 = 4750) (by decide : step^[15] 4750 = 5075)) (by decide : step^[15] 5075 = 65050)) (by decide : step^[15] 65050 = 2895)) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_165 :
    ∃ t : ℕ, step^[t] (2 * (27 * 165 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8936 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_166 :
    ∃ t : ℕ, step^[t] (2 * (27 * 166 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8990 = 800) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_167 :
    ∃ t : ℕ, step^[t] (2 * (27 * 167 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9044 = 463642) (by decide : step^[15] 463642 = 10318)) (by decide : step^[15] 10318 = 229)) (by decide : step^[15] 229 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_168 :
    ∃ t : ℕ, step^[t] (2 * (27 * 168 + 13)) = 2 :=
  ⟨_, (by decide : step^[10] 9098 = 2)⟩
private theorem exists_169 :
    ∃ t : ℕ, step^[t] (2 * (27 * 169 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9152 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_170 :
    ∃ t : ℕ, step^[t] (2 * (27 * 170 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9206 = 4918) (by decide : step^[15] 4918 = 10510)) (by decide : step^[15] 10510 = 11230)) (by decide : step^[15] 11230 = 11994)) (by decide : step^[15] 11994 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_171 :
    ∃ t : ℕ, step^[t] (2 * (27 * 171 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9260 = 2474) (by decide : step^[15] 2474 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_172 :
    ∃ t : ℕ, step^[t] (2 * (27 * 172 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9314 = 207) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_173 :
    ∃ t : ℕ, step^[t] (2 * (27 * 173 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9368 = 104) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_174 :
    ∃ t : ℕ, step^[t] (2 * (27 * 174 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9422 = 838) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_175 :
    ∃ t : ℕ, step^[t] (2 * (27 * 175 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9476 = 5062) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_176 :
    ∃ t : ℕ, step^[t] (2 * (27 * 176 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9530 = 10186) (by decide : step^[15] 10186 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_177 :
    ∃ t : ℕ, step^[t] (2 * (27 * 177 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9584 = 61418) (by decide : step^[15] 61418 = 10934)) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_178 :
    ∃ t : ℕ, step^[t] (2 * (27 * 178 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9638 = 71) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_179 :
    ∃ t : ℕ, step^[t] (2 * (27 * 179 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9692 = 2588) (by decide : step^[15] 2588 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_180 :
    ∃ t : ℕ, step^[t] (2 * (27 * 180 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9746 = 5206) (by decide : step^[15] 5206 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_181 :
    ∃ t : ℕ, step^[t] (2 * (27 * 181 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9800 = 5234) (by decide : step^[15] 5234 = 699)) (by decide : step^[15] 699 = 1498)) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_182 :
    ∃ t : ℕ, step^[t] (2 * (27 * 182 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9854 = 21050) (by decide : step^[15] 21050 = 468)) (by decide : step^[15] 468 = 6014)) (by decide : step^[15] 6014 = 12848)) (by decide : step^[15] 12848 = 6862)) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_183 :
    ∃ t : ℕ, step^[t] (2 * (27 * 183 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9908 = 21166) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_184 :
    ∃ t : ℕ, step^[t] (2 * (27 * 184 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9962 = 890) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_185 :
    ∃ t : ℕ, step^[t] (2 * (27 * 185 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10016 = 670) (by decide : step^[15] 670 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_186 :
    ∃ t : ℕ, step^[t] (2 * (27 * 186 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10070 = 2690) (by decide : step^[15] 2690 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_187 :
    ∃ t : ℕ, step^[t] (2 * (27 * 187 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10124 = 21626) (by decide : step^[15] 21626 = 1925)) (by decide : step^[15] 1925 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_188 :
    ∃ t : ℕ, step^[t] (2 * (27 * 188 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10178 = 2718) (by decide : step^[15] 2718 = 2906)) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_189 :
    ∃ t : ℕ, step^[t] (2 * (27 * 189 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10232 = 10934) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_190 :
    ∃ t : ℕ, step^[t] (2 * (27 * 190 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10286 = 1834) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_191 :
    ∃ t : ℕ, step^[t] (2 * (27 * 191 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10340 = 230) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_192 :
    ∃ t : ℕ, step^[t] (2 * (27 * 192 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10394 = 926) (by decide : step^[15] 926 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_193 :
    ∃ t : ℕ, step^[t] (2 * (27 * 193 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10448 = 66958) (by decide : step^[15] 66958 = 17878)) (by decide : step^[15] 17878 = 795)) (by decide : step^[15] 795 = 3401)) (by decide : step^[15] 3401 = 7270)) (by decide : step^[15] 7270 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_194 :
    ∃ t : ℕ, step^[t] (2 * (27 * 194 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10502 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_195 :
    ∃ t : ℕ, step^[t] (2 * (27 * 195 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10556 = 5638) (by decide : step^[15] 5638 = 251)) (by decide : step^[15] 251 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_196 :
    ∃ t : ℕ, step^[t] (2 * (27 * 196 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10610 = 11338) (by decide : step^[15] 11338 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_197 :
    ∃ t : ℕ, step^[t] (2 * (27 * 197 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10664 = 11390) (by decide : step^[15] 11390 = 2027)) (by decide : step^[15] 2027 = 2166)) (by decide : step^[15] 2166 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_198 :
    ∃ t : ℕ, step^[t] (2 * (27 * 198 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10718 = 22895) (by decide : step^[15] 22895 = 2037)) (by decide : step^[15] 2037 = 26122)) (by decide : step^[15] 26122 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_199 :
    ∃ t : ℕ, step^[t] (2 * (27 * 199 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10772 = 11504) (by decide : step^[15] 11504 = 6143)) (by decide : step^[15] 6143 = 629854)) (by decide : step^[15] 629854 = 672605)) (by decide : step^[15] 672605 = 718258)) (by decide : step^[15] 718258 = 2663)) (by decide : step^[15] 2663 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_200 :
    ∃ t : ℕ, step^[t] (2 * (27 * 200 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10826 = 482) (by decide : step^[12] 482 = 2))⟩
private theorem exists_201 :
    ∃ t : ℕ, step^[t] (2 * (27 * 201 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10880 = 2906) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_202 :
    ∃ t : ℕ, step^[t] (2 * (27 * 202 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10934 = 486) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_203 :
    ∃ t : ℕ, step^[t] (2 * (27 * 203 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10988 = 244) (by decide : step^[15] 244 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_204 :
    ∃ t : ℕ, step^[t] (2 * (27 * 204 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11042 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_205 :
    ∃ t : ℕ, step^[t] (2 * (27 * 205 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11096 = 123) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_206 :
    ∃ t : ℕ, step^[t] (2 * (27 * 206 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11150 = 2978) (by decide : step^[15] 2978 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_207 :
    ∃ t : ℕ, step^[t] (2 * (27 * 207 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11204 = 2991) (by decide : step^[15] 2991 = 266)) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_208 :
    ∃ t : ℕ, step^[t] (2 * (27 * 208 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11258 = 2004) (by decide : step^[15] 2004 = 51394)) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_209 :
    ∃ t : ℕ, step^[t] (2 * (27 * 209 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11312 = 12082) (by decide : step^[15] 12082 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_210 :
    ∃ t : ℕ, step^[t] (2 * (27 * 210 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11366 = 2024) (by decide : step^[15] 2024 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_211 :
    ∃ t : ℕ, step^[t] (2 * (27 * 211 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11420 = 6098) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_212 :
    ∃ t : ℕ, step^[t] (2 * (27 * 212 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11474 = 24514) (by decide : step^[15] 24514 = 13091)) (by decide : step^[15] 13091 = 6990)) (by decide : step^[15] 6990 = 3734)) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_213 :
    ∃ t : ℕ, step^[t] (2 * (27 * 213 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 11528 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_214 :
    ∃ t : ℕ, step^[t] (2 * (27 * 214 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11582 = 24740) (by decide : step^[15] 24740 = 26422)) (by decide : step^[15] 26422 = 2351)) (by decide : step^[15] 2351 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_215 :
    ∃ t : ℕ, step^[t] (2 * (27 * 215 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11636 = 6213) (by decide : step^[15] 6213 = 3318)) (by decide : step^[15] 3318 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_216 :
    ∃ t : ℕ, step^[t] (2 * (27 * 216 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11690 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_217 :
    ∃ t : ℕ, step^[t] (2 * (27 * 217 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11744 = 6272) (by decide : step^[15] 6272 = 838)) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_218 :
    ∃ t : ℕ, step^[t] (2 * (27 * 218 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11798 = 262) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_219 :
    ∃ t : ℕ, step^[t] (2 * (27 * 219 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11852 = 527) (by decide : step^[15] 527 = 13534)) (by decide : step^[15] 13534 = 7227)) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_220 :
    ∃ t : ℕ, step^[t] (2 * (27 * 220 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11906 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_221 :
    ∃ t : ℕ, step^[t] (2 * (27 * 221 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11960 = 266) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_222 :
    ∃ t : ℕ, step^[t] (2 * (27 * 222 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12014 = 1070) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_223 :
    ∃ t : ℕ, step^[t] (2 * (27 * 223 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12068 = 6444) (by decide : step^[15] 6444 = 6884)) (by decide : step^[15] 6884 = 76)) (by decide : step^[15] 76 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_224 :
    ∃ t : ℕ, step^[t] (2 * (27 * 224 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12122 = 12958) (by decide : step^[15] 12958 = 27682)) (by decide : step^[15] 27682 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_225 :
    ∃ t : ℕ, step^[t] (2 * (27 * 225 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12176 = 135) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_226 :
    ∃ t : ℕ, step^[t] (2 * (27 * 226 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12230 = 45) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_227 :
    ∃ t : ℕ, step^[t] (2 * (27 * 227 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12284 = 78718) (by decide : step^[15] 78718 = 168125)) (by decide : step^[15] 168125 = 1077226)) (by decide : step^[15] 1077226 = 191726)) (by decide : step^[15] 191726 = 34126)) (by decide : step^[15] 34126 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_228 :
    ∃ t : ℕ, step^[t] (2 * (27 * 228 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12338 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_229 :
    ∃ t : ℕ, step^[t] (2 * (27 * 229 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12392 = 551) (by decide : step^[15] 551 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_230 :
    ∃ t : ℕ, step^[t] (2 * (27 * 230 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12446 = 554) (by decide : step^[8] 554 = 2))⟩
private theorem exists_231 :
    ∃ t : ℕ, step^[t] (2 * (27 * 231 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12500 = 26699) (by decide : step^[15] 26699 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_232 :
    ∃ t : ℕ, step^[t] (2 * (27 * 232 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12554 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_233 :
    ∃ t : ℕ, step^[t] (2 * (27 * 233 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12608 = 3366) (by decide : step^[15] 3366 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_234 :
    ∃ t : ℕ, step^[t] (2 * (27 * 234 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12662 = 13526) (by decide : step^[15] 13526 = 150)) (by decide : step^[7] 150 = 2))⟩
private theorem exists_235 :
    ∃ t : ℕ, step^[t] (2 * (27 * 235 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12716 = 566) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_236 :
    ∃ t : ℕ, step^[t] (2 * (27 * 236 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12770 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_237 :
    ∃ t : ℕ, step^[t] (2 * (27 * 237 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12824 = 285) (by decide : step^[15] 285 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_238 :
    ∃ t : ℕ, step^[t] (2 * (27 * 238 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12878 = 6878) (by decide : step^[15] 6878 = 3674)) (by decide : step^[15] 3674 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_239 :
    ∃ t : ℕ, step^[t] (2 * (27 * 239 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12932 = 82870) (by decide : step^[15] 82870 = 3687)) (by decide : step^[15] 3687 = 15754)) (by decide : step^[14] 15754 = 2))⟩
private theorem exists_240 :
    ∃ t : ℕ, step^[t] (2 * (27 * 240 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12986 = 290) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_241 :
    ∃ t : ℕ, step^[t] (2 * (27 * 241 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13040 = 6963) (by decide : step^[15] 6963 = 14873)) (by decide : step^[15] 14873 = 662)) (by decide : step^[15] 662 = 2))⟩
private theorem exists_242 :
    ∃ t : ℕ, step^[t] (2 * (27 * 242 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13094 = 48) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_243 :
    ∃ t : ℕ, step^[t] (2 * (27 * 243 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13148 = 1755) (by decide : step^[15] 1755 = 312)) (by decide : step^[14] 312 = 2))⟩
private theorem exists_244 :
    ∃ t : ℕ, step^[t] (2 * (27 * 244 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13202 = 7054) (by decide : step^[15] 7054 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_245 :
    ∃ t : ℕ, step^[t] (2 * (27 * 245 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13256 = 147) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_246 :
    ∃ t : ℕ, step^[t] (2 * (27 * 246 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13310 = 56861) (by decide : step^[15] 56861 = 60722)) (by decide : step^[15] 60722 = 32426)) (by decide : step^[15] 32426 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_247 :
    ∃ t : ℕ, step^[t] (2 * (27 * 247 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13364 = 28546) (by decide : step^[15] 28546 = 635)) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_248 :
    ∃ t : ℕ, step^[t] (2 * (27 * 248 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13418 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_249 :
    ∃ t : ℕ, step^[t] (2 * (27 * 249 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13472 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_250 :
    ∃ t : ℕ, step^[t] (2 * (27 * 250 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13526 = 150) (by decide : step^[7] 150 = 2))⟩
private theorem exists_251 :
    ∃ t : ℕ, step^[t] (2 * (27 * 251 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13580 = 14506) (by decide : step^[8] 14506 = 2))⟩
private theorem exists_252 :
    ∃ t : ℕ, step^[t] (2 * (27 * 252 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13634 = 3641) (by decide : step^[15] 3641 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_253 :
    ∃ t : ℕ, step^[t] (2 * (27 * 253 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13688 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_254 :
    ∃ t : ℕ, step^[t] (2 * (27 * 254 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13742 = 1223) (by decide : step^[15] 1223 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_255 :
    ∃ t : ℕ, step^[t] (2 * (27 * 255 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13796 = 7367) (by decide : step^[15] 7367 = 7870)) (by decide : step^[15] 7870 = 1402)) (by decide : step^[15] 1402 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_256 :
    ∃ t : ℕ, step^[t] (2 * (27 * 256 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13850 = 617) (by decide : step^[15] 617 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_257 :
    ∃ t : ℕ, step^[t] (2 * (27 * 257 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13904 = 178198) (by decide : step^[15] 178198 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_258 :
    ∃ t : ℕ, step^[t] (2 * (27 * 258 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13958 = 3730) (by decide : step^[15] 3730 = 332)) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_259 :
    ∃ t : ℕ, step^[t] (2 * (27 * 259 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14012 = 14964) (by decide : step^[15] 14964 = 15982)) (by decide : step^[15] 15982 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_260 :
    ∃ t : ℕ, step^[t] (2 * (27 * 260 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14066 = 7512) (by decide : step^[15] 7512 = 1006)) (by decide : step^[15] 1006 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_261 :
    ∃ t : ℕ, step^[t] (2 * (27 * 261 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14120 = 15082) (by decide : step^[15] 15082 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_262 :
    ∃ t : ℕ, step^[t] (2 * (27 * 262 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14174 = 315) (by decide : step^[15] 315 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_263 :
    ∃ t : ℕ, step^[t] (2 * (27 * 263 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14228 = 7598) (by decide : step^[15] 7598 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_264 :
    ∃ t : ℕ, step^[t] (2 * (27 * 264 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14282 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_265 :
    ∃ t : ℕ, step^[t] (2 * (27 * 265 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14336 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_266 :
    ∃ t : ℕ, step^[t] (2 * (27 * 266 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14390 = 15369) (by decide : step^[15] 15369 = 32830)) (by decide : step^[15] 32830 = 35060)) (by decide : step^[15] 35060 = 18720)) (by decide : step^[15] 18720 = 5002)) (by decide : step^[15] 5002 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_267 :
    ∃ t : ℕ, step^[t] (2 * (27 * 267 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14444 = 15430) (by decide : step^[15] 15430 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_268 :
    ∃ t : ℕ, step^[t] (2 * (27 * 268 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14498 = 645) (by decide : step^[15] 645 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_269 :
    ∃ t : ℕ, step^[t] (2 * (27 * 269 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14552 = 15550) (by decide : step^[15] 15550 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_270 :
    ∃ t : ℕ, step^[t] (2 * (27 * 270 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14606 = 7802) (by decide : step^[15] 7802 = 1390)) (by decide : step^[15] 1390 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_271 :
    ∃ t : ℕ, step^[t] (2 * (27 * 271 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14660 = 15656) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_272 :
    ∃ t : ℕ, step^[t] (2 * (27 * 272 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14714 = 327) (by decide : step^[15] 327 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_273 :
    ∃ t : ℕ, step^[t] (2 * (27 * 273 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14768 = 94634) (by decide : step^[14] 94634 = 2))⟩
private theorem exists_274 :
    ∃ t : ℕ, step^[t] (2 * (27 * 274 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14822 = 1319) (by decide : step^[15] 1319 = 117)) (by decide : step^[15] 117 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_275 :
    ∃ t : ℕ, step^[t] (2 * (27 * 275 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14876 = 165) (by decide : step^[14] 165 = 2))⟩
private theorem exists_276 :
    ∃ t : ℕ, step^[t] (2 * (27 * 276 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 14930 = 31894) (by decide : step^[15] 31894 = 710)) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_277 :
    ∃ t : ℕ, step^[t] (2 * (27 * 277 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14984 = 333) (by decide : step^[15] 333 = 8566)) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_278 :
    ∃ t : ℕ, step^[t] (2 * (27 * 278 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15038 = 1338) (by decide : step^[15] 1338 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_279 :
    ∃ t : ℕ, step^[t] (2 * (27 * 279 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15092 = 193414) (by decide : step^[15] 193414 = 413098)) (by decide : step^[15] 413098 = 18386)) (by decide : step^[15] 18386 = 19637)) (by decide : step^[15] 19637 = 10486)) (by decide : step^[15] 10486 = 5602)) (by decide : step^[15] 5602 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_280 :
    ∃ t : ℕ, step^[t] (2 * (27 * 280 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15146 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_281 :
    ∃ t : ℕ, step^[t] (2 * (27 * 281 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 15200 = 338) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_282 :
    ∃ t : ℕ, step^[t] (2 * (27 * 282 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 15254 = 339) (by decide : step^[15] 339 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_283 :
    ∃ t : ℕ, step^[t] (2 * (27 * 283 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15308 = 681) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_284 :
    ∃ t : ℕ, step^[t] (2 * (27 * 284 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15362 = 4103) (by decide : step^[15] 4103 = 365)) (by decide : step^[15] 365 = 782)) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_285 :
    ∃ t : ℕ, step^[t] (2 * (27 * 285 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15416 = 28) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_286 :
    ∃ t : ℕ, step^[t] (2 * (27 * 286 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15470 = 66094) (by decide : step^[15] 66094 = 5882)) (by decide : step^[15] 5882 = 43)) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_287 :
    ∃ t : ℕ, step^[t] (2 * (27 * 287 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15524 = 8290) (by decide : step^[15] 8290 = 2218)) (by decide : step^[9] 2218 = 2))⟩
private theorem exists_288 :
    ∃ t : ℕ, step^[t] (2 * (27 * 288 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15578 = 693) (by decide : step^[15] 693 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_289 :
    ∃ t : ℕ, step^[t] (2 * (27 * 289 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15632 = 8350) (by decide : step^[15] 8350 = 743)) (by decide : step^[15] 743 = 1589)) (by decide : step^[15] 1589 = 424)) (by decide : step^[15] 424 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_290 :
    ∃ t : ℕ, step^[t] (2 * (27 * 290 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15686 = 2794) (by decide : step^[15] 2794 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_291 :
    ∃ t : ℕ, step^[t] (2 * (27 * 291 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15740 = 8405) (by decide : step^[15] 8405 = 4488)) (by decide : step^[15] 4488 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_292 :
    ∃ t : ℕ, step^[t] (2 * (27 * 292 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15794 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_293 :
    ∃ t : ℕ, step^[t] (2 * (27 * 293 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15848 = 1410) (by decide : step^[15] 1410 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_294 :
    ∃ t : ℕ, step^[t] (2 * (27 * 294 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15902 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_295 :
    ∃ t : ℕ, step^[t] (2 * (27 * 295 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15956 = 34080) (by decide : step^[15] 34080 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_296 :
    ∃ t : ℕ, step^[t] (2 * (27 * 296 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 16010 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_297 :
    ∃ t : ℕ, step^[t] (2 * (27 * 297 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16064 = 4289) (by decide : step^[15] 4289 = 2294)) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_298 :
    ∃ t : ℕ, step^[t] (2 * (27 * 298 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 16118 = 358) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_299 :
    ∃ t : ℕ, step^[t] (2 * (27 * 299 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16172 = 8636) (by decide : step^[15] 8636 = 110686)) (by decide : step^[15] 110686 = 59100)) (by decide : step^[15] 59100 = 657)) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_300 :
    ∃ t : ℕ, step^[t] (2 * (27 * 300 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16226 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩

private theorem block_151_175 (i : ℕ) (hlo : 151 ≤ i) (hhi : i ≤ 175) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
private theorem block_176_200 (i : ℕ) (hlo : 176 ≤ i) (hhi : i ≤ 200) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
private theorem block_201_225 (i : ℕ) (hlo : 201 ≤ i) (hhi : i ≤ 225) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_226_250 (i : ℕ) (hlo : 226 ≤ i) (hhi : i ≤ 250) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
private theorem block_251_275 (i : ℕ) (hlo : 251 ≤ i) (hhi : i ≤ 275) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
private theorem block_276_300 (i : ℕ) (hlo : 276 ≤ i) (hhi : i ≤ 300) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem of_range (i : ℕ) (hlo : 151 ≤ i) (hN : i ≤ 300) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  rcases Nat.lt_or_ge i 176 with h176 | h176
  · exact block_151_175 i hlo (Nat.lt_succ_iff.mp h176)
  rcases Nat.lt_or_ge i 201 with h201 | h201
  · exact block_176_200 i h176 (Nat.lt_succ_iff.mp h201)
  rcases Nat.lt_or_ge i 226 with h226 | h226
  · exact block_201_225 i h201 (Nat.lt_succ_iff.mp h226)
  rcases Nat.lt_or_ge i 251 with h251 | h251
  · exact block_226_250 i h226 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge i 276 with h276 | h276
  · exact block_251_275 i h251 (Nat.lt_succ_iff.mp h276)
  exact block_276_300 i h276 hN

def H1 : Prop := ∀ i : ℕ, 150 < i → i ≤ 300 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop := ∀ i : ℕ, 300 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 151 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 300
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1
