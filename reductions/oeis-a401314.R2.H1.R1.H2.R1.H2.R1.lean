import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H2.R1 at i = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_151 :
    ∃ t : ℕ, step^[t] (2 * (54 * 151 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16342 = 8727) (by decide : step^[15] 8727 = 9320)) (by decide : step^[15] 9320 = 4978)) (by decide : step^[15] 4978 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_152 :
    ∃ t : ℕ, step^[t] (2 * (54 * 152 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16450 = 4394) (by decide : step^[15] 4394 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_153 :
    ∃ t : ℕ, step^[t] (2 * (54 * 153 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16558 = 737) (by decide : step^[15] 737 = 789)) (by decide : step^[15] 789 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_154 :
    ∃ t : ℕ, step^[t] (2 * (54 * 154 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16666 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_155 :
    ∃ t : ℕ, step^[t] (2 * (54 * 155 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16774 = 1493) (by decide : step^[15] 1493 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_156 :
    ∃ t : ℕ, step^[t] (2 * (54 * 156 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 16882 = 18034) (by decide : step^[15] 18034 = 200)) (by decide : step^[9] 200 = 2))⟩
private theorem exists_157 :
    ∃ t : ℕ, step^[t] (2 * (54 * 157 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16990 = 4536) (by decide : step^[15] 4536 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_158 :
    ∃ t : ℕ, step^[t] (2 * (54 * 158 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17098 = 382) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_159 :
    ∃ t : ℕ, step^[t] (2 * (54 * 159 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17206 = 36754) (by decide : step^[15] 36754 = 1635)) (by decide : step^[15] 1635 = 874)) (by decide : step^[15] 874 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_160 :
    ∃ t : ℕ, step^[t] (2 * (54 * 160 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17314 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_161 :
    ∃ t : ℕ, step^[t] (2 * (54 * 161 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17422 = 18610) (by decide : step^[15] 18610 = 2486)) (by decide : step^[15] 2486 = 221)) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_162 :
    ∃ t : ℕ, step^[t] (2 * (54 * 162 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17530 = 780) (by decide : step^[15] 780 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_163 :
    ∃ t : ℕ, step^[t] (2 * (54 * 163 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17638 = 9422) (by decide : step^[15] 9422 = 838)) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_164 :
    ∃ t : ℕ, step^[t] (2 * (54 * 164 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17746 = 37907) (by decide : step^[15] 37907 = 40481)) (by decide : step^[15] 40481 = 43234)) (by decide : step^[15] 43234 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_165 :
    ∃ t : ℕ, step^[t] (2 * (54 * 165 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17854 = 3178) (by decide : step^[15] 3178 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_166 :
    ∃ t : ℕ, step^[t] (2 * (54 * 166 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17962 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_167 :
    ∃ t : ℕ, step^[t] (2 * (54 * 167 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 18070 = 402) (by decide : step^[10] 402 = 2))⟩
private theorem exists_168 :
    ∃ t : ℕ, step^[t] (2 * (54 * 168 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18178 = 2427) (by decide : step^[15] 2427 = 648)) (by decide : step^[15] 648 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_169 :
    ∃ t : ℕ, step^[t] (2 * (54 * 169 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18286 = 135) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_170 :
    ∃ t : ℕ, step^[t] (2 * (54 * 170 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18394 = 19654) (by decide : step^[15] 19654 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_171 :
    ∃ t : ℕ, step^[t] (2 * (54 * 171 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 18502 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_172 :
    ∃ t : ℕ, step^[t] (2 * (54 * 172 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18610 = 2486) (by decide : step^[15] 2486 = 221)) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_173 :
    ∃ t : ℕ, step^[t] (2 * (54 * 173 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18718 = 1666) (by decide : step^[15] 1666 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_174 :
    ∃ t : ℕ, step^[t] (2 * (54 * 174 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 18826 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_175 :
    ∃ t : ℕ, step^[t] (2 * (54 * 175 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18934 = 20222) (by decide : step^[15] 20222 = 86386)) (by decide : step^[15] 86386 = 1922)) (by decide : step^[15] 1922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_176 :
    ∃ t : ℕ, step^[t] (2 * (54 * 176 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 19042 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_177 :
    ∃ t : ℕ, step^[t] (2 * (54 * 177 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19150 = 40904) (by decide : step^[15] 40904 = 21842)) (by decide : step^[15] 21842 = 46655)) (by decide : step^[15] 46655 = 1195742)) (by decide : step^[15] 1195742 = 2553802)) (by decide : step^[15] 2553802 = 4734)) (by decide : step^[15] 4734 = 20230)) (by decide : step^[15] 20230 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_178 :
    ∃ t : ℕ, step^[t] (2 * (54 * 178 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19258 = 41146) (by decide : step^[15] 41146 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_179 :
    ∃ t : ℕ, step^[t] (2 * (54 * 179 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19366 = 20686) (by decide : step^[15] 20686 = 22092)) (by decide : step^[15] 22092 = 11798)) (by decide : step^[15] 11798 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_180 :
    ∃ t : ℕ, step^[t] (2 * (54 * 180 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19474 = 10402) (by decide : step^[15] 10402 = 926)) (by decide : step^[15] 926 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_181 :
    ∃ t : ℕ, step^[t] (2 * (54 * 181 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19582 = 3485) (by decide : step^[15] 3485 = 7450)) (by decide : step^[15] 7450 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_182 :
    ∃ t : ℕ, step^[t] (2 * (54 * 182 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19690 = 1754) (by decide : step^[15] 1754 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_183 :
    ∃ t : ℕ, step^[t] (2 * (54 * 183 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19798 = 2643) (by decide : step^[15] 2643 = 2823)) (by decide : step^[15] 2823 = 6034)) (by decide : step^[15] 6034 = 3226)) (by decide : step^[12] 3226 = 2))⟩
private theorem exists_184 :
    ∃ t : ℕ, step^[t] (2 * (54 * 184 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19906 = 21262) (by decide : step^[15] 21262 = 473)) (by decide : step^[15] 473 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_185 :
    ∃ t : ℕ, step^[t] (2 * (54 * 185 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20014 = 3563) (by decide : step^[15] 3563 = 7613)) (by decide : step^[15] 7613 = 4065)) (by decide : step^[15] 4065 = 4343)) (by decide : step^[15] 4343 = 111334)) (by decide : step^[15] 111334 = 9908)) (by decide : step^[15] 9908 = 21166)) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_186 :
    ∃ t : ℕ, step^[t] (2 * (54 * 186 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 20122 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_187 :
    ∃ t : ℕ, step^[t] (2 * (54 * 187 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 20230 = 450) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_188 :
    ∃ t : ℕ, step^[t] (2 * (54 * 188 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20338 = 5434) (by decide : step^[15] 5434 = 2906)) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_189 :
    ∃ t : ℕ, step^[t] (2 * (54 * 189 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20446 = 1819) (by decide : step^[15] 1819 = 7775)) (by decide : step^[15] 7775 = 16607)) (by decide : step^[15] 16607 = 851290)) (by decide : step^[15] 851290 = 9469)) (by decide : step^[15] 9469 = 10114)) (by decide : step^[15] 10114 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_190 :
    ∃ t : ℕ, step^[t] (2 * (54 * 190 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 20554 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_191 :
    ∃ t : ℕ, step^[t] (2 * (54 * 191 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20662 = 22067) (by decide : step^[15] 22067 = 565582)) (by decide : step^[15] 565582 = 603971)) (by decide : step^[15] 603971 = 161241)) (by decide : step^[15] 161241 = 14350)) (by decide : step^[15] 14350 = 1277)) (by decide : step^[15] 1277 = 1366)) (by decide : step^[15] 1366 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_192 :
    ∃ t : ℕ, step^[t] (2 * (54 * 192 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20770 = 924) (by decide : step^[15] 924 = 494)) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_193 :
    ∃ t : ℕ, step^[t] (2 * (54 * 193 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20878 = 11150) (by decide : step^[15] 11150 = 2978)) (by decide : step^[15] 2978 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_194 :
    ∃ t : ℕ, step^[t] (2 * (54 * 194 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20986 = 155) (by decide : step^[15] 155 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_195 :
    ∃ t : ℕ, step^[t] (2 * (54 * 195 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21094 = 470) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_196 :
    ∃ t : ℕ, step^[t] (2 * (54 * 196 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 21202 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_197 :
    ∃ t : ℕ, step^[t] (2 * (54 * 197 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21310 = 22758) (by decide : step^[15] 22758 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_198 :
    ∃ t : ℕ, step^[t] (2 * (54 * 198 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 21418 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_199 :
    ∃ t : ℕ, step^[t] (2 * (54 * 199 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 21526 = 1916) (by decide : step^[15] 1916 = 2050)) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_200 :
    ∃ t : ℕ, step^[t] (2 * (54 * 200 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21634 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_201 :
    ∃ t : ℕ, step^[t] (2 * (54 * 201 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21742 = 161) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_202 :
    ∃ t : ℕ, step^[t] (2 * (54 * 202 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21850 = 121) (by decide : step^[15] 121 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_203 :
    ∃ t : ℕ, step^[t] (2 * (54 * 203 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21958 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_204 :
    ∃ t : ℕ, step^[t] (2 * (54 * 204 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22066 = 23570) (by decide : step^[15] 23570 = 524)) (by decide : step^[15] 524 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_205 :
    ∃ t : ℕ, step^[t] (2 * (54 * 205 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22174 = 1973) (by decide : step^[15] 1973 = 527)) (by decide : step^[15] 527 = 13534)) (by decide : step^[15] 13534 = 7227)) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_206 :
    ∃ t : ℕ, step^[t] (2 * (54 * 206 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22282 = 11906) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_207 :
    ∃ t : ℕ, step^[t] (2 * (54 * 207 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22390 = 996) (by decide : step^[15] 996 = 1066)) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_208 :
    ∃ t : ℕ, step^[t] (2 * (54 * 208 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22498 = 83) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_209 :
    ∃ t : ℕ, step^[t] (2 * (54 * 209 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22606 = 1006) (by decide : step^[15] 1006 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_210 :
    ∃ t : ℕ, step^[t] (2 * (54 * 210 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22714 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_211 :
    ∃ t : ℕ, step^[t] (2 * (54 * 211 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22822 = 2031) (by decide : step^[15] 2031 = 361)) (by decide : step^[15] 361 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_212 :
    ∃ t : ℕ, step^[t] (2 * (54 * 212 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22930 = 510) (by decide : step^[15] 510 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_213 :
    ∃ t : ℕ, step^[t] (2 * (54 * 213 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23038 = 98414) (by decide : step^[15] 98414 = 210194)) (by decide : step^[15] 210194 = 9352)) (by decide : step^[15] 9352 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_214 :
    ∃ t : ℕ, step^[t] (2 * (54 * 214 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23146 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_215 :
    ∃ t : ℕ, step^[t] (2 * (54 * 215 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23254 = 24838) (by decide : step^[15] 24838 = 1106)) (by decide : step^[15] 1106 = 1184)) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_216 :
    ∃ t : ℕ, step^[t] (2 * (54 * 216 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23362 = 3119) (by decide : step^[15] 3119 = 277)) (by decide : step^[15] 277 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_217 :
    ∃ t : ℕ, step^[t] (2 * (54 * 217 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23470 = 1044) (by decide : step^[15] 1044 = 6698)) (by decide : step^[15] 6698 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_218 :
    ∃ t : ℕ, step^[t] (2 * (54 * 218 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23578 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_219 :
    ∃ t : ℕ, step^[t] (2 * (54 * 219 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23686 = 527) (by decide : step^[15] 527 = 13534)) (by decide : step^[15] 13534 = 7227)) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_220 :
    ∃ t : ℕ, step^[t] (2 * (54 * 220 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23794 = 25414) (by decide : step^[15] 25414 = 1131)) (by decide : step^[15] 1131 = 1210)) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_221 :
    ∃ t : ℕ, step^[t] (2 * (54 * 221 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23902 = 1063) (by decide : step^[15] 1063 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_222 :
    ∃ t : ℕ, step^[t] (2 * (54 * 222 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 24010 = 267) (by decide : step^[12] 267 = 2))⟩
private theorem exists_223 :
    ∃ t : ℕ, step^[t] (2 * (54 * 223 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24118 = 51515) (by decide : step^[15] 51515 = 2292)) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_224 :
    ∃ t : ℕ, step^[t] (2 * (54 * 224 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 24226 = 2156) (by decide : step^[15] 2156 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_225 :
    ∃ t : ℕ, step^[t] (2 * (54 * 225 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 24334 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_226 :
    ∃ t : ℕ, step^[t] (2 * (54 * 226 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24442 = 2175) (by decide : step^[15] 2175 = 9294)) (by decide : step^[15] 9294 = 827)) (by decide : step^[15] 827 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_227 :
    ∃ t : ℕ, step^[t] (2 * (54 * 227 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24550 = 1092) (by decide : step^[15] 1092 = 1167)) (by decide : step^[15] 1167 = 1247)) (by decide : step^[15] 1247 = 63970)) (by decide : step^[15] 63970 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_228 :
    ∃ t : ℕ, step^[t] (2 * (54 * 228 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24658 = 13167) (by decide : step^[15] 13167 = 2343)) (by decide : step^[15] 2343 = 208)) (by decide : step^[15] 208 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_229 :
    ∃ t : ℕ, step^[t] (2 * (54 * 229 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24766 = 26450) (by decide : step^[15] 26450 = 28248)) (by decide : step^[15] 28248 = 3771)) (by decide : step^[15] 3771 = 671)) (by decide : step^[15] 671 = 2870)) (by decide : step^[15] 2870 = 255)) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_230 :
    ∃ t : ℕ, step^[t] (2 * (54 * 230 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 24874 = 554) (by decide : step^[8] 554 = 2))⟩
private theorem exists_231 :
    ∃ t : ℕ, step^[t] (2 * (54 * 231 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 24982 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_232 :
    ∃ t : ℕ, step^[t] (2 * (54 * 232 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25090 = 139) (by decide : step^[15] 139 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_233 :
    ∃ t : ℕ, step^[t] (2 * (54 * 233 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25198 = 2242) (by decide : step^[15] 2242 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_234 :
    ∃ t : ℕ, step^[t] (2 * (54 * 234 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25306 = 27034) (by decide : step^[15] 27034 = 2410)) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_235 :
    ∃ t : ℕ, step^[t] (2 * (54 * 235 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25414 = 1131) (by decide : step^[15] 1131 = 1210)) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_236 :
    ∃ t : ℕ, step^[t] (2 * (54 * 236 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25522 = 284) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_237 :
    ∃ t : ℕ, step^[t] (2 * (54 * 237 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25630 = 4562) (by decide : step^[15] 4562 = 2438)) (by decide : step^[15] 2438 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_238 :
    ∃ t : ℕ, step^[t] (2 * (54 * 238 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25738 = 573) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_239 :
    ∃ t : ℕ, step^[t] (2 * (54 * 239 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25846 = 6902) (by decide : step^[15] 6902 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_240 :
    ∃ t : ℕ, step^[t] (2 * (54 * 240 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25954 = 144) (by decide : step^[15] 144 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_241 :
    ∃ t : ℕ, step^[t] (2 * (54 * 241 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26062 = 27833) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_242 :
    ∃ t : ℕ, step^[t] (2 * (54 * 242 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26170 = 582) (by decide : step^[15] 582 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_243 :
    ∃ t : ℕ, step^[t] (2 * (54 * 243 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26278 = 4677) (by decide : step^[15] 4677 = 2498)) (by decide : step^[15] 2498 = 2672)) (by decide : step^[15] 2672 = 34262)) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_244 :
    ∃ t : ℕ, step^[t] (2 * (54 * 244 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26386 = 14090) (by decide : step^[15] 14090 = 627)) (by decide : step^[15] 627 = 8050)) (by decide : step^[15] 8050 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_245 :
    ∃ t : ℕ, step^[t] (2 * (54 * 245 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26494 = 56588) (by decide : step^[15] 56588 = 2518)) (by decide : step^[15] 2518 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_246 :
    ∃ t : ℕ, step^[t] (2 * (54 * 246 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26602 = 4738) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_247 :
    ∃ t : ℕ, step^[t] (2 * (54 * 247 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26710 = 148) (by decide : step^[15] 148 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_248 :
    ∃ t : ℕ, step^[t] (2 * (54 * 248 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26818 = 1193) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_249 :
    ∃ t : ℕ, step^[t] (2 * (54 * 249 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 26926 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_250 :
    ∃ t : ℕ, step^[t] (2 * (54 * 250 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 27034 = 2410) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_251 :
    ∃ t : ℕ, step^[t] (2 * (54 * 251 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27142 = 14498) (by decide : step^[15] 14498 = 645)) (by decide : step^[15] 645 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_252 :
    ∃ t : ℕ, step^[t] (2 * (54 * 252 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27250 = 14552) (by decide : step^[15] 14552 = 15550)) (by decide : step^[15] 15550 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_253 :
    ∃ t : ℕ, step^[t] (2 * (54 * 253 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 27358 = 29218) (by decide : step^[15] 29218 = 326)) (by decide : step^[15] 326 = 2))⟩
private theorem exists_254 :
    ∃ t : ℕ, step^[t] (2 * (54 * 254 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27466 = 2446) (by decide : step^[15] 2446 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_255 :
    ∃ t : ℕ, step^[t] (2 * (54 * 255 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 27574 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_256 :
    ∃ t : ℕ, step^[t] (2 * (54 * 256 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27682 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_257 :
    ∃ t : ℕ, step^[t] (2 * (54 * 257 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27790 = 1236) (by decide : step^[15] 1236 = 2642)) (by decide : step^[15] 2642 = 5650)) (by decide : step^[15] 5650 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_258 :
    ∃ t : ℕ, step^[t] (2 * (54 * 258 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27898 = 29798) (by decide : step^[15] 29798 = 2652)) (by decide : step^[15] 2652 = 2834)) (by decide : step^[15] 2834 = 758)) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_259 :
    ∃ t : ℕ, step^[t] (2 * (54 * 259 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 28006 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_260 :
    ∃ t : ℕ, step^[t] (2 * (54 * 260 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28114 = 7506) (by decide : step^[15] 7506 = 16037)) (by decide : step^[15] 16037 = 1427)) (by decide : step^[15] 1427 = 3050)) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_261 :
    ∃ t : ℕ, step^[t] (2 * (54 * 261 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28222 = 2511) (by decide : step^[15] 2511 = 2682)) (by decide : step^[15] 2682 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_262 :
    ∃ t : ℕ, step^[t] (2 * (54 * 262 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28330 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_263 :
    ∃ t : ℕ, step^[t] (2 * (54 * 263 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28438 = 30374) (by decide : step^[15] 30374 = 5406)) (by decide : step^[15] 5406 = 11554)) (by decide : step^[15] 11554 = 257)) (by decide : step^[15] 257 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_264 :
    ∃ t : ℕ, step^[t] (2 * (54 * 264 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28546 = 635) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_265 :
    ∃ t : ℕ, step^[t] (2 * (54 * 265 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28654 = 15302) (by decide : step^[15] 15302 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_266 :
    ∃ t : ℕ, step^[t] (2 * (54 * 266 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 28762 = 1282) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_267 :
    ∃ t : ℕ, step^[t] (2 * (54 * 267 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 28870 = 1286) (by decide : step^[15] 1286 = 2))⟩
private theorem exists_268 :
    ∃ t : ℕ, step^[t] (2 * (54 * 268 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28978 = 15478) (by decide : step^[15] 15478 = 344)) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_269 :
    ∃ t : ℕ, step^[t] (2 * (54 * 269 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29086 = 62126) (by decide : step^[15] 62126 = 1382)) (by decide : step^[15] 1382 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_270 :
    ∃ t : ℕ, step^[t] (2 * (54 * 270 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 29194 = 81) (by decide : step^[14] 81 = 2))⟩
private theorem exists_271 :
    ∃ t : ℕ, step^[t] (2 * (54 * 271 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29302 = 1304) (by decide : step^[15] 1304 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_272 :
    ∃ t : ℕ, step^[t] (2 * (54 * 272 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29410 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_273 :
    ∃ t : ℕ, step^[t] (2 * (54 * 273 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 29518 = 1313) (by decide : step^[15] 1313 = 2))⟩
private theorem exists_274 :
    ∃ t : ℕ, step^[t] (2 * (54 * 274 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29626 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_275 :
    ∃ t : ℕ, step^[t] (2 * (54 * 275 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29734 = 661) (by decide : step^[15] 661 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_276 :
    ∃ t : ℕ, step^[t] (2 * (54 * 276 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29842 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_277 :
    ∃ t : ℕ, step^[t] (2 * (54 * 277 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29950 = 63969) (by decide : step^[15] 63969 = 68314)) (by decide : step^[15] 68314 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_278 :
    ∃ t : ℕ, step^[t] (2 * (54 * 278 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30058 = 670) (by decide : step^[15] 670 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_279 :
    ∃ t : ℕ, step^[t] (2 * (54 * 279 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30166 = 32218) (by decide : step^[15] 32218 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_280 :
    ∃ t : ℕ, step^[t] (2 * (54 * 280 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 30274 = 8086) (by decide : step^[14] 8086 = 2))⟩
private theorem exists_281 :
    ∃ t : ℕ, step^[t] (2 * (54 * 281 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30382 = 16226) (by decide : step^[15] 16226 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_282 :
    ∃ t : ℕ, step^[t] (2 * (54 * 282 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 30490 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_283 :
    ∃ t : ℕ, step^[t] (2 * (54 * 283 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30598 = 2723) (by decide : step^[15] 2723 = 34910)) (by decide : step^[15] 34910 = 37282)) (by decide : step^[15] 37282 = 829)) (by decide : step^[15] 829 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_284 :
    ∃ t : ℕ, step^[t] (2 * (54 * 284 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30706 = 16397) (by decide : step^[15] 16397 = 210134)) (by decide : step^[15] 210134 = 2337)) (by decide : step^[15] 2337 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_285 :
    ∃ t : ℕ, step^[t] (2 * (54 * 285 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 30814 = 16454) (by decide : step^[15] 16454 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_286 :
    ∃ t : ℕ, step^[t] (2 * (54 * 286 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30922 = 2753) (by decide : step^[15] 2753 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_287 :
    ∃ t : ℕ, step^[t] (2 * (54 * 287 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31030 = 16569) (by decide : step^[15] 16569 = 17698)) (by decide : step^[15] 17698 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_288 :
    ∃ t : ℕ, step^[t] (2 * (54 * 288 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31138 = 33262) (by decide : step^[15] 33262 = 2960)) (by decide : step^[15] 2960 = 791)) (by decide : step^[15] 791 = 20302)) (by decide : step^[15] 20302 = 10841)) (by decide : step^[15] 10841 = 11582)) (by decide : step^[15] 11582 = 24740)) (by decide : step^[15] 24740 = 26422)) (by decide : step^[15] 26422 = 2351)) (by decide : step^[15] 2351 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_289 :
    ∃ t : ℕ, step^[t] (2 * (54 * 289 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31246 = 66742) (by decide : step^[15] 66742 = 35637)) (by decide : step^[15] 35637 = 228346)) (by decide : step^[15] 228346 = 40641)) (by decide : step^[15] 40641 = 3617)) (by decide : step^[15] 3617 = 1934)) (by decide : step^[15] 1934 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_290 :
    ∃ t : ℕ, step^[t] (2 * (54 * 290 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31354 = 1395) (by decide : step^[15] 1395 = 35782)) (by decide : step^[15] 35782 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_291 :
    ∃ t : ℕ, step^[t] (2 * (54 * 291 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31462 = 1400) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_292 :
    ∃ t : ℕ, step^[t] (2 * (54 * 292 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31570 = 2809) (by decide : step^[15] 2809 = 1502)) (by decide : step^[15] 1502 = 3212)) (by decide : step^[15] 3212 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_293 :
    ∃ t : ℕ, step^[t] (2 * (54 * 293 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 31678 = 135322) (by decide : step^[15] 135322 = 6022)) (by decide : step^[15] 6022 = 536)) (by decide : step^[12] 536 = 2))⟩
private theorem exists_294 :
    ∃ t : ℕ, step^[t] (2 * (54 * 294 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31786 = 708) (by decide : step^[15] 708 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_295 :
    ∃ t : ℕ, step^[t] (2 * (54 * 295 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31894 = 710) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_296 :
    ∃ t : ℕ, step^[t] (2 * (54 * 296 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32002 = 17090) (by decide : step^[15] 17090 = 2282)) (by decide : step^[15] 2282 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_297 :
    ∃ t : ℕ, step^[t] (2 * (54 * 297 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32110 = 34294) (by decide : step^[15] 34294 = 18312)) (by decide : step^[15] 18312 = 1630)) (by decide : step^[15] 1630 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_298 :
    ∃ t : ℕ, step^[t] (2 * (54 * 298 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32218 = 119) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_299 :
    ∃ t : ℕ, step^[t] (2 * (54 * 299 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32326 = 1439) (by decide : step^[15] 1439 = 3075)) (by decide : step^[15] 3075 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_300 :
    ∃ t : ℕ, step^[t] (2 * (54 * 300 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32434 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩

private theorem block_151_175 (i : ℕ) (hlo : 151 ≤ i) (hhi : i ≤ 175) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 150 < i → i ≤ 300 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop := ∀ i : ℕ, 300 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 151 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 300
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1
