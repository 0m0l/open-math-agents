import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H2.R1 at i = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_151 :
    ∃ t : ℕ, step^[t] (2 * (162 * 151 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 49246 = 26295) (by decide : step^[15] 26295 = 14040)) (by decide : step^[15] 14040 = 312)) (by decide : step^[14] 312 = 2))⟩
private theorem exists_152 :
    ∃ t : ℕ, step^[t] (2 * (162 * 152 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 49570 = 2206) (by decide : step^[15] 2206 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_153 :
    ∃ t : ℕ, step^[t] (2 * (162 * 153 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 49894 = 2220) (by decide : step^[15] 2220 = 1187)) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_154 :
    ∃ t : ℕ, step^[t] (2 * (162 * 154 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 50218 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_155 :
    ∃ t : ℕ, step^[t] (2 * (162 * 155 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 50542 = 4498) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_156 :
    ∃ t : ℕ, step^[t] (2 * (162 * 156 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50866 = 2266) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_157 :
    ∃ t : ℕ, step^[t] (2 * (162 * 157 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 51190 = 27334) (by decide : step^[15] 27334 = 610)) (by decide : step^[15] 610 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_158 :
    ∃ t : ℕ, step^[t] (2 * (162 * 158 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51514 = 2292) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_159 :
    ∃ t : ℕ, step^[t] (2 * (162 * 159 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51838 = 221434) (by decide : step^[15] 221434 = 236470)) (by decide : step^[15] 236470 = 10522)) (by decide : step^[15] 10522 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_160 :
    ∃ t : ℕ, step^[t] (2 * (162 * 160 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52162 = 27854) (by decide : step^[15] 27854 = 59494)) (by decide : step^[15] 59494 = 220)) (by decide : step^[15] 220 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_161 :
    ∃ t : ℕ, step^[t] (2 * (162 * 161 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 52486 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_162 :
    ∃ t : ℕ, step^[t] (2 * (162 * 162 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 52810 = 1175) (by decide : step^[15] 1175 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_163 :
    ∃ t : ℕ, step^[t] (2 * (162 * 163 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 53134 = 14186) (by decide : step^[15] 14186 = 634)) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_164 :
    ∃ t : ℕ, step^[t] (2 * (162 * 164 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 53458 = 4757) (by decide : step^[15] 4757 = 2542)) (by decide : step^[15] 2542 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_165 :
    ∃ t : ℕ, step^[t] (2 * (162 * 165 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53782 = 2393) (by decide : step^[15] 2393 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_166 :
    ∃ t : ℕ, step^[t] (2 * (162 * 166 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 54106 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_167 :
    ∃ t : ℕ, step^[t] (2 * (162 * 167 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54430 = 403) (by decide : step^[15] 403 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_168 :
    ∃ t : ℕ, step^[t] (2 * (162 * 168 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 54754 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_169 :
    ∃ t : ℕ, step^[t] (2 * (162 * 169 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 55078 = 1226) (by decide : step^[15] 1226 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_170 :
    ∃ t : ℕ, step^[t] (2 * (162 * 170 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55402 = 2470) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_171 :
    ∃ t : ℕ, step^[t] (2 * (162 * 171 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55726 = 29758) (by decide : step^[15] 29758 = 15890)) (by decide : step^[15] 15890 = 8486)) (by decide : step^[15] 8486 = 1511)) (by decide : step^[15] 1511 = 3230)) (by decide : step^[15] 3230 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_172 :
    ∃ t : ℕ, step^[t] (2 * (162 * 172 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56050 = 59858) (by decide : step^[15] 59858 = 2663)) (by decide : step^[15] 2663 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_173 :
    ∃ t : ℕ, step^[t] (2 * (162 * 173 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56374 = 120406) (by decide : step^[15] 120406 = 64294)) (by decide : step^[15] 64294 = 11446)) (by decide : step^[15] 11446 = 12226)) (by decide : step^[15] 12226 = 6530)) (by decide : step^[15] 6530 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_174 :
    ∃ t : ℕ, step^[t] (2 * (162 * 174 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 56698 = 1262) (by decide : step^[15] 1262 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_175 :
    ∃ t : ℕ, step^[t] (2 * (162 * 175 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57022 = 10150) (by decide : step^[15] 10150 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_176 :
    ∃ t : ℕ, step^[t] (2 * (162 * 176 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 57346 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_177 :
    ∃ t : ℕ, step^[t] (2 * (162 * 177 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57670 = 5134) (by decide : step^[15] 5134 = 228)) (by decide : step^[15] 228 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_178 :
    ∃ t : ℕ, step^[t] (2 * (162 * 178 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 57994 = 2582) (by decide : step^[15] 2582 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_179 :
    ∃ t : ℕ, step^[t] (2 * (162 * 179 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58318 = 124558) (by decide : step^[15] 124558 = 66507)) (by decide : step^[15] 66507 = 246)) (by decide : step^[15] 246 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_180 :
    ∃ t : ℕ, step^[t] (2 * (162 * 180 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58642 = 62626) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_181 :
    ∃ t : ℕ, step^[t] (2 * (162 * 181 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58966 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_182 :
    ∃ t : ℕ, step^[t] (2 * (162 * 182 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59290 = 5278) (by decide : step^[15] 5278 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_183 :
    ∃ t : ℕ, step^[t] (2 * (162 * 183 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59614 = 63662) (by decide : step^[15] 63662 = 2834)) (by decide : step^[15] 2834 = 758)) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_184 :
    ∃ t : ℕ, step^[t] (2 * (162 * 184 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59938 = 1334) (by decide : step^[15] 1334 = 1427)) (by decide : step^[15] 1427 = 3050)) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_185 :
    ∃ t : ℕ, step^[t] (2 * (162 * 185 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 60262 = 18) (by decide : step^[12] 18 = 2))⟩
private theorem exists_186 :
    ∃ t : ℕ, step^[t] (2 * (162 * 186 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 60586 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_187 :
    ∃ t : ℕ, step^[t] (2 * (162 * 187 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60910 = 65050) (by decide : step^[15] 65050 = 2895)) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_188 :
    ∃ t : ℕ, step^[t] (2 * (162 * 188 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61234 = 2726) (by decide : step^[15] 2726 = 11662)) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_189 :
    ∃ t : ℕ, step^[t] (2 * (162 * 189 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 61558 = 1369) (by decide : step^[15] 1369 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_190 :
    ∃ t : ℕ, step^[t] (2 * (162 * 190 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61882 = 11015) (by decide : step^[15] 11015 = 23530)) (by decide : step^[15] 23530 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_191 :
    ∃ t : ℕ, step^[t] (2 * (162 * 191 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62206 = 11071) (by decide : step^[15] 11071 = 567526)) (by decide : step^[15] 567526 = 151514)) (by decide : step^[15] 151514 = 6742)) (by decide : step^[15] 6742 = 1802)) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_192 :
    ∃ t : ℕ, step^[t] (2 * (162 * 192 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62530 = 1391) (by decide : step^[15] 1391 = 2974)) (by decide : step^[15] 2974 = 6358)) (by decide : step^[15] 6358 = 1698)) (by decide : step^[15] 1698 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_193 :
    ∃ t : ℕ, step^[t] (2 * (162 * 193 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62854 = 1398) (by decide : step^[15] 1398 = 1498)) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_194 :
    ∃ t : ℕ, step^[t] (2 * (162 * 194 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 63178 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_195 :
    ∃ t : ℕ, step^[t] (2 * (162 * 195 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63502 = 5651) (by decide : step^[15] 5651 = 251)) (by decide : step^[15] 251 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_196 :
    ∃ t : ℕ, step^[t] (2 * (162 * 196 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63826 = 136322) (by decide : step^[15] 136322 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_197 :
    ∃ t : ℕ, step^[t] (2 * (162 * 197 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64150 = 5710) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_198 :
    ∃ t : ℕ, step^[t] (2 * (162 * 198 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 64474 = 1434) (by decide : step^[15] 1434 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_199 :
    ∃ t : ℕ, step^[t] (2 * (162 * 199 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64798 = 5766) (by decide : step^[15] 5766 = 128)) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_200 :
    ∃ t : ℕ, step^[t] (2 * (162 * 200 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65122 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_201 :
    ∃ t : ℕ, step^[t] (2 * (162 * 201 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65446 = 139786) (by decide : step^[15] 139786 = 129)) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_202 :
    ∃ t : ℕ, step^[t] (2 * (162 * 202 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 65770 = 122) (by decide : step^[12] 122 = 2))⟩
private theorem exists_203 :
    ∃ t : ℕ, step^[t] (2 * (162 * 203 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 66094 = 5882) (by decide : step^[15] 5882 = 43)) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_204 :
    ∃ t : ℕ, step^[t] (2 * (162 * 204 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 66418 = 1478) (by decide : step^[11] 1478 = 2))⟩
private theorem exists_205 :
    ∃ t : ℕ, step^[t] (2 * (162 * 205 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 66742 = 35637) (by decide : step^[15] 35637 = 228346)) (by decide : step^[15] 228346 = 40641)) (by decide : step^[15] 40641 = 3617)) (by decide : step^[15] 3617 = 1934)) (by decide : step^[15] 1934 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_206 :
    ∃ t : ℕ, step^[t] (2 * (162 * 206 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67066 = 5968) (by decide : step^[15] 5968 = 1594)) (by decide : step^[15] 1594 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_207 :
    ∃ t : ℕ, step^[t] (2 * (162 * 207 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67390 = 71966) (by decide : step^[15] 71966 = 6404)) (by decide : step^[15] 6404 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_208 :
    ∃ t : ℕ, step^[t] (2 * (162 * 208 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 67714 = 753) (by decide : step^[11] 753 = 2))⟩
private theorem exists_209 :
    ∃ t : ℕ, step^[t] (2 * (162 * 209 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68038 = 126) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_210 :
    ∃ t : ℕ, step^[t] (2 * (162 * 210 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68362 = 760) (by decide : step^[15] 760 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_211 :
    ∃ t : ℕ, step^[t] (2 * (162 * 211 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68686 = 3056) (by decide : step^[15] 3056 = 1632)) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_212 :
    ∃ t : ℕ, step^[t] (2 * (162 * 212 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69010 = 6142) (by decide : step^[15] 6142 = 26243)) (by decide : step^[15] 26243 = 56051)) (by decide : step^[15] 56051 = 59856)) (by decide : step^[15] 59856 = 15980)) (by decide : step^[15] 15980 = 355)) (by decide : step^[15] 355 = 95)) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_213 :
    ∃ t : ℕ, step^[t] (2 * (162 * 213 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 69334 = 1542) (by decide : step^[15] 1542 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_214 :
    ∃ t : ℕ, step^[t] (2 * (162 * 214 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69658 = 64) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_215 :
    ∃ t : ℕ, step^[t] (2 * (162 * 215 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69982 = 149470) (by decide : step^[15] 149470 = 319234)) (by decide : step^[15] 319234 = 42614)) (by decide : step^[15] 42614 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_216 :
    ∃ t : ℕ, step^[t] (2 * (162 * 216 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 70306 = 75086) (by decide : step^[15] 75086 = 40092)) (by decide : step^[15] 40092 = 21407)) (by decide : step^[15] 21407 = 45722)) (by decide : step^[15] 45722 = 4070)) (by decide : step^[15] 4070 = 4354)) (by decide : step^[15] 4354 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_217 :
    ∃ t : ℕ, step^[t] (2 * (162 * 217 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 70630 = 6286) (by decide : step^[15] 6286 = 3358)) (by decide : step^[15] 3358 = 3590)) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_218 :
    ∃ t : ℕ, step^[t] (2 * (162 * 218 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70954 = 6317) (by decide : step^[15] 6317 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_219 :
    ∃ t : ℕ, step^[t] (2 * (162 * 219 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 71278 = 12686) (by decide : step^[15] 12686 = 564)) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_220 :
    ∃ t : ℕ, step^[t] (2 * (162 * 220 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 71602 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_221 :
    ∃ t : ℕ, step^[t] (2 * (162 * 221 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 71926 = 3200) (by decide : step^[15] 3200 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_222 :
    ∃ t : ℕ, step^[t] (2 * (162 * 222 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72250 = 38582) (by decide : step^[15] 38582 = 20602)) (by decide : step^[15] 20602 = 3670)) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_223 :
    ∃ t : ℕ, step^[t] (2 * (162 * 223 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72574 = 155003) (by decide : step^[15] 155003 = 165526)) (by decide : step^[15] 165526 = 7366)) (by decide : step^[15] 7366 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_224 :
    ∃ t : ℕ, step^[t] (2 * (162 * 224 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72898 = 1622) (by decide : step^[15] 1622 = 218)) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_225 :
    ∃ t : ℕ, step^[t] (2 * (162 * 225 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 73222 = 814) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_226 :
    ∃ t : ℕ, step^[t] (2 * (162 * 226 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73546 = 78550) (by decide : step^[15] 78550 = 1747)) (by decide : step^[15] 1747 = 933)) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_227 :
    ∃ t : ℕ, step^[t] (2 * (162 * 227 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 73870 = 39443) (by decide : step^[15] 39443 = 10530)) (by decide : step^[15] 10530 = 234)) (by decide : step^[12] 234 = 2))⟩
private theorem exists_228 :
    ∃ t : ℕ, step^[t] (2 * (162 * 228 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74194 = 79234) (by decide : step^[15] 79234 = 1763)) (by decide : step^[15] 1763 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_229 :
    ∃ t : ℕ, step^[t] (2 * (162 * 229 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74518 = 79582) (by decide : step^[15] 79582 = 84986)) (by decide : step^[15] 84986 = 15126)) (by decide : step^[15] 15126 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_230 :
    ∃ t : ℕ, step^[t] (2 * (162 * 230 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74842 = 1665) (by decide : step^[15] 1665 = 1781)) (by decide : step^[15] 1781 = 45682)) (by decide : step^[15] 45682 = 24394)) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_231 :
    ∃ t : ℕ, step^[t] (2 * (162 * 231 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75166 = 321082) (by decide : step^[15] 321082 = 7143)) (by decide : step^[15] 7143 = 1271)) (by decide : step^[15] 1271 = 32602)) (by decide : step^[15] 32602 = 17414)) (by decide : step^[15] 17414 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_232 :
    ∃ t : ℕ, step^[t] (2 * (162 * 232 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 75490 = 1680) (by decide : step^[15] 1680 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_233 :
    ∃ t : ℕ, step^[t] (2 * (162 * 233 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 75814 = 3374) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_234 :
    ∃ t : ℕ, step^[t] (2 * (162 * 234 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 76138 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_235 :
    ∃ t : ℕ, step^[t] (2 * (162 * 235 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 76462 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_236 :
    ∃ t : ℕ, step^[t] (2 * (162 * 236 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 76786 = 41002) (by decide : step^[15] 41002 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_237 :
    ∃ t : ℕ, step^[t] (2 * (162 * 237 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 77110 = 82346) (by decide : step^[15] 82346 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_238 :
    ∃ t : ℕ, step^[t] (2 * (162 * 238 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77434 = 6891) (by decide : step^[15] 6891 = 14722)) (by decide : step^[15] 14722 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_239 :
    ∃ t : ℕ, step^[t] (2 * (162 * 239 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77758 = 13839) (by decide : step^[15] 13839 = 354706)) (by decide : step^[15] 354706 = 657)) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_240 :
    ∃ t : ℕ, step^[t] (2 * (162 * 240 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78082 = 868) (by decide : step^[15] 868 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_241 :
    ∃ t : ℕ, step^[t] (2 * (162 * 241 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78406 = 3489) (by decide : step^[15] 3489 = 932)) (by decide : step^[15] 932 = 998)) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_242 :
    ∃ t : ℕ, step^[t] (2 * (162 * 242 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 78730 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_243 :
    ∃ t : ℕ, step^[t] (2 * (162 * 243 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79054 = 84422) (by decide : step^[15] 84422 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_244 :
    ∃ t : ℕ, step^[t] (2 * (162 * 244 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79378 = 21192) (by decide : step^[15] 21192 = 471)) (by decide : step^[15] 471 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_245 :
    ∃ t : ℕ, step^[t] (2 * (162 * 245 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79702 = 886) (by decide : step^[15] 886 = 39)) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_246 :
    ∃ t : ℕ, step^[t] (2 * (162 * 246 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 80026 = 3561) (by decide : step^[15] 3561 = 3804)) (by decide : step^[15] 3804 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_247 :
    ∃ t : ℕ, step^[t] (2 * (162 * 247 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80350 = 171611) (by decide : step^[15] 171611 = 15271)) (by decide : step^[15] 15271 = 8154)) (by decide : step^[15] 8154 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_248 :
    ∃ t : ℕ, step^[t] (2 * (162 * 248 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80674 = 3590) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_249 :
    ∃ t : ℕ, step^[t] (2 * (162 * 249 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80998 = 14417) (by decide : step^[15] 14417 = 1283)) (by decide : step^[15] 1283 = 686)) (by decide : step^[15] 686 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_250 :
    ∃ t : ℕ, step^[t] (2 * (162 * 250 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 81322 = 75) (by decide : step^[7] 75 = 2))⟩
private theorem exists_251 :
    ∃ t : ℕ, step^[t] (2 * (162 * 251 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81646 = 605) (by decide : step^[15] 605 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_252 :
    ∃ t : ℕ, step^[t] (2 * (162 * 252 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 81970 = 3647) (by decide : step^[15] 3647 = 93494)) (by decide : step^[15] 93494 = 99842)) (by decide : step^[15] 99842 = 555)) (by decide : step^[15] 555 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_253 :
    ∃ t : ℕ, step^[t] (2 * (162 * 253 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82294 = 7323) (by decide : step^[15] 7323 = 7821)) (by decide : step^[15] 7821 = 200474)) (by decide : step^[15] 200474 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_254 :
    ∃ t : ℕ, step^[t] (2 * (162 * 254 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 82618 = 76) (by decide : step^[15] 76 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_255 :
    ∃ t : ℕ, step^[t] (2 * (162 * 255 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 82942 = 354293) (by decide : step^[15] 354293 = 4540090)) (by decide : step^[15] 4540090 = 202010)) (by decide : step^[15] 202010 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_256 :
    ∃ t : ℕ, step^[t] (2 * (162 * 256 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83266 = 11115) (by decide : step^[15] 11115 = 989)) (by decide : step^[15] 989 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_257 :
    ∃ t : ℕ, step^[t] (2 * (162 * 257 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 83590 = 44638) (by decide : step^[15] 44638 = 11918)) (by decide : step^[15] 11918 = 12730)) (by decide : step^[15] 12730 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_258 :
    ∃ t : ℕ, step^[t] (2 * (162 * 258 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 83914 = 3734) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_259 :
    ∃ t : ℕ, step^[t] (2 * (162 * 259 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 84238 = 89962) (by decide : step^[15] 89962 = 4004)) (by decide : step^[15] 4004 = 356)) (by decide : step^[14] 356 = 2))⟩
private theorem exists_260 :
    ∃ t : ℕ, step^[t] (2 * (162 * 260 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84562 = 180610) (by decide : step^[15] 180610 = 96442)) (by decide : step^[15] 96442 = 17170)) (by decide : step^[15] 17170 = 9170)) (by decide : step^[15] 9170 = 4898)) (by decide : step^[15] 4898 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_261 :
    ∃ t : ℕ, step^[t] (2 * (162 * 261 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 84886 = 22666) (by decide : step^[15] 22666 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_262 :
    ∃ t : ℕ, step^[t] (2 * (162 * 262 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85210 = 7583) (by decide : step^[15] 7583 = 16197)) (by decide : step^[15] 16197 = 360)) (by decide : step^[15] 360 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_263 :
    ∃ t : ℕ, step^[t] (2 * (162 * 263 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 85534 = 15226) (by decide : step^[15] 15226 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_264 :
    ∃ t : ℕ, step^[t] (2 * (162 * 264 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 85858 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_265 :
    ∃ t : ℕ, step^[t] (2 * (162 * 265 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86182 = 7669) (by decide : step^[15] 7669 = 4095)) (by decide : step^[15] 4095 = 419902)) (by decide : step^[15] 419902 = 448403)) (by decide : step^[15] 448403 = 478838)) (by decide : step^[15] 478838 = 1775)) (by decide : step^[15] 1775 = 7586)) (by decide : step^[15] 7586 = 84)) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_266 :
    ∃ t : ℕ, step^[t] (2 * (162 * 266 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86506 = 7702) (by decide : step^[15] 7702 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_267 :
    ∃ t : ℕ, step^[t] (2 * (162 * 267 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86830 = 322) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_268 :
    ∃ t : ℕ, step^[t] (2 * (162 * 268 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87154 = 11634) (by decide : step^[15] 11634 = 129)) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_269 :
    ∃ t : ℕ, step^[t] (2 * (162 * 269 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 87478 = 186838) (by decide : step^[15] 186838 = 99761)) (by decide : step^[15] 99761 = 370)) (by decide : step^[15] 370 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_270 :
    ∃ t : ℕ, step^[t] (2 * (162 * 270 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 87802 = 7814) (by decide : step^[15] 7814 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_271 :
    ∃ t : ℕ, step^[t] (2 * (162 * 271 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88126 = 94109) (by decide : step^[15] 94109 = 4187)) (by decide : step^[15] 4187 = 8945)) (by decide : step^[15] 8945 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_272 :
    ∃ t : ℕ, step^[t] (2 * (162 * 272 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 88450 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_273 :
    ∃ t : ℕ, step^[t] (2 * (162 * 273 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 88774 = 1978) (by decide : step^[15] 1978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_274 :
    ∃ t : ℕ, step^[t] (2 * (162 * 274 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89098 = 23794) (by decide : step^[15] 23794 = 25414)) (by decide : step^[15] 25414 = 1131)) (by decide : step^[15] 1131 = 1210)) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_275 :
    ∃ t : ℕ, step^[t] (2 * (162 * 275 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 89422 = 95494) (by decide : step^[15] 95494 = 2126)) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_276 :
    ∃ t : ℕ, step^[t] (2 * (162 * 276 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 89746 = 3993) (by decide : step^[15] 3993 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_277 :
    ∃ t : ℕ, step^[t] (2 * (162 * 277 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 90070 = 48093) (by decide : step^[15] 48093 = 1070)) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_278 :
    ∃ t : ℕ, step^[t] (2 * (162 * 278 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 90394 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_279 :
    ∃ t : ℕ, step^[t] (2 * (162 * 279 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 90718 = 24219) (by decide : step^[15] 24219 = 51728)) (by decide : step^[15] 51728 = 55241)) (by decide : step^[15] 55241 = 58994)) (by decide : step^[15] 58994 = 7875)) (by decide : step^[15] 7875 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_280 :
    ∃ t : ℕ, step^[t] (2 * (162 * 280 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91042 = 2026) (by decide : step^[15] 2026 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_281 :
    ∃ t : ℕ, step^[t] (2 * (162 * 281 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 91366 = 4065) (by decide : step^[15] 4065 = 4343)) (by decide : step^[15] 4343 = 111334)) (by decide : step^[15] 111334 = 9908)) (by decide : step^[15] 9908 = 21166)) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_282 :
    ∃ t : ℕ, step^[t] (2 * (162 * 282 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 91690 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_283 :
    ∃ t : ℕ, step^[t] (2 * (162 * 283 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92014 = 16378) (by decide : step^[15] 16378 = 69982)) (by decide : step^[15] 69982 = 149470)) (by decide : step^[15] 149470 = 319234)) (by decide : step^[15] 319234 = 42614)) (by decide : step^[15] 42614 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_284 :
    ∃ t : ℕ, step^[t] (2 * (162 * 284 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 92338 = 2054) (by decide : step^[15] 2054 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_285 :
    ∃ t : ℕ, step^[t] (2 * (162 * 285 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92662 = 98954) (by decide : step^[15] 98954 = 183)) (by decide : step^[15] 183 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_286 :
    ∃ t : ℕ, step^[t] (2 * (162 * 286 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92986 = 198610) (by decide : step^[15] 198610 = 212093)) (by decide : step^[15] 212093 = 5435746)) (by decide : step^[15] 5435746 = 60465)) (by decide : step^[15] 60465 = 5381)) (by decide : step^[15] 5381 = 5750)) (by decide : step^[15] 5750 = 512)) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_287 :
    ∃ t : ℕ, step^[t] (2 * (162 * 287 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93310 = 16607) (by decide : step^[15] 16607 = 851290)) (by decide : step^[15] 851290 = 9469)) (by decide : step^[15] 9469 = 10114)) (by decide : step^[15] 10114 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_288 :
    ∃ t : ℕ, step^[t] (2 * (162 * 288 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 93634 = 99994) (by decide : step^[15] 99994 = 741)) (by decide : step^[15] 741 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_289 :
    ∃ t : ℕ, step^[t] (2 * (162 * 289 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 93958 = 4181) (by decide : step^[15] 4181 = 558)) (by decide : step^[15] 558 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_290 :
    ∃ t : ℕ, step^[t] (2 * (162 * 290 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 94282 = 2098) (by decide : step^[15] 2098 = 93)) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_291 :
    ∃ t : ℕ, step^[t] (2 * (162 * 291 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 94606 = 4209) (by decide : step^[15] 4209 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_292 :
    ∃ t : ℕ, step^[t] (2 * (162 * 292 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 94930 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_293 :
    ∃ t : ℕ, step^[t] (2 * (162 * 293 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95254 = 8477) (by decide : step^[15] 8477 = 377)) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_294 :
    ∃ t : ℕ, step^[t] (2 * (162 * 294 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95578 = 25522) (by decide : step^[15] 25522 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_295 :
    ∃ t : ℕ, step^[t] (2 * (162 * 295 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 95902 = 8534) (by decide : step^[15] 8534 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_296 :
    ∃ t : ℕ, step^[t] (2 * (162 * 296 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96226 = 8566) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_297 :
    ∃ t : ℕ, step^[t] (2 * (162 * 297 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 96550 = 8592) (by decide : step^[15] 8592 = 4589)) (by decide : step^[15] 4589 = 1226)) (by decide : step^[15] 1226 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_298 :
    ∃ t : ℕ, step^[t] (2 * (162 * 298 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 96874 = 8626) (by decide : step^[15] 8626 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_299 :
    ∃ t : ℕ, step^[t] (2 * (162 * 299 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97198 = 8650) (by decide : step^[15] 8650 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_300 :
    ∃ t : ℕ, step^[t] (2 * (162 * 300 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97522 = 104146) (by decide : step^[15] 104146 = 55610)) (by decide : step^[15] 55610 = 4949)) (by decide : step^[15] 4949 = 15862)) (by decide : step^[15] 15862 = 16942)) (by decide : step^[15] 16942 = 1508)) (by decide : step^[15] 1508 = 806)) (by decide : step^[11] 806 = 2))⟩

private theorem block_151_175 (i : ℕ) (hlo : 151 ≤ i) (hhi : i ≤ 175) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 150 < i → i ≤ 300 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop := ∀ i : ℕ, 300 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 151 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 300
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1
