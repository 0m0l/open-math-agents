import OMAReductions.R_oeis_a401314_R2_H1_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H1.R1 at i = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_151 :
    ∃ t : ℕ, step^[t] (2 * (9 * 151 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2732 = 365) (by decide : step^[15] 365 = 782)) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_152 :
    ∃ t : ℕ, step^[t] (2 * (9 * 152 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2750 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_153 :
    ∃ t : ℕ, step^[t] (2 * (9 * 153 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2768 = 370) (by decide : step^[15] 370 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_154 :
    ∃ t : ℕ, step^[t] (2 * (9 * 154 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2786 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_155 :
    ∃ t : ℕ, step^[t] (2 * (9 * 155 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2804 = 35950) (by decide : step^[15] 35950 = 153574)) (by decide : step^[15] 153574 = 6833)) (by decide : step^[15] 6833 = 152)) (by decide : step^[15] 152 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_156 :
    ∃ t : ℕ, step^[t] (2 * (9 * 156 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2822 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_157 :
    ∃ t : ℕ, step^[t] (2 * (9 * 157 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2840 = 1518) (by decide : step^[15] 1518 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_158 :
    ∃ t : ℕ, step^[t] (2 * (9 * 158 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2858 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_159 :
    ∃ t : ℕ, step^[t] (2 * (9 * 159 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2876 = 1536) (by decide : step^[15] 1536 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_160 :
    ∃ t : ℕ, step^[t] (2 * (9 * 160 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2894 = 3094) (by decide : step^[15] 3094 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_161 :
    ∃ t : ℕ, step^[t] (2 * (9 * 161 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2912 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_162 :
    ∃ t : ℕ, step^[t] (2 * (9 * 162 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2930 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_163 :
    ∃ t : ℕ, step^[t] (2 * (9 * 163 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2948 = 37798) (by decide : step^[15] 37798 = 1682)) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_164 :
    ∃ t : ℕ, step^[t] (2 * (9 * 164 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2966 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_165 :
    ∃ t : ℕ, step^[t] (2 * (9 * 165 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2984 = 3190) (by decide : step^[15] 3190 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_166 :
    ∃ t : ℕ, step^[t] (2 * (9 * 166 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3002 = 538) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_167 :
    ∃ t : ℕ, step^[t] (2 * (9 * 167 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3020 = 269) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_168 :
    ∃ t : ℕ, step^[t] (2 * (9 * 168 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3038 = 3246) (by decide : step^[15] 3246 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_169 :
    ∃ t : ℕ, step^[t] (2 * (9 * 169 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3056 = 1632) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_170 :
    ∃ t : ℕ, step^[t] (2 * (9 * 170 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3074 = 411) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_171 :
    ∃ t : ℕ, step^[t] (2 * (9 * 171 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3092 = 1651) (by decide : step^[15] 1651 = 10586)) (by decide : step^[15] 10586 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_172 :
    ∃ t : ℕ, step^[t] (2 * (9 * 172 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3110 = 138) (by decide : step^[7] 138 = 2))⟩
private theorem exists_173 :
    ∃ t : ℕ, step^[t] (2 * (9 * 173 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3128 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_174 :
    ∃ t : ℕ, step^[t] (2 * (9 * 174 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3146 = 140) (by decide : step^[15] 140 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_175 :
    ∃ t : ℕ, step^[t] (2 * (9 * 175 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3164 = 3382) (by decide : step^[15] 3382 = 3614)) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_176 :
    ∃ t : ℕ, step^[t] (2 * (9 * 176 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3182 = 13606) (by decide : step^[15] 13606 = 1211)) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_177 :
    ∃ t : ℕ, step^[t] (2 * (9 * 177 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3200 = 71) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_178 :
    ∃ t : ℕ, step^[t] (2 * (9 * 178 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3218 = 3442) (by decide : step^[15] 3442 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_179 :
    ∃ t : ℕ, step^[t] (2 * (9 * 179 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3236 = 864) (by decide : step^[15] 864 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_180 :
    ∃ t : ℕ, step^[t] (2 * (9 * 180 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3254 = 3478) (by decide : step^[15] 3478 = 1862)) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_181 :
    ∃ t : ℕ, step^[t] (2 * (9 * 181 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3272 = 36) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_182 :
    ∃ t : ℕ, step^[t] (2 * (9 * 182 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3290 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_183 :
    ∃ t : ℕ, step^[t] (2 * (9 * 183 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3308 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_184 :
    ∃ t : ℕ, step^[t] (2 * (9 * 184 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3326 = 7107) (by decide : step^[15] 7107 = 7594)) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_185 :
    ∃ t : ℕ, step^[t] (2 * (9 * 185 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3344 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_186 :
    ∃ t : ℕ, step^[t] (2 * (9 * 186 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3362 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_187 :
    ∃ t : ℕ, step^[t] (2 * (9 * 187 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3380 = 7222) (by decide : step^[15] 7222 = 15430)) (by decide : step^[15] 15430 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_188 :
    ∃ t : ℕ, step^[t] (2 * (9 * 188 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3398 = 303) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_189 :
    ∃ t : ℕ, step^[t] (2 * (9 * 189 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3416 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_190 :
    ∃ t : ℕ, step^[t] (2 * (9 * 190 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3434 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_191 :
    ∃ t : ℕ, step^[t] (2 * (9 * 191 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3452 = 1844) (by decide : step^[15] 1844 = 3941)) (by decide : step^[15] 3941 = 4211)) (by decide : step^[15] 4211 = 4498)) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_192 :
    ∃ t : ℕ, step^[t] (2 * (9 * 192 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3470 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_193 :
    ∃ t : ℕ, step^[t] (2 * (9 * 193 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3488 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_194 :
    ∃ t : ℕ, step^[t] (2 * (9 * 194 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3506 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_195 :
    ∃ t : ℕ, step^[t] (2 * (9 * 195 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3524 = 45178) (by decide : step^[15] 45178 = 4022)) (by decide : step^[15] 4022 = 2150)) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_196 :
    ∃ t : ℕ, step^[t] (2 * (9 * 196 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3542 = 1894) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_197 :
    ∃ t : ℕ, step^[t] (2 * (9 * 197 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3560 = 3806) (by decide : step^[15] 3806 = 8134)) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_198 :
    ∃ t : ℕ, step^[t] (2 * (9 * 198 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3578 = 7654) (by decide : step^[15] 7654 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_199 :
    ∃ t : ℕ, step^[t] (2 * (9 * 199 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3596 = 3842) (by decide : step^[15] 3842 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_200 :
    ∃ t : ℕ, step^[t] (2 * (9 * 200 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3614 = 646) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_201 :
    ∃ t : ℕ, step^[t] (2 * (9 * 201 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3632 = 1940) (by decide : step^[15] 1940 = 2074)) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_202 :
    ∃ t : ℕ, step^[t] (2 * (9 * 202 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3650 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_203 :
    ∃ t : ℕ, step^[t] (2 * (9 * 203 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3668 = 7836) (by decide : step^[15] 7836 = 100438)) (by decide : step^[15] 100438 = 26818)) (by decide : step^[15] 26818 = 1193)) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_204 :
    ∃ t : ℕ, step^[t] (2 * (9 * 204 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3686 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_205 :
    ∃ t : ℕ, step^[t] (2 * (9 * 205 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3704 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_206 :
    ∃ t : ℕ, step^[t] (2 * (9 * 206 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3722 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_207 :
    ∃ t : ℕ, step^[t] (2 * (9 * 207 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3740 = 47950) (by decide : step^[15] 47950 = 2133)) (by decide : step^[15] 2133 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_208 :
    ∃ t : ℕ, step^[t] (2 * (9 * 208 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3758 = 167) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_209 :
    ∃ t : ℕ, step^[t] (2 * (9 * 209 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3776 = 504) (by decide : step^[15] 504 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_210 :
    ∃ t : ℕ, step^[t] (2 * (9 * 210 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3794 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_211 :
    ∃ t : ℕ, step^[t] (2 * (9 * 211 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3812 = 2038) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_212 :
    ∃ t : ℕ, step^[t] (2 * (9 * 212 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3830 = 1023) (by decide : step^[15] 1023 = 104974)) (by decide : step^[15] 104974 = 224206)) (by decide : step^[15] 224206 = 239426)) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_213 :
    ∃ t : ℕ, step^[t] (2 * (9 * 213 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3848 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_214 :
    ∃ t : ℕ, step^[t] (2 * (9 * 214 + 7)) = 2 :=
  ⟨_, (by decide : step^[14] 3866 = 2)⟩
private theorem exists_215 :
    ∃ t : ℕ, step^[t] (2 * (9 * 215 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3884 = 2075) (by decide : step^[15] 2075 = 4434)) (by decide : step^[15] 4434 = 9476)) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_216 :
    ∃ t : ℕ, step^[t] (2 * (9 * 216 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3902 = 8338) (by decide : step^[15] 8338 = 17818)) (by decide : step^[15] 17818 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_217 :
    ∃ t : ℕ, step^[t] (2 * (9 * 217 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3920 = 43) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_218 :
    ∃ t : ℕ, step^[t] (2 * (9 * 218 + 7)) = 2 :=
  ⟨_, (by decide : step^[13] 3938 = 2)⟩
private theorem exists_219 :
    ∃ t : ℕ, step^[t] (2 * (9 * 219 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3956 = 1056) (by decide : step^[15] 1056 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_220 :
    ∃ t : ℕ, step^[t] (2 * (9 * 220 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3974 = 2126) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_221 :
    ∃ t : ℕ, step^[t] (2 * (9 * 221 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3992 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_222 :
    ∃ t : ℕ, step^[t] (2 * (9 * 222 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4010 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_223 :
    ∃ t : ℕ, step^[t] (2 * (9 * 223 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4028 = 2151) (by decide : step^[15] 2151 = 4596)) (by decide : step^[15] 4596 = 117826)) (by decide : step^[15] 117826 = 2621)) (by decide : step^[15] 2621 = 1400)) (by decide : step^[15] 1400 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_224 :
    ∃ t : ℕ, step^[t] (2 * (9 * 224 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4046 = 2162) (by decide : step^[15] 2162 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_225 :
    ∃ t : ℕ, step^[t] (2 * (9 * 225 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4064 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_226 :
    ∃ t : ℕ, step^[t] (2 * (9 * 226 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4082 = 2182) (by decide : step^[15] 2182 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_227 :
    ∃ t : ℕ, step^[t] (2 * (9 * 227 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4100 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_228 :
    ∃ t : ℕ, step^[t] (2 * (9 * 228 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4118 = 7) (by decide : step^[10] 7 = 2))⟩
private theorem exists_229 :
    ∃ t : ℕ, step^[t] (2 * (9 * 229 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4136 = 368) (by decide : step^[15] 368 = 4738)) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_230 :
    ∃ t : ℕ, step^[t] (2 * (9 * 230 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4154 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_231 :
    ∃ t : ℕ, step^[t] (2 * (9 * 231 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4172 = 2230) (by decide : step^[15] 2230 = 2384)) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_232 :
    ∃ t : ℕ, step^[t] (2 * (9 * 232 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4190 = 2238) (by decide : step^[15] 2238 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_233 :
    ∃ t : ℕ, step^[t] (2 * (9 * 233 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4208 = 107890) (by decide : step^[15] 107890 = 2400)) (by decide : step^[15] 2400 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_234 :
    ∃ t : ℕ, step^[t] (2 * (9 * 234 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4226 = 2266) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_235 :
    ∃ t : ℕ, step^[t] (2 * (9 * 235 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4244 = 4533) (by decide : step^[15] 4533 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_236 :
    ∃ t : ℕ, step^[t] (2 * (9 * 236 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4262 = 379) (by decide : step^[15] 379 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_237 :
    ∃ t : ℕ, step^[t] (2 * (9 * 237 + 7)) = 2 :=
  ⟨_, (by decide : step^[13] 4280 = 2)⟩
private theorem exists_238 :
    ∃ t : ℕ, step^[t] (2 * (9 * 238 + 7)) = 2 :=
  ⟨_, (by decide : step^[14] 4298 = 2)⟩
private theorem exists_239 :
    ∃ t : ℕ, step^[t] (2 * (9 * 239 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4316 = 1154) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_240 :
    ∃ t : ℕ, step^[t] (2 * (9 * 240 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4334 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_241 :
    ∃ t : ℕ, step^[t] (2 * (9 * 241 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4352 = 581) (by decide : step^[15] 581 = 311)) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_242 :
    ∃ t : ℕ, step^[t] (2 * (9 * 242 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4370 = 4670) (by decide : step^[15] 4670 = 4990)) (by decide : step^[15] 4990 = 10661)) (by decide : step^[15] 10661 = 474)) (by decide : step^[15] 474 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_243 :
    ∃ t : ℕ, step^[t] (2 * (9 * 243 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4388 = 390) (by decide : step^[15] 390 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_244 :
    ∃ t : ℕ, step^[t] (2 * (9 * 244 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4406 = 2354) (by decide : step^[15] 2354 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_245 :
    ∃ t : ℕ, step^[t] (2 * (9 * 245 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4424 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_246 :
    ∃ t : ℕ, step^[t] (2 * (9 * 246 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4442 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_247 :
    ∃ t : ℕ, step^[t] (2 * (9 * 247 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4460 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_248 :
    ∃ t : ℕ, step^[t] (2 * (9 * 248 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4478 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_249 :
    ∃ t : ℕ, step^[t] (2 * (9 * 249 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4496 = 2402) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_250 :
    ∃ t : ℕ, step^[t] (2 * (9 * 250 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4514 = 100) (by decide : step^[9] 100 = 2))⟩
private theorem exists_251 :
    ∃ t : ℕ, step^[t] (2 * (9 * 251 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4532 = 4841) (by decide : step^[15] 4841 = 5171)) (by decide : step^[15] 5171 = 66278)) (by decide : step^[15] 66278 = 2949)) (by decide : step^[15] 2949 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_252 :
    ∃ t : ℕ, step^[t] (2 * (9 * 252 + 7)) = 2 :=
  ⟨_, (by decide : step^[10] 4550 = 2)⟩
private theorem exists_253 :
    ∃ t : ℕ, step^[t] (2 * (9 * 253 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4568 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_254 :
    ∃ t : ℕ, step^[t] (2 * (9 * 254 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4586 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_255 :
    ∃ t : ℕ, step^[t] (2 * (9 * 255 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4604 = 29510) (by decide : step^[15] 29510 = 2627)) (by decide : step^[15] 2627 = 2807)) (by decide : step^[15] 2807 = 2998)) (by decide : step^[15] 2998 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_256 :
    ∃ t : ℕ, step^[t] (2 * (9 * 256 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4622 = 411) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_257 :
    ∃ t : ℕ, step^[t] (2 * (9 * 257 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4640 = 2482) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_258 :
    ∃ t : ℕ, step^[t] (2 * (9 * 258 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4658 = 207) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_259 :
    ∃ t : ℕ, step^[t] (2 * (9 * 259 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4676 = 119878) (by decide : step^[15] 119878 = 444)) (by decide : step^[15] 444 = 5710)) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_260 :
    ∃ t : ℕ, step^[t] (2 * (9 * 260 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4694 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_261 :
    ∃ t : ℕ, step^[t] (2 * (9 * 261 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4712 = 2517) (by decide : step^[15] 2517 = 672)) (by decide : step^[15] 672 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_262 :
    ∃ t : ℕ, step^[t] (2 * (9 * 262 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4730 = 422) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_263 :
    ∃ t : ℕ, step^[t] (2 * (9 * 263 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4748 = 5072) (by decide : step^[15] 5072 = 56)) (by decide : step^[4] 56 = 2))⟩
private theorem exists_264 :
    ∃ t : ℕ, step^[t] (2 * (9 * 264 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4766 = 10186) (by decide : step^[15] 10186 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_265 :
    ∃ t : ℕ, step^[t] (2 * (9 * 265 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4784 = 2555) (by decide : step^[15] 2555 = 227)) (by decide : step^[15] 227 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_266 :
    ∃ t : ℕ, step^[t] (2 * (9 * 266 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4802 = 1283) (by decide : step^[15] 1283 = 686)) (by decide : step^[15] 686 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_267 :
    ∃ t : ℕ, step^[t] (2 * (9 * 267 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4820 = 5148) (by decide : step^[15] 5148 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_268 :
    ∃ t : ℕ, step^[t] (2 * (9 * 268 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4838 = 431) (by decide : step^[15] 431 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_269 :
    ∃ t : ℕ, step^[t] (2 * (9 * 269 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4856 = 650) (by decide : step^[15] 650 = 2))⟩
private theorem exists_270 :
    ∃ t : ℕ, step^[t] (2 * (9 * 270 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4874 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_271 :
    ∃ t : ℕ, step^[t] (2 * (9 * 271 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4892 = 653) (by decide : step^[15] 653 = 16766)) (by decide : step^[15] 16766 = 17906)) (by decide : step^[15] 17906 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_272 :
    ∃ t : ℕ, step^[t] (2 * (9 * 272 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4910 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_273 :
    ∃ t : ℕ, step^[t] (2 * (9 * 273 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4928 = 63178) (by decide : step^[15] 63178 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_274 :
    ∃ t : ℕ, step^[t] (2 * (9 * 274 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4946 = 10570) (by decide : step^[15] 10570 = 941)) (by decide : step^[15] 941 = 6038)) (by decide : step^[15] 6038 = 269)) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_275 :
    ∃ t : ℕ, step^[t] (2 * (9 * 275 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4964 = 442) (by decide : step^[15] 442 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_276 :
    ∃ t : ℕ, step^[t] (2 * (9 * 276 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4982 = 5326) (by decide : step^[15] 5326 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_277 :
    ∃ t : ℕ, step^[t] (2 * (9 * 277 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5000 = 10690) (by decide : step^[15] 10690 = 11420)) (by decide : step^[15] 11420 = 6098)) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_278 :
    ∃ t : ℕ, step^[t] (2 * (9 * 278 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5018 = 224) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_279 :
    ∃ t : ℕ, step^[t] (2 * (9 * 279 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5036 = 224) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_280 :
    ∃ t : ℕ, step^[t] (2 * (9 * 280 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5054 = 21598) (by decide : step^[15] 21598 = 23066)) (by decide : step^[15] 23066 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_281 :
    ∃ t : ℕ, step^[t] (2 * (9 * 281 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5072 = 56) (by decide : step^[4] 56 = 2))⟩
private theorem exists_282 :
    ∃ t : ℕ, step^[t] (2 * (9 * 282 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5090 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_283 :
    ∃ t : ℕ, step^[t] (2 * (9 * 283 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5108 = 65474) (by decide : step^[15] 65474 = 34961)) (by decide : step^[15] 34961 = 3111)) (by decide : step^[15] 3111 = 138)) (by decide : step^[7] 138 = 2))⟩
private theorem exists_284 :
    ∃ t : ℕ, step^[t] (2 * (9 * 284 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5126 = 114) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_285 :
    ∃ t : ℕ, step^[t] (2 * (9 * 285 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5144 = 1374) (by decide : step^[15] 1374 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_286 :
    ∃ t : ℕ, step^[t] (2 * (9 * 286 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5162 = 116) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_287 :
    ∃ t : ℕ, step^[t] (2 * (9 * 287 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5180 = 2766) (by decide : step^[15] 2766 = 5912)) (by decide : step^[15] 5912 = 6317)) (by decide : step^[15] 6317 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_288 :
    ∃ t : ℕ, step^[t] (2 * (9 * 288 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5198 = 231) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_289 :
    ∃ t : ℕ, step^[t] (2 * (9 * 289 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5216 = 1394) (by decide : step^[15] 1394 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_290 :
    ∃ t : ℕ, step^[t] (2 * (9 * 290 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5234 = 699) (by decide : step^[15] 699 = 1498)) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_291 :
    ∃ t : ℕ, step^[t] (2 * (9 * 291 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5252 = 2806) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_292 :
    ∃ t : ℕ, step^[t] (2 * (9 * 292 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5270 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_293 :
    ∃ t : ℕ, step^[t] (2 * (9 * 293 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5288 = 5649) (by decide : step^[15] 5649 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_294 :
    ∃ t : ℕ, step^[t] (2 * (9 * 294 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5306 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_295 :
    ∃ t : ℕ, step^[t] (2 * (9 * 295 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5324 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_296 :
    ∃ t : ℕ, step^[t] (2 * (9 * 296 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5342 = 2853) (by decide : step^[15] 2853 = 2))⟩
private theorem exists_297 :
    ∃ t : ℕ, step^[t] (2 * (9 * 297 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5360 = 1431) (by decide : step^[15] 1431 = 1529)) (by decide : step^[15] 1529 = 818)) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_298 :
    ∃ t : ℕ, step^[t] (2 * (9 * 298 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5378 = 1437) (by decide : step^[15] 1437 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_299 :
    ∃ t : ℕ, step^[t] (2 * (9 * 299 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5396 = 5763) (by decide : step^[15] 5763 = 12311)) (by decide : step^[15] 12311 = 157774)) (by decide : step^[15] 157774 = 42122)) (by decide : step^[15] 42122 = 938)) (by decide : step^[13] 938 = 2))⟩
private theorem exists_300 :
    ∃ t : ℕ, step^[t] (2 * (9 * 300 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5414 = 482) (by decide : step^[12] 482 = 2))⟩

private theorem block_151_175 (i : ℕ) (hlo : 151 ≤ i) (hhi : i ≤ 175) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 150 < i → i ≤ 300 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop := ∀ i : ℕ, 300 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 151 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 300
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1
