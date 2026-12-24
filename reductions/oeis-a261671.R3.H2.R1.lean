import OMAReductions.R_oeis_a261671_R3
import Mathlib

/-!
  Threshold split for H2 of oeis-a261671.R3 at d = 399.
  For every odd d ≤ 399 with d % 4 = 3 (100 cases), we exhibit an explicit
  k with f^[k] d ∈ {1, 9, 33}.
  The leftover is every d > 399.
-/

namespace OMA.R_oeis_a261671_R3_H2_R1

open OMA.S_oeis_a261671

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) :
    f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem reach_0 : ∃ k : ℕ, f^[k] 3 ∈ ({1, 9, 33} : Finset ℕ) := ⟨1, by rw [(by decide : f^[1] 3 = 1)]; decide⟩
private theorem reach_1 : ∃ k : ℕ, f^[k] 7 ∈ ({1, 9, 33} : Finset ℕ) := ⟨2, by rw [(by decide : f^[2] 7 = 1)]; decide⟩
private theorem reach_2 : ∃ k : ℕ, f^[k] 11 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 11 = 1)]; decide⟩
private theorem reach_3 : ∃ k : ℕ, f^[k] 15 ∈ ({1, 9, 33} : Finset ℕ) := ⟨3, by rw [(by decide : f^[3] 15 = 1)]; decide⟩
private theorem reach_4 : ∃ k : ℕ, f^[k] 19 ∈ ({1, 9, 33} : Finset ℕ) := ⟨1, by rw [(by decide : f^[1] 19 = 9)]; decide⟩
private theorem reach_5 : ∃ k : ℕ, f^[k] 23 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 23 = 3) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_6 : ∃ k : ℕ, f^[k] 27 ∈ ({1, 9, 33} : Finset ℕ) := ⟨4, by rw [(by decide : f^[4] 27 = 9)]; decide⟩
private theorem reach_7 : ∃ k : ℕ, f^[k] 31 ∈ ({1, 9, 33} : Finset ℕ) := ⟨4, by rw [(by decide : f^[4] 31 = 1)]; decide⟩
private theorem reach_8 : ∃ k : ℕ, f^[k] 35 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 35 = 37) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_9 : ∃ k : ℕ, f^[k] 39 ∈ ({1, 9, 33} : Finset ℕ) := ⟨2, by rw [(by decide : f^[2] 39 = 9)]; decide⟩
private theorem reach_10 : ∃ k : ℕ, f^[k] 43 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 43 = 7) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_11 : ∃ k : ℕ, f^[k] 47 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 47 = 7) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_12 : ∃ k : ℕ, f^[k] 51 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 51 = 55) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_13 : ∃ k : ℕ, f^[k] 55 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 55 = 9)]; decide⟩
private theorem reach_14 : ∃ k : ℕ, f^[k] 59 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 59 = 63) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_15 : ∃ k : ℕ, f^[k] 63 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 63 = 1)]; decide⟩
private theorem reach_16 : ∃ k : ℕ, f^[k] 67 ∈ ({1, 9, 33} : Finset ℕ) := ⟨1, by rw [(by decide : f^[1] 67 = 33)]; decide⟩
private theorem reach_17 : ∃ k : ℕ, f^[k] 71 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 71 = 75) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_18 : ∃ k : ℕ, f^[k] 75 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 75 = 13) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_19 : ∃ k : ℕ, f^[k] 79 ∈ ({1, 9, 33} : Finset ℕ) := ⟨3, by rw [(by decide : f^[3] 79 = 9)]; decide⟩
private theorem reach_20 : ∃ k : ℕ, f^[k] 83 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 83 = 91) (by decide : f^[4] 91 = 33))]; decide⟩
private theorem reach_21 : ∃ k : ℕ, f^[k] 87 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 87 = 15) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_22 : ∃ k : ℕ, f^[k] 91 ∈ ({1, 9, 33} : Finset ℕ) := ⟨4, by rw [(by decide : f^[4] 91 = 33)]; decide⟩
private theorem reach_23 : ∃ k : ℕ, f^[k] 95 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 95 = 15) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_24 : ∃ k : ℕ, f^[k] 99 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 99 = 109) (by decide : f^[5] 109 = 121)) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_25 : ∃ k : ℕ, f^[k] 103 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 103 = 111) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_26 : ∃ k : ℕ, f^[k] 107 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 107 = 19) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_27 : ∃ k : ℕ, f^[k] 111 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 111 = 19) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_28 : ∃ k : ℕ, f^[k] 115 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 115 = 127) (by decide : f^[5] 127 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_29 : ∃ k : ℕ, f^[k] 119 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 119 = 21) (by decide : f^[5] 21 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_30 : ∃ k : ℕ, f^[k] 123 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 123 = 135) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_31 : ∃ k : ℕ, f^[k] 127 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 127 = 3) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_32 : ∃ k : ℕ, f^[k] 131 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 131 = 145) (by decide : f^[5] 145 = 975)) (by decide : f^[5] 975 = 181)) (by decide : f^[5] 181 = 33))]; decide⟩
private theorem reach_33 : ∃ k : ℕ, f^[k] 135 ∈ ({1, 9, 33} : Finset ℕ) := ⟨2, by rw [(by decide : f^[2] 135 = 33)]; decide⟩
private theorem reach_34 : ∃ k : ℕ, f^[k] 139 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 139 = 25) (by decide : f^[5] 25 = 27)) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_35 : ∃ k : ℕ, f^[k] 143 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 143 = 25) (by decide : f^[5] 25 = 27)) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_36 : ∃ k : ℕ, f^[k] 147 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 147 = 163) (by decide : f^[5] 163 = 181)) (by decide : f^[5] 181 = 33))]; decide⟩
private theorem reach_37 : ∃ k : ℕ, f^[k] 151 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 151 = 27) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_38 : ∃ k : ℕ, f^[k] 155 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 155 = 171) (by decide : f^[5] 171 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_39 : ∃ k : ℕ, f^[k] 159 ∈ ({1, 9, 33} : Finset ℕ) := ⟨4, by rw [(by decide : f^[4] 159 = 9)]; decide⟩
private theorem reach_40 : ∃ k : ℕ, f^[k] 163 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 163 = 181) (by decide : f^[5] 181 = 33))]; decide⟩
private theorem reach_41 : ∃ k : ℕ, f^[k] 167 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 167 = 183) (by decide : f^[5] 183 = 33))]; decide⟩
private theorem reach_42 : ∃ k : ℕ, f^[k] 171 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 171 = 31) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_43 : ∃ k : ℕ, f^[k] 175 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 175 = 31) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_44 : ∃ k : ℕ, f^[k] 179 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 179 = 199) (by decide : f^[5] 199 = 219)) (by decide : f^[5] 219 = 243)) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_45 : ∃ k : ℕ, f^[k] 183 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 183 = 33)]; decide⟩
private theorem reach_46 : ∃ k : ℕ, f^[k] 187 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 187 = 207) (by decide : f^[5] 207 = 37)) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_47 : ∃ k : ℕ, f^[k] 191 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 191 = 5) (by decide : f^[4] 5 = 1))]; decide⟩
private theorem reach_48 : ∃ k : ℕ, f^[k] 195 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 195 = 217) (by decide : f^[5] 217 = 243)) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_49 : ∃ k : ℕ, f^[k] 199 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 199 = 219) (by decide : f^[5] 219 = 243)) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_50 : ∃ k : ℕ, f^[k] 203 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 203 = 37) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_51 : ∃ k : ℕ, f^[k] 207 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 207 = 37) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_52 : ∃ k : ℕ, f^[k] 211 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 211 = 235) (by decide : f^[5] 235 = 43)) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_53 : ∃ k : ℕ, f^[k] 215 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 215 = 39) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_54 : ∃ k : ℕ, f^[k] 219 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 219 = 243) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_55 : ∃ k : ℕ, f^[k] 223 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 223 = 39) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_56 : ∃ k : ℕ, f^[k] 227 ∈ ({1, 9, 33} : Finset ℕ) := ⟨30, by rw [(iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 227 = 253) (by decide : f^[5] 253 = 283)) (by decide : f^[5] 283 = 315)) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_57 : ∃ k : ℕ, f^[k] 231 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 231 = 255) (by decide : f^[5] 255 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_58 : ∃ k : ℕ, f^[k] 235 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 235 = 43) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_59 : ∃ k : ℕ, f^[k] 239 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 239 = 43) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_60 : ∃ k : ℕ, f^[k] 243 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 243 = 271) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_61 : ∃ k : ℕ, f^[k] 247 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 247 = 45) (by decide : f^[3] 45 = 33))]; decide⟩
private theorem reach_62 : ∃ k : ℕ, f^[k] 251 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 251 = 279) (by decide : f^[5] 279 = 51)) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_63 : ∃ k : ℕ, f^[k] 255 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 255 = 7) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_64 : ∃ k : ℕ, f^[k] 259 ∈ ({1, 9, 33} : Finset ℕ) := ⟨38, by rw [(iter_trans (k := 38) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 259 = 289) (by decide : f^[5] 289 = 1947)) (by decide : f^[5] 1947 = 2187)) (by decide : f^[5] 2187 = 409)) (by decide : f^[5] 409 = 459)) (by decide : f^[5] 459 = 85)) (by decide : f^[5] 85 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_65 : ∃ k : ℕ, f^[k] 263 ∈ ({1, 9, 33} : Finset ℕ) := ⟨21, by rw [(iter_trans (k := 21) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 263 = 291) (by decide : f^[5] 291 = 325)) (by decide : f^[5] 325 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_66 : ∃ k : ℕ, f^[k] 267 ∈ ({1, 9, 33} : Finset ℕ) := ⟨21, by rw [(iter_trans (k := 21) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 267 = 49) (by decide : f^[5] 49 = 327)) (by decide : f^[5] 327 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_67 : ∃ k : ℕ, f^[k] 271 ∈ ({1, 9, 33} : Finset ℕ) := ⟨3, by rw [(by decide : f^[3] 271 = 33)]; decide⟩
private theorem reach_68 : ∃ k : ℕ, f^[k] 275 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 275 = 307) (by decide : f^[5] 307 = 343)) (by decide : f^[5] 343 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_69 : ∃ k : ℕ, f^[k] 279 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 279 = 51) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_70 : ∃ k : ℕ, f^[k] 283 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 283 = 315) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_71 : ∃ k : ℕ, f^[k] 287 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 287 = 51) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_72 : ∃ k : ℕ, f^[k] 291 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 291 = 325) (by decide : f^[5] 325 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_73 : ∃ k : ℕ, f^[k] 295 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 295 = 327) (by decide : f^[5] 327 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_74 : ∃ k : ℕ, f^[k] 299 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 299 = 55) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_75 : ∃ k : ℕ, f^[k] 303 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 303 = 55) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_76 : ∃ k : ℕ, f^[k] 307 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 307 = 343) (by decide : f^[5] 343 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_77 : ∃ k : ℕ, f^[k] 311 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 311 = 57) (by decide : f^[5] 57 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_78 : ∃ k : ℕ, f^[k] 315 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 315 = 351) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_79 : ∃ k : ℕ, f^[k] 319 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 319 = 9)]; decide⟩
private theorem reach_80 : ∃ k : ℕ, f^[k] 323 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 323 = 361) (by decide : f^[5] 361 = 405)) (by decide : f^[5] 405 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_81 : ∃ k : ℕ, f^[k] 327 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 327 = 363) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_82 : ∃ k : ℕ, f^[k] 331 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 331 = 61) (by decide : f^[5] 61 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_83 : ∃ k : ℕ, f^[k] 335 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 335 = 61) (by decide : f^[5] 61 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_84 : ∃ k : ℕ, f^[k] 339 ∈ ({1, 9, 33} : Finset ℕ) := ⟨28, by rw [(iter_trans (k := 28) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 339 = 379) (by decide : f^[5] 379 = 423)) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_85 : ∃ k : ℕ, f^[k] 343 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 343 = 63) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_86 : ∃ k : ℕ, f^[k] 347 ∈ ({1, 9, 33} : Finset ℕ) := ⟨41, by rw [(iter_trans (k := 41) rfl (iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 347 = 387) (by decide : f^[5] 387 = 433)) (by decide : f^[5] 433 = 2919)) (by decide : f^[5] 2919 = 3279)) (by decide : f^[5] 3279 = 613)) (by decide : f^[5] 613 = 687)) (by decide : f^[5] 687 = 127)) (by decide : f^[5] 127 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_87 : ∃ k : ℕ, f^[k] 351 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 351 = 63) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_88 : ∃ k : ℕ, f^[k] 355 ∈ ({1, 9, 33} : Finset ℕ) := ⟨36, by rw [(iter_trans (k := 36) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 355 = 397) (by decide : f^[5] 397 = 445)) (by decide : f^[5] 445 = 499)) (by decide : f^[5] 499 = 559)) (by decide : f^[5] 559 = 103)) (by decide : f^[5] 103 = 111)) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_89 : ∃ k : ℕ, f^[k] 359 ∈ ({1, 9, 33} : Finset ℕ) := ⟨24, by rw [(iter_trans (k := 24) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 359 = 399) (by decide : f^[5] 399 = 73)) (by decide : f^[5] 73 = 81)) (by decide : f^[5] 81 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_90 : ∃ k : ℕ, f^[k] 363 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 363 = 67) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_91 : ∃ k : ℕ, f^[k] 367 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 367 = 67) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_92 : ∃ k : ℕ, f^[k] 371 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 371 = 415) (by decide : f^[5] 415 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_93 : ∃ k : ℕ, f^[k] 375 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 375 = 69) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_94 : ∃ k : ℕ, f^[k] 379 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 379 = 423) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_95 : ∃ k : ℕ, f^[k] 383 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 383 = 11) (by decide : f^[5] 11 = 1))]; decide⟩
private theorem reach_96 : ∃ k : ℕ, f^[k] 387 ∈ ({1, 9, 33} : Finset ℕ) := ⟨36, by rw [(iter_trans (k := 36) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 387 = 433) (by decide : f^[5] 433 = 2919)) (by decide : f^[5] 2919 = 3279)) (by decide : f^[5] 3279 = 613)) (by decide : f^[5] 613 = 687)) (by decide : f^[5] 687 = 127)) (by decide : f^[5] 127 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_97 : ∃ k : ℕ, f^[k] 391 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 391 = 435) (by decide : f^[5] 435 = 487)) (by decide : f^[5] 487 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_98 : ∃ k : ℕ, f^[k] 395 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 395 = 73) (by decide : f^[5] 73 = 81)) (by decide : f^[5] 81 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_99 : ∃ k : ℕ, f^[k] 399 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 399 = 73) (by decide : f^[5] 73 = 81)) (by decide : f^[5] 81 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩

private theorem reach_block_0_24 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 24) :
    ∃ k : ℕ, f^[k] (4 * m + 3) ∈ ({1, 9, 33} : Finset ℕ) := by
  interval_cases m
  · exact reach_0
  · exact reach_1
  · exact reach_2
  · exact reach_3
  · exact reach_4
  · exact reach_5
  · exact reach_6
  · exact reach_7
  · exact reach_8
  · exact reach_9
  · exact reach_10
  · exact reach_11
  · exact reach_12
  · exact reach_13
  · exact reach_14
  · exact reach_15
  · exact reach_16
  · exact reach_17
  · exact reach_18
  · exact reach_19
  · exact reach_20
  · exact reach_21
  · exact reach_22
  · exact reach_23
  · exact reach_24
private theorem reach_block_25_49 (m : ℕ) (hlo : 25 ≤ m) (hhi : m ≤ 49) :
    ∃ k : ℕ, f^[k] (4 * m + 3) ∈ ({1, 9, 33} : Finset ℕ) := by
  interval_cases m
  · exact reach_25
  · exact reach_26
  · exact reach_27
  · exact reach_28
  · exact reach_29
  · exact reach_30
  · exact reach_31
  · exact reach_32
  · exact reach_33
  · exact reach_34
  · exact reach_35
  · exact reach_36
  · exact reach_37
  · exact reach_38
  · exact reach_39
  · exact reach_40
  · exact reach_41
  · exact reach_42
  · exact reach_43
  · exact reach_44
  · exact reach_45
  · exact reach_46
  · exact reach_47
  · exact reach_48
  · exact reach_49
private theorem reach_block_50_74 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 74) :
    ∃ k : ℕ, f^[k] (4 * m + 3) ∈ ({1, 9, 33} : Finset ℕ) := by
  interval_cases m
  · exact reach_50
  · exact reach_51
  · exact reach_52
  · exact reach_53
  · exact reach_54
  · exact reach_55
  · exact reach_56
  · exact reach_57
  · exact reach_58
  · exact reach_59
  · exact reach_60
  · exact reach_61
  · exact reach_62
  · exact reach_63
  · exact reach_64
  · exact reach_65
  · exact reach_66
  · exact reach_67
  · exact reach_68
  · exact reach_69
  · exact reach_70
  · exact reach_71
  · exact reach_72
  · exact reach_73
  · exact reach_74
private theorem reach_block_75_99 (m : ℕ) (hlo : 75 ≤ m) (hhi : m ≤ 99) :
    ∃ k : ℕ, f^[k] (4 * m + 3) ∈ ({1, 9, 33} : Finset ℕ) := by
  interval_cases m
  · exact reach_75
  · exact reach_76
  · exact reach_77
  · exact reach_78
  · exact reach_79
  · exact reach_80
  · exact reach_81
  · exact reach_82
  · exact reach_83
  · exact reach_84
  · exact reach_85
  · exact reach_86
  · exact reach_87
  · exact reach_88
  · exact reach_89
  · exact reach_90
  · exact reach_91
  · exact reach_92
  · exact reach_93
  · exact reach_94
  · exact reach_95
  · exact reach_96
  · exact reach_97
  · exact reach_98
  · exact reach_99

private theorem reach_of_le (m : ℕ) (hm : m ≤ 99) :
    ∃ k : ℕ, f^[k] (4 * m + 3) ∈ ({1, 9, 33} : Finset ℕ) := by
  rcases Nat.lt_or_ge m 25 with h25 | h25
  · exact reach_block_0_24 m (Nat.zero_le m) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge m 50 with h50 | h50
  · exact reach_block_25_49 m h25 (Nat.lt_succ_iff.mp h50)
  rcases Nat.lt_or_ge m 75 with h75 | h75
  · exact reach_block_50_74 m h50 (Nat.lt_succ_iff.mp h75)
  exact reach_block_75_99 m h75 hm

def H1 : Prop := ∀ d : ℕ, Odd d → d ≤ 399 → d % 4 = 3 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

def H2 : Prop := ∀ d : ℕ, Odd d → 399 < d → d % 4 = 3 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

theorem H1_holds : H1 := by
  intro d _ hd hmod
  have hm : d / 4 ≤ 99 := by omega
  have heq : d = 4 * (d / 4) + 3 := by omega
  rw [heq]
  exact reach_of_le (d / 4) hm

theorem main : H1 → H2 → OMA.R_oeis_a261671_R3.H2 := by
  intro h1 h2 d hd hmod
  rcases Nat.lt_or_ge 399 d with h | h
  · exact h2 d hd h hmod
  · exact h1 d hd h hmod

end OMA.R_oeis_a261671_R3_H2_R1
