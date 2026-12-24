import OMAReductions.R_oeis_a261671_R3
import Mathlib

/-!
  Threshold split for H1 of oeis-a261671.R3 at d = 397.
  For every odd d ≤ 397 with d % 4 = 1 (100 cases), we exhibit an explicit
  k with f^[k] d ∈ {1, 9, 33}.
  The leftover is every d > 397.
-/

namespace OMA.R_oeis_a261671_R3_H1_R1

open OMA.S_oeis_a261671

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) :
    f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem reach_0 : ∃ k : ℕ, f^[k] 1 ∈ ({1, 9, 33} : Finset ℕ) := ⟨0, by rw [(rfl : f^[0] 1 = 1)]; decide⟩
private theorem reach_1 : ∃ k : ℕ, f^[k] 5 ∈ ({1, 9, 33} : Finset ℕ) := ⟨4, by rw [(by decide : f^[4] 5 = 1)]; decide⟩
private theorem reach_2 : ∃ k : ℕ, f^[k] 9 ∈ ({1, 9, 33} : Finset ℕ) := ⟨0, by rw [(rfl : f^[0] 9 = 9)]; decide⟩
private theorem reach_3 : ∃ k : ℕ, f^[k] 13 ∈ ({1, 9, 33} : Finset ℕ) := ⟨3, by rw [(by decide : f^[3] 13 = 9)]; decide⟩
private theorem reach_4 : ∃ k : ℕ, f^[k] 17 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 17 = 111) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_5 : ∃ k : ℕ, f^[k] 21 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 21 = 3) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_6 : ∃ k : ℕ, f^[k] 25 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 25 = 27) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_7 : ∃ k : ℕ, f^[k] 29 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 29 = 31) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_8 : ∃ k : ℕ, f^[k] 33 ∈ ({1, 9, 33} : Finset ℕ) := ⟨0, by rw [(rfl : f^[0] 33 = 33)]; decide⟩
private theorem reach_9 : ∃ k : ℕ, f^[k] 37 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 37 = 39) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_10 : ∃ k : ℕ, f^[k] 41 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 41 = 45) (by decide : f^[3] 45 = 33))]; decide⟩
private theorem reach_11 : ∃ k : ℕ, f^[k] 45 ∈ ({1, 9, 33} : Finset ℕ) := ⟨3, by rw [(by decide : f^[3] 45 = 33)]; decide⟩
private theorem reach_12 : ∃ k : ℕ, f^[k] 49 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 49 = 327) (by decide : f^[5] 327 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_13 : ∃ k : ℕ, f^[k] 53 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 53 = 9)]; decide⟩
private theorem reach_14 : ∃ k : ℕ, f^[k] 57 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 57 = 63) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_15 : ∃ k : ℕ, f^[k] 61 ∈ ({1, 9, 33} : Finset ℕ) := ⟨6, by rw [(iter_trans (k := 6) rfl (by decide : f^[5] 61 = 67) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_16 : ∃ k : ℕ, f^[k] 65 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 65 = 435) (by decide : f^[5] 435 = 487)) (by decide : f^[5] 487 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_17 : ∃ k : ℕ, f^[k] 69 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 69 = 75) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_18 : ∃ k : ℕ, f^[k] 73 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 73 = 81) (by decide : f^[5] 81 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_19 : ∃ k : ℕ, f^[k] 77 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 77 = 85) (by decide : f^[5] 85 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_20 : ∃ k : ℕ, f^[k] 81 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 81 = 543) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_21 : ∃ k : ℕ, f^[k] 85 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 85 = 15) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_22 : ∃ k : ℕ, f^[k] 89 ∈ ({1, 9, 33} : Finset ℕ) := ⟨22, by rw [(iter_trans (k := 22) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 89 = 99) (by decide : f^[5] 99 = 109)) (by decide : f^[5] 109 = 121)) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_23 : ∃ k : ℕ, f^[k] 93 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 93 = 103) (by decide : f^[5] 103 = 111)) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_24 : ∃ k : ℕ, f^[k] 97 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 97 = 651) (by decide : f^[5] 651 = 121)) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_25 : ∃ k : ℕ, f^[k] 101 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 101 = 111) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_26 : ∃ k : ℕ, f^[k] 105 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 105 = 117) (by decide : f^[5] 117 = 21)) (by decide : f^[5] 21 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_27 : ∃ k : ℕ, f^[k] 109 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 109 = 121) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_28 : ∃ k : ℕ, f^[k] 113 ∈ ({1, 9, 33} : Finset ℕ) := ⟨29, by rw [(iter_trans (k := 29) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 113 = 759) (by decide : f^[5] 759 = 141)) (by decide : f^[5] 141 = 157)) (by decide : f^[5] 157 = 175)) (by decide : f^[5] 175 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_29 : ∃ k : ℕ, f^[k] 117 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 117 = 21) (by decide : f^[5] 21 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_30 : ∃ k : ℕ, f^[k] 121 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 121 = 135) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_31 : ∃ k : ℕ, f^[k] 125 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 125 = 139) (by decide : f^[5] 139 = 25)) (by decide : f^[5] 25 = 27)) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_32 : ∃ k : ℕ, f^[k] 129 ∈ ({1, 9, 33} : Finset ℕ) := ⟨37, by rw [(iter_trans (k := 37) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 129 = 867) (by decide : f^[5] 867 = 973)) (by decide : f^[5] 973 = 1093)) (by decide : f^[5] 1093 = 1227)) (by decide : f^[5] 1227 = 229)) (by decide : f^[5] 229 = 255)) (by decide : f^[5] 255 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_33 : ∃ k : ℕ, f^[k] 133 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 133 = 147) (by decide : f^[5] 147 = 163)) (by decide : f^[5] 163 = 181)) (by decide : f^[5] 181 = 33))]; decide⟩
private theorem reach_34 : ∃ k : ℕ, f^[k] 137 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 137 = 153) (by decide : f^[5] 153 = 171)) (by decide : f^[5] 171 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_35 : ∃ k : ℕ, f^[k] 141 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 141 = 157) (by decide : f^[5] 157 = 175)) (by decide : f^[5] 175 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_36 : ∃ k : ℕ, f^[k] 145 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 145 = 975) (by decide : f^[5] 975 = 181)) (by decide : f^[5] 181 = 33))]; decide⟩
private theorem reach_37 : ∃ k : ℕ, f^[k] 149 ∈ ({1, 9, 33} : Finset ℕ) := ⟨9, by rw [(iter_trans (k := 9) rfl (by decide : f^[5] 149 = 27) (by decide : f^[4] 27 = 9))]; decide⟩
private theorem reach_38 : ∃ k : ℕ, f^[k] 153 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 153 = 171) (by decide : f^[5] 171 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_39 : ∃ k : ℕ, f^[k] 157 ∈ ({1, 9, 33} : Finset ℕ) := ⟨14, by rw [(iter_trans (k := 14) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 157 = 175) (by decide : f^[5] 175 = 31)) (by decide : f^[4] 31 = 1))]; decide⟩
private theorem reach_40 : ∃ k : ℕ, f^[k] 161 ∈ ({1, 9, 33} : Finset ℕ) := ⟨22, by rw [(iter_trans (k := 22) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 161 = 1083) (by decide : f^[5] 1083 = 1215)) (by decide : f^[5] 1215 = 37)) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_41 : ∃ k : ℕ, f^[k] 165 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 165 = 183) (by decide : f^[5] 183 = 33))]; decide⟩
private theorem reach_42 : ∃ k : ℕ, f^[k] 169 ∈ ({1, 9, 33} : Finset ℕ) := ⟨27, by rw [(iter_trans (k := 27) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 169 = 189) (by decide : f^[5] 189 = 211)) (by decide : f^[5] 211 = 235)) (by decide : f^[5] 235 = 43)) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_43 : ∃ k : ℕ, f^[k] 173 ∈ ({1, 9, 33} : Finset ℕ) := ⟨40, by rw [(iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 173 = 193) (by decide : f^[5] 193 = 1299)) (by decide : f^[5] 1299 = 1459)) (by decide : f^[5] 1459 = 1639)) (by decide : f^[5] 1639 = 1839)) (by decide : f^[5] 1839 = 343)) (by decide : f^[5] 343 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_44 : ∃ k : ℕ, f^[k] 177 ∈ ({1, 9, 33} : Finset ℕ) := ⟨35, by rw [(iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 177 = 1191) (by decide : f^[5] 1191 = 1335)) (by decide : f^[5] 1335 = 249)) (by decide : f^[5] 249 = 279)) (by decide : f^[5] 279 = 51)) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_45 : ∃ k : ℕ, f^[k] 181 ∈ ({1, 9, 33} : Finset ℕ) := ⟨5, by rw [(by decide : f^[5] 181 = 33)]; decide⟩
private theorem reach_46 : ∃ k : ℕ, f^[k] 185 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 185 = 207) (by decide : f^[5] 207 = 37)) (by decide : f^[5] 37 = 39)) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_47 : ∃ k : ℕ, f^[k] 189 ∈ ({1, 9, 33} : Finset ℕ) := ⟨22, by rw [(iter_trans (k := 22) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 189 = 211) (by decide : f^[5] 211 = 235)) (by decide : f^[5] 235 = 43)) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_48 : ∃ k : ℕ, f^[k] 193 ∈ ({1, 9, 33} : Finset ℕ) := ⟨35, by rw [(iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 193 = 1299) (by decide : f^[5] 1299 = 1459)) (by decide : f^[5] 1459 = 1639)) (by decide : f^[5] 1639 = 1839)) (by decide : f^[5] 1839 = 343)) (by decide : f^[5] 343 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_49 : ∃ k : ℕ, f^[k] 197 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 197 = 219) (by decide : f^[5] 219 = 243)) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_50 : ∃ k : ℕ, f^[k] 201 ∈ ({1, 9, 33} : Finset ℕ) := ⟨35, by rw [(iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 201 = 225) (by decide : f^[5] 225 = 1515)) (by decide : f^[5] 1515 = 283)) (by decide : f^[5] 283 = 315)) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_51 : ∃ k : ℕ, f^[k] 205 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 205 = 229) (by decide : f^[5] 229 = 255)) (by decide : f^[5] 255 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_52 : ∃ k : ℕ, f^[k] 209 ∈ ({1, 9, 33} : Finset ℕ) := ⟨17, by rw [(iter_trans (k := 17) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 209 = 1407) (by decide : f^[5] 1407 = 43)) (by decide : f^[5] 43 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_53 : ∃ k : ℕ, f^[k] 213 ∈ ({1, 9, 33} : Finset ℕ) := ⟨7, by rw [(iter_trans (k := 7) rfl (by decide : f^[5] 213 = 39) (by decide : f^[2] 39 = 9))]; decide⟩
private theorem reach_54 : ∃ k : ℕ, f^[k] 217 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 217 = 243) (by decide : f^[5] 243 = 271)) (by decide : f^[3] 271 = 33))]; decide⟩
private theorem reach_55 : ∃ k : ℕ, f^[k] 221 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 221 = 247) (by decide : f^[5] 247 = 45)) (by decide : f^[3] 45 = 33))]; decide⟩
private theorem reach_56 : ∃ k : ℕ, f^[k] 225 ∈ ({1, 9, 33} : Finset ℕ) := ⟨30, by rw [(iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 225 = 1515) (by decide : f^[5] 1515 = 283)) (by decide : f^[5] 283 = 315)) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_57 : ∃ k : ℕ, f^[k] 229 ∈ ({1, 9, 33} : Finset ℕ) := ⟨12, by rw [(iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 229 = 255) (by decide : f^[5] 255 = 7)) (by decide : f^[2] 7 = 1))]; decide⟩
private theorem reach_58 : ∃ k : ℕ, f^[k] 233 ∈ ({1, 9, 33} : Finset ℕ) := ⟨26, by rw [(iter_trans (k := 26) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 233 = 261) (by decide : f^[5] 261 = 291)) (by decide : f^[5] 291 = 325)) (by decide : f^[5] 325 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_59 : ∃ k : ℕ, f^[k] 237 ∈ ({1, 9, 33} : Finset ℕ) := ⟨38, by rw [(iter_trans (k := 38) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 237 = 265) (by decide : f^[5] 265 = 297)) (by decide : f^[5] 297 = 333)) (by decide : f^[5] 333 = 373)) (by decide : f^[5] 373 = 69)) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_60 : ∃ k : ℕ, f^[k] 241 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 241 = 1623) (by decide : f^[5] 1623 = 303)) (by decide : f^[5] 303 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_61 : ∃ k : ℕ, f^[k] 245 ∈ ({1, 9, 33} : Finset ℕ) := ⟨8, by rw [(iter_trans (k := 8) rfl (by decide : f^[5] 245 = 45) (by decide : f^[3] 45 = 33))]; decide⟩
private theorem reach_62 : ∃ k : ℕ, f^[k] 249 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 249 = 279) (by decide : f^[5] 279 = 51)) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_63 : ∃ k : ℕ, f^[k] 253 ∈ ({1, 9, 33} : Finset ℕ) := ⟨25, by rw [(iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 253 = 283) (by decide : f^[5] 283 = 315)) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_64 : ∃ k : ℕ, f^[k] 257 ∈ ({1, 9, 33} : Finset ℕ) := ⟨38, by rw [(iter_trans (k := 38) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 257 = 1731) (by decide : f^[5] 1731 = 1945)) (by decide : f^[5] 1945 = 2187)) (by decide : f^[5] 2187 = 409)) (by decide : f^[5] 409 = 459)) (by decide : f^[5] 459 = 85)) (by decide : f^[5] 85 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_65 : ∃ k : ℕ, f^[k] 261 ∈ ({1, 9, 33} : Finset ℕ) := ⟨21, by rw [(iter_trans (k := 21) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 261 = 291) (by decide : f^[5] 291 = 325)) (by decide : f^[5] 325 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_66 : ∃ k : ℕ, f^[k] 265 ∈ ({1, 9, 33} : Finset ℕ) := ⟨33, by rw [(iter_trans (k := 33) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 265 = 297) (by decide : f^[5] 297 = 333)) (by decide : f^[5] 333 = 373)) (by decide : f^[5] 373 = 69)) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_67 : ∃ k : ℕ, f^[k] 269 ∈ ({1, 9, 33} : Finset ℕ) := ⟨38, by rw [(iter_trans (k := 38) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 269 = 301) (by decide : f^[5] 301 = 337)) (by decide : f^[5] 337 = 2271)) (by decide : f^[5] 2271 = 423)) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_68 : ∃ k : ℕ, f^[k] 273 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 273 = 1839) (by decide : f^[5] 1839 = 343)) (by decide : f^[5] 343 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_69 : ∃ k : ℕ, f^[k] 277 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 277 = 51) (by decide : f^[5] 51 = 55)) (by decide : f^[5] 55 = 9))]; decide⟩
private theorem reach_70 : ∃ k : ℕ, f^[k] 281 ∈ ({1, 9, 33} : Finset ℕ) := ⟨20, by rw [(iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 281 = 315) (by decide : f^[5] 315 = 351)) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_71 : ∃ k : ℕ, f^[k] 285 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 285 = 319) (by decide : f^[5] 319 = 9))]; decide⟩
private theorem reach_72 : ∃ k : ℕ, f^[k] 289 ∈ ({1, 9, 33} : Finset ℕ) := ⟨33, by rw [(iter_trans (k := 33) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 289 = 1947) (by decide : f^[5] 1947 = 2187)) (by decide : f^[5] 2187 = 409)) (by decide : f^[5] 409 = 459)) (by decide : f^[5] 459 = 85)) (by decide : f^[5] 85 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_73 : ∃ k : ℕ, f^[k] 293 ∈ ({1, 9, 33} : Finset ℕ) := ⟨16, by rw [(iter_trans (k := 16) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 293 = 327) (by decide : f^[5] 327 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_74 : ∃ k : ℕ, f^[k] 297 ∈ ({1, 9, 33} : Finset ℕ) := ⟨28, by rw [(iter_trans (k := 28) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 297 = 333) (by decide : f^[5] 333 = 373)) (by decide : f^[5] 373 = 69)) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_75 : ∃ k : ℕ, f^[k] 301 ∈ ({1, 9, 33} : Finset ℕ) := ⟨33, by rw [(iter_trans (k := 33) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 301 = 337) (by decide : f^[5] 337 = 2271)) (by decide : f^[5] 2271 = 423)) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_76 : ∃ k : ℕ, f^[k] 305 ∈ ({1, 9, 33} : Finset ℕ) := ⟨91, by rw [(iter_trans (k := 91) rfl (iter_trans (k := 90) rfl (iter_trans (k := 85) rfl (iter_trans (k := 80) rfl (iter_trans (k := 75) rfl (iter_trans (k := 70) rfl (iter_trans (k := 65) rfl (iter_trans (k := 60) rfl (iter_trans (k := 55) rfl (iter_trans (k := 50) rfl (iter_trans (k := 45) rfl (iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 305 = 2055) (by decide : f^[5] 2055 = 2307)) (by decide : f^[5] 2307 = 2593)) (by decide : f^[5] 2593 = 17499)) (by decide : f^[5] 17499 = 19683)) (by decide : f^[5] 19683 = 22141)) (by decide : f^[5] 22141 = 24907)) (by decide : f^[5] 24907 = 4669)) (by decide : f^[5] 4669 = 5251)) (by decide : f^[5] 5251 = 5905)) (by decide : f^[5] 5905 = 39855)) (by decide : f^[5] 39855 = 7471)) (by decide : f^[5] 7471 = 1399)) (by decide : f^[5] 1399 = 261)) (by decide : f^[5] 261 = 291)) (by decide : f^[5] 291 = 325)) (by decide : f^[5] 325 = 363)) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_77 : ∃ k : ℕ, f^[k] 309 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 309 = 57) (by decide : f^[5] 57 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_78 : ∃ k : ℕ, f^[k] 313 ∈ ({1, 9, 33} : Finset ℕ) := ⟨15, by rw [(iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 313 = 351) (by decide : f^[5] 351 = 63)) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_79 : ∃ k : ℕ, f^[k] 317 ∈ ({1, 9, 33} : Finset ℕ) := ⟨41, by rw [(iter_trans (k := 41) rfl (iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 317 = 355) (by decide : f^[5] 355 = 397)) (by decide : f^[5] 397 = 445)) (by decide : f^[5] 445 = 499)) (by decide : f^[5] 499 = 559)) (by decide : f^[5] 559 = 103)) (by decide : f^[5] 103 = 111)) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_80 : ∃ k : ℕ, f^[k] 321 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 321 = 2163) (by decide : f^[5] 2163 = 2431)) (by decide : f^[5] 2431 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_81 : ∃ k : ℕ, f^[k] 325 ∈ ({1, 9, 33} : Finset ℕ) := ⟨11, by rw [(iter_trans (k := 11) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 325 = 363) (by decide : f^[5] 363 = 67)) (by decide : f^[1] 67 = 33))]; decide⟩
private theorem reach_82 : ∃ k : ℕ, f^[k] 329 ∈ ({1, 9, 33} : Finset ℕ) := ⟨42, by rw [(iter_trans (k := 42) rfl (iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 329 = 369) (by decide : f^[5] 369 = 2487)) (by decide : f^[5] 2487 = 465)) (by decide : f^[5] 465 = 3135)) (by decide : f^[5] 3135 = 97)) (by decide : f^[5] 97 = 651)) (by decide : f^[5] 651 = 121)) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_83 : ∃ k : ℕ, f^[k] 333 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 333 = 373) (by decide : f^[5] 373 = 69)) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_84 : ∃ k : ℕ, f^[k] 337 ∈ ({1, 9, 33} : Finset ℕ) := ⟨28, by rw [(iter_trans (k := 28) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 337 = 2271) (by decide : f^[5] 2271 = 423)) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_85 : ∃ k : ℕ, f^[k] 341 ∈ ({1, 9, 33} : Finset ℕ) := ⟨10, by rw [(iter_trans (k := 10) rfl (by decide : f^[5] 341 = 63) (by decide : f^[5] 63 = 1))]; decide⟩
private theorem reach_86 : ∃ k : ℕ, f^[k] 345 ∈ ({1, 9, 33} : Finset ℕ) := ⟨41, by rw [(iter_trans (k := 41) rfl (iter_trans (k := 40) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 345 = 387) (by decide : f^[5] 387 = 433)) (by decide : f^[5] 433 = 2919)) (by decide : f^[5] 2919 = 3279)) (by decide : f^[5] 3279 = 613)) (by decide : f^[5] 613 = 687)) (by decide : f^[5] 687 = 127)) (by decide : f^[5] 127 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_87 : ∃ k : ℕ, f^[k] 349 ∈ ({1, 9, 33} : Finset ℕ) := ⟨24, by rw [(iter_trans (k := 24) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 349 = 391) (by decide : f^[5] 391 = 435)) (by decide : f^[5] 435 = 487)) (by decide : f^[5] 487 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_88 : ∃ k : ℕ, f^[k] 353 ∈ ({1, 9, 33} : Finset ℕ) := ⟨36, by rw [(iter_trans (k := 36) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 353 = 2379) (by decide : f^[5] 2379 = 445)) (by decide : f^[5] 445 = 499)) (by decide : f^[5] 499 = 559)) (by decide : f^[5] 559 = 103)) (by decide : f^[5] 103 = 111)) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩
private theorem reach_89 : ∃ k : ℕ, f^[k] 357 ∈ ({1, 9, 33} : Finset ℕ) := ⟨24, by rw [(iter_trans (k := 24) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 357 = 399) (by decide : f^[5] 399 = 73)) (by decide : f^[5] 73 = 81)) (by decide : f^[5] 81 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_90 : ∃ k : ℕ, f^[k] 361 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 361 = 405) (by decide : f^[5] 405 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_91 : ∃ k : ℕ, f^[k] 365 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 365 = 409) (by decide : f^[5] 409 = 459)) (by decide : f^[5] 459 = 85)) (by decide : f^[5] 85 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_92 : ∃ k : ℕ, f^[k] 369 ∈ ({1, 9, 33} : Finset ℕ) := ⟨37, by rw [(iter_trans (k := 37) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 369 = 2487) (by decide : f^[5] 2487 = 465)) (by decide : f^[5] 465 = 3135)) (by decide : f^[5] 3135 = 97)) (by decide : f^[5] 97 = 651)) (by decide : f^[5] 651 = 121)) (by decide : f^[5] 121 = 135)) (by decide : f^[2] 135 = 33))]; decide⟩
private theorem reach_93 : ∃ k : ℕ, f^[k] 373 ∈ ({1, 9, 33} : Finset ℕ) := ⟨18, by rw [(iter_trans (k := 18) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 373 = 69) (by decide : f^[5] 69 = 75)) (by decide : f^[5] 75 = 13)) (by decide : f^[3] 13 = 9))]; decide⟩
private theorem reach_94 : ∃ k : ℕ, f^[k] 377 ∈ ({1, 9, 33} : Finset ℕ) := ⟨23, by rw [(iter_trans (k := 23) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 377 = 423) (by decide : f^[5] 423 = 471)) (by decide : f^[5] 471 = 87)) (by decide : f^[5] 87 = 15)) (by decide : f^[3] 15 = 1))]; decide⟩
private theorem reach_95 : ∃ k : ℕ, f^[k] 381 ∈ ({1, 9, 33} : Finset ℕ) := ⟨13, by rw [(iter_trans (k := 13) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 381 = 427) (by decide : f^[5] 427 = 79)) (by decide : f^[3] 79 = 9))]; decide⟩
private theorem reach_96 : ∃ k : ℕ, f^[k] 385 ∈ ({1, 9, 33} : Finset ℕ) := ⟨36, by rw [(iter_trans (k := 36) rfl (iter_trans (k := 35) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 385 = 2595) (by decide : f^[5] 2595 = 2917)) (by decide : f^[5] 2917 = 3279)) (by decide : f^[5] 3279 = 613)) (by decide : f^[5] 613 = 687)) (by decide : f^[5] 687 = 127)) (by decide : f^[5] 127 = 3)) (by decide : f^[1] 3 = 1))]; decide⟩
private theorem reach_97 : ∃ k : ℕ, f^[k] 389 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 389 = 435) (by decide : f^[5] 435 = 487)) (by decide : f^[5] 487 = 543)) (by decide : f^[4] 543 = 33))]; decide⟩
private theorem reach_98 : ∃ k : ℕ, f^[k] 393 ∈ ({1, 9, 33} : Finset ℕ) := ⟨19, by rw [(iter_trans (k := 19) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 393 = 441) (by decide : f^[5] 441 = 495)) (by decide : f^[5] 495 = 91)) (by decide : f^[4] 91 = 33))]; decide⟩
private theorem reach_99 : ∃ k : ℕ, f^[k] 397 ∈ ({1, 9, 33} : Finset ℕ) := ⟨31, by rw [(iter_trans (k := 31) rfl (iter_trans (k := 30) rfl (iter_trans (k := 25) rfl (iter_trans (k := 20) rfl (iter_trans (k := 15) rfl (iter_trans (k := 10) rfl (by decide : f^[5] 397 = 445) (by decide : f^[5] 445 = 499)) (by decide : f^[5] 499 = 559)) (by decide : f^[5] 559 = 103)) (by decide : f^[5] 103 = 111)) (by decide : f^[5] 111 = 19)) (by decide : f^[1] 19 = 9))]; decide⟩

private theorem reach_block_0_24 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 24) :
    ∃ k : ℕ, f^[k] (4 * m + 1) ∈ ({1, 9, 33} : Finset ℕ) := by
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
    ∃ k : ℕ, f^[k] (4 * m + 1) ∈ ({1, 9, 33} : Finset ℕ) := by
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
    ∃ k : ℕ, f^[k] (4 * m + 1) ∈ ({1, 9, 33} : Finset ℕ) := by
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
    ∃ k : ℕ, f^[k] (4 * m + 1) ∈ ({1, 9, 33} : Finset ℕ) := by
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
    ∃ k : ℕ, f^[k] (4 * m + 1) ∈ ({1, 9, 33} : Finset ℕ) := by
  rcases Nat.lt_or_ge m 25 with h25 | h25
  · exact reach_block_0_24 m (Nat.zero_le m) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge m 50 with h50 | h50
  · exact reach_block_25_49 m h25 (Nat.lt_succ_iff.mp h50)
  rcases Nat.lt_or_ge m 75 with h75 | h75
  · exact reach_block_50_74 m h50 (Nat.lt_succ_iff.mp h75)
  exact reach_block_75_99 m h75 hm

def H1 : Prop := ∀ d : ℕ, Odd d → d ≤ 397 → d % 4 = 1 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

def H2 : Prop := ∀ d : ℕ, Odd d → 397 < d → d % 4 = 1 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

theorem H1_holds : H1 := by
  intro d _ hd hmod
  have hm : d / 4 ≤ 99 := by omega
  have heq : d = 4 * (d / 4) + 1 := by omega
  rw [heq]
  exact reach_of_le (d / 4) hm

theorem main : H1 → H2 → OMA.R_oeis_a261671_R3.H1 := by
  intro h1 h2 d hd hmod
  rcases Nat.lt_or_ge 397 d with h | h
  · exact h2 d hd h hmod
  · exact h1 d hd h hmod

end OMA.R_oeis_a261671_R3_H1_R1
