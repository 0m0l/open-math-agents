import OMAReductions.R_oeis_a399721_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a399721.R1 at n = 48.
  For every n with 23 < n ≤ 48 and n % 5 ≠ 0 (20 cases), we exhibit an explicit
  t > 0 with step^[t] n < n.
  The leftover is every n > 48.
-/

namespace OMA.R_oeis_a399721_R1_H2_R1

open OMA.S_oeis_a399721

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : step^[m] a = b) (h2 : step^[n] b = c) :
    step^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem drop_24 : ∃ t : ℕ, 0 < t ∧ step^[t] 24 < 24 := ⟨5, by norm_num, by rw [(iter_trans (k := 5) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 24 = 31) (by decide : step^[2] 31 = 39)) (by decide : step^[1] 39 = 23))]; norm_num⟩
private theorem drop_26 : ∃ t : ℕ, 0 < t ∧ step^[t] 26 < 26 := ⟨1, by norm_num, by rw [(by decide : step^[1] 26 = 17)]; norm_num⟩
private theorem drop_27 : ∃ t : ℕ, 0 < t ∧ step^[t] 27 < 27 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 27 = 33) (by decide : step^[1] 33 = 21))]; norm_num⟩
private theorem drop_28 : ∃ t : ℕ, 0 < t ∧ step^[t] 28 < 28 := ⟨1, by norm_num, by rw [(by decide : step^[1] 28 = 16)]; norm_num⟩
private theorem drop_29 : ∃ t : ℕ, 0 < t ∧ step^[t] 29 < 29 := ⟨1, by norm_num, by rw [(by decide : step^[1] 29 = 18)]; norm_num⟩
private theorem drop_31 : ∃ t : ℕ, 0 < t ∧ step^[t] 31 < 31 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 31 = 39) (by decide : step^[1] 39 = 23))]; norm_num⟩
private theorem drop_32 : ∃ t : ℕ, 0 < t ∧ step^[t] 32 < 32 := ⟨1, by norm_num, by rw [(by decide : step^[1] 32 = 19)]; norm_num⟩
private theorem drop_33 : ∃ t : ℕ, 0 < t ∧ step^[t] 33 < 33 := ⟨1, by norm_num, by rw [(by decide : step^[1] 33 = 21)]; norm_num⟩
private theorem drop_34 : ∃ t : ℕ, 0 < t ∧ step^[t] 34 < 34 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 34 = 41) (by decide : step^[1] 41 = 27))]; norm_num⟩
private theorem drop_36 : ∃ t : ℕ, 0 < t ∧ step^[t] 36 < 36 := ⟨1, by norm_num, by rw [(by decide : step^[1] 36 = 22)]; norm_num⟩
private theorem drop_37 : ∃ t : ℕ, 0 < t ∧ step^[t] 37 < 37 := ⟨1, by norm_num, by rw [(by decide : step^[1] 37 = 24)]; norm_num⟩
private theorem drop_38 : ∃ t : ℕ, 0 < t ∧ step^[t] 38 < 38 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 38 = 47) (by decide : step^[1] 47 = 29))]; norm_num⟩
private theorem drop_39 : ∃ t : ℕ, 0 < t ∧ step^[t] 39 < 39 := ⟨1, by norm_num, by rw [(by decide : step^[1] 39 = 23)]; norm_num⟩
private theorem drop_41 : ∃ t : ℕ, 0 < t ∧ step^[t] 41 < 41 := ⟨1, by norm_num, by rw [(by decide : step^[1] 41 = 27)]; norm_num⟩
private theorem drop_42 : ∃ t : ℕ, 0 < t ∧ step^[t] 42 < 42 := ⟨8, by norm_num, by rw [(iter_trans (k := 8) rfl (iter_trans (k := 6) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 42 = 53) (by decide : step^[2] 53 = 67)) (by decide : step^[2] 67 = 83)) (by decide : step^[2] 83 = 32))]; norm_num⟩
private theorem drop_43 : ∃ t : ℕ, 0 < t ∧ step^[t] 43 < 43 := ⟨1, by norm_num, by rw [(by decide : step^[1] 43 = 26)]; norm_num⟩
private theorem drop_44 : ∃ t : ℕ, 0 < t ∧ step^[t] 44 < 44 := ⟨1, by norm_num, by rw [(by decide : step^[1] 44 = 28)]; norm_num⟩
private theorem drop_46 : ∃ t : ℕ, 0 < t ∧ step^[t] 46 < 46 := ⟨125, by norm_num, by rw [(iter_trans (k := 125) rfl (iter_trans (k := 124) rfl (iter_trans (k := 122) rfl (iter_trans (k := 120) rfl (iter_trans (k := 118) rfl (iter_trans (k := 116) rfl (iter_trans (k := 114) rfl (iter_trans (k := 112) rfl (iter_trans (k := 110) rfl (iter_trans (k := 108) rfl (iter_trans (k := 106) rfl (iter_trans (k := 104) rfl (iter_trans (k := 102) rfl (iter_trans (k := 100) rfl (iter_trans (k := 98) rfl (iter_trans (k := 96) rfl (iter_trans (k := 94) rfl (iter_trans (k := 92) rfl (iter_trans (k := 90) rfl (iter_trans (k := 88) rfl (iter_trans (k := 86) rfl (iter_trans (k := 84) rfl (iter_trans (k := 82) rfl (iter_trans (k := 80) rfl (iter_trans (k := 78) rfl (iter_trans (k := 76) rfl (iter_trans (k := 74) rfl (iter_trans (k := 72) rfl (iter_trans (k := 70) rfl (iter_trans (k := 68) rfl (iter_trans (k := 66) rfl (iter_trans (k := 64) rfl (iter_trans (k := 62) rfl (iter_trans (k := 60) rfl (iter_trans (k := 58) rfl (iter_trans (k := 56) rfl (iter_trans (k := 54) rfl (iter_trans (k := 52) rfl (iter_trans (k := 50) rfl (iter_trans (k := 48) rfl (iter_trans (k := 46) rfl (iter_trans (k := 44) rfl (iter_trans (k := 42) rfl (iter_trans (k := 40) rfl (iter_trans (k := 38) rfl (iter_trans (k := 36) rfl (iter_trans (k := 34) rfl (iter_trans (k := 32) rfl (iter_trans (k := 30) rfl (iter_trans (k := 28) rfl (iter_trans (k := 26) rfl (iter_trans (k := 24) rfl (iter_trans (k := 22) rfl (iter_trans (k := 20) rfl (iter_trans (k := 18) rfl (iter_trans (k := 16) rfl (iter_trans (k := 14) rfl (iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (iter_trans (k := 6) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 46 = 184) (by decide : step^[2] 184 = 71)) (by decide : step^[2] 71 = 89)) (by decide : step^[2] 89 = 111)) (by decide : step^[2] 111 = 444)) (by decide : step^[2] 444 = 1776)) (by decide : step^[2] 1776 = 679)) (by decide : step^[2] 679 = 2716)) (by decide : step^[2] 2716 = 10864)) (by decide : step^[2] 10864 = 13426)) (by decide : step^[2] 13426 = 5129)) (by decide : step^[2] 5129 = 6341)) (by decide : step^[2] 6341 = 7839)) (by decide : step^[2] 7839 = 9691)) (by decide : step^[2] 9691 = 11979)) (by decide : step^[2] 11979 = 4576)) (by decide : step^[2] 4576 = 5654)) (by decide : step^[2] 5654 = 6986)) (by decide : step^[2] 6986 = 2669)) (by decide : step^[2] 2669 = 10676)) (by decide : step^[2] 10676 = 13194)) (by decide : step^[2] 13194 = 16306)) (by decide : step^[2] 16306 = 6229)) (by decide : step^[2] 6229 = 7701)) (by decide : step^[2] 7701 = 9519)) (by decide : step^[2] 9519 = 3636)) (by decide : step^[2] 3636 = 1389)) (by decide : step^[2] 1389 = 531)) (by decide : step^[2] 531 = 654)) (by decide : step^[2] 654 = 806)) (by decide : step^[2] 806 = 994)) (by decide : step^[2] 994 = 1226)) (by decide : step^[2] 1226 = 469)) (by decide : step^[2] 469 = 581)) (by decide : step^[2] 581 = 719)) (by decide : step^[2] 719 = 886)) (by decide : step^[2] 886 = 339)) (by decide : step^[2] 339 = 1356)) (by decide : step^[2] 1356 = 519)) (by decide : step^[2] 519 = 641)) (by decide : step^[2] 641 = 244)) (by decide : step^[2] 244 = 301)) (by decide : step^[2] 301 = 374)) (by decide : step^[2] 374 = 461)) (by decide : step^[2] 461 = 569)) (by decide : step^[2] 569 = 706)) (by decide : step^[2] 706 = 269)) (by decide : step^[2] 269 = 1076)) (by decide : step^[2] 1076 = 1329)) (by decide : step^[2] 1329 = 1646)) (by decide : step^[2] 1646 = 629)) (by decide : step^[2] 629 = 241)) (by decide : step^[2] 241 = 299)) (by decide : step^[2] 299 = 371)) (by decide : step^[2] 371 = 459)) (by decide : step^[2] 459 = 176)) (by decide : step^[2] 176 = 219)) (by decide : step^[2] 219 = 271)) (by decide : step^[2] 271 = 104)) (by decide : step^[2] 104 = 126)) (by decide : step^[2] 126 = 49)) (by decide : step^[2] 49 = 61)) (by decide : step^[1] 61 = 37))]; norm_num⟩
private theorem drop_47 : ∃ t : ℕ, 0 < t ∧ step^[t] 47 < 47 := ⟨1, by norm_num, by rw [(by decide : step^[1] 47 = 29)]; norm_num⟩
private theorem drop_48 : ∃ t : ℕ, 0 < t ∧ step^[t] 48 < 48 := ⟨1, by norm_num, by rw [(by decide : step^[1] 48 = 31)]; norm_num⟩

def H1 : Prop := ∀ n : ℕ, 23 < n → n ≤ 48 → n % 5 ≠ 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

def H2 : Prop := ∀ n : ℕ, 48 < n → n % 5 ≠ 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

theorem H1_holds : H1 := by
  intro n hlo hhi hmod
  have hlo' : 24 ≤ n := by omega
  interval_cases n
  · exact drop_24
  · omega
  · exact drop_26
  · exact drop_27
  · exact drop_28
  · exact drop_29
  · omega
  · exact drop_31
  · exact drop_32
  · exact drop_33
  · exact drop_34
  · omega
  · exact drop_36
  · exact drop_37
  · exact drop_38
  · exact drop_39
  · omega
  · exact drop_41
  · exact drop_42
  · exact drop_43
  · exact drop_44
  · omega
  · exact drop_46
  · exact drop_47
  · exact drop_48

theorem main : H1 → H2 → OMA.R_oeis_a399721_R1.H2 := by
  intro h1 h2 n hlo hmod
  rcases Nat.lt_or_ge 48 n with h | h
  · exact h2 n h hmod
  · exact h1 n hlo h hmod

end OMA.R_oeis_a399721_R1_H2_R1
