import OMAReductions.R_oeis_a399721_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a399721.R1 at n = 170.
  For every n with 70 < n ≤ 170 and n % 5 = 0 (20 cases), we exhibit an explicit
  t > 0 with step^[t] n < n.
  The leftover is every n > 170.
-/

namespace OMA.R_oeis_a399721_R1_H1_R1

open OMA.S_oeis_a399721

private lemma iter_trans {a b c m n k : ℕ} (hk : n + m = k) (h1 : step^[m] a = b) (h2 : step^[n] b = c) :
    step^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem drop_15 : ∃ t : ℕ, 0 < t ∧ step^[t] 75 < 75 := ⟨1, by norm_num, by rw [(by decide : step^[1] 75 = 45)]; norm_num⟩
private theorem drop_16 : ∃ t : ℕ, 0 < t ∧ step^[t] 80 < 80 := ⟨1, by norm_num, by rw [(by decide : step^[1] 80 = 50)]; norm_num⟩
private theorem drop_17 : ∃ t : ℕ, 0 < t ∧ step^[t] 85 < 85 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 85 = 105) (by decide : step^[1] 105 = 65))]; norm_num⟩
private theorem drop_18 : ∃ t : ℕ, 0 < t ∧ step^[t] 90 < 90 := ⟨1, by norm_num, by rw [(by decide : step^[1] 90 = 55)]; norm_num⟩
private theorem drop_19 : ∃ t : ℕ, 0 < t ∧ step^[t] 95 < 95 := ⟨1, by norm_num, by rw [(by decide : step^[1] 95 = 60)]; norm_num⟩
private theorem drop_20 : ∃ t : ℕ, 0 < t ∧ step^[t] 100 < 100 := ⟨5, by norm_num, by rw [(iter_trans (k := 5) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 100 = 125) (by decide : step^[2] 125 = 155)) (by decide : step^[1] 155 = 95))]; norm_num⟩
private theorem drop_21 : ∃ t : ℕ, 0 < t ∧ step^[t] 105 < 105 := ⟨1, by norm_num, by rw [(by decide : step^[1] 105 = 65)]; norm_num⟩
private theorem drop_22 : ∃ t : ℕ, 0 < t ∧ step^[t] 110 < 110 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 110 = 135) (by decide : step^[1] 135 = 85))]; norm_num⟩
private theorem drop_23 : ∃ t : ℕ, 0 < t ∧ step^[t] 115 < 115 := ⟨1, by norm_num, by rw [(by decide : step^[1] 115 = 70)]; norm_num⟩
private theorem drop_24 : ∃ t : ℕ, 0 < t ∧ step^[t] 120 < 120 := ⟨1, by norm_num, by rw [(by decide : step^[1] 120 = 75)]; norm_num⟩
private theorem drop_25 : ∃ t : ℕ, 0 < t ∧ step^[t] 125 < 125 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 125 = 155) (by decide : step^[1] 155 = 95))]; norm_num⟩
private theorem drop_26 : ∃ t : ℕ, 0 < t ∧ step^[t] 130 < 130 := ⟨1, by norm_num, by rw [(by decide : step^[1] 130 = 80)]; norm_num⟩
private theorem drop_27 : ∃ t : ℕ, 0 < t ∧ step^[t] 135 < 135 := ⟨1, by norm_num, by rw [(by decide : step^[1] 135 = 85)]; norm_num⟩
private theorem drop_28 : ∃ t : ℕ, 0 < t ∧ step^[t] 140 < 140 := ⟨120, by norm_num, by rw [(iter_trans (k := 120) rfl (iter_trans (k := 118) rfl (iter_trans (k := 116) rfl (iter_trans (k := 114) rfl (iter_trans (k := 112) rfl (iter_trans (k := 110) rfl (iter_trans (k := 108) rfl (iter_trans (k := 106) rfl (iter_trans (k := 104) rfl (iter_trans (k := 102) rfl (iter_trans (k := 100) rfl (iter_trans (k := 98) rfl (iter_trans (k := 96) rfl (iter_trans (k := 94) rfl (iter_trans (k := 92) rfl (iter_trans (k := 90) rfl (iter_trans (k := 88) rfl (iter_trans (k := 86) rfl (iter_trans (k := 84) rfl (iter_trans (k := 82) rfl (iter_trans (k := 80) rfl (iter_trans (k := 78) rfl (iter_trans (k := 76) rfl (iter_trans (k := 74) rfl (iter_trans (k := 72) rfl (iter_trans (k := 70) rfl (iter_trans (k := 68) rfl (iter_trans (k := 66) rfl (iter_trans (k := 64) rfl (iter_trans (k := 62) rfl (iter_trans (k := 60) rfl (iter_trans (k := 58) rfl (iter_trans (k := 56) rfl (iter_trans (k := 54) rfl (iter_trans (k := 52) rfl (iter_trans (k := 50) rfl (iter_trans (k := 48) rfl (iter_trans (k := 46) rfl (iter_trans (k := 44) rfl (iter_trans (k := 42) rfl (iter_trans (k := 40) rfl (iter_trans (k := 38) rfl (iter_trans (k := 36) rfl (iter_trans (k := 34) rfl (iter_trans (k := 32) rfl (iter_trans (k := 30) rfl (iter_trans (k := 28) rfl (iter_trans (k := 26) rfl (iter_trans (k := 24) rfl (iter_trans (k := 22) rfl (iter_trans (k := 20) rfl (iter_trans (k := 18) rfl (iter_trans (k := 16) rfl (iter_trans (k := 14) rfl (iter_trans (k := 12) rfl (iter_trans (k := 10) rfl (iter_trans (k := 8) rfl (iter_trans (k := 6) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 140 = 560) (by decide : step^[2] 560 = 690)) (by decide : step^[2] 690 = 2760)) (by decide : step^[2] 2760 = 1055)) (by decide : step^[2] 1055 = 1305)) (by decide : step^[2] 1305 = 5220)) (by decide : step^[2] 5220 = 6450)) (by decide : step^[2] 6450 = 7970)) (by decide : step^[2] 7970 = 3045)) (by decide : step^[2] 3045 = 3765)) (by decide : step^[2] 3765 = 4655)) (by decide : step^[2] 4655 = 5755)) (by decide : step^[2] 5755 = 7115)) (by decide : step^[2] 7115 = 8795)) (by decide : step^[2] 8795 = 3360)) (by decide : step^[2] 3360 = 13440)) (by decide : step^[2] 13440 = 16610)) (by decide : step^[2] 16610 = 6345)) (by decide : step^[2] 6345 = 25380)) (by decide : step^[2] 25380 = 9695)) (by decide : step^[2] 9695 = 11985)) (by decide : step^[2] 11985 = 14815)) (by decide : step^[2] 14815 = 18310)) (by decide : step^[2] 18310 = 22630)) (by decide : step^[2] 22630 = 27970)) (by decide : step^[2] 27970 = 111880)) (by decide : step^[2] 111880 = 42735)) (by decide : step^[2] 42735 = 52825)) (by decide : step^[2] 52825 = 65295)) (by decide : step^[2] 65295 = 24940)) (by decide : step^[2] 24940 = 30830)) (by decide : step^[2] 30830 = 38110)) (by decide : step^[2] 38110 = 152440)) (by decide : step^[2] 152440 = 188425)) (by decide : step^[2] 188425 = 232905)) (by decide : step^[2] 232905 = 931620)) (by decide : step^[2] 931620 = 1151545)) (by decide : step^[2] 1151545 = 1423390)) (by decide : step^[2] 1423390 = 1759410)) (by decide : step^[2] 1759410 = 672035)) (by decide : step^[2] 672035 = 256695)) (by decide : step^[2] 256695 = 317290)) (by decide : step^[2] 317290 = 121195)) (by decide : step^[2] 121195 = 149805)) (by decide : step^[2] 149805 = 57220)) (by decide : step^[2] 57220 = 70730)) (by decide : step^[2] 70730 = 87430)) (by decide : step^[2] 87430 = 33395)) (by decide : step^[2] 33395 = 12755)) (by decide : step^[2] 12755 = 15765)) (by decide : step^[2] 15765 = 19490)) (by decide : step^[2] 19490 = 7445)) (by decide : step^[2] 7445 = 9200)) (by decide : step^[2] 9200 = 3515)) (by decide : step^[2] 3515 = 4345)) (by decide : step^[2] 4345 = 1660)) (by decide : step^[2] 1660 = 635)) (by decide : step^[2] 635 = 785)) (by decide : step^[2] 785 = 300)) (by decide : step^[2] 300 = 115))]; norm_num⟩
private theorem drop_29 : ∃ t : ℕ, 0 < t ∧ step^[t] 145 < 145 := ⟨1, by norm_num, by rw [(by decide : step^[1] 145 = 90)]; norm_num⟩
private theorem drop_30 : ∃ t : ℕ, 0 < t ∧ step^[t] 150 < 150 := ⟨3, by norm_num, by rw [(iter_trans (k := 3) rfl (by decide : step^[2] 150 = 185) (by decide : step^[1] 185 = 115))]; norm_num⟩
private theorem drop_31 : ∃ t : ℕ, 0 < t ∧ step^[t] 155 < 155 := ⟨1, by norm_num, by rw [(by decide : step^[1] 155 = 95)]; norm_num⟩
private theorem drop_32 : ∃ t : ℕ, 0 < t ∧ step^[t] 160 < 160 := ⟨1, by norm_num, by rw [(by decide : step^[1] 160 = 100)]; norm_num⟩
private theorem drop_33 : ∃ t : ℕ, 0 < t ∧ step^[t] 165 < 165 := ⟨8, by norm_num, by rw [(iter_trans (k := 8) rfl (iter_trans (k := 6) rfl (iter_trans (k := 4) rfl (by decide : step^[2] 165 = 205) (by decide : step^[2] 205 = 255)) (by decide : step^[2] 255 = 315)) (by decide : step^[2] 315 = 120))]; norm_num⟩
private theorem drop_34 : ∃ t : ℕ, 0 < t ∧ step^[t] 170 < 170 := ⟨1, by norm_num, by rw [(by decide : step^[1] 170 = 105)]; norm_num⟩

def H1 : Prop := ∀ n : ℕ, 70 < n → n ≤ 170 → n % 5 = 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

def H2 : Prop := ∀ n : ℕ, 170 < n → n % 5 = 0 → ∃ t : ℕ, 0 < t ∧ step^[t] n < n

theorem H1_holds : H1 := by
  intro n hlo hhi hmod
  have hklo : 15 ≤ n / 5 := by omega
  have hkhi : n / 5 ≤ 34 := by omega
  have heq : n = 5 * (n / 5) := by omega
  rw [heq]
  generalize n / 5 = k at hklo hkhi
  interval_cases k
  · exact drop_15
  · exact drop_16
  · exact drop_17
  · exact drop_18
  · exact drop_19
  · exact drop_20
  · exact drop_21
  · exact drop_22
  · exact drop_23
  · exact drop_24
  · exact drop_25
  · exact drop_26
  · exact drop_27
  · exact drop_28
  · exact drop_29
  · exact drop_30
  · exact drop_31
  · exact drop_32
  · exact drop_33
  · exact drop_34

theorem main : H1 → H2 → OMA.R_oeis_a399721_R1.H1 := by
  intro h1 h2 n hlo hmod
  rcases Nat.lt_or_ge 170 n with h | h
  · exact h2 n h hmod
  · exact h1 n hlo h hmod

end OMA.R_oeis_a399721_R1_H1_R1
