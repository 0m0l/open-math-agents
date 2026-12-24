import OMAReductions.R_oeis_a219303_R2
import Mathlib

/-! Threshold split for H2 of oeis-a219303.R2 at n = 1080 (80 cases in [1001, 1080]). -/

namespace OMA.R_oeis_a219303_R2_H2_R1

open OMA.S_oeis_a219303

private lemma sqrt_eq {x s : ℕ} (h1 : s * s ≤ x) (h2 : x < (s + 1) * (s + 1)) : Nat.sqrt x = s := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h2)
  · exact Nat.le_sqrt.mpr h1

private lemma g_eq {x s y : ℕ} (h1 : s * s ≤ x) (h2 : x < (s + 1) * (s + 1))
    (hy : s * (x - s ^ 2) = y) : g x = y := by
  unfold g; rw [sqrt_eq h1 h2, hy]

private lemma iter_step {a b c k : ℕ} (h1 : g^[k] a = b) (h2 : g b = c) : g^[k + 1] a = c := by
  rw [Function.iterate_succ_apply', h1, h2]

private lemma bounded_of_periodic {n pre per B : ℕ} (hper : 0 < per)
    (hcyc : g^[pre + per] n = g^[pre] n)
    (hbd : ∀ i < pre + per, g^[i] n ≤ B) : ∃ B' : ℕ, ∀ k : ℕ, g^[k] n ≤ B' := by
  have hshift : ∀ q r : ℕ, g^[pre + (q * per + r)] n = g^[pre + r] n := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : pre + ((q + 1) * per + r) = (q * per + r) + (pre + per) := by ring
      rw [heq, Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply]
      have heq2 : (q * per + r) + pre = pre + (q * per + r) := by omega
      rw [heq2, ih r]
  refine ⟨B, fun k => ?_⟩
  by_cases hk : k < pre + per
  · exact hbd k hk
  · have hge : pre ≤ k := by omega
    have hdiv : k = pre + ((k - pre) / per * per + (k - pre) % per) := by
      have := Nat.div_add_mod (k - pre) per
      rw [Nat.mul_comm] at this; omega
    rw [hdiv, hshift]
    exact hbd (pre + (k - pre) % per) (by have := Nat.mod_lt (k - pre) hper; omega)

private theorem case_1001 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1001 < 1001) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1001 ≤ B) := by
  left
  have h0 : g^[0] 1001 = 1001 := rfl
  have h1 : g^[1] 1001 = 1240 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1001 = 525 := iter_step h1 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1002 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1002 < 1002) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1002 ≤ B) := by
  left
  have h0 : g^[0] 1002 = 1002 := rfl
  have h1 : g^[1] 1002 = 1271 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1002 = 1610 := iter_step h1 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1002 = 400 := iter_step h2 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨3, by norm_num, by rw [h3]; norm_num⟩
private theorem case_1003 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1003 < 1003) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1003 ≤ B) := by
  left
  have h0 : g^[0] 1003 = 1003 := rfl
  have h1 : g^[1] 1003 = 1302 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1003 = 216 := iter_step h1 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1004 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1004 < 1004) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1004 ≤ B) := by
  left
  have h0 : g^[0] 1004 = 1004 := rfl
  have h1 : g^[1] 1004 = 1333 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1004 = 1332 := iter_step h1 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1004 = 1296 := iter_step h2 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1004 = 0 := iter_step h3 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨4, by norm_num, by rw [h4]; norm_num⟩
private theorem case_1005 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1005 < 1005) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1005 ≤ B) := by
  left
  have h0 : g^[0] 1005 = 1005 := rfl
  have h1 : g^[1] 1005 = 1364 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1005 = 2448 := iter_step h1 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1005 = 2303 := iter_step h2 (g_eq (s := 49) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1005 = 4418 := iter_step h3 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1005 = 4092 := iter_step h4 (g_eq (s := 66) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1005 = 7749 := iter_step h5 (g_eq (s := 63) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1005 = 440 := iter_step h6 (g_eq (s := 88) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨7, by norm_num, by rw [h7]; norm_num⟩
private theorem case_1006 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1006 < 1006) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1006 ≤ B) := by
  left
  have h0 : g^[0] 1006 = 1006 := rfl
  have h1 : g^[1] 1006 = 1395 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1006 = 962 := iter_step h1 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1007 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1007 < 1007) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1007 ≤ B) := by
  left
  have h0 : g^[0] 1007 = 1007 := rfl
  have h1 : g^[1] 1007 = 1426 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1007 = 2109 := iter_step h1 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1007 = 3780 := iter_step h2 (g_eq (s := 45) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1007 = 3599 := iter_step h3 (g_eq (s := 61) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1007 = 6962 := iter_step h4 (g_eq (s := 59) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1007 = 6059 := iter_step h5 (g_eq (s := 83) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1007 = 10010 := iter_step h6 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1007 = 1000 := iter_step h7 (g_eq (s := 100) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨8, by norm_num, by rw [h8]; norm_num⟩
private theorem case_1008 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1008 < 1008) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1008 ≤ B) := by
  left
  have h0 : g^[0] 1008 = 1008 := rfl
  have h1 : g^[1] 1008 = 1457 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1008 = 494 := iter_step h1 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1009 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1009 < 1009) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1009 ≤ B) := by
  left
  have h0 : g^[0] 1009 = 1009 := rfl
  have h1 : g^[1] 1009 = 1488 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1009 = 1672 := iter_step h1 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1009 = 2880 := iter_step h2 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1009 = 3763 := iter_step h3 (g_eq (s := 53) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1009 = 2562 := iter_step h4 (g_eq (s := 61) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1009 = 3100 := iter_step h5 (g_eq (s := 50) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1009 = 4125 := iter_step h6 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1009 = 1856 := iter_step h7 (g_eq (s := 64) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1009 = 301 := iter_step h8 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨9, by norm_num, by rw [h9]; norm_num⟩
private theorem case_1010 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1010 < 1010) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1010 ≤ B) := by
  left
  have h0 : g^[0] 1010 = 1010 := rfl
  have h1 : g^[1] 1010 = 1519 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1010 = 2850 := iter_step h1 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1010 = 2173 := iter_step h2 (g_eq (s := 53) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1010 = 2622 := iter_step h3 (g_eq (s := 46) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1010 = 1071 := iter_step h4 (g_eq (s := 51) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1010 = 1504 := iter_step h5 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1010 = 2280 := iter_step h6 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1010 = 3337 := iter_step h7 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1010 = 5016 := iter_step h8 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1010 = 8120 := iter_step h9 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1010 = 1800 := iter_step h10 (g_eq (s := 90) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1010 = 1512 := iter_step h11 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1010 = 2584 := iter_step h12 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1010 = 4200 := iter_step h13 (g_eq (s := 50) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1010 = 6656 := iter_step h14 (g_eq (s := 64) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1010 = 7695 := iter_step h15 (g_eq (s := 81) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1010 = 10962 := iter_step h16 (g_eq (s := 87) (by norm_num) (by norm_num) (by norm_num))
  have h18 : g^[18] 1010 = 15184 := iter_step h17 (g_eq (s := 104) (by norm_num) (by norm_num) (by norm_num))
  have h19 : g^[19] 1010 = 6765 := iter_step h18 (g_eq (s := 123) (by norm_num) (by norm_num) (by norm_num))
  have h20 : g^[20] 1010 = 3362 := iter_step h19 (g_eq (s := 82) (by norm_num) (by norm_num) (by norm_num))
  have h21 : g^[21] 1010 = 6441 := iter_step h20 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h22 : g^[22] 1010 = 3280 := iter_step h21 (g_eq (s := 80) (by norm_num) (by norm_num) (by norm_num))
  have h23 : g^[23] 1010 = 1767 := iter_step h22 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h24 : g^[24] 1010 = 126 := iter_step h23 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨24, by norm_num, by rw [h24]; norm_num⟩
private theorem case_1011 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1011 < 1011) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1011 ≤ B) := by
  left
  have h0 : g^[0] 1011 = 1011 := rfl
  have h1 : g^[1] 1011 = 1550 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1011 = 1131 := iter_step h1 (g_eq (s := 39) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1011 = 1386 := iter_step h2 (g_eq (s := 33) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1011 = 629 := iter_step h3 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨4, by norm_num, by rw [h4]; norm_num⟩
private theorem case_1012 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1012 < 1012) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1012 ≤ B) := by
  right
  have h0 : g^[0] 1012 = 1012 := rfl
  have h1 : g^[1] 1012 = 1581 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1012 = 2340 := iter_step h1 (g_eq (s := 39) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1012 = 1728 := iter_step h2 (g_eq (s := 48) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1012 = 1927 := iter_step h3 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1012 = 3354 := iter_step h4 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1012 = 5985 := iter_step h5 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1012 = 4312 := iter_step h6 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1012 = 5655 := iter_step h7 (g_eq (s := 65) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1012 = 2250 := iter_step h8 (g_eq (s := 75) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1012 = 1927 := iter_step h9 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  refine bounded_of_periodic (pre := 4) (per := 6) (B := 5985) (by norm_num) (h10.trans h4.symm) (fun i hi => ?_)
  interval_cases i
  · rw [h0]; try norm_num
  · rw [h1]; try norm_num
  · rw [h2]; try norm_num
  · rw [h3]; try norm_num
  · rw [h4]; try norm_num
  · rw [h5]; try norm_num
  · rw [h6]; try norm_num
  · rw [h7]; try norm_num
  · rw [h8]; try norm_num
  · rw [h9]; try norm_num
private theorem case_1013 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1013 < 1013) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1013 ≤ B) := by
  left
  have h0 : g^[0] 1013 = 1013 := rfl
  have h1 : g^[1] 1013 = 1612 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1013 = 480 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1014 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1014 < 1014) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1014 ≤ B) := by
  left
  have h0 : g^[0] 1014 = 1014 := rfl
  have h1 : g^[1] 1014 = 1643 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1014 = 1720 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1014 = 1599 := iter_step h2 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1014 = 3042 := iter_step h3 (g_eq (s := 39) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1014 = 935 := iter_step h4 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨5, by norm_num, by rw [h5]; norm_num⟩
private theorem case_1015 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1015 < 1015) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1015 ≤ B) := by
  left
  have h0 : g^[0] 1015 = 1015 := rfl
  have h1 : g^[1] 1015 = 1674 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1015 = 2960 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1015 = 2376 := iter_step h2 (g_eq (s := 54) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1015 = 3456 := iter_step h3 (g_eq (s := 48) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1015 = 5336 := iter_step h4 (g_eq (s := 58) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1015 = 511 := iter_step h5 (g_eq (s := 73) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨6, by norm_num, by rw [h6]; norm_num⟩
private theorem case_1016 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1016 < 1016) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1016 ≤ B) := by
  left
  have h0 : g^[0] 1016 = 1016 := rfl
  have h1 : g^[1] 1016 = 1705 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1016 = 984 := iter_step h1 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1017 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1017 < 1017) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1017 ≤ B) := by
  left
  have h0 : g^[0] 1017 = 1017 := rfl
  have h1 : g^[1] 1017 = 1736 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1017 = 2255 := iter_step h1 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1017 = 2162 := iter_step h2 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1017 = 2116 := iter_step h3 (g_eq (s := 46) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1017 = 0 := iter_step h4 (g_eq (s := 46) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨5, by norm_num, by rw [h5]; norm_num⟩
private theorem case_1018 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1018 < 1018) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1018 ≤ B) := by
  left
  have h0 : g^[0] 1018 = 1018 := rfl
  have h1 : g^[1] 1018 = 1767 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1018 = 126 := iter_step h1 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1019 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1019 < 1019) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1019 ≤ B) := by
  left
  have h0 : g^[0] 1019 = 1019 := rfl
  have h1 : g^[1] 1019 = 1798 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1019 = 1428 := iter_step h1 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1019 = 2183 := iter_step h2 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1019 = 3082 := iter_step h3 (g_eq (s := 46) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1019 = 3135 := iter_step h4 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1019 = 6050 := iter_step h5 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1019 = 9317 := iter_step h6 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1019 = 9696 := iter_step h7 (g_eq (s := 96) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1019 = 9016 := iter_step h8 (g_eq (s := 98) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1019 = 16920 := iter_step h9 (g_eq (s := 94) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1019 = 2600 := iter_step h10 (g_eq (s := 130) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1019 = 5000 := iter_step h11 (g_eq (s := 50) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1019 = 7000 := iter_step h12 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1019 = 9213 := iter_step h13 (g_eq (s := 83) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1019 = 17860 := iter_step h14 (g_eq (s := 95) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1019 = 22743 := iter_step h15 (g_eq (s := 133) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1019 = 36450 := iter_step h16 (g_eq (s := 150) (by norm_num) (by norm_num) (by norm_num))
  have h18 : g^[18] 1019 = 66500 := iter_step h17 (g_eq (s := 190) (by norm_num) (by norm_num) (by norm_num))
  have h19 : g^[19] 1019 = 115907 := iter_step h18 (g_eq (s := 257) (by norm_num) (by norm_num) (by norm_num))
  have h20 : g^[20] 1019 = 104380 := iter_step h19 (g_eq (s := 340) (by norm_num) (by norm_num) (by norm_num))
  have h21 : g^[21] 1019 = 16473 := iter_step h20 (g_eq (s := 323) (by norm_num) (by norm_num) (by norm_num))
  have h22 : g^[22] 1019 = 11392 := iter_step h21 (g_eq (s := 128) (by norm_num) (by norm_num) (by norm_num))
  have h23 : g^[23] 1019 = 16536 := iter_step h22 (g_eq (s := 106) (by norm_num) (by norm_num) (by norm_num))
  have h24 : g^[24] 1019 = 19456 := iter_step h23 (g_eq (s := 128) (by norm_num) (by norm_num) (by norm_num))
  have h25 : g^[25] 1019 = 18765 := iter_step h24 (g_eq (s := 139) (by norm_num) (by norm_num) (by norm_num))
  have h26 : g^[26] 1019 = 36584 := iter_step h25 (g_eq (s := 136) (by norm_num) (by norm_num) (by norm_num))
  have h27 : g^[27] 1019 = 19673 := iter_step h26 (g_eq (s := 191) (by norm_num) (by norm_num) (by norm_num))
  have h28 : g^[28] 1019 = 10220 := iter_step h27 (g_eq (s := 140) (by norm_num) (by norm_num) (by norm_num))
  have h29 : g^[29] 1019 = 1919 := iter_step h28 (g_eq (s := 101) (by norm_num) (by norm_num) (by norm_num))
  have h30 : g^[30] 1019 = 3010 := iter_step h29 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h31 : g^[31] 1019 = 5076 := iter_step h30 (g_eq (s := 54) (by norm_num) (by norm_num) (by norm_num))
  have h32 : g^[32] 1019 = 2485 := iter_step h31 (g_eq (s := 71) (by norm_num) (by norm_num) (by norm_num))
  have h33 : g^[33] 1019 = 4116 := iter_step h32 (g_eq (s := 49) (by norm_num) (by norm_num) (by norm_num))
  have h34 : g^[34] 1019 = 1280 := iter_step h33 (g_eq (s := 64) (by norm_num) (by norm_num) (by norm_num))
  have h35 : g^[35] 1019 = 1925 := iter_step h34 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  have h36 : g^[36] 1019 = 3268 := iter_step h35 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h37 : g^[37] 1019 = 1083 := iter_step h36 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h38 : g^[38] 1019 = 1888 := iter_step h37 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h39 : g^[39] 1019 = 1677 := iter_step h38 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h40 : g^[40] 1019 = 3080 := iter_step h39 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h41 : g^[41] 1019 = 3025 := iter_step h40 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h42 : g^[42] 1019 = 0 := iter_step h41 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨42, by norm_num, by rw [h42]; norm_num⟩
private theorem case_1020 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1020 < 1020) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1020 ≤ B) := by
  left
  have h0 : g^[0] 1020 = 1020 := rfl
  have h1 : g^[1] 1020 = 1829 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1020 = 2730 := iter_step h1 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1020 = 1352 := iter_step h2 (g_eq (s := 52) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1020 = 2016 := iter_step h3 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1020 = 3520 := iter_step h4 (g_eq (s := 44) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1020 = 2301 := iter_step h5 (g_eq (s := 59) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1020 = 4324 := iter_step h6 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1020 = 6435 := iter_step h7 (g_eq (s := 65) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1020 = 2800 := iter_step h8 (g_eq (s := 80) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1020 = 4992 := iter_step h9 (g_eq (s := 52) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1020 = 6440 := iter_step h10 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1020 = 3200 := iter_step h11 (g_eq (s := 80) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1020 = 3584 := iter_step h12 (g_eq (s := 56) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1020 = 6077 := iter_step h13 (g_eq (s := 59) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1020 = 11396 := iter_step h14 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1020 = 16960 := iter_step h15 (g_eq (s := 106) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1020 = 7800 := iter_step h16 (g_eq (s := 130) (by norm_num) (by norm_num) (by norm_num))
  have h18 : g^[18] 1020 = 4928 := iter_step h17 (g_eq (s := 88) (by norm_num) (by norm_num) (by norm_num))
  have h19 : g^[19] 1020 = 1960 := iter_step h18 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h20 : g^[20] 1020 = 1056 := iter_step h19 (g_eq (s := 44) (by norm_num) (by norm_num) (by norm_num))
  have h21 : g^[21] 1020 = 1024 := iter_step h20 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h22 : g^[22] 1020 = 0 := iter_step h21 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨22, by norm_num, by rw [h22]; norm_num⟩
private theorem case_1021 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1021 < 1021) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1021 ≤ B) := by
  left
  have h0 : g^[0] 1021 = 1021 := rfl
  have h1 : g^[1] 1021 = 1860 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1021 = 473 := iter_step h1 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1022 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1022 < 1022) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1022 ≤ B) := by
  left
  have h0 : g^[0] 1022 = 1022 := rfl
  have h1 : g^[1] 1022 = 1891 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1022 = 1806 := iter_step h1 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1022 = 1764 := iter_step h2 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1022 = 0 := iter_step h3 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨4, by norm_num, by rw [h4]; norm_num⟩
private theorem case_1023 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1023 < 1023) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1023 ≤ B) := by
  left
  have h0 : g^[0] 1023 = 1023 := rfl
  have h1 : g^[1] 1023 = 1922 := iter_step h0 (g_eq (s := 31) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1023 = 3139 := iter_step h1 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1023 = 168 := iter_step h2 (g_eq (s := 56) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨3, by norm_num, by rw [h3]; norm_num⟩
private theorem case_1058 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1058 < 1058) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1058 ≤ B) := by
  left
  have h0 : g^[0] 1058 = 1058 := rfl
  have h1 : g^[1] 1058 = 1088 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1058 = 2048 := iter_step h1 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1058 = 1035 := iter_step h2 (g_eq (s := 45) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨3, by norm_num, by rw [h3]; norm_num⟩
private theorem case_1059 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1059 < 1059) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1059 ≤ B) := by
  left
  have h0 : g^[0] 1059 = 1059 := rfl
  have h1 : g^[1] 1059 = 1120 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1059 = 1023 := iter_step h1 (g_eq (s := 33) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1060 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1060 < 1060) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1060 ≤ B) := by
  left
  have h0 : g^[0] 1060 = 1060 := rfl
  have h1 : g^[1] 1060 = 1152 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1060 = 2079 := iter_step h1 (g_eq (s := 33) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1060 = 2430 := iter_step h2 (g_eq (s := 45) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1060 = 1421 := iter_step h3 (g_eq (s := 49) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1060 = 1924 := iter_step h4 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1060 = 3225 := iter_step h5 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1060 = 4984 := iter_step h6 (g_eq (s := 56) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1060 = 5880 := iter_step h7 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1060 = 7904 := iter_step h8 (g_eq (s := 76) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1060 = 14080 := iter_step h9 (g_eq (s := 88) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1060 = 18408 := iter_step h10 (g_eq (s := 118) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1060 = 24705 := iter_step h11 (g_eq (s := 135) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1060 = 8792 := iter_step h12 (g_eq (s := 157) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1060 = 13299 := iter_step h13 (g_eq (s := 93) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1060 = 8510 := iter_step h14 (g_eq (s := 115) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1060 = 4232 := iter_step h15 (g_eq (s := 92) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1060 = 455 := iter_step h16 (g_eq (s := 65) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨17, by norm_num, by rw [h17]; norm_num⟩
private theorem case_1061 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1061 < 1061) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1061 ≤ B) := by
  left
  have h0 : g^[0] 1061 = 1061 := rfl
  have h1 : g^[1] 1061 = 1184 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1061 = 952 := iter_step h1 (g_eq (s := 34) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1062 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1062 < 1062) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1062 ≤ B) := by
  left
  have h0 : g^[0] 1062 = 1062 := rfl
  have h1 : g^[1] 1062 = 1216 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1062 = 2040 := iter_step h1 (g_eq (s := 34) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1062 = 675 := iter_step h2 (g_eq (s := 45) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨3, by norm_num, by rw [h3]; norm_num⟩
private theorem case_1063 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1063 < 1063) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1063 ≤ B) := by
  left
  have h0 : g^[0] 1063 = 1063 := rfl
  have h1 : g^[1] 1063 = 1248 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1063 = 805 := iter_step h1 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1064 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1064 < 1064) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1064 ≤ B) := by
  left
  have h0 : g^[0] 1064 = 1064 := rfl
  have h1 : g^[1] 1064 = 1280 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1064 = 1925 := iter_step h1 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1064 = 3268 := iter_step h2 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1064 = 1083 := iter_step h3 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1064 = 1888 := iter_step h4 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1064 = 1677 := iter_step h5 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1064 = 3080 := iter_step h6 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1064 = 3025 := iter_step h7 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1064 = 0 := iter_step h8 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨9, by norm_num, by rw [h9]; norm_num⟩
private theorem case_1065 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1065 < 1065) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1065 ≤ B) := by
  left
  have h0 : g^[0] 1065 = 1065 := rfl
  have h1 : g^[1] 1065 = 1312 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1065 = 576 := iter_step h1 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1066 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1066 < 1066) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1066 ≤ B) := by
  right
  have h0 : g^[0] 1066 = 1066 := rfl
  have h1 : g^[1] 1066 = 1344 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1066 = 1728 := iter_step h1 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1066 = 1927 := iter_step h2 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1066 = 3354 := iter_step h3 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1066 = 5985 := iter_step h4 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1066 = 4312 := iter_step h5 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1066 = 5655 := iter_step h6 (g_eq (s := 65) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1066 = 2250 := iter_step h7 (g_eq (s := 75) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1066 = 1927 := iter_step h8 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  refine bounded_of_periodic (pre := 3) (per := 6) (B := 5985) (by norm_num) (h9.trans h3.symm) (fun i hi => ?_)
  interval_cases i
  · rw [h0]; try norm_num
  · rw [h1]; try norm_num
  · rw [h2]; try norm_num
  · rw [h3]; try norm_num
  · rw [h4]; try norm_num
  · rw [h5]; try norm_num
  · rw [h6]; try norm_num
  · rw [h7]; try norm_num
  · rw [h8]; try norm_num
private theorem case_1067 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1067 < 1067) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1067 ≤ B) := by
  left
  have h0 : g^[0] 1067 = 1067 := rfl
  have h1 : g^[1] 1067 = 1376 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1067 = 259 := iter_step h1 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1068 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1068 < 1068) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1068 ≤ B) := by
  left
  have h0 : g^[0] 1068 = 1068 := rfl
  have h1 : g^[1] 1068 = 1408 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1068 = 1443 := iter_step h1 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1068 = 2738 := iter_step h2 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1068 = 1768 := iter_step h3 (g_eq (s := 52) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1068 = 168 := iter_step h4 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨5, by norm_num, by rw [h5]; norm_num⟩
private theorem case_1069 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1069 < 1069) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1069 ≤ B) := by
  left
  have h0 : g^[0] 1069 = 1069 := rfl
  have h1 : g^[1] 1069 = 1440 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1069 = 2627 := iter_step h1 (g_eq (s := 37) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1069 = 1326 := iter_step h2 (g_eq (s := 51) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1069 = 1080 := iter_step h3 (g_eq (s := 36) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1069 = 1792 := iter_step h4 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1069 = 1176 := iter_step h5 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1069 = 680 := iter_step h6 (g_eq (s := 34) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨7, by norm_num, by rw [h7]; norm_num⟩
private theorem case_1070 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1070 < 1070) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1070 ≤ B) := by
  left
  have h0 : g^[0] 1070 = 1070 := rfl
  have h1 : g^[1] 1070 = 1472 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1070 = 1064 := iter_step h1 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1071 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1071 < 1071) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1071 ≤ B) := by
  left
  have h0 : g^[0] 1071 = 1071 := rfl
  have h1 : g^[1] 1071 = 1504 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1071 = 2280 := iter_step h1 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1071 = 3337 := iter_step h2 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1071 = 5016 := iter_step h3 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1071 = 8120 := iter_step h4 (g_eq (s := 70) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1071 = 1800 := iter_step h5 (g_eq (s := 90) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1071 = 1512 := iter_step h6 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1071 = 2584 := iter_step h7 (g_eq (s := 38) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1071 = 4200 := iter_step h8 (g_eq (s := 50) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1071 = 6656 := iter_step h9 (g_eq (s := 64) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1071 = 7695 := iter_step h10 (g_eq (s := 81) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1071 = 10962 := iter_step h11 (g_eq (s := 87) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1071 = 15184 := iter_step h12 (g_eq (s := 104) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1071 = 6765 := iter_step h13 (g_eq (s := 123) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1071 = 3362 := iter_step h14 (g_eq (s := 82) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1071 = 6441 := iter_step h15 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1071 = 3280 := iter_step h16 (g_eq (s := 80) (by norm_num) (by norm_num) (by norm_num))
  have h18 : g^[18] 1071 = 1767 := iter_step h17 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h19 : g^[19] 1071 = 126 := iter_step h18 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨19, by norm_num, by rw [h19]; norm_num⟩
private theorem case_1072 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1072 < 1072) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1072 ≤ B) := by
  left
  have h0 : g^[0] 1072 = 1072 := rfl
  have h1 : g^[1] 1072 = 1536 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1072 = 585 := iter_step h1 (g_eq (s := 39) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1073 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1073 < 1073) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1073 ≤ B) := by
  left
  have h0 : g^[0] 1073 = 1073 := rfl
  have h1 : g^[1] 1073 = 1568 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1073 = 1833 := iter_step h1 (g_eq (s := 39) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1073 = 2898 := iter_step h2 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1073 = 4717 := iter_step h3 (g_eq (s := 53) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1073 = 6324 := iter_step h4 (g_eq (s := 68) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1073 = 6557 := iter_step h5 (g_eq (s := 79) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1073 = 12560 := iter_step h6 (g_eq (s := 80) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1073 = 1792 := iter_step h7 (g_eq (s := 112) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1073 = 1176 := iter_step h8 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1073 = 680 := iter_step h9 (g_eq (s := 34) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨10, by norm_num, by rw [h10]; norm_num⟩
private theorem case_1074 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1074 < 1074) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1074 ≤ B) := by
  left
  have h0 : g^[0] 1074 = 1074 := rfl
  have h1 : g^[1] 1074 = 1600 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1074 = 0 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1075 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1075 < 1075) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1075 ≤ B) := by
  left
  have h0 : g^[0] 1075 = 1075 := rfl
  have h1 : g^[1] 1075 = 1632 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1075 = 1280 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1075 = 1925 := iter_step h2 (g_eq (s := 35) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1075 = 3268 := iter_step h3 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1075 = 1083 := iter_step h4 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1075 = 1888 := iter_step h5 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1075 = 1677 := iter_step h6 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1075 = 3080 := iter_step h7 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1075 = 3025 := iter_step h8 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1075 = 0 := iter_step h9 (g_eq (s := 55) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨10, by norm_num, by rw [h10]; norm_num⟩
private theorem case_1076 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1076 < 1076) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1076 ≤ B) := by
  left
  have h0 : g^[0] 1076 = 1076 := rfl
  have h1 : g^[1] 1076 = 1664 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1076 = 2560 := iter_step h1 (g_eq (s := 40) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1076 = 3000 := iter_step h2 (g_eq (s := 50) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1076 = 4536 := iter_step h3 (g_eq (s := 54) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1076 = 3149 := iter_step h4 (g_eq (s := 67) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1076 = 728 := iter_step h5 (g_eq (s := 56) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨6, by norm_num, by rw [h6]; norm_num⟩
private theorem case_1077 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1077 < 1077) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1077 ≤ B) := by
  left
  have h0 : g^[0] 1077 = 1077 := rfl
  have h1 : g^[1] 1077 = 1696 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1077 = 615 := iter_step h1 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨2, by norm_num, by rw [h2]; norm_num⟩
private theorem case_1078 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1078 < 1078) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1078 ≤ B) := by
  right
  have h0 : g^[0] 1078 = 1078 := rfl
  have h1 : g^[1] 1078 = 1728 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1078 = 1927 := iter_step h1 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1078 = 3354 := iter_step h2 (g_eq (s := 43) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1078 = 5985 := iter_step h3 (g_eq (s := 57) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1078 = 4312 := iter_step h4 (g_eq (s := 77) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1078 = 5655 := iter_step h5 (g_eq (s := 65) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1078 = 2250 := iter_step h6 (g_eq (s := 75) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1078 = 1927 := iter_step h7 (g_eq (s := 47) (by norm_num) (by norm_num) (by norm_num))
  refine bounded_of_periodic (pre := 2) (per := 6) (B := 5985) (by norm_num) (h8.trans h2.symm) (fun i hi => ?_)
  interval_cases i
  · rw [h0]; try norm_num
  · rw [h1]; try norm_num
  · rw [h2]; try norm_num
  · rw [h3]; try norm_num
  · rw [h4]; try norm_num
  · rw [h5]; try norm_num
  · rw [h6]; try norm_num
  · rw [h7]; try norm_num
private theorem case_1079 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1079 < 1079) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1079 ≤ B) := by
  left
  have h0 : g^[0] 1079 = 1079 := rfl
  have h1 : g^[1] 1079 = 1760 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1079 = 3239 := iter_step h1 (g_eq (s := 41) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1079 = 5768 := iter_step h2 (g_eq (s := 56) (by norm_num) (by norm_num) (by norm_num))
  have h4 : g^[4] 1079 = 10725 := iter_step h3 (g_eq (s := 75) (by norm_num) (by norm_num) (by norm_num))
  have h5 : g^[5] 1079 = 11948 := iter_step h4 (g_eq (s := 103) (by norm_num) (by norm_num) (by norm_num))
  have h6 : g^[6] 1079 = 7303 := iter_step h5 (g_eq (s := 109) (by norm_num) (by norm_num) (by norm_num))
  have h7 : g^[7] 1079 = 6630 := iter_step h6 (g_eq (s := 85) (by norm_num) (by norm_num) (by norm_num))
  have h8 : g^[8] 1079 = 5589 := iter_step h7 (g_eq (s := 81) (by norm_num) (by norm_num) (by norm_num))
  have h9 : g^[9] 1079 = 8362 := iter_step h8 (g_eq (s := 74) (by norm_num) (by norm_num) (by norm_num))
  have h10 : g^[10] 1079 = 7371 := iter_step h9 (g_eq (s := 91) (by norm_num) (by norm_num) (by norm_num))
  have h11 : g^[11] 1079 = 12410 := iter_step h10 (g_eq (s := 85) (by norm_num) (by norm_num) (by norm_num))
  have h12 : g^[12] 1079 = 9879 := iter_step h11 (g_eq (s := 111) (by norm_num) (by norm_num) (by norm_num))
  have h13 : g^[13] 1079 = 7722 := iter_step h12 (g_eq (s := 99) (by norm_num) (by norm_num) (by norm_num))
  have h14 : g^[14] 1079 = 13311 := iter_step h13 (g_eq (s := 87) (by norm_num) (by norm_num) (by norm_num))
  have h15 : g^[15] 1079 = 9890 := iter_step h14 (g_eq (s := 115) (by norm_num) (by norm_num) (by norm_num))
  have h16 : g^[16] 1079 = 8811 := iter_step h15 (g_eq (s := 99) (by norm_num) (by norm_num) (by norm_num))
  have h17 : g^[17] 1079 = 15066 := iter_step h16 (g_eq (s := 93) (by norm_num) (by norm_num) (by norm_num))
  have h18 : g^[18] 1079 = 22204 := iter_step h17 (g_eq (s := 122) (by norm_num) (by norm_num) (by norm_num))
  have h19 : g^[19] 1079 = 447 := iter_step h18 (g_eq (s := 149) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨19, by norm_num, by rw [h19]; norm_num⟩
private theorem case_1080 : (∃ k : ℕ, 1 ≤ k ∧ g^[k] 1080 < 1080) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] 1080 ≤ B) := by
  left
  have h0 : g^[0] 1080 = 1080 := rfl
  have h1 : g^[1] 1080 = 1792 := iter_step h0 (g_eq (s := 32) (by norm_num) (by norm_num) (by norm_num))
  have h2 : g^[2] 1080 = 1176 := iter_step h1 (g_eq (s := 42) (by norm_num) (by norm_num) (by norm_num))
  have h3 : g^[3] 1080 = 680 := iter_step h2 (g_eq (s := 34) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨3, by norm_num, by rw [h3]; norm_num⟩
private theorem block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020)
    (hc : Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2) :
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B) := by
  interval_cases n
  · exact case_1001
  · exact case_1002
  · exact case_1003
  · exact case_1004
  · exact case_1005
  · exact case_1006
  · exact case_1007
  · exact case_1008
  · exact case_1009
  · exact case_1010
  · exact case_1011
  · exact case_1012
  · exact case_1013
  · exact case_1014
  · exact case_1015
  · exact case_1016
  · exact case_1017
  · exact case_1018
  · exact case_1019
  · exact case_1020

private theorem block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040)
    (hc : Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2) :
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B) := by
  interval_cases n
  · exact case_1021
  · exact case_1022
  · exact case_1023
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega

private theorem block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060)
    (hc : Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2) :
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B) := by
  interval_cases n
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · rw [sqrt_eq (s := 32) (by norm_num) (by norm_num)] at hc; omega
  · exact case_1058
  · exact case_1059
  · exact case_1060

private theorem block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080)
    (hc : Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2) :
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B) := by
  interval_cases n
  · exact case_1061
  · exact case_1062
  · exact case_1063
  · exact case_1064
  · exact case_1065
  · exact case_1066
  · exact case_1067
  · exact case_1068
  · exact case_1069
  · exact case_1070
  · exact case_1071
  · exact case_1072
  · exact case_1073
  · exact case_1074
  · exact case_1075
  · exact case_1076
  · exact case_1077
  · exact case_1078
  · exact case_1079
  · exact case_1080

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1080 → Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2 →
  (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B)

def H2 : Prop := ∀ n : ℕ, 1080 < n → Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2 →
  (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B)

theorem H1_holds : H1 := by
  intro n hlo hhi hc
  have h1 : 1001 ≤ n := by omega
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_1001_1020 n h1 (Nat.lt_succ_iff.mp h1021) hc
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041) hc
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061) hc
  exact block_1061_1080 n h1061 hhi hc

theorem main : H1 → H2 → OMA.R_oeis_a219303_R2.H2 := by
  intro h1 h2 n hlo hc
  rcases Nat.lt_or_ge 1080 n with h | h
  · exact h2 n h hc
  · exact h1 n hlo h hc

end OMA.R_oeis_a219303_R2_H2_R1
