import OMAReductions.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) k

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivFrom n 3 (n / 2)

private lemma noDivFrom_sound (n : ℕ) : ∀ (k d : ℕ), noDivFrom n d k = true → ∀ m : ℕ, d ≤ m → m < d + 2 * k → m % 2 = d % 2 → m * m ≤ n → ¬ m ∣ n
  | 0, _, _, _, h1, h2, _, _ => by omega
  | k + 1, d, h, m, h1, h2, hpar, hsq => by
    simp only [noDivFrom] at h
    split at h
    · rename_i hgt
      have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · split at h
      · exact absurd h (by decide)
      · rename_i hnd
        by_cases hm : m = d
        · subst hm
          intro hd
          have : n % m = 0 := Nat.mod_eq_zero_of_dvd hd
          simp [this] at hnd
        · exact noDivFrom_sound n k (d + 2) h m (by omega) (by omega) (by omega) hsq

private lemma noDivFrom_complete (n : ℕ) (hn : n.Prime) : ∀ (k d : ℕ), 2 ≤ d → noDivFrom n d k = true := by
  intro k
  induction k with
  | zero => intro d _; rfl
  | succ k ih =>
    intro d hd
    simp only [noDivFrom]
    split
    · rfl
    · rename_i hle
      split
      · rename_i hdvd
        simp only [beq_iff_eq] at hdvd
        have h1 : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        rcases hn.eq_one_or_self_of_dvd d h1 with rfl | rfl
        · omega
        · nlinarith
      · exact ih (d + 2) (by omega)

private lemma isPrimeBool_complete (n : ℕ) (hn : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  have hge := hn.two_le
  split
  · omega
  · split
    · rfl
    · rename_i hne2
      simp only [beq_iff_eq] at hne2
      split
      · rename_i hev
        simp only [beq_iff_eq] at hev
        have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
        rcases hn.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
      · exact noDivFrom_complete n hn (n / 2) 3 (by omega)

private lemma isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  split at h
  · exact absurd h (by decide)
  · rename_i hge
    split at h
    · rename_i h2; simp only [beq_iff_eq] at h2; subst h2; decide
    · rename_i hne2
      simp only [beq_iff_eq] at hne2
      split at h
      · exact absurd h (by decide)
      · rename_i hodd
        simp only [beq_iff_eq] at hodd
        rw [Nat.prime_def_minFac]
        refine ⟨by omega, ?_⟩
        by_contra hne
        have hpos : 0 < n := by omega
        have hlt : n.minFac < n := by
          have := Nat.minFac_le hpos
          omega
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have h2 : 2 ≤ n.minFac := hp.two_le
        have hodd_m : n.minFac % 2 = 1 := by
          by_contra he
          have h2m : 2 ∣ n.minFac := by omega
          have h2n : 2 ∣ n := dvd_trans h2m (Nat.minFac_dvd n)
          exact hodd (Nat.mod_eq_zero_of_dvd h2n)
        have hnp : ¬ n.Prime := fun hpr => hne (Nat.prime_def_minFac.mp hpr).2
        have hsq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self hpos hnp
        have hge3 : 3 ≤ n.minFac := by omega
        have hlt_b : n.minFac < 3 + 2 * (n / 2) := by omega
        have hpar : n.minFac % 2 = 3 % 2 := by omega
        have hnot := noDivFrom_sound n (n / 2) 3 h n.minFac hge3 hlt_b hpar hsq
        exact hnot (Nat.minFac_dvd n)



private def ws1 : List (ℕ × ℕ) := [(883, 31), (863, 73), (887, 31), (787, 233), (881, 47), (883, 41), (823, 167), (887, 37), (881, 53), (883, 53), (773, 271), (887, 47), (907, 7), (887, 53), (911, 5), (739, 353), (881, 67), (907, 17), (787, 263), (911, 13), (823, 191), (823, 193), (827, 191), (919, 5), (883, 83), (839, 173), (907, 37), (919, 13), (911, 31), (919, 17), (853, 151), (911, 37), (929, 5), (631, 601), (929, 7), (919, 31), (883, 103), (929, 13), (911, 53), (859, 157), (929, 23), (937, 5), (919, 47), (941, 5), (937, 11), (859, 173), (941, 7), (929, 37), (907, 83), (947, 5), (919, 61), (853, 193), (929, 47), (941, 23), (919, 67), (929, 53), (947, 17), (919, 73), (947, 23), (953, 11), (883, 151), (953, 13), (929, 67), (937, 53), (953, 23), (941, 47), (883, 167), (887, 157), (947, 41), (919, 97), (929, 83), (967, 5), (937, 67), (971, 5), (967, 11), (859, 233), (971, 7), (947, 61), (967, 23), (977, 5), (971, 17), (751, 457), (947, 67), (977, 11), (919, 131), (953, 61), (983, 5), (967, 37), (947, 83), (983, 11), (859, 263), (971, 37), (977, 31), (991, 5), (977, 31), (983, 23), (823, 347), (977, 37), (977, 41), (991, 13), (983, 31), (991, 17), (997, 7), (977, 53), (997, 11), (919, 173), (983, 47), (997, 17), (997, 23), (971, 73), (991, 37), (991, 37), (977, 67), (1009, 5), (1009, 7), (1013, 5), (1013, 5), (997, 37), (977, 83), (1009, 17), (1009, 23), (1013, 13), (1013, 17), (997, 53), (1019, 7), (1021, 5), (1021, 7), (947, 157), (1019, 17), (1021, 13), (1013, 31), (1013, 37), (997, 67), (761, 541), (1031, 5), (1033, 5), (1013, 47), (1013, 47), (907, 263), (1031, 13), (1033, 11), (1033, 13), (977, 131), (1039, 5), (1039, 7), (929, 233), (1033, 23), (1009, 73), (911, 271), (1039, 17)]
private def ws2 : List (ℕ × ℕ) := [(1039, 23), (1013, 73), (1019, 67), (1021, 61), (1049, 7), (1051, 5), (1051, 7), (1019, 73), (1049, 17), (1051, 13), (1019, 83), (1033, 53), (1039, 47), (1031, 61), (1061, 5), (1063, 5), (1031, 67), (1049, 37), (1051, 31), (1049, 37), (1051, 37), (1051, 37), (1049, 47), (1061, 23), (1063, 23), (1049, 53), (1063, 23), (1069, 13), (1061, 31), (1069, 17), (1069, 23), (1061, 37), (1069, 23), (1051, 61), (1061, 47), (1069, 31), (1051, 67), (947, 277), (1069, 37), (1087, 5), (953, 271), (1087, 5), (1069, 47), (1091, 5), (1087, 11), (1069, 53), (1091, 7), (1093, 5), (967, 263), (1097, 5), (1093, 11), (1051, 97), (1097, 7), (1091, 23), (1093, 23), (1103, 5), (1097, 17), (1087, 37), (1031, 151), (1103, 11), (1093, 31), (1061, 97), (1109, 5), (997, 233), (1049, 131), (1109, 11), (1063, 103), (1019, 193), (1109, 17), (1117, 5), (983, 271), (1093, 53), (1117, 7), (1097, 53), (1097, 53), (1123, 5), (1103, 47), (1103, 47), (1087, 83), (1109, 37), (1109, 41), (1093, 73), (1049, 167), (1117, 31), (1117, 31), (1109, 53), (1123, 23), (1039, 193), (1097, 83), (1129, 17), (1129, 23), (1103, 73), (1123, 37), (1117, 53), (1109, 67), (1129, 31), (1123, 47), (1109, 73), (1117, 61), (1129, 37), (1109, 83), (1123, 53), (1069, 167), (881, 541), (1129, 47), (883, 541), (1151, 7), (1153, 5), (1117, 83), (1061, 193), (1151, 17), (1153, 13), (1109, 103), (1097, 131), (1129, 67), (1049, 233), (1163, 5), (1087, 157), (1151, 31), (1153, 31), (1129, 83), (1163, 13), (1153, 37), (877, 593), (1163, 23), (1171, 5), (1153, 47), (1097, 157), (1171, 11), (1129, 97), (1103, 151), (1171, 17), (1129, 103), (1181, 5), (1153, 61), (1069, 233), (1181, 7), (1163, 47), (1051, 271), (1187, 5), (1181, 17), (1171, 37), (1109, 167), (1187, 11), (1153, 83), (1163, 61), (1193, 5), (1117, 157), (1181, 31), (1187, 23)]

private def checkRow (n : ℕ) (w : (ℕ × ℕ)) : Bool :=
  decide (w.1 < n) && decide (w.2 < 2 * n - 2 * w.1) && decide (2 * n - 2 * w.1 < w.2 + 6) && isPrimeBool w.1 && isPrimeBool (2 * n - w.1) && isPrimeBool w.2 && isPrimeBool (w.2 + 6)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 901 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1051 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

end OMA.P_R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 1050
  · let i := n - 901
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 901 i hi ws1_ok
    have hneq : 901 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w.1, 2 * n - w.1, w.2, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, by omega, by omega, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2, by omega, by omega⟩
  · let i := n - 1051
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1051 i hi ws2_ok
    have hneq : 1051 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w.1, 2 * n - w.1, w.2, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, by omega, by omega, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2, by omega, by omega⟩
