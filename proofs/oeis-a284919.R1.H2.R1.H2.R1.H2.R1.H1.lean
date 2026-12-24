import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1_H1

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


private def ws1 : List ℕ := [11, 7, 13, 5, 281, 11, 23, 17, 7, 29, 5, 7, 7, 5, 109, 11, 13, 23, 53, 5, 11, 53, 7, 37, 5, 11, 37, 13, 7, 109, 5, 7, 31, 23, 19, 31, 67, 37, 5, 11, 19, 13, 7, 13, 19, 139, 13, 19, 17, 11, 11, 5, 29, 13, 19, 29, 5, 71, 37, 71, 29, 23, 13, 47, 41, 89, 7, 11, 5, 11, 11, 13, 7, 13, 31, 179, 17, 11, 83, 61, 41, 7, 53, 23, 31, 31, 37, 29, 7, 11, 5, 5, 17, 7, 19, 41, 7, 13, 5, 41, 71, 23, 17, 37, 11, 61, 43, 13, 37, 59, 31, 73, 17, 7, 5, 61, 17, 11, 53, 79, 29, 13, 19, 17, 5, 11, 5, 7, 13, 5, 59, 7, 11, 5, 11, 5, 13, 7, 67, 5, 5, 7, 7, 23, 29, 11, 17, 17, 7, 29]
private def ws2 : List ℕ := [19, 7, 19, 5, 31, 11, 5, 19, 7, 61, 29, 17, 11, 23, 61, 29, 5, 13, 7, 31, 5, 43, 13, 37, 29, 5, 13, 7, 43, 29, 5, 13, 7, 13, 29, 41, 13, 11, 17, 5, 11, 5, 13, 7, 61, 19, 47, 29, 23, 29, 11, 17, 23, 7, 71, 5, 7, 7, 23, 19, 11, 113, 23, 37, 11, 11, 17, 31, 7, 19, 41, 53, 17, 17, 11, 29, 5, 13, 7, 59, 19, 37, 31, 43, 29, 29, 17, 41, 5, 59, 41, 5, 11, 5, 11, 5, 43, 29, 5, 11, 5, 13, 7, 43, 61, 19, 43, 37, 37, 5, 11, 5, 13, 7, 79, 5, 17, 17, 23, 29, 59, 47, 13, 7, 59, 19, 13, 17, 5, 5, 61, 17, 13, 127, 31, 5, 13, 7, 13, 5, 5, 43, 17, 13, 19, 101, 7, 37, 17, 11]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  isPrimeBool w && decide (w < 6 * n) && isPrimeBool (6 * n - w) && isPrimeBool (6 * n + w)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 463 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 613 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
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

end OMA.P_R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 612
  · let i := n - 463
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 463 i hi ws1_ok
    have hneq : 463 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, isPrimeBool_sound _ hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 613
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 613 i hi ws2_ok
    have hneq : 613 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, isPrimeBool_sound _ hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
