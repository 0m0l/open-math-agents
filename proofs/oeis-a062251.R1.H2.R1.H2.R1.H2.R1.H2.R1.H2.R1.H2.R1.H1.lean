import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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



private def ws1 : List ℕ := [7, 5, 3, 2, 3, 13, 5, 2, 5, 5, 23, 3, 5, 5, 3, 2, 3, 2, 5, 3, 7, 5, 3, 7, 7, 2, 5, 2, 5, 2, 7, 3, 5, 2, 11, 3, 5, 3, 17, 2, 3, 5, 5, 2, 3, 13, 5, 2, 7, 5, 13, 5, 3, 11, 17, 2, 19, 17, 5, 2, 11, 3, 23, 2, 3, 7, 11, 17, 17, 2, 17, 3, 5, 29, 3, 2, 23, 2, 5, 11, 3, 5, 5, 2, 7, 3, 5, 13, 41, 2, 7, 3, 3, 5, 11, 2, 5, 2, 5, 2, 17, 23, 37, 5, 5, 2, 3, 3, 31, 2, 3, 11, 3, 5, 7, 2, 3, 2, 11, 2, 7, 3, 13, 7, 11, 19, 5, 5, 11, 2, 3, 3, 23, 2, 3, 11, 3, 2, 5, 11, 7, 11, 3, 2, 5, 17, 5, 13, 5, 3]
private def ws2 : List ℕ := [7, 5, 3, 5, 3, 23, 11, 2, 5, 2, 53, 3, 5, 5, 3, 7, 5, 19, 7, 2, 11, 11, 5, 5, 5, 2, 13, 5, 29, 5, 11, 5, 3, 5, 3, 2, 13, 3, 5, 5, 3, 11, 43, 2, 3, 7, 29, 2, 19, 2, 3, 29, 29, 2, 5, 11, 11, 7, 5, 11, 7, 3, 7, 2, 3, 2, 5, 17, 31, 7, 3, 5, 19, 5, 5, 11, 5, 3, 11, 2, 7, 13, 17, 7, 7, 3, 13, 2, 5, 2, 7, 3, 3, 11, 5, 2, 5, 17, 7, 2, 3, 11, 5, 2, 7, 7, 3, 13, 37, 2, 3, 5, 17, 5, 11, 2, 3, 2, 5, 11, 7, 3, 5, 5, 5, 3, 11, 3, 17, 2, 3, 5, 5, 2, 7, 2, 11, 5, 11, 3, 3, 5, 3, 2, 7, 3, 5, 7, 5, 3]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  isPrimeBool w && isPrimeBool (n * (w + 1) - 1) && decide (1 ≤ n * (w + 1))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 871 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1021 ws2 = true := by decide +kernel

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

end OMA.P_R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 1020
  · let i := n - 871
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 871 i hi ws1_ok
    have hneq : 871 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n * (w + 1) - 1, w, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.1.1, by omega⟩
  · let i := n - 1021
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1021 i hi ws2_ok
    have hneq : 1021 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n * (w + 1) - 1, w, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.1.1, by omega⟩
