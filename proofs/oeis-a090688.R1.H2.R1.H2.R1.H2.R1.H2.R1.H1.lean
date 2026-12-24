import OMAReductions.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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



private def ws1 : List ℕ := [2, 2, 6, 4, 2, 18, 2, 4, 24, 1, 20, 9, 2, 1, 48, 7, 22, 3, 6, 1, 30, 1, 2, 0, 2, 7, 30, 2, 14, 18, 8, 1, 48, 1, 2, 3, 10, 3, 24, 1, 18, 3, 6, 4, 6, 3, 6, 3, 14, 1, 12, 1, 2, 21, 2, 5, 18, 2, 4, 3, 2, 1, 12, 1, 2, 15, 10, 2, 24, 1, 2, 21, 4, 4, 6, 8, 4, 9, 26, 3, 12, 2, 4, 6, 2, 17, 42, 1, 0, 6, 2, 1, 24, 1, 4, 12, 4, 1, 6, 4, 20, 6, 34, 1, 6, 2, 12, 6, 10, 1, 60, 2, 2, 21, 4, 2, 36, 1, 4, 3, 2, 8, 6, 1, 6, 3, 2, 3, 36, 1, 2, 6, 4, 4, 18, 3, 2, 9, 4, 3, 30, 2, 4, 6, 22, 2, 18, 2, 24, 6]
private def ws2 : List ℕ := [2, 1, 6, 1, 6, 0, 6, 5, 36, 2, 2, 3, 2, 1, 12, 2, 4, 21, 6, 2, 48, 1, 2, 9, 6, 2, 18, 3, 6, 12, 2, 1, 12, 5, 4, 57, 8, 1, 60, 2, 10, 15, 4, 1, 6, 2, 2, 3, 4, 2, 30, 1, 8, 9, 18, 3, 6, 2, 10, 3, 18, 4, 36, 1, 12, 12, 4, 1, 66, 3, 10, 6, 6, 1, 0, 2, 6, 6, 14, 1, 72, 1, 2, 81, 4, 2, 6, 1, 24, 3, 8, 2, 36, 11, 4, 3, 2, 6, 6, 1, 2, 9, 2, 4, 6, 2, 8, 3, 4, 1, 18, 7, 2, 6, 2, 3, 18, 3, 14, 15, 8, 2, 6, 5, 2, 3, 2, 1, 36, 1, 10, 9, 6, 1, 42, 10, 2, 9, 54, 1, 12, 1, 2, 24, 2, 0, 6, 1, 36, 3]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  decide (Nat.sqrt n * Nat.sqrt n = n) || (decide (1 ≤ w) && isPrimeBool (n * w ^ 2 - 1))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 1001 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1151 ws2 = true := by decide +kernel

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

end OMA.P_R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _ hnsq
  by_cases hmid : n ≤ 1150
  · let i := n - 1001
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 1001 i hi ws1_ok
    have hneq : 1001 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with hsq | ⟨h1, hp⟩
    · exact absurd ⟨by omega, ⟨Nat.sqrt n, hsq.symm⟩⟩ hnsq
    · exact ⟨w, h1, isPrimeBool_sound _ hp⟩
  · let i := n - 1151
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1151 i hi ws2_ok
    have hneq : 1151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with hsq | ⟨h1, hp⟩
    · exact absurd ⟨by omega, ⟨Nat.sqrt n, hsq.symm⟩⟩ hnsq
    · exact ⟨w, h1, isPrimeBool_sound _ hp⟩
