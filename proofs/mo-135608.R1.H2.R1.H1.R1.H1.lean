import OMAReductions.R_mo_135608_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_R_mo_135608_R1_H2_R1_H1_R1_H1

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


private def ws1 : List ℕ := [9, 1, 2, 6, 1, 2, 1, 2, 5, 3, 4, 5, 1, 1, 2, 3, 3, 8, 1, 1, 2, 3, 3, 5, 4, 4, 8, 6, 5, 5, 12, 1, 2, 1, 1, 2, 3, 1, 2, 4, 3, 5, 9, 1, 2, 13, 3, 5, 1, 2, 14, 1, 1, 2, 1, 2, 11, 1, 2, 8, 3, 1, 2, 4, 1, 2, 1, 2, 11, 3, 4, 5, 1, 1, 2, 3, 1, 2, 1, 2, 8, 1, 2, 5, 3, 7, 5, 1, 2, 8, 3, 5, 8, 4, 1, 2, 6, 1, 2, 1, 2, 8, 1, 1, 2, 3, 1, 2, 1, 2, 14, 1, 2, 5, 3, 7, 5, 4, 1, 2, 7, 1, 2, 1, 1, 2, 3, 3, 5, 1, 2, 5, 3, 5, 5, 4, 6, 17, 6, 1, 2, 18, 1, 2, 1, 2, 8, 3, 4, 5]
private def ws2 : List ℕ := [4, 1, 2, 10, 3, 14, 1, 1, 2, 3, 3, 5, 1, 2, 14, 3, 5, 5, 4, 1, 2, 1, 1, 2, 3, 3, 11, 4, 4, 5, 9, 5, 5, 7, 6, 8, 1, 1, 2, 3, 3, 20, 4, 4, 11, 12, 5, 5, 1, 1, 2, 1, 1, 2, 1, 2, 11, 3, 1, 2, 4, 3, 5, 1, 2, 8, 1, 2, 5, 3, 7, 20, 1, 1, 2, 3, 1, 2, 4, 1, 2, 6, 1, 2, 1, 2, 5, 1, 2, 5, 3, 6, 5, 1, 2, 23, 1, 2, 14, 1, 2, 8, 3, 5, 8, 4, 5, 8, 6, 5, 8, 6, 8, 11, 1, 2, 20, 1, 1, 2, 3, 1, 2, 4, 1, 2, 13, 1, 2, 6, 3, 5, 1, 2, 5, 3, 1, 2, 4, 3, 14, 10, 1, 2, 10, 3, 5, 1, 1, 2]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  decide (0 < w) && decide ((2 * w - 1) ^ 2 ≤ 8 * n + 3) && decide ((8 * n + 3 - (2 * w - 1) ^ 2) % 2 = 0) && isPrimeBool ((8 * n + 3 - (2 * w - 1) ^ 2) / 2)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 201 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 351 ws2 = true := by decide +kernel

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

end OMA.P_R_mo_135608_R1_H2_R1_H1_R1_H1

open OMA.P_R_mo_135608_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_135608_R1_H2_R1_H1_R1.H1 := by
  intro n _ hn1 hn2
  by_cases hmid : n ≤ 350
  · let i := n - 201
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 201 i hi ws1_ok
    have hneq : 201 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, (8 * n + 3 - (2 * w - 1) ^ 2) / 2, hck.1.1.1, isPrimeBool_sound _ hck.2, by omega⟩
  · let i := n - 351
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 351 i hi ws2_ok
    have hneq : 351 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, (8 * n + 3 - (2 * w - 1) ^ 2) / 2, hck.1.1.1, isPrimeBool_sound _ hck.2, by omega⟩
