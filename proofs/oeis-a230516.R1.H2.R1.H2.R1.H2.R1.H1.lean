import OMAReductions.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1_H1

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



private def ws1 : List (ℕ × ℕ) := [(2, 5), (2, 6), (2, 206), (2, 8), (2, 138), (2, 209), (2, 141), (2, 141), (2, 164), (2, 378), (2, 15), (2, 89), (2, 131), (3, 131), (2, 218), (2, 20), (2, 21), (2, 500), (2, 153), (2, 24), (2, 155), (2, 155), (2, 141), (2, 101), (2, 215), (3, 215), (2, 395), (2, 218), (2, 378), (2, 2), (2, 3), (3, 3), (2, 2), (2, 3), (2, 153), (2, 5), (2, 6), (3, 6), (2, 8), (3, 8), (2, 231), (2, 176), (2, 15), (3, 15), (5, 176), (2, 15), (2, 720), (2, 20), (2, 21), (2, 54), (2, 20), (2, 2), (2, 3), (2, 131), (2, 5), (2, 6), (3, 6), (2, 8), (3, 8), (2, 215), (2, 138), (2, 66), (2, 218), (2, 141), (2, 15), (2, 38), (3, 38), (5, 15), (2, 38), (2, 2), (2, 3), (2, 41), (2, 5), (2, 6), (2, 209), (2, 8), (3, 8), (2, 50), (3, 50), (2, 378), (2, 50), (2, 54), (2, 15), (2, 218), (2, 54), (3, 54), (2, 59), (2, 20), (2, 21), (2, 59), (2, 41), (2, 24), (3, 24), (2, 2), (2, 3), (2, 644), (2, 5), (2, 6), (2, 176), (2, 8), (3, 8), (2, 236), (2, 236), (2, 54), (3, 54), (2, 38), (2, 15), (3, 15), (2, 41), (3, 41), (2, 188), (2, 20), (2, 21), (3, 21), (5, 20), (2, 24), (2, 89), (2, 50), (2, 309), (2, 89), (3, 89), (2, 54), (3, 54), (2, 314), (2, 798), (2, 203), (2, 59), (2, 246), (2, 101), (2, 38), (3, 38), (2, 101), (2, 41), (2, 66), (2, 290), (3, 290), (2, 141), (2, 215), (2, 89), (2, 378), (2, 218), (2, 50), (3, 50), (2, 668), (2, 728), (2, 54), (2, 644), (2, 351), (2, 153), (2, 455)]
private def ws2 : List (ℕ × ℕ) := [(2, 59), (2, 825), (2, 761), (2, 231), (2, 288), (2, 290), (2, 89), (2, 66), (2, 131), (2, 164), (2, 351), (2, 131), (2, 2), (2, 3), (3, 3), (2, 5), (2, 6), (3, 6), (2, 8), (2, 288), (2, 395), (2, 141), (3, 141), (5, 395), (2, 309), (2, 15), (3, 15), (2, 761), (3, 761), (2, 314), (2, 20), (2, 21), (2, 155), (2, 153), (2, 24), (2, 155), (3, 155), (2, 138), (2, 686), (2, 495), (2, 141), (2, 164), (2, 101), (3, 101), (2, 164), (2, 314), (2, 495), (3, 495), (2, 38), (3, 38), (6, 495), (2, 41), (2, 153), (2, 176), (2, 155), (2, 138), (2, 176), (3, 176), (2, 141), (3, 141), (2, 50), (3, 50), (2, 290), (2, 164), (2, 54), (2, 188), (2, 351), (2, 351), (2, 188), (2, 59), (2, 153), (3, 153), (2, 131), (2, 624), (2, 530), (2, 176), (2, 66), (3, 66), (2, 453), (2, 138), (2, 203), (2, 164), (2, 141), (2, 203), (3, 203), (5, 141), (2, 206), (2, 188), (3, 188), (2, 209), (3, 209), (2, 246), (2, 215), (2, 176), (2, 153), (2, 215), (2, 155), (3, 155), (2, 218), (2, 2), (2, 3), (2, 455), (2, 5), (2, 6), (2, 560), (2, 8), (2, 495), (3, 495), (2, 209), (2, 378), (2, 395), (2, 101), (2, 15), (2, 236), (2, 215), (2, 456), (2, 236), (2, 20), (2, 21), (3, 21), (2, 203), (2, 24), (3, 24), (2, 206), (2, 624), (2, 500), (2, 209), (3, 209), (2, 761), (2, 188), (2, 231), (2, 890), (2, 215), (2, 288), (3, 288), (2, 38), (2, 405), (3, 405), (2, 41), (3, 41), (6, 405), (2, 2), (2, 3), (2, 518), (2, 5), (2, 6), (2, 500), (2, 8), (2, 138), (2, 455)]

private def checkRow (n : ℕ) (w : (ℕ × ℕ)) : Bool :=
  decide (0 < w.1) && decide (w.1 ≤ w.2) && decide (w.2 ≤ n - w.1 - w.2) && decide (w.1 + w.2 ≤ n) && isPrimeBool (w.1 ^ 2 + w.1 - 1) && isPrimeBool (w.1 ^ 2 + w.1 + 1) && isPrimeBool (w.2 ^ 2 + w.2 - 1) && isPrimeBool (w.2 ^ 2 + w.2 + 1) && isPrimeBool ((n - w.1 - w.2) ^ 2 + (n - w.1 - w.2) - 1) && isPrimeBool ((n - w.1 - w.2) ^ 2 + (n - w.1 - w.2) + 1)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 1501 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1651 ws2 = true := by decide +kernel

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

end OMA.P_R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 1650
  · let i := n - 1501
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 1501 i hi ws1_ok
    have hneq : 1501 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w.1, w.2, n - w.1 - w.2, hck.1.1.1.1.1.1.1.1.1, hck.1.1.1.1.1.1.1.1.2, hck.1.1.1.1.1.1.1.2, by omega, ⟨isPrimeBool_sound _ hck.1.1.1.1.1.2, isPrimeBool_sound _ hck.1.1.1.1.2⟩, ⟨isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2⟩, ⟨isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩⟩
  · let i := n - 1651
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1651 i hi ws2_ok
    have hneq : 1651 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w.1, w.2, n - w.1 - w.2, hck.1.1.1.1.1.1.1.1.1, hck.1.1.1.1.1.1.1.1.2, hck.1.1.1.1.1.1.1.2, by omega, ⟨isPrimeBool_sound _ hck.1.1.1.1.1.2, isPrimeBool_sound _ hck.1.1.1.1.2⟩, ⟨isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2⟩, ⟨isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩⟩
