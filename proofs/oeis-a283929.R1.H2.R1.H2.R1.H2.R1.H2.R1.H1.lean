import OMAReductions.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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



private def ws1 : List (ℕ × ℕ × ℕ) := [(3, 2, 449), (3, 29, 31), (5, 2, 449), (3, 17, 53), (7, 2, 449), (5, 17, 53), (29, 2, 439), (3, 5, 181), (11, 2, 449), (5, 5, 181), (13, 2, 449), (7, 5, 181), (71, 2, 421), (13, 17, 53), (17, 2, 449), (3, 11, 83), (3, 2, 457), (5, 11, 83), (5, 2, 457), (3, 7, 131), (7, 2, 457), (5, 7, 131), (61, 2, 431), (3, 3, 307), (3, 2, 461), (3, 13, 71), (5, 2, 461), (5, 13, 71), (3, 2, 463), (7, 13, 71), (5, 2, 463), (11, 3, 307), (7, 2, 463), (11, 13, 71), (13, 2, 461), (3, 3, 311), (3, 2, 467), (5, 3, 311), (5, 2, 467), (7, 3, 311), (7, 2, 467), (3, 3, 313), (17, 2, 463), (5, 3, 313), (11, 2, 467), (3, 23, 41), (13, 2, 467), (5, 23, 41), (71, 2, 439), (7, 23, 41), (17, 2, 467), (3, 13, 73), (19, 2, 467), (3, 3, 317), (29, 2, 463), (5, 3, 317), (31, 2, 463), (3, 5, 191), (61, 2, 449), (5, 5, 191), (3, 2, 479), (3, 7, 137), (5, 2, 479), (5, 7, 137), (7, 2, 479), (7, 7, 137), (41, 2, 463), (3, 5, 193), (11, 2, 479), (5, 5, 193), (13, 2, 479), (7, 5, 193), (59, 2, 457), (19, 5, 191), (17, 2, 479), (3, 7, 139), (3, 2, 487), (5, 7, 139), (5, 2, 487), (7, 7, 139), (7, 2, 487), (3, 11, 89), (61, 2, 461), (5, 11, 89), (3, 2, 491), (7, 11, 89), (5, 2, 491), (3, 5, 197), (7, 2, 491), (5, 5, 197), (17, 2, 487), (3, 23, 43), (11, 2, 491), (5, 23, 43), (13, 2, 491), (3, 3, 331), (71, 2, 463), (3, 5, 199), (17, 2, 491), (5, 5, 199), (3, 2, 499), (7, 5, 199), (5, 2, 499), (11, 3, 331), (7, 2, 499), (3, 17, 59), (73, 2, 467), (5, 17, 59), (3, 2, 503), (3, 19, 53), (5, 2, 503), (5, 19, 53), (7, 2, 503), (3, 3, 337), (17, 2, 499), (5, 3, 337), (11, 2, 503), (7, 3, 337), (13, 2, 503), (13, 19, 53), (3, 2, 509), (11, 3, 337), (5, 2, 509), (13, 3, 337), (7, 2, 509), (19, 19, 53), (29, 2, 499), (17, 3, 337), (11, 2, 509), (3, 13, 79), (13, 2, 509), (5, 13, 79), (59, 2, 487), (7, 13, 79), (17, 2, 509), (29, 19, 53), (19, 2, 509), (11, 13, 79), (41, 2, 499), (3, 17, 61), (43, 2, 499), (5, 17, 61), (61, 2, 491), (3, 3, 347), (3, 2, 521), (3, 7, 149), (5, 2, 521), (5, 7, 149), (3, 2, 523), (3, 3, 349)]
private def ws2 : List (ℕ × ℕ × ℕ) := [(5, 2, 523), (5, 3, 349), (7, 2, 523), (7, 3, 349), (13, 2, 521), (13, 7, 149), (11, 2, 523), (3, 5, 211), (13, 2, 523), (3, 7, 151), (19, 2, 521), (3, 3, 353), (17, 2, 523), (5, 3, 353), (19, 2, 523), (7, 3, 353), (61, 2, 503), (11, 7, 151), (71, 2, 499), (3, 11, 97), (29, 2, 521), (5, 11, 97), (31, 2, 521), (7, 11, 97), (29, 2, 523), (3, 29, 37), (31, 2, 523), (5, 29, 37), (61, 2, 509), (3, 3, 359), (107, 2, 487), (3, 13, 83), (41, 2, 521), (3, 23, 47), (3, 2, 541), (5, 23, 47), (5, 2, 541), (7, 23, 47), (7, 2, 541), (11, 13, 83), (73, 2, 509), (11, 23, 47), (11, 2, 541), (13, 23, 47), (13, 2, 541), (17, 13, 83), (3, 2, 547), (17, 23, 47), (5, 2, 547), (19, 23, 47), (7, 2, 547), (3, 7, 157), (61, 2, 521), (3, 3, 367), (11, 2, 547), (5, 3, 367), (13, 2, 547), (7, 3, 367), (103, 2, 503), (11, 7, 157), (17, 2, 547), (11, 3, 367), (19, 2, 547), (3, 11, 101), (73, 2, 521), (5, 11, 101), (3, 2, 557), (3, 5, 223), (5, 2, 557), (5, 5, 223), (7, 2, 557), (3, 3, 373), (29, 2, 547), (3, 19, 59), (11, 2, 557), (5, 19, 59), (13, 2, 557), (7, 19, 59), (3, 2, 563), (11, 3, 373), (5, 2, 563), (11, 19, 59), (7, 2, 563), (13, 19, 59), (41, 2, 547), (3, 11, 103), (11, 2, 563), (3, 5, 227), (13, 2, 563), (3, 3, 379), (3, 2, 569), (3, 17, 67), (5, 2, 569), (3, 7, 163), (3, 2, 571), (5, 7, 163), (5, 2, 571), (3, 5, 229), (7, 2, 571), (3, 31, 37), (13, 2, 569), (3, 3, 383), (11, 2, 571), (5, 3, 383), (13, 2, 571), (7, 3, 383), (3, 2, 577), (11, 31, 37), (5, 2, 577), (3, 13, 89), (7, 2, 577), (3, 19, 61), (181, 2, 491), (5, 19, 61), (11, 2, 577), (7, 19, 61), (13, 2, 577), (3, 5, 233), (31, 2, 569), (3, 3, 389), (17, 2, 577), (3, 7, 167), (19, 2, 577), (5, 7, 167), (61, 2, 557), (7, 7, 167), (3, 2, 587), (11, 3, 389), (5, 2, 587), (3, 11, 107), (7, 2, 587), (5, 11, 107), (29, 2, 577), (7, 11, 107), (11, 2, 587), (17, 7, 167), (13, 2, 587), (11, 11, 107), (3, 2, 593), (13, 11, 107), (5, 2, 593), (3, 29, 41), (7, 2, 593), (3, 3, 397), (41, 2, 577), (5, 3, 397), (11, 2, 593), (3, 5, 239), (13, 2, 593), (5, 5, 239)]

private def checkRow (n : ℕ) (w : (ℕ × ℕ × ℕ)) : Bool :=
  isPrimeBool w.1 && (isPrimeBool (w.1 - 2) || isPrimeBool (w.1 + 2)) && isPrimeBool w.2.1 && isPrimeBool w.2.2 && decide (w.2.1 < w.2.2) && decide (w.1 + w.2.1 * w.2.2 = n)

private def checkAll (n : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 901 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1051 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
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

end OMA.P_R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 1050
  · let i := n - 901
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 901 i hi ws1_ok
    have hneq : 901 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck
    refine ⟨w.1, w.2.1, w.2.2, isPrimeBool_sound _ hck.1.1.1.1.1, ?_, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, hck.1.2, hck.2⟩
    exact hck.1.1.1.1.2.imp (isPrimeBool_sound _) (isPrimeBool_sound _)
  · let i := n - 1051
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1051 i hi ws2_ok
    have hneq : 1051 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck
    refine ⟨w.1, w.2.1, w.2.2, isPrimeBool_sound _ hck.1.1.1.1.1, ?_, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, hck.1.2, hck.2⟩
    exact hck.1.1.1.1.2.imp (isPrimeBool_sound _) (isPrimeBool_sound _)
