import OMAReductions.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1_H1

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


private lemma isSquarefreeSemiprime_of_primes {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    OMA.S_oeis_a282192.IsSquarefreeSemiprime (q * r) := by
  unfold OMA.S_oeis_a282192.IsSquarefreeSemiprime
  have hcop : q.Coprime r := (Nat.coprime_primes hq hr).mpr hne
  have hsf : Squarefree (q * r) := (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hr.squarefree⟩
  have hperm := Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero
  rw [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] at hperm
  exact ⟨hsf, by simpa using hperm.length_eq⟩


private def ws1 : List (ℕ × ℕ) := [(2, 37), (3, 11), (2, 5), (3, 5), (2, 11), (3, 251), (2, 3), (3, 5), (2, 13), (2, 379), (2, 5), (5, 7), (2, 3), (3, 7), (2, 7), (3, 5), (2, 3), (2, 383), (2, 13), (3, 17), (2, 5), (3, 5), (2, 11), (3, 257), (2, 3), (3, 5), (2, 13), (3, 7), (2, 3), (2, 389), (2, 19), (3, 7), (2, 5), (3, 5), (2, 17), (5, 7), (2, 7), (3, 5), (2, 19), (3, 7), (2, 11), (3, 263), (2, 3), (3, 7), (2, 11), (2, 397), (2, 5), (5, 11), (2, 13), (3, 13), (2, 7), (3, 5), (2, 3), (2, 401), (2, 31), (3, 11), (2, 5), (3, 7), (2, 11), (3, 269), (2, 7), (3, 5), (2, 13), (3, 19), (2, 3), (3, 271), (2, 3), (3, 7), (2, 5), (2, 409), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 3), (5, 11), (2, 3), (3, 7), (2, 5), (3, 7), (2, 3), (3, 277), (2, 3), (3, 5), (2, 5), (3, 5), (2, 5), (2, 419), (2, 7), (3, 5), (2, 7), (2, 421), (2, 3), (3, 281), (2, 13), (3, 7), (2, 5), (3, 7), (2, 11), (3, 283), (2, 7), (3, 5), (2, 13), (3, 11), (2, 17), (5, 7), (2, 3), (3, 7), (2, 11), (3, 11), (2, 3), (2, 431), (2, 3), (3, 13), (2, 5), (2, 433), (2, 3), (5, 173), (2, 7), (3, 5), (2, 5), (3, 5), (2, 11), (5, 11), (2, 7), (3, 5), (2, 11), (2, 439), (2, 11), (3, 293), (2, 3), (3, 7), (2, 11), (3, 11), (2, 3), (2, 443), (2, 3), (3, 11), (2, 5), (3, 5), (2, 3), (5, 7), (2, 7), (3, 5), (2, 5), (3, 5), (2, 11), (2, 449)]
private def ws2 : List (ℕ × ℕ) := [(2, 7), (3, 5), (2, 11), (3, 7), (2, 11), (5, 17), (2, 13), (3, 7), (2, 11), (3, 11), (2, 17), (5, 7), (2, 3), (3, 11), (2, 17), (2, 457), (2, 3), (5, 7), (2, 19), (3, 11), (2, 5), (3, 5), (2, 23), (2, 461), (2, 3), (3, 5), (2, 23), (2, 463), (2, 5), (7, 11), (2, 37), (3, 7), (2, 7), (3, 5), (2, 3), (2, 467), (2, 13), (3, 17), (2, 5), (3, 7), (2, 11), (3, 313), (2, 3), (3, 5), (2, 13), (3, 13), (2, 3), (5, 13), (2, 19), (3, 7), (2, 5), (3, 5), (2, 3), (3, 317), (2, 7), (3, 5), (2, 5), (3, 7), (2, 3), (2, 479), (2, 7), (3, 5), (2, 5), (3, 19), (2, 23), (5, 11), (2, 7), (3, 5), (2, 11), (3, 11), (2, 17), (5, 7), (2, 3), (3, 7), (2, 11), (2, 487), (2, 3), (5, 19), (2, 13), (3, 11), (2, 5), (3, 5), (2, 3), (2, 491), (2, 7), (3, 5), (2, 5), (3, 7), (2, 3), (5, 197), (2, 7), (3, 5), (2, 5), (3, 19), (2, 29), (3, 331), (2, 3), (3, 5), (2, 11), (2, 499), (2, 5), (5, 7), (2, 3), (3, 7), (2, 7), (3, 5), (2, 5), (2, 503), (2, 13), (3, 11), (2, 7), (3, 5), (2, 11), (3, 337), (2, 3), (3, 11), (2, 13), (3, 7), (2, 3), (2, 509), (2, 19), (3, 13), (2, 5), (3, 5), (2, 3), (5, 7), (2, 3), (3, 5), (2, 5), (3, 7), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 3), (5, 11), (2, 3), (3, 7), (2, 5), (3, 7), (2, 5), (2, 521), (2, 3), (3, 5), (2, 7), (2, 523), (2, 5), (3, 349)]

private def checkRow (n : ℕ) (w : (ℕ × ℕ)) : Bool :=
  decide (w.1 < w.2) && decide (w.1 * w.2 ≤ n) && isPrimeBool w.1 && isPrimeBool w.2 && isPrimeBool (n - w.1 * w.2)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 751 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 901 ws2 = true := by decide +kernel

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

end OMA.P_R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 900
  · let i := n - 751
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 751 i hi ws1_ok
    have hneq : 751 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n - w.1 * w.2, w.1 * w.2, isPrimeBool_sound _ hck.2, isSquarefreeSemiprime_of_primes (isPrimeBool_sound _ hck.1.1.2) (isPrimeBool_sound _ hck.1.2) (by omega), by omega⟩
  · let i := n - 901
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 901 i hi ws2_ok
    have hneq : 901 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n - w.1 * w.2, w.1 * w.2, isPrimeBool_sound _ hck.2, isSquarefreeSemiprime_of_primes (isPrimeBool_sound _ hck.1.1.2) (isPrimeBool_sound _ hck.1.2) (by omega), by omega⟩
