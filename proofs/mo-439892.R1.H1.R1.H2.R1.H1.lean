import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_439892_R1_H1_R1_H2_R1_H1

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pB (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl 2000 x 3)

theorem pB_sound {x : ℕ} (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

def srch (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p => P p || srch P f (p + 1)

theorem srchS (P : ℕ → Bool) : ∀ f p, srch P f p = true → ∃ q, p ≤ q ∧ P q = true := by
  intro f
  induction f with
  | zero => intro p h; simp [srch] at h
  | succ f ih =>
    intro p h
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, le_rfl, h⟩
    · obtain ⟨q, hq, h⟩ := ih _ h; exact ⟨q, by omega, h⟩

def go (Q : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => Q n && go Q c (n + 1)

theorem goS (Q : ℕ → Bool) : ∀ c n, go Q c n = true → ∀ i < c, Q (n + i) = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [go, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ h.2 i (by omega)

def Q (n : ℕ) : Bool :=
  !(Nat.beq (n % 6) 1) || srch (fun q => pB q && pB (n + 1 - q) && Nat.blt q (n + 1)) 200 2

set_option maxRecDepth 100000 in
theorem c0 : go Q 1000 3001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : go Q 1000 4001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : go Q 1000 5001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : go Q 1000 6001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : go Q 1000 7001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : go Q 1000 8001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : go Q 1000 9001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : go Q 1000 10001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : go Q 1000 11001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : go Q 1000 12001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : go Q 1000 13001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : go Q 1000 14001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : go Q 1000 15001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : go Q 1000 16001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : go Q 1000 17001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : go Q 1000 18001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : go Q 1000 19001 = true := by decide +kernel

theorem hall : ∀ n, 3001 ≤ n → n < 20001 → Q n = true := by
  intro n h1 h2
  by_cases h0 : n < 4001
  · have := goS _ _ _ c0 (n - 3001) (by omega)
    rwa [show 3001 + (n - 3001) = n by omega] at this
  by_cases h1 : n < 5001
  · have := goS _ _ _ c1 (n - 4001) (by omega)
    rwa [show 4001 + (n - 4001) = n by omega] at this
  by_cases h2 : n < 6001
  · have := goS _ _ _ c2 (n - 5001) (by omega)
    rwa [show 5001 + (n - 5001) = n by omega] at this
  by_cases h3 : n < 7001
  · have := goS _ _ _ c3 (n - 6001) (by omega)
    rwa [show 6001 + (n - 6001) = n by omega] at this
  by_cases h4 : n < 8001
  · have := goS _ _ _ c4 (n - 7001) (by omega)
    rwa [show 7001 + (n - 7001) = n by omega] at this
  by_cases h5 : n < 9001
  · have := goS _ _ _ c5 (n - 8001) (by omega)
    rwa [show 8001 + (n - 8001) = n by omega] at this
  by_cases h6 : n < 10001
  · have := goS _ _ _ c6 (n - 9001) (by omega)
    rwa [show 9001 + (n - 9001) = n by omega] at this
  by_cases h7 : n < 11001
  · have := goS _ _ _ c7 (n - 10001) (by omega)
    rwa [show 10001 + (n - 10001) = n by omega] at this
  by_cases h8 : n < 12001
  · have := goS _ _ _ c8 (n - 11001) (by omega)
    rwa [show 11001 + (n - 11001) = n by omega] at this
  by_cases h9 : n < 13001
  · have := goS _ _ _ c9 (n - 12001) (by omega)
    rwa [show 12001 + (n - 12001) = n by omega] at this
  by_cases h10 : n < 14001
  · have := goS _ _ _ c10 (n - 13001) (by omega)
    rwa [show 13001 + (n - 13001) = n by omega] at this
  by_cases h11 : n < 15001
  · have := goS _ _ _ c11 (n - 14001) (by omega)
    rwa [show 14001 + (n - 14001) = n by omega] at this
  by_cases h12 : n < 16001
  · have := goS _ _ _ c12 (n - 15001) (by omega)
    rwa [show 15001 + (n - 15001) = n by omega] at this
  by_cases h13 : n < 17001
  · have := goS _ _ _ c13 (n - 16001) (by omega)
    rwa [show 16001 + (n - 16001) = n by omega] at this
  by_cases h14 : n < 18001
  · have := goS _ _ _ c14 (n - 17001) (by omega)
    rwa [show 17001 + (n - 17001) = n by omega] at this
  by_cases h15 : n < 19001
  · have := goS _ _ _ c15 (n - 18001) (by omega)
    rwa [show 18001 + (n - 18001) = n by omega] at this
  by_cases h16 : n < 20001
  · have := goS _ _ _ c16 (n - 19001) (by omega)
    rwa [show 19001 + (n - 19001) = n by omega] at this
  omega

end OMA.P_mo_439892_R1_H1_R1_H2_R1_H1

open OMA.P_mo_439892_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_439892_R1_H1_R1_H2_R1.H1 := by
  intro _ n hp h6 _ hgt hle
  have hQ := hall n (by omega) (by omega)
  simp only [Q, Bool.or_eq_true] at hQ
  rcases hQ with hQ | hQ
  · rw [h6] at hQ; exact absurd hQ (by decide)
  obtain ⟨q, -, hq⟩ := srchS _ _ _ hQ
  simp only [Bool.and_eq_true, Nat.blt_eq] at hq
  exact ⟨q, n + 1 - q, pB_sound hq.1.1, pB_sound hq.1.2, by omega⟩
