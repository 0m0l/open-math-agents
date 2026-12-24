import OMAReductions.R_mo_439892_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H1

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
  !(Nat.beq (n % 6) 1) || srch (fun q => pB q && pB (n + 1 - q) && Nat.blt q (n + 1)) 400 2

set_option maxRecDepth 100000 in
theorem c0 : go Q 1000 20001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : go Q 1000 21001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : go Q 1000 22001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : go Q 1000 23001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : go Q 1000 24001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : go Q 1000 25001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : go Q 1000 26001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : go Q 1000 27001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : go Q 1000 28001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : go Q 1000 29001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : go Q 1000 30001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : go Q 1000 31001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : go Q 1000 32001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : go Q 1000 33001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : go Q 1000 34001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : go Q 1000 35001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : go Q 1000 36001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : go Q 1000 37001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : go Q 1000 38001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : go Q 1000 39001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : go Q 1000 40001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : go Q 1000 41001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : go Q 1000 42001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : go Q 1000 43001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : go Q 1000 44001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : go Q 1000 45001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : go Q 1000 46001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : go Q 1000 47001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : go Q 1000 48001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : go Q 1000 49001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : go Q 1000 50001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c31 : go Q 1000 51001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c32 : go Q 1000 52001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : go Q 1000 53001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : go Q 1000 54001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c35 : go Q 1000 55001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : go Q 1000 56001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c37 : go Q 1000 57001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c38 : go Q 1000 58001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c39 : go Q 1000 59001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c40 : go Q 1000 60001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c41 : go Q 1000 61001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c42 : go Q 1000 62001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c43 : go Q 1000 63001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : go Q 1000 64001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c45 : go Q 1000 65001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c46 : go Q 1000 66001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c47 : go Q 1000 67001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : go Q 1000 68001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c49 : go Q 1000 69001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c50 : go Q 1000 70001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c51 : go Q 1000 71001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c52 : go Q 1000 72001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c53 : go Q 1000 73001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c54 : go Q 1000 74001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c55 : go Q 1000 75001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c56 : go Q 1000 76001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c57 : go Q 1000 77001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c58 : go Q 1000 78001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c59 : go Q 1000 79001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c60 : go Q 1000 80001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c61 : go Q 1000 81001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c62 : go Q 1000 82001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c63 : go Q 1000 83001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c64 : go Q 1000 84001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c65 : go Q 1000 85001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c66 : go Q 1000 86001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c67 : go Q 1000 87001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c68 : go Q 1000 88001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c69 : go Q 1000 89001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c70 : go Q 1000 90001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c71 : go Q 1000 91001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c72 : go Q 1000 92001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c73 : go Q 1000 93001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c74 : go Q 1000 94001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c75 : go Q 1000 95001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c76 : go Q 1000 96001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c77 : go Q 1000 97001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c78 : go Q 1000 98001 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c79 : go Q 1000 99001 = true := by decide +kernel

theorem hall : ∀ n, 20001 ≤ n → n < 100001 → Q n = true := by
  intro n h1 h2
  by_cases h0 : n < 21001
  · have := goS _ _ _ c0 (n - 20001) (by omega)
    rwa [show 20001 + (n - 20001) = n by omega] at this
  by_cases h1 : n < 22001
  · have := goS _ _ _ c1 (n - 21001) (by omega)
    rwa [show 21001 + (n - 21001) = n by omega] at this
  by_cases h2 : n < 23001
  · have := goS _ _ _ c2 (n - 22001) (by omega)
    rwa [show 22001 + (n - 22001) = n by omega] at this
  by_cases h3 : n < 24001
  · have := goS _ _ _ c3 (n - 23001) (by omega)
    rwa [show 23001 + (n - 23001) = n by omega] at this
  by_cases h4 : n < 25001
  · have := goS _ _ _ c4 (n - 24001) (by omega)
    rwa [show 24001 + (n - 24001) = n by omega] at this
  by_cases h5 : n < 26001
  · have := goS _ _ _ c5 (n - 25001) (by omega)
    rwa [show 25001 + (n - 25001) = n by omega] at this
  by_cases h6 : n < 27001
  · have := goS _ _ _ c6 (n - 26001) (by omega)
    rwa [show 26001 + (n - 26001) = n by omega] at this
  by_cases h7 : n < 28001
  · have := goS _ _ _ c7 (n - 27001) (by omega)
    rwa [show 27001 + (n - 27001) = n by omega] at this
  by_cases h8 : n < 29001
  · have := goS _ _ _ c8 (n - 28001) (by omega)
    rwa [show 28001 + (n - 28001) = n by omega] at this
  by_cases h9 : n < 30001
  · have := goS _ _ _ c9 (n - 29001) (by omega)
    rwa [show 29001 + (n - 29001) = n by omega] at this
  by_cases h10 : n < 31001
  · have := goS _ _ _ c10 (n - 30001) (by omega)
    rwa [show 30001 + (n - 30001) = n by omega] at this
  by_cases h11 : n < 32001
  · have := goS _ _ _ c11 (n - 31001) (by omega)
    rwa [show 31001 + (n - 31001) = n by omega] at this
  by_cases h12 : n < 33001
  · have := goS _ _ _ c12 (n - 32001) (by omega)
    rwa [show 32001 + (n - 32001) = n by omega] at this
  by_cases h13 : n < 34001
  · have := goS _ _ _ c13 (n - 33001) (by omega)
    rwa [show 33001 + (n - 33001) = n by omega] at this
  by_cases h14 : n < 35001
  · have := goS _ _ _ c14 (n - 34001) (by omega)
    rwa [show 34001 + (n - 34001) = n by omega] at this
  by_cases h15 : n < 36001
  · have := goS _ _ _ c15 (n - 35001) (by omega)
    rwa [show 35001 + (n - 35001) = n by omega] at this
  by_cases h16 : n < 37001
  · have := goS _ _ _ c16 (n - 36001) (by omega)
    rwa [show 36001 + (n - 36001) = n by omega] at this
  by_cases h17 : n < 38001
  · have := goS _ _ _ c17 (n - 37001) (by omega)
    rwa [show 37001 + (n - 37001) = n by omega] at this
  by_cases h18 : n < 39001
  · have := goS _ _ _ c18 (n - 38001) (by omega)
    rwa [show 38001 + (n - 38001) = n by omega] at this
  by_cases h19 : n < 40001
  · have := goS _ _ _ c19 (n - 39001) (by omega)
    rwa [show 39001 + (n - 39001) = n by omega] at this
  by_cases h20 : n < 41001
  · have := goS _ _ _ c20 (n - 40001) (by omega)
    rwa [show 40001 + (n - 40001) = n by omega] at this
  by_cases h21 : n < 42001
  · have := goS _ _ _ c21 (n - 41001) (by omega)
    rwa [show 41001 + (n - 41001) = n by omega] at this
  by_cases h22 : n < 43001
  · have := goS _ _ _ c22 (n - 42001) (by omega)
    rwa [show 42001 + (n - 42001) = n by omega] at this
  by_cases h23 : n < 44001
  · have := goS _ _ _ c23 (n - 43001) (by omega)
    rwa [show 43001 + (n - 43001) = n by omega] at this
  by_cases h24 : n < 45001
  · have := goS _ _ _ c24 (n - 44001) (by omega)
    rwa [show 44001 + (n - 44001) = n by omega] at this
  by_cases h25 : n < 46001
  · have := goS _ _ _ c25 (n - 45001) (by omega)
    rwa [show 45001 + (n - 45001) = n by omega] at this
  by_cases h26 : n < 47001
  · have := goS _ _ _ c26 (n - 46001) (by omega)
    rwa [show 46001 + (n - 46001) = n by omega] at this
  by_cases h27 : n < 48001
  · have := goS _ _ _ c27 (n - 47001) (by omega)
    rwa [show 47001 + (n - 47001) = n by omega] at this
  by_cases h28 : n < 49001
  · have := goS _ _ _ c28 (n - 48001) (by omega)
    rwa [show 48001 + (n - 48001) = n by omega] at this
  by_cases h29 : n < 50001
  · have := goS _ _ _ c29 (n - 49001) (by omega)
    rwa [show 49001 + (n - 49001) = n by omega] at this
  by_cases h30 : n < 51001
  · have := goS _ _ _ c30 (n - 50001) (by omega)
    rwa [show 50001 + (n - 50001) = n by omega] at this
  by_cases h31 : n < 52001
  · have := goS _ _ _ c31 (n - 51001) (by omega)
    rwa [show 51001 + (n - 51001) = n by omega] at this
  by_cases h32 : n < 53001
  · have := goS _ _ _ c32 (n - 52001) (by omega)
    rwa [show 52001 + (n - 52001) = n by omega] at this
  by_cases h33 : n < 54001
  · have := goS _ _ _ c33 (n - 53001) (by omega)
    rwa [show 53001 + (n - 53001) = n by omega] at this
  by_cases h34 : n < 55001
  · have := goS _ _ _ c34 (n - 54001) (by omega)
    rwa [show 54001 + (n - 54001) = n by omega] at this
  by_cases h35 : n < 56001
  · have := goS _ _ _ c35 (n - 55001) (by omega)
    rwa [show 55001 + (n - 55001) = n by omega] at this
  by_cases h36 : n < 57001
  · have := goS _ _ _ c36 (n - 56001) (by omega)
    rwa [show 56001 + (n - 56001) = n by omega] at this
  by_cases h37 : n < 58001
  · have := goS _ _ _ c37 (n - 57001) (by omega)
    rwa [show 57001 + (n - 57001) = n by omega] at this
  by_cases h38 : n < 59001
  · have := goS _ _ _ c38 (n - 58001) (by omega)
    rwa [show 58001 + (n - 58001) = n by omega] at this
  by_cases h39 : n < 60001
  · have := goS _ _ _ c39 (n - 59001) (by omega)
    rwa [show 59001 + (n - 59001) = n by omega] at this
  by_cases h40 : n < 61001
  · have := goS _ _ _ c40 (n - 60001) (by omega)
    rwa [show 60001 + (n - 60001) = n by omega] at this
  by_cases h41 : n < 62001
  · have := goS _ _ _ c41 (n - 61001) (by omega)
    rwa [show 61001 + (n - 61001) = n by omega] at this
  by_cases h42 : n < 63001
  · have := goS _ _ _ c42 (n - 62001) (by omega)
    rwa [show 62001 + (n - 62001) = n by omega] at this
  by_cases h43 : n < 64001
  · have := goS _ _ _ c43 (n - 63001) (by omega)
    rwa [show 63001 + (n - 63001) = n by omega] at this
  by_cases h44 : n < 65001
  · have := goS _ _ _ c44 (n - 64001) (by omega)
    rwa [show 64001 + (n - 64001) = n by omega] at this
  by_cases h45 : n < 66001
  · have := goS _ _ _ c45 (n - 65001) (by omega)
    rwa [show 65001 + (n - 65001) = n by omega] at this
  by_cases h46 : n < 67001
  · have := goS _ _ _ c46 (n - 66001) (by omega)
    rwa [show 66001 + (n - 66001) = n by omega] at this
  by_cases h47 : n < 68001
  · have := goS _ _ _ c47 (n - 67001) (by omega)
    rwa [show 67001 + (n - 67001) = n by omega] at this
  by_cases h48 : n < 69001
  · have := goS _ _ _ c48 (n - 68001) (by omega)
    rwa [show 68001 + (n - 68001) = n by omega] at this
  by_cases h49 : n < 70001
  · have := goS _ _ _ c49 (n - 69001) (by omega)
    rwa [show 69001 + (n - 69001) = n by omega] at this
  by_cases h50 : n < 71001
  · have := goS _ _ _ c50 (n - 70001) (by omega)
    rwa [show 70001 + (n - 70001) = n by omega] at this
  by_cases h51 : n < 72001
  · have := goS _ _ _ c51 (n - 71001) (by omega)
    rwa [show 71001 + (n - 71001) = n by omega] at this
  by_cases h52 : n < 73001
  · have := goS _ _ _ c52 (n - 72001) (by omega)
    rwa [show 72001 + (n - 72001) = n by omega] at this
  by_cases h53 : n < 74001
  · have := goS _ _ _ c53 (n - 73001) (by omega)
    rwa [show 73001 + (n - 73001) = n by omega] at this
  by_cases h54 : n < 75001
  · have := goS _ _ _ c54 (n - 74001) (by omega)
    rwa [show 74001 + (n - 74001) = n by omega] at this
  by_cases h55 : n < 76001
  · have := goS _ _ _ c55 (n - 75001) (by omega)
    rwa [show 75001 + (n - 75001) = n by omega] at this
  by_cases h56 : n < 77001
  · have := goS _ _ _ c56 (n - 76001) (by omega)
    rwa [show 76001 + (n - 76001) = n by omega] at this
  by_cases h57 : n < 78001
  · have := goS _ _ _ c57 (n - 77001) (by omega)
    rwa [show 77001 + (n - 77001) = n by omega] at this
  by_cases h58 : n < 79001
  · have := goS _ _ _ c58 (n - 78001) (by omega)
    rwa [show 78001 + (n - 78001) = n by omega] at this
  by_cases h59 : n < 80001
  · have := goS _ _ _ c59 (n - 79001) (by omega)
    rwa [show 79001 + (n - 79001) = n by omega] at this
  by_cases h60 : n < 81001
  · have := goS _ _ _ c60 (n - 80001) (by omega)
    rwa [show 80001 + (n - 80001) = n by omega] at this
  by_cases h61 : n < 82001
  · have := goS _ _ _ c61 (n - 81001) (by omega)
    rwa [show 81001 + (n - 81001) = n by omega] at this
  by_cases h62 : n < 83001
  · have := goS _ _ _ c62 (n - 82001) (by omega)
    rwa [show 82001 + (n - 82001) = n by omega] at this
  by_cases h63 : n < 84001
  · have := goS _ _ _ c63 (n - 83001) (by omega)
    rwa [show 83001 + (n - 83001) = n by omega] at this
  by_cases h64 : n < 85001
  · have := goS _ _ _ c64 (n - 84001) (by omega)
    rwa [show 84001 + (n - 84001) = n by omega] at this
  by_cases h65 : n < 86001
  · have := goS _ _ _ c65 (n - 85001) (by omega)
    rwa [show 85001 + (n - 85001) = n by omega] at this
  by_cases h66 : n < 87001
  · have := goS _ _ _ c66 (n - 86001) (by omega)
    rwa [show 86001 + (n - 86001) = n by omega] at this
  by_cases h67 : n < 88001
  · have := goS _ _ _ c67 (n - 87001) (by omega)
    rwa [show 87001 + (n - 87001) = n by omega] at this
  by_cases h68 : n < 89001
  · have := goS _ _ _ c68 (n - 88001) (by omega)
    rwa [show 88001 + (n - 88001) = n by omega] at this
  by_cases h69 : n < 90001
  · have := goS _ _ _ c69 (n - 89001) (by omega)
    rwa [show 89001 + (n - 89001) = n by omega] at this
  by_cases h70 : n < 91001
  · have := goS _ _ _ c70 (n - 90001) (by omega)
    rwa [show 90001 + (n - 90001) = n by omega] at this
  by_cases h71 : n < 92001
  · have := goS _ _ _ c71 (n - 91001) (by omega)
    rwa [show 91001 + (n - 91001) = n by omega] at this
  by_cases h72 : n < 93001
  · have := goS _ _ _ c72 (n - 92001) (by omega)
    rwa [show 92001 + (n - 92001) = n by omega] at this
  by_cases h73 : n < 94001
  · have := goS _ _ _ c73 (n - 93001) (by omega)
    rwa [show 93001 + (n - 93001) = n by omega] at this
  by_cases h74 : n < 95001
  · have := goS _ _ _ c74 (n - 94001) (by omega)
    rwa [show 94001 + (n - 94001) = n by omega] at this
  by_cases h75 : n < 96001
  · have := goS _ _ _ c75 (n - 95001) (by omega)
    rwa [show 95001 + (n - 95001) = n by omega] at this
  by_cases h76 : n < 97001
  · have := goS _ _ _ c76 (n - 96001) (by omega)
    rwa [show 96001 + (n - 96001) = n by omega] at this
  by_cases h77 : n < 98001
  · have := goS _ _ _ c77 (n - 97001) (by omega)
    rwa [show 97001 + (n - 97001) = n by omega] at this
  by_cases h78 : n < 99001
  · have := goS _ _ _ c78 (n - 98001) (by omega)
    rwa [show 98001 + (n - 98001) = n by omega] at this
  by_cases h79 : n < 100001
  · have := goS _ _ _ c79 (n - 99001) (by omega)
    rwa [show 99001 + (n - 99001) = n by omega] at this
  omega

end OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_mo_439892_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_439892_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro _ n hp h6 _ hgt hle
  have hQ := hall n (by omega) (by omega)
  simp only [Q, Bool.or_eq_true] at hQ
  rcases hQ with hQ | hQ
  · rw [h6] at hQ; exact absurd hQ (by decide)
  obtain ⟨q, -, hq⟩ := srchS _ _ _ hQ
  simp only [Bool.and_eq_true, Nat.blt_eq] at hq
  exact ⟨q, n + 1 - q, pB_sound hq.1.1, pB_sound hq.1.2, by omega⟩
