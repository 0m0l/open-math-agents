import OMAReductions.R_oeis_a358691_R1

namespace OMA.R_oeis_a358691_R1_H2_R1

open OMA.S_oeis_a358691

private theorem oddPrimeTail (j : ℕ) : s (j+1) = 2*(s (j+1)/2)+1 := by
  have increasing : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have odd : Odd (Nat.nth Nat.Prime (2*(j+1))) := by
    have gt : 2 < Nat.nth Nat.Prime (2*(j+1)) := by
      calc
        2 = Nat.nth Nat.Prime 0 := Nat.nth_prime_zero_eq_two.symm
        _ < _ := increasing (by omega)
    exact (Nat.prime_nth_prime _).odd_of_ne_two (ne_of_gt gt)
  obtain ⟨m, hm⟩ := odd
  have z : s (j+1) = 2*(m:ℤ)+1 := by
    unfold s
    exact_mod_cast hm
  omega

private theorem tailResidue (n j : ℕ) :
    g n (j+1) = 2*(g n (j+1)/2)+(if n=0 then 1 else 0) := by
  induction n generalizing j with
  | zero => simpa [g] using oddPrimeTail j
  | succ n ih =>
    have left := ih (j+1)
    have right := ih j
    have difference : g n (j+1+1)-g n (j+1) =
        2*(g n (j+1+1)/2-g n (j+1)/2) := by omega
    simp only [g, Nat.succ_ne_zero, if_false, difference, abs_mul,
      abs_of_nonneg (by decide : 0 ≤ (2:ℤ))]
    omega

private theorem halfDifference (n j : ℕ) :
    g (n+1) (j+1)/2 = |g n (j+1+1)/2-g n (j+1)/2| := by
  have left := tailResidue n (j+1)
  have right := tailResidue n j
  have difference : g n (j+1+1)-g n (j+1) =
      2*(g n (j+1+1)/2-g n (j+1)/2) := by omega
  rw [g, difference, abs_mul, abs_of_nonneg (by decide : 0 ≤ (2:ℤ))]
  omega

private theorem zmodNeg (x : ZMod 2) : -x = x := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]

private theorem zmodAbs (x : ℤ) : (↑|x| : ZMod 2) = (x : ZMod 2) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), Int.cast_neg, zmodNeg]

/-- The parity of the halved tail can be computed by the linear Pascal update. -/
theorem tailParity (n j : ℕ) : ((g n (j+1)/2 : ℤ) : ZMod 2) =
    ((fun (f : ℕ → ZMod 2) k => f (k+1)+f k)^[n])
      (fun k => (((s (k+1)/2 : ℤ) : ZMod 2))) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [halfDifference, zmodAbs, Int.cast_sub, sub_eq_add_neg, zmodNeg, ih, ih,
      Function.iterate_succ_apply']

private theorem primeAtSix : Nat.nth Nat.Prime 6 = 17 := by
  have rank : Nat.count Nat.Prime 17 = 6 := by decide +kernel
  rw [← rank]
  exact Nat.nth_count (by decide : Nat.Prime 17)

private theorem primeAtEight : Nat.nth Nat.Prime 8 = 23 := by
  have rank : Nat.count Nat.Prime 23 = 8 := by decide +kernel
  rw [← rank]
  exact Nat.nth_count (by decide : Nat.Prime 23)

private theorem primeAtTen : Nat.nth Nat.Prime 10 = 31 := by
  have rank : Nat.count Nat.Prime 31 = 10 := by decide +kernel
  rw [← rank]
  exact Nat.nth_count (by decide : Nat.Prime 31)

private theorem anchor : g 5 0 = 1 := by
  norm_num [g, s, primeAtSix, primeAtEight, primeAtTen]

/-- A coarse upper bound on the even first entry after omitting the initial 2. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → g n 1 ≤ 4

/-- When the linear Pascal bit is zero, the first entry of the tail vanishes. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n →
  ((fun (f : ℕ → ZMod 2) k => f (k+1)+f k)^[n])
    (fun k => (((s (k+1)/2 : ℤ) : ZMod 2))) 0 = 0 →
  g n 1 = 0

theorem main : H1 → H2 → OMA.R_oeis_a358691_R1.H2 := by
  intro cap zeros n large
  induction n, large using Nat.le_induction with
  | base => exact anchor
  | succ n large ih =>
    have nonnegative : 0 ≤ g n 1 := by
      cases n with
      | zero => omega
      | succ n => exact abs_nonneg _
    have parity := tailResidue n 0
    simp only [Nat.zero_add, show n ≠ 0 by omega, if_false] at parity
    have notFour : g n 1 ≠ 4 := by
      intro eq
      have bitZero :
          ((fun (f : ℕ → ZMod 2) k => f (k+1)+f k)^[n])
            (fun k => (((s (k+1)/2 : ℤ) : ZMod 2))) 0 = 0 := by
        rw [← tailParity n 0, eq]
        decide
      have vanishes := zeros n large bitZero
      omega
    have small : g n 1 = 0 ∨ g n 1 = 2 := by
      have := cap n large
      omega
    change |g n 1-g n 0| = 1
    rcases small with v | v <;> rw [ih, v] <;> norm_num

/-- Consecutive leading ones force the neighbouring entry to be 0 or 2,
so the two hypotheses are also necessary. -/
theorem converse (original : OMA.R_oeis_a358691_R1.H2) : H1 ∧ H2 := by
  have small (n : ℕ) (large : 5 ≤ n) : g n 1 = 0 ∨ g n 1 = 2 := by
    have next := original (n+1) (by omega)
    change |g n 1-g n 0| = 1 at next
    rw [original n large] at next
    by_cases sign : 0 ≤ g n 1-1
    · rw [abs_of_nonneg sign] at next
      omega
    · rw [abs_of_neg (lt_of_not_ge sign)] at next
      omega
  refine ⟨?_, ?_⟩
  · intro n large
    rcases small n large with h | h <;> omega
  · intro n large zero
    rcases small n large with h | h
    · exact h
    · rw [← tailParity n 0, h] at zero
      exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) zero)

end OMA.R_oeis_a358691_R1_H2_R1
