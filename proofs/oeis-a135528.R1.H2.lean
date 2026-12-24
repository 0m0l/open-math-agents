import OMAReductions.R_oeis_a135528_R1
import Mathlib

-- Step: hypothesis H2 of the reduction, the parity half. Mod 2 the absolute difference is a
-- sum: dist a b % 2 = (a + b) % 2. Row 0 is 1, 2, then odd primes, so mod 2 it reads
-- 1, 0, 1, 1, 1, ... By induction on k >= 1, row k reads k % 2, 1, 0, 0, ... mod 2:
-- row 1 is 1, 1, 0, 0, ..., and from row k to row k + 1 the entries are
-- (1 + k) % 2, 0 + 1, 0 + 0, ... So T k 0 % 2 = k % 2 for k >= 1.

theorem OMA.solution : OMA.R_oeis_a135528_R1.H2 := by
  unfold OMA.R_oeis_a135528_R1.H2
  have hd : ∀ a b : ℕ, Nat.dist a b % 2 = (a + b) % 2 := by
    intro a b
    unfold Nat.dist
    omega
  have hs : ∀ k j, OMA.S_oeis_a135528.T (k + 1) j =
      Nat.dist (OMA.S_oeis_a135528.T k (j + 1)) (OMA.S_oeis_a135528.T k j) := by
    intro k j
    first
      | rfl
      | simp [OMA.S_oeis_a135528.T]
  have hs0 : ∀ k, OMA.S_oeis_a135528.T (k + 1) 0 =
      Nat.dist (OMA.S_oeis_a135528.T k 1) (OMA.S_oeis_a135528.T k 0) := fun k => hs k 0
  have hs1 : ∀ k, OMA.S_oeis_a135528.T (k + 1) 1 =
      Nat.dist (OMA.S_oeis_a135528.T k 2) (OMA.S_oeis_a135528.T k 1) := fun k => hs k 1
  have h00 : OMA.S_oeis_a135528.T 0 0 = 1 := by
    first
      | rfl
      | simp [OMA.S_oeis_a135528.T]
  have h0s : ∀ j, OMA.S_oeis_a135528.T 0 (j + 1) = Nat.nth Nat.Prime j := by
    intro j
    first
      | rfl
      | simp [OMA.S_oeis_a135528.T]
  have hsm : StrictMono (Nat.nth Nat.Prime) := by
    first
      | exact Nat.nth_strictMono Nat.infinite_setOfPred_prime
      | exact Nat.nth_strictMono Nat.infinite_setOf_prime
  have hpr : ∀ j, (Nat.nth Nat.Prime j).Prime := by
    intro j
    first
      | exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
      | exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime j
      | exact Nat.prime_nth_prime j
  have hodd : ∀ j, 1 ≤ j → Nat.nth Nat.Prime j % 2 = 1 := by
    intro j hj
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j := hsm (by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    exact Nat.odd_iff.mp ((hpr j).odd_of_ne_two (by omega))
  have h01T : OMA.S_oeis_a135528.T 0 1 = 2 := (h0s 0).trans Nat.nth_prime_zero_eq_two
  have h02 : OMA.S_oeis_a135528.T 0 2 % 2 = 1 := by
    rw [show OMA.S_oeis_a135528.T 0 2 = Nat.nth Nat.Prime 1 from h0s 1]
    exact hodd 1 le_rfl
  have key : ∀ k, OMA.S_oeis_a135528.T (k + 1) 0 % 2 = (k + 1) % 2 ∧
      OMA.S_oeis_a135528.T (k + 1) 1 % 2 = 1 ∧
      ∀ j, 2 ≤ j → OMA.S_oeis_a135528.T (k + 1) j % 2 = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [hs0 0, hd, h01T, h00]
        all_goals omega
      · rw [hs1 0, hd, Nat.add_mod (OMA.S_oeis_a135528.T 0 2), h02, h01T]
        all_goals omega
      · intro j hj
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hs 0 (i + 1), hd, h0s (i + 1), h0s i, Nat.add_mod (Nat.nth Nat.Prime (i + 1)),
          hodd (i + 1) (by omega), hodd i (by omega)]
        all_goals omega
    | succ k ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [hs0 (k + 1), hd, Nat.add_mod (OMA.S_oeis_a135528.T (k + 1) 1), i1, i0]
        all_goals omega
      · rw [hs1 (k + 1), hd, Nat.add_mod (OMA.S_oeis_a135528.T (k + 1) 2), i2 2 le_rfl, i1]
        all_goals omega
      · intro j hj
        rw [hs (k + 1) j, hd, Nat.add_mod (OMA.S_oeis_a135528.T (k + 1) (j + 1)), i2 (j + 1) (by omega), i2 j hj]
        all_goals omega
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (key k').1
