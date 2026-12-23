import OMAReductions.R_mo_83435_R1

-- Step mo-83435.R1.H1: hypothesis H1 of reduction mo-83435.R1
-- Credit: @Stewasev
-- H1 := LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 1)
-- Proof: clear denominators (ℤ-independence suffices), exponentiate to a product of prime powers
-- equal to 1 in ℚ, then read off each exponent with the p-adic valuation.

open Finset

theorem mo83435_padic_prod_aux (p : ℕ) [Fact p.Prime] (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (z : ℕ → ℤ) (s : Finset ℕ) :
    padicValRat p (∏ i ∈ s, ((q i : ℚ)) ^ (z i)) = ∑ i ∈ s, z i * padicValRat p (q i : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hqi : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    rw [prod_insert ha, sum_insert ha,
      padicValRat.mul (zpow_ne_zero _ (hqi a)) (prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hqi i)),
      padicValRat.zpow, ih]

theorem mo83435_key (s : Finset ℕ) (z : ℕ → ℤ)
    (h : ∑ i ∈ s, (z i : ℝ) * Real.log (Nat.nth Nat.Prime i : ℝ) = 0) : ∀ i ∈ s, z i = 0 := by
  have hpos : ∀ i, (0:ℝ) < (Nat.nth Nat.Prime i : ℝ) := fun i => by
    exact_mod_cast (Nat.prime_nth_prime i).pos
  have hprod : ∏ i ∈ s, ((Nat.nth Nat.Prime i : ℚ)) ^ (z i) = 1 := by
    have hlog : Real.log (∏ i ∈ s, ((Nat.nth Nat.Prime i : ℝ)) ^ (z i)) = 0 := by
      rw [Real.log_prod]
      · simpa [Real.log_zpow] using h
      · intro i _; exact (zpow_pos (hpos i) _).ne'
    have hp : 0 < ∏ i ∈ s, ((Nat.nth Nat.Prime i : ℝ)) ^ (z i) :=
      prod_pos fun i _ => zpow_pos (hpos i) _
    have h1 := Real.eq_one_of_pos_of_log_eq_zero hp hlog
    have h2 : ((∏ i ∈ s, ((Nat.nth Nat.Prime i : ℚ)) ^ (z i) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast; exact h1
    exact_mod_cast h2
  intro j hj
  have : Fact (Nat.nth Nat.Prime j).Prime := ⟨Nat.prime_nth_prime j⟩
  have hv := congrArg (padicValRat (Nat.nth Nat.Prime j)) hprod
  rw [mo83435_padic_prod_aux _ _ (fun i => (Nat.prime_nth_prime i).pos), padicValRat.one] at hv
  rw [sum_eq_single j] at hv
  · rw [padicValRat.self (Nat.prime_nth_prime j).one_lt] at hv
    simpa using hv
  · intro b _ hb
    have hne : Nat.nth Nat.Prime b ≠ Nat.nth Nat.Prime j := fun e =>
      hb (Nat.nth_injective Nat.infinite_setOfPred_prime e)
    rw [padicValRat.of_nat]
    have : padicValNat (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime b) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hne.symm ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime j) (Nat.prime_nth_prime b)).mp hd)
    simp [this]
  · intro h'; exact absurd hj h'

theorem OMA.solution : OMA.R_mo_83435_R1.H1 := by
  unfold OMA.R_mo_83435_R1.H1
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  rw [linearIndependent_iff']
  intro s g hg i hi
  apply mo83435_key s g _ i hi
  simpa [zsmul_eq_mul] using hg
