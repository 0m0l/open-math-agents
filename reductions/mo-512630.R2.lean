import OMAStatements.S_mo_512630

/- Credit: @bigdegenenergy. The case q = 2 follows from factorial valuations;
   the case of odd prime q is left as the open remainder. -/

namespace OMA.R_mo_512630_R2

/-- The quadratic-root-of-unity case has the explicit bound `n < p`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → n < p → p.Prime →
    padicValNat p (∏ k ∈ Finset.Icc 1 (n * p), ∑ j ∈ Finset.range 2, k ^ j) = n

/-- The conjecture restricted to odd primes `q`. -/
def H2 : Prop :=
  ∀ n q : ℕ, 0 < n → q.Prime → 2 < q →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → q ∣ p - 1 →
      padicValNat p (∏ k ∈ Finset.Icc 1 (n * p), ∑ j ∈ Finset.range q, k ^ j) =
        n * (q - 1)

private lemma prod_add_one_eq_factorial (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (k + 1)) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]
    simpa only [Nat.succ_eq_add_one, Nat.factorial_succ, Nat.mul_comm]

lemma h1_proved : H1 := by
  intro n p _ hnp hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hs (k : ℕ) : (∑ j ∈ Finset.range 2, k ^ j) = k + 1 := by
    simp [Finset.sum_range_succ, Nat.add_comm]
  simp_rw [hs]
  rw [prod_add_one_eq_factorial, Nat.mul_comm n p,
    padicValNat_factorial_mul_add n hp1, padicValNat_factorial_mul n]
  rw [padicValNat.eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le_of_gt hnp)),
    Nat.zero_add]

theorem main : H1 → H2 → type_of% @OMA.S_mo_512630.main := by
  intro h1 h2 n q hn hq
  by_cases h : q = 2
  · subst q
    refine ⟨n + 1, ?_⟩
    intro p hp hprime _
    simpa using h1 n p hn hp hprime
  · exact h2 n q hn hq (lt_of_le_of_ne hq.two_le (Ne.symm h))

end OMA.R_mo_512630_R2
