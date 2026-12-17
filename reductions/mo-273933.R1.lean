import OMAStatements.S_mo_273933

/- Reduction and finite verification credited to @bigdegenenergy. -/

namespace OMA.R_mo_273933_R1

/-- The finite range, with the exceptional index omitted. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 35 → n ≠ 6 →
    Squarefree (Nat.fib n / n.properDivisors.lcm Nat.fib)

/-- The open range, expressed without a quotient: the LCM of earlier Fibonacci
factors cannot be multiplied by a prime square and still divide `Nat.fib n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 36 ≤ n → ∀ p : ℕ, Nat.Prime p →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

/-- The finite check handles the small indices. For the rest, a prime square in
 the quotient would multiply the LCM to give a divisor forbidden by `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_273933.main := by
  intro hsmall hlarge n hn hne
  change Squarefree (Nat.fib n / n.properDivisors.lcm Nat.fib)
  by_cases hle : n ≤ 35
  · exact hsmall n hn hle hne
  · have hd : n.properDivisors.lcm Nat.fib ∣ Nat.fib n := by
      apply Finset.lcm_dvd
      intro d hd
      exact Nat.isDvdSequence_fib d n (Nat.mem_properDivisors.mp hd).1
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hsq
    apply hlarge n (by omega) p hp
    obtain ⟨k, hk⟩ := hsq
    refine ⟨k, ?_⟩
    calc
      Nat.fib n = (Nat.fib n / n.properDivisors.lcm Nat.fib) *
          n.properDivisors.lcm Nat.fib := (Nat.div_mul_cancel hd).symm
      _ = (n.properDivisors.lcm Nat.fib * (p * p)) * k := by
        rw [hk]
        ac_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bounded_case : H1 := by
  intro n hn hle hne
  have hlo : 1 ≤ n := hn
  interval_cases n
  all_goals try contradiction
  all_goals
    simp only [Nat.properDivisors_ofNat, Finset.lcm_empty, Finset.lcm_insert,
      Finset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm]
    norm_num <;> decide +kernel

end OMA.R_mo_273933_R1
