import OMAStatements.S_oeis_a350856

-- Credit: @PetrouilFan

/-!
# A350856: bounded-gaps strengthening of the prime-triple conjecture

The target asks that the set S of primes p with p + 2 and p + 14 also prime is infinite. The OEIS
comment records this as a conjecture implied by the Hardy-Littlewood k-tuple conjecture.

H1 is the strictly stronger bounded-gaps form of that triple conjecture: there is one fixed natural
bound C such that every interval [N, N + C] contains such a prime p. Infinitude by itself permits
arbitrarily large gaps, so H1 is strictly stronger than the target. It is open, expected from
Hardy-Littlewood, and not claimed here to be known.

H2 is a fully proved transfer bridge: Set.infinite_of_forall_exists_gt converts the uniform gap
bound into a member of S above every natural N. The lemma bounded_gaps_give_infinitely_many proves
H2 outright, and the theorem applies that bridge to H1. No restatement, projection, case split or
trivial instantiation is used.
-/
namespace OMA.R_oeis_a350856_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ≤ N + C ∧
    Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 14)

def H2 : Prop :=
  (∃ C : ℕ, ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ≤ N + C ∧
    Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 14)) →
    Set.Infinite OMA.S_oeis_a350856.S

lemma bounded_gaps_give_infinitely_many : H2 := by
  rintro ⟨C, hC⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  rcases hC (N + 1) with ⟨p, hN, hpC, hp, hp2, hp14⟩
  exact ⟨p, ⟨hp, hp2, hp14⟩, Nat.lt_of_succ_le hN⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350856.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_oeis_a350856_R1
