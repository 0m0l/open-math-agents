import OMAReductions.R_oeis_a238444_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a238444.R1.H2.R1 at A = 3.
  For every A ≤ 3, N = 3 gives primes = {5} in Ioc 3 6, and for p = 5 the only
  index i ∈ Icc 2 2 is i = 2 with (2! : ZMod 5) = 2 ≠ -1. Thus the filtered set
  is empty and 2 * 0 ≤ primes.card. The leftover is every A > 3.
-/

namespace OMA.R_oeis_a238444_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A : ℕ, A ≤ 3 → ∃ N ≥ A,
    let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
    2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1).card ≤
      primes.card

def H2 : Prop :=
  ∀ A : ℕ, 3 < A → ∃ N ≥ A,
    let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
    2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1).card ≤
      primes.card

theorem H1_holds : H1 := by
  intro A hA
  refine ⟨3, hA, ?_⟩
  dsimp only
  have hempty : (((Finset.Ioc 3 (2 * 3)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p).filter
      fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨⟨hlo, hhi⟩, hpr, hmod, h5⟩, i, hi, heq⟩ := hp
    have hp5 : p = 5 := by omega
    subst hp5
    rw [Finset.mem_Icc] at hi
    have hi2 : i = 2 := by omega
    subst hi2
    revert heq
    decide
  rw [hempty]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a238444_R1_H2_R1.H2 := by
  intro h1 h2 A
  rcases Nat.lt_or_ge 3 A with h | h
  · exact h2 A h
  · exact h1 A h

end OMA.R_oeis_a238444_R1_H2_R1_H2_R1
