import OMAReductions.R_oeis_a110673_R1

namespace OMA.R_oeis_a110673_R1_H2_R2

open OMA.S_oeis_a110673

def H1 : Prop :=
  ∀ num : ℕ, 500 < num → num ≤ 10000 → Even num →
    ∃ offset : ℕ, offset ≤ 73 ∧ offset.Prime ∧ ((num - offset).Prime ∨ (num + offset).Prime)

def H2 : Prop :=
  ∀ num : ℕ, 10000 < num → Even num → ∃ bound : ℕ,
    let survivors := (Finset.Icc 2 bound).filter fun value =>
      (Nat.dist num value).Prime ∧ value < value.minFac ^ 3
    (survivors.filter fun value => (value / value.minFac).Prime).card < survivors.card

theorem cofactor_prime {value : ℕ} (large : 2 ≤ value) (rough : value < value.minFac ^ 3)
    (composite : ¬ value.Prime) : (value / value.minFac).Prime := by
  let rest := value / value.minFac
  have product : value.minFac * rest = value := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have factorPrime := Nat.minFac_prime (show value ≠ 1 by omega)
  have lower : 2 ≤ rest := factorPrime.two_le.trans (Nat.minFac_le_div (by omega) composite)
  have divides : rest ∣ value := ⟨value.minFac, by rw [Nat.mul_comm]; exact product.symm⟩
  have least : value.minFac ≤ rest.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show rest ≠ 1 by omega)).two_le ((Nat.minFac_dvd _).trans divides)
  change rest.Prime
  by_contra notPrime
  have small : value.minFac ^ 2 ≤ rest :=
    (Nat.pow_le_pow_left least 2).trans (Nat.minFac_sq_le_self (by omega) notPrime)
  apply (not_le.mpr rough)
  rw [pow_succ, Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ small).trans_eq product

theorem count_of_tail (tail : ∀ num : ℕ, 10000 < num → IsTerm num → Odd num) : H2 := by
  intro num large even
  have represented : ∃ value : ℕ, value.Prime ∧ (Nat.dist num value).Prime := by
    by_contra missing
    apply (Nat.not_even_iff_odd.mpr (tail num large ⟨by omega, ?_, ?_⟩)) even
    · rintro ⟨left, right, leftPrime, rightPrime, eq⟩
      exact missing ⟨left, leftPrime, by rwa [show Nat.dist num left = right by unfold Nat.dist; omega]⟩
    · rintro ⟨left, right, leftPrime, rightPrime, eq⟩
      exact missing ⟨left, leftPrime, by rwa [show Nat.dist num left = right by unfold Nat.dist; omega]⟩
  obtain ⟨value, prime, dist⟩ := represented
  refine ⟨value, Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨value, ?_, ?_⟩)⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.two_le, le_rfl⟩, dist, ?_⟩
    rw [prime.minFac_eq]
    exact lt_self_pow₀ prime.one_lt (by decide : 1 < (3 : ℕ))
  · simpa only [prime.minFac_eq, Nat.div_self prime.pos] using Nat.not_prime_one

theorem main : H1 → H2 → OMA.R_oeis_a110673_R1.H2 := by
  intro finite tail num large term
  rcases Nat.even_or_odd num with even | odd
  · exfalso
    by_cases small : num ≤ 10000
    · obtain ⟨offset, bound, prime, minus | plus⟩ := finite num large small even
      · exact term.2.1 ⟨offset, num - offset, prime, minus, by omega⟩
      · exact term.2.2 ⟨num + offset, offset, plus, prime, by omega⟩
    obtain ⟨bound, count⟩ := tail num (by omega) even
    apply (not_le.mpr count)
    apply Finset.card_le_card
    intro value member
    refine Finset.mem_filter.mpr ⟨member, ?_⟩
    obtain ⟨interval, distance, rough⟩ := Finset.mem_filter.mp member
    apply cofactor_prime (Finset.mem_Icc.mp interval).1 rough
    intro prime
    unfold Nat.dist at distance
    by_cases order : num ≤ value
    · exact term.2.2 ⟨value, num - value + (value - num), prime, distance, by omega⟩
    · exact term.2.1 ⟨value, num - value + (value - num), prime, distance, by omega⟩
  · exact odd

end OMA.R_oeis_a110673_R1_H2_R2
