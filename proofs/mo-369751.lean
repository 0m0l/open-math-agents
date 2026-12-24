import OMAStatements.S_mo_369751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hpU : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hpV : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  set A := ∏ p ∈ U \ V, p with hA
  set B := ∏ p ∈ V \ U, p with hB
  set C := ∏ p ∈ U ∩ V, p with hC
  have hUe : ∏ p ∈ U, p = C * A := (Finset.prod_inter_mul_prod_diff U V _).symm
  have hVe : ∏ p ∈ V, p = C * B := by
    rw [hC, Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_diff V U _).symm
  have hcop : Nat.Coprime A B := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp' := Finset.mem_sdiff.1 hp
    have hq' := Finset.mem_sdiff.1 hq
    have hne : p ≠ q := by
      rintro rfl
      exact hp'.2 hq'.1
    exact (Nat.coprime_primes (hpU p hp'.1) (hpV q hq'.1)).2 hne
  have hgcd : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = C := by
    rw [hUe, hVe, Nat.gcd_mul_left, hcop, mul_one]
  have hCpos : 0 < C := Finset.prod_pos fun p hp => (hpU p (Finset.mem_inter.1 hp).1).pos
  refine ⟨?_, hgcd.symm⟩
  rw [hgcd, hUe, hVe, symmDiff_def, Finset.sup_eq_union,
    Finset.prod_union disjoint_sdiff_sdiff]
  rw [show C * A * (C * B) = C ^ 2 * (A * B) by ring, Nat.mul_div_cancel_left _ (by positivity)]
