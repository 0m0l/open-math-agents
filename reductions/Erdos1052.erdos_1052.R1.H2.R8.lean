import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Reduction R8 of Erdos1052.erdos_1052.R1.H2

Parent H2: ∃ A, v₂(n) ≤ A for every unitary perfect n whose odd part is not squarefree.
Split by |S(n)| where S(n) = {odd primes p : p² ∣ n}:

* H1 — |S| = 1 (sole nonsimple odd prime). Contains 90 and Wall's fifth UPN.
* H2 — |S| ≥ 2. No known UPN here.

Proving both closes the parent via A = max(A₁, A₂).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R8

open Finset

/-- Bound v₂ on unitary perfect numbers with exactly one nonsimple odd prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card = 1 →
    padicValNat 2 n ≤ A

/-- Bound v₂ on unitary perfect numbers with at least two nonsimple odd primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card →
    padicValNat 2 n ≤ A

/-- If the odd part of n is not squarefree, some odd prime square divides n. -/
theorem exists_nonsimple_of_not_squarefree_odd {n : ℕ} (hpos : 0 < n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
  set m := n / 2 ^ padicValNat 2 n with hm
  have hdiv : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hm_mul : n = 2 ^ padicValNat 2 n * m := (Nat.mul_div_cancel' hdiv).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by
    intro h
    have : n = 0 := by rw [hm_mul, h, mul_zero]
    exact (ne_of_gt hpos) this
  have hm_not_two : ¬ 2 ∣ m := by
    have hv0 : padicValNat 2 m = 0 := by
      simpa [hm] using padicValNat.div_pow (p := 2) (a := padicValNat 2 n) (b := n) hdiv
    intro h2
    exact (dvd_iff_padicValNat_ne_zero hm0).1 h2 (by simp [hv0])
  have : ∃ p, Nat.Prime p ∧ p * p ∣ m := by
    have h : ¬ ∀ x, Nat.Prime x → ¬ x * x ∣ m := by
      simpa [Nat.squarefree_iff_prime_squarefree] using hnsq
    simpa [not_forall, Classical.not_imp] using h
  obtain ⟨p, hp, hpm⟩ := this
  have hpm' : p ^ 2 ∣ m := by rwa [pow_two]
  have hp2 : p ≠ 2 := fun h => by
    subst h
    exact hm_not_two (dvd_trans (dvd_pow_self (2 : ℕ) (by decide : 2 ≠ 0)) hpm')
  exact ⟨p, hp, hp2, hm_mul ▸ dvd_mul_of_dvd_right hpm' _⟩

theorem filter_nonsimple_nonempty {n : ℕ} (hpos : 0 < n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).Nonempty := by
  obtain ⟨p, hp, hp2, hpn⟩ := exists_nonsimple_of_not_squarefree_odd hpos hnsq
  refine ⟨p, mem_filter.2 ⟨?_, hp2, hpn⟩⟩
  exact Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpn, hpos.ne'⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hnsq => ?_⟩
  have hpos : 0 < n := hn.2
  have hne := filter_nonsimple_nonempty hpos hnsq
  have _hcard : 1 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card :=
    Finset.card_pos.2 hne
  by_cases hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card = 1
  · exact le_max_of_le_left (h1 n hn hc)
  · have : 2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card := by omega
    exact le_max_of_le_right (h2 n hn this)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R8
