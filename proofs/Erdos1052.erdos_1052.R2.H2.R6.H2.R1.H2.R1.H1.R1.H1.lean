import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H2.R1.H1.R1.H1: in u * prod (1 + p) = 2 * (2^a * c) * prod p over a
-- set S of primes, the primes p whose shift 1 + p is not a power of two and is divisible by no member of S
-- number at most log_3 c.

/-!
For such a prime `p` the odd part `m p` of `1 + p` is odd, different from `1` and positive, hence at least `3`.
So `3 ^ k ≤ ∏ m p` over the `k` primes of the filter. That product divides `∏ (1 + p)`, which divides
`2 ^ (a + 1) * (∏ p) * c`; it is coprime to `2` and to every member of `S`, so it divides `c` and is at most `c`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1.H1 := by
  intro a c u S hc hS heq
  set F := S.filter (fun p => (∀ r ∈ S, ¬r ∣ 1+p) ∧ ordCompl[2] (1+p) ≠ 1) with hF
  have hm3 : ∀ p ∈ F, 3 ≤ ordCompl[2] (1 + p) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.2
    have h0 : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega)
    have h2 : ¬ 2 ∣ ordCompl[2] (1 + p) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  have hle : 3 ^ F.card ≤ ∏ p ∈ F, ordCompl[2] (1 + p) := Finset.pow_card_le_prod F _ 3 hm3
  have hdvd : (∏ p ∈ F, ordCompl[2] (1 + p)) ∣ 2 ^ (a + 1) * (∏ p ∈ S, p) * c := by
    have h1 : (∏ p ∈ F, ordCompl[2] (1 + p)) ∣ ∏ p ∈ F, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1 + p) 2)
    have h2 : (∏ p ∈ F, (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have h3 : (∏ p ∈ S, (1 + p)) ∣ 2 ^ (a + 1) * (∏ p ∈ S, p) * c := by
      refine ⟨u, ?_⟩
      rw [mul_comm _ u, heq]
      ring
    exact h1.trans (h2.trans h3)
  have hcop : Nat.Coprime (∏ p ∈ F, ordCompl[2] (1 + p)) (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
    · apply Nat.Coprime.prod_right
      intro r hr
      have hr' := (Finset.mem_filter.mp hp).2.1 r hr
      exact ((Nat.Prime.coprime_iff_not_dvd (hS r hr)).mpr
        (fun h => hr' (h.trans (Nat.ordCompl_dvd _ _)))).symm
  have hfin := Nat.le_of_dvd hc (hcop.dvd_of_dvd_mul_left hdvd)
  omega
