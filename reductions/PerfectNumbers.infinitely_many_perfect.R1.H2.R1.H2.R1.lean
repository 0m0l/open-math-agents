import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1

/-! Sieve odd prime exponents in a dyadic interval. Removing factors through
the fourth root leaves at most three distinct factors, so the correction
for multiple counting terminates at triples, even for repeated powers. -/

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1

open Finset

/-- A first moment estimate allowing a five percent excess. -/
def H1 : Prop :=
  let block := fun N : ℕ => (Ioc N (2 * N)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
    ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
  let small := fun p : ℕ => (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  let hits := fun N j : ℕ => ∑ p ∈ block N, (small p).card.choose j
  ∃ B : ℕ, ∀ N ≥ B, 20 * hits N 1 ≤ 21 * (block N).card

/-- On arbitrarily late blocks, pair incidences net of triples
recover more than the permitted excess. -/
def H2 : Prop :=
  let block := fun N : ℕ => (Ioc N (2 * N)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
    ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
  let small := fun p : ℕ => (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  let hits := fun N j : ℕ => ∑ p ∈ block N, (small p).card.choose j
  ∀ B : ℕ, ∃ N ≥ B, (block N).card + 20 * hits N 3 < 20 * hits N 2

lemma bound (p : ℕ) (hpos : 0 < mersenne p)
    (hrough : ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4) :
    ((mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p).card ≤ 3 := by
  let small := fun p : ℕ => (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  change (small p).card ≤ 3
  have sub : small p ⊆ (mersenne p).primeFactors := filter_subset _ _
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) sub)
    (Nat.prod_primeFactors_dvd (mersenne p))
  by_contra! h
  have ne : (small p).Nonempty := card_pos.mp (by omega)
  have ht : (∏ _q ∈ small p, mersenne p) < ∏ q ∈ small p, q ^ 4 :=
    prod_lt_prod_of_nonempty (fun _ _ => hpos) (fun q hq => hrough q (sub hq)) ne
  rw [prod_const, prod_pow] at ht
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hpos h).trans'
    (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) 4))) ht

theorem main : H1 → H2 → OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1.H2 := by
  let block := fun N : ℕ => (Ioc N (2 * N)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
    ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
  let small := fun p : ℕ => (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  let hits := fun N j : ℕ => ∑ p ∈ block N, (small p).card.choose j
  rintro ⟨B, first⟩ corr
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨N, hN, hcorr⟩ := corr (max B a)
  have h₁ : 20 * hits N 1 ≤ 21 * (block N).card := first N (by omega)
  change (block N).card + 20 * hits N 3 < 20 * hits N 2 at hcorr
  have hs : ∃ p ∈ block N, (small p).card = 0 := by
    by_contra! h
    have he : (block N).card + hits N 2 = hits N 1 + hits N 3 := by
      unfold hits
      have hc : (block N).card = ∑ _p ∈ block N, (1 : ℕ) := by simp
      rw [hc]
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have lo := h p hp
      obtain ⟨_, _, _, hpos, hr⟩ := mem_filter.mp hp
      have hi : (small p).card ≤ 3 := bound p hpos hr
      have cases' : (small p).card = 1 ∨ (small p).card = 2 ∨ (small p).card = 3 := by omega
      rcases cases' with e | e | e <;> rw [e] <;> decide
    omega
  obtain ⟨p, hp, hz⟩ := hs
  obtain ⟨hint, hprime, hodd, hpos, _⟩ := mem_filter.mp hp
  refine ⟨p, ⟨hprime, Nat.odd_iff.mpr hodd, ?_⟩, lt_of_le_of_lt
    (le_trans (le_max_right B a) hN) (mem_Ioc.mp hint).1⟩
  intro q hq hsq _ _ hd
  have hm : q ∈ small p := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq, hd, hpos.ne'⟩, hsq⟩
  exact (card_pos.mpr ⟨q, hm⟩).ne' hz

end OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1
