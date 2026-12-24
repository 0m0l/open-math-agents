import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1

-- Credit: @NathanNT
open Finset

namespace PruneShifts

private lemma budget (c : ℕ) (hc : 0 < c) :
    (∑ r ∈ c.primeFactors, c.factorization r) ≤ c := by
  calc
    _ ≤ 2 ^ (∑ r ∈ c.primeFactors, c.factorization r) := (Nat.lt_two_pow_self).le
    _ = ∏ r ∈ c.primeFactors, 2 ^ c.factorization r := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ r ∈ c.primeFactors, r ^ c.factorization r := by
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr =>
        Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hr).two_le _)
    _ = c := Nat.prod_factorization_pow_eq_self hc.ne'

-- Extra occurrences of an odd prime must come from c.
private lemma count (c b : ℕ) (S : Finset ℕ) (hc : 0 < c) (pr : ∀ p ∈ S, p.Prime)
    (div : (∏ p ∈ S, (1 + p)) ∣ 2 ^ b * c * ∏ p ∈ S, p)
    (r : ℕ) (hr : r.Prime) :
    (S.filter (fun p => r ≠ 2 ∧ r ∣ 1 + p)).card ≤ c.factorization r + 1 := by
  by_cases ne : r = 2
  · simp [ne]
  have shifts : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have prod_ne : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (pr p h).ne_zero)
  have simple : (∏ p ∈ S, p).factorization r ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun p hp => (pr p hp).ne_zero)]
    rw [sum_congr rfl (g := fun p : ℕ => if p = r then 1 else 0) (by
      intro p hp
      rw [(pr p hp).factorization, Finsupp.single_apply])]
    by_cases h : r ∈ S <;> simp [h]
  calc
    _ = ∑ _p ∈ S.filter (fun p => r ≠ 2 ∧ r ∣ 1 + p), 1 := by simp
    _ ≤ ∑ p ∈ S.filter (fun p => r ≠ 2 ∧ r ∣ 1 + p), (1 + p).factorization r := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hs, _, hd⟩ := mem_filter.mp hp
      exact hr.factorization_pos_of_dvd (shifts p hs) hd
    _ ≤ ∑ p ∈ S, (1 + p).factorization r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∏ p ∈ S, (1 + p)).factorization r := (Nat.factorization_prod_apply shifts).symm
    _ ≤ (2 ^ b * c * ∏ p ∈ S, p).factorization r :=
      (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr shifts)
        (mul_ne_zero (by positivity) prod_ne)).mpr div r
    _ ≤ c.factorization r + 1 := by
      rw [Nat.factorization_mul (by positivity) prod_ne,
        Nat.factorization_mul (by positivity) hc.ne', Nat.prime_two.factorization_pow]
      simpa [Finsupp.single_apply, Ne.symm (show r ≠ 2 from ne)] using Nat.add_le_add_left simple (c.factorization r)

end PruneShifts

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1.H1 := by
  intro c b S hc pr div
  let A := fun r : ℕ => S.filter fun p => r ≠ 2 ∧ r ∣ 1 + p
  let keep := fun r : ℕ => if h : (A r).Nonempty then (A r).min' h else 0
  let bad := fun r : ℕ => (A r).erase (keep r)
  let D := c.primeFactors.biUnion bad
  have cost : D.card ≤ c := by
    refine card_biUnion_le.trans (le_trans (sum_le_sum ?_) (PruneShifts.budget c hc))
    intro r hr
    by_cases h : (A r).Nonempty
    · have kept : keep r ∈ A r := by
        simpa only [keep, dif_pos h] using min'_mem (A r) h
      have bound : (A r).card ≤ c.factorization r + 1 :=
        PruneShifts.count c b S hc pr div r (Nat.prime_of_mem_primeFactors hr)
      unfold bad
      rw [card_erase_of_mem kept]
      omega
    · simp [bad, not_nonempty_iff_eq_empty.mp h]
  refine ⟨S \ D, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card (show D ⊆ S by
      intro p hp
      obtain ⟨r, _, h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp (mem_of_mem_erase h)).1)
    omega
  · intro p hp q hq neq r hr hpr hqr
    by_contra ne
    have memp : p ∈ A r := mem_filter.mpr ⟨(mem_sdiff.mp hp).1, ne, hpr⟩
    have memq : q ∈ A r := mem_filter.mpr ⟨(mem_sdiff.mp hq).1, ne, hqr⟩
    have many : ¬ (A r).card ≤ 1 := fun h => neq (card_le_one.mp h p memp q memq)
    have bound : (A r).card ≤ c.factorization r + 1 := PruneShifts.count c b S hc pr div r hr
    have rc : r ∈ c.primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hr, ?_, hc.ne'⟩
      by_contra hd
      rw [Nat.factorization_eq_zero_of_not_dvd hd] at bound
      exact many bound
    have unique (x) (hx : x ∈ S \ D) (hxA : x ∈ A r) : x = keep r := by
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨r, rc, mem_erase.mpr ⟨hn, hxA⟩⟩)
    exact neq ((unique p hp memp).trans (unique q hq memq).symm)
