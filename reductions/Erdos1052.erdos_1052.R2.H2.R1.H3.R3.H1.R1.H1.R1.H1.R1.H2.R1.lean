import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

-- Reduction for the even-exponent primitive prime bound in Erdős 1052.
-- Credit: @mstefanec77

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

/-- For any fixed odd d, uniformly bound support primes p for which
p + 1 shares a factor with d * c. Each prime in c contributes its
multiplicity, and each remaining prime in d contributes at most one. -/
def H1 : Prop :=
  ∀ a c u d : ℕ, ∀ S : Finset ℕ,
    Odd c → Odd d → u ≠ 0 → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
    u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
    (S.filter (fun p => ¬ Nat.Coprime (1 + p) (d * c))).card ≤
      (∑ q ∈ c.primeFactors, c.factorization q) + d.primeFactors.card

/-- Only primitive p for which p + 1 avoids the primes of 15 * c remain. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      (∀ p ∈ T, p % 4 = 1 ∧ (1 + p).factorization 2 = 1) →
      (T.filter (fun p => Nat.Coprime (1 + p) (15 * c))).card ≤ M2

theorem shifted_prime_budget {a c u q : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hu : u ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime)
    (hbalance : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    u.factorization q + (S.filter (fun p => q ∣ 1 + p)).card ≤
      c.factorization q + (if q ∈ S then 1 else 0) := by
  classical
  have hshift0 : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hp0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hsum : (S.filter (fun p => q ∣ 1 + p)).card ≤
      ∑ p ∈ S, (1 + p).factorization q := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hd : q ∣ 1 + p
    · simpa [hd] using (hq.dvd_iff_one_le_factorization (hshift0 p hp)).mp hd
    · simp [hd]
  have hright : (∏ p ∈ S, p).factorization q = (if q ∈ S then 1 else 0) := by
    rw [Nat.factorization_prod_apply hp0]
    calc
      ∑ p ∈ S, p.factorization q = ∑ p ∈ S, (if p = q then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(hS p hp).factorization, Finsupp.single_apply]
      _ = _ := by simp
  have htwo : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have htwoPow : ¬ q ∣ 2 ^ (a + 1) := fun hd => htwo (hq.dvd_of_dvd_pow hd)
  rw [show 2 * (2 ^ a * c) = 2 ^ (a+1) * c by rw [pow_succ]; ac_rfl] at hbalance
  have hval := congrArg (fun n : ℕ => n.factorization q) hbalance
  rw [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr hshift0),
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hc)
      (Finset.prod_ne_zero_iff.mpr hp0),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hc,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd htwoPow,
    Nat.factorization_prod_apply hshift0, hright] at hval
  omega

theorem fixed_odd_divisors : H1 := by
  classical
  intro a c u d S hc hd hu hS hbal
  let parents := fun q => S.filter (fun p => q ∣ 1 + p)
  let extra := d.primeFactors.filter (fun q => ¬ q ∣ c)
  have not_two {q n : ℕ} (hn : Odd n) (hqn : q ∣ n) : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hn
    omega
  have cap (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
      (parents q).card ≤ c.factorization q + (if q ∈ S then 1 else 0) := by
    have h := shifted_prime_budget hc.pos.ne' hu hq hq2 (fun p hp => (hS p hp).1) hbal
    change (S.filter (fun p => q ∣ 1 + p)).card ≤ _
    omega
  have cover : S.filter (fun p => ¬ Nat.Coprime (1 + p) (d * c)) ⊆
      c.primeFactors.biUnion parents ∪ extra.biUnion parents := by
    intro p hp
    obtain ⟨hpS, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hshift, hdc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpq : p ∈ parents q := Finset.mem_filter.mpr ⟨hpS, hshift⟩
    by_cases hqc : q ∣ c
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, hq.mem_primeFactors hqc hc.pos.ne', hpq⟩)
    · have hqd := (hq.dvd_mul.mp hdc).resolve_right hqc
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq.mem_primeFactors hqd hd.pos.ne', hqc⟩, hpq⟩)
  have core_bound : (c.primeFactors.biUnion parents).card ≤
      ∑ q ∈ c.primeFactors, c.factorization q := by
    apply Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro q hq
    have hqc := Nat.dvd_of_mem_primeFactors hq
    have hnotS : q ∉ S := fun hm => (hS q hm).2 hqc
    simpa [hnotS] using cap q (Nat.prime_of_mem_primeFactors hq) (not_two hc hqc)
  have extra_bound : (extra.biUnion parents).card ≤ d.primeFactors.card := by
    calc
      (extra.biUnion parents).card ≤ ∑ q ∈ extra, (parents q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ extra, 1 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqd, hqc⟩ := Finset.mem_filter.mp hq
        have h := cap q (Nat.prime_of_mem_primeFactors hqd) (not_two hd (Nat.dvd_of_mem_primeFactors hqd))
        rw [Nat.factorization_eq_zero_of_not_dvd hqc] at h
        split_ifs at h <;> omega
      _ = extra.card := by simp
      _ ≤ d.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add core_bound extra_bound))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hcost hrest c hc hpower hcard h225
  obtain ⟨K, hK⟩ := hrest c hc hpower hcard h225
  refine ⟨K + ((∑ q ∈ c.primeFactors, c.factorization q) + 2), ?_⟩
  intro a S b u T ha he hs hr hp hbal hb hprod hpow hmod
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hSc (p : ℕ) (hpS : p ∈ S) : p.Prime ∧ ¬ p ∣ c :=
    ⟨(hp p hpS).1, fun h => (hp p hpS).2 (dvd_mul_of_dvd_right h _)⟩
  have hbad := hcost a c u 15 S hc (by decide) hu hSc hbal
  have h15 : (15 : ℕ).primeFactors.card = 2 := by
    rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 5 by decide).primeFactors]
    decide
  rw [h15] at hbad
  have hgood := hK a S ha he hs hr hp hbal hb hprod hpow hmod
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have cover : T ⊆ T.filter (fun p => Nat.Coprime (1 + p) (15 * c)) ∪
      S.filter (fun p => ¬ Nat.Coprime (1 + p) (15 * c)) := by
    intro p hpT
    by_cases h : Nat.Coprime (1 + p) (15 * c)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTS hpT, h⟩)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hgood hbad))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R1
