import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2

/-! Each sender contributes at least one unit to the valuation at its recipient. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2_H2_R1

-- A shifted higher power of an odd prime has a nontrivial odd part.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 < e →
    let m := p ^ e + 1
    let q := (m / 2 ^ m.factorization 2).minFac
    q.Prime ∧ q ≠ 2

-- Bound the exponent only at primes that receive at least one contribution.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      1 < n.factorization p → ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) →
      let m := p ^ n.factorization p + 1
      n.factorization ((m / 2 ^ m.factorization 2).minFac) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2.H2 := by
  intro hodd hbound B
  obtain ⟨C, hC⟩ := hbound B
  refine ⟨C, ?_⟩
  intro n hn h3 hk hB
  let S := (n.primeFactors.erase 2).erase 3
  let T := S.filter (fun p => 1 < n.factorization p ∧
    ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let recp := fun p : ℕ =>
    let m := p ^ n.factorization p + 1
    (m / 2 ^ m.factorization 2).minFac
  change ∀ q : ℕ, (T.filter (fun p => recp p = q)).card ≤ C
  intro q
  let F := T.filter (fun p => recp p = q)
  change F.card ≤ C
  by_cases hempty : F.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  obtain ⟨a, ha⟩ := hempty
  obtain ⟨haT, heq⟩ := Finset.mem_filter.mp ha
  obtain ⟨haS, he, hmod⟩ := Finset.mem_filter.mp haT
  have hmem : ∀ p ∈ S, p ∈ n.primeFactors.erase 2 :=
    fun _ hp => Finset.mem_of_mem_erase hp
  have ha' := hmem a haS
  have hpair := hodd a (n.factorization a)
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ha'))
    (Finset.ne_of_mem_erase ha') he
  change (recp a).Prime ∧ recp a ≠ 2 at hpair
  have hcap : n.factorization (recp a) ≤ C := hC n hn h3 hk hB a haS he hmod
  change recp a = q at heq
  rw [heq] at hpair hcap
  have hsub : F ⊆ n.primeFactors := by
    intro p hp
    exact Finset.mem_of_mem_erase (hmem p (Finset.mem_filter.mp
      (Finset.mem_filter.mp hp).1).1)
  have hbal := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula hn
  have hv := congrArg (fun m : ℕ => m.factorization q) hbal
  have htwo : (2 : ℕ).factorization q = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two]
    simp [hpair.2]
  rw [Nat.factorization_prod (fun _ _ => by positivity),
    Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn.2.ne',
    Finsupp.add_apply, htwo, zero_add] at hv
  calc
    F.card = ∑ _p ∈ F, 1 := by simp
    _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization q := by
      apply Finset.sum_le_sum
      intro p hp
      apply (hpair.1.dvd_iff_one_le_factorization (by positivity)).mp
      have hrec : recp p = q := (Finset.mem_filter.mp hp).2
      let m := p ^ n.factorization p + 1
      have hd : recp p ∣ m :=
        (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m 2))
      simpa only [hrec, m, Nat.add_comm] using hd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q :=
      Finset.sum_le_sum_of_subset hsub
    _ = n.factorization q := hv
    _ ≤ C := hcap

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2_H2_R1
