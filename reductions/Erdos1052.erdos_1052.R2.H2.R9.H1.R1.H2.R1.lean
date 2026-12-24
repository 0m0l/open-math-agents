import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → c ≠ 3^7*11^2 → c ≠ 3^5*181^2 →
    ∃ K : ℕ, ∀ a : ℕ, a % 4 = 2 → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ K

def H2 : Prop :=
  ∀ c K : ℕ, Odd c →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1.H2 := by
  intro bound finite c hc hpow
  by_cases good : c ≠ 3^7*139^2 ∧ c ≠ 3^7*11^2 ∧ c ≠ 3^5*181^2
  · obtain ⟨K, hK⟩ := bound c hc hpow good.1 good.2.1 good.2.2
    apply (finite c K hc).subset
    rintro a ⟨hr, ha, S, hcard, hsub, hp, he⟩
    exact ⟨S, hK a hr.1 ha S hcard hsub hp he, fun p h => (hp p h).1.pos, he⟩
  · apply Set.finite_empty.subset
    rintro a ⟨hr, _⟩
    exact (good hr.2).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H2_R1
