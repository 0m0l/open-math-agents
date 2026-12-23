import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1
-- Credit: @para1lel

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1

open scoped BigOperators Classical

/-- Every Mersenne-bottom prime chain lies in a steep, arithmetically restricted range. -/
def H1 : Prop := ∀ j o s : ℕ, 0 < j → 1260 ∣ j → o+1 = 2^j →
    (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → (2^e*o+1).Prime) →
    7 * (s+28) < j ∧ 5040 ∣ j ∧
            (∀ v : ℕ, 2^v ≤ s+29 → 2^v ∣ j) ∧
            (s+28 ≥ 78 → 1713872160 ∣ j)

/-- It suffices to bound only witnesses in that range. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1 ∧
          ∃ j : ℕ, o+1 = 2^j ∧ (j+1).Prime ∧ 1260 ∣ j ∧ s ≤ j ∧ 7 * (s+28) < j ∧ 5040 ∣ j ∧
            (∀ v : ℕ, 2^v ≤ s+29 → 2^v ∣ j) ∧
            (s+28 ≥ 78 → 1713872160 ∣ j))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro sieve residual c hc hfac
  obtain ⟨M,K,hK⟩ := residual c hc hfac
  refine ⟨M,K,?_⟩
  intro a S b u ha ht hcard hsub hp heq
  specialize hK a S ha ht hcard hsub hp heq
  refine le_trans (Finset.card_le_card ?_) hK
  intro q hq
  obtain ⟨hq,hd,s,o,hodd,hform,hval,hlarge,hdiv,hrun,hoc,j,hj,hpJ,hdJ,hsJ⟩ := Finset.mem_filter.mp hq
  have hjpos : 0 < j := by have := hpJ.two_le; omega
  exact Finset.mem_filter.mpr ⟨hq,hd,s,o,hodd,hform,hval,hlarge,hdiv,hrun,hoc,j,hj,hpJ,hdJ,hsJ,
    sieve j o s hjpos hdJ hj (fun e he he' => (hp _ (hrun e he he')).1)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
