import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1

/-! An odd prime congruent to two modulo three occurring in a successor
uses a prime factor of the core or a member of the squarefree part.
In the latter case its own successor uses a factor of three. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (c b : ℕ) (S : Finset ℕ), c ≠ 0 → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (p+1)) ∣ (2^b * c) * (∏ p ∈ S, p) →
    (S.filter (fun p => ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q % 3 = 2)).card ≤
      c.primeFactorsList.length + c.factorization 3 + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 3 = 1 ∧ p ∣ 2^a + 1 ∧
        ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q % 3 = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1.H1 := by
  intro budget residual c odd powerful outside
  obtain ⟨K, hK⟩ := residual c odd powerful outside
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have hc : c ≠ 0 := by obtain ⟨k, hk⟩ := odd; omega
  refine ⟨U.primeFactors.card + 1 + (c.primeFactorsList.length + c.factorization 3 + 1) + K, ?_⟩
  intro a S ha hs hr hp E
  let B := S.filter (fun p => ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q % 3 = 2)
  let R := S.filter (fun p => p % 3 = 1 ∧ p ∣ 2^a + 1 ∧
    ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q % 3 = 1)
  have hdiv : (∏ p ∈ S, (p+1)) ∣ (2^(a+1) * c) * (∏ p ∈ S, p) := by
    rw [show 2^(a+1) * c = 2 * (2^a * c) by rw [pow_succ]; ring, ← E]
    exact dvd_mul_left _ _
  have hB := budget c (a+1) S hc (fun p h => (hp p h).1) hdiv
  have hR := hK a S ha hs hr hp E
  change R.card ≤ K at hR
  change B.card ≤ _ at hB
  have cover : S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ (2^a + 1) * U) ⊆
      ((U.primeFactors ∪ {3}) ∪ B) ∪ R := by
    intro p h
    obtain ⟨hS, hthree, hseed⟩ := Finset.mem_filter.mp h
    have prime := (hp p hS).1
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases prime.dvd_mul.mp hseed with hb | hu
    · by_cases heq : p = 3
      · exact Or.inl (Or.inl (Or.inr heq))
      by_cases bad : p ∈ B
      · exact Or.inl (Or.inr bad)
      apply Or.inr
      have hnd : ¬ 3 ∣ p := fun h => heq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h).symm
      refine Finset.mem_filter.mpr ⟨hS, by omega, hb, ?_⟩
      intro q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqnd : ¬ 3 ∣ q := by
        intro hd
        exact hthree (hd.trans (Nat.dvd_of_mem_primeFactors hq))
      by_contra! hf
      exact bad (Finset.mem_filter.mpr ⟨hS, q, hq, hf.1, by omega⟩)
    · exact Or.inl (Or.inl (Or.inl (Nat.mem_primeFactors.mpr ⟨prime,hu,hU⟩)))
  have h₁ := Finset.card_union_le U.primeFactors ({3} : Finset ℕ)
  have h₂ := Finset.card_union_le (U.primeFactors ∪ {3}) B
  have h₃ := Finset.card_union_le ((U.primeFactors ∪ {3}) ∪ B) R
  simp only [Finset.card_singleton] at h₁
  exact (Finset.card_le_card cover).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1
