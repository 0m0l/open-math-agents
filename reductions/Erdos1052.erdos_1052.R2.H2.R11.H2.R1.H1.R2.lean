import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1

/-! Count the support primes whose shifts have a small odd prime divisor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2

/-- Each shift hit by a test prime consumes a copy of that prime in the
core or the squarefree product. Sum these valuation budgets over the test set. -/
def H1 : Prop :=
  ∀ (c a L : ℕ) (S P : Finset ℕ), 0 < c → 0 < L →
    (∀ r ∈ P, r.Prime ∧ r ≠ 2) → (∀ q ∈ S, q.Prime) →
    L * (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
    (S.filter (fun q => ∃ r ∈ P, r ∣ 1+q)).card ≤
      ∑ r ∈ P, (c.factorization r + 1)

/-- Only count support primes dividing the binary numerator whose shift
avoids every odd prime up to c+3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        (S.filter (fun q => q ∣ 2^a+1 ∧
          ∀ r ∈ Finset.Icc 3 (c+3), r.Prime → ¬ r ∣ 1+q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1.H1 := by
  classical
  intro budget rough c hc powerful exc
  intro K
  intro sieve
  obtain ⟨B, hb⟩ := rough c hc powerful exc sieve
  let P := (Finset.Icc 3 (c+3)).filter Nat.Prime
  have hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 := by
    intro r hr
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hr
    exact ⟨hp, by have := (Finset.mem_Icc.mp hi).1; omega⟩
  refine ⟨(2*c).primeFactors.card + (∑ r ∈ P, (c.factorization r + 1)) + B, ?_⟩
  intro a S ha hcard hsub hp bal
  let U := S.filter (fun q => ∃ r ∈ P, r ∣ 1+q)
  let V := S.filter (fun q => q ∣ 2^a+1 ∧
    ∀ r ∈ Finset.Icc 3 (c+3), r.Prime → ¬ r ∣ 1+q)
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  have hu := budget c a ((2^a+1)*K) S P hc.pos (by positivity) hP
    (fun q hq => (hp q hq).1) bal
  have hv := hb a S ha hcard hsub hp bal
  have cover : (2^a+1).primeFactors ⊆ ((2*c).primeFactors ∪ U) ∪ V := by
    intro q hq
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hcore : q ∣ 2*c
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨prime, hcore, Nat.mul_ne_zero (by decide) hc.pos.ne'⟩))
    have hprod := (hd.mul_right K).mul_right (∏ t ∈ S, (1+t))
    rw [bal] at hprod
    have hS : q ∈ S := by
      rcases prime.dvd_mul.mp hprod with h | h
      · rcases prime.dvd_mul.mp h with h | h
        · exact (hcore (dvd_mul_of_dvd_left h c)).elim
        rcases prime.dvd_mul.mp h with h | h
        · exact (hcore (dvd_mul_of_dvd_left (prime.dvd_of_dvd_pow h) c)).elim
        · exact (hcore (dvd_mul_of_dvd_right h 2)).elim
      · obtain ⟨t, ht, hqt⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
        rwa [(Nat.prime_dvd_prime_iff_eq prime (hp t ht).1).mp hqt]
    by_cases hit : ∃ r ∈ P, r ∣ 1+q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,hit⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,hd,fun r hr pr h =>
        hit ⟨r,Finset.mem_filter.mpr ⟨hr,pr⟩,h⟩⟩)
  have h₁ := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h₂ := Finset.card_union_le (2*c).primeFactors U
  change U.card ≤ _ at hu
  change V.card ≤ B at hv
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2
