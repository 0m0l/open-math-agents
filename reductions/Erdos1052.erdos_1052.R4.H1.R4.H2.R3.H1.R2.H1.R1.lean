import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2

/-! Count Mersenne prime divisors by the odd prime powers supplying them. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1

/-- A Mersenne prime other than three has odd order for the base two,
and minus one is a quadratic nonresidue modulo that prime. -/
def H1 : Prop :=
  ∀ q r e : ℕ, q.Prime → q ≠ 3 → (q + 1).primeFactors ⊆ {2} →
    q ∣ 1 + r ^ e → r ≠ 2 ∧ Odd e

/-- Bound the distinct Mersenne primes supplied by linear factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).biUnion
      (fun r => (1 + r).primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2}))).card ≤ A

/-- Bound the distinct Mersenne primes supplied by higher odd powers. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun r => r ≠ 2 ∧ Odd (n.factorization r) ∧
      3 ≤ n.factorization r)).biUnion (fun r =>
      (1 + r ^ n.factorization r).primeFactors.filter
        (fun q => (q + 1).primeFactors ⊆ {2}))).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2.H1 := by
  classical
  rintro h ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨1 + A + B, ?_⟩
  intro n hn
  let L := (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).biUnion
    (fun r => (1 + r).primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2}))
  let P := (n.primeFactors.filter (fun r => r ≠ 2 ∧ Odd (n.factorization r) ∧
    3 ≤ n.factorization r)).biUnion (fun r =>
    (1 + r ^ n.factorization r).primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2}))
  have cover : n.primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2}) ⊆
      ({3} : Finset ℕ) ∪ (L ∪ P) := by
    intro q hq
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hq
    by_cases heq : q = 3
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr heq)
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := (Nat.dvd_of_mem_primeFactors hm).trans (dvd_mul_left n 2)
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hd
    obtain ⟨r, hr, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hr2, ho⟩ := h q r _ hp heq hs hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩
    apply Finset.mem_union_right
    by_cases hlin : n.factorization r = 1
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hr2, hlin⟩,
        Finset.mem_filter.mpr ⟨by simpa [hlin] using hmem, hs⟩⟩
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      have hge : 3 ≤ n.factorization r := by obtain ⟨k, hk⟩ := ho; omega
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hr2, ho, hge⟩, Finset.mem_filter.mpr ⟨hmem, hs⟩⟩
  have hL : L.card ≤ A := hA n hn
  have hP : P.card ≤ B := hB n hn
  have hu := Finset.card_union_le L P
  have ht := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at ht
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1
