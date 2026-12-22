import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-! Split the remaining Grimm Hall problem at the verified small-core range. -/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R1

/-- Minimal deficient families of size at most five in a selected span at most 141. -/
def H1 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      T.card ≤ 5 →
      (∀ i ∈ T, ∀ j ∈ T, Nat.dist (i : ℕ) (j : ℕ) ≤ 141) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

/-- The residual problem has at least six members or a selected span exceeding 141. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      (6 ≤ T.card ∨ ∃ i ∈ T, ∃ j ∈ T, 141 < Nat.dist (i : ℕ) (j : ℕ)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hsmall hremaining n k hn hk hbound hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch
  by_cases hc : T.card ≤ 5
  · by_cases hd : ∀ i ∈ T, ∀ j ∈ T, Nat.dist (i : ℕ) (j : ℕ) ≤ 141
    · exact hsmall n k hn hk hbound hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch hc hd
    · push_neg at hd
      exact hremaining n k hn hk hbound hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch (Or.inr hd)
  · have hc' : 6 ≤ T.card := by omega
    exact hremaining n k hn hk hbound hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch (Or.inl hc')

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R1
