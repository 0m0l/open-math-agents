import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-!
A selected row can use a prime when its chosen power is larger than the
selected diameter, or when removing that power leaves a cube. The prime
exponent choice is fixed across the selected rows. The residual retains
the other premises of the public parent.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R6

/-- Hall's condition for the cube-cofactor and large-power slice. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)),
    (∃ (x z : ℕ) (e : ℕ → ℕ), (z - x) ^ 3 < x ^ 2 ∧
      (∀ i ∈ T, x ≤ n + (i : ℕ) ∧ n + (i : ℕ) ≤ z) ∧
      (∀ i ∈ T, ∃ p : ℕ, p.Prime ∧ 0 < e p ∧
        ((∃ b : ℕ, n + (i : ℕ) = p ^ e p * b ^ 3) ∨
          (z - x < p ^ e p ∧ p ^ e p ∣ n + (i : ℕ))))) →
    T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

/-- The remaining Hall assertion outside the cube-cofactor and large-power slice. -/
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
      ¬ (∃ (x z : ℕ) (e : ℕ → ℕ), (z - x) ^ 3 < x ^ 2 ∧
        (∀ i ∈ T, x ≤ n + (i : ℕ) ∧ n + (i : ℕ) ≤ z) ∧
        (∀ i ∈ T, ∃ p : ℕ, p.Prime ∧ 0 < e p ∧
          ((∃ b : ℕ, n + (i : ℕ) = p ^ e p * b ^ 3) ∨
            (z - x < p ^ e p ∧ p ^ e p ∣ n + (i : ℕ))))) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  classical
  intro marked remaining n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch
  by_cases h : ∃ (x z : ℕ) (e : ℕ → ℕ), (z - x) ^ 3 < x ^ 2 ∧
      (∀ i ∈ T, x ≤ n + (i : ℕ) ∧ n + (i : ℕ) ≤ z) ∧
      (∀ i ∈ T, ∃ p : ℕ, p.Prime ∧ 0 < e p ∧
        ((∃ b : ℕ, n + (i : ℕ) = p ^ e p * b ^ 3) ∨
          (z - x < p ^ e p ∧ p ^ e p ∣ n + (i : ℕ))))
  · exact marked n k T h
  · exact remaining n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch h

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R6
