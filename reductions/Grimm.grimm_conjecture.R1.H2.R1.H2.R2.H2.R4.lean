import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-!
A four-row minimal Hall obstruction in the strict width-16 regime with
exactly three rows having at least three prime factors, counted with
multiplicity, must have two even rows of that type. This branch applies
at every height above the lower threshold.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R4

/-- Four selected rows with three heavy rows and at most one even heavy row. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)),
    let v (i : Fin k) := n + i.val
    let V := T.image v
    let heavy := V.filter fun t => 3 ≤ t.primeFactorsList.length
    let P (U : Finset (Fin k)) := U.biUnion fun i => (v i).primeFactors
    (P T).card + 1 = T.card → (∀ U ⊂ T, U.card ≤ (P U).card) →
    (∃ x z : ℕ, 34848 ≤ x ∧ x ≤ z ∧ (z-x)^2 < 16*x ∧
      (∀ i ∈ T, x ≤ v i ∧ v i ≤ z) ∧ T.card = 4 ∧ heavy.card = 3 ∧
      (heavy.filter fun t => t % 2 = 0).card ≤ 1) →
    T.card ≤ (P T).card

/-- The remaining Hall assertion after removing the even-row exclusion. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k),
    let v (i : Fin k) := n + i.val
    let V := T.image v
    let heavy := V.filter fun t => 3 ≤ t.primeFactorsList.length
    let P (U : Finset (Fin k)) := U.biUnion fun i => (v i).primeFactors
    (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
    n ≤ (k - 1) ^ (T.card - 1) →
    (P T).card + 1 = T.card →
    (∀ U ⊂ T, U.card ≤ (P U).card) →
    (∀ p ∈ P T, ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
    3 ≤ T.card →
    (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
      Function.Injective f ∧ (∀ p, f p ≠ m) ∧
        ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
          p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
            Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
    ¬(∃ x z : ℕ, 34848 ≤ x ∧ x ≤ z ∧ (z-x)^2 < 16*x ∧
      (∀ i ∈ T, x ≤ v i ∧ v i ≤ z) ∧ T.card = 4 ∧ heavy.card = 3 ∧
      (heavy.filter fun t => t % 2 = 0).card ≤ 1) →
    T.card ≤ (P T).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro small remaining n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch
  let v (i : Fin k) := n + i.val
  let heavy := (T.image v).filter fun t => 3 ≤ t.primeFactorsList.length
  by_cases parity : ∃ x z : ℕ, 34848 ≤ x ∧ x ≤ z ∧ (z-x)^2 < 16*x ∧
      (∀ i ∈ T, x ≤ v i ∧ v i ≤ z) ∧ T.card = 4 ∧ heavy.card = 3 ∧
      (heavy.filter fun t => t % 2 = 0).card ≤ 1
  · exact small n k T hdef hproper parity
  · exact remaining n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hmatch parity

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R4
