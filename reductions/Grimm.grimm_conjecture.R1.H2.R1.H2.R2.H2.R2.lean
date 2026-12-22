import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-! Separate the strict-width bounds on minimal obstructions with exactly three heavy rows. -/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R2

def H1 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)),
  let v (i : Fin k) := n + (i : ℕ)
  let V := T.image v
  let P (U : Finset (Fin k)) := U.biUnion fun i => (v i).primeFactors
  (P T).card+1=T.card → (∀ U⊂T, U.card≤(P U).card) →
  (∃ x z : ℕ, 34848≤x ∧ x≤z ∧ (z-x)^2<16*x ∧
    (∀ i∈T, x≤v i ∧ v i≤z) ∧ (V.filter fun t => 3≤t.primeFactorsList.length).card=3 ∧
    (9<T.card ∨ 7<T.card ∧ ∀ p : ℕ, p.Prime → p^2∉V)) → T.card≤(P T).card

def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k),
  let v (i : Fin k) := n + (i : ℕ)
  let V := T.image v
  (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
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
  ¬(∃ x z : ℕ, 34848≤x ∧ x≤z ∧ (z-x)^2<16*x ∧
    (∀ i∈T, x≤v i ∧ v i≤z) ∧ (V.filter fun t => 3≤t.primeFactorsList.length).card=3 ∧
    (9<T.card ∨ 7<T.card ∧ ∀ p : ℕ, p.Prime → p^2∉V)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro hcap hrest n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hval
  let v (i : Fin k) := n + (i : ℕ)
  let V := T.image v
  by_cases hcase : ∃ x z : ℕ, 34848≤x ∧ x≤z ∧ (z-x)^2<16*x ∧
    (∀ i∈T, x≤v i ∧ v i≤z) ∧ (V.filter fun t => 3≤t.primeFactorsList.length).card=3 ∧
    (9<T.card ∨ 7<T.card ∧ ∀ p : ℕ, p.Prime → p^2∉V)
  · exact hcap n k T hdef hproper hcase
  · exact hrest n k hn hk hlcm hcomp T hsmooth hpow hdef hproper hrepeat hcard hval hcase

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R2
