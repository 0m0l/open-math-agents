import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1

/-! Bound the support of the Cunningham divisors by covering it with the distinct
prime factors of successors of non-Mersenne support primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => 1 < (r + 1).primeFactors.card)).card ≤ M2

def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, (r + 1).primeFactors.card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 q e hq h5 he hqe hmod hsq
  obtain ⟨K, hK⟩ := h1 q e hq h5 he hqe hmod hsq
  obtain ⟨L, hL⟩ := h2 q e hq h5 he hqe hmod hsq
  refine ⟨K * L, ?_⟩
  intro a S
  dsimp only
  intro ha ho h3 h3a hres hc hsub hprime hbal
  let T := S.filter (fun r => 1 < (r + 1).primeFactors.card)
  have hT : T.card ≤ K := hK a S ha ho h3 h3a hres hc hsub hprime hbal
  have hcover : S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1) ⊆
      T.biUnion (fun r => (r + 1).primeFactors) := by
    intro p hp
    obtain ⟨hpS, r, hr, _, hd⟩ := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Icc.mp (hsub hpS)).1
    have hr3 := (Finset.mem_Icc.mp (hsub hr)).1
    have hpF := Nat.mem_primeFactors.mpr ⟨(hprime p hpS).1, hd, by omega⟩
    have hodd := ((hprime r hr).1.eq_two_or_odd).resolve_left (by omega)
    have htwo : 2 ∈ (r + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    have hpair : ({2, p} : Finset ℕ) ⊆ (r + 1).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact htwo
      · exact hpF
    have hcard := Finset.card_le_card hpair
    simp [show 2 ≠ p by omega] at hcard
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, by omega⟩, hpF⟩
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_biUnion_le_card_mul _ _ L (fun r hr =>
      hL a S ha ho h3 h3a hres hc hsub hprime hbal r (Finset.mem_filter.mp hr).1)).trans
      (Nat.mul_le_mul_right L hT))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1
