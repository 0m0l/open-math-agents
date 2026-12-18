import OMAReductions.R_Erdos383_erdos_383_R1

-- Reduction Erdos383.erdos_383.R1.H2.R1 of step Erdos383.erdos_383.R1.H2
-- Credit: @Alewawa

/-! Count prime bases at a relaxed cutoff and bound the losses at the exact cutoff. -/

namespace OMA.R_Erdos383_erdos_383_R1_H2_R1

private def primeWindow (N X : ℕ) : Finset ℕ :=
  (Finset.Icc N X).filter Nat.Prime

open scoped Classical in
private noncomputable def relaxedPrimes (k m N X : ℕ) : Finset ℕ :=
  (primeWindow N X).filter fun p =>
    ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i →
      q ^ m ≤ p ^ (m + 1)

open scoped Classical in
private noncomputable def mediumPairs (k m N X : ℕ) : Finset (ℕ × ℕ) :=
  ((primeWindow N X).product (Finset.Icc 1 k)).filter fun pi =>
    ∃ q : ℕ, q.Prime ∧ q ∣ pi.1 ^ 2 + pi.2 ∧ pi.1 < q ∧
      q ^ m ≤ pi.1 ^ (m + 1)

/-- The relaxed cutoff keeps a positive proportion along arbitrarily large windows,
with a lower bound independent of the exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ m : ℕ, 0 < m → ∀ N X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (primeWindow N X).card < D * (relaxedPrimes k m N X).card

/-- The number of exceptional pairs per prime can be made arbitrarily small. -/
def H2 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ m : ℕ, 0 < m ∧
    ∀ N : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      D * (mediumPairs k m N X).card ≤ (primeWindow N X).card

theorem main : H1 → H2 → OMA.R_Erdos383_erdos_383_R1.H2 := by
  classical
  intro h1 h2
  unfold OMA.R_Erdos383_erdos_383_R1.H2
  intro k _ N
  obtain ⟨D, hD, hLower⟩ := h1 k
  obtain ⟨m, hm, hUpper⟩ := h2 k D hD
  obtain ⟨X₀, hX₀⟩ := hUpper N
  obtain ⟨X, hX, hMany⟩ := hLower m hm N X₀
  have hFew := hX₀ X hX
  have hExists : ∃ p ∈ relaxedPrimes k m N X,
      ∀ i ∈ Finset.Icc 1 k, (p, i) ∉ mediumPairs k m N X := by
    by_contra! hAll
    have hCard : (relaxedPrimes k m N X).card ≤ (mediumPairs k m N X).card := by
      apply Finset.card_le_card_of_surjOn Prod.fst
      intro p hp
      obtain ⟨i, _, hpi⟩ := hAll p hp
      exact ⟨(p, i), hpi, rfl⟩
    exact (not_le_of_gt hMany) ((Nat.mul_le_mul_left D hCard).trans hFew)
  obtain ⟨p, hp, hNoMedium⟩ := hExists
  have ⟨hpWindow, hpRelaxed⟩ := Finset.mem_filter.mp hp
  have ⟨hpBounds, hpPrime⟩ := Finset.mem_filter.mp hpWindow
  refine ⟨p, (Finset.mem_Icc.mp hpBounds).1, hpPrime, ?_⟩
  intro i hi q hq hDvd
  by_contra! hpq
  exact hNoMedium i hi
    (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpWindow, hi⟩,
        q, hq, hDvd, hpq, hpRelaxed i hi q hq hDvd⟩)

end OMA.R_Erdos383_erdos_383_R1_H2_R1
