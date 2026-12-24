import OMAStatements.S_mo_51672
import Mathlib

open OMA.S_mo_51672

private lemma two_mul_dimA (g : ℕ) : 2 * dimA g = g * (g + 1) := by
  unfold dimA
  have hev : 2 ∣ g * (g + 1) := by
    rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' hev

theorem OMA.solution : type_of% @OMA.S_mo_51672.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Splitting dimension deficit g_1 * g_2
    intro g₁ g₂ h1 h2
    have h12 := two_mul_dimA (g₁ + g₂)
    have h1' := two_mul_dimA g₁
    have h2' := two_mul_dimA g₂
    have heq : 2 * dimA (g₁ + g₂) = 2 * (dimA g₁ + dimA g₂ + g₁ * g₂) := by linarith
    refine ⟨by omega, by nlinarith⟩
  · -- 2. General partition dimension deficit
    intro ι S p hcard hp
    classical
    have htot : 2 * dimA (∑ i ∈ S, p i) = (∑ i ∈ S, p i) ^ 2 + ∑ i ∈ S, p i := by rw [two_mul_dimA, sq]; ring
    have hsum : 2 * ∑ i ∈ S, dimA (p i) = ∑ i ∈ S, (p i) ^ 2 + ∑ i ∈ S, p i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := two_mul_dimA (p i); linarith
    have hsq_lt : ∑ i ∈ S, (p i) ^ 2 < (∑ i ∈ S, p i) ^ 2 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hsub : ({a, b} : Finset ι) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · exact (Finset.mem_singleton.mp hx) ▸ hb
      have hle_sum : ∑ i ∈ S, p i ^ 2 + 2 * (p a * p b) ≤ (∑ i ∈ S, p i) ^ 2 := by
        have hS : (∑ i ∈ S, p i) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, p i * p j := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
        rw [hS]
        have hdiag : ∑ i ∈ S, p i ^ 2 = ∑ i ∈ S, p i * p i := by
          refine Finset.sum_congr rfl fun i _ ↦ sq _
        rw [hdiag]
        have hsplit : ∑ i ∈ S, ∑ j ∈ S, p i * p j =
            (∑ i ∈ S, p i * p i) + ∑ i ∈ S, ∑ j ∈ S.erase i, p i * p j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.add_sum_erase S (fun j ↦ p i * p j) hi]
        rw [hsplit]
        have hab_term : p a * p b ≤ ∑ j ∈ S.erase a, p a * p j :=
          Finset.single_le_sum (f := fun j ↦ p a * p j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
        have hba_term : p b * p a ≤ ∑ j ∈ S.erase b, p b * p j :=
          Finset.single_le_sum (f := fun j ↦ p b * p j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hab, ha⟩)
        have hoff : ∑ i ∈ ({a, b} : Finset ι), ∑ j ∈ S.erase i, p i * p j ≤
            ∑ i ∈ S, ∑ j ∈ S.erase i, p i * p j :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_pair hab] at hoff
        linarith
      have hpos : 0 < p a * p b := mul_pos (by have := hp a ha; omega) (by have := hp b hb; omega)
      omega
    have hle : ∑ i ∈ S, dimA (p i) < dimA (∑ i ∈ S, p i) := by omega
    refine ⟨by rw [Nat.mul_sub]; omega, hle⟩
  · -- 3. Product theta divisor vanishes to order >= 2 on Θ₁ × Θ₂ (fderiv = 0)
    intro V₁ V₂ _ _ _ _ f g x₁ x₂ hf hg hfx hgx
    have hf1 : HasFDerivAt (fun p : V₁ × V₂ ↦ f p.1)
        ((fderiv ℂ f x₁).comp (ContinuousLinearMap.fst ℂ V₁ V₂)) (x₁, x₂) :=
      hf.hasFDerivAt.comp (x₁, x₂) (ContinuousLinearMap.fst ℂ V₁ V₂).hasFDerivAt
    have hg2 : HasFDerivAt (fun p : V₁ × V₂ ↦ g p.2)
        ((fderiv ℂ g x₂).comp (ContinuousLinearMap.snd ℂ V₁ V₂)) (x₁, x₂) :=
      hg.hasFDerivAt.comp (x₁, x₂) (ContinuousLinearMap.snd ℂ V₁ V₂).hasFDerivAt
    have hmul := hf1.mul hg2
    have h0 := hmul.fderiv
    change fderiv ℂ ((fun p : V₁ × V₂ ↦ f p.1) * fun p : V₁ × V₂ ↦ g p.2) (x₁, x₂) = 0
    rw [h0]; ext v <;> simp [hfx, hgx]
  · -- 4. Minimal and maximal codimension of product loci, and codim-1 Sing(Θ)
    intro g g₁ g₂ hg h1 h2 hsum
    have hprod : g₁ + g₂ ≤ g₁ * g₂ + 1 := by
      have hnn : (0 : ℤ) ≤ ((g₁ : ℤ) - 1) * ((g₂ : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      have : (g₁ : ℤ) + (g₂ : ℤ) ≤ (g₁ : ℤ) * (g₂ : ℤ) + 1 := by linarith
      exact_mod_cast this
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hg_d := two_mul_dimA g
    have h1_d : dimA 1 = 1 := by decide
    have h2 : 2 * (g * (g - 1) / 2) = g * (g - 1) := by
      have hev : 2 ∣ g * (g - 1) := by
        rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by cases k with | zero => simp | succ m => simp [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring⟩
        · exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
      exact Nat.mul_div_cancel' hev
    rw [h1_d, mul_one]
    have hmul : g * (g + 1) = 2 * g + g * (g - 1) := by
      cases g with
      | zero => omega
      | succ m => simp; ring
    omega
