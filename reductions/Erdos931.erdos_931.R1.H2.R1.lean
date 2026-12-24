import OMAReductions.R_Erdos931_erdos_931_R1
import Mathlib

-- Reduction Erdos931.erdos_931.R1.H2.R1 of step Erdos931.erdos_931.R1.H2
-- Credit: @EN1AK

/-!
The first hypothesis isolates the uniform bound on the initial point of the
first block.  The second is the Størmer-type finiteness theorem for one block
with a prescribed finite prime support.  Once the first block is fixed, its
prime support is fixed too, so the possible second initial points form a finite
set.  A finite union over the possible first initial points proves the target.
-/

namespace OMA.R_Erdos931_erdos_931_R1_H2_R1

open Finset

/-- A uniform bound for the initial point of the first block. -/
def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → ∃ B : ℕ,
    ∀ n₁ n₂ : ℕ, n₁ + k₁ ≤ n₂ →
      (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors.card → n₁ ≤ B

/-- Størmer finiteness for a block with prescribed prime support. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 3 ≤ k →
    {n : ℕ | (∏ j ∈ Icc 1 k, (n + j)).primeFactors = S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1.H2 := by
  intro h₁ h₂ k₁ k₂ hk₂ hk₁
  obtain ⟨B, hB⟩ := h₁ k₁ k₂ hk₂ hk₁
  let F : ℕ → Set (ℕ × ℕ) := fun n₁ =>
    (fun n₂ => (n₁, n₂)) '' {n₂ |
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors =
        (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors}
  have hF (n₁ : ℕ) : (F n₁).Finite := by
    exact (h₂ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors k₂ hk₂).image _
  have hU : (⋃ n₁ ∈ Set.Iic B, F n₁).Finite :=
    (Set.finite_Iic B).biUnion (fun n₁ _ => hF n₁)
  apply hU.subset
  rintro ⟨n₁, n₂⟩ ⟨hsep, heq, hcard⟩
  have hn₁ : n₁ ≤ B := hB n₁ n₂ hsep heq hcard
  simp only [Set.mem_iUnion, Set.mem_Iic, F, Set.mem_image, Set.mem_setOf_eq]
  exact ⟨n₁, hn₁, n₂, heq.symm, rfl⟩

end OMA.R_Erdos931_erdos_931_R1_H2_R1
