import OMAReductions.R_oeis_a054408_R1

-- Reduction oeis-a054408.R1.H2.R1 of step oeis-a054408.R1.H2
-- Credit: @para1lel
-- The singleton deficit criterion was observed by @lania980 (desk note 1013550).

namespace OMA.R_oeis_a054408_R1_H2_R1

open OMA.S_oeis_a054408

/-- The slack between the greedy prefix sum and the next quadratic benchmark is unbounded. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ b : ℕ, ∃ n : ℕ, b + 2 ≤ n ∧
  partialSum a n + 2*b < 1 + n*(n+1)

/-- A finite set of omitted even values raises the minimum possible prefix sum. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ n : ℕ, 2 ≤ n → ∀ F : Finset ℕ,
  F ⊆ Finset.Icc 1 (n-1) → (∀ j ∈ F, ∀ i ∈ Finset.Icc 1 n, a i ≠ 2*j) →
  1 + (n-1+F.card)*(n-1+F.card+1) ≤ partialSum a n + 2*(∑ j ∈ F, j)

theorem main : H1 → H2 → OMA.R_oeis_a054408_R1.H2 := by
  intro hc hf a ha k he hk
  obtain ⟨b,hb⟩ := he
  obtain ⟨n,hn,hs⟩ := hc a ha b
  by_contra! hmiss
  have holes : ∀ j ∈ ({b} : Finset ℕ), ∀ i ∈ Finset.Icc 1 n, a i ≠ 2*j := by
    intro j hj i hi
    rw [Finset.mem_singleton.mp hj]
    have h := hmiss i (Finset.mem_Icc.mp hi).1
    omega
  have sub : ({b} : Finset ℕ) ⊆ Finset.Icc 1 (n-1) := by
    simpa only [Finset.singleton_subset_iff, Finset.mem_Icc] using
      (show 1 ≤ b ∧ b ≤ n-1 by omega)
  have h := hf a ha n (by omega) {b} sub holes
  simp only [Finset.card_singleton, Finset.sum_singleton, Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  omega

end OMA.R_oeis_a054408_R1_H2_R1
