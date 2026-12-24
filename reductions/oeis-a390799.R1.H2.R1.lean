import OMAReductions.R_oeis_a390799_R1
import Mathlib

/-
  Every n with 40 < n ≤ 100 has an explicit representation
  n = x^4 + 2 y^2 + u^2 + 3 v^2 with the prime-root and practical-root
  constraints of A390799, so a n > 0. The leftover is the same positivity
  claim for every n > 100.
-/

namespace OMA.R_oeis_a390799_R1_H2_R1

open OMA.S_oeis_a390799

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem practical_1 : Finset.Icc 1 (2 * 1) ⊆ divisorSums (2 * 1) := by
  unfold divisorSums
  decide
private theorem practical_2 : Finset.Icc 1 (2 * 2) ⊆ divisorSums (2 * 2) := by
  unfold divisorSums
  decide
private theorem practical_3 : Finset.Icc 1 (2 * 3) ⊆ divisorSums (2 * 3) := by
  unfold divisorSums
  decide
private theorem practical_4 : Finset.Icc 1 (2 * 4) ⊆ divisorSums (2 * 4) := by
  unfold divisorSums
  decide
private theorem practical_6 : Finset.Icc 1 (2 * 6) ⊆ divisorSums (2 * 6) := by
  unfold divisorSums
  decide
private theorem practical_8 : Finset.Icc 1 (2 * 8) ⊆ divisorSums (2 * 8) := by
  unfold divisorSums
  decide
private theorem practical_9 : Finset.Icc 1 (2 * 9) ⊆ divisorSums (2 * 9) := by
  unfold divisorSums
  decide
private theorem practical_10 : Finset.Icc 1 (2 * 10) ⊆ divisorSums (2 * 10) := by
  unfold divisorSums
  decide

private theorem mem_prime_root {n k : ℕ} (hk : k * k ≤ n)
    (hp : k = 0 ∨ Nat.Prime (2 * k + 1)) :
    k ∈ (Finset.range (n.sqrt + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) := by
  refine Finset.mem_filter.mpr ⟨?_, hp⟩
  rw [Finset.mem_range]
  have : k ≤ n.sqrt := Nat.le_sqrt.mpr hk
  omega

private theorem mem_practical_root {n k : ℕ} (hk : k * k ≤ n)
    (hp : k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)) :
    k ∈ (Finset.range (n.sqrt + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)) := by
  refine Finset.mem_filter.mpr ⟨?_, hp⟩
  rw [Finset.mem_range]
  have : k ≤ n.sqrt := Nat.le_sqrt.mpr hk
  omega

private theorem pos_41 : 0 < a 41 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 41) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 41) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 41) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 41) (Or.inr practical_1)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 41 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 1), (6, 1)) ∈
      (((Finset.range (Nat.sqrt 41 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 41 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 41 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 41 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 41) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_42 : 0 < a 42 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 42) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 42) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 42) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 42) (Or.inr practical_1)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 42 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((1, 1), (6, 1)) ∈
      (((Finset.range (Nat.sqrt 42 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 42 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 42 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 42 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 42) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_43 : 0 < a 43 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 43) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 43) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 43) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 43) (Or.inr practical_3)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 43 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 0), (4, 3)) ∈
      (((Finset.range (Nat.sqrt 43 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 43 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 43 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 43 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 43) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_44 : 0 < a 44 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 44) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 44) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 3 * 3 ≤ 44) (Or.inr practical_3)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 44) (Or.inr practical_3)
  have hu0 : 3 ∈ ((Finset.range (Nat.sqrt 44 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 3 ≠ 0), hu⟩
  have hmem : ((0, 2), (3, 3)) ∈
      (((Finset.range (Nat.sqrt 44 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 44 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 44 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 44 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 44) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_45 : 0 < a 45 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 45) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 45) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 45) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 45) (Or.inr practical_3)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 45 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 1), (4, 3)) ∈
      (((Finset.range (Nat.sqrt 45 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 45 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 45 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 45 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 45) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_46 : 0 < a 46 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 46) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 46) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 1 * 1 ≤ 46) (Or.inr practical_1)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 46) (Or.inr practical_3)
  have hu0 : 1 ∈ ((Finset.range (Nat.sqrt 46 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 1 ≠ 0), hu⟩
  have hmem : ((0, 3), (1, 3)) ∈
      (((Finset.range (Nat.sqrt 46 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 46 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 46 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 46 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 46) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_47 : 0 < a 47 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 47) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 47) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 47) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 47) (Or.inr practical_1)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 47 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 2), (6, 1)) ∈
      (((Finset.range (Nat.sqrt 47 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 47 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 47 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 47 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 47) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_48 : 0 < a 48 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 48) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 48) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 48) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 48) (Or.inr practical_2)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 48 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 0), (6, 2)) ∈
      (((Finset.range (Nat.sqrt 48 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 48 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 48 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 48 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 48) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_49 : 0 < a 49 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 49) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 49) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 1 * 1 ≤ 49) (Or.inr practical_1)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 49) (Or.inr practical_4)
  have hu0 : 1 ∈ ((Finset.range (Nat.sqrt 49 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 1 ≠ 0), hu⟩
  have hmem : ((0, 0), (1, 4)) ∈
      (((Finset.range (Nat.sqrt 49 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 49 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 49 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 49 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 49) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_50 : 0 < a 50 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 50) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 50) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 50) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 50) (Or.inr practical_2)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 50 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 1), (6, 2)) ∈
      (((Finset.range (Nat.sqrt 50 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 50 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 50 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 50 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 50) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_51 : 0 < a 51 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 51) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 51) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 1 * 1 ≤ 51) (Or.inr practical_1)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 51) (Or.inr practical_4)
  have hu0 : 1 ∈ ((Finset.range (Nat.sqrt 51 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 1 ≠ 0), hu⟩
  have hmem : ((0, 1), (1, 4)) ∈
      (((Finset.range (Nat.sqrt 51 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 51 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 51 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 51 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 51) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_52 : 0 < a 52 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 52) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 52) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 52) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 52) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 52 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 0), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 52 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 52 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 52 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 52 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 52) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_53 : 0 < a 53 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 53) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 53) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 53) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 53) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 53 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((1, 0), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 53 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 53 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 53 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 53 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 53) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_54 : 0 < a 54 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 54) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 54) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 54) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 54) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 54 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 1), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 54 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 54 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 54 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 54 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 54) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_55 : 0 < a 55 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 55) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 55) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 55) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 55) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 55 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((1, 1), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 55 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 55 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 55 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 55 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 55) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_56 : 0 < a 56 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 56) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 56) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 56) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 56) (Or.inr practical_2)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 56 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 2), (6, 2)) ∈
      (((Finset.range (Nat.sqrt 56 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 56 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 56 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 56 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 56) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_57 : 0 < a 57 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 57) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 57) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 3 * 3 ≤ 57) (Or.inr practical_3)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 57) (Or.inr practical_4)
  have hu0 : 3 ∈ ((Finset.range (Nat.sqrt 57 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 3 ≠ 0), hu⟩
  have hmem : ((0, 0), (3, 4)) ∈
      (((Finset.range (Nat.sqrt 57 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 57 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 57 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 57 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 57) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_58 : 0 < a 58 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 58) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 58) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 3 * 3 ≤ 58) (Or.inr practical_3)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 58) (Or.inr practical_4)
  have hu0 : 3 ∈ ((Finset.range (Nat.sqrt 58 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 3 ≠ 0), hu⟩
  have hmem : ((1, 0), (3, 4)) ∈
      (((Finset.range (Nat.sqrt 58 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 58 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 58 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 58 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 58) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_59 : 0 < a 59 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 59) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 59) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 3 * 3 ≤ 59) (Or.inr practical_3)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 59) (Or.inr practical_4)
  have hu0 : 3 ∈ ((Finset.range (Nat.sqrt 59 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 3 ≠ 0), hu⟩
  have hmem : ((0, 1), (3, 4)) ∈
      (((Finset.range (Nat.sqrt 59 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 59 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 59 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 59 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 59) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_60 : 0 < a 60 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 60) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 60) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 60) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 60) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 60 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 2), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 60 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 60 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 60 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 60 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 60) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_61 : 0 < a 61 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 61) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 61) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 61) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 61) (Or.inr practical_3)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 61 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 3), (4, 3)) ∈
      (((Finset.range (Nat.sqrt 61 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 61 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 61 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 61 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 61) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_62 : 0 < a 62 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 62) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 5 * 5 ≤ 62) (Or.inr prime_11)
  have hu := mem_practical_root (by norm_num : 3 * 3 ≤ 62) (Or.inr practical_3)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 62) (Or.inr practical_1)
  have hu0 : 3 ∈ ((Finset.range (Nat.sqrt 62 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 3 ≠ 0), hu⟩
  have hmem : ((0, 5), (3, 1)) ∈
      (((Finset.range (Nat.sqrt 62 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 62 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 62 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 62 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 62) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_63 : 0 < a 63 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 63) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 63) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 63) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 63) (Or.inr practical_3)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 63 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 0), (6, 3)) ∈
      (((Finset.range (Nat.sqrt 63 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 63 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 63 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 63 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 63) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_64 : 0 < a 64 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 64) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 64) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 64) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 64) (Or.inr practical_4)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 64 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 0), (4, 4)) ∈
      (((Finset.range (Nat.sqrt 64 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 64 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 64 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 64 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 64) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_65 : 0 < a 65 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 65) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 65) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 65) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 65) (Or.inr practical_3)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 65 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 1), (6, 3)) ∈
      (((Finset.range (Nat.sqrt 65 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 65 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 65 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 65 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 65) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_66 : 0 < a 66 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 66) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 66) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 66) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 66) (Or.inr practical_4)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 66 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 1), (4, 4)) ∈
      (((Finset.range (Nat.sqrt 66 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 66 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 66 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 66 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 66) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_67 : 0 < a 67 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 67) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 67) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 67) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 67) (Or.inr practical_1)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 67 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 0), (8, 1)) ∈
      (((Finset.range (Nat.sqrt 67 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 67 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 67 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 67 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 67) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_68 : 0 < a 68 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 68) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 68) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 68) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 68) (Or.inr practical_1)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 68 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((1, 0), (8, 1)) ∈
      (((Finset.range (Nat.sqrt 68 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 68 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 68 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 68 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 68) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_69 : 0 < a 69 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 69) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 69) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 69) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 69) (Or.inr practical_1)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 69 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 1), (8, 1)) ∈
      (((Finset.range (Nat.sqrt 69 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 69 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 69 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 69 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 69) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_70 : 0 < a 70 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 70) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 70) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 70) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 70) (Or.inr practical_4)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 70 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 3), (2, 4)) ∈
      (((Finset.range (Nat.sqrt 70 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 70 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 70 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 70 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 70) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_71 : 0 < a 71 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 71) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 71) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 71) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 71) (Or.inr practical_3)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 71 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 2), (6, 3)) ∈
      (((Finset.range (Nat.sqrt 71 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 71 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 71 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 71 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 71) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_72 : 0 < a 72 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 72) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 72) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 72) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 72) (Or.inr practical_4)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 72 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 2), (4, 4)) ∈
      (((Finset.range (Nat.sqrt 72 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 72 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 72 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 72 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 72) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_73 : 0 < a 73 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 73) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 6 * 6 ≤ 73) (Or.inr prime_13)
  have hu := mem_practical_root (by norm_num : 1 * 1 ≤ 73) (Or.inr practical_1)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 73) (Or.inl rfl)
  have hu0 : 1 ∈ ((Finset.range (Nat.sqrt 73 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 1 ≠ 0), hu⟩
  have hmem : ((0, 6), (1, 0)) ∈
      (((Finset.range (Nat.sqrt 73 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 73 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 73 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 73 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 73) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_74 : 0 < a 74 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 74) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 6 * 6 ≤ 74) (Or.inr prime_13)
  have hu := mem_practical_root (by norm_num : 1 * 1 ≤ 74) (Or.inr practical_1)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 74) (Or.inl rfl)
  have hu0 : 1 ∈ ((Finset.range (Nat.sqrt 74 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 1 ≠ 0), hu⟩
  have hmem : ((1, 6), (1, 0)) ∈
      (((Finset.range (Nat.sqrt 74 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 74 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 74 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 74 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 74) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_75 : 0 < a 75 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 75) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 75) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 75) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 75) (Or.inr practical_1)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 75 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 2), (8, 1)) ∈
      (((Finset.range (Nat.sqrt 75 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 75 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 75 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 75 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 75) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_76 : 0 < a 76 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 76) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 76) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 76) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 76) (Or.inr practical_2)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 76 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 0), (8, 2)) ∈
      (((Finset.range (Nat.sqrt 76 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 76 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 76 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 76 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 76) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_77 : 0 < a 77 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 77) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 77) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 77) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 77) (Or.inr practical_2)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 77 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((1, 0), (8, 2)) ∈
      (((Finset.range (Nat.sqrt 77 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 77 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 77 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 77 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 77) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_78 : 0 < a 78 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 78) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 78) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 78) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 78) (Or.inr practical_2)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 78 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 1), (8, 2)) ∈
      (((Finset.range (Nat.sqrt 78 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 78 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 78 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 78 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 78) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_79 : 0 < a 79 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 79) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 6 * 6 ≤ 79) (Or.inr prime_13)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 79) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 79) (Or.inr practical_1)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 79 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 6), (2, 1)) ∈
      (((Finset.range (Nat.sqrt 79 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 79 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 79 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 79 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 79) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_80 : 0 < a 80 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 80) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 6 * 6 ≤ 80) (Or.inr prime_13)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 80) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 80) (Or.inr practical_1)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 80 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((1, 6), (2, 1)) ∈
      (((Finset.range (Nat.sqrt 80 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 80 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 80 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 80 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 80) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_81 : 0 < a 81 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 81) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 81) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 81) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 81) (Or.inl rfl)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 81 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((0, 0), (9, 0)) ∈
      (((Finset.range (Nat.sqrt 81 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 81 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 81 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 81 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 81) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_82 : 0 < a 82 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 82) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 82) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 4 * 4 ≤ 82) (Or.inr practical_4)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 82) (Or.inr practical_4)
  have hu0 : 4 ∈ ((Finset.range (Nat.sqrt 82 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 4 ≠ 0), hu⟩
  have hmem : ((0, 3), (4, 4)) ∈
      (((Finset.range (Nat.sqrt 82 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 82 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 82 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 82 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 82) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_83 : 0 < a 83 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 83) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 83) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 83) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 83) (Or.inl rfl)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 83 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((0, 1), (9, 0)) ∈
      (((Finset.range (Nat.sqrt 83 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 83 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 83 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 83 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 83) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_84 : 0 < a 84 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 84) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 84) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 84) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 84) (Or.inr practical_4)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 84 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 0), (6, 4)) ∈
      (((Finset.range (Nat.sqrt 84 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 84 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 84 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 84 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 84) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_85 : 0 < a 85 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 85) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 85) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 85) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 1 * 1 ≤ 85) (Or.inr practical_1)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 85 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 3), (8, 1)) ∈
      (((Finset.range (Nat.sqrt 85 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 85 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 85 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 85 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 85) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_86 : 0 < a 86 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 86) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 86) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 86) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 86) (Or.inr practical_4)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 86 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 1), (6, 4)) ∈
      (((Finset.range (Nat.sqrt 86 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 86 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 86 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 86 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 86) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_87 : 0 < a 87 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 87) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 87) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 87) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 87) (Or.inr practical_4)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 87 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((1, 1), (6, 4)) ∈
      (((Finset.range (Nat.sqrt 87 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 87 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 87 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 87 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 87) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_88 : 0 < a 88 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 88) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 6 * 6 ≤ 88) (Or.inr prime_13)
  have hu := mem_practical_root (by norm_num : 2 * 2 ≤ 88) (Or.inr practical_2)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 88) (Or.inr practical_2)
  have hu0 : 2 ∈ ((Finset.range (Nat.sqrt 88 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 2 ≠ 0), hu⟩
  have hmem : ((0, 6), (2, 2)) ∈
      (((Finset.range (Nat.sqrt 88 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 88 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 88 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 88 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 88) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_89 : 0 < a 89 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 89) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 89) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 89) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 89) (Or.inl rfl)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 89 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((0, 2), (9, 0)) ∈
      (((Finset.range (Nat.sqrt 89 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 89 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 89 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 89 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 89) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_90 : 0 < a 90 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 90) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 90) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 90) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 90) (Or.inl rfl)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 90 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((1, 2), (9, 0)) ∈
      (((Finset.range (Nat.sqrt 90 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 90 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 90 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 90 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 90) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_91 : 0 < a 91 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 91) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 91) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 91) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 91) (Or.inr practical_3)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 91 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 0), (8, 3)) ∈
      (((Finset.range (Nat.sqrt 91 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 91 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 91 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 91 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 91) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_92 : 0 < a 92 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 92) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 92) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 92) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 4 * 4 ≤ 92) (Or.inr practical_4)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 92 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 2), (6, 4)) ∈
      (((Finset.range (Nat.sqrt 92 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 92 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 92 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 92 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 92) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_93 : 0 < a 93 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 93) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 93) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 93) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 93) (Or.inr practical_2)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 93 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((0, 0), (9, 2)) ∈
      (((Finset.range (Nat.sqrt 93 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 93 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 93 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 93 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 93) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_94 : 0 < a 94 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 94) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 3 * 3 ≤ 94) (Or.inr prime_7)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 94) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 94) (Or.inr practical_2)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 94 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 3), (8, 2)) ∈
      (((Finset.range (Nat.sqrt 94 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 94 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 94 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 94 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 94) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_95 : 0 < a 95 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 95) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 95) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 95) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 95) (Or.inr practical_2)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 95 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((0, 1), (9, 2)) ∈
      (((Finset.range (Nat.sqrt 95 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 95 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 95 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 95 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 95) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_96 : 0 < a 96 := by
  have hx := mem_prime_root (by norm_num : 1 * 1 ≤ 96) (Or.inr prime_3)
  have hy := mem_prime_root (by norm_num : 1 * 1 ≤ 96) (Or.inr prime_3)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 96) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 96) (Or.inr practical_2)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 96 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((1, 1), (9, 2)) ∈
      (((Finset.range (Nat.sqrt 96 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 96 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 96 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 96 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 96) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_97 : 0 < a 97 := by
  have hx := mem_prime_root (by norm_num : 2 * 2 ≤ 97) (Or.inr prime_5)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 97) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 9 * 9 ≤ 97) (Or.inr practical_9)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 97) (Or.inl rfl)
  have hu0 : 9 ∈ ((Finset.range (Nat.sqrt 97 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 9 ≠ 0), hu⟩
  have hmem : ((2, 0), (9, 0)) ∈
      (((Finset.range (Nat.sqrt 97 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 97 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 97 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 97 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 97) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_98 : 0 < a 98 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 98) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 5 * 5 ≤ 98) (Or.inr prime_11)
  have hu := mem_practical_root (by norm_num : 6 * 6 ≤ 98) (Or.inr practical_6)
  have hv := mem_practical_root (by norm_num : 2 * 2 ≤ 98) (Or.inr practical_2)
  have hu0 : 6 ∈ ((Finset.range (Nat.sqrt 98 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 6 ≠ 0), hu⟩
  have hmem : ((0, 5), (6, 2)) ∈
      (((Finset.range (Nat.sqrt 98 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 98 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 98 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 98 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 98) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_99 : 0 < a 99 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 99) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 2 * 2 ≤ 99) (Or.inr prime_5)
  have hu := mem_practical_root (by norm_num : 8 * 8 ≤ 99) (Or.inr practical_8)
  have hv := mem_practical_root (by norm_num : 3 * 3 ≤ 99) (Or.inr practical_3)
  have hu0 : 8 ∈ ((Finset.range (Nat.sqrt 99 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 8 ≠ 0), hu⟩
  have hmem : ((0, 2), (8, 3)) ∈
      (((Finset.range (Nat.sqrt 99 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 99 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 99 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 99 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 99) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩
private theorem pos_100 : 0 < a 100 := by
  have hx := mem_prime_root (by norm_num : 0 * 0 ≤ 100) (Or.inl rfl)
  have hy := mem_prime_root (by norm_num : 0 * 0 ≤ 100) (Or.inl rfl)
  have hu := mem_practical_root (by norm_num : 10 * 10 ≤ 100) (Or.inr practical_10)
  have hv := mem_practical_root (by norm_num : 0 * 0 ≤ 100) (Or.inl rfl)
  have hu0 : 10 ∈ ((Finset.range (Nat.sqrt 100 + 1)).filter
      (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 := by
    exact Finset.mem_erase.mpr ⟨(by norm_num : 10 ≠ 0), hu⟩
  have hmem : ((0, 0), (10, 0)) ∈
      (((Finset.range (Nat.sqrt 100 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime) ×ˢ
        (Finset.range (Nat.sqrt 100 + 1)).filter (fun k => k = 0 ∨ (2 * k + 1).Prime)) ×ˢ
       (((Finset.range (Nat.sqrt 100 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k))).erase 0 ×ˢ
        (Finset.range (Nat.sqrt 100 + 1)).filter
          (fun k => k = 0 ∨ Finset.Icc 1 (2 * k) ⊆ divisorSums (2 * k)))).filter
        (fun ((x, y), (u, v)) => x ^ 4 + 2 * y ^ 2 + u ^ 2 + 3 * v ^ 2 = 100) := by
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact Finset.mem_product.mpr ⟨hu0, hv⟩
  simpa [a] using Finset.card_pos.mpr ⟨_, hmem⟩

private theorem pos_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    0 < a n := by
  interval_cases n
  · exact pos_41
  · exact pos_42
  · exact pos_43
  · exact pos_44
  · exact pos_45
  · exact pos_46
  · exact pos_47
  · exact pos_48
  · exact pos_49
  · exact pos_50
  · exact pos_51
  · exact pos_52
  · exact pos_53
  · exact pos_54
  · exact pos_55
  · exact pos_56
  · exact pos_57
  · exact pos_58
  · exact pos_59
  · exact pos_60
private theorem pos_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    0 < a n := by
  interval_cases n
  · exact pos_61
  · exact pos_62
  · exact pos_63
  · exact pos_64
  · exact pos_65
  · exact pos_66
  · exact pos_67
  · exact pos_68
  · exact pos_69
  · exact pos_70
  · exact pos_71
  · exact pos_72
  · exact pos_73
  · exact pos_74
  · exact pos_75
  · exact pos_76
  · exact pos_77
  · exact pos_78
  · exact pos_79
  · exact pos_80
private theorem pos_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    0 < a n := by
  interval_cases n
  · exact pos_81
  · exact pos_82
  · exact pos_83
  · exact pos_84
  · exact pos_85
  · exact pos_86
  · exact pos_87
  · exact pos_88
  · exact pos_89
  · exact pos_90
  · exact pos_91
  · exact pos_92
  · exact pos_93
  · exact pos_94
  · exact pos_95
  · exact pos_96
  · exact pos_97
  · exact pos_98
  · exact pos_99
  · exact pos_100

private theorem pos_of_range {n : ℕ} (hn : 40 < n) (hN : n ≤ 100) :
    0 < a n := by
  have hlo : 41 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 100 := hN
  rcases Nat.lt_or_ge n 61 with hcut61 | hcut61
  · exact pos_block_41_60 n hlo (Nat.lt_succ_iff.mp hcut61)
  rcases Nat.lt_or_ge n 81 with hcut81 | hcut81
  · exact pos_block_61_80 n hcut61 (Nat.lt_succ_iff.mp hcut81)
  exact pos_block_81_100 n hcut81 hhi

/-- a n > 0 for every n in (40, 100]. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 100 → 0 < n → 0 < a n

/-- a n > 0 for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact pos_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a390799_R1.H2 := by
  intro h1 h2 n hn hn0
  rcases le_or_gt n 100 with hN | hN
  · exact h1 n hn hN hn0
  · exact h2 n hN hn0

end OMA.R_oeis_a390799_R1_H2_R1
