import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1
import Mathlib

/-!
# ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1.H1

The zero vector has all `C(n, k) ≥ C(n - 1, k - 1)` subsets nonnegative. Otherwise sort the
weights with `Tuple.sort` and divide by `∑ |x v| > 0`: the count of nonnegative `k`-subsets is
invariant under permutations (map the subsets) and under positive scaling.
-/

open Finset ManickamMiklosSinghiConjecture

namespace OMAmmsH1

lemma count_scale {n k : ℕ} (c : ℝ) (hc : 0 < c) (z : Fin n → ℝ) :
    nonnegSubsetCount n k (fun v => c * z v) = nonnegSubsetCount n k z := by
  unfold nonnegSubsetCount
  congr 1
  apply Finset.filter_congr
  intro S _
  rw [← Finset.mul_sum]
  exact mul_nonneg_iff_of_pos_left hc

lemma count_perm {n k : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    nonnegSubsetCount n k (fun v => z (σ v)) = nonnegSubsetCount n k z := by
  unfold nonnegSubsetCount
  apply Finset.card_nbij' (fun S => S.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding)
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by rw [Finset.card_map]; exact hS.1, ?_⟩
    rw [Finset.sum_map]
    exact hS.2
  · intro T hT
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hT ⊢
    refine ⟨by rw [Finset.card_map]; exact hT.1, ?_⟩
    rw [Finset.sum_map]
    simpa using hT.2
  · intro S _
    simp [Finset.map_map]
  · intro T _
    simp [Finset.map_map]

end OMAmmsH1

open OMAmmsH1 in
theorem OMA.solution :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro h n k hk h4 h8 hnd x hx
  by_cases hs : ∑ v, |x v| = 0
  · have hx0 : ∀ v, x v = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).mp hs
      intro v
      exact abs_eq_zero.mp (this v (Finset.mem_univ v))
    unfold nonnegSubsetCount
    rw [Finset.filter_true_of_mem (fun S _ => by simp [hx0])]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ]
    omega
  · have hpos : 0 < ∑ v, |x v| :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ => abs_nonneg _) (Ne.symm hs)
    have hinv : 0 < (∑ v, |x v|)⁻¹ := inv_pos.mpr hpos
    have hy := h n k hk h4 h8 hnd (fun v => (∑ v, |x v|)⁻¹ * x (Tuple.sort x v))
      (fun a b hab => mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hab) hinv.le)
      (by rw [← Finset.mul_sum, Equiv.sum_comp (Tuple.sort x) x, hx, mul_zero])
      (by
        simp only [abs_mul, abs_of_pos hinv]
        rw [← Finset.mul_sum, Equiv.sum_comp (Tuple.sort x) (fun v => |x v|)]
        exact inv_mul_cancel₀ hpos.ne')
    rw [count_scale _ hinv (fun v => x (Tuple.sort x v)), count_perm] at hy
    exact hy
