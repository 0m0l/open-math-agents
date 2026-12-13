import OMAStatements.S_mo_419060
import Mathlib

namespace P11j0F419060
open Matrix

theorem part2 : ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) K,
      ¬ (fromBlocks A 0 0 A).charpoly.Separable := by
  intro K _ n hn A h
  rw [charpoly_fromBlocks_zero₁₂] at h
  have hu : IsUnit A.charpoly := h.squarefree A.charpoly (dvd_refl _)
  have hm := A.charpoly_monic
  rw [hm.isUnit_iff] at hu
  have := A.charpoly_natDegree_eq_dim
  rw [hu, Polynomial.natDegree_one, Fintype.card_fin] at this
  omega

theorem part1 : ∀ (K : Type) [NontriviallyNormedField K] [CharZero K] (n : ℕ)
      (U : Set (Matrix (Fin n) (Fin n) K)), IsOpen U → 1 ∈ U →
      ∃ d : Fin n → K, diagonal d ∈ U ∧ (diagonal d).det ≠ 0 ∧
        (diagonal d).charpoly.Separable := by
  intro K _ _ n U hU h1
  let path : K → Matrix (Fin n) (Fin n) K := fun t => diagonal (fun i => 1 + t * ((i : ℕ) + 1 : K))
  have hpc : Continuous path := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    simp only [path, diagonal_apply]
    split_ifs
    · fun_prop
    · exact continuous_const
  have hp0 : path 0 = 1 := by
    simp only [path, zero_mul, add_zero]; exact diagonal_one
  have hopen : IsOpen (path ⁻¹' U) := hU.preimage hpc
  have hmem : (0 : K) ∈ path ⁻¹' U := by simp [hp0, h1]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε (by positivity)
  obtain ⟨t, ht0, htε⟩ := NormedField.exists_norm_lt K hpos
  have htε' : ‖t‖ < ε := htε.trans_le (min_le_left _ _)
  have htn : ‖t‖ < 1 / ((n : ℝ) + 1) := htε.trans_le (min_le_right _ _)
  have tne : t ≠ 0 := norm_pos_iff.mp ht0
  refine ⟨fun i => 1 + t * ((i : ℕ) + 1 : K), ?_, ?_, ?_⟩
  · have : t ∈ Metric.ball (0 : K) ε := by simpa using htε'
    exact hball this
  · rw [det_diagonal, Finset.prod_ne_zero_iff]
    intro i _ hzero
    have hnorm : ‖t * ((i : ℕ) + 1 : K)‖ < 1 := by
      rw [norm_mul]
      have hi : ‖(((i : ℕ) + 1 : ℕ) : K)‖ ≤ (n : ℝ) := by
        have := Nat.norm_cast_le (α := K) ((i : ℕ) + 1)
        rw [norm_one, mul_one] at this
        have hin : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast i.isLt
        push_cast at this ⊢
        linarith
      have hi' : ‖((i : ℕ) + 1 : K)‖ ≤ (n : ℝ) := by exact_mod_cast hi
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : ‖t‖ * ((n : ℝ) + 1) < 1 := by
        rw [lt_div_iff₀ hn1] at htn; linarith
      calc ‖t‖ * ‖((i : ℕ) + 1 : K)‖ ≤ ‖t‖ * n := mul_le_mul_of_nonneg_left hi' (norm_nonneg _)
        _ ≤ ‖t‖ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < 1 := h3
    have : t * ((i : ℕ) + 1 : K) = -1 := by linear_combination hzero
    rw [this, norm_neg, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  · rw [charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    have : t * (((i : ℕ) : K) - ((j : ℕ) : K)) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h tne
    · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h)
end P11j0F419060

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := ⟨P11j0F419060.part1, P11j0F419060.part2⟩
