import OMAStatements.S_mo_355946
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

open OMA.S_mo_355946 in
theorem OMA.solution : type_of% @OMA.S_mo_355946.main := by
  intro E S _ _ n hn f hconv hperm haff fTilde
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmean : ∀ x : Fin n → E, arithMean x ∈ convexHull ℝ (Set.range x) := by
    intro x
    unfold arithMean
    rw [Finset.smul_sum]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _
      positivity
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro i _
      exact subset_convexHull ℝ _ (Set.mem_range_self i)
  refine ⟨?_, ?_, ?_⟩
  · intro x s
    exact convex_convexHull ℝ _ (hconv x s) (hmean x) (by norm_num) (by norm_num) (by norm_num)
  · intro x σ s
    simp only [fTilde, hperm]
    congr 2
    unfold arithMean
    congr 1
    exact Equiv.sum_comp σ x
  · intro x T s
    obtain ⟨c, hc⟩ : ∃ c, c = T 0 := ⟨_, rfl⟩
    have hT : ∀ v, T v = T.linear v + c := by
      intro v
      have := T.linearMap_vsub v 0
      simp only [vsub_eq_sub, sub_zero] at this
      rw [this, hc]
      abel
    simp only [fTilde, haff, arithMean, Function.comp_apply, hT, Finset.sum_add_distrib,
      map_add, map_smul, map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul ((n:ℝ)⁻¹), inv_mul_cancel₀ hn', one_smul]
    module
