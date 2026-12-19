import OMAStatements.S_arxiv_2609_31910
import Mathlib
-- Credit: @Oceanswave
-- At a pole, every lower term is strictly smaller in valuation than the
-- leading term. The ultrametric sum therefore has the leading valuation.
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have eval_val (P : F[X]) (hc : ∀ i, v (P.coeff i) ≤ 1) (hl : v P.leadingCoeff = 1) :
      v (P.eval f) = v f ^ P.natDegree := by
    rw [eval_eq_sum_range]
    calc
      _ = v (P.coeff P.natDegree * f^P.natDegree) := by
        apply v.map_sum_eq_of_lt (by simp)
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_add_one_iff,
          Finset.mem_singleton, ← lt_iff_le_and_ne] at hi
        simp only [map_mul,map_pow,coeff_natDegree,hl,one_mul]
        exact (mul_le_of_le_one_left (zero_le) (hc i)).trans_lt (pow_lt_pow_right₀ hf hi)
      _ = _ := by simp [coeff_natDegree,hl]
  constructor
  · intro G H hG hH g h
    rw [map_div₀, eval_val G hG g, eval_val H hH h, zpow_sub₀ (ne_of_gt (zero_lt_one.trans hf))]
    simp
  · intro k trivial G hd member
    let y : k := ⟨G.aeval f,member⟩
    have hy : v (G.aeval f) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v y
    have hn : G ≠ 0 := by rintro rfl; simp at hd
    rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hn] at hy
    exact (not_le_of_gt (one_lt_pow₀ hf hd.ne')) hy
