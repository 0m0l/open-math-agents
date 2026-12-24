import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open scoped Classical
open WeierstrassCurve Polynomial

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3
  intro K _ _ W _ x
  set c := W.a₁ * x + W.a₃ with hc
  set f := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ with hf
  have hD : W.Ψ₂Sq.eval x = c ^ 2 + 4 * f := by
    simp only [Ψ₂Sq, b₂, b₄, b₆, hc, hf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 + c * r - f = 0 := by
    have hdeg : (C 1 * X ^ 2 + C c * X + C (-f) : K[X]).degree ≠ 0 := by
      rw [degree_quadratic one_ne_zero]; decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
    linear_combination hr
  have key : ∀ y, W.toAffine.Equation x y ↔ y ∈ ({r, -c - r} : Finset K) := by
    intro y
    rw [Affine.equation_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have : (y - r) * (y - (-c - r)) = 0 := by
        simp only [hc] at hr ⊢; simp only [hf] at hr; linear_combination h - hr
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      · simp only [hc, hf] at hr; linear_combination hr
      · simp only [hc, hf] at hr ⊢; linear_combination hr
  have e : {y : K // W.toAffine.Equation x y} ≃ ({r, -c - r} : Finset K) :=
    Equiv.subtypeEquivRight key
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hD]
  have hsq : (2 * r + c) ^ 2 = c ^ 2 + 4 * f := by linear_combination 4 * hr
  by_cases h : r = -c - r
  · have h0 : c ^ 2 + 4 * f = 0 := by
      rw [← hsq]; have : 2 * r + c = 0 := by linear_combination h
      rw [this]; ring
    rw [if_pos h0, ← h]; simp
  · have h0 : c ^ 2 + 4 * f ≠ 0 := by
      rw [← hsq]; intro h'; apply h
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h'
      linear_combination this
    rw [if_neg h0, Finset.card_pair h]