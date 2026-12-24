import OMAStatements.S_mo_380427
import Mathlib

-- Problem: mo-380427
-- Upstream: https://mathoverflow.net/questions/380427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_380427

namespace OMA.Aux_mo_380427

lemma fixed {n : Nat} (B : Fin n → Fin n → Int) (a b : Fin n)
    (h : B a b = 0) (g : B b a = 0) (d : a ≠ b) (i : Fin n) :
    mutate B a i b = B i b ∧ mutate B a b i = B b i := by
  by_cases e : i = a
  · subst i
    simp [mutate, h, g]
  · simp [mutate, e, Ne.symm d, h, g, intPosPart]

end OMA.Aux_mo_380427

open OMA.Aux_mo_380427

theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n B k h
    constructor
    · intro i j
      unfold mutate
      rw [h i j, h k j, h i k]
      simp only [neg_neg, or_comm]
      split <;> ring
    · funext i j
      simp only [mutate, or_true, true_or, if_true, neg_neg]
      split <;> ring
  · intro n B a b hs h d
    have g : B b a = 0 := by rw [hs a b, h, neg_zero]
    funext i j
    conv_lhs => rw [mutate]
    conv_rhs => rw [mutate]
    rw [
      (fixed B a b h g d i).1, (fixed B a b h g d j).2,
      (fixed B b a g h d.symm i).1, (fixed B b a g h d.symm j).2]
    unfold mutate
    by_cases ia : i = a
    · subst i
      simp [h, intPosPart, apply_ite Neg.neg]
    by_cases ib : i = b
    · subst i
      simp [g, intPosPart, apply_ite Neg.neg]
    by_cases ja : j = a
    · subst j
      simp [g, intPosPart, apply_ite Neg.neg]
    by_cases jb : j = b
    · subst j
      simp [h, intPosPart, apply_ite Neg.neg]
    simp only [ia, ib, ja, jb, or_self, if_false]
    ring
  · unfold IsSkewSymm
    decide
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intros
    unfold det2
    ring
  · unfold IsSkewSymm
    decide
  · unfold IsSkewSymm
    decide
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · decide
  · decide
