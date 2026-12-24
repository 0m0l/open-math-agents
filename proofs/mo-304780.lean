import OMAStatements.S_mo_304780
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_304780.main := by
  intro R _ _ X Y s t m n minorEqs
  have hm : ∀ i j, m i j = X 0 i * X 1 j - X 0 j * X 1 i := fun _ _ => rfl
  have hn : ∀ i j, n i j = Y 0 i * Y 1 j - Y 0 j * Y 1 i := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hm]; ring
  · simp only [hn]; ring
  · simp only [hm, hn, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  · intro hs ht ⟨e1, e2, e3, e4, e5, e6⟩ hne
    have key : ∀ (a b : Fin 2) (p : R), p ∈ [m 0 1, m 0 2, m 0 3, m 1 2, m 1 3, m 2 3] → p * (X * Yᵀ) a b = 0 := by
      intro a b p hp
      have h : ∀ l : Fin 4, (X * Yᵀ) 0 b * X 1 l - (X * Yᵀ) 1 b * X 0 l = 0 := by
        intro l
        refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_left hs
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        simp only [hm, hn] at e1 e2 e3 e4 e5 e6
        fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · fin_cases b
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 0 1 * e1 - Y 0 2 * e5 - Y 0 3 * e3
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 1 1 * e1 - Y 1 2 * e5 - Y 1 3 * e3
        · fin_cases b
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination -(Y 0 0) * e1 - Y 0 2 * e4 - Y 0 3 * e2
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination -(Y 1 0) * e1 - Y 1 2 * e4 - Y 1 3 * e2
        · fin_cases b
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 0 0 * e5 + Y 0 1 * e4 + Y 0 3 * e6
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 1 0 * e5 + Y 1 1 * e4 + Y 1 3 * e6
        · fin_cases b
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 0 0 * e3 + Y 0 1 * e2 - Y 0 2 * e6
          · simp only [Fin.zero_eta, Fin.mk_one]
            linear_combination Y 1 0 * e3 + Y 1 1 * e2 - Y 1 2 * e6
      have h2 : ∀ i j : Fin 4, m i j * (X * Yᵀ) a b = 0 := by
        intro i j
        rw [hm]
        fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linear_combination X 0 i * h j - X 0 j * h i
        · linear_combination X 1 i * h j - X 1 j * h i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h2 _ _
    constructor
    · ext a b
      rcases hne with h | h | h | h | h | h <;>
        exact (mul_eq_zero.1 (key a b _ (by simp))).resolve_left h
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc
      rw [n6, mul_zero, add_zero, mul_neg, neg_eq_zero] at e1
      rw [n2, mul_zero, add_zero] at e2
      rw [n4, mul_zero, sub_zero] at e3
      rw [n3, mul_zero, sub_zero] at e4
      rw [n5, mul_zero, add_zero] at e5
      rw [n1, mul_zero, add_zero, mul_neg, neg_eq_zero] at e6
      rcases hne with h | h | h | h | h | h
      · exact h ((mul_eq_zero.1 e1).resolve_left hs)
      · exact h ((mul_eq_zero.1 e5).resolve_left hs)
      · exact h ((mul_eq_zero.1 e3).resolve_left hs)
      · exact h ((mul_eq_zero.1 e4).resolve_left hs)
      · exact h ((mul_eq_zero.1 e2).resolve_left hs)
      · exact h ((mul_eq_zero.1 e6).resolve_left hs)
  · intro hs ht
    simp only [minorEqs, hs, zero_mul, zero_add, zero_sub, neg_eq_zero, mul_eq_zero, ht, false_or]
    tauto
  · intro ht hs
    simp only [minorEqs, ht, zero_mul, add_zero, sub_zero, mul_eq_zero, hs, false_or, neg_eq_zero]
    tauto
