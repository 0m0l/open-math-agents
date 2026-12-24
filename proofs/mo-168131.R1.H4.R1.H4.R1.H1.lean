import OMAReductions.R_mo_168131_R1_H4_R1_H4_R1

open Finset Polynomial
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1_H4_R1.H1 := by
  intro n l j x w b R _ hx hw hb hb' hd eq
  obtain ⟨c,left,right⟩ : ∃ c : ℝ, (∀ a < l, x a < c) ∧ (∀ a ≥ l, c < x a) := by
    cases l with
    | zero =>
      refine ⟨x 0 - 1,by simp,fun a ha => ?_⟩
      exact lt_of_lt_of_le (by linarith : x 0 - 1 < x 0) (hx.monotone ha)
    | succ l =>
      obtain ⟨c,hl,hr⟩ := exists_between (hx (Nat.lt_succ_self l))
      exact ⟨c,fun a h => (hx.monotone (Nat.le_of_lt_succ h)).trans_lt hl,
        fun a h => hr.trans_le (hx.monotone h)⟩
  let Q := (C c - X) * R
  have q : Q.natDegree < j := by
    have d : (C c - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    unfold Q
    apply natDegree_mul_le.trans_lt
    omega
  let f := fun a => ((if a < l then (1 : ℝ) else 0) - b) * (c - x a) *
    w a * R.eval (x a) ^ 2
  have sign (a : ℕ) : 0 < ((if a < l then (1 : ℝ) else 0) - b) * (c - x a) := by
    split_ifs with h
    · exact mul_pos (sub_pos.mpr hb') (sub_pos.mpr (left a h))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr (right a (le_of_not_gt h)))
  have total : (∑ a ∈ range n, f a) = 0 := by
    refine Eq.trans ?_ (eq Q q)
    refine sum_congr rfl fun a _ => ?_
    simp only [f,Q,eval_mul,eval_sub,eval_C,eval_X]
    ring
  intro a ha
  by_contra hn
  have strict : 0 < ∑ k ∈ range n, f k :=
    sum_pos' (fun k h => mul_nonneg (mul_pos (sign k) (hw k (mem_range.mp h))).le
      (sq_nonneg _)) ⟨a,mem_range.mpr ha,mul_pos (mul_pos (sign a) (hw a ha))
      (sq_pos_of_ne_zero hn)⟩
  exact strict.ne' total
