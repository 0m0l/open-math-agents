import OMAStatements.S_mo_496875
import Mathlib

namespace OMA.S_mo_496875

lemma lit_mem {V : Type} {v : V → ℝ} (hv : IsValuation v) (l : Literal V) :
    0 ≤ evalLiteral v l ∧ evalLiteral v l ≤ 1 := by
  cases l with
  | pos p => exact hv p
  | neg q => have := hv q; unfold evalLiteral lukNeg; constructor <;> linarith [this.1, this.2]

lemma clause_eq {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    evalClause v c = min 1 (clauseLinearSum v c) ∧ 0 ≤ clauseLinearSum v c := by
  induction c with
  | nil => simp [evalClause, clauseLinearSum]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    have ha := lit_mem hv a
    have hs : clauseLinearSum v (a :: l) = evalLiteral v a + clauseLinearSum v l := by
      simp [clauseLinearSum]
    have he : evalClause v (a :: l) = lukOplus (evalLiteral v a) (evalClause v l) := by
      simp [evalClause]
    refine ⟨?_, by rw [hs]; linarith [ha.1]⟩
    rw [he, hs, h1]
    unfold lukOplus
    rcases le_total 1 (clauseLinearSum v l) with h | h
    · rw [min_eq_left h]
      have : 1 ≤ evalLiteral v a + clauseLinearSum v l := by linarith [ha.1]
      rw [min_eq_left (by linarith [ha.1]), min_eq_left this]
    · rw [min_eq_right h]

lemma conj_eq {V : Type} {v : V → ℝ} (hv : IsValuation v) :
    ∀ (r : ℕ) (cs : Fin r → Clause V),
      evalConj v cs = max 0 ((∑ j : Fin r, min 1 (clauseLinearSum v (cs j))) - ((r : ℝ) - 1)) ∧
      (∑ j : Fin r, min 1 (clauseLinearSum v (cs j))) ≤ r := by
  intro r
  induction r with
  | zero => intro cs; simp [evalConj]
  | succ r ih =>
    intro cs
    obtain ⟨h1, h2⟩ := ih (fun i => cs i.succ)
    have hc := clause_eq hv (cs 0)
    have hm : min 1 (clauseLinearSum v (cs 0)) ≤ 1 := min_le_left _ _
    have hm0 : 0 ≤ min 1 (clauseLinearSum v (cs 0)) := le_min zero_le_one hc.2
    have hsum : (∑ j : Fin (r+1), min 1 (clauseLinearSum v (cs j))) =
        min 1 (clauseLinearSum v (cs 0)) + ∑ j : Fin r, min 1 (clauseLinearSum v (cs j.succ)) := by
      rw [Fin.sum_univ_succ]
    have hev : evalConj v cs = lukOdot (evalClause v (cs 0)) (evalConj v (fun i => cs i.succ)) := rfl
    rw [hsum]
    refine ⟨?_, by push_cast; linarith⟩
    rw [hev, h1, hc.1]
    unfold lukOdot
    push_cast
    set a := min 1 (clauseLinearSum v (cs 0))
    set T := ∑ j : Fin r, min 1 (clauseLinearSum v (cs j.succ))
    rcases le_total 0 (T - ((r:ℝ) - 1)) with h | h
    · rw [max_eq_right h]
      congr 1; ring
    · rw [max_eq_left h]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]

end OMA.S_mo_496875

open OMA.S_mo_496875 in
theorem OMA.solution : type_of% @OMA.S_mo_496875.main := by
  intro V r cs
  constructor
  · rintro ⟨v, hv, hpos⟩
    refine ⟨v, fun j => min 1 (clauseLinearSum v (cs j)), hv, ?_, ?_, ?_⟩
    · intro j
      exact ⟨le_min zero_le_one (clause_eq hv _).2, min_le_left _ _⟩
    · intro j; exact min_le_right _ _
    · obtain ⟨h1, _⟩ := conj_eq hv r cs
      rw [h1] at hpos
      rcases le_total 0 ((∑ j : Fin r, min 1 (clauseLinearSum v (cs j))) - ((r : ℝ) - 1)) with h | h
      · rw [max_eq_right h] at hpos; exact hpos
      · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
  · rintro ⟨x, y, hx, hy, hyl, hs⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨h1, _⟩ := conj_eq hx r cs
    rw [h1]
    have : (∑ j : Fin r, y j) ≤ ∑ j : Fin r, min 1 (clauseLinearSum x (cs j)) :=
      Finset.sum_le_sum fun j _ => le_min (hy j).2 (hyl j)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

