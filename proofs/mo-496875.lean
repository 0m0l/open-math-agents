import OMAStatements.S_mo_496875

open OMA.S_mo_496875

namespace OMA.P_mo_496875

lemma lit_nonneg {V : Type} {v : V → ℝ} (hv : IsValuation v) (l : Literal V) :
    0 ≤ evalLiteral v l := by
  cases l with
  | pos p => exact (hv p).1
  | neg p =>
    change 0 ≤ 1 - v p
    linarith [(hv p).2]

lemma clause_formula {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    evalClause v c = min 1 (clauseLinearSum v c) := by
  induction c with
  | nil => norm_num [evalClause, clauseLinearSum]
  | cons l c ih =>
    change min 1 (evalLiteral v l + evalClause v c) =
      min 1 (evalLiteral v l + clauseLinearSum v c)
    rw [ih]
    have h := lit_nonneg hv l
    by_cases hc : clauseLinearSum v c ≤ 1
    · rw [min_eq_right hc]
    · rw [min_eq_left (le_of_not_ge hc)]
      have h₁ : 1 ≤ evalLiteral v l + 1 := by linarith
      have h₂ : 1 ≤ evalLiteral v l + clauseLinearSum v c := by linarith
      rw [min_eq_left h₁, min_eq_left h₂]

lemma clause_bounds {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    0 ≤ evalClause v c ∧ evalClause v c ≤ 1 := by
  induction c with
  | nil => norm_num [evalClause]
  | cons l c ih =>
    change 0 ≤ min 1 (evalLiteral v l + evalClause v c) ∧
      min 1 (evalLiteral v l + evalClause v c) ≤ 1
    exact ⟨le_min (by norm_num) (add_nonneg (lit_nonneg hv l) ih.1), min_le_left _ _⟩

lemma conj_formula {V : Type} {v : V → ℝ} (hv : IsValuation v) {r : ℕ}
    (cs : Fin r → Clause V) :
    evalConj v cs = max 0 ((∑ j : Fin r, evalClause v (cs j)) - ((r : ℝ) - 1)) := by
  induction r with
  | zero => norm_num [evalConj]
  | succ r ih =>
    rw [Fin.sum_univ_succ, Nat.cast_succ]
    change max 0 (evalClause v (cs 0) + evalConj v (fun i => cs i.succ) - 1) = _
    rw [ih]
    let a := evalClause v (cs 0)
    let b := (∑ j : Fin r, evalClause v (cs j.succ)) - ((r : ℝ) - 1)
    have ha : a ≤ 1 := (clause_bounds hv _).2
    have hEq : (∑ j : Fin r, evalClause v (cs j.succ)) + a - ((r : ℝ) + 1 - 1) =
      a + b - 1 := by dsimp [b]; ring
    have hEq' : a + (∑ j : Fin r, evalClause v (cs j.succ)) - ((r : ℝ) + 1 - 1) =
      a + b - 1 := by dsimp [b]; ring
    change max 0 (a + max 0 b - 1) =
      max 0 (a + (∑ j : Fin r, evalClause v (cs j.succ)) - ((r : ℝ) + 1 - 1))
    rw [hEq']
    by_cases hb : 0 ≤ b
    · rw [max_eq_right hb]
    · rw [max_eq_left (le_of_not_ge hb)]
      have h₁ : a + 0 - 1 ≤ 0 := by linarith
      have h₂ : a + b - 1 ≤ 0 := by linarith
      rw [max_eq_left h₁, max_eq_left h₂]

end OMA.P_mo_496875

open OMA.P_mo_496875

theorem OMA.solution : type_of% @OMA.S_mo_496875.main := by
  intro V r cs
  constructor
  · rintro ⟨v, hv, hp⟩
    refine ⟨v, fun j => evalClause v (cs j), hv, fun j => clause_bounds hv _, ?_, ?_⟩
    · intro j
      change evalClause v (cs j) ≤ clauseLinearSum v (cs j)
      rw [clause_formula hv]
      exact min_le_right _ _
    · rw [conj_formula hv] at hp
      exact (lt_max_iff.mp hp).resolve_left (lt_irrefl 0)
  · rintro ⟨v, y, hv, hy, hsum, hp⟩
    refine ⟨v, hv, ?_⟩
    rw [conj_formula hv]
    have hle : (∑ j : Fin r, y j) ≤ ∑ j : Fin r, evalClause v (cs j) :=
      Finset.sum_le_sum fun j _ => by
        rw [clause_formula hv]
        exact le_min (hy j).2 (hsum j)
    exact lt_of_lt_of_le (by linarith : 0 < (∑ j : Fin r, evalClause v (cs j)) - ((r : ℝ) - 1))
      (le_max_right _ _)
