import OMAStatements.S_arxiv_1809_08639

open OMA.S_arxiv_1809_08639

private noncomputable def smallP : Fin 6 → Point := ![(-1, 0), (0, -1), (0, 0), (-1, -1), ((-1 / 2), (-1 / 4)), ((-1 / 2), (1 / 2))]
private noncomputable def smallB : Fin 6 → Point := ![((-1 / 2), (-1 / 2)), ((-2 / 3), 0), (-1, (-1 / 2)), (1, -1), (0, 1), ((-1 / 3), 0)]

private lemma smallP_injective : Function.Injective smallP := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [smallP, Prod.mk.injEq] at h <;> norm_num

private lemma smallB_injective : Function.Injective smallB := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [smallB, Prod.mk.injEq] at h <;> norm_num

private lemma small_disjoint : ∀ i j, smallP i ≠ smallB j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [smallP, smallB, Prod.mk.injEq]

set_option maxHeartbeats 1200000 in
private lemma small_general_position :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ aligned (smallP i) (smallP j) (smallP k) := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hik <;> norm_num at hjk <;> norm_num [aligned, smallP]

private lemma small_blocked :
    ∀ i j, i ≠ j → ∃ k, aligned (smallP i) (smallP j) (smallB k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [Fin.exists_fin_succ, aligned, smallP, smallB]

/-- The evaluation matrix on the six initial points and four of the blockers
has determinant 1/20736. The equations below apply its inverse. -/
private lemma small_no_cubic :
    ¬ ∃ c : Fin 10 → ℝ, c ≠ 0 ∧
      (∀ i, cubicEval c (smallP i) = 0) ∧ (∀ j, cubicEval c (smallB j) = 0) := by
  rintro ⟨c, hc, hp, hb⟩
  have h0 : cubicEval c (-1, 0) = 0 := hp 0
  have h1 : cubicEval c (0, -1) = 0 := hp 1
  have h2 : cubicEval c (0, 0) = 0 := hp 2
  have h3 : cubicEval c (-1, -1) = 0 := hp 3
  have h4 : cubicEval c (-1 / 2, -1 / 4) = 0 := hp 4
  have h5 : cubicEval c (-1 / 2, 1 / 2) = 0 := hp 5
  have h6 : cubicEval c (-1 / 2, -1 / 2) = 0 := hb 0
  have h7 : cubicEval c (-2 / 3, 0) = 0 := hb 1
  have h8 : cubicEval c (0, 1) = 0 := hb 4
  have h9 : cubicEval c (-1 / 3, 0) = 0 := hb 5
  norm_num [cubicEval] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply hc
  funext i
  fin_cases i <;> simp <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1809_08639.main) := by
  intro h
  exact small_no_cubic (h 6 smallP smallB smallP_injective smallB_injective
    small_disjoint small_general_position small_blocked)
