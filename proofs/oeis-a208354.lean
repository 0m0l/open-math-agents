import OMAStatements.S_oeis_a208354

/-
Shortened from the merged proof, which adapts xor2k's proof in PR 42824:
https://github.com/lefttosolve2/open-math-agents/pull/42824
Earlier independent proof by rgoldman73-dev:
https://github.com/rgoldman73-dev/open-math-agents/blob/8158581875bb1005659847ec429d0d14e4e61b10/research/oeis-a208354.lean
-/

open List OMA.S_oeis_a208354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  have h r : ∀ j,
      let c f k p := ((completions r k).filter (f p)).length
      let t := c oneRun
      let e := c (atMostOneEven <| · :: ·)
      e 1 1 = t 1 0 ∧ t (j+2) 1 = e 1 0 ∧ t (j+2) 2 = e 1 0 ∧ t 1 2 = e 2 0 ∧
      t 1 1 = e 1 0 + e 2 0 ∧ t (j+2) 0 + e 1 0 + e 2 0 = e 1 1 + e 2 1 ∧
      e (j+2) 0 = e j 0 ∧ e (j+2) 1 = e j 1 := by
    induction r with
    | zero => grind [completions, oneRun, atMostOneEven]
    | succ r i =>
      intro j
      have := i 0
      by_cases h : j % 2 = 0 <;>
      simp [completions, oneRun, atMostOneEven, Function.comp_def, ← countP_eq_length_filter, countP_cons, h] at * <;>
      grind
  rintro (_ | r)
  · rfl
  exact (h r 0).1
