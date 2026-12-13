import OMAStatements.S_arxiv_2502_04799

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hstep _
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hloga_ne : Real.log a ≠ 0 := ne_of_gt hloga_pos
  have hterm : ∀ j,
      Real.log (Real.log (a * b j / b (j + 1))) ≤
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a) := by
    intro j
    have hbj : 0 < b j := hb j
    have hbj1 : 0 < b (j + 1) := hb (j + 1)
    have hrat_ge : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ hbj1]
      exact hstep j
    have hlog_pos : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos (by linarith)
    have hlog_eq : Real.log (a * b j / b (j + 1)) =
        Real.log a + (Real.log (b j) - Real.log (b (j + 1))) := by
      rw [Real.log_div (ne_of_gt (mul_pos ha_pos hbj)) (ne_of_gt hbj1),
        Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hbj)]
      ring
    have hdiv_pos : 0 < Real.log (a * b j / b (j + 1)) / Real.log a :=
      div_pos hlog_pos hloga_pos
    have hle := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (ne_of_gt hlog_pos) hloga_ne] at hle
    have hrhs : Real.log (a * b j / b (j + 1)) / Real.log a - 1 =
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
      rw [hlog_eq, add_div, div_self hloga_ne]
      ring
    linarith
  have hsum : ∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))) ≤
      ∑ j ∈ Finset.range k,
        ((Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a)) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_range_sub' (fun j => Real.log (b j)) k,
    ← Real.log_div (ne_of_gt (hb 0)) (ne_of_gt (hb k))] at hsum
  exact hsum
