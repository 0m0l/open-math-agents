import OMAStatements.S_arxiv_2502_04799

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hrec _
  have hL : 0 < Real.log a := Real.log_pos (by linarith)
  have hterm : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      Real.log (Real.log a) + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
    intro j
    have hbj := hb j
    have hbj1 := hb (j + 1)
    have hlog : Real.log (a * b j / b (j + 1)) =
        Real.log a + (Real.log (b j) - Real.log (b (j + 1))) := by
      rw [Real.log_div (by positivity) hbj1.ne', Real.log_mul (by positivity) hbj.ne']
      ring
    have hgt : 1 < a * b j / b (j + 1) := by
      rw [lt_div_iff₀ hbj1]; nlinarith [hrec j]
    have hpos : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos hgt
    rw [hlog] at hpos ⊢
    set d := Real.log (b j) - Real.log (b (j + 1))
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hL)
    rw [Real.log_div hpos.ne' hL.ne'] at h1
    have e : (Real.log a + d) / Real.log a - 1 = d / Real.log a := by field_simp; ring
    linarith
  calc (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))))
      ≤ ∑ j ∈ Finset.range k, (Real.log (Real.log a) +
          (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (k : ℝ) * Real.log (Real.log a) +
          (∑ j ∈ Finset.range k, (Real.log (b j) - Real.log (b (j + 1)))) / Real.log a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_div]
    _ = _ := by
        rw [Finset.sum_range_sub' (fun j => Real.log (b j)),
          Real.log_div (hb 0).ne' (hb k).ne']
        ring
