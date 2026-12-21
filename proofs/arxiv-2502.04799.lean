import OMAStatements.S_arxiv_2502_04799

-- Problem: arxiv-2502.04799
-- Statement: statements/arxiv-2502.04799.lean (declaration OMA.S_arxiv_2502_04799.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hr hk
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have key : ∀ j, Real.log (Real.log (a * b j / b (j+1))) ≤
      (Real.log (b j) - Real.log (b (j+1))) / Real.log a + Real.log (Real.log a) := by
    intro j
    have h1 : 2 ≤ a * b j / b (j+1) := by
      rw [le_div_iff₀ (hb _)]; linarith [hr j]
    have hx : Real.log (a * b j / b (j+1)) = Real.log a + (Real.log (b j) - Real.log (b (j+1))) := by
      rw [Real.log_div (by have := hb j; positivity) (hb _).ne', Real.log_mul (by linarith) (hb _).ne']; ring
    have hpos : 0 < Real.log (a * b j / b (j+1)) := Real.log_pos (by linarith)
    have := Real.log_le_sub_one_of_pos (div_pos hpos hla)
    rw [Real.log_div hpos.ne' hla.ne'] at this
    rw [hx] at this ⊢
    have e : (Real.log a + (Real.log (b j) - Real.log (b (j + 1)))) / Real.log a - 1
        = (Real.log (b j) - Real.log (b (j+1))) / Real.log a := by field_simp; ring
    linarith
  calc _ ≤ ∑ j ∈ Finset.range k, ((Real.log (b j) - Real.log (b (j+1))) / Real.log a + Real.log (Real.log a)) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' (fun i => Real.log (b i)),
        Real.log_div (hb 0).ne' (hb k).ne']
      simp
