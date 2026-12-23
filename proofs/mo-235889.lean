import OMAStatements.S_mo_235889

open OMA.S_mo_235889

theorem OMA.solution : type_of% @OMA.S_mo_235889.main := by
  refine ⟨Set.Ioo (0:ℝ) 1 ∪ Set.Ioo 1 2, {0, 1, 2}, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_Ioo.union isOpen_Ioo
  · exact (Metric.isBounded_Icc (0:ℝ) 2).subset (by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith)
  · rw [(isOpen_Ioo.union isOpen_Ioo).frontier_eq, closure_union,
      closure_Ioo (by norm_num : (0:ℝ) ≠ 1), closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    ext x
    simp only [Set.mem_diff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · infer_instance
  · exact (Finset.finite_toSet _).isClosed.closure_eq
  · exact contDiff_const
  · intro ν hν
    have hd : (fun x : ℝ => deriv (fun _ : ℝ => (1:ℝ)) x) = fun _ => 0 := by
      funext x
      exact deriv_const x 1
    simp only [hd, MeasureTheory.integral_zero]
    have e0 := hν 0 (by simp)
    have e1 := hν 1 (by simp)
    have e2 := hν 2 (by simp)
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e0 with h0 | h0 <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e1 with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e2 with h2 | h2 <;>
    · rw [h0, h1, h2]; norm_num
