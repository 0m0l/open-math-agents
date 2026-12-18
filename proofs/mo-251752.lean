import OMAStatements.S_mo_251752

-- L a = 0 by simp in both cases (r ne j, or Fin 1); minimality from integral_nonneg; the counterexample closes by simp.
theorem OMA.solution : type_of% @OMA.S_mo_251752.main := by
  refine ⟨?_, fun i _ => if i = 0 then 1 else 0, fun _ => 0, 1, 0, by norm_num, fun i => continuous_const, continuous_const, by simp⟩
  intro k j X t ht L r hr a
  have haz : L a = 0 := by
    rcases hr with h | rfl
    · simp [L, a, h.symm]
    · simp [L, Fin.fin_one_eq_zero j]
  exact ⟨fun i => by positivity, by simp [a], haz, fun b hb hs => haz ▸ intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (by linarith [Finset.sum_erase_add _ b (Finset.mem_univ j), hb j]) (Finset.sum_nonneg fun i _ => sq_nonneg _)⟩
