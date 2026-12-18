import OMAStatements.S_mo_499105
open OMA.S_mo_499105 Polynomial
-- Each coordinate Pi.single j (v j) is a scalar multiple of the bounded vector Pi.single j (flow j); sum over j via Finset.univ_sum_single.
private theorem sp (F : Type) [Field F] [Fintype F] (m n : ℕ) (r : ℝ) : Submodule.span (LaurentSeries F) (bounded F m r) ≤ Submodule.span (LaurentSeries F) (bounded F n r) := by
  refine Submodule.span_le.2 fun v ⟨p, h, b⟩ => ?_
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : p j = 0
  · simp [h, hj]
  rw [h, mul_comm, ← smul_eq_mul, Pi.single_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single j 1, fun k => ?_, fun k hk => ?_⟩) <;> rcases eq_or_ne k j with rfl | hkj
  · simp
  · simp [hkj]
  · simpa using (le_mul_of_one_le_right (by unfold weight; split <;> positivity) (one_le_pow₀ (Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)))).trans (b k hj)
  · simp [hkj] at hk
theorem OMA.solution : type_of% @OMA.S_mo_499105.main := fun F _ _ i _ _ => by
  unfold minimum; congr! 4; rw [le_antisymm (sp F 1 2 _) (sp F 2 1 _)]
