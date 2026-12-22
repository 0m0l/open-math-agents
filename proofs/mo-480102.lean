import OMAStatements.S_mo_480102

-- Problem: mo-480102
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup x approx
  have hx_le : ∀ a : Fin k → Fin N, x a ≤ ∏ i, upper (label (a i)) := fun a => by
    show (∏ i, (((a i).val : ℝ) + 1)) ≤ _
    exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hup (a i)).1)
  have hU_le : ∀ a : Fin k → Fin N, ∏ i, upper (label (a i)) ≤ c ^ k * x a := fun a => by
    calc ∏ i, upper (label (a i)) ≤ ∏ i : Fin k, (c * (((a i).val : ℝ) + 1)) :=
          Finset.prod_le_prod (fun i _ => le_trans (by positivity) (hup (a i)).1) (fun i _ => (hup (a i)).2)
      _ = c ^ k * x a := by
          rw [Finset.prod_mul_distrib]
          simp [x]
  have happrox : approx = ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
    show (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0) else 0) = _
    have h1 : ∀ b : Fin k → Fin M, (∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0)) =
        ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
      intro b
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_ite_zero]
      simp [funext_iff]
    have h2 : ∀ b : Fin k → Fin M, (if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0) else 0) =
        ∑ a : Fin k → Fin N, if (∏ i, upper (b i)) ≤ X then
          (if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0) else 0 := by
      intro b
      rw [h1 b]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (fun i => label (a i))]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [happrox, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 := hx_le a
  have h2 := hU_le a
  by_cases hA : (∏ i, upper (label (a i))) ≤ X
  · have hB : x a ≤ X := h1.trans hA
    rw [if_pos hB, if_pos hA, sub_self, abs_zero]
    split_ifs
    · positivity
    · exact le_rfl
  · by_cases hB : x a ≤ X
    · rw [if_pos hB, if_neg hA, sub_zero, if_pos ⟨by linarith [not_le.1 hA], hB⟩]
    · rw [if_neg hB, if_neg hA, sub_zero, abs_zero]
      split_ifs
      · positivity
      · exact le_rfl
