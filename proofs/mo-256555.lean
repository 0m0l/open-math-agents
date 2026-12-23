import OMAStatements.S_mo_256555

-- False unless p = 1/2: for n = 1, p = 1/4, S = ∅ and T = {0},
-- E[χ_∅ χ_T] = (1 - p) - p = 1/2 ≠ 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := by
  intro h
  have h1 := h (1 / 4) (by norm_num) (by norm_num) 1 ∅ Finset.univ
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  rw [if_neg hne] at h1
  have e : ∀ F : (Fin 1 → Bool) → ℝ, ∑ x : Fin 1 → Bool, F x = F (fun _ => true) + F (fun _ => false) := by
    intro F
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    rfl
  have h2 : ∑ x : Fin 1 → Bool, (∏ i, if x i = true then (1 / 4 : ℝ) else 1 - 1 / 4) *
      ((-1 : ℝ) ^ ((∅ : Finset (Fin 1)).filter fun i => x i = true).card) *
      ((-1 : ℝ) ^ ((Finset.univ : Finset (Fin 1)).filter fun i => x i = true).card) = 0 := h1
  rw [e] at h2
  simp at h2
  norm_num at h2
