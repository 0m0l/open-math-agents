import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i => by
    dsimp [r]
    positivity
  refine ⟨hr_pos, ?_, fun i j => by simp⟩
  intro i j hij
  have hmem_i : (r i, (0 : ℝ)) ∈ C i := by
    simp [C]
  have hmem_j : (r i, (0 : ℝ)) ∈ C j := hij ▸ hmem_i
  simp only [C, Set.mem_ofPred_eq] at hmem_j
  have hrij : r i = r j := by nlinarith [hr_pos i, hr_pos j]
  dsimp [r] at hrij
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hval)
