import OMAStatements.S_mo_107121

open OMA.S_mo_107121
open scoped ENNReal NNReal

private lemma singleton_radius (a : ℝ) :
    spectralRadius ℂ (Matrix.map (fun _ _ : Fin 1 => a) Complex.ofReal) =
      (‖(a : ℂ)‖₊ : ℝ≥0∞) := by
  have h : Matrix.map (fun _ _ : Fin 1 => a) Complex.ofReal =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (a : ℂ) := by
    ext i j
    change (a : ℂ) = _
    simp [Matrix.algebraMap_matrix_apply, Subsingleton.elim i j]
  rw [h, spectralRadius, spectrum.scalar_eq]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107121.main) := by
  intro h
  have he := h 1 (by decide) 1 2 (by norm_num)
    (fun _ _ => 1) (fun _ _ => 2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by simp [zeros])
  rw [singleton_radius, singleton_radius] at he
  norm_num at he
