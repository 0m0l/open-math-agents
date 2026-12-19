import OMAStatements.S_mo_373265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  have hsurj : Function.Surjective
      (0 : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ (Fin 0 → ℝ))) := by
    intro y
    refine ⟨0, ?_⟩
    ext f
    have hf : f = 0 := by
      ext v
      rw [Subsingleton.elim v 0, map_zero, zero_apply]
    simp [hf]
  obtain ⟨g, -, hg⟩ := h ℝ (Fin 0 → ℝ) 0 hsurj continuous_const
  let x : StrongDual ℝ (StrongDual ℝ ℝ) := NormedSpace.inclusionInDoubleDual ℝ ℝ (1 : ℝ)
  have hx : (x : WeakDual ℝ (StrongDual ℝ ℝ)) = (0 : WeakDual ℝ (StrongDual ℝ ℝ)) :=
    (hg x).symm.trans (hg 0)
  have h1 : x (ContinuousLinearMap.id ℝ ℝ) = (0 : StrongDual ℝ (StrongDual ℝ ℝ)) (ContinuousLinearMap.id ℝ ℝ) :=
    congrArg (fun φ : WeakDual ℝ (StrongDual ℝ ℝ) => φ (ContinuousLinearMap.id ℝ ℝ)) hx
  simp [x] at h1
