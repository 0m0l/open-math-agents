import OMAStatements.S_mo_354306

open OMA.S_mo_354306

/-- The answer's counterexample A = K: the quiver with one vertex and no arrows is connected and
acyclic, its path algebra over ℝ is ℝ itself, and ℝ ≅ ℝ ⊗_ℝ ℝ as bimodules. -/
-- Paths is unfolded by delta so simp lemmas match the Sigma-typed paths; the single path makes
-- the coefficient sum a presentation, and Algebra.lsmul gives both module actions.
theorem OMA.solution : type_of% @OMA.S_mo_354306.main := fun h =>
  let _ : Quiver (Fin 1) := ⟨fun _ _ => Empty⟩
  have : Unique (Σ i j : Fin 1, Quiver.Path i j) := ⟨⟨⟨0, 0, .nil⟩⟩, by rintro ⟨i, _, _|⟨_, ⟨⟩⟩⟩; fin_cases i; rfl⟩
  (h ℝ ℝ 1 one_pos (fun i j => Subsingleton.elim i j ▸ .refl _) (by rintro _ (_|⟨_, ⟨⟩⟩); rfl)
    (by delta presented Paths; exact ⟨Finsupp.linearCombination ℝ 1, fun x => ⟨.single default x, by simp⟩, by simp, by simp,
      fun c hc p _ => by simpa [Finsupp.linearCombination_unique, Unique.eq_default p] using hc⟩)).1
    ⟨.of ℝ ℝ, .of ℝ ℝ, Algebra.lsmul _ _ _, Algebra.lsmul _ _ _, TensorProduct.lid _ _, by simp [mul_assoc]⟩
