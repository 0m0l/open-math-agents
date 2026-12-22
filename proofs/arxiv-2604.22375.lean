import OMAStatements.S_arxiv_2604_22375

-- Problem: arxiv-2604.22375
-- Statement: statements/arxiv-2604.22375.lean (declaration OMA.S_arxiv_2604_22375.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hsurj
  constructor
  · rintro ⟨σ, hσ, M, hM⟩
    let : Fintype σ := hσ
    have hpre : ∀ g : G, ∃ w : List S, FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = g := by
      intro g
      obtain ⟨x, hx⟩ := hsurj g
      exact ⟨x.toList, by simpa using hx⟩
    choose w hw using hpre
    refine Finite.of_injective (fun g => M.eval (w g)) ?_
    intro g₁ g₂ heq
    have heval : M.eval (w g₁ ++ w g₂⁻¹) = M.eval (w g₂ ++ w g₂⁻¹) := by
      change List.foldl M.step M.start (w g₁ ++ w g₂⁻¹) = List.foldl M.step M.start (w g₂ ++ w g₂⁻¹)
      rw [List.foldl_append, List.foldl_append]
      exact congrArg (fun s => List.foldl M.step s (w g₂⁻¹)) heq
    have hmem2 : w g₂ ++ w g₂⁻¹ ∈ M.accepts := by
      rw [hM]
      show FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (w g₂ ++ w g₂⁻¹)) = 1
      rw [FreeMonoid.ofList_append, map_mul, hw g₂, hw g₂⁻¹]
      simp
    have hmem1 : w g₁ ++ w g₂⁻¹ ∈ M.accepts := by
      change M.eval (w g₁ ++ w g₂⁻¹) ∈ M.accept
      rw [heval]
      exact hmem2
    have h1 : FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (w g₁ ++ w g₂⁻¹)) = 1 := by
      have h := hmem1
      rw [hM] at h
      exact h
    rw [FreeMonoid.ofList_append, map_mul, hw g₁, hw g₂⁻¹] at h1
    exact mul_inv_eq_one.mp h1
  · intro hG
    let : Fintype G := Fintype.ofFinite G
    let M : DFA S G :=
      { step := fun g s => g * (s : G)
        start := 1
        accept := {1} }
    refine ⟨G, inferInstance, M, ?_⟩
    have hevalFrom : ∀ (w : List S) (g : G),
        M.evalFrom g w = g * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) := by
      intro w
      induction w with
      | nil =>
        intro g
        simp [DFA.evalFrom, M]
      | cons a w ih =>
        intro g
        change M.evalFrom (M.step g a) w = _
        rw [ih (M.step g a)]
        simp [M, mul_assoc]
    ext w
    change M.evalFrom 1 w ∈ M.accept ↔ _
    rw [hevalFrom w 1, one_mul]
    exact Iff.rfl
