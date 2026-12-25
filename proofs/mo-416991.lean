import OMAStatements.S_mo_416991

theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  intro B R G U mul one inv res lift hA h1l h1r hil hir hr1 hrm c d _ _
  constructor
  · rintro ⟨F, hF1, hF2, hF3, _⟩
    refine ⟨fun t u => F t u (one t), ?_, ?_⟩
    · intro s t r u
      simp only
      rw [hF2, hr1]
    · intro t u v
      simp only
      rw [← hF1, h1l, ← hF3, h1r]
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun t u x => mul t (h t u) x, ?_, ?_, ?_, ?_⟩
    · intro t u x y
      exact (hA _ _ _ _).symm
    · intro s t r u x
      simp only
      rw [hrm, hh1]
    · intro t u v x
      simp only
      rw [← hA, hh2, hA]
    · intro t u
      refine ⟨fun x => mul t (inv t (h t u)) x, ?_, ?_⟩
      · intro x
        simp only
        rw [← hA, hil, h1l]
      · intro x
        simp only
        rw [← hA, hir, h1l]
