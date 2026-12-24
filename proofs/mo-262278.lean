import OMAStatements.S_mo_262278

-- Credit: @faddat

theorem OMA.solution : type_of% @OMA.S_mo_262278.main := by
  have hα : ∀ n m : ℕ, (fun m : ℕ => if m = 0 then 0 else m + 1)^[n] m
      = if m = 0 then 0 else m + n := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih]
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm]
        omega
  have hβ : ∀ m n : ℕ, (fun _ => 0)^[m] n = if m = 0 then n else 0 := by
    intro m n
    cases m <;> simp [Function.iterate_succ_apply']
  refine ⟨fun m : ℕ => if m = 0 then 0 else m + 1, fun _ => 0, by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m m'
    rw [hα, hα, hβ, hα]
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hm' : m' = 0
      · simp [hm, hm']
      · simp [hm, hm']
        omega
  · intro m n n'
    rw [hβ, hβ, hβ, hα]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]
  · rintro ⟨p, h1, -⟩
    simpa using h1 1
  · rintro ⟨p, -, h2⟩
    simpa using h2 1
  · rintro ⟨h1, -⟩
    simpa using h1 1
