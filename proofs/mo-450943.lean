import OMAStatements.S_mo_450943

-- Grechuk's parametric family from the MathOverflow answer, used in PR #60649.
theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  let u (n : ℕ) : ℤ := 64 * n + 13
  let f (n : ℕ) : ℤ × ℤ := (9 * u n ^ 4 + 8 * u n, 27 * u n ^ 6 + 36 * u n ^ 3 + 8)
  have mono : StrictMono (Prod.fst ∘ f) := fun _ _ _ => by dsimp [f, u]; gcongr
  refine Set.infinite_of_injective_forall_mem mono.injective.of_comp fun n => ?_
  let z : ℤ := -9 * (((12288 * (n : ℤ) + 7488) * n + 1521) * n + 103)
  have hy : 0 < (f n).2 + 1 := by dsimp [f, u]; positivity
  have h : z * ((f n).1 ^ 3 - (f n).2 ^ 2) = (f n).2 + 1 := by dsimp [z, f, u]; ring
  refine ⟨by omega, z, ?_, h⟩
  intro hz
  rw [hz, zero_mul] at h
  exact hy.ne' h.symm
