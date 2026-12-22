import OMAStatements.S_mo_450943

/-!
Use Bogdan Grechuk's polynomial family for part (b), previously formalized by
oceancheol and AmitPinchasi. With t = 64n + 13, factoring t³ - 13³ gives
an explicitly negative multiplier without expanding a cubic in n.
-/
theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  let t (n : ℕ) : ℤ := 64 * n + 13
  let f (n : ℕ) : ℤ × ℤ := (9 * t n ^ 4 + 8 * t n, 27 * t n ^ 6 + 36 * t n ^ 3 + 8)
  have mono : StrictMono (Prod.fst ∘ f) := fun _ _ _ => by dsimp [f, t]; gcongr
  refine Set.infinite_of_injective_forall_mem mono.injective.of_comp fun n =>
    ⟨?_, -(27 * n * (t n ^ 2 + 13 * t n + 169) + 927), ?_, ?_⟩
  · have : 0 ≤ (f n).2 := by dsimp [f, t]; positivity
    omega
  · exact neg_ne_zero.mpr (by dsimp [t]; positivity)
  · dsimp [f, t]; ring
