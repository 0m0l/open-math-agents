import OMAStatements.S_oeis_a144686

-- Problem: A144686: Maximum size of a connected acyclic domain of permutations of n elements with diameter n*(n-1)/2.
-- Upstream: formal-conjectures statements/oeis-a144686.lean:0 (declaration OMA.S_oeis_a144686.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144686.main) := by
  intro h
  rcases Filter.eventually_atTop.mp h with ⟨N, hN⟩
  let n : ℕ := max N 3
  have hnN : N ≤ n := le_max_left N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  rcases (hN n hnN).2 with ⟨D, hValid, -⟩
  rcases hValid with ⟨⟨π, hπ⟩, hAcyc, -, -⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let a : Fin n := π i0
  let b : Fin n := π i1
  let c : Fin n := π i2
  have hab : a ≠ b := by simp [a, b, i0, i1]
  have hbc : b ≠ c := by simp [b, c, i1, i2]
  have hac : a ≠ c := by simp [a, c, i0, i2]
  have h01 : π⁻¹ a < π⁻¹ b := by simp [a, b, i0, i1, Fin.lt_def]
  have h12 : π⁻¹ b < π⁻¹ c := by simp [b, c, i1, i2, Fin.lt_def]
  refine hAcyc a b c hab hbc hac ⟨π, hπ, π, hπ, π, hπ, ?_, ?_, ?_⟩
  · exact Or.inl ⟨h01, h12⟩
  · exact Or.inr (Or.inr ⟨h01, h12⟩)
  · exact Or.inr (Or.inl ⟨h01, h12⟩)
