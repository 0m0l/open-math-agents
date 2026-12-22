import OMAStatements.S_mo_308250

open OMA.S_mo_308250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308250.main) := by
  intro claim
  have realSystem : (Set.univ : Set ℝ) ∈ NumberSystems := by
    simp [NumberSystems]
  obtain ⟨reverse, hreverse⟩ :=
    claim Set.univ Set.univ realSystem realSystem (fun x _ => x)
  let one : (Set.univ : Set ℝ) := ⟨1, Set.mem_univ 1⟩
  obtain ⟨_, t, ht, _⟩ := (hreverse one one).1
  change (1 : ℝ) + t * (1 - 1) = 0 at ht
  simpa using ht
