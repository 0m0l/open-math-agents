import OMAStatements.S_mo_357896

/-!
Source: https://mathoverflow.net/questions/357896
Credit: @Kay0k1

Countably many disjoint sheets over a point: the rational degree-zero homology model has no finite spanning set, obstructing ordinary mixed Hodge structures. No singular homology comparison is formalized.
-/

open OMA.S_mo_357896

theorem OMA.solution : type_of% @OMA.S_mo_357896.main := by
  intro s h
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  have hz : Submodule.span ℚ (↑s : Set (ℕ →₀ ℚ)) ≤
      LinearMap.ker (Finsupp.lapply i : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.mpr
    intro f hf
    change f i = 0
    by_contra hn
    exact hi (Finset.mem_biUnion.mpr ⟨f, hf, Finsupp.mem_support_iff.mpr hn⟩)
  rw [h] at hz
  have he : (Finsupp.single i (1 : ℚ) : ℕ →₀ ℚ) i = 0 := hz (show (Finsupp.single i (1 : ℚ) : ℕ →₀ ℚ) ∈ (⊤ : Submodule ℚ (ℕ →₀ ℚ)) from Submodule.mem_top)
  simpa using he
