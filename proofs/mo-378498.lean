import OMAStatements.S_mo_378498

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OMA.S_mo_378498

theorem OMA.solution : type_of% @OMA.S_mo_378498.main := by
  intro k _ _ X _ f D _ _ _
  dsimp only
  let L := D.bundle
  let _ : Module k Γ(L.sheaf, ⊤) := Module.compHom _ (constants f)
  change BasePointFree L Set.univ → SelfIntersectionOne L →
    4 ≤ Module.finrank k Γ(L.sheaf, ⊤) →
    ∃ W : Submodule k Γ(L.sheaf, ⊤), W < ⊤ ∧ BasePointFree L W
  intro hFree hIntersection hDim
  obtain ⟨s, t, p, _, _, _, _, hAway⟩ := hIntersection
  obtain ⟨u, _, hu⟩ := hFree p
  let sections : Fin 3 → Γ(L.sheaf, ⊤) := ![s, t, u]
  let W := Submodule.span k (Set.range sections)
  have hs : s ∈ W := Submodule.subset_span (Set.mem_range_self (f := sections) 0)
  have ht : t ∈ W := Submodule.subset_span (Set.mem_range_self (f := sections) 1)
  have huW : u ∈ W := Submodule.subset_span (Set.mem_range_self (f := sections) 2)
  refine ⟨W, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · intro eq
    have hle : Module.finrank k Γ(L.sheaf, ⊤) ≤ 3 := by
      simpa using finrank_le_of_span_eq_top (R := k) (v := sections) eq
    omega
  · intro x
    by_cases hx : x = p
    · subst x
      exact ⟨u, huW, hu⟩
    · rcases hAway x hx with h | h
      · exact ⟨s, hs, h⟩
      · exact ⟨t, ht, h⟩
