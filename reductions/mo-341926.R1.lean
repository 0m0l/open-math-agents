import OMAStatements.S_mo_341926

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_341926_R1

/-- A graph on 47 vertices with an 11-coloring has five independent vertices. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 47), G.Colorable 11 →
    ∃ s : Finset (Fin 47), Gᶜ.IsNClique 5 s

/-- The remaining case: both graphs need more than eleven colors, and no
5-clique has already been found in the original graph. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 47), ¬ G.Colorable 11 → ¬ Gᶜ.Colorable 11 →
    G.CliqueFree 5 → ∃ s : Finset (Fin 47), Gᶜ.IsNClique 5 s

/-- As `11 * 4 < 47`, some color class contains at least five vertices. -/
theorem colorable_case : H1 := by
  intro G hG
  obtain ⟨C⟩ := hG
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 47 => C v) (n := 4) (by decide)
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  refine ⟨s, ?_, hcard⟩
  intro v hv w hw hne
  have hv' : C v = c := (Finset.mem_filter.mp (hs hv)).2
  have hw' : C w = c := (Finset.mem_filter.mp (hs hw)).2
  exact ⟨hne, fun hadj => C.valid hadj (hv'.trans hw'.symm)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_341926.main := by
  classical
  intro h₁ h₂ G
  by_cases hG : G.Colorable 11
  · exact Or.inr (h₁ G hG)
  by_cases hGc : Gᶜ.Colorable 11
  · exact Or.inl (by simpa only [compl_compl] using h₁ Gᶜ hGc)
  by_cases hK : ∃ s : Finset (Fin 47), G.IsNClique 5 s
  · exact Or.inl hK
  · exact Or.inr (h₂ G hG hGc (fun s hs => hK ⟨s, hs⟩))

end OMA.R_mo_341926_R1
