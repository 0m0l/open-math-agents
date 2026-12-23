import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2

-- Credit: @bigdegenenergy.

/-- The case where at least one of the two graphs admits an 11-coloring. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 46),
    (G.Colorable 11 ∨ (Gᶜ).Colorable 11) →
      (¬ G.CliqueFree 5 ∨ ¬ (Gᶜ).CliqueFree 5)

/-- The remaining case: neither the graph nor its complement admits an 11-coloring. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 46),
    ¬ G.Colorable 11 → ¬ (Gᶜ).Colorable 11 →
      (¬ G.CliqueFree 5 ∨ ¬ (Gᶜ).CliqueFree 5)

private lemma compl_not_cliqueFree_of_colorable (G : SimpleGraph (Fin 46))
    (h : G.Colorable 11) : ¬ (Gᶜ).CliqueFree 5 := by
  classical
  obtain ⟨C⟩ := h
  -- If every color class had at most four vertices, there would be at most 44.
  have hcount : Fintype.card (Fin 11) * 4 < Fintype.card (Fin 46) := by
    simp
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun v : Fin 46 => C v) hcount
  obtain ⟨s, hs, hsCard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  have hclique : (Gᶜ).IsNClique 5 s := by
    refine ⟨?_, hsCard⟩
    intro u hu v hv huv
    have hu' : C u = c := (Finset.mem_filter.mp (hs hu)).2
    have hv' : C v = c := (Finset.mem_filter.mp (hs hv)).2
    exact (SimpleGraph.compl_adj G u v).2 ⟨huv, fun hadj => C.valid hadj (hu'.trans hv'.symm)⟩
  exact hclique.not_cliqueFree

theorem colorable_case : H1 := by
  intro G h
  rcases h with h | h
  · exact Or.inr (compl_not_cliqueFree_of_colorable G h)
  · exact Or.inl (by simpa only [compl_compl] using compl_not_cliqueFree_of_colorable (Gᶜ) h)

theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_five_five_upper_bound := by
  classical
  intro h1 h2 G hFree
  have hClique : ¬ G.CliqueFree 5 ∨ ¬ (Gᶜ).CliqueFree 5 := by
    by_cases hG : G.Colorable 11
    · exact h1 G (Or.inl hG)
    · by_cases hGc : (Gᶜ).Colorable 11
      · exact h1 G (Or.inr hGc)
      · exact h2 G hG hGc
  exact hClique.elim (fun h => h hFree.1) (fun h => h hFree.2)

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2
