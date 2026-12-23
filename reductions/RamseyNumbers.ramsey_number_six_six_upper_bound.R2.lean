import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R2

-- Credit: @bigdegenenergy

/-- The case where at least one of the two complementary graphs is 32-colorable. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 165),
    (G.Colorable 32 ∨ (Gᶜ).Colorable 32) →
    ¬ (G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6)

/-- The remaining case: both chromatic numbers are at least 33. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 165),
    ¬ G.Colorable 32 → ¬ (Gᶜ).Colorable 32 →
    ¬ (G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6)

private theorem not_compl_cliqueFree_of_colorable (G : SimpleGraph (Fin 165))
    (h : G.Colorable 32) : ¬ (Gᶜ).CliqueFree 6 := by
  classical
  obtain ⟨C⟩ := h
  -- If every color fiber had at most five vertices, there would be at most 160.
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (f := fun v : Fin 165 => C v) (n := 5) (by norm_num [Fintype.card_fin])
  obtain ⟨s, hs, hsCard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  have hClique : (Gᶜ).IsNClique 6 s := by
    refine ⟨?_, hsCard⟩
    intro v hv w hw hvw
    have hvc := (Finset.mem_filter.mp (hs hv)).2
    have hwc := (Finset.mem_filter.mp (hs hw)).2
    exact (G.compl_adj v w).2 ⟨hvw, fun hn => C.valid hn (hvc.trans hwc.symm)⟩
  exact hClique.not_cliqueFree

theorem h1_proved : H1 := by
  intro G h hFree
  rcases h with hG | hGc
  · exact not_compl_cliqueFree_of_colorable G hG hFree.2
  · apply not_compl_cliqueFree_of_colorable (Gᶜ) hGc
    simpa only [compl_compl] using hFree.1

theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_six_six_upper_bound := by
  classical
  intro h1 h2 G
  by_cases hG : G.Colorable 32
  · exact h1 G (Or.inl hG)
  by_cases hGc : (Gᶜ).Colorable 32
  · exact h1 G (Or.inr hGc)
  · exact h2 G hG hGc

end OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R2
