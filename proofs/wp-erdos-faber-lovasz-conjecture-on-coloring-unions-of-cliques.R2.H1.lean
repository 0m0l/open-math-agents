import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2
import Mathlib

theorem OMA.solution : OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2.H1 := by
  intro V _ k C hcard hdisj hcov
  let e : ∀ i : Fin k, {v : V // v ∈ C i} ≃ Fin k := fun i => (C i).equivFinOfCardEq (hcard i)
  let idx : V → Fin k := fun v => Classical.choose (hcov v)
  have hmem : ∀ v : V, v ∈ C (idx v) := fun v => Classical.choose_spec (hcov v)
  have huniq : ∀ v j, v ∈ C j → idx v = j := by
    intro v j hv
    by_contra h
    exact Finset.disjoint_left.mp (hdisj (idx v) j h) (hmem v) hv
  have heq : ∀ {v : V} {i j : Fin k} (hi : v ∈ C i) (hj : v ∈ C j),
      i = j → e i ⟨v, hi⟩ = e j ⟨v, hj⟩ := by
    rintro v i _ hi hj rfl
    rfl
  refine ⟨SimpleGraph.Coloring.mk (fun v => e (idx v) ⟨v, hmem v⟩) ?_⟩
  intro x y hadj hcol
  have ⟨hne, j, hx, hy⟩ : x ≠ y ∧ ∃ j, x ∈ C j ∧ y ∈ C j := by
    rcases hadj with ⟨hne, ⟨j, hx, hy⟩ | ⟨j, hy, hx⟩⟩
    · exact ⟨hne, j, hx, hy⟩
    · exact ⟨hne, j, hx, hy⟩
  have hcol' : e j ⟨x, hx⟩ = e j ⟨y, hy⟩ :=
    (heq (hmem x) hx (huniq x j hx)).symm.trans (hcol.trans (heq (hmem y) hy (huniq y j hy)))
  exact hne (congrArg Subtype.val ((e j).injective hcol'))
