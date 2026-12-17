import OMAStatements.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-!
# Reduction R3 of Negami's Planar Cover Conjecture Separating Planar vs Non-Planar Graphs

Separates connected finite graphs into:
- `H1`: every finite planar graph embeds into the real projective plane (`ℝP²`),
- `H2`: every connected finite graph embedding into `ℝP²` admits a finite planar cover
  (the universal 2-sheeted `S² → ℝP²` cover direction),
- `H3`: every connected non-planar graph admitting a finite planar cover embeds into `ℝP²`
  (the open direction of Negami's conjecture).
-/

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3

/-- Every finite planar graph embeds into the real projective plane. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Embeds (X := EuclideanSpace ℝ (Fin 2)) G → Embeds (X := ProjectivePlane) G

/-- Every finite graph embedding into the real projective plane admits a finite planar cover. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

/-- Every connected non-planar finite graph with a finite planar cover embeds into `ℝP²`. -/
def H3 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    ¬ Embeds (X := EuclideanSpace ℝ (Fin 2)) G →
    HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers.main := by
  intro h1 h2 h3 V _ G hconn
  constructor
  · intro hcov
    by_cases hpl : Embeds (X := EuclideanSpace ℝ (Fin 2)) G
    · exact h1 V G hpl
    · exact h3 V G hconn hpl hcov
  · exact h2 V G

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3
