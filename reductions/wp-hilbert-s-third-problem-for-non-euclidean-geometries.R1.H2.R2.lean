import OMAReductions.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1

/-!
Splits `wp-hilbert-s-third-problem-for-non-euclidean-geometries.R1.H2` (the Dehn-volume kernel
question for signed tetrahedral chains) into spherical `3`-space (`Geometry.spherical`) and
hyperbolic `3`-space (`Geometry.hyperbolic`).
-/

open OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries
open scoped BigOperators

namespace OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1_H2_R2

/-- Kernel of volume and Dehn invariant in spherical `3`-space (`Geometry.spherical`). -/
def H1 : Prop :=
  let gen : Tetrahedron .spherical → FreeAbelianGroup (Tetrahedron .spherical) :=
    FreeAbelianGroup.of
  let rel : AddSubgroup (FreeAbelianGroup (Tetrahedron .spherical)) :=
    AddSubgroup.closure {d |
      (∃ A B : Tetrahedron .spherical, Congruent A B ∧ d = gen A - gen B) ∨
      (∃ (T : Tetrahedron .spherical) (U : Polyhedron .spherical),
        region U = closedTetrahedron T ∧ d = gen T - ∑ i, gen (U.piece i))}
  ∀ z : FreeAbelianGroup (Tetrahedron .spherical),
    (FreeAbelianGroup.lift (fun T : Tetrahedron .spherical =>
      geometricVolume .spherical (closedTetrahedron T))) z = 0 →
    (FreeAbelianGroup.lift (fun T : Tetrahedron .spherical => tetrahedronDehn T)) z = 0 →
    z ∈ rel

/-- Kernel of volume and Dehn invariant in hyperbolic `3`-space (`Geometry.hyperbolic`). -/
def H2 : Prop :=
  let gen : Tetrahedron .hyperbolic → FreeAbelianGroup (Tetrahedron .hyperbolic) :=
    FreeAbelianGroup.of
  let rel : AddSubgroup (FreeAbelianGroup (Tetrahedron .hyperbolic)) :=
    AddSubgroup.closure {d |
      (∃ A B : Tetrahedron .hyperbolic, Congruent A B ∧ d = gen A - gen B) ∨
      (∃ (T : Tetrahedron .hyperbolic) (U : Polyhedron .hyperbolic),
        region U = closedTetrahedron T ∧ d = gen T - ∑ i, gen (U.piece i))}
  ∀ z : FreeAbelianGroup (Tetrahedron .hyperbolic),
    (FreeAbelianGroup.lift (fun T : Tetrahedron .hyperbolic =>
      geometricVolume .hyperbolic (closedTetrahedron T))) z = 0 →
    (FreeAbelianGroup.lift (fun T : Tetrahedron .hyperbolic => tetrahedronDehn T)) z = 0 →
    z ∈ rel

theorem main : H1 → H2 →
    OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H2 := by
  intro h1 h2 g
  cases g with
  | spherical => exact h1
  | hyperbolic => exact h2

end OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1_H2_R2
