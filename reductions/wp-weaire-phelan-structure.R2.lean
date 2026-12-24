import OMAStatements.S_wp_weaire_phelan_structure

/-!
# Reduction of the Kelvin Problem (Weaire-Phelan Optimality) via Periodic Approximation

We decouple the optimality of a relaxed A15-equivariant Weaire-Phelan foam into two
independent geometric measure theory subgoals:

- `H1`: Existence of an A15-equivariant homeomorphism `h` whose deformed Weaire-Phelan foam
  is a unit partition minimizing `cost` among all cubic-lattice-periodic unit partitions.
- `H2`: Periodic approximation theorem for 3D unit partitions: every unit partition can be
  approximated within arbitrarily small additive `cost` tolerance `ε > 0` by a
  cubic-lattice-periodic unit partition.
-/

namespace OMA.R_wp_weaire_phelan_structure_R2

open OMA.S_wp_weaire_phelan_structure MeasureTheory Filter Set
open scoped ENNReal NNReal

/-- Subgoal 1: A relaxed A15-equivariant Weaire-Phelan foam attains the minimum `cost`
among all cubic-lattice-periodic unit partitions of `ℝ³`. -/
def H1 : Prop :=
  ∃ h : Space ≃ₜ Space,
    (∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x)) ∧
    let foam := (fun p => h '' chamber p) '' sites
    unitPartition foam ∧
    ∀ pcells, unitPartition pcells →
      (∃ T : ℝ, 0 < T ∧
        ∀ z : Fin 3 → ℤ, ∀ C ∈ pcells,
          (fun x : Space => x + WithLp.toLp 2 (fun i : Fin 3 => T * (z i : ℝ))) '' C ∈ pcells) →
      cost foam ≤ cost pcells

/-- Subgoal 2: Periodic approximation theorem — any unit partition of `ℝ³` can be
approximated within any positive `ε : ℝ≥0` in `cost` by a cubic-lattice-periodic
unit partition. -/
def H2 : Prop :=
  ∀ cells, unitPartition cells → ∀ ε : ℝ≥0, 0 < ε →
    ∃ pcells, unitPartition pcells ∧
      (∃ T : ℝ, 0 < T ∧
        ∀ z : Fin 3 → ℤ, ∀ C ∈ pcells,
          (fun x : Space => x + WithLp.toLp 2 (fun i : Fin 3 => T * (z i : ℝ))) '' C ∈ pcells) ∧
      cost pcells ≤ cost cells + (ε : ℝ≥0∞)

theorem main : H1 → H2 → type_of% @OMA.S_wp_weaire_phelan_structure.main := by
  intro h1 h2
  rcases h1 with ⟨h, heq, hup, hmin⟩
  refine ⟨h, heq, hup, fun cells hcells => ?_⟩
  by_cases htop : cost cells = ⊤
  · rw [htop]
    exact le_top
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    rcases h2 cells hcells ε hε with ⟨pcells, hpup, hper, hle⟩
    exact (hmin pcells hpup hper).trans hle

end OMA.R_wp_weaire_phelan_structure_R2
