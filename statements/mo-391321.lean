import Mathlib

/-!
# Uniform lattices without a torsion-free finite-index subgroup

Source: https://mathoverflow.net/questions/391321
Credit: @xstreck1

The final question asks for a simply connected ambient Lie group and a
uniform lattice. The earlier finite-cover counterexamples to the general
question do not establish this refined existence statement.
-/

namespace OMA.S_mo_391321

open scoped Manifold ContDiff

/-- A uniform lattice is discrete with compact quotient. To obstruct virtual
torsion-freeness, every finite-index subgroup must contain nonidentity torsion. -/
def HasUniformLatticeWithTorsion (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ Γ : Subgroup G, DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
    ∀ H : Subgroup Γ, H.FiniteIndex → ∃ h : H, h ≠ 1 ∧ IsOfFinOrder h

theorem main :
    ∃ (n : ℕ) (G : Type) (grp : Group G) (top : TopologicalSpace G),
    letI := grp
    letI := top
    ∃ atlas : ChartedSpace (Fin n → ℝ) G,
    letI := atlas
    ∃ smooth : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ G,
    letI := smooth
    letI : LieGroup 𝓘(ℝ, Fin n → ℝ) (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]
      infer_instance
    T2Space G ∧ SecondCountableTopology G ∧ SimplyConnectedSpace G ∧
    LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, Fin n → ℝ) G) ∧
    HasUniformLatticeWithTorsion G := by
  sorry

end OMA.S_mo_391321
