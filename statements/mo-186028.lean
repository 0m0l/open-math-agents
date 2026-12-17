import Mathlib

/-!
# A Karrass–Solitar or Ivanov–Schupp property for profinite groups

Pablo asked whether a finitely generated closed subgroup of infinite index in a
nonabelian free profinite group meets some nontrivial closed normal subgroup
only in the identity. https://mathoverflow.net/questions/186028
-/

namespace OMA.S_mo_186028

open Filter Topology

universe u

/-- A free profinite basis converges to the identity. Every map from the basis
converging to the identity in a profinite target extends uniquely and continuously.
See M. Jarden, *On free profinite groups of uncountable rank*, §1.2. -/
def IsFreeProfiniteGroup (F : ProfiniteGrp.{u}) : Prop :=
  ∃ B : Set F,
    (Subgroup.closure B).topologicalClosure = ⊤ ∧
    Tendsto ((↑) : B → F) cofinite (𝓝 1) ∧
    ∀ (G : ProfiniteGrp.{u}) (f : B → G), Tendsto f cofinite (𝓝 1) →
      ∃! φ : F →ₜ* G, ∀ b : B, φ b = f b

/-- Finite generation is taken in the profinite topology. -/
def TopologicallyFG {F : ProfiniteGrp.{u}} (H : Subgroup F) : Prop :=
  ∃ s : Finset F, (Subgroup.closure (s : Set F)).topologicalClosure = H

theorem main :
    ∀ (F : ProfiniteGrp.{u}), IsFreeProfiniteGroup F →
      (∃ x y : F, x * y ≠ y * x) →
      ∀ H : Subgroup F, IsClosed (H : Set F) → TopologicallyFG H → Infinite (F ⧸ H) →
        ∃ N : Subgroup F, N ≠ ⊥ ∧ N.Normal ∧ IsClosed (N : Set F) ∧ N ⊓ H = ⊥ := by
  sorry

end OMA.S_mo_186028
