import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.Compact

namespace OMA.S_mo_223291

universe u

/-- The universal property tested on finite discrete target groups. Any map on
the basis must send all but finitely many basis elements to the identity.
Finite targets suffice by taking the inverse limit over finite quotients. -/
def IsFreeProfinite (F : Type u) [Group F] [TopologicalSpace F] : Prop :=
  ∃ (ι : Type u) (b : ι → F),
    Function.Injective b ∧
    (∀ U : Set F, IsOpen U → (1 : F) ∈ U → {i : ι | b i ∉ U}.Finite) ∧
    (∀ (n : ℕ) [Group (Fin n)] (f : ι → Fin n),
      {i : ι | f i ≠ 1}.Finite →
      ∃! φ : F →* Fin n, (∀ x : Fin n, IsOpen (φ ⁻¹' {x})) ∧
        ∀ i, φ (b i) = f i)

/-- Topological finite generation in the ambient group. -/
def TopologicallyFG {F : Type u} [Group F] [TopologicalSpace F]
    (H : Subgroup F) : Prop :=
  ∃ s : Set F, s.Finite ∧ closure (Subgroup.closure s : Set F) = (H : Set F)

/-- MathOverflow 223291: the closed finitely generated subgroups are assumed
to generate the whole free profinite group topologically. -/
theorem main :
    ∀ (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F],
      IsFreeProfinite F →
      ∀ A B : Subgroup F, IsClosed (A : Set F) → IsClosed (B : Set F) →
        TopologicallyFG A → TopologicallyFG B →
        closure ((A ⊔ B : Subgroup F) : Set F) = Set.univ →
        TopologicallyFG (A ⊓ B) := by
  sorry

end OMA.S_mo_223291
