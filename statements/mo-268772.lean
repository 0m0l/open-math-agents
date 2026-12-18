import Mathlib

/-!
# Loop space functor and sequential colimits of inclusions
Source: https://mathoverflow.net/questions/268772

The asker wants to know whether the canonical map from the sequential
topological colimit of based loop spaces to the based loop space of the
colimit of Hausdorff inclusions is a homeomorphism, with the compact-open
topology on loops.

The answer in ordinary topological spaces is negative. The theorem
exhibits a Hausdorff space with nested subspaces whose union has the
final topology, a common base point, and a subset of its loop space
with closed preimage in each stage loop space but which fails to be
closed in the ambient loop space. This refutes the homeomorphism using
the defining closed sets of the sequential colimit topology. Mathlib
models based loops as unit interval paths with equal endpoints, which
also describes based maps from the circle. The page contains a comment
about compactly generated spaces but gives no answer in the stated
compact-open topology.
-/

namespace OMA.S_mo_268772

def extendLoop {X : Type} [TopologicalSpace X] {K : Set X} {x : X} (hx : x ∈ K)
    (p : Path (⟨x, hx⟩ : K) ⟨x, hx⟩) : Path x x :=
  p.map continuous_subtype_val

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (K : ℕ → Set X) (x : X) (hx : ∀ n, x ∈ K n),
      Monotone K ∧ (⋃ n, K n) = Set.univ ∧
      (∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (((↑) : K n → X) ⁻¹' U)) ∧
      ∃ B : Set (Path x x),
        (∀ n, IsClosed (extendLoop (hx n) ⁻¹' B)) ∧ ¬ IsClosed B := by
  sorry

end OMA.S_mo_268772
