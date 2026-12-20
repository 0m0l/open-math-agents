import Mathlib

/-!
# Strictly closed image of a multiplier algebra map

Source: https://mathoverflow.net/questions/377373#comment957284_377373

The question asks for sufficient conditions for a strict linear map from (M(A)) to (M(B))
to have strictly closed image. Its first case concerns strict *-homomorphisms. Narutaka
Ozawa's comment asserts that in this case the image is strictly closed if the map is
unital and (A) is sigma-unital. We formalize that assertion.

The multiplier algebra is Mathlib's algebra of double centralizers. Its strict topology
is the topology of pointwise norm convergence on both actions on the original algebra.
A map is strict if it is norm-continuous and strictly continuous on norm-bounded subsets.
Sigma-unitality means the existence of a sequence of positive contractions that is a
two-sided approximate identity.
-/

namespace OMA.S_mo_377373

open Filter Topology

abbrev Mult (A : Type*) [NonUnitalCStarAlgebra A] := DoubleCentralizer ℂ A

/-- Record the left and right actions of a multiplier on the original algebra. -/
noncomputable def actions (A : Type*) [NonUnitalCStarAlgebra A] (m : Mult A) : A → A × A :=
  fun a => (m.fst a, m.snd a)

/-- The strict topology uses the product of the norm topologies on the action values. -/
noncomputable def strictTopology (A : Type*) [NonUnitalCStarAlgebra A] : TopologicalSpace (Mult A) :=
  TopologicalSpace.induced (actions A) inferInstance

/-- Continuity on all closed norm balls is equivalent to continuity on all bounded subsets. -/
def IsStrict {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : Mult A → Mult B) : Prop :=
  Continuous f ∧
    ∀ r : ℝ, @ContinuousOn (Mult A) (Mult B) (strictTopology A) (strictTopology B)
      f {m | ‖m‖ ≤ r}

/-- A countable two-sided approximate identity of positive contractions. -/
def SigmaUnital (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ e : ℕ → A,
    (∀ n, ‖e n‖ ≤ 1 ∧ ∃ a : A, e n = star a * a) ∧
    ∀ a : A, Tendsto (fun n => e n * a) atTop (𝓝 a) ∧
      Tendsto (fun n => a * e n) atTop (𝓝 a)

theorem main :
    ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
      SigmaUnital A → ∀ f : Mult A →⋆ₐ[ℂ] Mult B, IsStrict f →
        @IsClosed (Mult B) (strictTopology B) (Set.range f) := by
  sorry

end OMA.S_mo_377373
