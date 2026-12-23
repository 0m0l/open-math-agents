import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
MathOverflow 94903: The topology of `C_0^∞(M)`.
https://mathoverflow.net/questions/94903

Describes the projective and locally convex inductive limit topologies on spaces of smooth
functions (`C^∞(M) = lim← C^k(M)` and `C_c^∞(M) = lim→ C_K^∞(M)`) and their continuous duals
(distributions `E'` and `D'`):
1. Projective limit duality: for a topology defined by a nonempty directed family of seminorms
   `p : SeminormFamily ℝ E ι`, a linear functional `f : E →ₗ[ℝ] ℝ` is continuous if and only if
   it factors through a single seminorm `p i` (`∃ i, ∃ C ≥ 0, ∀ x, |f x| ≤ C * p i x`).
2. Locally convex inductive limit duality: for the finest locally convex vector-space topology
   on `E` making a family of linear maps `ι_i : E_i →ₗ[ℝ] E` continuous, a linear functional
   `f : E →ₗ[ℝ] ℝ` is continuous if and only if every composition `f ∘ ι_i` is continuous.
-/

namespace OMA.S_mo_94903

/-- The locally convex inductive limit topology on an `ℝ`-vector space `E` with respect to
a family of linear maps `ι i : F i →ₗ[ℝ] E` from topological spaces `F i`: the finest
(`sInf` in `TopologicalSpace`) locally convex vector-space topology making every `ι i`
continuous. -/
abbrev lcInductiveTopology {I : Type*} {F : I → Type*} [∀ i, TopologicalSpace (F i)]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ι : ∀ i, F i → E) : TopologicalSpace E :=
  sInf { t : TopologicalSpace E |
    let _ := t
    LocallyConvexSpace ℝ E ∧
    IsTopologicalAddGroup E ∧
    ContinuousSMul ℝ E ∧
    ∀ i, Continuous (ι i) }

/-- Characterization of continuous linear functionals on projective limits of seminormed spaces
(such as `C^∞(M) = lim← C^k(M)`) and on locally convex inductive limits (such as
`C_c^∞(M) = lim→ C_K^∞(M)`). -/
theorem main :
    (∀ {E ι : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Nonempty ι]
      (p : SeminormFamily ℝ E ι),
      WithSeminorms p → Directed (· ≤ ·) p →
      ∀ f : E →ₗ[ℝ] ℝ,
        Continuous f ↔ ∃ i : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * p i x) ∧
    (∀ {I E : Type} {F : I → Type} [∀ i, TopologicalSpace (F i)]
      [AddCommGroup E] [Module ℝ E] (ι : ∀ i, F i → E) (f : E →ₗ[ℝ] ℝ),
      @Continuous E ℝ (lcInductiveTopology ι) _ f ↔ ∀ i, Continuous (f ∘ ι i)) := by
  sorry

end OMA.S_mo_94903
