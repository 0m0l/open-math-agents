import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A closed manifold with nonzero first Postnikov class of BDiff

Source: https://mathoverflow.net/questions/254861/do-there-exist-closed-manifolds-m-with-bdiffm-having-nontrivial-first-post
Credit: @Cameron-Lyons

Bruce Bartlett asks for examples. We state the answer by exhibiting
a closed connected smooth three-manifold with an order-two component
on which the first Postnikov class is already nonzero.

Use the obstruction definition of the first k-invariant. For a
topological group G, choose representatives of components and paths
relating their products to the representatives. The associativity
loops on triples represent k in H³(π₀G, π₁G). On a cyclic subgroup
of order two there is only one nonidentity representative f, one
normalized path H from the identity to f², and one triple to fill.
Its two paths are f H and H f from f to f³. Changing H realizes all
normalized two-cochains. Consequently the restricted class vanishes
exactly if some H admits a relative homotopy between these paths.

Here G is the smooth diffeomorphism group. A jointly smooth family
of diffeomorphisms on a closed manifold gives a path in G. To
certify nonvanishing we rule out even a filling in continuous maps
after evaluation at a single fixed point. This is stronger than
ruling out the required filling in G. All paths and squares below
are continuous on the actual manifold. The chart model has no
boundary.
-/

namespace OMA.S_mo_254861

open Function Filter Set unitInterval
open scoped Classical Topology Manifold ContDiff

noncomputable section

abbrev Three := ℝ × ℝ × ℝ

/-- Evaluation of the normalized associativity diagram for the
triple (f,f,f) at a fixed point p. The first parameter of K
is the parameter of the relative homotopy. -/
def evaluatedFilling {M : Type} [TopologicalSpace M] (f : M ≃ₜ M) (p : M) : Prop :=
  ∃ H : C(I × M, M), (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = f (f x)) ∧
    ∃ K : C(I × I, M),
      (∀ t, K (0,t) = f (H (t,p))) ∧ (∀ t, K (1,t) = H (t,f p)) ∧
      (∀ u, K (u,0) = f p) ∧ (∀ u, K (u,1) = f (f (f p)))

/-- The component of f has order two, and even the evaluated
associativity obstruction cannot be removed by choosing a new H. -/
def detected {M : Type} [TopologicalSpace M] [ChartedSpace Three M]
    (f : M ≃ₜ M) : Prop :=
  ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ f ∧
  ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ f.symm ∧
  (¬ ∃ H : C(I × M, M), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = f x) ∧
  (∃ a : ℝ → M ≃ₜ M,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Three)) 𝓘(ℝ, Three) ∞
      (fun z : ℝ × M => a z.1 z.2) ∧
    (∀ x, a 0 x = x) ∧ (∀ x, a 1 x = f (f x))) ∧
  ∃ p : M, f p = p ∧ ¬ evaluatedFilling f p

theorem main : ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace Three M),
    T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ ConnectedSpace M ∧
    IsManifold 𝓘(ℝ, Three) ∞ M ∧ ∃ f : M ≃ₜ M, detected f := by
  sorry

end

end OMA.S_mo_254861
