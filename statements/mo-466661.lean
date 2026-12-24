import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
Source: https://mathoverflow.net/questions/466661
Credit: @Kay0k1

Examples with a faithful action on a closed manifold. For any compact
Hausdorff X take the additive group of continuous real functions on X.
In the contractible total space model of BG use translations on G itself:
the bundle over a point is globally trivial, the total space contractible,
and the orbit space a singleton. This is the empty product of
Eilenberg-MacLane spaces, even before rationalization. The principal
condition is recorded by the homeomorphism sending (f,g) to (f,f+g).

The group acts continuously and faithfully on X times a two-torus by
fibrewise translations with irrational slope. Thus one can take X to be
any closed manifold, for instance a circle. We establish the bundle
model and action, not comparison with a particular bar construction
or examples with nonzero rational homotopy of BG.
-/

namespace OMA.S_mo_466661


abbrev T := AddCircle (1 : ℝ)

noncomputable def shear {X : Type} [TopologicalSpace X] (a : ℝ)
    (f : C(X, ℝ)) (z : X × T × T) : X × T × T :=
  (z.1, (f z.1 : T) + z.2.1, ((a * f z.1 : ℝ) : T) + z.2.2)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (a : ℝ), Irrational a →
      ContractibleSpace C(X, ℝ) ∧
      (∃ e : (C(X, ℝ) × C(X, ℝ)) ≃ₜ (C(X, ℝ) × C(X, ℝ)),
        ∀ f g, e (f,g) = (f,f+g)) ∧
      Subsingleton (C(X, ℝ) ⧸ (⊤ : AddSubgroup C(X, ℝ))) ∧
      Continuous (fun p : C(X, ℝ) × (X × T × T) => shear a p.1 p.2) ∧
      (∀ z : X × T × T, shear a 0 z = z) ∧
      (∀ (f g : C(X, ℝ)) z, shear a (f+g) z = shear a f (shear a g z)) ∧
      Function.Injective (shear (X := X) a) := by
  sorry

end OMA.S_mo_466661
