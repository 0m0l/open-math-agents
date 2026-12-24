import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# MO 501373. Discrete versus topological bundle coefficients

https://mathoverflow.net/questions/501373

The coefficient convention matters. A nonzero literally discrete complex
vector space cannot have a continuous scalar action by the usual complex
numbers, already on a point. With a common topological coefficient sheaf,
the discrete-to-topological construction uses extension of scalars. This
is the convention in the answer on the original thread.

On the basis of trivializing open sets with compact parameter spaces, take
A to be discrete sections of the coefficient sheaf and B the corresponding
topological sections. A local frame identifies a finite rank bundle with
a finite product of copies of the coefficient sheaf. The two inputs are
therefore B ⊗_A A^r and B^r. The former computes the derived tensor locally
because A^r is free. Under restriction and change of frame, the first uses
the tensor of the two restriction maps and the original transition matrix,
the second uses the transition matrix with coefficients mapped to B.

We prove an isomorphism of the actual additive presheaves on this chart
basis, compatible with all changes of frame and changes of compact parameter.
In particular any functor on these diagrams, including sheafification
followed by derived global sections, gives isomorphic outputs. No equality
of cohomology groups, comparison of resolutions or common acyclic cover
is assumed. This comparison does not identify forgetting the condensed
structure with applying an arbitrary forgetful functor before deriving.
-/
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace OMA.S_mo_501373

variable {C : Type} [Category.{0} C] {r : ℕ}
def act {A : Type} [CommRing A] (m : Fin r → Fin r → A) (v : Fin r → A) (i : Fin r) :=
  ∑ j, m i j * v j

structure Charts (C : Type) [Category.{0} C] (r : ℕ) where
  A : C → Type
  B : C → Type
  [ringA : ∀ i, CommRing (A i)]
  [ringB : ∀ i, CommRing (B i)]
  [scalars : ∀ i, Algebra (A i) (B i)]
  ra : ∀ {i j : C}, (i ⟶ j) → A i →+* A j
  rb : ∀ {i j : C}, (i ⟶ j) → B i →+* B j
  compat : ∀ {i j : C} (f : i ⟶ j) (x : A i),
    rb f (algebraMap (A i) (B i) x) = algebraMap (A j) (B j) (ra f x)
  matrix : ∀ {i j : C}, (i ⟶ j) → Fin r → Fin r → A j
  extended : C ⥤ AddCommGrpCat.{0}
  topological : C ⥤ AddCommGrpCat.{0}
  e : ∀ i, (B i ⊗[A i] (Fin r → A i)) ≃+ extended.obj i
  t : ∀ i, (Fin r → B i) ≃+ topological.obj i
  changeE : ∀ {i j : C} (f : i ⟶ j) (b : B i) (v : Fin r → A i),
    extended.map f (e i (b ⊗ₜ[A i] v)) =
      e j (rb f b ⊗ₜ[A j] act (matrix f) (ra f ∘ v))
  changeT : ∀ {i j : C} (f : i ⟶ j) (v : Fin r → B i),
    topological.map f (t i v) =
      t j (act (fun l m => algebraMap (A j) (B j) (matrix f l m)) (rb f ∘ v))

instance (D : Charts C r) (i : C) : CommRing (D.A i) := D.ringA i
instance (D : Charts C r) (i : C) : CommRing (D.B i) := D.ringB i
instance (D : Charts C r) (i : C) : Algebra (D.A i) (D.B i) := D.scalars i

theorem main :
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
      [DiscreteTopology Y] [ContinuousSMul ℂ Y], Subsingleton Y) ∧
    (∀ {C : Type} [Category.{0} C] (r : ℕ) (D : Charts C r),
      ∃ e : D.extended ≅ D.topological,
        (∀ (i : C) (b : D.B i) (v : Fin r → D.A i),
          e.hom.app i (D.e i (b ⊗ₜ[D.A i] v)) =
            D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b)) ∧
        (∀ {T : Type 1} [Category.{1} T] (F : (C ⥤ AddCommGrpCat.{0}) ⥤ T),
          Nonempty (F.obj D.extended ≅ F.obj D.topological))) := by
  sorry
end OMA.S_mo_501373
