import Mathlib

/-!
# Scheme of relative connected components

Source: https://mathoverflow.net/questions/325871
Asked by Antoine Ducros. Formalization credit: @evnsnclr.

Let Y → X be flat and finitely presented with geometrically reduced fibers.
If every connected component of every fiber over a residue field is geometrically
connected, is Romagny's relative geometric connected-component space a scheme?

The opening assumption of finite presentation means local finite presentation
together with quasi-compactness and quasi-separatedness. In the hypothesis about
components of a fiber, each component carries its open subscheme structure.
The fibers are of finite type over fields, so their connected components are open.
In the description of the relative functor, a geometric point is a map from the
spectrum of an algebraically closed field, and the fiber of an open subscheme is
identified with its open inverse image in the geometric fiber. All schemes and
geometric-point fields are taken in the same arbitrary universe, as in Mathlib's
geometric fiber predicates.

The question grants Romagny's algebraic-space representability result. Asking
whether that representing space is a scheme is equivalent to asking whether the
same functor admits a representing scheme over X. The open over the representing
scheme is the universal element, and its base changes give the representing
bijections. The structure map of a scheme representative would inherit the
étaleness and finite presentation given by Romagny's result.

Not stated here: the suggested general implication from split fibers of an étale
algebraic space to scheme representability. The theorem concerns the relative
component functor of the given morphism.

Controls: Over X = Spec F₂, enumerated all opens for Y and T each a disjoint
union of zero, one, or two copies of X. In all nine cases the opens selecting a
singleton in each fiber were exactly the graphs of maps T → Y over X.
-/

namespace OMA.S_mo_325871

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Each connected component of each residue-field fiber is geometrically connected. -/
def FiberComponentsGeometricallyConnected {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ (x : X) (y : f.fiber x), ∃ C : (f.fiber x).Opens,
    (C : Set (f.fiber x)) = connectedComponent y ∧
      GeometricallyConnected (C.ι ≫ f.fiberToSpecResidueField x)

/-- An open subscheme selects one connected component in every geometric fiber. -/
def IsRelativeComponent {A T : Scheme.{u}} (h : A ⟶ T) (U : A.Opens) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
    ∃ y : (pullback h t : Scheme.{u}),
      ((pullback.fst h t) ⁻¹ᵁ U : Set (pullback h t : Scheme.{u})) = connectedComponent y

/-- The relative geometric connected-component functor is represented by a scheme over X. -/
theorem main :
    ∀ {X Y : Scheme.{u}} (f : Y ⟶ X),
      LocallyOfFinitePresentation f → QuasiCompact f → QuasiSeparated f →
      Flat f → GeometricallyReduced f → FiberComponentsGeometricallyConnected f →
      ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (U : (pullback f p).Opens),
        IsRelativeComponent (pullback.snd f p) U ∧
          ∀ (T : Scheme.{u}) (q : T ⟶ X),
            Set.BijOn
              (fun g : { g : T ⟶ Z // g ≫ p = q } =>
                (pullback.map f q f p (𝟙 Y) g.val (𝟙 X)
                  (by simp) (by simpa using g.property.symm)) ⁻¹ᵁ U)
              Set.univ {W | IsRelativeComponent (pullback.snd f q) W} := by
  sorry

end OMA.S_mo_325871
