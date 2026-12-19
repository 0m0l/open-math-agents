import Mathlib

/-!
https://mathoverflow.net/questions/194691

For the canonical comparison from a commutative square to its mapping-path
homotopy pullback, take the height projection of the comparison's mapping
cylinder. That projection is a quasifibration exactly when the original
square is homotopy cartesian.

We use the CW-test characterization of weak homotopy equivalences: a map
induces bijections on unbased homotopy classes out of every CW complex.
The equivalence with the homotopy-group characterization follows from CW
approximation and the Whitehead theorem for maps with CW source.
-/

open Function Set Topology
open scoped unitInterval

universe u

namespace OMA.S_mo_194691

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- The weak homotopy equivalence condition expressed using CW test spaces. -/
def WeakEquiv (f : C(A, B)) : Prop :=
  ∀ (K : Type u) [TopologicalSpace K], CWComplex (univ : Set K) →
    (∀ h : C(K, B), ∃ g : C(K, A), (f.comp g).Homotopic h) ∧
    (∀ g h : C(K, A), (f.comp g).Homotopic (f.comp h) → g.Homotopic h)

/-- The mapping-path homotopy pullback, with the compact-open topology on paths. -/
def PathPullback {X E B : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace B] (b : C(X, B)) (p : C(E, B)) :=
  {z : X × E × C(I, B) // z.2.2 0 = p z.2.1 ∧ z.2.2 1 = b z.1}

instance {X E B : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace B] (b : C(X, B)) (p : C(E, B)) :
    TopologicalSpace (PathPullback b p) :=
  inferInstanceAs (TopologicalSpace {z : X × E × C(I, B) //
    z.2.2 0 = p z.2.1 ∧ z.2.2 1 = b z.1})

/-- The comparison uses the constant path provided by commutativity. -/
def comparison {Y X E B : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace B]
    (a : C(Y, X)) (e : C(Y, E)) (b : C(X, B)) (p : C(E, B))
    (h : ∀ y, p (e y) = b (a y)) : C(Y, PathPullback b p) :=
  ⟨fun y => ⟨(a y, e y, ContinuousMap.const I (p (e y))), rfl, h y⟩, by
    change Continuous (fun y => (⟨(a y, e y, ContinuousMap.const I (p (e y))),
      rfl, h y⟩ : {z : X × E × C(I, B) // _}))
    fun_prop⟩

/-- The canonical map from a strict fiber to the mapping-path homotopy fiber. -/
def fiberComparison {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) (b : B) :
    C({a : A // p a = b}, PathPullback (ContinuousMap.const Unit b) p) :=
  comparison (ContinuousMap.const _ ()) ⟨Subtype.val, continuous_subtype_val⟩
    (ContinuousMap.const Unit b) p (fun a => a.property)

/-- A quasifibration has weak equivalences as all its fiber comparisons. -/
def Quasifibration {A : Type u} {B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) : Prop :=
  ∀ b, WeakEquiv (fiberComparison p b)

/-- The underlying set of the mapping cylinder, with endpoint representatives normalized. -/
structure Cylinder (_f : C(A, B)) where
  repr : (A × {t : I // t ≠ 1}) ⊕ B

open Classical in
/-- The quotient map identifying the top of the cylinder via the original map. -/
noncomputable def cylinderQuotient (f : C(A, B)) : (A × I) ⊕ B → Cylinder f
  | .inl z => if h : z.2 = 1 then ⟨.inr (f z.1)⟩ else ⟨.inl (z.1, ⟨z.2, h⟩)⟩
  | .inr z => ⟨.inr z⟩

noncomputable instance (f : C(A, B)) : TopologicalSpace (Cylinder f) :=
  TopologicalSpace.coinduced (cylinderQuotient f) inferInstance

/-- The height of a point in the mapping cylinder. -/
def height (f : C(A, B)) : C(Cylinder f, I) :=
  ⟨fun w => w.repr.elim (fun z => z.2.1) (fun _ => 1), by
    apply continuous_coinduced_dom.mpr
    apply continuous_sum_dom.mpr
    constructor
    · convert (continuous_snd : Continuous (Prod.snd : A × I → I)) using 1
      funext z
      change Sum.elim _ _ (cylinderQuotient f (Sum.inl z)).repr = z.2
      by_cases h : z.2 = 1
      · rw [cylinderQuotient, dif_pos h, h]; rfl
      · rw [cylinderQuotient, dif_neg h]; rfl
    · exact continuous_const⟩

/-- The height projection is the required quasifibration test. -/
theorem main : ∀ (Y X E B : Type u) [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace B]
    (a : C(Y, X)) (e : C(Y, E)) (b : C(X, B)) (p : C(E, B))
    (h : ∀ y, p (e y) = b (a y)),
    WeakEquiv (comparison a e b p h) ↔ Quasifibration (height (comparison a e b p h)) := by sorry

end OMA.S_mo_194691
