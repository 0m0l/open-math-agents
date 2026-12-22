import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/- MO 110584, Alexander Chervov. Can an isomorphism of quotient
stacks for a fixed algebraic group change invariant functions or
turn fixed points into positive-dimensional orbits?

Use the principal bibundle presentation of an equivalence. In sheaves
on the big fppf site take P = X ×_[X/G] Y using the given equivalence.
The two atlas projections are torsors. Covers are effective epis and
lift generalized points after an epi base change. We work in any
category with precisely these data, writing actions and the torsor
bijections on all test objects, not just field-valued points.
For regular functions take A to be the affine line ring object.

The second conclusion describes the isomorphism of stabilizer group
functors by its graph: both projections are bijective onto the
respective stabilizers and the matching respects products and pullback.
No assertion about a bare set of orbits or the separate orbit-method
question is intended. -/
namespace OMA.S_mo_110584
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {G X Y P A : C}
variable [∀ U : C, Group (U ⟶ G)]

structure Act (G X : C) [∀ U : C, Group (U ⟶ G)] where
  act : ∀ {U : C}, (U ⟶ G) → (U ⟶ X) → (U ⟶ X)
  unit : ∀ {U : C} (x : U ⟶ X), act 1 x = x
  mul : ∀ {U : C} (g h : U ⟶ G) (x : U ⟶ X), act (g*h) x = act g (act h x)
  nat : ∀ {U V : C} (f : U ⟶ V) (g : V ⟶ G) (x : V ⟶ X),
    f ≫ act g x = act (f ≫ g) (f ≫ x)

def cover (p : P ⟶ X) : Prop := EffectiveEpi p ∧
  ∀ {U : C} (x : U ⟶ X), ∃ (V : C) (f : V ⟶ U) (_ : Epi f) (t : V ⟶ P), t ≫ p = f ≫ x

structure Bridge (a : Act G X) (b : Act G Y) (p : P ⟶ X) (q : P ⟶ Y)
    (L R : Act G P) : Prop where
  cp : cover p
  cq : cover q
  left : ∀ {U : C} g (t : U ⟶ P), L.act g t ≫ p = a.act g (t ≫ p)
  right : ∀ {U : C} g (t : U ⟶ P), R.act g t ≫ q = b.act g (t ≫ q)
  overP : ∀ {U : C} (s t : U ⟶ P), s ≫ p = t ≫ p ↔ ∃! h, R.act h s = t
  overQ : ∀ {U : C} (s t : U ⟶ P), s ≫ q = t ≫ q ↔ ∃! g, L.act g s = t
  freeL : ∀ {U : C} (t : U ⟶ P), Function.Injective (fun g => L.act g t)
  freeR : ∀ {U : C} (t : U ⟶ P), Function.Injective (fun g => R.act g t)
  comm : ∀ {U : C} g h (t : U ⟶ P), L.act g (R.act h t) = R.act h (L.act g t)

def invariant (a : Act G X) (f : X ⟶ A) : Prop :=
  ∀ {U : C} (g : U ⟶ G) (x : U ⟶ X), a.act g x ≫ f = x ≫ f

def matchAt (L R : Act G P) {U : C} (t : U ⟶ P) (g h : U ⟶ G) : Prop :=
  L.act g (R.act h t) = t

theorem main : ∀ {C : Type u} [Category.{v} C] {G X Y P : C}
    [∀ U : C, Group (U ⟶ G)],
    (∀ {U V : C} (f : U ⟶ V) (g h : V ⟶ G), f ≫ (g*h) = (f ≫ g) * (f ≫ h)) →
    ∀ (a : Act G X) (b : Act G Y) (p : P ⟶ X) (q : P ⟶ Y) (L R : Act G P),
    Bridge a b p q L R →
    (∀ (A : C) [∀ U : C, CommRing (U ⟶ A)]
      (pull : ∀ {U V : C}, (U ⟶ V) → ((V ⟶ A) →+* (U ⟶ A))),
      (∀ {U V : C} (e : U ⟶ V) f, pull e f = e ≫ f) →
      ∃ (S : Subring (X ⟶ A)) (T : Subring (Y ⟶ A)),
      (∀ f, f ∈ S ↔ invariant a f) ∧ (∀ f, f ∈ T ↔ invariant b f) ∧
      ∃ e : S ≃+* T, ∀ f : S, p ≫ f.val = q ≫ (e f).val) ∧
    (∀ {U : C} (t : U ⟶ P),
      (∀ g, a.act g (t ≫ p) = t ≫ p ↔ ∃! h, matchAt L R t g h) ∧
      (∀ h, b.act h (t ≫ q) = t ≫ q ↔ ∃! g, matchAt L R t g h) ∧
      (∀ g h i j, matchAt L R t g h → matchAt L R t i j → matchAt L R t (g*i) (h*j)) ∧
      ∀ {V : C} (e : V ⟶ U) g h, matchAt L R t g h →
        matchAt L R (e ≫ t) (e ≫ g) (e ≫ h)) := by
  sorry

end OMA.S_mo_110584
