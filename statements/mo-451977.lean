import Mathlib.Logic.Function.Basic
import Mathlib.Logic.ExistsUnique

/-!
Source: https://mathoverflow.net/questions/451977
Credit: @Kay0k1

A sufficient condition via enriched coreflection. Fix objectwise cofibrant
replacements q. Suppose postcomposition with q induces isomorphisms of
hom objects out of cofibrant objects. Then the replacements have a unique
enriched functor structure making q enriched natural. It suffices to test
surjectivity on a single hom-object parameter per pair, and injectivity
on the unit and binary hom tensors.

We use generalized arrows A -> hom(X,Y) in the enriching category.
The interface records only operations and identities needed from an
enriched category: substitution in A, composition on independent parameters,
and ordinary pre/postcomposition. In particular a family map is an actual
arrow from hom(X,Y) to hom(QX,QY), not a map on global points.
The equation on two universal elements is exactly enriched composition
preservation. Cofibrancy and trivial fibrations enter as predicates, since
no factorization theorem is needed. This criterion does not require every
parameter cofibrant, but is a strict uniqueness condition, not a proof
that projective S-module presheaves meet it.
-/

namespace OMA.S_mo_451977

structure Data (V C : Type) where
  H : C → C → V
  arr : V → V → Type
  I : V
  tensor : V → V → V
  gen : ∀ X Y, arr (H X Y) (H X Y)
  unit : ∀ X, arr I (H X X)
  sub : ∀ {A B D}, arr A B → arr B D → arr A D
  mul : ∀ {A B X Y Z}, arr A (H X Y) → arr B (H Y Z) → arr (tensor A B) (H X Z)
  Q : C → C
  cof : C → Prop
  fib : ∀ {X Y}, arr I (H X Y) → Prop
  q : ∀ X, arr I (H (Q X) X)
  good : ∀ X, cof (Q X) ∧ fib (q X)
  pre : ∀ {A X Y}, arr A (H X Y) → arr A (H (Q X) Y)
  post : ∀ {A X Y}, arr A (H X (Q Y)) → arr A (H X Y)
  postSub : ∀ {A B X Y} (a : arr A B) (b : arr B (H X (Q Y))),
    post (sub a b) = sub a (post b)
  preSub : ∀ {A B X Y} (a : arr A B) (b : arr B (H X Y)),
    pre (sub a b) = sub a (pre b)
  genSub : ∀ {A X Y} (a : arr A (H X Y)), sub a (gen X Y) = a
  preUnit : ∀ X, pre (unit X) = q X
  postUnit : ∀ X, post (unit (Q X)) = q X
  right : ∀ {A B X Y Z} (a : arr A (H X Y)) (b : arr B (H Y (Q Z))),
    post (mul a b) = mul a (post b)
  middle : ∀ {A B X Y Z} (a : arr A (H X (Q Y))) (b : arr B (H Y Z)),
    mul a (pre b) = mul (post a) b
  left : ∀ {A B X Y Z} (a : arr A (H X Y)) (b : arr B (H Y Z)),
    mul (pre a) b = pre (mul a b)

variable {V C : Type} (D : Data V C)

def Upgrade (F : ∀ X Y, D.arr (D.H X Y) (D.H (D.Q X) (D.Q Y))) : Prop :=
  (∀ X Y, D.post (F X Y) = D.pre (D.gen X Y)) ∧
  (∀ X, D.sub (D.unit X) (F X X) = D.unit (D.Q X)) ∧
  ∀ X Y Z, D.sub (D.mul (D.gen X Y) (D.gen Y Z)) (F X Z) =
    D.mul (F X Y) (F Y Z)

theorem main :
    ∀ (V C : Type) (D : Data V C),
    (∀ X Y, Function.Bijective (D.post (A := D.H X Y) (X := D.Q X) (Y := Y))) →
    (∀ X, Function.Injective (D.post (A := D.I) (X := D.Q X) (Y := X))) →
    (∀ X Y Z, Function.Injective (D.post (A := D.tensor (D.H X Y) (D.H Y Z))
      (X := D.Q X) (Y := Z))) →
    ∃! F, Upgrade D F := by
  sorry

end OMA.S_mo_451977
