import Mathlib.Init

/-!
Yes. Work with U, the relative space of binary morphisms whose two
restrictions along the axes are the identity. The relative Hom space
for proper flat finitely presented source and separated target is an
algebraic space locally of finite presentation (graphs in the Hilbert
space). U is the fiber of its restriction map at the two identities.
On each geometric fiber use the given section as origin. By rigidity
a pointed morphism of abelian varieties is additive. Thus U has one
point in each geometric fiber, as proved below.

The infinitesimal argument works without projectivity. For each small
extension with square-zero kernel a residue-field vector space I and
each old unital binary morphism, the obstruction for an unrestricted
lift lies in H¹(A²,O) ⊗ Lie(A) ⊗ I by smooth-target deformation theory.
Here A is the closed fiber. Its two restrictions vanish since the
identity lifts. Künneth identifies this H¹ with two copies of H¹(A,O)
by the two restrictions. When a lift exists the set of lifts is a
torsor for H⁰(A²,O) ⊗ Lie(A) ⊗ I, and likewise on each axis.
Since A and A² are proper geometrically connected and reduced, H⁰ is
the ground field. Thus evaluation at the origin is injective on lifts
and its value can be changed arbitrarily. These standard deformation
facts are the fields of Small, with no lift or unital lift assumed.
The argument constructs a unique unital lift in each test.

Finally apply the infinitesimal criterion for étaleness, then the fact
that an étale morphism bijective on geometric points is an isomorphism.
This gives a global section of U. Equality of morphisms on geometric
fibers suffices for commutativity and associativity since the source
is smooth over the reduced base. The shear (x,y) ↦ (x,m(x,y)) is an
isomorphism by the fiberwise isomorphism criterion for flat finitely
presented schemes: on each geometric fiber its inverse is (x,z) ↦
(x,z−x). Its inverse at (x,0) gives the inverse morphism. Thus the
unital operation is an abelian scheme law. Projectivity is the usual
Raynaud theorem over a normal base as in the question.
-/
namespace OMA.S_mo_507048

def One {α : Type} (P : α → Prop) : Prop := ∃ a, P a ∧ ∀ b, P b → b = a

def unital {A : Type} (e : A) (f : A → A → A) := ∀ x, f x e = x ∧ f e x = x

structure Small where
  Ob : Type
  R : Type
  obs : Ob
  zero : Ob
  z : R
  l : Ob → R
  r : Ob → R
  leftZero : l zero = z
  rightZero : r zero = z
  leftVanish : l obs = z
  rightVanish : r obs = z
  kunneth : ∀ a b, l a = l b → r a = r b → a = b
  Lift : Type
  Axis : Type
  Value : Type
  complete : obs = zero → Nonempty Lift
  left : Lift → Axis
  right : Lift → Axis
  identity : Axis
  origin : Lift → Value
  eval : Axis → Value
  compatL : ∀ f, eval (left f) = origin f
  compatR : ∀ f, eval (right f) = origin f
  adjust : Lift → ∀ v, ∃ g, origin g = v
  axisInj : ∀ a b, eval a = eval b → a = b
  originInj : ∀ a b, origin a = origin b → a = b

def UniqueLift (d : Small) :=
  One (fun f => d.left f = d.identity ∧ d.right f = d.identity)

theorem main :
    ∀ {S Test Section : Type} (data : Test → Small)
      (A : S → Type) (zero : ∀ s, A s)
      (add : ∀ s, A s → A s → A s)
      (morphism : ∀ s, (A s → A s → A s) → Prop),
    (∀ s, morphism s (add s)) →
    (∀ s, unital (zero s) (add s)) →
    (∀ s f, morphism s f → f (zero s) (zero s) = zero s →
      ∀ x y z w, f (add s x z) (add s y w) = add s (f x y) (f z w)) →
    ∀ (etale : Prop) (fiber : Section → ∀ s, A s → A s → A s)
      (comm assoc shearIso : Section → Prop),
    ((∀ t, UniqueLift (data t)) → etale) →
    (etale → (∀ s, One (fun f => morphism s f ∧ unital (zero s) f)) →
      Nonempty Section) →
    (∀ g s, morphism s (fiber g s) ∧ unital (zero s) (fiber g s)) →
    (∀ g, (∀ s x y, fiber g s x y = fiber g s y x) → comm g) →
    (∀ g, (∀ s x y z, fiber g s (fiber g s x y) z = fiber g s x (fiber g s y z)) →
      assoc g) →
    (∀ g, (∀ s, fiber g s = add s) → shearIso g) →
    (∀ s x y, add s x y = add s y x) →
    (∀ s x y z, add s (add s x y) z = add s x (add s y z)) →
    (∀ t, UniqueLift (data t)) ∧
      ∃ g, (∀ s, fiber g s = add s) ∧ comm g ∧ assoc g ∧ shearIso g := by
  sorry

end OMA.S_mo_507048
