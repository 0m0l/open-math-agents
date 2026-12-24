import Mathlib

/-!
# Anisotropic classes form an ideal stable under pull-backs, push-forwards, and correspondences

Source: https://arxiv.org/abs/2307.15148
Paper: "Isotropic and numerical equivalence for Chow groups and Morava K-theories"
Location: Section 2 ("Isotropic equivalence"), Proposition `\ref{A-anis-elt-properties}`
(with Definitions `\ref{A-anis-var}` and `\ref{A-anis-elt}`).

Statement formalized:
For an oriented cohomology theory $A^*$ on a category of smooth projective varieties over $k$
(satisfying Levine-Morel axioms: functorial contravariant pull-backs as ring homomorphisms,
functorial covariant proper push-forwards as additive maps, projection formula, disjoint union
additivity, and transverse base change $(A2)$ for projections $X \times Q \to X$ along any
morphism $g : Y \to X$), an object $X$ is $A$-anisotropic if $(\pi_X)_* : A^*(X) \to A^*(\mathrm{Spec}\,k)$
is zero, and a class $x \in A^*(X)$ is anisotropic if $x = f_*(y)$ for some morphism $f : Q \to X$
with $Q$ $A$-anisotropic. The proposition states that anisotropic classes form an ideal of $A^*(X)$
stable under pull-backs, push-forwards, and $A^*$-correspondences.

Conventions and limitations:
- Because Mathlib does not yet formalize smooth projective varieties or Levine-Morel algebraic
  cobordism, the category of smooth projective varieties and the oriented cohomology theory $A^*$
  are axiomatized via `OrientedCohomology`, keeping only the axioms invoked in the proof of
  Proposition `\ref{A-anis-elt-properties}` (and omitting the grading on $A^*$, since the proof
  only uses the underlying commutative ring structure, additivity, projection formula, and $(A2)$).
- The transverse base change axiom $(A2)$ is assumed for product projections `fst X Q` against
  arbitrary morphisms `g : Y → X` (which is strictly weaker than general transverse base change,
  making the result stronger).
- The extension to $A^*_{\mathrm{iso}}$ and localization (Definition `\ref{iso-theory}`) is not stated here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2307_15148

/-- Axiomatization of an oriented cohomology theory `A` on a category of smooth projective
varieties over a field (capturing the functoriality, finite products/coproducts, projection
formula, additivity, and transverse base change along product projections used in Levine-Morel
Definition 1.1.2). -/
structure OrientedCohomology (Obj : Type) (Hom : Obj → Obj → Type) (A : Obj → Type)
    [∀ X, CommRing (A X)] where
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  pt : Obj
  toPt : ∀ X, Hom X pt
  toPt_comp : ∀ {X Y} (f : Hom X Y), comp (toPt Y) f = toPt X
  empty : Obj
  fromEmpty : ∀ X, Hom empty X
  coprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (coprod X Y)
  inr : ∀ X Y, Hom Y (coprod X Y)
  copair : ∀ {X Y Z}, Hom X Z → Hom Y Z → Hom (coprod X Y) Z
  copair_inl : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), comp (copair f g) (inl X Y) = f
  copair_inr : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), comp (copair f g) (inr X Y) = g
  prod : Obj → Obj → Obj
  fst : ∀ X Y, Hom (prod X Y) X
  snd : ∀ X Y, Hom (prod X Y) Y
  prodMk : ∀ {W X Y}, Hom W X → Hom W Y → Hom W (prod X Y)
  fst_prodMk : ∀ {W X Y} (f : Hom W X) (g : Hom W Y), comp (fst X Y) (prodMk f g) = f
  snd_prodMk : ∀ {W X Y} (f : Hom W X) (g : Hom W Y), comp (snd X Y) (prodMk f g) = g
  pull : ∀ {X Y}, Hom X Y → (A Y →+* A X)
  pull_id : ∀ X, pull (id X) = RingHom.id (A X)
  pull_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y), pull (comp g f) = (pull f).comp (pull g)
  push : ∀ {X Y}, Hom X Y → (A X →+ A Y)
  push_id : ∀ X, push (id X) = AddMonoidHom.id (A X)
  push_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y), push (comp g f) = (push g).comp (push f)
  proj_formula : ∀ {X Y} (f : Hom X Y) (x : A X) (y : A Y),
    push f (x * pull f y) = push f x * y
  empty_subsingleton : ∀ x y : A empty, x = y
  coprod_decomp : ∀ X Y (z : A (coprod X Y)),
    push (inl X Y) (pull (inl X Y) z) + push (inr X Y) (pull (inr X Y) z) = z
  base_change_proj : ∀ {X Y Q} (g : Hom Y X) (z : A (prod X Q)),
    pull g (push (fst X Q) z) =
      push (fst Y Q) (pull (prodMk (comp g (fst Y Q)) (snd Y Q)) z)

/-- An object `X` is `A`-anisotropic if push-forward to the point `pt` is zero. -/
def IsAniso {Obj : Type} {Hom : Obj → Obj → Type} {A : Obj → Type}
    [∀ X, CommRing (A X)] (T : OrientedCohomology Obj Hom A) (X : Obj) : Prop :=
  ∀ x : A X, T.push (T.toPt X) x = 0

/-- A class `x : A X` is anisotropic if it is the push-forward of some class on an
`A`-anisotropic object `Q`. -/
def IsAnisoClass {Obj : Type} {Hom : Obj → Obj → Type} {A : Obj → Type}
    [∀ X, CommRing (A X)] (T : OrientedCohomology Obj Hom A) {X : Obj} (x : A X) : Prop :=
  ∃ (Q : Obj) (f : Hom Q X) (y : A Q), IsAniso T Q ∧ T.push f y = x

/-- Action of an `A`-correspondence `α : A (X × Y)` from `X` to `Y`. -/
def corrApply {Obj : Type} {Hom : Obj → Obj → Type} {A : Obj → Type}
    [∀ X, CommRing (A X)] (T : OrientedCohomology Obj Hom A)
    {X Y : Obj} (α : A (T.prod X Y)) (x : A X) : A Y :=
  T.push (T.snd X Y) (α * T.pull (T.fst X Y) x)

theorem main :
    ∀ (Obj : Type) (Hom : Obj → Obj → Type) (A : Obj → Type)
      [∀ X, CommRing (A X)] (T : OrientedCohomology Obj Hom A),
      (∀ X : Obj, ∃ I : Ideal (A X), (I : Set (A X)) = {x : A X | IsAnisoClass T x}) ∧
      (∀ {X Y : Obj} (h : Hom X Y) (x : A X),
        IsAnisoClass T x → IsAnisoClass T (T.push h x)) ∧
      (∀ {X Y : Obj} (g : Hom Y X) (x : A X),
        IsAnisoClass T x → IsAnisoClass T (T.pull g x)) ∧
      (∀ {X Y : Obj} (α : A (T.prod X Y)) (x : A X),
        IsAnisoClass T x → IsAnisoClass T (corrApply T α x)) := by
  sorry

end OMA.S_arxiv_2307_15148
