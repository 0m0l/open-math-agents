import Mathlib

/-!
Source: https://mathoverflow.net/questions/379742/moduli-stacks-of-relative-morphisms

For every scheme S and all schemes X and Y over S, is the stack of relative
morphisms from X to Y an algebraic stack over S?

In the cartesian base-change construction, the fiber over T is the discrete
groupoid of T-morphisms from X ×ₛ T to Y ×ₛ T. An automorphism of the base T
in the total category need not be an automorphism in the fiber. By pullback
adjunction the fiber is the set of S-morphisms from X ×ₛ T to Y.

For a set-valued sheaf, algebraicity of its associated stack is equivalent
to being an algebraic space (Stacks Project, Tag 04SZ). We use the
fppf sheaf condition, a representable diagonal, and a jointly surjective
representable étale atlas. The atlas can be refined by affine open covers,
so we use a family of affine schemes. There are no finiteness conditions
on X or Y in the question.
-/

namespace OMA.S_mo_379742

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

def relativeMorphisms {S : Scheme.{0}} (X Y : Over S) : (Over S)ᵒᵖ ⥤ Type :=
  (Over.pullback X.hom ⋙ Over.map X.hom).op ⋙ yoneda.obj Y

def AffineOver (S : Scheme.{0}) (R : CommRingCat.{0}) (f : Spec R ⟶ S) : Over S :=
  Over.mk f

def BaseChange {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type)
    {U T : Over S} (u : F.obj (op U)) (t : F.obj (op T))
    {V : Over S} (p : V ⟶ U) (q : V ⟶ T) : Prop :=
  F.map p.op u = F.map q.op t ∧
    ∀ (W : Over S) (a : W ⟶ U) (b : W ⟶ T),
      F.map a.op u = F.map b.op t →
      ∃! k : W ⟶ V, k ≫ p = a ∧ k ≫ q = b

def IsAlgebraic {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type) : Prop :=
  Presheaf.IsSheaf (Scheme.fppfTopology.over S) F ∧
  (∀ (U T : Over S) (u : F.obj (op U)) (t : F.obj (op T)),
    ∃ (V : Over S) (p : V ⟶ U) (q : V ⟶ T), BaseChange F u t p q) ∧
  ∃ (ι : Type) (R : ι → CommRingCat.{0}) (f : ∀ i, Spec (R i) ⟶ S)
    (u : ∀ i, F.obj (op (AffineOver S (R i) (f i)))),
    ∀ (T : Over S) (t : F.obj (op T)),
      ∃ (V : ι → Over S)
        (p : ∀ i, V i ⟶ AffineOver S (R i) (f i)) (q : ∀ i, V i ⟶ T),
        (∀ i, Etale (q i).left ∧ BaseChange F (u i) t (p i) (q i)) ∧
          ∀ x : T.left, ∃ (i : ι) (y : (V i).left), (q i).left y = x

theorem main : ∀ (S : Scheme.{0}) (X Y : Over S), IsAlgebraic (relativeMorphisms X Y) := by
  sorry

end

end OMA.S_mo_379742
