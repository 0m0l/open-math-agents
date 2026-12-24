import Mathlib

/-!
# Derived coends and factorizations of Yoneda products
Source: https://mathoverflow.net/questions/254524
Credit: @asieke

Resolve the variable of a representable before taking the coend.
Use the degreewise copowers and impose the differential as well as
dinaturality. For Ext use Hom(Pᵢ,A) copies of Hom(A,Y). For Tor use
Hom(A,Pᵢ) copies of X ⊗ A. We state the universal properties directly,
so the indexing category need not be small.

For Yoneda products we use Mathlib's Abelian.Ext and arbitrary Set-valued
cowedges. See Gorsky, Nakaoka and Palu, arXiv:2103.12482, §3 for prior work
on extension coends and generated equivalence relations. We also give
a single common refinement for every finite family in a fiber when the
second degree is positive, without size or projective hypotheses.
-/

namespace OMA.S_mo_254524

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite
universe w v u t
noncomputable section
variable {C : Type u} [Category.{v} C] [Abelian C]

section Resolutions
variable (R : Type t) [Ring R] [Linear R C] {X Y : C}

/-- The complex-valued coend computing Ext. The maps in a cowedge
are indexed by morphisms out of a term of P. -/
def CochainCoend (P : ProjectiveResolution X) (Y : C) : Prop :=
  let H := (linearYoneda R C).obj Y
  ∀ (Z : CochainComplex (ModuleCat.{v} R) ℕ)
    (F : ∀ i (A : C), (P.complex.X i ⟶ A) → (H.obj (op A) ⟶ Z.X i)),
    ((∀ i (A B : C) (f : P.complex.X i ⟶ A) (g : A ⟶ B),
      H.map g.op ≫ F i A f = F i B (f ≫ g)) ∧
    (∀ i j (A : C) (f : P.complex.X i ⟶ A),
      F i A f ≫ Z.d i j = F j A (P.complex.d j i ≫ f))) ↔
    ∃! e : P.complex.linearYonedaObj R Y ⟶ Z,
      ∀ i (A : C) (f : P.complex.X i ⟶ A), H.map f.op ≫ e.f i = F i A f

/-- The complex-valued coend computing Tor. Here the variable
morphisms go into the terms of P. -/
def ChainCoend [MonoidalCategory C] [MonoidalPreadditive C]
    (X : C) (P : ProjectiveResolution Y) : Prop :=
  let T := (tensoringLeft C).obj X
  ∀ (Z : ChainComplex C ℕ)
    (F : ∀ i (A : C), (A ⟶ P.complex.X i) → (T.obj A ⟶ Z.X i)),
    ((∀ i (A B : C) (g : A ⟶ B) (f : B ⟶ P.complex.X i),
      T.map g ≫ F i B f = F i A (g ≫ f)) ∧
    (∀ i j (A : C) (f : A ⟶ P.complex.X i),
      F i A f ≫ Z.d i j = F j A (f ≫ P.complex.d i j))) ↔
    ∃! e : (T.mapHomologicalComplex _).obj P.complex ⟶ Z,
      ∀ i (A : C) (f : A ⟶ P.complex.X i), T.map f ≫ e.f i = F i A f

end Resolutions

open CategoryTheory.Abelian
variable [HasExt.{w} C] (X Y : C)

def ProductCoend (p q : ℕ) : Prop :=
  (∀ (A B : C) (f : A ⟶ B) (a : Ext X A p) (b : Ext B Y q),
    (a.comp (Ext.mk₀ f) (add_zero _)).comp b rfl =
    a.comp ((Ext.mk₀ f).comp b (zero_add _)) rfl) ∧
  ∀ (Z : Type t) (F : ∀ A : C, Ext X A p → Ext A Y q → Z),
    (∀ (A B : C) (f : A ⟶ B) (a : Ext X A p) (b : Ext B Y q),
      F B (a.comp (Ext.mk₀ f) (add_zero _)) b = F A a ((Ext.mk₀ f).comp b (zero_add _))) →
    ∃! g : Ext X Y (p+q) → Z, ∀ A a b, g (Ext.comp a b rfl) = F A a b

def Refinement (p q : ℕ) : Prop :=
  ∀ (s : ℕ) (e : Ext X Y (p+q)) (A : Fin s → C)
    (a : ∀ i, Ext X (A i) p) (b : ∀ i, Ext (A i) Y q),
    (∀ i, (a i).comp (b i) rfl = e) →
    ∃ (D : C) (z : Ext X D p) (w : Ext D Y q), z.comp w rfl = e ∧
      ∀ i, ∃ f : D ⟶ A i, z.comp (Ext.mk₀ f) (add_zero _) = a i ∧
        (Ext.mk₀ f).comp (b i) (zero_add _) = w

theorem main :
    (∀ (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C]
        (X Y : C) (p q : ℕ),
        ProductCoend.{w,v,u,t} X Y p q ∧ Refinement X Y p (q+1)) ∧
    (∀ (C : Type u) [Category.{v} C] [Abelian C] [EnoughProjectives C]
        (R : Type t) [Ring R] [Linear R C] (X Y : C) (P : ProjectiveResolution X),
        CochainCoend R P Y ∧ ∀ n,
          Nonempty (((_root_.Ext R C n).obj (op X)).obj Y ≅
            (P.complex.linearYonedaObj R Y).homology n)) ∧
    (∀ (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
        [MonoidalPreadditive C] [HasProjectiveResolutions C]
        (X Y : C) (P : ProjectiveResolution Y),
        ChainCoend X P ∧ ∀ n,
          Nonempty (((Tor C n).obj X).obj Y ≅
            ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj P.complex).homology n)) := by
  sorry

end
end OMA.S_mo_254524
