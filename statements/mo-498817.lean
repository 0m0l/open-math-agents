import Mathlib

/-!
# Globally flat but not locally flat

Source: https://mathoverflow.net/questions/498817
Credit: @qadmium
Conventions: Revision 2. Use a smooth groupoid in algebraic spaces with object scheme U (Stacks Project, 04TJ and 06WU). A cartesian module on its affine tests includes all descent isomorphisms. Exactness of tensor amounts to preserving monomorphisms, tested on affine opens of U. Flatness descends along the atlas, so any failure of local flatness is detected on some affine mapping to U. No affine diagonal or quasi-compactness is assumed.
-/

namespace OMA.S_mo_498817

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

def arrows : Grpd.{u, u} ⥤ Type u where
  obj C := Σ x : C, Σ y : C, x ⟶ y
  map F := ↾fun a => ⟨F.obj a.1, F.obj a.2.1, F.map a.2.2⟩

abbrev Diagram := Scheme.{u}ᵒᵖ ⥤ Grpd.{u, u}

variable (G : Diagram.{u}) {U : Scheme.{u}} (p : G ⋙ Grpd.objects ≅ yoneda.obj U)

def SmoothGroupoid : Prop :=
  let R := G ⋙ arrows
  Presheaf.IsSheaf Scheme.fppfTopology R ∧
  (∀ (X Y : Scheme.{u}) (x : yoneda.obj X ⟶ R) (y : yoneda.obj Y ⟶ R),
    ∃ (Z : Scheme.{u}) (a : Z ⟶ X) (b : Z ⟶ Y), IsPullback (yoneda.map a) (yoneda.map b) x y) ∧
  ∃ (V : Scheme.{u}) (v : yoneda.obj V ⟶ R),
    Smooth (p.hom.app (op V) (v.app (op V) (𝟙 V)).1) ∧
    Smooth (p.hom.app (op V) (v.app (op V) (𝟙 V)).2.1) ∧
    ∀ (X : Scheme.{u}) (x : yoneda.obj X ⟶ R),
      ∃ (W : Scheme.{u}) (a : W ⟶ X) (b : W ⟶ V),
        IsPullback (yoneda.map a) (yoneda.map b) x v ∧ Etale a ∧ Surjective a

abbrev Point (A : CommRingCat.{u}) := G.obj (op (Spec A))

variable {G} {A B C : CommRingCat.{u}}

abbrev change (G : Diagram.{u}) (f : A ⟶ B) : Point G A ⥤ Point G B :=
  G.map (Spec.map f).op

def unitArrow (x : Point G A) : (change G (𝟙 A)).obj x ⟶ x :=
  eqToHom (by simp [change, Grpd.id_eq_id])

def composite (f : A ⟶ B) (g : B ⟶ C) {x : Point G A} {y : Point G B} {z : Point G C}
    (a : (change G f).obj x ⟶ y) (b : (change G g).obj y ⟶ z) :
    (change G (f ≫ g)).obj x ⟶ z :=
  eqToHom (by simp [change, Spec.map_comp, Grpd.comp_eq_comp]) ≫ (change G g).map a ≫ b

def Cartesian (f : A ⟶ B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (h : M ⟶ (ModuleCat.restrictScalars f.hom).obj N) : Prop :=
  letI := f.hom.toAlgebra
  letI : Module A N := Module.compHom N f.hom
  letI : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  IsBaseChange B (show M →ₗ[A] N from h.hom)

structure QC (G : Diagram.{u}) where
  val : ∀ {A : CommRingCat.{u}}, Point G A → ModuleCat.{u} A
  res : ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) {x : Point G A} {y : Point G B},
    ((change G f).obj x ⟶ y) → (val x ⟶ (ModuleCat.restrictScalars f.hom).obj (val y))
  cartesian : ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) {x : Point G A} {y : Point G B}
    (a : (change G f).obj x ⟶ y), Cartesian f (res f a)
  identity : ∀ {A : CommRingCat.{u}} (x : Point G A) (m : val x),
    res (𝟙 A) (unitArrow x) m = m
  composition : ∀ {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {x : Point G A} {y : Point G B} {z : Point G C}
    (a : (change G f).obj x ⟶ y) (b : (change G g).obj y ⟶ z) (m : val x),
    res (f ≫ g) (composite f g a b) m = res g b (res f a m)

structure QCMap (M N : QC G) where
  app : ∀ {A : CommRingCat.{u}} (x : Point G A), M.val x ⟶ N.val x
  naturality : ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) {x : Point G A} {y : Point G B}
    (a : (change G f).obj x ⟶ y) (m : M.val x),
    app y (M.res f a m) = N.res f a (app x m)

def OnCharts (P : ∀ {A : CommRingCat.{u}}, Point G A → Prop) : Prop :=
  ∀ (A : CommRingCat.{u}) (x : Point G A), IsOpenImmersion (p.hom.app (op (Spec A)) x) → P x

def GloballyFlat (M : QC G) : Prop :=
  ∀ (N L : QC G) (h : QCMap N L),
    OnCharts p (fun x => Function.Injective (h.app x)) →
    OnCharts p (fun x => Function.Injective ((h.app x).hom.rTensor (M.val x)))

theorem main :
    ∃ (G : Diagram.{u}) (U : Scheme.{u}) (p : G ⋙ Grpd.objects ≅ yoneda.obj U) (M : QC G),
      SmoothGroupoid G p ∧ GloballyFlat p M ∧
        ∃ (A : CommRingCat.{u}) (x : Point G A), ¬ Module.Flat A (M.val x) := by
  sorry
end

end OMA.S_mo_498817
