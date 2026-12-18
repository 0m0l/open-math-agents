import Mathlib

/-!
Source: https://mathoverflow.net/questions/254697

For one fixed dg category A that is not quasi-equivalent to the empty category,
does an isomorphism RHom(A,B) ≅ RHom(A,C) in Hqe imply B ≅ C in Hqe?
The author's comment confirms that A is fixed. The statement gives a counterexample
over ℤ, with A the one-object dg category whose Hom complex is zero.

We define small dg categories and localize at quasi-equivalences. For this A,
the derived tensor X ⊗ᴸ A is the dg category with object type X.Obj and zero
Hom complexes. Indeed A is Homwise flat (all its Hom complexes are zero).
The ordinary tensor with A has zero Hom complexes, and tensoring with A
preserves quasi-equivalences. The identification on objects uses X.Obj × Unit ≃ X.Obj.

RHom(A,B) is expressed by its defining natural bijection on Hqe Hom sets.
-/

namespace OMA.S_mo_254697

open CategoryTheory

/-- The Hom modules are total modules, with a direct sum grading given by projections. -/
structure Dg where
  Obj : Type
  Hom : Obj → Obj → ModuleCat.{0} ℤ
  proj : ∀ X Y, ℤ → Hom X Y →ₗ[ℤ] Hom X Y
  d : ∀ X Y, Hom X Y →ₗ[ℤ] Hom X Y
  ident : ∀ X, Hom X X
  comp : ∀ X Y Z, Hom X Y →ₗ[ℤ] Hom Y Z →ₗ[ℤ] Hom X Z
  project : ∀ X Y n m (f : Hom X Y),
    proj X Y n (proj X Y m f) = if n = m then proj X Y m f else 0
  decompose : ∀ X Y (f : Hom X Y), ∃ s : Finset ℤ, (∑ n ∈ s, proj X Y n f) = f
  d_sq : ∀ X Y (f : Hom X Y), d X Y (d X Y f) = 0
  d_degree : ∀ X Y n (f : Hom X Y), proj X Y n f = f →
    proj X Y (n + 1) (d X Y f) = d X Y f
  id_degree : ∀ X, proj X X 0 (ident X) = ident X
  id_closed : ∀ X, d X X (ident X) = 0
  id_comp : ∀ X Y (f : Hom X Y), comp X X Y (ident X) f = f
  comp_id : ∀ X Y (f : Hom X Y), comp X Y Y f (ident Y) = f
  assoc : ∀ W X Y Z (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp W Y Z (comp W X Y f g) h = comp W X Z f (comp X Y Z g h)
  comp_degree : ∀ X Y Z n m (f : Hom X Y) (g : Hom Y Z),
    proj X Y n f = f → proj Y Z m g = g →
    proj X Z (n + m) (comp X Y Z f g) = comp X Y Z f g
  leibniz : ∀ X Y Z m (f : Hom X Y) (g : Hom Y Z), proj Y Z m g = g →
    d X Z (comp X Y Z f g) =
      comp X Y Z f (d Y Z g) + (if Even m then (1 : ℤ) else -1) • comp X Y Z (d X Y f) g

structure DgMap (A B : Dg) where
  obj : A.Obj → B.Obj
  hom : ∀ X Y, A.Hom X Y →ₗ[ℤ] B.Hom (obj X) (obj Y)
  map_id : ∀ X, hom X X (A.ident X) = B.ident (obj X)
  map_comp : ∀ X Y Z (f : A.Hom X Y) (g : A.Hom Y Z),
    hom X Z (A.comp X Y Z f g) = B.comp (obj X) (obj Y) (obj Z) (hom X Y f) (hom Y Z g)
  map_d : ∀ X Y (f : A.Hom X Y), hom X Y (A.d X Y f) = B.d (obj X) (obj Y) (hom X Y f)
  map_proj : ∀ X Y n (f : A.Hom X Y),
    hom X Y (A.proj X Y n f) = B.proj (obj X) (obj Y) n (hom X Y f)

def DgMap.ext {A B : Dg} {F G : DgMap A B} (h : F.obj = G.obj)
    (k : HEq F.hom G.hom) : F = G := by
  cases F
  cases G
  cases h
  cases k
  rfl

instance : Category.{0} Dg where
  Hom := DgMap
  id A :=
    { obj := id
      hom := fun _ _ => LinearMap.id
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ _ => rfl
      map_d := fun _ _ _ => rfl
      map_proj := fun _ _ _ _ => rfl }
  comp F G :=
    { obj := G.obj ∘ F.obj
      hom := fun X Y => (G.hom (F.obj X) (F.obj Y)).comp (F.hom X Y)
      map_id := fun X => by simp [F.map_id, G.map_id]
      map_comp := fun X Y Z f g => by simp [F.map_comp, G.map_comp]
      map_d := fun X Y f => by simp [F.map_d, G.map_d]
      map_proj := fun X Y n f => by simp [F.map_proj, G.map_proj] }
  id_comp F := by cases F; rfl
  comp_id F := by cases F; rfl
  assoc F G H := by cases F; cases G; cases H; rfl

def Dg.Cycle (A : Dg) {X Y : A.Obj} (n : ℤ) (f : A.Hom X Y) : Prop :=
  A.proj X Y n f = f ∧ A.d X Y f = 0

def Dg.Boundary (A : Dg) {X Y : A.Obj} (n : ℤ) (f : A.Hom X Y) : Prop :=
  ∃ s : A.Hom X Y, A.proj X Y (n - 1) s = s ∧ A.d X Y s = f

/-- A quasi-isomorphism on each Hom complex and essential surjectivity on H⁰. -/
def quasiEquiv : MorphismProperty Dg := fun A B F =>
  (∀ X Y n (f : A.Hom X Y), A.Cycle n f →
    B.Boundary n (F.hom X Y f) → A.Boundary n f) ∧
  (∀ X Y n (g : B.Hom (F.obj X) (F.obj Y)), B.Cycle n g →
    ∃ f : A.Hom X Y, A.Cycle n f ∧ B.Boundary n (g - F.hom X Y f)) ∧
  (∀ Y : B.Obj, ∃ (X : A.Obj) (f : B.Hom (F.obj X) Y) (g : B.Hom Y (F.obj X)),
    B.Cycle 0 f ∧ B.Cycle 0 g ∧
    B.Boundary 0 (B.comp _ _ _ f g - B.ident (F.obj X)) ∧
    B.Boundary 0 (B.comp _ _ _ g f - B.ident Y))

abbrev Hqe := quasiEquiv.Localization
abbrev Q : Dg ⥤ Hqe := quasiEquiv.Q

abbrev zeroHoms (T : Type) : Dg where
  Obj := T
  Hom := fun _ _ => ModuleCat.of ℤ PUnit
  proj := fun _ _ _ => 0
  d := fun _ _ => 0
  ident := fun _ => 0
  comp := fun _ _ _ => 0
  project := by intros; exact Subsingleton.elim _ _
  decompose := fun _ _ _ => ⟨∅, Subsingleton.elim _ _⟩
  d_sq := by intros; exact Subsingleton.elim _ _
  d_degree := by intros; exact Subsingleton.elim _ _
  id_degree := by intros; exact Subsingleton.elim _ _
  id_closed := by intros; exact Subsingleton.elim _ _
  id_comp := by intros; exact Subsingleton.elim _ _
  comp_id := by intros; exact Subsingleton.elim _ _
  assoc := by intros; exact Subsingleton.elim _ _
  comp_degree := by intros; exact Subsingleton.elim _ _
  leibniz := by intros; exact Subsingleton.elim _ _

abbrev A : Dg := zeroHoms Unit
abbrev emptyDg : Dg := zeroHoms Empty

def zeroMap {T U : Type} (f : T → U) : zeroHoms T ⟶ zeroHoms U where
  obj := f
  hom := fun _ _ => 0
  map_id := by intros; exact Subsingleton.elim _ _
  map_comp := by intros; exact Subsingleton.elim _ _
  map_d := by intros; exact Subsingleton.elim _ _
  map_proj := by intros; exact Subsingleton.elim _ _

def tensorZero : Dg ⥤ Dg where
  obj X := zeroHoms X.Obj
  map F := zeroMap F.obj
  map_id X := by
    apply DgMap.ext rfl
    exact heq_of_eq (funext fun _ => funext fun _ => Subsingleton.elim _ _)
  map_comp F G := by
    apply DgMap.ext rfl
    exact heq_of_eq (funext fun _ => funext fun _ => Subsingleton.elim _ _)

def tensorZero_preserves {X Y : Dg} (f : X ⟶ Y) (hf : quasiEquiv f) :
    quasiEquiv (tensorZero.map f) := by
  have bdy (T : Type) (U V : T) (n : ℤ) (z : (zeroHoms T).Hom U V) :
      (zeroHoms T).Boundary n z :=
    ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have cyc (T : Type) (U V : T) (n : ℤ) (z : (zeroHoms T).Hom U V) :
      (zeroHoms T).Cycle n z :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨fun U V n z _ _ => bdy X.Obj U V n z, ?_, ?_⟩
  · intro U V n z _
    exact ⟨0, cyc X.Obj U V n 0, bdy Y.Obj _ _ _ _⟩
  · intro V
    obtain ⟨U, _, _, _⟩ := hf.2.2 V
    exact ⟨U, 0, 0, cyc Y.Obj _ _ _ _, cyc Y.Obj _ _ _ _,
      bdy Y.Obj _ _ _ _, bdy Y.Obj _ _ _ _⟩

noncomputable def tensorA : Hqe ⥤ Hqe :=
  Localization.Construction.lift (tensorZero ⋙ Q)
    (fun _ _ f hf => quasiEquiv.Q_inverts _ (tensorZero_preserves f hf))

/-- The adjunction bijections are natural in the test object. -/
def IsRHom (B R : Hqe) : Prop :=
  ∃ e : ∀ X : Hqe, (tensorA.obj X ⟶ B) ≃ (X ⟶ R),
    ∀ (X Y : Hqe) (f : X ⟶ Y) (g : tensorA.obj Y ⟶ B),
      e X (tensorA.map f ≫ g) = f ≫ e Y g

theorem main :
    ¬ Nonempty (Q.obj A ≅ Q.obj emptyDg) ∧
    ∃ B C R S : Hqe, IsRHom B R ∧ IsRHom C S ∧
      Nonempty (R ≅ S) ∧ ¬ Nonempty (B ≅ C) := by
  sorry

end OMA.S_mo_254697
