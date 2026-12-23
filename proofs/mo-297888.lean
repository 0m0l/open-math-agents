import OMAStatements.S_mo_297888
import Mathlib

namespace OMA_Helpers
open CategoryTheory CategoryTheory.Limits OMA.S_mo_297888

universe v u
variable {C : Type u} [Category.{v} C] {T : CategoryTheory.Monad C}

theorem solves_graph (B D : T.Algebra) (g : B.A ⟶ D.A) :
    Solves (graph B) D g ↔ T.map g ≫ D.a = B.a ≫ g := by
  have h : (B.a ≫ T.η.app B.A) ≫ T.map g ≫ D.a = B.a ≫ g := by
    have h1 := T.η.naturality g
    simp only [Functor.id_map] at h1
    rw [Category.assoc, ← Category.assoc (T.η.app B.A), ← h1, Category.assoc, D.unit]
    exact congrArg (B.a ≫ ·) (Category.comp_id g)
  change 𝟙 _ ≫ T.map g ≫ D.a = (B.a ≫ T.η.app B.A) ≫ T.map g ≫ D.a ↔ _
  rw [h, Category.id_comp]

theorem solves_comp (P : Presentation T) (B D : T.Algebra) (f : P.X ⟶ B.A) (g : B.A ⟶ D.A)
    (hg : T.map g ≫ D.a = B.a ≫ g) (hf : Solves P B f) : Solves P D (f ≫ g) := by
  unfold Solves at *
  have h : T.map (f ≫ g) ≫ D.a = (T.map f ≫ B.a) ≫ g := by
    rw [T.map_comp, Category.assoc, hg, Category.assoc]
  rw [h, ← Category.assoc, hf, Category.assoc]

def U (T : CategoryTheory.Monad C) : T.Algebra ⥤ Presentation T where
  obj B := graph B
  map {B D} f := ⟨f.f, fun K g hg =>
    solves_comp (graph B) D K f.f g ((solves_graph D K g).1 hg) ((solves_graph B D f.f).2 f.h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- maps into a graph are solutions -/
theorem hom_solves (P : Presentation T) (B : T.Algebra) (f : P ⟶ (U T).obj B) :
    Solves P B f.val := by
  have h := f.property B (𝟙 B.A) ((solves_graph B B _).2 (by simp))
  have e : f.val ≫ 𝟙 B.A = f.val := Category.comp_id _
  exact Eq.mp (congrArg (Solves P B) e) h

/-- extension of a map to the free algebra -/
def ext {X : C} (B : T.Algebra) (f : X ⟶ B.A) : T.free.obj X ⟶ B where
  f := T.map f ≫ B.a
  h := by
    have h1 := T.μ.naturality f
    simp only [Functor.comp_map] at h1
    change T.map (T.map f ≫ B.a) ≫ B.a = T.μ.app X ≫ T.map f ≫ B.a
    rw [T.map_comp, Category.assoc, ← B.assoc, ← Category.assoc, h1, Category.assoc]

theorem unit_ext {X : C} (B : T.Algebra) (f : X ⟶ B.A) : T.η.app X ≫ (ext B f).f = f := by
  have h1 := T.η.naturality f
  simp only [Functor.id_map] at h1
  change T.η.app X ≫ T.map f ≫ B.a = f
  rw [← Category.assoc, ← h1, Category.assoc, B.unit]
  exact Category.comp_id f

theorem ext_unit_aux {X : C} (B : T.Algebra) (k : T.obj X ⟶ B.A)
    (h1 : T.map k ≫ B.a = T.μ.app X ≫ k) : T.map (T.η.app X ≫ k) ≫ B.a = k := by
  rw [T.map_comp, Category.assoc, h1, ← Category.assoc, T.right_unit]
  exact Category.id_comp _

theorem ext_unit {X : C} (B : T.Algebra) (h : T.free.obj X ⟶ B) :
    ext B (T.η.app X ≫ h.f) = h :=
  Monad.Algebra.Hom.ext (ext_unit_aux B h.f h.h)

theorem ext_comp {E X : C} (B : T.Algebra) (s : E ⟶ T.obj X) (h : T.free.obj X ⟶ B) :
    ext (T.free.obj X) s ≫ h = ext B (s ≫ h.f) := by
  refine (ext_unit B (ext (T.free.obj X) s ≫ h)).symm.trans (congrArg (ext B) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h.f) (unit_ext (T.free.obj X) s))

theorem solves_iff (P : Presentation T) (B : T.Algebra) (f : P.X ⟶ B.A) :
    Solves P B f ↔ ext (T.free.obj P.X) P.s ≫ ext B f = ext (T.free.obj P.X) P.t ≫ ext B f := by
  refine Iff.trans ?_ (Eq.congr (ext_comp B P.s (ext B f)) (ext_comp B P.t (ext B f))).symm
  constructor
  · intro h
    exact congrArg (ext B) h
  · intro h
    have := congrArg (fun k => T.η.app P.E ≫ Monad.Algebra.Hom.f k) h
    exact (unit_ext B _).symm.trans (this.trans (unit_ext B _))

theorem solves_of (P : Presentation T) (B : T.Algebra) (q : T.free.obj P.X ⟶ B)
    (hq : ext (T.free.obj P.X) P.s ≫ q = ext (T.free.obj P.X) P.t ≫ q) :
    Solves P B (T.η.app P.X ≫ q.f) :=
  (solves_iff P B _).2 ((congrArg (_ ≫ ·) (ext_unit B q)).trans
    (hq.trans (congrArg (_ ≫ ·) (ext_unit B q)).symm))

variable [HasCoequalizers T.Algebra]

/-- the projection onto the presented algebra -/
noncomputable def pr (P : Presentation T) : T.free.obj P.X ⟶
    coequalizer (ext (T.free.obj P.X) P.s) (ext (T.free.obj P.X) P.t) :=
  coequalizer.π _ _

noncomputable def e (P : Presentation T) (B : T.Algebra) :
    (coequalizer (ext (T.free.obj P.X) P.s) (ext (T.free.obj P.X) P.t) ⟶ B) ≃
      (P ⟶ (U T).obj B) where
  toFun h := ⟨T.η.app P.X ≫ (pr P ≫ h).f, fun K g hg =>
    solves_comp P B K _ g ((solves_graph B K g).1 hg) (solves_of P B _ (by
      rw [← Category.assoc, ← Category.assoc, pr, coequalizer.condition]))⟩
  invFun f := coequalizer.desc (ext B f.val) ((solves_iff P B f.val).1 (hom_solves P B f))
  left_inv h := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc]
    exact ext_unit B _
  right_inv f := by
    apply Subtype.ext
    have h1 : pr P ≫ coequalizer.desc (ext B f.val)
      ((solves_iff P B f.val).1 (hom_solves P B f)) = ext B f.val := coequalizer.π_desc _ _
    exact (congrArg (fun q : T.free.obj P.X ⟶ B => T.η.app P.X ≫ q.f) h1).trans
      (unit_ext B f.val)

theorem he (P : Presentation T) (B D : T.Algebra) (g : B ⟶ D)
    (h : coequalizer (ext (T.free.obj P.X) P.s) (ext (T.free.obj P.X) P.t) ⟶ B) :
    e P D (h ≫ g) = e P B h ≫ (U T).map g := by
  apply Subtype.ext
  exact (congrArg (T.η.app P.X ≫ ·) (Category.assoc (pr P).f h.f g.f).symm).trans
    (Category.assoc _ _ _).symm

noncomputable def refl (T : CategoryTheory.Monad C) [HasCoequalizers T.Algebra] :
    Reflective (U T) where
  map_surjective {B D} f :=
    ⟨⟨f.val, (solves_graph B D f.val).1 (hom_solves (graph B) D f)⟩, rfl⟩
  map_injective {B D} f g h := Monad.Algebra.Hom.ext (congrArg Subtype.val h)
  L := Adjunction.leftAdjointOfEquiv e he
  adj := Adjunction.adjunctionOfEquivLeft e he

theorem refl_homEquiv (P : Presentation T) (B : T.Algebra) (f : (refl T).L.obj P ⟶ B) :
    ((refl T).adj.homEquiv P B f) = e P B f := by
  change (Adjunction.adjunctionOfEquivLeft e he).homEquiv P B f = _
  simp [Adjunction.adjunctionOfEquivLeft]

end OMA_Helpers

open CategoryTheory CategoryTheory.Limits OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_297888.main := by
  intro C _ T _ rel hcomp hT hepi
  refine ⟨U T, refl T, fun _ => rfl, ?_, ?_, fun _ _ _ _ => Iff.rfl, ?_⟩
  · letI := refl T
    exact inferInstanceAs (IsIso (reflectorAdjunction (U T)).toMonad.μ)
  · letI := refl T
    exact (monadicOfReflective (R := U T)).eqv
  · intro P B f g
    rw [refl_homEquiv, refl_homEquiv]
    constructor
    · intro h
      apply hepi
      have h2 := hcomp (𝟙 _) _ _ B.a (hT _ _ h)
      rw [Category.id_comp, Category.id_comp] at h2
      have k := fun q => congrArg Monad.Algebra.Hom.f (ext_unit (X := P.X) B q)
      exact (congrArg₂ rel (k (pr P ≫ f)) (k (pr P ≫ g))).mp h2
    · intro h
      have h2 := hcomp (T.η.app P.X ≫ (pr P).f) _ _ (𝟙 _) h
      have E : ∀ q : coequalizer (ext (T.free.obj P.X) P.s) (ext (T.free.obj P.X) P.t) ⟶ B,
          (T.η.app P.X ≫ (pr P).f) ≫ q.f ≫ 𝟙 _ = (e P B q).val := fun q =>
        (congrArg (_ ≫ ·) (Category.comp_id q.f)).trans (Category.assoc _ _ _)
      exact (congrArg₂ rel (E f) (E g)).mp h2
