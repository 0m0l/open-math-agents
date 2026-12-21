import OMAStatements.S_mo_38424
import Mathlib

namespace OMA.P38424

open CategoryTheory Limits OMA.S_mo_38424

abbrev π1 : E ⥤ Type := CategoryTheory.Prod.fst Type Type
abbrev π2 : E ⥤ Type := CategoryTheory.Prod.snd Type Type

def L1 : Type ⥤ E where
  obj X := (X, Empty)
  map f := (f, 𝟙 Empty)

def L2 : Type ⥤ E where
  obj X := (Empty, X)
  map f := (𝟙 Empty, f)

def adj1 : L1 ⊣ π1 := Adjunction.mkOfHomEquiv
  { homEquiv := fun X Y =>
      { toFun := fun f => f.1
        invFun := fun g => (g, TypeCat.ofHom (fun e : Empty => e.elim))
        left_inv := fun f => by
          refine Prod.ext rfl ?_
          ext e
          exact e.elim
        right_inv := fun g => rfl } }

def adj2 : L2 ⊣ π2 := Adjunction.mkOfHomEquiv
  { homEquiv := fun X Y =>
      { toFun := fun f => f.2
        invFun := fun g => (TypeCat.ofHom (fun e : Empty => e.elim), g)
        left_inv := fun f => by
          refine Prod.ext ?_ rfl
          ext e
          exact e.elim
        right_inv := fun g => rfl } }

theorem logical_π1 : Logical π1 := by
  refine ⟨?_, fun X => ?_, fun X Y => ?_, ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩
  · have : PreservesLimitsOfSize.{0, 0} π1 := adj1.rightAdjoint_preservesLimits
    exact PreservesLimitsOfSize.preservesFiniteLimits _
  · have : powerMap π1 X = id := by
      funext s
      ext x
      constructor
      · rintro ⟨r, rfl, rfl⟩
        exact r.2
      · intro hx
        exact ⟨⟨(s, x), hx⟩, rfl, rfl⟩
    rw [this]
    exact Function.bijective_id
  · have : Sum.elim (π1.map (inl X Y)) (π1.map (inr X Y)) = id := by
      funext z
      cases z <;> rfl
    rw [this]
    exact Function.bijective_id

theorem logical_π2 : Logical π2 := by
  refine ⟨?_, fun X => ?_, fun X Y => ?_, ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩
  · have : PreservesLimitsOfSize.{0, 0} π2 := adj2.rightAdjoint_preservesLimits
    exact PreservesLimitsOfSize.preservesFiniteLimits _
  · have : powerMap π2 X = id := by
      funext s
      ext x
      constructor
      · rintro ⟨r, rfl, rfl⟩
        exact r.2
      · intro hx
        exact ⟨⟨(s, x), hx⟩, rfl, rfl⟩
    rw [this]
    exact Function.bijective_id
  · have : Sum.elim (π2.map (inl X Y)) (π2.map (inr X Y)) = id := by
      funext z
      cases z <;> rfl
    rw [this]
    exact Function.bijective_id

abbrev ea : E := ((Unit : Type), (Empty : Type))
abbrev eb : E := ((Empty : Type), (Unit : Type))

def u : ((Unit : Type), (Unit : Type)) ⟶ plus ea eb :=
  (TypeCat.ofHom (fun _ => Sum.inl ()), TypeCat.ofHom (fun _ => Sum.inr ()))

def w : plus ea eb ⟶ ((Unit : Type), (Unit : Type)) :=
  (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))

theorem w_u : w ≫ u = 𝟙 (plus ea eb) := by
  refine Prod.ext ?_ ?_
  · ext z
    rcases z with ⟨⟩ | z
    · rfl
    · exact z.elim
  · ext z
    rcases z with z | ⟨⟩
    · exact z.elim
    · rfl

theorem exactly_one (F : E ⥤ Type) (hF : Logical F) :
    (Nonempty (F.obj ea) ∨ Nonempty (F.obj eb)) ∧ ¬ (Nonempty (F.obj ea) ∧ Nonempty (F.obj eb)) := by
  obtain ⟨_, _, hsum, ⟨t⟩, hsub⟩ := hF
  have hid : ∀ p : F.obj (plus ea eb), F.map u (F.map w p) = p := by
    intro p
    have h1 : F.map w ≫ F.map u = 𝟙 _ := by rw [← F.map_comp, w_u, F.map_id]
    have := congrArg (fun f => (ConcreteCategory.hom f) p) h1
    simpa using this
  have hP : Subsingleton (F.obj (plus ea eb)) := by
    constructor
    intro p1 p2
    rw [← hid p1, ← hid p2, Subsingleton.elim (F.map w p1) (F.map w p2)]
  obtain ⟨hinj, hsurj⟩ := hsum ea eb
  refine ⟨?_, ?_⟩
  · obtain ⟨z, _⟩ := hsurj (F.map u t)
    rcases z with x | y
    · exact Or.inl ⟨x⟩
    · exact Or.inr ⟨y⟩
  · rintro ⟨⟨x⟩, ⟨y⟩⟩
    have := hinj (a₁ := Sum.inl x) (a₂ := Sum.inr y) (Subsingleton.elim _ _)
    exact Sum.inl_ne_inr this

end OMA.P38424

open CategoryTheory Limits OMA.P38424 OMA.S_mo_38424 in
theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  let P1 : Models := ⟨π1, logical_π1⟩
  let P2 : Models := ⟨π2, logical_π2⟩
  refine ⟨fun hP => ?_, fun hC => ?_⟩
  · haveI := hP
    let Q := P1 ⨯ P2
    have h := exactly_one Q.obj Q.property
    have ha : IsEmpty (Q.obj.obj ea) := ⟨fun x => ((prod.snd : Q ⟶ P2).hom.app ea x).elim⟩
    have hb : IsEmpty (Q.obj.obj eb) := ⟨fun x => ((prod.fst : Q ⟶ P1).hom.app eb x).elim⟩
    rcases h.1 with hx | hx
    · exact ha.false hx.some
    · exact hb.false hx.some
  · haveI := hC
    let Q := P1 ⨿ P2
    have h := exactly_one Q.obj Q.property
    exact h.2 ⟨⟨(coprod.inl : P1 ⟶ Q).hom.app ea ()⟩, ⟨(coprod.inr : P2 ⟶ Q).hom.app eb ()⟩⟩
