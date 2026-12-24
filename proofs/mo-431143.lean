import OMAStatements.S_mo_431143
import Mathlib

open CategoryTheory MonoidalCategory


namespace OMA.W2666
open OMA.S_mo_431143

instance catI (C : S_mo_431143.Cat) : Category.{0,1} C.Obj where
  Hom := C.Hom
  id := C.id
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := (C.comp_assoc h g f).symm

def isoOf {C : S_mo_431143.Cat} {X Y : C.Obj} (e : CatIso C X Y) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv
  inv_hom_id := e.inv_hom

instance monS (C : MonoidalCat) : MonoidalCategoryStruct C.toCat.Obj where
  tensorObj := C.tensorObj
  tensorHom f g := C.tensorHom f g
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorUnit := C.unit
  associator X Y Z := isoOf (C.assoc X Y Z)
  leftUnitor X := isoOf (C.leftUnitor X)
  rightUnitor X := isoOf (C.rightUnitor X)

instance monI (C : MonoidalCat) : MonoidalCategory C.toCat.Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := C.tensor_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (C.tensor_comp g₁ f₁ g₂ f₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => C.assoc_nat f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => C.leftUnitor_nat f)
    (rightUnitor_naturality := fun f => C.rightUnitor_nat f)
    (pentagon := fun W X Y Z => (Category.assoc _ _ _).symm.trans (C.pentagon W X Y Z).symm)
    (triangle := fun X Y => C.triangle X Y)

section gen
variable {C : DistMonoidalCat}

def cin {I : Type} (F : I → C.Obj) (i : I) : F i ⟶ C.coprodObj I F := C.coprodIn F i

def cdesc {I : Type} {F : I → C.Obj} {Z : C.Obj} (g : ∀ i, F i ⟶ Z) : C.coprodObj I F ⟶ Z :=
  C.coprodDesc g

theorem cin_desc {I : Type} {F : I → C.Obj} {Z : C.Obj} (g : ∀ i, F i ⟶ Z) (i : I) :
    cin F i ≫ cdesc g = g i := C.coprodDesc_in g i

theorem chom_ext {I : Type} {F : I → C.Obj} {Z : C.Obj} (h₁ h₂ : C.coprodObj I F ⟶ Z)
    (h : ∀ i, cin F i ≫ h₁ = cin F i ≫ h₂) : h₁ = h₂ := C.coprodDesc_uniq h₁ h₂ h

def dL {I : Type} (X : C.Obj) (F : I → C.Obj) :
    C.coprodObj I (fun i => X ⊗ F i) ≅ X ⊗ C.coprodObj I F := isoOf (C.distLeft X F)

theorem dL_in {I : Type} (X : C.Obj) (F : I → C.Obj) (i : I) :
    cin (fun i => X ⊗ F i) i ≫ (dL X F).hom = X ◁ cin F i := C.distLeft_in X F i

def dR {I : Type} (F : I → C.Obj) (Y : C.Obj) :
    C.coprodObj I (fun i => F i ⊗ Y) ≅ C.coprodObj I F ⊗ Y := isoOf (C.distRight F Y)

theorem dR_in {I : Type} (F : I → C.Obj) (Y : C.Obj) (i : I) :
    cin (fun i => F i ⊗ Y) i ≫ (dR F Y).hom = cin F i ▷ Y := C.distRight_in F Y i

theorem dL_in' {I : Type} (X : C.Obj) (F : I → C.Obj) (i : I) :
    X ◁ cin F i ≫ (dL X F).inv = cin (fun i => X ⊗ F i) i := by
  rw [← dL_in, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem dR_in' {I : Type} (F : I → C.Obj) (Y : C.Obj) (i : I) :
    cin F i ▷ Y ≫ (dR F Y).inv = cin (fun i => F i ⊗ Y) i := by
  rw [← dR_in, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem epiL {I : Type} {X : C.Obj} {F : I → C.Obj} {Z : C.Obj}
    (f g : X ⊗ C.coprodObj I F ⟶ Z) (h : ∀ i, X ◁ cin F i ≫ f = X ◁ cin F i ≫ g) : f = g := by
  rw [← cancel_epi (dL X F).hom]
  apply chom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc, dL_in, h]

theorem epiR {I : Type} {Y : C.Obj} {F : I → C.Obj} {Z : C.Obj}
    (f g : C.coprodObj I F ⊗ Y ⟶ Z) (h : ∀ i, cin F i ▷ Y ≫ f = cin F i ▷ Y ≫ g) : f = g := by
  rw [← cancel_epi (dR F Y).hom]
  apply chom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc, dR_in, h]

theorem epiLL {I : Type} {X X' : C.Obj} {F : I → C.Obj} {Z : C.Obj}
    (f g : X ⊗ (X' ⊗ C.coprodObj I F) ⟶ Z)
    (h : ∀ i, X ◁ (X' ◁ cin F i) ≫ f = X ◁ (X' ◁ cin F i) ≫ g) : f = g := by
  rw [← cancel_epi (X ◁ (dL X' F).hom)]
  apply epiL
  intro i
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, dL_in, h]

theorem epiLR {I : Type} {X Y : C.Obj} {F : I → C.Obj} {Z : C.Obj}
    (f g : (X ⊗ C.coprodObj I F) ⊗ Y ⟶ Z)
    (h : ∀ i, (X ◁ cin F i) ▷ Y ≫ f = (X ◁ cin F i) ▷ Y ≫ g) : f = g := by
  rw [← cancel_epi ((dL X F).hom ▷ Y)]
  apply epiR
  intro i
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, dL_in, h]

theorem epiRR {I : Type} {Y Y' : C.Obj} {F : I → C.Obj} {Z : C.Obj}
    (f g : (C.coprodObj I F ⊗ Y) ⊗ Y' ⟶ Z)
    (h : ∀ i, (cin F i ▷ Y) ▷ Y' ≫ f = (cin F i ▷ Y) ▷ Y' ≫ g) : f = g := by
  rw [← cancel_epi ((dR F Y).hom ▷ Y')]
  apply epiR
  intro i
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, dR_in, h]

theorem epi2 {I J : Type} {F : I → C.Obj} {G : J → C.Obj} {Z : C.Obj}
    (f g : C.coprodObj I F ⊗ C.coprodObj J G ⟶ Z)
    (h : ∀ i j, (cin F i ⊗ₘ cin G j) ≫ f = (cin F i ⊗ₘ cin G j) ≫ g) : f = g := by
  apply epiR
  intro i
  apply epiL
  intro j
  have := h i j
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc] at this
  exact this

end gen

section main
variable {C : DistMonoidalCat} (X : Bool → C.Obj) (m : ∀ b, X b ⊗ X b ⟶ X b)

abbrev T : List Bool → C.Obj
  | [] => 𝟙_ _
  | [b] => X b
  | b :: c :: r => X b ⊗ T (c :: r)

abbrev PP : C.Obj := C.coprodObj AltWord (fun w => T X w.1)

abbrev inW (w : AltWord) : T X w.1 ⟶ PP X := cin (fun w : AltWord => T X w.1) w

theorem alt_nil : IsAlt [] := trivial
theorem alt_one (b : Bool) : IsAlt [b] := trivial
theorem alt_cons {b c : Bool} {r : List Bool} (h : b ≠ c) (hw : IsAlt (c :: r)) :
    IsAlt (b :: c :: r) := ⟨h, hw⟩
theorem alt_ne {b c : Bool} {r : List Bool} (hw : IsAlt (b :: c :: r)) : b ≠ c := hw.1
theorem alt_tail {b c : Bool} {r : List Bool} (hw : IsAlt (b :: c :: r)) : IsAlt (c :: r) := hw.2

def mu (b : Bool) : (r : List Bool) → (X b ⊗ T X (b :: r) ⟶ T X (b :: r))
  | [] => m b
  | d :: r' => (α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r')

def kapc (b c : Bool) (r : List Bool) (hw : IsAlt (c :: r)) : X b ⊗ T X (c :: r) ⟶ PP X :=
  if h : b = c then (by subst h; exact mu X m b r ≫ inW X ⟨b :: r, hw⟩)
  else inW X ⟨b :: c :: r, alt_cons h hw⟩

def kap (b : Bool) : (w : List Bool) → IsAlt w → (X b ⊗ T X w ⟶ PP X)
  | [], _ => (ρ_ (X b)).hom ≫ inW X ⟨[b], alt_one b⟩
  | c :: r, hw => kapc X m b c r hw

theorem kap_nil (b : Bool) (hw : IsAlt []) :
    kap X m b [] hw = (ρ_ (X b)).hom ≫ inW X ⟨[b], alt_one b⟩ := rfl

theorem kap_same (b : Bool) (r : List Bool) (hw : IsAlt (b :: r)) :
    kap X m b (b :: r) hw = mu X m b r ≫ inW X ⟨b :: r, hw⟩ := by
  exact dif_pos rfl

theorem kap_ne (b c : Bool) (r : List Bool) (hw : IsAlt (c :: r)) (h : b ≠ c) :
    kap X m b (c :: r) hw = inW X ⟨b :: c :: r, alt_cons h hw⟩ := by
  exact dif_neg h

def act (b : Bool) : X b ⊗ PP X ⟶ PP X :=
  (dL (X b) (fun w : AltWord => T X w.1)).inv ≫ cdesc (fun w : AltWord => kap X m b w.1 w.2)

theorem act_in (b : Bool) (w : AltWord) :
    X b ◁ inW X w ≫ act X m b = kap X m b w.1 w.2 := by
  unfold act inW
  rw [← Category.assoc, dL_in', cin_desc]

theorem act_in' (b : Bool) (w : List Bool) (hw : IsAlt w) :
    X b ◁ inW X ⟨w, hw⟩ ≫ act X m b = kap X m b w hw := act_in X m b ⟨w, hw⟩

theorem act_in_assoc' (b : Bool) (w : List Bool) (hw : IsAlt w) {Z : C.Obj} (f : PP X ⟶ Z) :
    X b ◁ inW X ⟨w, hw⟩ ≫ act X m b ≫ f = kap X m b w hw ≫ f := by
  rw [← Category.assoc, act_in']

def HM : Prop := ∀ b, m b ▷ X b ≫ m b = (α_ (X b) (X b) (X b)).hom ≫ X b ◁ m b ≫ m b

theorem mu_cons (b d : Bool) (r' : List Bool) : mu X m b (d :: r') =
    (α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r') := rfl

theorem mu_assoc (hm : HM X m) (b : Bool) : ∀ r : List Bool,
    X b ◁ mu X m b r ≫ mu X m b r =
      (α_ (X b) (X b) (T X (b :: r))).inv ≫ m b ▷ T X (b :: r) ≫ mu X m b r
  | [] => by
    show X b ◁ m b ≫ m b = (α_ (X b) (X b) (X b)).inv ≫ m b ▷ X b ≫ m b
    rw [hm b]; simp
  | d :: r' => by
    show X b ◁ ((α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r')) ≫
        (α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r') =
      (α_ (X b) (X b) (X b ⊗ T X (d :: r'))).inv ≫ m b ▷ (X b ⊗ T X (d :: r')) ≫
        (α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r')
    calc _ = (X b ◁ (α_ (X b) (X b) (T X (d :: r'))).inv ≫ (α_ _ _ _).inv) ≫
              (X b ◁ m b ≫ m b) ▷ T X (d :: r') := by monoidal
      _ = ((α_ (X b) (X b) (X b ⊗ T X (d :: r'))).inv ≫ (α_ _ _ _).inv) ≫
              (m b ▷ X b ≫ m b) ▷ T X (d :: r') := by rw [hm b]; monoidal
      _ = _ := by monoidal

theorem kap_act (hm : HM X m) (b : Bool) : ∀ (w : List Bool) (hw : IsAlt w),
    X b ◁ kap X m b w hw ≫ act X m b =
      (α_ (X b) (X b) (T X w)).inv ≫ m b ▷ T X w ≫ kap X m b w hw
  | [], hw => by
    rw [kap_nil, MonoidalCategory.whiskerLeft_comp, Category.assoc, act_in', kap_same]
    show X b ◁ (ρ_ (X b)).hom ≫ m b ≫ inW X ⟨[b], _⟩ =
      (α_ (X b) (X b) (𝟙_ _)).inv ≫ m b ▷ (𝟙_ _) ≫ (ρ_ (X b)).hom ≫ inW X ⟨[b], _⟩
    rw [rightUnitor_naturality_assoc]
    monoidal
  | c :: r, hw => by
    by_cases h : b = c
    · subst h
      rw [kap_same, MonoidalCategory.whiskerLeft_comp, Category.assoc, act_in', kap_same,
        ← Category.assoc, mu_assoc X m hm b r]
      simp
    · rw [kap_ne X m b c r hw h, act_in', kap_same, mu_cons, Category.assoc]

theorem act_act (hm : HM X m) (b : Bool) :
    X b ◁ act X m b ≫ act X m b = (α_ (X b) (X b) (PP X)).inv ≫ m b ▷ PP X ≫ act X m b := by
  apply epiLL
  intro w
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, act_in,
    ← MonoidalCategory.whiskerLeft_comp_assoc, act_in, kap_act X m hm]

def M : (w : List Bool) → (T X w ⊗ PP X ⟶ PP X)
  | [] => (λ_ (PP X)).hom
  | [b] => act X m b
  | b :: c :: r => (α_ (X b) (T X (c :: r)) (PP X)).hom ≫ X b ◁ M (c :: r) ≫ act X m b

def Mul : PP X ⊗ PP X ⟶ PP X :=
  (dR (fun w : AltWord => T X w.1) (PP X)).inv ≫ cdesc (fun w : AltWord => M X m w.1)

theorem Mul_in (w : AltWord) : inW X w ▷ PP X ≫ Mul X m = M X m w.1 := by
  unfold Mul
  rw [← Category.assoc, dR_in', cin_desc]

theorem Mul_in' (w : List Bool) (hw : IsAlt w) :
    inW X ⟨w, hw⟩ ▷ PP X ≫ Mul X m = M X m w := Mul_in X m ⟨w, hw⟩

theorem kap_mul (hm : HM X m) (b : Bool) : ∀ (w : List Bool) (hw : IsAlt w),
    kap X m b w hw ▷ PP X ≫ Mul X m =
      (α_ (X b) (T X w) (PP X)).hom ≫ X b ◁ M X m w ≫ act X m b
  | [], hw => by
    rw [kap_nil, MonoidalCategory.comp_whiskerRight, Category.assoc, Mul_in']
    show (ρ_ (X b)).hom ▷ PP X ≫ act X m b =
      (α_ (X b) (𝟙_ _) (PP X)).hom ≫ X b ◁ (λ_ (PP X)).hom ≫ act X m b
    rw [← Category.assoc (α_ (X b) (𝟙_ _) (PP X)).hom, MonoidalCategory.triangle]
  | c :: r, hw => by
    by_cases h : b = c
    · subst h
      rw [kap_same, MonoidalCategory.comp_whiskerRight, Category.assoc, Mul_in']
      cases r with
      | nil =>
        show m b ▷ PP X ≫ act X m b = (α_ (X b) (X b) (PP X)).hom ≫ X b ◁ act X m b ≫ act X m b
        rw [act_act X m hm]; simp
      | cons d r' =>
        show ((α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r')) ▷ PP X ≫
            (α_ (X b) (T X (d :: r')) (PP X)).hom ≫ X b ◁ M X m (d :: r') ≫ act X m b =
          (α_ (X b) (X b ⊗ T X (d :: r')) (PP X)).hom ≫
            X b ◁ ((α_ (X b) (T X (d :: r')) (PP X)).hom ≫ X b ◁ M X m (d :: r') ≫ act X m b) ≫
              act X m b
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc, act_act X m hm]
        calc _ = ((α_ (X b) (X b) (T X (d :: r'))).inv ▷ PP X ≫ (α_ _ _ _).hom) ≫
                m b ▷ (T X (d :: r') ⊗ PP X) ≫ X b ◁ M X m (d :: r') ≫ act X m b := by monoidal
          _ = ((α_ (X b) (X b) (T X (d :: r'))).inv ▷ PP X ≫ (α_ _ _ _).hom) ≫
                (X b ⊗ X b) ◁ M X m (d :: r') ≫ m b ▷ PP X ≫ act X m b := by
              rw [whisker_exchange_assoc]
          _ = _ := by monoidal
    · rw [kap_ne X m b c r hw h, Mul_in']
      rfl

theorem act_mul (hm : HM X m) (b : Bool) :
    act X m b ▷ PP X ≫ Mul X m = (α_ (X b) (PP X) (PP X)).hom ≫ X b ◁ Mul X m ≫ act X m b := by
  apply epiLR
  intro w
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, act_in, kap_mul X m hm,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Mul_in]

theorem M_assoc (hm : HM X m) : ∀ w : List Bool,
    M X m w ▷ PP X ≫ Mul X m = (α_ (T X w) (PP X) (PP X)).hom ≫ T X w ◁ Mul X m ≫ M X m w
  | [] => by
    show (λ_ (PP X)).hom ▷ PP X ≫ Mul X m =
      (α_ (𝟙_ _) (PP X) (PP X)).hom ≫ (𝟙_ _) ◁ Mul X m ≫ (λ_ (PP X)).hom
    rw [leftUnitor_naturality]
    monoidal
  | [b] => act_mul X m hm b
  | b :: c :: r => by
    have ih := M_assoc hm (c :: r)
    show ((α_ (X b) (T X (c :: r)) (PP X)).hom ≫ X b ◁ M X m (c :: r) ≫ act X m b) ▷ PP X ≫
        Mul X m =
      (α_ (X b ⊗ T X (c :: r)) (PP X) (PP X)).hom ≫ (X b ⊗ T X (c :: r)) ◁ Mul X m ≫
        (α_ (X b) (T X (c :: r)) (PP X)).hom ≫ X b ◁ M X m (c :: r) ≫ act X m b
    rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, Category.assoc,
      Category.assoc, act_mul X m hm]
    calc _ = ((α_ (X b) (T X (c :: r)) (PP X)).hom ▷ PP X ≫ (α_ _ _ _).hom) ≫
              X b ◁ (M X m (c :: r) ▷ PP X ≫ Mul X m) ≫ act X m b := by monoidal
      _ = _ := by rw [ih]; monoidal

theorem Mul_assoc (hm : HM X m) :
    Mul X m ▷ PP X ≫ Mul X m = (α_ (PP X) (PP X) (PP X)).hom ≫ PP X ◁ Mul X m ≫ Mul X m := by
  apply epiRR
  intro w
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Mul_in, M_assoc X m hm,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, Mul_in]


abbrev uP : 𝟙_ C.Obj ⟶ PP X := inW X ⟨[], alt_nil⟩

theorem unit_Mul : uP X ▷ PP X ≫ Mul X m = (λ_ (PP X)).hom := Mul_in' X m [] alt_nil

theorem M_unit : ∀ (w : List Bool) (hw : IsAlt w),
    T X w ◁ uP X ≫ M X m w = (ρ_ (T X w)).hom ≫ inW X ⟨w, hw⟩
  | [], hw => by
    show (𝟙_ _) ◁ uP X ≫ (λ_ (PP X)).hom = (ρ_ (𝟙_ _)).hom ≫ uP X
    rw [leftUnitor_naturality, unitors_equal]
  | [b], hw => by
    show X b ◁ uP X ≫ act X m b = (ρ_ (X b)).hom ≫ inW X ⟨[b], hw⟩
    rw [act_in', kap_nil]
  | b :: c :: r, hw => by
    have ih := M_unit (c :: r) (alt_tail hw)
    show (X b ⊗ T X (c :: r)) ◁ uP X ≫ (α_ (X b) (T X (c :: r)) (PP X)).hom ≫
        X b ◁ M X m (c :: r) ≫ act X m b = (ρ_ (X b ⊗ T X (c :: r))).hom ≫ inW X ⟨b :: c :: r, hw⟩
    calc _ = (α_ _ _ _).hom ≫ X b ◁ (T X (c :: r) ◁ uP X ≫ M X m (c :: r)) ≫ act X m b := by
          monoidal
      _ = (α_ _ _ _).hom ≫ X b ◁ (ρ_ (T X (c :: r))).hom ≫ kap X m b (c :: r) (alt_tail hw) := by
          rw [ih, MonoidalCategory.whiskerLeft_comp, Category.assoc, act_in']
      _ = _ := by
          rw [kap_ne X m b c r (alt_tail hw) (alt_ne hw)]
          monoidal

theorem Mul_unit : PP X ◁ uP X ≫ Mul X m = (ρ_ (PP X)).hom := by
  apply epiR
  intro w
  rw [← whisker_exchange_assoc, Mul_in, M_unit X m w.1 w.2, rightUnitor_naturality]

theorem in_mul_in (b : Bool) (w : List Bool) (hw : IsAlt w) :
    (inW X ⟨[b], alt_one b⟩ ⊗ₘ inW X ⟨w, hw⟩) ≫ Mul X m = kap X m b w hw := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Mul_in']
  exact act_in' X m b w hw

abbrev mulM (A : AssocAlg C.toMonoidalCat) : A.carrier ⊗ A.carrier ⟶ A.carrier := A.mul

abbrev unitM (A : AssocAlg C.toMonoidalCat) : 𝟙_ C.Obj ⟶ A.carrier := A.unitMap

theorem assocM (A : AssocAlg C.toMonoidalCat) : mulM A ▷ A.carrier ≫ mulM A =
    (α_ A.carrier A.carrier A.carrier).hom ≫ A.carrier ◁ mulM A ≫ mulM A :=
by
  have h := A.mul_assoc
  rw [← Category.assoc]
  exact h

theorem unit_mulM (A : AssocAlg C.toMonoidalCat) :
    unitM A ▷ A.carrier ≫ mulM A = (λ_ A.carrier).hom := A.unit_mul

theorem mul_unitM (A : AssocAlg C.toMonoidalCat) :
    A.carrier ◁ unitM A ≫ mulM A = (ρ_ A.carrier).hom := A.mul_unit

theorem unit_tensor_mul (A : AssocAlg C.toMonoidalCat) {Y : C.Obj} (g : Y ⟶ A.carrier) :
    (unitM A ⊗ₘ g) ≫ mulM A = (λ_ Y).hom ≫ g := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, unit_mulM, leftUnitor_naturality]

theorem tensor_unit_mul (A : AssocAlg C.toMonoidalCat) {Y : C.Obj} (g : Y ⟶ A.carrier) :
    (g ⊗ₘ unitM A) ≫ mulM A = (ρ_ Y).hom ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_unitM, rightUnitor_naturality]

abbrev homM {A R : AssocAlg C.toMonoidalCat} (f : AssocAlgHom A R) : A.carrier ⟶ R.carrier := f.hom

theorem map_unitM {A R : AssocAlg C.toMonoidalCat} (f : AssocAlgHom A R) :
    unitM A ≫ homM f = unitM R := f.map_unit

theorem map_mulM {A R : AssocAlg C.toMonoidalCat} (f : AssocAlgHom A R) :
    mulM A ≫ homM f = (homM f ⊗ₘ homM f) ≫ mulM R := f.map_mul

section univ
variable (R : AssocAlg C.toMonoidalCat) (φ : ∀ b, X b ⟶ R.carrier)

def psi (b : Bool) : X b ⊗ R.carrier ⟶ R.carrier := φ b ▷ R.carrier ≫ mulM R

def hW : (w : List Bool) → (T X w ⟶ R.carrier)
  | [] => unitM R
  | [b] => φ b
  | b :: c :: r => X b ◁ hW (c :: r) ≫ psi X R φ b

def hh : PP X ⟶ R.carrier := cdesc (fun w : AltWord => hW X R φ w.1)

theorem hh_in (w : List Bool) (hw : IsAlt w) : inW X ⟨w, hw⟩ ≫ hh X R φ = hW X R φ w :=
  cin_desc (fun w : AltWord => hW X R φ w.1) ⟨w, hw⟩

def HP : Prop := ∀ b, X b ◁ φ b ≫ psi X R φ b = m b ≫ φ b

theorem psi_mul (b : Bool) : psi X R φ b ▷ R.carrier ≫ mulM R =
    (α_ (X b) R.carrier R.carrier).hom ≫ X b ◁ mulM R ≫ psi X R φ b := by
  unfold psi
  calc _ = (φ b ▷ R.carrier) ▷ R.carrier ≫ (mulM R ▷ R.carrier ≫ mulM R) := by monoidal
    _ = (α_ (X b) R.carrier R.carrier).hom ≫ (φ b ▷ (R.carrier ⊗ R.carrier) ≫
          R.carrier ◁ mulM R) ≫ mulM R := by rw [assocM]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem psi_act (hp : HP X m R φ) (b : Bool) : X b ◁ psi X R φ b ≫ psi X R φ b =
    (α_ (X b) (X b) R.carrier).inv ≫ m b ▷ R.carrier ≫ psi X R φ b := by
  have := hp b
  unfold psi at this ⊢
  calc _ = X b ◁ φ b ▷ R.carrier ≫ (X b ◁ mulM R ≫ φ b ▷ R.carrier) ≫ mulM R := by monoidal
    _ = (α_ (X b) (X b) R.carrier).inv ≫ (X b ◁ φ b ≫ φ b ▷ R.carrier) ▷ R.carrier ≫
          (α_ _ _ _).hom ≫ R.carrier ◁ mulM R ≫ mulM R := by rw [whisker_exchange]; monoidal
    _ = (α_ (X b) (X b) R.carrier).inv ≫ (X b ◁ φ b ≫ φ b ▷ R.carrier ≫ mulM R) ▷ R.carrier ≫
          mulM R := by rw [← assocM]; monoidal
    _ = _ := by
      rw [this]; monoidal

theorem mu_h (hp : HP X m R φ) (b : Bool) : ∀ r : List Bool,
    mu X m b r ≫ hW X R φ (b :: r) = X b ◁ hW X R φ (b :: r) ≫ psi X R φ b
  | [] => (hp b).symm
  | d :: r' => by
    show ((α_ (X b) (X b) (T X (d :: r'))).inv ≫ m b ▷ T X (d :: r')) ≫
        X b ◁ hW X R φ (d :: r') ≫ psi X R φ b =
      X b ◁ (X b ◁ hW X R φ (d :: r') ≫ psi X R φ b) ≫ psi X R φ b
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [psi_act X m R φ hp, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

theorem kap_h (hp : HP X m R φ) (b : Bool) : ∀ (w : List Bool) (hw : IsAlt w),
    kap X m b w hw ≫ hh X R φ = X b ◁ hW X R φ w ≫ psi X R φ b
  | [], hw => by
    rw [kap_nil, Category.assoc, hh_in]
    show (ρ_ (X b)).hom ≫ φ b = X b ◁ unitM R ≫ φ b ▷ R.carrier ≫ mulM R
    rw [whisker_exchange_assoc, mul_unitM, rightUnitor_naturality]
  | c :: r, hw => by
    by_cases h : b = c
    · subst h
      rw [kap_same, Category.assoc, hh_in, mu_h X m R φ hp]
    · rw [kap_ne X m b c r hw h, hh_in]
      rfl

theorem act_h (hp : HP X m R φ) (b : Bool) :
    act X m b ≫ hh X R φ = X b ◁ hh X R φ ≫ psi X R φ b := by
  apply epiL
  intro w
  rw [← Category.assoc, act_in, kap_h X m R φ hp, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun t => X b ◁ t ≫ psi X R φ b) (hh_in X R φ w.1 w.2).symm

theorem M_h (hp : HP X m R φ) : ∀ w : List Bool,
    M X m w ≫ hh X R φ = T X w ◁ hh X R φ ≫ hW X R φ w ▷ R.carrier ≫ mulM R
  | [] => by
    show (λ_ (PP X)).hom ≫ hh X R φ = (𝟙_ _) ◁ hh X R φ ≫ unitM R ▷ R.carrier ≫ mulM R
    rw [unit_mulM, leftUnitor_naturality]
  | [b] => act_h X m R φ hp b
  | b :: c :: r => by
    have ih := M_h hp (c :: r)
    show ((α_ (X b) (T X (c :: r)) (PP X)).hom ≫ X b ◁ M X m (c :: r) ≫ act X m b) ≫ hh X R φ =
      (X b ⊗ T X (c :: r)) ◁ hh X R φ ≫ (X b ◁ hW X R φ (c :: r) ≫ psi X R φ b) ▷ R.carrier ≫
        mulM R
    rw [Category.assoc, Category.assoc, act_h X m R φ hp]
    calc _ = (α_ (X b) (T X (c :: r)) (PP X)).hom ≫
              X b ◁ (M X m (c :: r) ≫ hh X R φ) ≫ psi X R φ b := by monoidal
      _ = ((X b ⊗ T X (c :: r)) ◁ hh X R φ ≫ (X b ◁ hW X R φ (c :: r)) ▷ R.carrier) ≫
              (α_ _ _ _).hom ≫ X b ◁ mulM R ≫ psi X R φ b := by rw [ih]; monoidal
      _ = _ := by rw [← psi_mul]; monoidal

theorem hh_mul (hp : HP X m R φ) :
    Mul X m ≫ hh X R φ = (hh X R φ ⊗ₘ hh X R φ) ≫ mulM R := by
  apply epiR
  intro w
  rw [← Category.assoc, Mul_in, M_h X m R φ hp, MonoidalCategory.tensorHom_def',
    Category.assoc, ← whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun t => T X w.1 ◁ hh X R φ ≫ t ▷ R.carrier ≫ mulM R)
    (hh_in X R φ w.1 w.2).symm

theorem hh_uniq (h' : PP X ⟶ R.carrier) (h1 : uP X ≫ h' = unitM R)
    (h2 : Mul X m ≫ h' = (h' ⊗ₘ h') ≫ mulM R)
    (h3 : ∀ b, inW X ⟨[b], alt_one b⟩ ≫ h' = φ b) :
    ∀ (w : List Bool) (hw : IsAlt w), inW X ⟨w, hw⟩ ≫ h' = hW X R φ w
  | [], hw => h1
  | [b], hw => h3 b
  | b :: c :: r, hw => by
    have ih := hh_uniq h' h1 h2 h3 (c :: r) (alt_tail hw)
    have e1 := in_mul_in X m b (c :: r) (alt_tail hw)
    rw [kap_ne X m b c r (alt_tail hw) (alt_ne hw)] at e1
    rw [← e1, Category.assoc, h2, ← Category.assoc, tensorHom_comp_tensorHom, ih, h3,
      MonoidalCategory.tensorHom_def', Category.assoc]
    rfl

theorem hh_uniq' (h' : PP X ⟶ R.carrier) (h1 : uP X ≫ h' = unitM R)
    (h2 : Mul X m ≫ h' = (h' ⊗ₘ h') ≫ mulM R)
    (h3 : ∀ b, inW X ⟨[b], alt_one b⟩ ≫ h' = φ b) : h' = hh X R φ := by
  apply chom_ext
  intro w
  exact (hh_uniq X m R φ h' h1 h2 h3 w.1 w.2).trans (hh_in X R φ w.1 w.2).symm

end univ
end main

section aug
variable {C : DistMonoidalCat}

abbrev G (U V : C.Obj) : Bool → C.Obj := fun b => if b then V else U

def inF (U V : C.Obj) : U ⟶ C.coprodObj Bool (G U V) := cin (G U V) false

def inT (U V : C.Obj) : V ⟶ C.coprodObj Bool (G U V) := cin (G U V) true

def desc2 {U V Z : C.Obj} (f : U ⟶ Z) (g : V ⟶ Z) : C.coprodObj Bool (G U V) ⟶ Z :=
  cdesc (fun i => by cases i; exact f; exact g)

theorem inF_desc2 {U V Z : C.Obj} (f : U ⟶ Z) (g : V ⟶ Z) : inF U V ≫ desc2 f g = f :=
  cin_desc _ false

theorem inT_desc2 {U V Z : C.Obj} (f : U ⟶ Z) (g : V ⟶ Z) : inT U V ≫ desc2 f g = g :=
  cin_desc _ true

theorem bool_ext {U V Z : C.Obj} (h₁ h₂ : C.coprodObj Bool (G U V) ⟶ Z)
    (hF : inF U V ≫ h₁ = inF U V ≫ h₂) (hT : inT U V ≫ h₁ = inT U V ≫ h₂) : h₁ = h₂ :=
  chom_ext _ _ (fun i => by cases i; exact hF; exact hT)

theorem epi2B {U V Z : C.Obj}
    (f g : C.coprodObj Bool (G U V) ⊗ C.coprodObj Bool (G U V) ⟶ Z)
    (hFF : (inF U V ⊗ₘ inF U V) ≫ f = (inF U V ⊗ₘ inF U V) ≫ g)
    (hFT : (inF U V ⊗ₘ inT U V) ≫ f = (inF U V ⊗ₘ inT U V) ≫ g)
    (hTF : (inT U V ⊗ₘ inF U V) ≫ f = (inT U V ⊗ₘ inF U V) ≫ g)
    (hTT : (inT U V ⊗ₘ inT U V) ≫ f = (inT U V ⊗ₘ inT U V) ≫ g) : f = g :=
  epi2 _ _ (fun i j => by
    cases i <;> cases j
    · exact hFF
    · exact hFT
    · exact hTF
    · exact hTT)

variable (N : NonUnitalAlg C.toMonoidalCat) (A : AssocAlg C.toMonoidalCat)
  (e : C.coprodObj Bool (G (𝟙_ C.Obj) N.carrier) ≅ A.carrier)

abbrev jA : N.carrier ⟶ A.carrier := inT (𝟙_ C.Obj) N.carrier ≫ e.hom

abbrev mulN : N.carrier ⊗ N.carrier ⟶ N.carrier := N.mul

def HE1 : Prop := inF (𝟙_ C.Obj) N.carrier ≫ e.hom = unitM A

def HE2 : Prop := (jA N A e ⊗ₘ jA N A e) ≫ mulM A = mulN N ≫ jA N A e

theorem aug_ext (he1 : HE1 N A e) {Z : C.Obj} (f g : A.carrier ⟶ Z)
    (h1 : unitM A ≫ f = unitM A ≫ g) (h2 : jA N A e ≫ f = jA N A e ≫ g) : f = g := by
  rw [← cancel_epi e.hom]
  apply bool_ext
  · rw [← Category.assoc, ← Category.assoc, he1, h1]
  · rw [← Category.assoc, ← Category.assoc]
    exact h2

theorem aug_ext2 (he1 : HE1 N A e) {Z : C.Obj} (f g : A.carrier ⊗ A.carrier ⟶ Z)
    (h11 : (unitM A ⊗ₘ unitM A) ≫ f = (unitM A ⊗ₘ unitM A) ≫ g)
    (h12 : (unitM A ⊗ₘ jA N A e) ≫ f = (unitM A ⊗ₘ jA N A e) ≫ g)
    (h21 : (jA N A e ⊗ₘ unitM A) ≫ f = (jA N A e ⊗ₘ unitM A) ≫ g)
    (h22 : (jA N A e ⊗ₘ jA N A e) ≫ f = (jA N A e ⊗ₘ jA N A e) ≫ g) : f = g := by
  rw [← cancel_epi (e.hom ⊗ₘ e.hom)]
  apply epi2B
  · rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, he1]
    exact h11
  · rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, he1]
    exact h12
  · rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, he1]
    exact h21
  · rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
    exact h22

variable (R : AssocAlg C.toMonoidalCat) (j : N.carrier ⟶ R.carrier)

def augF : A.carrier ⟶ R.carrier := e.inv ≫ desc2 (unitM R) j

theorem augF_j : jA N A e ≫ augF N A e R j = j := by
  unfold augF
  rw [Category.assoc, e.hom_inv_id_assoc, inT_desc2]

theorem augF_u (he1 : HE1 N A e) : unitM A ≫ augF N A e R j = unitM R := by
  unfold augF
  rw [← he1, Category.assoc, e.hom_inv_id_assoc, inF_desc2]

theorem augF_mul (he1 : HE1 N A e) (he2 : HE2 N A e)
    (hj : (j ⊗ₘ j) ≫ mulM R = mulN N ≫ j) :
    mulM A ≫ augF N A e R j = (augF N A e R j ⊗ₘ augF N A e R j) ≫ mulM R := by
  apply aug_ext2 N A e he1
  · rw [← Category.assoc, unit_tensor_mul, Category.assoc, augF_u N A e R j he1,
      ← Category.assoc, tensorHom_comp_tensorHom, augF_u N A e R j he1, unit_tensor_mul]
  · rw [← Category.assoc, unit_tensor_mul, Category.assoc, augF_j,
      ← Category.assoc, tensorHom_comp_tensorHom, augF_u N A e R j he1, augF_j, unit_tensor_mul]
  · rw [← Category.assoc, tensor_unit_mul, Category.assoc, augF_j,
      ← Category.assoc, tensorHom_comp_tensorHom, augF_u N A e R j he1, augF_j, tensor_unit_mul]
  · rw [← Category.assoc, he2, Category.assoc, augF_j,
      ← Category.assoc, tensorHom_comp_tensorHom, augF_j, hj]

def augHom (he1 : HE1 N A e) (he2 : HE2 N A e) (hj : (j ⊗ₘ j) ≫ mulM R = mulN N ≫ j) :
    AssocAlgHom A R :=
  ⟨augF N A e R j, augF_u N A e R j he1, augF_mul N A e R j he1 he2 hj⟩

theorem aug_phi (he2 : HE2 N A e) (f : AssocAlgHom A R) :
    ((jA N A e ≫ homM f) ⊗ₘ (jA N A e ≫ homM f)) ≫ mulM R = mulN N ≫ jA N A e ≫ homM f := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← map_mulM, ← Category.assoc, he2,
    Category.assoc]

end aug

section final
variable {C : DistMonoidalCat}

def PA (X : Bool → C.Obj) (m : ∀ b, X b ⊗ X b ⟶ X b) (hm : HM X m) : AssocAlg C.toMonoidalCat where
  carrier := PP X
  unitMap := uP X
  mul := Mul X m
  mul_assoc := by
    have h := Mul_assoc X m hm
    rw [← Category.assoc] at h
    exact h
  unit_mul := unit_Mul X m
  mul_unit := Mul_unit X m

theorem jP_mul (X : Bool → C.Obj) (m : ∀ b, X b ⊗ X b ⟶ X b) (b : Bool) :
    (inW X ⟨[b], alt_one b⟩ ⊗ₘ inW X ⟨[b], alt_one b⟩) ≫ Mul X m =
      m b ≫ inW X ⟨[b], alt_one b⟩ := by
  rw [in_mul_in, kap_same]
  rfl

theorem T_eq (Abar Bbar : C.Obj) : ∀ w : List Bool,
    altTensorObj (C := C.toMonoidalCat) Abar Bbar w = T (fun b => if b then Bbar else Abar) w
  | [] => rfl
  | [_] => rfl
  | b :: c :: r => congrArg (C.tensorObj (if b then Bbar else Abar)) (T_eq Abar Bbar (c :: r))

abbrev XX (Abar Bbar : NonUnitalAlg C.toMonoidalCat) : Bool → C.Obj :=
  fun b => if b then Bbar.carrier else Abar.carrier

def mm (Abar Bbar : NonUnitalAlg C.toMonoidalCat) (b : Bool) :
    XX Abar Bbar b ⊗ XX Abar Bbar b ⟶ XX Abar Bbar b := by
  cases b
  · exact mulN Abar
  · exact mulN Bbar

theorem mm_hm (Abar Bbar : NonUnitalAlg C.toMonoidalCat) : HM (XX Abar Bbar) (mm Abar Bbar) := by
  intro b
  cases b
  · have h := Abar.mul_assoc
    rw [← Category.assoc]
    exact h
  · have h := Bbar.mul_assoc
    rw [← Category.assoc]
    exact h

def phi (Abar Bbar : NonUnitalAlg C.toMonoidalCat) {R : AssocAlg C.toMonoidalCat}
    (fa : Abar.carrier ⟶ R.carrier) (fb : Bbar.carrier ⟶ R.carrier) (b : Bool) :
    XX Abar Bbar b ⟶ R.carrier := by
  cases b
  · exact fa
  · exact fb

theorem part1 (C : DistMonoidalCat) (Abar Bbar : NonUnitalAlg C.toMonoidalCat)
    (A B : AssocAlg C.toMonoidalCat)
    (hA : IsAugmentedUnitalization Abar A) (hB : IsAugmentedUnitalization Bbar B) :
    ∃ (P : AssocAlg C.toMonoidalCat) (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
      P.carrier = altCoprodObj C Abar.carrier Bbar.carrier ∧ IsAlgCoproduct A B P inl inr := by
  obtain ⟨eA, hA1, hA2⟩ := hA
  obtain ⟨eB, hB1, hB2⟩ := hB
  have he1A : HE1 Abar A (isoOf eA) := hA1
  have he2A : HE2 Abar A (isoOf eA) := hA2
  have he1B : HE1 Bbar B (isoOf eB) := hB1
  have he2B : HE2 Bbar B (isoOf eB) := hB2
  refine ⟨PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar),
    augHom Abar A (isoOf eA) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
      (inW (XX Abar Bbar) ⟨[false], alt_one false⟩) he1A he2A
      (jP_mul (XX Abar Bbar) (mm Abar Bbar) false),
    augHom Bbar B (isoOf eB) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
      (inW (XX Abar Bbar) ⟨[true], alt_one true⟩) he1B he2B
      (jP_mul (XX Abar Bbar) (mm Abar Bbar) true), ?_, ?_⟩
  · exact congrArg (C.coprodObj AltWord)
      (funext fun w : AltWord => (T_eq Abar.carrier Bbar.carrier w.1).symm)
  · intro R f g
    have hp : HP (XX Abar Bbar) (mm Abar Bbar) R
        (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)) := by
      intro b
      cases b
      · have h := aug_phi Abar A (isoOf eA) R he2A f
        rw [MonoidalCategory.tensorHom_def', Category.assoc] at h
        exact h
      · have h := aug_phi Bbar B (isoOf eB) R he2B g
        rw [MonoidalCategory.tensorHom_def', Category.assoc] at h
        exact h
    refine ⟨⟨hh (XX Abar Bbar) R
        (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)),
      hh_in (XX Abar Bbar) R _ [] alt_nil, hh_mul (XX Abar Bbar) (mm Abar Bbar) R _ hp⟩,
      ⟨?_, ?_⟩, ?_⟩
    · apply aug_ext Abar A (isoOf eA) he1A
      · have h1 := augF_u Abar A (isoOf eA) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
          (inW (XX Abar Bbar) ⟨[false], alt_one false⟩) he1A
        have h2 := hh_in (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g))
          [] alt_nil
        rw [map_unitM]
        have h3 := (congrArg (fun t => t ≫ hh (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)))
            h1).trans h2
        exact (Category.assoc _ _ _).symm.trans h3
      · have h1 := augF_j Abar A (isoOf eA) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
          (inW (XX Abar Bbar) ⟨[false], alt_one false⟩)
        have h2 := hh_in (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g))
          [false] (alt_one false)
        have h3 := (congrArg (fun t => t ≫ hh (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)))
            h1).trans h2
        exact (Category.assoc _ _ _).symm.trans h3
    · apply aug_ext Bbar B (isoOf eB) he1B
      · have h1 := augF_u Bbar B (isoOf eB) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
          (inW (XX Abar Bbar) ⟨[true], alt_one true⟩) he1B
        have h2 := hh_in (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g))
          [] alt_nil
        rw [map_unitM]
        have h3 := (congrArg (fun t => t ≫ hh (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)))
            h1).trans h2
        exact (Category.assoc _ _ _).symm.trans h3
      · have h1 := augF_j Bbar B (isoOf eB) (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
          (inW (XX Abar Bbar) ⟨[true], alt_one true⟩)
        have h2 := hh_in (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g))
          [true] (alt_one true)
        have h3 := (congrArg (fun t => t ≫ hh (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)))
            h1).trans h2
        exact (Category.assoc _ _ _).symm.trans h3
    · intro h' h1 h2
      have key : homM h' = hh (XX Abar Bbar) R
          (phi Abar Bbar (jA Abar A (isoOf eA) ≫ homM f) (jA Bbar B (isoOf eB) ≫ homM g)) := by
        apply hh_uniq' (XX Abar Bbar) (mm Abar Bbar) R _ (homM h') h'.map_unit h'.map_mul
        intro b
        cases b
        · have e1 := congrArg (fun t => jA Abar A (isoOf eA) ≫ t) h1
          have e2 := augF_j Abar A (isoOf eA)
            (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
            (inW (XX Abar Bbar) ⟨[false], alt_one false⟩)
          exact (congrArg (fun t => t ≫ homM h') e2).symm.trans
            ((Category.assoc _ _ _).trans e1)
        · have e1 := congrArg (fun t => jA Bbar B (isoOf eB) ≫ t) h2
          have e2 := augF_j Bbar B (isoOf eB)
            (PA (XX Abar Bbar) (mm Abar Bbar) (mm_hm Abar Bbar))
            (inW (XX Abar Bbar) ⟨[true], alt_one true⟩)
          exact (congrArg (fun t => t ≫ homM h') e2).symm.trans
            ((Category.assoc _ _ _).trans e1)
      cases h' with
      | mk hom hu hmul =>
        change hom = _ at key
        subst key
        rfl

end final

section two

def pu : (b : Bool) → (if b then PUnit.{1} else PUnit.{1})
  | false => PUnit.unit
  | true => PUnit.unit

def Nb : NonUnitalAlg setDistMonoidalCat.toMonoidalCat where
  carrier := PUnit
  mul := fun _ => PUnit.unit
  mul_assoc := rfl

def Ab : AssocAlg setDistMonoidalCat.toMonoidalCat where
  carrier := Bool
  unitMap := fun _ => false
  mul := fun p => p.1 || p.2
  mul_assoc := by
    funext p
    obtain ⟨⟨a, b⟩, c⟩ := p
    cases a <;> cases b <;> cases c <;> rfl
  unit_mul := by
    funext p
    obtain ⟨a, b⟩ := p
    cases b <;> rfl
  mul_unit := by
    funext p
    obtain ⟨a, b⟩ := p
    cases a <;> rfl

theorem Ab_aug : IsAugmentedUnitalization Nb Ab := by
  refine ⟨⟨fun p => p.1, fun b => ⟨b, pu b⟩, ?_, ?_⟩, ?_, ?_⟩
  · funext p
    obtain ⟨b, x⟩ := p
    cases b <;> rfl
  · funext b
    rfl
  · rfl
  · rfl

def aw : ℕ → Bool → List Bool
  | 0, _ => []
  | n + 1, b => b :: aw n (!b)

theorem aw_alt : ∀ (n : ℕ) (b : Bool), IsAlt (aw n b)
  | 0, _ => trivial
  | 1, _ => trivial
  | n + 2, b => ⟨by cases b <;> simp, aw_alt (n + 1) (!b)⟩

theorem aw_length : ∀ (n : ℕ) (b : Bool), (aw n b).length = n
  | 0, _ => rfl
  | n + 1, b => by simp [aw, aw_length n]

def elt : ∀ w : List Bool,
    altTensorObj (C := setDistMonoidalCat.toMonoidalCat) PUnit PUnit w
  | [] => PUnit.unit
  | [b] => pu b
  | b :: c :: r => (pu b, elt (c :: r))

def f0 (n : ℕ) : altCoprodObj setDistMonoidalCat PUnit PUnit :=
  ⟨⟨aw n false, aw_alt n false⟩, elt (aw n false)⟩

theorem f0_inj : Function.Injective f0 := by
  intro a b h
  have h1 : (f0 a).1.1.length = (f0 b).1.1.length := by rw [h]
  have ha : (f0 a).1.1.length = a := aw_length a false
  have hb : (f0 b).1.1.length = b := aw_length b false
  omega

theorem no_inj : ¬ ∃ g : ℕ → setDistMonoidalCat.tensorObj Ab.carrier Ab.carrier,
    Function.Injective g := by
  show ¬ ∃ g : ℕ → Bool × Bool, Function.Injective g
  rintro ⟨g, hg⟩
  exact not_injective_infinite_finite g hg

theorem part2 : ∃ (Abar Bbar : NonUnitalAlg setDistMonoidalCat.toMonoidalCat)
      (A B P : AssocAlg setDistMonoidalCat.toMonoidalCat)
      (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
      IsAugmentedUnitalization Abar A ∧
      IsAugmentedUnitalization Bbar B ∧
      IsAlgCoproduct A B P inl inr ∧
      (∃ f : Nat → P.carrier, Function.Injective f) ∧
      (¬ ∃ g : Nat → setDistMonoidalCat.tensorObj A.carrier B.carrier, Function.Injective g) ∧
      (CatIso setDistMonoidalCat.toCat P.carrier
        (setDistMonoidalCat.tensorObj A.carrier B.carrier) → False) := by
  obtain ⟨⟨Pc, Pu, Pm, Pa, Pum, Pmu⟩, inl, inr, hP, hco⟩ :=
    part1 setDistMonoidalCat Nb Nb Ab Ab Ab_aug Ab_aug
  change Pc = altCoprodObj setDistMonoidalCat PUnit PUnit at hP
  subst hP
  refine ⟨Nb, Nb, Ab, Ab, _, inl, inr, Ab_aug, Ab_aug, hco, ⟨f0, f0_inj⟩, no_inj, ?_⟩
  intro i
  apply no_inj
  refine ⟨fun n => i.hom (f0 n), ?_⟩
  intro a b hab
  apply f0_inj
  have ha : i.inv (i.hom (f0 a)) = f0 a := congrFun i.hom_inv (f0 a)
  have hb : i.inv (i.hom (f0 b)) = f0 b := congrFun i.hom_inv (f0 b)
  rw [← ha, ← hb]
  exact congrArg i.inv hab

end two
end OMA.W2666

theorem OMA.solution : type_of% @OMA.S_mo_431143.main :=
  ⟨OMA.W2666.part1, OMA.W2666.part2⟩
