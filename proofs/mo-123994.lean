import OMAStatements.S_mo_123994

/-
Crux. For every u v w, {k : Type u} [Field k], {C : Type v} [Category.{w} C]
[MonoidalCategory C], {ω : C ⥤ FGModuleCat.{u} k} [ω.Monoidal],
{A B : CommHopfAlgCat.{u} k}, (α : FiberLift A ω) [α.functor.EssSurj],
(β : FiberLift B ω) and (L : FiberLift B (fiber A)), if α.IsTensor and β.IsTensor
and (∀ X : C, L.coaction (α.functor.obj X) = β.coaction X), then L.PreservesRepTensor.
-/

namespace OMA
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct
namespace S_mo_123994

universe u v w v' w'

variable {k : Type u} [Field k]

private theorem intertwines_comp {A : CommHopfAlgCat.{u} k}
    {U V W : FGModuleCat.{u} k}
    {c : U →ₗ[k] U ⊗[k] A} {d : V →ₗ[k] V ⊗[k] A} {e : W →ₗ[k] W ⊗[k] A}
    {f : U ⟶ V} {g : V ⟶ W} (hf : Intertwines c d f) (hg : Intertwines d e g) :
    Intertwines c e (f ≫ g) := by
  dsimp [Intertwines] at hf hg ⊢
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem intertwines_inv {A : CommHopfAlgCat.{u} k} {V W : FGModuleCat.{u} k}
    {c : V →ₗ[k] V ⊗[k] A} {d : W →ₗ[k] W ⊗[k] A}
    (e : V ≅ W) (h : Intertwines c d e.hom) : Intertwines d c e.inv := by
  have h₁ : e.inv.hom.hom ∘ₗ e.hom.hom.hom = LinearMap.id :=
    (by simpa only [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : V ⟶ V => f.hom.hom) e.hom_inv_id)
  have h₂ : e.hom.hom.hom ∘ₗ e.inv.hom.hom = LinearMap.id :=
    (by simpa only [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : W ⟶ W => f.hom.hom) e.inv_hom_id)
  have h₃ : (TensorProduct.map e.inv.hom.hom (LinearMap.id : A →ₗ[k] A)) ∘ₗ
      TensorProduct.map e.hom.hom.hom LinearMap.id = LinearMap.id := by
    rw [← TensorProduct.map_comp, h₁, LinearMap.id_comp, TensorProduct.map_id]
  unfold Intertwines at h ⊢
  calc
    _ = (TensorProduct.map e.inv.hom.hom LinearMap.id ∘ₗ
          TensorProduct.map e.hom.hom.hom LinearMap.id) ∘ₗ c ∘ₗ e.inv.hom.hom := by
      rw [h₃, LinearMap.id_comp]
    _ = TensorProduct.map e.inv.hom.hom LinearMap.id ∘ₗ
          (TensorProduct.map e.hom.hom.hom LinearMap.id ∘ₗ c) ∘ₗ e.inv.hom.hom := by
      simp only [LinearMap.comp_assoc]
    _ = _ := by
      rw [← h]
      simp only [LinearMap.comp_assoc, h₂, LinearMap.comp_id]

private theorem intertwines_tensor {A : CommHopfAlgCat.{u} k}
    {U V W Z : FGModuleCat.{u} k}
    {c : U →ₗ[k] U ⊗[k] A} {d : V →ₗ[k] V ⊗[k] A}
    {c' : W →ₗ[k] W ⊗[k] A} {d' : Z →ₗ[k] Z ⊗[k] A}
    {f : U ⟶ W} {g : V ⟶ Z} (hf : Intertwines c c' f) (hg : Intertwines d d' g) :
    Intertwines (tensorCoaction c d) (tensorCoaction c' d') (f ⊗ₘ g) := by
  unfold Intertwines at hf hg ⊢
  let F := f.hom.hom
  let G := g.hom.hom
  let a : A →ₗ[k] A := LinearMap.id
  have h₁ : TensorProduct.map c' d' ∘ₗ TensorProduct.map F G =
      TensorProduct.map (TensorProduct.map F a) (TensorProduct.map G a) ∘ₗ
        TensorProduct.map c d := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]
  have h₂ := TensorProduct.tensorTensorTensorComm_comp_map (R := k) F a G a
  have h₃ :
      TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
        TensorProduct.map (TensorProduct.map F G) (TensorProduct.map a a) =
      TensorProduct.map (TensorProduct.map F G) a ∘ₗ
        TensorProduct.map LinearMap.id (LinearMap.mul' k A) := by
    simp only [a, ← TensorProduct.map_comp, TensorProduct.map_id,
      LinearMap.id_comp, LinearMap.comp_id]
  change tensorCoaction c' d' ∘ₗ TensorProduct.map F G =
    TensorProduct.map (TensorProduct.map F G) a ∘ₗ tensorCoaction c d
  unfold tensorCoaction
  calc
    _ = TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k W A Z A).toLinearMap ∘ₗ
        (TensorProduct.map c' d' ∘ₗ TensorProduct.map F G) := by
      simp only [LinearMap.comp_assoc]
    _ = TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
        ((TensorProduct.tensorTensorTensorComm k W A Z A).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map F a) (TensorProduct.map G a)) ∘ₗ
        TensorProduct.map c d := by
      rw [h₁]
      simp only [LinearMap.comp_assoc]
    _ = (TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
          TensorProduct.map (TensorProduct.map F G) (TensorProduct.map a a)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k U A V A).toLinearMap ∘ₗ
        TensorProduct.map c d := by
      rw [h₂]
      simp only [LinearMap.comp_assoc]
    _ = _ := by rw [h₃]; simp only [LinearMap.comp_assoc]

private theorem preservesRepTensor_of_agreement
    {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {ω : C ⥤ FGModuleCat.{u} k} [ω.Monoidal]
    {A B : CommHopfAlgCat.{u} k} (α : FiberLift A ω) [α.functor.EssSurj]
    (β : FiberLift B ω) (L : FiberLift B (fiber A))
    (hα : α.IsTensor) (hβ : β.IsTensor)
    (hL : ∀ X : C, L.coaction (α.functor.obj X) = β.coaction X) :
    L.PreservesRepTensor := by
  let E := α.functor
  have homA {X Y : Rep A} (f : X ⟶ Y) :
      Intertwines X.coaction.map Y.coaction.map ((fiber A).map f) := f.property
  have homB {X Y : Rep A} (f : X ⟶ Y) :
      Intertwines (L.coaction X).map (L.coaction Y).map ((fiber A).map f) := L.naturality f
  constructor
  · intro Z f hf
    let z := E.objPreimage Z
    let ez : E.obj z ≅ Z := E.objObjPreimageIso Z
    let e : ω.obj z ≅ Z.V := (fiber A).mapIso ez
    let η : 𝟙_ (FGModuleCat.{u} k) ≅ ω.obj (𝟙_ C) := Functor.Monoidal.εIso ω
    let g : E.obj (𝟙_ C) ⟶ E.obj z :=
      ⟨η.inv ≫ f ≫ e.inv, intertwines_comp (intertwines_inv η hα.1)
        (intertwines_comp hf (homA ez.inv))⟩
    have hg : Intertwines (β.coaction (𝟙_ C)).map (β.coaction z).map
        (η.inv ≫ f ≫ e.inv) := by
      have hh := homB g
      change Intertwines (L.coaction (α.functor.obj (𝟙_ C))).map
        (L.coaction (α.functor.obj z)).map (η.inv ≫ f ≫ e.inv) at hh
      simp only [hL] at hh
      exact hh
    have he : Intertwines (β.coaction z).map (L.coaction Z).map e.hom := by
      have hh := homB ez.hom
      change Intertwines (L.coaction (α.functor.obj z)).map (L.coaction Z).map e.hom at hh
      simp only [hL] at hh
      exact hh
    have hh := intertwines_comp
      (show Intertwines (unitCoaction B) (β.coaction (𝟙_ C)).map η.hom from hβ.1)
      (intertwines_comp hg he)
    have heq : η.hom ≫ (η.inv ≫ f ≫ e.inv) ≫ e.hom = f := by simp
    exact Eq.mp (congrArg (fun g => @Intertwines k _ B (𝟙_ (FGModuleCat.{u} k)) Z.V
      (unitCoaction B) (L.coaction Z).map g) heq) hh
  · intro X Y Z f hf
    let x := E.objPreimage X
    let y := E.objPreimage Y
    let z := E.objPreimage Z
    let ex : E.obj x ≅ X := E.objObjPreimageIso X
    let ey : E.obj y ≅ Y := E.objObjPreimageIso Y
    let ez : E.obj z ≅ Z := E.objObjPreimageIso Z
    let e₁ : ω.obj x ≅ X.V := (fiber A).mapIso ex
    let e₂ : ω.obj y ≅ Y.V := (fiber A).mapIso ey
    let e₃ : ω.obj z ≅ Z.V := (fiber A).mapIso ez
    let μ : (ω.obj x ⊗ ω.obj y : FGModuleCat k) ≅ ω.obj (x ⊗ y) :=
      Functor.Monoidal.μIso ω x y
    let g : E.obj (x ⊗ y) ⟶ E.obj z :=
      ⟨μ.inv ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ f ≫ e₃.inv,
        intertwines_comp (intertwines_inv μ (hα.2 x y))
          (intertwines_comp (intertwines_tensor (homA ex.hom) (homA ey.hom))
            (intertwines_comp hf (homA ez.inv)))⟩
    have hg : Intertwines (β.coaction (x ⊗ y)).map (β.coaction z).map
        (μ.inv ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ f ≫ e₃.inv) := by
      have hh := homB g
      change Intertwines (L.coaction (α.functor.obj (x ⊗ y))).map
        (L.coaction (α.functor.obj z)).map
        (μ.inv ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ f ≫ e₃.inv) at hh
      simp only [hL] at hh
      exact hh
    have hx : Intertwines (L.coaction X).map (β.coaction x).map e₁.inv := by
      have hh := homB ex.inv
      change Intertwines (L.coaction X).map (L.coaction (α.functor.obj x)).map e₁.inv at hh
      simp only [hL] at hh
      exact hh
    have hy : Intertwines (L.coaction Y).map (β.coaction y).map e₂.inv := by
      have hh := homB ey.inv
      change Intertwines (L.coaction Y).map (L.coaction (α.functor.obj y)).map e₂.inv at hh
      simp only [hL] at hh
      exact hh
    have hz : Intertwines (β.coaction z).map (L.coaction Z).map e₃.hom := by
      have hh := homB ez.hom
      change Intertwines (L.coaction (α.functor.obj z)).map (L.coaction Z).map e₃.hom at hh
      simp only [hL] at hh
      exact hh
    have hh := intertwines_comp (intertwines_tensor hx hy)
      (intertwines_comp
        (show Intertwines (tensorCoaction (β.coaction x).map (β.coaction y).map)
          (β.coaction (x ⊗ y)).map μ.hom from hβ.2 x y)
        (intertwines_comp hg hz))
    have heq :
        (e₁.inv ⊗ₘ e₂.inv) ≫ μ.hom ≫ (μ.inv ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ f ≫ e₃.inv) ≫
          e₃.hom = f := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact Iso.inv_hom_id_assoc (tensorIso e₁ e₂) f
    exact Eq.mp (congrArg (fun g => @Intertwines k _ B (X.V ⊗ Y.V) Z.V
      (tensorCoaction (L.coaction X).map (L.coaction Y).map) (L.coaction Z).map g) heq) hh

private theorem coaction_eq {B : CommHopfAlgCat.{u} k} {V : FGModuleCat.{u} k}
    {c d : Coaction B V} (h : c.map = d.map) : c = d := by
  cases c
  cases d
  congr

private theorem coaction_eq_of_intertwines {B : CommHopfAlgCat.{u} k}
    {V W : FGModuleCat.{u} k} {c : Coaction B V} {d d' : Coaction B W}
    (e : V ≅ W) (h : Intertwines c.map d.map e.hom) (h' : Intertwines c.map d'.map e.hom) :
    d = d' := by
  apply coaction_eq
  have hi : e.hom.hom.hom ∘ₗ e.inv.hom.hom = LinearMap.id := by
    simpa only [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : W ⟶ W => f.hom.hom) e.inv_hom_id
  have hEq := h.trans h'.symm
  have hEq' := congrArg (fun l => l ∘ₗ e.inv.hom.hom) hEq
  simpa only [LinearMap.comp_assoc, hi, LinearMap.comp_id] using hEq'

private noncomputable def transportCoaction {B : CommHopfAlgCat.{u} k}
    {V W : FGModuleCat.{u} k} (e : V ≅ W) (c : Coaction B V) : Coaction B W := by
  let a := e.hom.hom.hom
  let b := e.inv.hom.hom
  let I : B →ₗ[k] B := LinearMap.id
  let T := TensorProduct.map a I
  let d := T ∘ₗ c.map ∘ₗ b
  have hba : b ∘ₗ a = LinearMap.id := by
    simpa only [a, b, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : V ⟶ V => f.hom.hom) e.hom_inv_id
  have hab : a ∘ₗ b = LinearMap.id := by
    simpa only [a, b, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : W ⟶ W => f.hom.hom) e.inv_hom_id
  have hd : d ∘ₗ a = T ∘ₗ c.map := by
    simp only [d, LinearMap.comp_assoc, hba, LinearMap.comp_id]
  have hε : (TensorProduct.rid k W).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
        Coalgebra.counit ∘ₗ T =
      a ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id Coalgebra.counit := by
    ext x y
    simp [T, I]
  have hμ : (TensorProduct.assoc k W B B).toLinearMap ∘ₗ TensorProduct.map T I =
      TensorProduct.map a (LinearMap.id : B ⊗[k] B →ₗ[k] B ⊗[k] B) ∘ₗ
        (TensorProduct.assoc k V B B).toLinearMap := by
    ext x y z
    simp [T, I]
  have hδ : TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ T =
      TensorProduct.map a (LinearMap.id : B ⊗[k] B →ₗ[k] B ⊗[k] B) ∘ₗ
        TensorProduct.map LinearMap.id Coalgebra.comul := by
    ext x y
    simp [T, I]
  have hmap : TensorProduct.map d I ∘ₗ T =
      TensorProduct.map T I ∘ₗ TensorProduct.map c.map I := by
    change TensorProduct.map d I ∘ₗ TensorProduct.map a I =
      TensorProduct.map T I ∘ₗ TensorProduct.map c.map I
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hd]
  refine ⟨d, ?_, ?_⟩
  · change (TensorProduct.rid k W).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ (T ∘ₗ c.map ∘ₗ b) = _
    calc
      _ = ((TensorProduct.rid k W).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ T) ∘ₗ c.map ∘ₗ b := by
        simp only [LinearMap.comp_assoc]
      _ = a ∘ₗ ((TensorProduct.rid k V).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ c.map) ∘ₗ b := by
        rw [hε]
        simp only [LinearMap.comp_assoc]
      _ = _ := by rw [c.counit, LinearMap.id_comp, hab]
  · change (TensorProduct.assoc k W B B).toLinearMap ∘ₗ
      TensorProduct.map d I ∘ₗ (T ∘ₗ c.map ∘ₗ b) =
      TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ (T ∘ₗ c.map ∘ₗ b)
    let K := TensorProduct.map a (LinearMap.id : B ⊗[k] B →ₗ[k] B ⊗[k] B)
    calc
      _ = (TensorProduct.assoc k W B B).toLinearMap ∘ₗ
          (TensorProduct.map d I ∘ₗ T) ∘ₗ c.map ∘ₗ b := by
        simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.assoc k W B B).toLinearMap ∘ₗ TensorProduct.map T I) ∘ₗ
          TensorProduct.map c.map I ∘ₗ c.map ∘ₗ b := by
        rw [hmap]
        simp only [LinearMap.comp_assoc]
      _ = K ∘ₗ ((TensorProduct.assoc k V B B).toLinearMap ∘ₗ
          TensorProduct.map c.map I ∘ₗ c.map) ∘ₗ b := by
        rw [hμ]
        simp only [K, LinearMap.comp_assoc]
      _ = (TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ T) ∘ₗ c.map ∘ₗ b := by
        rw [show I = LinearMap.id from rfl, c.coassoc, hδ]
        simp only [K, LinearMap.comp_assoc]
      _ = _ := by simp only [LinearMap.comp_assoc]

private theorem intertwines_transport {B : CommHopfAlgCat.{u} k}
    {V W : FGModuleCat.{u} k} (e : V ≅ W) (c : Coaction B V) :
    Intertwines c.map (transportCoaction e c).map e.hom := by
  have h : e.inv.hom.hom ∘ₗ e.hom.hom.hom = LinearMap.id := by
    simpa only [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id] using
      congrArg (fun f : V ⟶ V => f.hom.hom) e.hom_inv_id
  change (TensorProduct.map e.hom.hom.hom LinearMap.id ∘ₗ c.map ∘ₗ e.inv.hom.hom) ∘ₗ
      e.hom.hom.hom = _
  simp only [LinearMap.comp_assoc, h, LinearMap.comp_id]

private theorem lift_ext {C : Type v} [Category.{w} C]
    {F : C ⥤ FGModuleCat.{u} k} {B : CommHopfAlgCat.{u} k} {L M : FiberLift B F}
    (h : ∀ X, L.coaction X = M.coaction X) : L = M := by
  cases L with
  | mk c hc =>
    cases M with
    | mk d hd =>
      have hcd : c = d := funext h
      subst d
      rfl

private def precomposeLift {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
    {B : CommHopfAlgCat.{u} k} {F : D ⥤ FGModuleCat.{u} k}
    (f : C ⥤ D) (L : FiberLift B F) : FiberLift B (f ⋙ F) where
  coaction X := L.coaction (f.obj X)
  naturality g := L.naturality (f.map g)

private theorem precomposeLift_isTensor {C : Type v} {D : Type v'}
    [Category.{w} C] [Category.{w'} D] [MonoidalCategory C] [MonoidalCategory D]
    {B : CommHopfAlgCat.{u} k} {F : D ⥤ FGModuleCat.{u} k} [F.Monoidal]
    (f : C ⥤ D) [f.Monoidal] (L : FiberLift B F) (hL : L.IsTensor) :
    (precomposeLift f L).IsTensor := by
  constructor
  · exact intertwines_comp hL.1 (L.naturality (Functor.LaxMonoidal.ε f))
  · intro X Y
    exact intertwines_comp (hL.2 (f.obj X) (f.obj Y))
      (L.naturality (Functor.LaxMonoidal.μ f X Y))

private def castLift {C : Type v} [Category.{w} C] {F G : C ⥤ FGModuleCat.{u} k}
    {B : CommHopfAlgCat.{u} k} (h : F = G) (L : FiberLift B F) : FiberLift B G :=
  h ▸ L

private theorem castLift_functor {C : Type v} [Category.{w} C] {F G : C ⥤ FGModuleCat.{u} k}
    {B : CommHopfAlgCat.{u} k} (h : F = G) (L : FiberLift B F) :
    (castLift h L).functor = L.functor := by
  subst G
  rfl

private theorem castLift_isTensor {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {F G : C ⥤ FGModuleCat.{u} k} [F.Monoidal] [G.Monoidal] {B : CommHopfAlgCat.{u} k}
    (h : F = G) (hh : NatTrans.IsMonoidal (eqToHom h))
    (L : FiberLift B F) (hL : L.IsTensor) : (castLift h L).IsTensor := by
  subst G
  constructor
  · have hε := hh.unit
    simp only [eqToHom_refl, NatTrans.id_app, Category.comp_id] at hε
    have h₁ := hL.1
    rw [hε] at h₁
    exact h₁
  · intro X Y
    have hμ := hh.tensor X Y
    simp only [eqToHom_refl, NatTrans.id_app, Category.comp_id, id_tensorHom_id,
      Category.id_comp] at hμ
    have h₂ := hL.2 X Y
    rw [hμ] at h₂
    exact h₂

private noncomputable def transportLift {C : Type v} [Category.{w} C]
    {F G : C ⥤ FGModuleCat.{u} k} {B : CommHopfAlgCat.{u} k} (e : F ≅ G)
    (L : FiberLift B F) : FiberLift B G where
  coaction X := transportCoaction (e.app X) (L.coaction X)
  naturality {X Y} g := by
    have h₁ := intertwines_transport (e.app X) (L.coaction X)
    have h₂ := intertwines_transport (e.app Y) (L.coaction Y)
    have hh := intertwines_comp (intertwines_inv (e.app X) h₁)
      (intertwines_comp (L.naturality g) h₂)
    have heq : (e.app X).inv ≫ F.map g ≫ (e.app Y).hom = G.map g := by
      change (e.app X).inv ≫ F.map g ≫ e.hom.app Y = G.map g
      rw [e.hom.naturality]
      change (e.app X).inv ≫ (e.app X).hom ≫ G.map g = G.map g
      rw [Iso.inv_hom_id_assoc]
    rw [heq] at hh
    exact hh

private noncomputable def descendLift {C : Type v} [Category.{w} C]
    {ω : C ⥤ FGModuleCat.{u} k} {A B : CommHopfAlgCat.{u} k}
    (α : FiberLift A ω) [α.functor.IsEquivalence] (β : FiberLift B ω) :
    FiberLift B (fiber A) :=
  let e := α.functor.asEquivalence
  let η : e.inverse ⋙ ω ≅ fiber A := Functor.isoWhiskerRight e.counitIso (fiber A)
  transportLift η (precomposeLift e.inverse β)

private theorem descendLift_agreement {C : Type v} [Category.{w} C]
    {ω : C ⥤ FGModuleCat.{u} k} {A B : CommHopfAlgCat.{u} k}
    (α : FiberLift A ω) [α.functor.IsEquivalence] (β : FiberLift B ω) (X : C) :
    (descendLift α β).coaction (α.functor.obj X) = β.coaction X := by
  let e := α.functor.asEquivalence
  let η : e.inverse ⋙ ω ≅ fiber A := Functor.isoWhiskerRight e.counitIso (fiber A)
  let U := α.functor.obj X
  change transportCoaction (η.app U) (β.coaction (e.inverse.obj U)) = β.coaction X
  apply coaction_eq_of_intertwines (η.app U)
  · exact intertwines_transport _ _
  · have heq : (η.app U).hom = ω.map (e.unitInv.app X) := by
      change (fiber A).map (e.counit.app (e.functor.obj X)) = _
      rw [e.counit_app_functor] <;> rfl
    have hh := β.naturality (e.unitInv.app X)
    erw [← heq] at hh
    exact hh

private def restrictLift {A B : CommHopfAlgCat.{u} k} (m : A ⟶ B) :
    FiberLift B (fiber A) where
  coaction X := corestrict m X.coaction
  naturality f := ((restrict m).map f).property

private theorem cancel_precompose_lift {C : Type v} [Category.{w} C]
    {ω : C ⥤ FGModuleCat.{u} k} {A B : CommHopfAlgCat.{u} k}
    (α : FiberLift A ω) [α.functor.EssSurj] (L M : FiberLift B (fiber A))
    (h : α.functor ⋙ L.functor = α.functor ⋙ M.functor) :
    L.functor = M.functor := by
  have hp (X : C) : L.coaction (α.functor.obj X) = M.coaction (α.functor.obj X) := by
    have he := Functor.congr_obj h X
    change (⟨ω.obj X, L.coaction (α.functor.obj X)⟩ : Rep B) =
      ⟨ω.obj X, M.coaction (α.functor.obj X)⟩ at he
    exact eq_of_heq (Rep.mk.inj he).2
  congr 1
  apply lift_ext
  intro X
  let z := α.functor.objPreimage X
  let e := α.functor.objObjPreimageIso X
  have hM := M.naturality e.hom
  change Intertwines (M.coaction (α.functor.obj z)).map (M.coaction X).map
    ((fiber A).map e.hom) at hM
  rw [← hp z] at hM
  exact coaction_eq_of_intertwines ((fiber A).mapIso e) (L.naturality e.hom) hM

end S_mo_123994
end OMA

open OMA.S_mo_123994 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_123994.main := by
  intro k _ C D _ _ _ _ _ _ _ _ _ _ _ _ ω ω' _ _ _ _ _ _ _ _ _ _
    A B α α' _ _ hα hα' hR b _ _ h hb
  let β₀ := precomposeLift b α'
  let β := castLift h β₀
  have hβ : β.IsTensor := castLift_isTensor h hb β₀ (precomposeLift_isTensor b α' hα')
  have hβfun : β.functor = b ⋙ α'.functor := castLift_functor h β₀
  let L := descendLift α β
  have hL := descendLift_agreement α β
  have ht := preservesRepTensor_of_agreement α β L hα hβ hL
  have hfun : α.functor ⋙ L.functor = β.functor := by
    have he : precomposeLift α.functor L = β := lift_ext hL
    exact congrArg FiberLift.functor he
  obtain ⟨m, hm⟩ := hR.2.2 L.functor ⟨L, rfl, ht⟩
  have hm' : b ⋙ α'.functor = α.functor ⋙ restrict m := by rw [hm, hfun, hβfun]
  refine ⟨m, hm', ?_⟩
  intro n hn
  exact hR.2.1 (cancel_precompose_lift α (restrictLift n) (restrictLift m) (hn.symm.trans hm'))
