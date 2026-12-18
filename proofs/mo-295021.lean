import OMAStatements.S_mo_295021

open OMA.S_mo_295021
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_295021

universe u v w

section Construction

variable {C : Type u} [SmallCategory C]

def InImage {c : C} (F : C ⥤ Type u) (K : Test.{u, v, w} C c) (y : F.obj c) : Prop :=
  ∃ (j : K.J) (x : F.obj (K.diagram.obj j)), F.map (K.legs.app j) x = y

def ColimStep {c : C} (F : C ⥤ Type u) (K : Test.{u, v, w} C c) :
    (Σ j : K.J, F.obj (K.diagram.obj j)) → (Σ j : K.J, F.obj (K.diagram.obj j)) → Prop :=
  fun p q => ∃ m : p.1 ⟶ q.1, F.map (K.diagram.map m) p.2 = q.2

def ColimRel {c : C} (F : C ⥤ Type u) (K : Test.{u, v, w} C c) :=
  Relation.EqvGen (ColimStep F K)

lemma hom_apply_eq {X Y : Type u} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congr_arg (fun φ : X ⟶ Y => φ x) h

lemma inImage_map {c : C} {F G : C ⥤ Type u} (f : F ⟶ G) (K : Test.{u, v, w} C c)
    {y : F.obj c} (h : InImage F K y) : InImage G K (f.app c y) := by
  rcases h with ⟨j, x, rfl⟩
  refine ⟨j, f.app (K.diagram.obj j) x, ?_⟩
  have hn := hom_apply_eq (f.naturality (K.legs.app j)) x
  exact hn.symm

lemma colimRel_map {c : C} {F G : C ⥤ Type u} (f : F ⟶ G) (K : Test.{u, v, w} C c)
    {p q : Σ j : K.J, F.obj (K.diagram.obj j)} (h : ColimRel F K p q) :
    ColimRel G K ⟨p.1, f.app (K.diagram.obj p.1) p.2⟩ ⟨q.1, f.app (K.diagram.obj q.1) q.2⟩ := by
  induction h with
  | rel x y hxy =>
    apply Relation.EqvGen.rel
    rcases hxy with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hn := hom_apply_eq (f.naturality (K.diagram.map m)) x.2
    rw [← hm]
    exact hn.symm
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma cocone_eq_of_colimRel {c : C} (F : C ⥤ Type u) (K : Test.{u, v, w} C c)
    (s : Cocone (K.diagram ⋙ F)) {p q : Σ j : K.J, F.obj (K.diagram.obj j)}
    (h : ColimRel F K p q) : s.ι.app p.1 p.2 = s.ι.app q.1 q.2 := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨m, hm⟩
    have hw := hom_apply_eq (s.w m) x.2
    rw [← hm]
    exact hw.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma nonempty_isColimit_iff {c : C} (F : C ⥤ Type u) (K : Test.{u, v, w} C c) :
    Nonempty (IsColimit (F.mapCocone K.cocone)) ↔
      (∀ y : F.obj c, InImage F K y) ∧
      (∀ (j₁ j₂ : K.J) (x₁ : F.obj (K.diagram.obj j₁)) (x₂ : F.obj (K.diagram.obj j₂)),
        F.map (K.legs.app j₁) x₁ = F.map (K.legs.app j₂) x₂ →
        ColimRel F K ⟨j₁, x₁⟩ ⟨j₂, x₂⟩) := by
  constructor
  · rintro ⟨hc⟩
    constructor
    · intro y
      by_contra hny
      let s : Cocone (K.diagram ⋙ F) :=
        { pt := ULift.{u} Bool
          ι :=
            { app := fun _ => TypeCat.ofHom (fun _ => ULift.up true)
              naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl } }
      let g₁ : F.obj c ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ => ULift.up true)
      let g₂ : F.obj c ⟶ ULift.{u} Bool :=
        TypeCat.ofHom (fun z => @ite _ (z = y) (Classical.propDecidable _) (ULift.up false) (ULift.up true))
      have hg₁ : g₁ = hc.desc s := hc.uniq s g₁ (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      have hg₂ : g₂ = hc.desc s := hc.uniq s g₂ (fun j => ConcreteCategory.hom_ext _ _ fun x => by
        change (@ite _ (F.map (K.legs.app j) x = y) (Classical.propDecidable _)
          (ULift.up false) (ULift.up true)) = ULift.up true
        rw [if_neg]
        intro hEq
        exact hny ⟨j, x, hEq⟩)
      have h12 : g₁ = g₂ := hg₁.trans hg₂.symm
      have hy := hom_apply_eq h12 y
      change ULift.up true = (@ite _ (y = y) (Classical.propDecidable _) (ULift.up false) (ULift.up true)) at hy
      rw [if_pos rfl] at hy
      exact Bool.noConfusion (congr_arg ULift.down hy)
    · intro j₁ j₂ x₁ x₂ hEq
      by_contra hnr
      let s : Cocone (K.diagram ⋙ F) :=
        { pt := ULift.{u} Bool
          ι :=
            { app := fun j => TypeCat.ofHom (fun x =>
                @ite _ (ColimRel F K ⟨j₁, x₁⟩ ⟨j, x⟩) (Classical.propDecidable _)
                  (ULift.up true) (ULift.up false))
              naturality := fun j j' m => ConcreteCategory.hom_ext _ _ fun x => by
                change (@ite _ (ColimRel F K ⟨j₁, x₁⟩ ⟨j', F.map (K.diagram.map m) x⟩)
                  (Classical.propDecidable _) (ULift.up true) (ULift.up false)) =
                  (@ite _ (ColimRel F K ⟨j₁, x₁⟩ ⟨j, x⟩)
                    (Classical.propDecidable _) (ULift.up true) (ULift.up false))
                have hstep : ColimRel F K ⟨j, x⟩ ⟨j', F.map (K.diagram.map m) x⟩ :=
                  Relation.EqvGen.rel _ _ ⟨m, rfl⟩
                have hiff : ColimRel F K ⟨j₁, x₁⟩ ⟨j', F.map (K.diagram.map m) x⟩ ↔
                    ColimRel F K ⟨j₁, x₁⟩ ⟨j, x⟩ :=
                  ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hstep),
                   fun h => Relation.EqvGen.trans _ _ _ h hstep⟩
                by_cases hr : ColimRel F K ⟨j₁, x₁⟩ ⟨j, x⟩
                · rw [if_pos (hiff.mpr hr), if_pos hr]
                · rw [if_neg (mt hiff.mp hr), if_neg hr] } }
      have h1 := hom_apply_eq (hc.fac s j₁) x₁
      have h2 := hom_apply_eq (hc.fac s j₂) x₂
      change hc.desc s (F.map (K.legs.app j₁) x₁) =
        (@ite _ (ColimRel F K ⟨j₁, x₁⟩ ⟨j₁, x₁⟩) (Classical.propDecidable _)
          (ULift.up true) (ULift.up false)) at h1
      change hc.desc s (F.map (K.legs.app j₂) x₂) =
        (@ite _ (ColimRel F K ⟨j₁, x₁⟩ ⟨j₂, x₂⟩) (Classical.propDecidable _)
          (ULift.up true) (ULift.up false)) at h2
      have hrefl : ColimRel F K ⟨j₁, x₁⟩ ⟨j₁, x₁⟩ := Relation.EqvGen.refl _
      rw [if_pos hrefl] at h1
      rw [if_neg hnr] at h2
      rw [hEq] at h1
      have hc' : ULift.up.{u} true = ULift.up.{u} false := h1.symm.trans h2
      exact Bool.noConfusion (congr_arg ULift.down hc')
  · rintro ⟨hsurj, hinj⟩
    refine ⟨{
      desc := fun s => TypeCat.ofHom (fun y =>
        let j := (hsurj y).choose
        let x := (hsurj y).choose_spec.choose
        s.ι.app j x)
      fac := fun s j => ConcreteCategory.hom_ext _ _ fun x => by
        change s.ι.app (hsurj (F.map (K.legs.app j) x)).choose
          (hsurj (F.map (K.legs.app j) x)).choose_spec.choose = s.ι.app j x
        have hrel := hinj _ j _ x (hsurj (F.map (K.legs.app j) x)).choose_spec.choose_spec
        exact cocone_eq_of_colimRel F K s hrel
      uniq := fun s m hm => ConcreteCategory.hom_ext _ _ fun y => by
        let j := (hsurj y).choose
        let x := (hsurj y).choose_spec.choose
        have hy : F.map (K.legs.app j) x = y := (hsurj y).choose_spec.choose_spec
        have hmj := hom_apply_eq (hm j) x
        change m (F.map (K.legs.app j) x) = s.ι.app j x at hmj
        change m y = s.ι.app j x
        rw [← hy]
        exact hmj
    }⟩

def P1 (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) (c : C) (y : F.obj c) : Prop :=
  ∃ K : Test.{u, v, w} C c, Selected Γ K ∧ ¬ InImage F K y

def P2 (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) (c a₁ a₂ : C)
    (l₁ : a₁ ⟶ c) (l₂ : a₂ ⟶ c) (x₁ : F.obj a₁) (x₂ : F.obj a₂) : Prop :=
  ∃ (K : Test.{u, v, w} C c) (j₁ j₂ : K.J)
    (e₁ : K.diagram.obj j₁ = a₁) (e₂ : K.diagram.obj j₂ = a₂),
    Selected Γ K ∧
    (eqToHom e₁ ≫ l₁ = K.legs.app j₁) ∧
    (eqToHom e₂ ≫ l₂ = K.legs.app j₂) ∧
    ¬ ColimRel F K ⟨j₁, F.map (eqToHom e₁.symm) x₁⟩ ⟨j₂, F.map (eqToHom e₂.symm) x₂⟩

lemma p1_mono (Γ : Family.{u, v, w} C) {F G : C ⥤ Type u} (f : F ⟶ G) {c : C} {y : F.obj c}
    (h : P1 Γ G c (f.app c y)) : P1 Γ F c y := by
  rcases h with ⟨K, hsel, hni⟩
  exact ⟨K, hsel, fun hi => hni (inImage_map f K hi)⟩

lemma p2_mono (Γ : Family.{u, v, w} C) {F G : C ⥤ Type u} (f : F ⟶ G)
    {c a₁ a₂ : C} {l₁ : a₁ ⟶ c} {l₂ : a₂ ⟶ c} {x₁ : F.obj a₁} {x₂ : F.obj a₂}
    (h : P2 Γ G c a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂)) :
    P2 Γ F c a₁ a₂ l₁ l₂ x₁ x₂ := by
  rcases h with ⟨K, j₁, j₂, e₁, e₂, hsel, hl₁, hl₂, hnr⟩
  refine ⟨K, j₁, j₂, e₁, e₂, hsel, hl₁, hl₂, fun hr => hnr ?_⟩
  have hr' := colimRel_map f K hr
  have hn₁ := hom_apply_eq (f.naturality (eqToHom e₁.symm)) x₁
  have hn₂ := hom_apply_eq (f.naturality (eqToHom e₂.symm)) x₂
  change f.app (K.diagram.obj j₁) (F.map (eqToHom e₁.symm) x₁) =
    G.map (eqToHom e₁.symm) (f.app a₁ x₁) at hn₁
  change f.app (K.diagram.obj j₂) (F.map (eqToHom e₂.symm) x₂) =
    G.map (eqToHom e₂.symm) (f.app a₂ x₂) at hn₂
  rw [← hn₁, ← hn₂]
  exact hr'

inductive TObj (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) (d : C) : Type u where
  | base (x : F.obj d)
  | w1 (c : C) (h : c ⟶ d) (y : F.obj c) (hp : P1 Γ F c y)
  | w2 (c : C) (h : c ⟶ d) (a₁ a₂ : C) (l₁ : a₁ ⟶ c) (l₂ : a₂ ⟶ c)
      (x₁ : F.obj a₁) (x₂ : F.obj a₂) (heq : F.map l₁ x₁ = F.map l₂ x₂)
      (hp : P2 Γ F c a₁ a₂ l₁ l₂ x₁ x₂)

def tObjMap (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) {d d' : C} (k : d ⟶ d') :
    TObj Γ F d → TObj Γ F d'
  | .base x => .base (F.map k x)
  | .w1 c h y hp => .w1 c (h ≫ k) y hp
  | .w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp => .w2 c (h ≫ k) a₁ a₂ l₁ l₂ x₁ x₂ heq hp

def tFunctorObj (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) : C ⥤ Type u where
  obj d := TObj Γ F d
  map k := TypeCat.ofHom (tObjMap Γ F k)
  map_id d := ConcreteCategory.hom_ext _ _ fun z => by
    cases z with
    | base x =>
      change TObj.base (F.map (𝟙 d) x) = TObj.base x
      rw [F.map_id]
      rfl
    | w1 c h y hp =>
      change TObj.w1 c (h ≫ 𝟙 d) y hp = TObj.w1 c h y hp
      simp
    | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
      change TObj.w2 c (h ≫ 𝟙 d) a₁ a₂ l₁ l₂ x₁ x₂ heq hp =
        TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp
      simp
  map_comp k₁ k₂ := ConcreteCategory.hom_ext _ _ fun z => by
    cases z with
    | base x =>
      change TObj.base (F.map (k₁ ≫ k₂) x) = TObj.base (F.map k₂ (F.map k₁ x))
      rw [F.map_comp]
      rfl
    | w1 c h y hp =>
      change TObj.w1 c (h ≫ k₁ ≫ k₂) y hp = TObj.w1 c ((h ≫ k₁) ≫ k₂) y hp
      simp
    | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
      change TObj.w2 c (h ≫ k₁ ≫ k₂) a₁ a₂ l₁ l₂ x₁ x₂ heq hp =
        TObj.w2 c ((h ≫ k₁) ≫ k₂) a₁ a₂ l₁ l₂ x₁ x₂ heq hp
      simp

lemma nat_map_eq {F G : C ⥤ Type u} (f : F ⟶ G) {a₁ a₂ c : C}
    {l₁ : a₁ ⟶ c} {l₂ : a₂ ⟶ c} {x₁ : F.obj a₁} {x₂ : F.obj a₂}
    (heq : F.map l₁ x₁ = F.map l₂ x₂) :
    G.map l₁ (f.app a₁ x₁) = G.map l₂ (f.app a₂ x₂) := by
  have h1 := hom_apply_eq (f.naturality l₁) x₁
  have h2 := hom_apply_eq (f.naturality l₂) x₂
  change f.app c (F.map l₁ x₁) = G.map l₁ (f.app a₁ x₁) at h1
  change f.app c (F.map l₂ x₂) = G.map l₂ (f.app a₂ x₂) at h2
  rw [← h1, ← h2, heq]

noncomputable def tMapApp (Γ : Family.{u, v, w} C) {F G : C ⥤ Type u} (f : F ⟶ G) (d : C) :
    TObj Γ F d → TObj Γ G d
  | .base x => .base (f.app d x)
  | .w1 c h y _ =>
    @dite _ (P1 Γ G c (f.app c y)) (Classical.propDecidable _)
      (fun hp' => .w1 c h (f.app c y) hp')
      (fun _ => .base (G.map h (f.app c y)))
  | .w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq _ =>
    @dite _ (P2 Γ G c a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂)) (Classical.propDecidable _)
      (fun hp' => .w2 c h a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂) (nat_map_eq f heq) hp')
      (fun _ => .base (G.map h (f.app c (F.map l₁ x₁))))

noncomputable def tFunctorMap (Γ : Family.{u, v, w} C) {F G : C ⥤ Type u} (f : F ⟶ G) :
    tFunctorObj Γ F ⟶ tFunctorObj Γ G where
  app d := TypeCat.ofHom (tMapApp Γ f d)
  naturality d d' k := ConcreteCategory.hom_ext _ _ fun z => by
    cases z with
    | base x =>
      have hn := hom_apply_eq (f.naturality k) x
      change f.app d' (F.map k x) = G.map k (f.app d x) at hn
      change TObj.base (f.app d' (F.map k x)) = TObj.base (G.map k (f.app d x))
      rw [hn]
    | w1 c h y hp =>
      change tMapApp Γ f d' (TObj.w1 c (h ≫ k) y hp) =
        tObjMap Γ G k (tMapApp Γ f d (TObj.w1 c h y hp))
      dsimp only [tMapApp]
      by_cases hG : P1 Γ G c (f.app c y)
      · rw [dif_pos hG, dif_pos hG]
        rfl
      · rw [dif_neg hG, dif_neg hG]
        change TObj.base (G.map (h ≫ k) (f.app c y)) = TObj.base (G.map k (G.map h (f.app c y)))
        rw [G.map_comp]
        rfl
    | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
      change tMapApp Γ f d' (TObj.w2 c (h ≫ k) a₁ a₂ l₁ l₂ x₁ x₂ heq hp) =
        tObjMap Γ G k (tMapApp Γ f d (TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp))
      dsimp only [tMapApp]
      by_cases hG : P2 Γ G c a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂)
      · rw [dif_pos hG, dif_pos hG]
        rfl
      · rw [dif_neg hG, dif_neg hG]
        change TObj.base (G.map (h ≫ k) (f.app c (F.map l₁ x₁))) =
          TObj.base (G.map k (G.map h (f.app c (F.map l₁ x₁))))
        rw [G.map_comp]
        rfl

noncomputable def T (Γ : Family.{u, v, w} C) : (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj F := tFunctorObj Γ F
  map f := tFunctorMap Γ f
  map_id F := by
    ext d z
    cases z with
    | base x => rfl
    | w1 c h y hp =>
      change tMapApp Γ (NatTrans.id F) d (TObj.w1 c h y hp) = TObj.w1 c h y hp
      dsimp only [tMapApp]
      have h1 : P1 Γ F c ((NatTrans.id F).app c y) := hp
      rw [dif_pos h1]
      rfl
    | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
      change tMapApp Γ (NatTrans.id F) d (TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp) =
        TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp
      dsimp only [tMapApp]
      have h2 : P2 Γ F c a₁ a₂ l₁ l₂ ((NatTrans.id F).app a₁ x₁) ((NatTrans.id F).app a₂ x₂) := hp
      rw [dif_pos h2]
      rfl
  map_comp {F G H} f g := by
    ext d z
    cases z with
    | base x => rfl
    | w1 c h y hp =>
      change tMapApp Γ (f ≫ g) d (TObj.w1 c h y hp) =
        tMapApp Γ g d (tMapApp Γ f d (TObj.w1 c h y hp))
      dsimp only [tMapApp]
      by_cases hH : P1 Γ H c ((f ≫ g).app c y)
      · have hH' : P1 Γ H c (g.app c (f.app c y)) := hH
        have hG : P1 Γ G c (f.app c y) := p1_mono Γ g hH'
        rw [dif_pos hH, dif_pos hG]
        dsimp only [tMapApp]
        rw [dif_pos hH']
        rfl
      · have hH' : ¬ P1 Γ H c (g.app c (f.app c y)) := hH
        rw [dif_neg hH]
        by_cases hG : P1 Γ G c (f.app c y)
        · rw [dif_pos hG]
          dsimp only [tMapApp]
          rw [dif_neg hH']
          rfl
        · rw [dif_neg hG]
          dsimp only [tMapApp]
          have hn := hom_apply_eq (g.naturality h) (f.app c y)
          change g.app d (G.map h (f.app c y)) = H.map h (g.app c (f.app c y)) at hn
          rw [hn]
          rfl
    | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
      change tMapApp Γ (f ≫ g) d (TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp) =
        tMapApp Γ g d (tMapApp Γ f d (TObj.w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp))
      dsimp only [tMapApp]
      by_cases hH : P2 Γ H c a₁ a₂ l₁ l₂ ((f ≫ g).app a₁ x₁) ((f ≫ g).app a₂ x₂)
      · have hH' : P2 Γ H c a₁ a₂ l₁ l₂ (g.app a₁ (f.app a₁ x₁)) (g.app a₂ (f.app a₂ x₂)) := hH
        have hG : P2 Γ G c a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂) := p2_mono Γ g hH'
        rw [dif_pos hH, dif_pos hG]
        dsimp only [tMapApp]
        rw [dif_pos hH']
        rfl
      · have hH' : ¬ P2 Γ H c a₁ a₂ l₁ l₂ (g.app a₁ (f.app a₁ x₁)) (g.app a₂ (f.app a₂ x₂)) := hH
        rw [dif_neg hH]
        by_cases hG : P2 Γ G c a₁ a₂ l₁ l₂ (f.app a₁ x₁) (f.app a₂ x₂)
        · rw [dif_pos hG]
          dsimp only [tMapApp]
          rw [dif_neg hH']
          have hnf := hom_apply_eq (f.naturality l₁) x₁
          change f.app c (F.map l₁ x₁) = G.map l₁ (f.app a₁ x₁) at hnf
          rw [← hnf]
          rfl
        · rw [dif_neg hG]
          dsimp only [tMapApp]
          have hng := hom_apply_eq (g.naturality h) (f.app c (F.map l₁ x₁))
          change g.app d (G.map h (f.app c (F.map l₁ x₁))) =
            H.map h (g.app c (f.app c (F.map l₁ x₁))) at hng
          rw [hng]
          rfl

noncomputable def eta (Γ : Family.{u, v, w} C) : 𝟭 (C ⥤ Type u) ⟶ T Γ where
  app F :=
    { app := fun d => TypeCat.ofHom TObj.base
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  naturality _ _ _ := by
    ext d z
    rfl

lemma isIso_eta_iff (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) :
    IsIso ((eta Γ).app F) ↔ PreservesFamily Γ F := by
  rw [NatTrans.isIso_iff_isIso_app]
  simp_rw [isIso_iff_bijective]
  constructor
  · intro hbij c K hsel
    rw [nonempty_isColimit_iff]
    constructor
    · intro y
      by_contra hni
      have hsurj := (hbij c).2 (TObj.w1 c (𝟙 c) y ⟨K, hsel, hni⟩)
      rcases hsurj with ⟨x, hx⟩
      change TObj.base x = TObj.w1 c (𝟙 c) y ⟨K, hsel, hni⟩ at hx
      cases hx
    · intro j₁ j₂ x₁ x₂ hEq
      by_contra hnr
      have hp2 : P2 Γ F c (K.diagram.obj j₁) (K.diagram.obj j₂)
          (K.legs.app j₁) (K.legs.app j₂) x₁ x₂ := by
        refine ⟨K, j₁, j₂, rfl, rfl, hsel, ?_, ?_, ?_⟩
        · simp
        · simp
        · simpa using hnr
      have hsurj := (hbij c).2 (TObj.w2 c (𝟙 c) (K.diagram.obj j₁) (K.diagram.obj j₂)
        (K.legs.app j₁) (K.legs.app j₂) x₁ x₂ hEq hp2)
      rcases hsurj with ⟨x, hx⟩
      change TObj.base x = TObj.w2 c (𝟙 c) (K.diagram.obj j₁) (K.diagram.obj j₂)
        (K.legs.app j₁) (K.legs.app j₂) x₁ x₂ hEq hp2 at hx
      cases hx
  · intro hpres d
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hEq
      exact TObj.base.inj hEq
    · intro z
      cases z with
      | base x => exact ⟨x, rfl⟩
      | w1 c h y hp =>
        rcases hp with ⟨K, hsel, hni⟩
        have hcol := (nonempty_isColimit_iff F K).mp (hpres c K hsel)
        exact (hni (hcol.1 y)).elim
      | w2 c h a₁ a₂ l₁ l₂ x₁ x₂ heq hp =>
        rcases hp with ⟨K, j₁, j₂, e₁, e₂, hsel, hl₁, hl₂, hnr⟩
        have hcol := (nonempty_isColimit_iff F K).mp (hpres c K hsel)
        have hEq' : F.map (K.legs.app j₁) (F.map (eqToHom e₁.symm) x₁) =
            F.map (K.legs.app j₂) (F.map (eqToHom e₂.symm) x₂) := by
          rw [← hl₁, ← hl₂]
          have h1 : F.map (eqToHom e₁ ≫ l₁) (F.map (eqToHom e₁.symm) x₁) = F.map l₁ x₁ := by
            rw [F.map_comp]
            change F.map l₁ (F.map (eqToHom e₁) (F.map (eqToHom e₁.symm) x₁)) = F.map l₁ x₁
            have hid : (F.map (eqToHom e₁.symm) ≫ F.map (eqToHom e₁)) x₁ = x₁ := by
              rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
              rfl
            exact congr_arg (F.map l₁) hid
          have h2 : F.map (eqToHom e₂ ≫ l₂) (F.map (eqToHom e₂.symm) x₂) = F.map l₂ x₂ := by
            rw [F.map_comp]
            change F.map l₂ (F.map (eqToHom e₂) (F.map (eqToHom e₂.symm) x₂)) = F.map l₂ x₂
            have hid : (F.map (eqToHom e₂.symm) ≫ F.map (eqToHom e₂)) x₂ = x₂ := by
              rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
              rfl
            exact congr_arg (F.map l₂) hid
          rw [h1, h2, heq]
        exact (hnr (hcol.2 j₁ j₂ _ _ hEq')).elim

end Construction

end OMA.P_mo_295021

theorem OMA.solution : type_of% @OMA.S_mo_295021.main := by
  intro C _ Γ
  exact ⟨OMA.P_mo_295021.T Γ, OMA.P_mo_295021.eta Γ, OMA.P_mo_295021.isIso_eta_iff Γ⟩
