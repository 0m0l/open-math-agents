import OMAStatements.S_mo_382387
import Mathlib.CategoryTheory.Category.ULift

open CategoryTheory Limits Opposite OMA.S_mo_382387
universe u v w
namespace OMAD

lemma isoDesc {C : Type v} [Category.{u} C] {J : Type u} [SmallCategory J]
    {F : J ⥤ C} [HasColimit F] {c : Cocone F} (h : IsColimit c) :
    IsIso (colimit.desc F c) := by
  let e := (colimit.isColimit F).coconePointUniqueUpToIso h
  have he : e.hom = colimit.desc F c := rfl
  rw [← he]
  infer_instance

lemma closed {ι : Type u} (D : ι → Cat.{u,u}) {C : Type v} [Category.{u} C]
    (i : ι) {F : (↥(D i))ᵒᵖ ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ a, IsDPresentable D (F.obj a)) : IsDPresentable D c.pt := by
  intro J hJ
  have := hJ i
  let L : (↥J ⥤ Type u) ⥤ Type u := colim
  have : PreservesLimitsOfShape (↥(D i))ᵒᵖᵒᵖ L :=
    preservesLimitsOfShape_of_equiv (opOpEquivalence (↥(D i))).symm L
  constructor
  intro B
  constructor
  intro b hb
  let W := (Functor.whiskeringLeft (↥J) C (Type u)).obj B
  let W' := (evaluation C (Type u)).obj b.pt
  let s := W.mapCone (coyoneda.mapCone c.op)
  let t := W'.mapCone (coyoneda.mapCone c.op)
  have hs : IsLimit s := isLimitOfPreserves W (isLimitOfPreserves coyoneda hc.op)
  have ht : IsLimit t := isLimitOfPreserves W' (isLimitOfPreserves coyoneda hc.op)
  let α : (F.op ⋙ coyoneda ⋙ W) ⋙ L ⟶ F.op ⋙ coyoneda ⋙ W' :=
    { app := fun a => colimit.desc _ ((coyoneda.obj (op (F.obj a.unop))).mapCocone b)
      naturality := by
        intro a a' f
        apply colimit.hom_ext
        intro j
        simp [W, W', L]
        ext x
        exact Category.assoc _ _ _ }
  have (a : (↥(D i))ᵒᵖᵒᵖ) : IsIso (α.app a) := by
    have := h a.unop J hJ
    exact isoDesc (isColimitOfPreserves (coyoneda.obj (op (F.obj a.unop))) hb)
  have : IsIso α := NatIso.isIso_of_isIso_app α
  let q := (Cone.postcompose α).obj (L.mapCone s)
  have hq : IsLimit q := (IsLimit.postcomposeHomEquiv (asIso α) _).symm (isLimitOfPreserves L hs)
  have he : (hq.conePointUniqueUpToIso ht).hom = colimit.desc _ ((coyoneda.obj (op c.pt)).mapCocone b) := by
    apply ht.hom_ext
    intro a
    rw [IsLimit.conePointUniqueUpToIso_hom_comp]
    apply colimit.hom_ext
    intro j
    simp [q, s, t, W, W', L, α]
    ext x
    exact Category.assoc _ _ _
  have : IsIso (colimit.desc _ ((coyoneda.obj (op c.pt)).mapCocone b)) := he ▸ inferInstanceAs (IsIso (hq.conePointUniqueUpToIso ht).hom)
  exact ⟨IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext (asIso (colimit.desc _ _)) (by simp))⟩

abbrev can {C : Type v} [Category.{u} C] {S : Type u} [SmallCategory S]
    (F : S ⥤ C) (A : C) : Cocone (CostructuredArrow.proj F A ⋙ F) where
  pt := A
  ι := { app := fun a => a.hom
         naturality := fun x y f => by
           change F.map f.left ≫ y.hom = x.hom ≫ 𝟙 A
           rw [Category.comp_id]
           exact CostructuredArrow.w f }

noncomputable def canHom {C : Type v} [Category.{u} C] {S : Type u} [SmallCategory S]
    (F : S ⥤ C) [F.Full] (A : C) (s : S) :
    IsColimit ((coyoneda.obj (op (F.obj s))).mapCocone (can F A)) where
  desc c := TypeCat.ofHom fun f => c.ι.app (CostructuredArrow.mk f) (𝟙 (F.obj s))
  fac c j := by
    ext x
    change F.obj s ⟶ F.obj j.left at x
    let p : s ⟶ j.left := F.preimage x
    have hx : F.map p = x := F.map_preimage x
    let m : CostructuredArrow.mk (x ≫ j.hom) ⟶ j := CostructuredArrow.homMk p (by
      change F.map p ≫ j.hom = x ≫ j.hom
      rw [hx])
    have h := ConcreteCategory.congr_hom (c.w m) (𝟙 (F.obj s))
    change c.ι.app j (𝟙 (F.obj s) ≫ F.map p) = c.ι.app (CostructuredArrow.mk (x ≫ j.hom)) (𝟙 (F.obj s)) at h
    have hx' : 𝟙 (F.obj s) ≫ F.map p = x := (Category.id_comp _).trans hx
    exact h.symm.trans (congrArg (fun k : F.obj s ⟶ F.obj j.left => c.ι.app j k) hx')
  uniq c f hf := by
    ext x
    change F.obj s ⟶ A at x
    have h := ConcreteCategory.congr_hom (hf (CostructuredArrow.mk x)) (𝟙 (F.obj s))
    change f (𝟙 (F.obj s) ≫ x) = c.ι.app (CostructuredArrow.mk x) (𝟙 (F.obj s)) at h
    exact (congrArg (fun k : F.obj s ⟶ A => f k) (Category.id_comp x).symm).trans h

lemma canFiltered {ι : Type u} (D : ι → Cat.{u,u}) (hd : IsSoundDoctrine D)
    {C : Type v} [Category.{u} C] {S : Type u} [SmallCategory S]
    (F : S ⥤ C) (A : C) (h : ∀ i, HasColimitsOfShape (↥(D i))ᵒᵖ (CostructuredArrow F A)) :
    IsDFiltered D (Cat.of (CostructuredArrow F A)) := by
  apply (hd _).2
  intro i B
  let B' : (↥(D i))ᵒᵖ ⥤ CostructuredArrow F A := B
  have : HasColimit B' := (h i).has_colimit B'
  exact isConnected_of_isInitial _ ((colimit.cocone B').isColimitEquivIsInitial (colimit.isColimit B'))

lemma canIso {ι : Type u} (D : ι → Cat.{u,u})
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u,u} C] {S : Type u} [SmallCategory S]
    (F : S ⥤ C) [F.Full] (A : C) (h : IsDFiltered D (Cat.of (CostructuredArrow F A)))
    (hF : ∀ s, IsDPresentable D (F.obj s)) (hdet : (ObjectProperty.ofObj F.obj).IsDetecting) :
    IsIso (colimit.desc _ (can F A)) := by
  apply hdet
  rintro _ ⟨s⟩ f
  let H := coyoneda.obj (op (F.obj s))
  have : PreservesColimitsOfShape (CostructuredArrow F A) H := hF s _ h
  let c := can F A
  let t := colimit.isColimit (CostructuredArrow.proj F A ⋙ F)
  let e := (isColimitOfPreserves H t).coconePointUniqueUpToIso (canHom F A s)
  have he : e.hom = H.map (colimit.desc _ c) := by
    apply (isColimitOfPreserves H t).hom_ext
    intro j
    dsimp only [e]
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    change H.map (c.ι.app j) = H.map (colimit.ι _ j) ≫ H.map (colimit.desc _ c)
    rw [← H.map_comp, colimit.ι_desc]
  have hb := (isIso_iff_bijective e.hom).1 inferInstance
  rw [he] at hb
  obtain ⟨l, hl⟩ := hb.2 f
  exact ⟨l, hl, fun g hg => hb.1 (hg.trans hl.symm)⟩

noncomputable def canColimit {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
    {S : Type u} [SmallCategory S] (F : S ⥤ C) (A : C)
    (h : IsIso (colimit.desc _ (can F A))) : IsColimit (can F A) := by
  exact IsColimit.ofIsoColimit (colimit.isColimit _)
    (Cocone.ext (asIso (colimit.desc _ (can F A))) (fun j => colimit.ι_desc (can F A) j))

lemma good {ι : Type u} (D : ι → Cat.{u,u}) (hd : IsSoundDoctrine D)
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
    {S : Type u} (G : S → C) (hG : ∀ s, IsDPresentable D (G s)) (hdet : (ObjectProperty.ofObj G).IsDetecting) :
    IsLocallyDPresentable D C := by
  let K (i : ι) := (↥(D i))ᵒᵖ
  let P := (ObjectProperty.ofObj G).colimitsClosure K
  let e := equivSmallModel.{u} P.FullSubcategory
  let F := e.inverse ⋙ P.ι
  have hP : P ≤ IsDPresentable D := by
    intro A hA
    induction hA with
    | of_mem A hA => obtain ⟨s⟩ := hA; exact hG s
    | of_isoClosure a _ ih =>
      intro J hJ
      have := ih J hJ
      exact preservesColimitsOfShape_of_natIso (coyoneda.mapIso a.op).symm
    | @of_colimitPresentation A i p _ ih => exact closed D i p.isColimit ih
  have hF (t : SmallModel.{u} P.FullSubcategory) : IsDPresentable D (F.obj t) := hP _ (e.inverse.obj t).property
  have hdetF : (ObjectProperty.ofObj F.obj).IsDetecting := by
    intro X Y f hf
    apply hdet
    rintro _ ⟨s⟩ g
    let x : P.FullSubcategory := ⟨G s, (ObjectProperty.ofObj G).le_colimitsClosure K _ (ObjectProperty.ofObj_apply G s)⟩
    let a : G s ≅ F.obj (e.functor.obj x) := P.ι.mapIso (e.unitIso.app x)
    obtain ⟨l, hl, hu⟩ := hf _ (ObjectProperty.ofObj_apply F.obj (e.functor.obj x)) (a.inv ≫ g)
    refine ⟨a.hom ≫ l, by simp [Category.assoc, hl], ?_⟩
    intro k hk
    change k ≫ f = g at hk
    have hkl := hu (a.inv ≫ k) (by simp [Category.assoc, hk])
    rw [← hkl, Iso.hom_inv_id_assoc]
  refine ⟨inferInstance, _, F.obj, hF, fun A => ?_⟩
  have h := canFiltered D hd F A (fun i => by
    have : HasColimitsOfShape (K i) P.FullSubcategory := by infer_instance
    have : HasColimitsOfShape (K i) (SmallModel.{u} P.FullSubcategory) := Adjunction.hasColimitsOfShape_of_equivalence e.inverse
    change HasColimitsOfShape (K i) (CostructuredArrow F A)
    infer_instance)
  have hc := canColimit F A (canIso D F A h hF hdetF)
  exact ⟨Cat.of (CostructuredArrow F A), ⟨_, (can F A).ι, hc⟩, h, fun j => ⟨j.left, rfl⟩⟩

lemma detectOfLocal {ι : Type u} (D : ι → Cat.{u,u}) {C : Type v} [Category.{u} C]
    {S : Type u} (G : S → C)
    (h : ∀ A : C, ∃ (J : Cat.{u,u}) (P : ColimitPresentation (↥J) A),
          IsDFiltered D J ∧ ∀ j : ↥J, P.diag.obj j ∈ Set.range G) : (ObjectProperty.ofObj G).IsDetecting := by
  classical
  intro X Y f hf
  have lift (B : C) (g : B ⟶ Y) : ∃! t : B ⟶ X, t ≫ f = g := by
    obtain ⟨J, P, -, hP⟩ := h B
    have H (j : ↥J) := hf _ (by
      obtain ⟨s, hs⟩ := hP j
      exact hs ▸ ObjectProperty.ofObj_apply G s) (P.ι.app j ≫ g)
    choose t ht hu using H
    let c : Cocone P.diag := ⟨X, ⟨t, fun j k a => by
      change P.diag.map a ≫ t k = t j ≫ 𝟙 X
      rw [Category.comp_id]
      apply hu j
      rw [Category.assoc, ht k, P.w_assoc]⟩⟩
    refine ⟨P.isColimit.desc c, ?_, ?_⟩
    · apply P.isColimit.hom_ext
      intro j
      rw [IsColimit.fac_assoc, ht j]
    · intro t' ht'
      apply P.isColimit.hom_ext
      intro j
      rw [IsColimit.fac]
      apply hu j
      simp [Category.assoc, ht']
  rw [isIso_iff_yoneda_map_bijective]
  intro B
  refine ⟨?_, fun g => let ⟨t, ht, _⟩ := lift B g; ⟨t, ht⟩⟩
  intro a b hab
  obtain ⟨t, _, hu⟩ := lift B (a ≫ f)
  exact (hu a rfl).trans (hu b hab.symm).symm

lemma detectAdj {C : Type v} [Category.{u} C] {E : Type w} [Category.{u} E]
    {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    {S : Type u} (G : S → C) (h : (ObjectProperty.ofObj G).IsDetecting) :
    (ObjectProperty.ofObj (L.obj ∘ G)).IsDetecting := by
  intro X Y f hf
  have : IsIso (R.map f) := by
    apply h
    rintro _ ⟨s⟩ g
    obtain ⟨l, hl, hu⟩ := hf _ (ObjectProperty.ofObj_apply (L.obj ∘ G) s) ((adj.homEquiv _ _).symm g)
    refine ⟨adj.homEquiv _ _ l, ?_, ?_⟩
    · change adj.homEquiv (G s) X l ≫ R.map f = g
      rw [← adj.homEquiv_naturality_right, hl, Equiv.apply_symm_apply]
    · intro k hk
      apply (adj.homEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply]
      apply hu
      change (adj.homEquiv (G s) X).symm k ≫ f = (adj.homEquiv (G s) Y).symm g
      apply (adj.homEquiv (G s) Y).injective
      rwa [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact isIso_of_reflects_iso f R

lemma transfer {ι : Type u} (D : ι → Cat.{u,u}) {C : Type v} [Category.{u} C]
    {E : Type w} [Category.{u} E] {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R)
    (hR : ∀ J : Cat.{u,u}, IsDFiltered D J → PreservesColimitsOfShape (↥J) R)
    {s : C} (hs : IsDPresentable D s) : IsDPresentable D (L.obj s) := by
  intro J hJ
  have := hR J hJ
  have := hs J hJ
  let e : coyoneda.obj (op (L.obj s)) ≅ R ⋙ coyoneda.obj (op s) := adj.compCoyonedaIso.app (op s)
  exact preservesColimitsOfShape_of_natIso e.symm

lemma sufficient {ι : Type u} (D : ι → Cat.{u,u}) (hd : IsSoundDoctrine D)
    {C : Type v} [Category.{u} C] (hc : IsLocallyDPresentable D C) (X : C)
    (h : ∀ J : Cat.{u,u}, IsDFiltered D J → IsConnected (↥J)) : IsLocallyDPresentable D (Under X) := by
  obtain ⟨hC, S, G, hG, hp⟩ := hc
  let a := Under.costarAdjForget X
  exact good D hd ((Under.costar X).obj ∘ G) (fun s => transfer D a (fun J hJ => by
    have := h J hJ
    infer_instance) (hG s)) (detectAdj a G (detectOfLocal D G hp))

lemma connect {C : Type v} [Category.{u} C] (Z : C) (ht : IsTerminal Z) (hi : IsInitial Z)
    {J : Type u} [SmallCategory J]
    (A : C) [PreservesColimitsOfShape J (coyoneda.obj (op A))] : IsConnected J := by
  apply (Types.isConnected_iff_isColimit_pUnitCocone J).2
  have hc : IsColimit (Cocone.mk Z (𝟙 ((Functor.const J).obj Z))) :=
    { desc := fun c => hi.to c.pt
      fac := fun c j => hi.hom_ext _ _
      uniq := fun c f _ => hi.hom_ext _ _ }
  have h := isColimitOfPreserves (coyoneda.obj (op A)) hc
  letI : Unique (A ⟶ Z) := ⟨⟨ht.from A⟩, fun _ => ht.hom_ext _ _⟩
  let e : (A ⟶ Z) ≅ PUnit.{u+1} := (Equiv.equivPUnit _).toIso
  let n : ((Functor.const J).obj Z ⋙ coyoneda.obj (op A)) ≅ Types.constPUnitFunctor J :=
    NatIso.ofComponents (fun _ => e) (by simp [Types.constPUnitFunctor])
  refine ⟨IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv n.symm _).symm h) ?_⟩
  exact Cocone.ext e (fun j => by ext x; exact Subsingleton.elim (α := PUnit.{u+1}) _ _)

lemma detectUnit : (ObjectProperty.ofObj (fun _ : PUnit.{u+1} => (PUnit.{u+1} : Type u))).IsDetecting := by
  intro X Y f hf
  apply (isIso_iff_bijective f).2
  have lift (y : Y) := hf _ (ObjectProperty.ofObj_apply _ PUnit.unit) (homOfElement y)
  constructor
  · intro x x' e
    obtain ⟨g, _, hg⟩ := lift (f x)
    have eq (z : X) (hz : f z = f x) : homOfElement z = g := hg _ (by ext t; exact hz)
    exact (homOfElement_eq_iff x x').1 ((eq x rfl).trans (eq x' e.symm).symm)
  · intro y
    obtain ⟨g, hg, _⟩ := lift y
    exact ⟨g PUnit.unit, ConcreteCategory.congr_hom hg PUnit.unit⟩

lemma necessary {ι : Type u} (D : ι → Cat.{u,u}) (hd : IsSoundDoctrine D)
    (h : ∀ (C : Type (max (u + 1) w)) [Category.{u} C], IsLocallyDPresentable D C →
      ∀ X : C, IsLocallyDPresentable D (Under X)) (J : Cat.{u,u}) (hJ : IsDFiltered D J) : IsConnected (↥J) := by
  classical
  letI : Category.{u} (ULift.{w} (Type u)) := uliftCategory (Type u)
  let e : Type u ≌ ULift.{w} (Type u) := ULift.equivalence
  have : HasColimitsOfSize.{u,u} (ULift.{w} (Type u)) := Adjunction.has_colimits_of_equivalence e.inverse
  let G (_ : PUnit.{u+1}) := (PUnit.{u+1} : Type u)
  have hG (s : PUnit.{u+1}) : IsDPresentable D (G s) := by
    intro K _
    exact preservesColimitsOfShape_of_natIso Coyoneda.punitIso.symm
  have hE := good D hd (e.functor.obj ∘ G)
    (fun s => transfer D e.toAdjunction (fun _ _ => inferInstance) (hG s))
    (detectAdj e.toAdjunction G detectUnit)
  let T := e.functor.obj (PUnit.{u+1} : Type u)
  let f : T ⟶ e.functor.obj (ULift.{u} Bool) := e.functor.map (homOfElement (⟨false⟩ : ULift.{u} Bool))
  let B := Under.mk f
  let g : B ⟶ B := Under.homMk (e.functor.map (TypeCat.ofHom (fun _ : ULift.{u} Bool => (⟨false⟩ : ULift.{u} Bool)))) rfl
  obtain ⟨_, S, H, hh, hp⟩ := h (ULift.{w} (Type u)) hE T
  have hne : Nonempty S := by
    by_contra hn
    have he : (𝟙 B) = g := by
      obtain ⟨K, P, -, hj⟩ := hp B
      apply P.isColimit.hom_ext
      intro j
      obtain ⟨s, _⟩ := hj j
      exact (hn ⟨s⟩).elim
    have he' : (𝟙 (ULift.{u} Bool : Type u)) = TypeCat.ofHom (fun _ => (⟨false⟩ : ULift.{u} Bool)) := by
      apply e.functor.map_injective
      exact (e.functor.map_id _).trans (congrArg (fun a : B ⟶ B => (Under.forget T).map a) he)
    have neq := ConcreteCategory.congr_hom he' (⟨true⟩ : ULift.{u} Bool)
    cases neq
  obtain ⟨s⟩ := hne
  let Z := Under.mk (𝟙 T)
  let t : IsTerminal T := IsTerminal.ofUniqueHom
    (fun Y => e.inverse.preimage (TypeCat.ofHom (fun _ : e.inverse.obj Y => PUnit.unit)))
    (fun Y m => e.inverse.map_injective (by ext z; exact Subsingleton.elim (α := PUnit.{u+1}) _ _))
  have ht : IsTerminal Z := by
    apply IsTerminal.ofUniqueHom (fun Y => Under.homMk (t.from Y.right) (t.hom_ext _ _))
    intro Y m
    apply (Under.forget T).map_injective
    exact t.hom_ext _ _
  have : PreservesColimitsOfShape (↥J) (coyoneda.obj (op (H s))) := hh s J hJ
  exact connect Z ht Under.mkIdInitial (H s)

end OMAD

theorem OMA.solution : type_of% @OMA.S_mo_382387.main := by
  intro ι D hd
  exact ⟨OMAD.necessary D hd, fun h C _ hc X => OMAD.sufficient D hd hc X h⟩
