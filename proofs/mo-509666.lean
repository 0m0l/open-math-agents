import OMAStatements.S_mo_509666

open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
namespace Coord
abbrev c := ComplexShape.up ℤ
section
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] {A : Type u}
def Fac (K : Cardinal.{u}) (G : A → C) {I : Type u} (X : I → C) (U : C) (t : ∀ i, X i ⟶ U) :=
  ∀ a (f : G a ⟶ U), ∃ (J : Set I) (s : J → A) (p : ∀ j : J, G (s j) ⟶ X j.1) (Y : C) (v : ∀ j : J, G (s j) ⟶ Y) (hv : IsColimit (Cofan.mk Y v)) (g : G a ⟶ Y), Cardinal.mk J < K ∧ f = g ≫ Cofan.IsColimit.desc hv (fun j => p j ≫ t j.1)
lemma fac_transfer {K : Cardinal.{u}} {G : A → C} {I : Type u} {X : I → C} {U V : C} {t : ∀ i, X i ⟶ U} {v : ∀ i, X i ⟶ V} (ht : IsColimit (Cofan.mk U t)) (hv : IsColimit (Cofan.mk V v)) (H : Fac K G X U t) : Fac K G X V v := by
  let e := ht.coconePointUniqueUpToIso hv
  have he i : t i ≫ e.hom = v i := ht.comp_coconePointUniqueUpToIso_hom hv ⟨i⟩
  intro a f
  obtain ⟨J,s,p,Y,v₀,h₀,g,hs,h⟩ := H a (f ≫ e.inv)
  refine ⟨J,s,p,Y,v₀,h₀,g,hs,?_⟩
  apply (Iso.comp_inv_eq _).mp at h
  rw [h, Category.assoc]; congr 1
  apply Cofan.IsColimit.hom_ext h₀
  intro j; rw [Cofan.IsColimit.fac]
  simpa [Category.assoc, he] using congrArg (· ≫ e.hom) (Cofan.IsColimit.fac h₀ (fun j => p j ≫ t j.1) j)
lemma fac_map (F : C ⥤ D) [F.Full] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F] {K : Cardinal.{u}} {G : A → C} {I : Type u} {X : I → C} {U : C} {t : ∀ i, X i ⟶ U} (H : Fac K G X U t) : Fac K (F.obj ∘ G) (F.obj ∘ X) (F.obj U) (fun i => F.map (t i)) := by
  intro a f
  obtain ⟨f,rfl⟩ := F.map_surjective f
  obtain ⟨J,s,p,Y,v,hv,g,hJ,rfl⟩ := H a f
  let Fhv := isColimitCofanMkObjOfIsColimit F (fun j => G (s j)) v hv
  refine ⟨J,s, fun j => F.map (p j), F.obj Y,fun j => F.map (v j),Fhv,F.map g,hJ,?_⟩
  rw [F.map_comp]; congr 1
  apply Cofan.IsColimit.hom_ext Fhv
  intro j; rw [Cofan.IsColimit.fac]
  exact (F.map_comp _ _).symm.trans ((congrArg F.map (Cofan.IsColimit.fac hv (fun j => p j ≫ t j.1) j)).trans (F.map_comp _ _))
lemma fac_of_full (F : C ⥤ D) [F.Full] [F.Faithful] [HasCoproducts.{u} C] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F] {K : Cardinal.{u}} {G : A → C} {I : Type u} {X : I → C} {U : C} {t : ∀ i, X i ⟶ U} (H : Fac K (F.obj ∘ G) (F.obj ∘ X) (F.obj U) (fun i => F.map (t i))) : Fac K G X U t := by
  intro a f
  obtain ⟨J,s,p,Y,v,hv,g,hJ,h⟩ := H a (F.map f)
  choose p' hp using fun j => F.map_surjective (p j)
  let L := fun j => G (s j)
  let hV := isColimitCofanMkObjOfIsColimit F L (Sigma.ι L) (coproductIsCoproduct L)
  let e := hv.coconePointUniqueUpToIso hV
  obtain ⟨g',hg⟩ := F.map_surjective (g ≫ e.hom)
  refine ⟨J,s,p',∐ L,Sigma.ι L,coproductIsCoproduct L,g',hJ,F.map_injective ?_⟩
  rw [h, F.map_comp, hg, Category.assoc]; congr 1
  apply Cofan.IsColimit.hom_ext hv
  intro j
  have he : (Cofan.mk Y v).inj j ≫ e.hom = F.map (Sigma.ι L j) := hv.comp_coconePointUniqueUpToIso_hom hV ⟨j⟩
  rw [Cofan.IsColimit.fac, ← Category.assoc, he]
  exact ((F.map_comp _ _).symm.trans ((congrArg F.map (Cofan.IsColimit.fac (coproductIsCoproduct L) (fun j => p' j ≫ t j.1) j)).trans (by rw [F.map_comp, hp]))).symm
variable [Preadditive C]
lemma assemble [HasShift C ℤ] [HasCoproducts.{u} C] (K : Cardinal.{u}) (G : A → C) (shift : ∀ a (n : ℤ), ∃ b, Nonempty ((shiftFunctor C n).obj (G a) ≅ G b)) (detect : ∀ X : C, (∀ a (f : G a ⟶ X), f = 0) → IsZero X) (h : ∀ (I : Type u) (X : I → C), Fac K G X (∐ X) (Sigma.ι X)) : OMA.S_mo_509666.WellGenerated C K := by
  classical
  refine ⟨A,G,shift,detect,?_,?_⟩
  · intro a I X f
    obtain ⟨J,s,p,Y,v,hv,g,hJ,rfl⟩ := h I X a f
    refine ⟨J,g ≫ Cofan.IsColimit.desc hv (fun j => p j ≫ Sigma.ι (fun j : J => X j.val) j),hJ,?_⟩
    rw [Category.assoc]; congr 1
    apply Cofan.IsColimit.hom_ext hv
    intro j; rw [← Category.assoc, Cofan.IsColimit.fac, Cofan.IsColimit.fac, Category.assoc, Sigma.ι_desc]
  · intro a I X f
    obtain ⟨J,s,p,Y,v,hv,g,hJ,rfl⟩ := h I X a f
    let q (i : I) := if hi : i ∈ J then s ⟨i,hi⟩ else a
    let r (i : I) : G (q i) ⟶ X i := if hi : i ∈ J then eqToHom (by simp [q,hi]) ≫ p ⟨i,hi⟩ else 0
    let inc (j : J) : G (s j) ⟶ ∐ (fun i => G (q i)) := eqToHom (by simp [q,j.property]) ≫ Sigma.ι _ j.1
    refine ⟨q,r,g ≫ Cofan.IsColimit.desc hv inc,?_⟩
    rw [Category.assoc]; congr 1
    apply Cofan.IsColimit.hom_ext hv
    intro j; rw [← Category.assoc, Cofan.IsColimit.fac, Cofan.IsColimit.fac]
    simp [inc, r, j.property, Category.assoc]
def Wide (I : Type u) (T : C) := ∃ U : C, ∃ t : I → (T ⟶ U), Nonempty (IsColimit (Cofan.mk U t)) ∧ ∃ (d : T ⟶ U) (p : I → (U ⟶ T)), (∀ i j, i ≠ j → t i ≫ p j = 0) ∧ ∀ j, d ≫ p j = 𝟙 T
lemma wide_map [Preadditive D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {I : Type u} [PreservesColimitsOfShape (Discrete I) F] {T : C} (h : Wide I T) : Wide I (F.obj T) := by
  obtain ⟨U,t,⟨ht⟩,d,p,hp,hd⟩ := h
  exact ⟨F.obj U,fun i => F.map (t i),⟨isColimitCofanMkObjOfIsColimit F _ t ht⟩,F.map d,fun i => F.map (p i),fun i j ne => by rw [← F.map_comp, hp i j ne, F.map_zero],fun j => by rw [← F.map_comp,hd,F.map_id]⟩
lemma wide_lift [Preadditive D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] {I : Type u} [HasCoproducts.{u} C] [PreservesColimitsOfShape (Discrete I) F] {T : C} (h : Wide I (F.obj T)) : Wide I T := by
  obtain ⟨U,t,⟨ht⟩,d,p,hp,hd⟩ := h
  let L := fun _ : I => T
  let u := Sigma.ι L
  let hu := isColimitCofanMkObjOfIsColimit F L u (coproductIsCoproduct L)
  let e := hu.coconePointUniqueUpToIso ht
  have he i : F.map (u i) ≫ e.hom = t i := hu.comp_coconePointUniqueUpToIso_hom ht ⟨i⟩
  refine ⟨∐ L,u,⟨coproductIsCoproduct L⟩,F.preimage (d ≫ e.inv),fun j => F.preimage (e.hom ≫ p j),?_,?_⟩
  · intro i j hij; apply F.map_injective; rw [F.map_comp, F.map_zero,F.map_preimage, ← Category.assoc,he,hp i j hij]
  · intro j; apply F.map_injective; simp [hd]
lemma wide_obstruct [HasShift C ℤ] [HasCoproducts.{u} C] {T : C} (nt : ¬IsZero T) (I : Type u) (K : Cardinal.{u}) (hK : K ≤ Cardinal.mk I) (h : Wide I T) : ¬ OMA.S_mo_509666.WellGenerated C K := by
  obtain ⟨U,t,⟨ht⟩,d,p,hp,hd⟩ := h
  rintro ⟨A,G,_,detect,small,_⟩
  apply nt (detect T _)
  intro a f
  let e := ht.coconePointUniqueUpToIso (coproductIsCoproduct (fun _ : I => T))
  have he i : Sigma.ι (fun _ : I => T) i ≫ e.inv = t i := (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom ht ⟨i⟩
  obtain ⟨J,g,hJ,eq⟩ := small a I (fun _ => T) (f ≫ d ≫ e.hom)
  have hn : ¬ ∀ i, i ∈ J := by
    intro hh
    let emb : I ↪ J := ⟨fun i => ⟨i,hh i⟩, fun _ _ e => congrArg Subtype.val e⟩
    exact hJ.not_ge (hK.trans (Cardinal.mk_le_of_injective emb.injective))
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hn
  let q := e.inv ≫ p j
  have hz : Sigma.desc (fun i : J => Sigma.ι (fun _ : I => T) i.val) ≫ q = 0 := by
    apply Sigma.hom_ext
    intro i
    have hi : i.val ≠ j := fun e => hj (e ▸ i.property)
    simp [q, reassoc_of% (he i.val), hp _ _ hi]
  calc
    f = (f ≫ d ≫ e.hom) ≫ q := by simp [q,hd]
    _ = 0 := by rw [eq, Category.assoc,hz,comp_zero]
instance orthClosed (P : ObjectProperty C) (I : Type u) : P.leftOrthogonal.IsClosedUnderColimitsOfShape (Discrete I) where
  colimitsOfShape_le := by
    rintro Y ⟨q⟩ Z f hZ
    apply q.isColimit.hom_ext
    intro j; simpa using q.prop_diag_obj j (q.ι.app j ≫ f) hZ
lemma packaging [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [HasCoproducts.{u} C] (K : Cardinal.{u}) (G : A → C) (shift : ∀ a (n : ℤ), ∃ b, Nonempty ((shiftFunctor C n).obj (G a) ≅ G b)) (upper : ∀ {I : Type u} (X : I → C) (U : C) (t : ∀ i, X i ⟶ U), IsColimit (Cofan.mk U t) → Fac K G X U t) (a₀ : A) (nz : ¬IsZero (G a₀)) (wide : ∀ k : Cardinal.{u}, k < K → Wide k.out (G a₀)) : OMA.S_mo_509666.HasExactGenerationRank K := by
  let P : ObjectProperty C := fun X => ∃ a, Nonempty (X ≅ G a)
  letI : P.IsStableUnderShift ℤ := ⟨fun n => ⟨by
    rintro X ⟨a,⟨e⟩⟩
    obtain ⟨b,⟨q⟩⟩ := shift a n
    exact ⟨b,⟨(shiftFunctor C n |>.mapIso e).trans q⟩⟩⟩⟩
  let R := P.rightOrthogonal.leftOrthogonal
  let D := R.FullSubcategory
  let F := R.ι
  let H (a : A) : D := ⟨G a,fun _ f hh => hh f ⟨a,⟨Iso.refl _⟩⟩⟩
  letI : HasCoproducts.{u} D := fun _ => inferInstanceAs (HasColimitsOfShape _ R.FullSubcategory)
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,assemble K H ?_ ?_ ?_,?_⟩
  · intro a n
    obtain ⟨b,⟨e⟩⟩ := shift a n
    exact ⟨b,⟨F.preimageIso (((F.commShiftIso n).app (H a)).trans e)⟩⟩
  · intro X hx
    have hperp : P.rightOrthogonal X.obj := by
      rintro Y f ⟨a,⟨e⟩⟩
      have h0 := congrArg F.map (hx a (F.preimage (e.inv ≫ f)))
      rw [← cancel_epi e.inv,comp_zero]
      exact (F.map_preimage _).symm.trans (h0.trans (F.map_zero _ _))
    apply (IsZero.iff_id_eq_zero _).mpr
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact X.property (𝟙 X.obj) hperp
  · intro I X
    apply fac_of_full F
    exact upper _ _ _ (isColimitCofanMkObjOfIsColimit F X (Sigma.ι X) (coproductIsCoproduct X))
  · intro k _ hk
    have nt : ¬IsZero (H a₀) := fun hz => nz (F.map_isZero hz)
    exact wide_obstruct nt k.out k (by simp) (wide_lift F (wide k hk))
end
section
variable {B : Type (u+1)} [Category.{u} B] [Preadditive B]
variable {I : Type u} {X : I → CochainComplex B ℤ} {S Y : CochainComplex B ℤ} (t : ∀ i, X i ⟶ S)
lemma glue (hc : ∀ n : ℤ, IsColimit (Cofan.mk (S.X n) (fun i => (t i).f n))) {f g : S ⟶ Y} (e : ∀ i, Homotopy (t i ≫ f) (t i ≫ g)) : Nonempty (Homotopy f g) := by
  let h (n m : ℤ) := Cofan.IsColimit.desc (hc n) (fun i => (e i).hom n m)
  have eq (n m : ℤ) (i : I) : (t i).f n ≫ h n m = (e i).hom n m := Cofan.IsColimit.fac (hc n) (fun i => (e i).hom n m) i
  refine ⟨⟨h, ?_, ?_⟩⟩
  · intro n m ne; apply Cofan.IsColimit.hom_ext (hc n); intro i; simpa using (eq n m i).trans ((e i).zero n m ne)
  · intro n; apply Cofan.IsColimit.hom_ext (hc n); intro i
    change (t i).f n ≫ f.f n = (t i).f n ≫ (_ + _ + _)
    simp only [Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left, eq]
    exact (e i).comm n
variable [HasCoproducts.{u} B]
lemma hcofan (hC : IsColimit (Cofan.mk S t)) : Nonempty (IsColimit (Cofan.mk ((HomotopyCategory.quotient B c).obj S) (fun i => (HomotopyCategory.quotient B c).map (t i)))) := by
  let Q := HomotopyCategory.quotient B c
  have hc (n : ℤ) := isColimitCofanMkObjOfIsColimit (eval B c n) X t hC
  have hfac {Y : CochainComplex B ℤ} (s : ∀ i, X i ⟶ Y) (i : I) : t i ≫ Cofan.IsColimit.desc hC s = s i := Cofan.IsColimit.fac hC s i
  refine ⟨Cofan.IsColimit.mk _ (fun s => Q.map (Cofan.IsColimit.desc hC (fun i => (s.inj i).out))) ?_ ?_⟩
  · intro s i; exact ((Q.map_comp _ _).symm.trans (congrArg Q.map (hfac _ i))).trans (HomotopyCategory.quotient_map_out _)
  · intro s m hm
    refine (HomotopyCategory.quotient_map_out m).symm.trans (HomotopyCategory.eq_of_homotopy _ _ (glue t hc ?_).some)
    intro i; apply HomotopyCategory.homotopyOfEq
    exact (Q.map_comp _ _).trans ((congrArg (Q.map (t i) ≫ ·) (HomotopyCategory.quotient_map_out m)).trans ((hm i).trans (((congrArg Q.map (hfac _ i)).trans (HomotopyCategory.quotient_map_out _)).symm)))
instance hcops : HasCoproducts.{u} (HomotopyCategory B c) := by
  let Q := HomotopyCategory.quotient B c
  apply hasCoproducts_of_colimit_cofans (fun {I} X => Cofan.mk (Q.obj (∐ (fun i => (X i).as))) (fun i => Q.map (Sigma.ι (fun i => (X i).as) i)))
  intro I X
  let F : I → CochainComplex B ℤ := fun i => (X i).as
  exact (hcofan (Sigma.ι F) (coproductIsCoproduct F)).some
instance qpres (I : Type u) : PreservesColimitsOfShape (Discrete I) (HomotopyCategory.quotient B c) := by
  let Q := HomotopyCategory.quotient B c
  have inst (X : I → CochainComplex B ℤ) : PreservesColimit (Discrete.functor X) Q := by
    let t := Sigma.ι X
    let h := coproductIsCoproduct X
    exact preservesColimit_of_preserves_colimit_cocone h ((isColimitMapCoconeCofanMkEquiv Q X t).symm (hcofan t h).some)
  exact preservesColimitsOfShape_of_discrete Q
end
section
variable {C : Type (u+1)} [Category.{u} C] [Preadditive C] {A : Type u} {G : A → C} {K : Cardinal.{u}}
def Result {I : Type u} {X Z : I → C} {U : C} (t : ∀ i, X i ⟶ U) (d : ∀ i, X i ⟶ Z i) {a : A} (f : G a ⟶ U) (K : Cardinal.{u}) := ∃ (J : Set I) (s : J → A) (p : ∀ j : J, G (s j) ⟶ X j.1), (∀ j, p j ≫ d j.1 = 0) ∧ ∃ (Y : C) (v : ∀ j : J, G (s j) ⟶ Y) (hv : IsColimit (Cofan.mk Y v)) (g : G a ⟶ Y), Cardinal.mk J < K ∧ f = g ≫ Cofan.IsColimit.desc hv (fun j => p j ≫ t j.1)
def CycFac (K : Cardinal.{u}) (G : A → C) := ∀ {I : Type u} {X Z : I → C} {U V : C} (t : ∀ i, X i ⟶ U) (w : ∀ i, Z i ⟶ V) (_ : IsColimit (Cofan.mk U t)) (_ : IsColimit (Cofan.mk V w)) (d : ∀ i, X i ⟶ Z i) (D : U ⟶ V), (∀ i, t i ≫ D = d i ≫ w i) → ∀ a (f : G a ⟶ U), f ≫ D = 0 → Result t d f K
lemma cyc_from_special (T : {I : Type u} → (I → C) → C) (v : ∀ {I : Type u} (X : I → C) i, X i ⟶ T X) (hv : ∀ {I : Type u} (X : I → C), Nonempty (IsColimit (Cofan.mk (T X) (v X)))) (h : ∀ {I : Type u} {X Z : I → C} (d : ∀ i, X i ⟶ Z i) (D : T X ⟶ T Z), (∀ i, v X i ≫ D = d i ≫ v Z i) → ∀ a (f : G a ⟶ T X), f ≫ D = 0 → Result (v X) d f K) : CycFac K G := by
  intro I X Z U V t w ht hw d D hD a f hf
  let e := (hv X).some.coconePointUniqueUpToIso ht
  let e' := (hv Z).some.coconePointUniqueUpToIso hw
  have he i : v X i ≫ e.hom = t i := (hv X).some.comp_coconePointUniqueUpToIso_hom ht ⟨i⟩
  have he' i : w i ≫ e'.inv = v Z i := hw.comp_coconePointUniqueUpToIso_hom (hv Z).some ⟨i⟩
  obtain ⟨J,s,p,hp,Y,u,hu,g,hJ,eq⟩ := h d (e.hom ≫ D ≫ e'.inv) (fun i => by rw [reassoc_of% (he i),reassoc_of% (hD i),he']) a (f ≫ e.inv) (by simp [reassoc_of% hf])
  refine ⟨J,s,p,hp,Y,u,hu,g,hJ,?_⟩
  apply (Iso.comp_inv_eq _).mp at eq
  rw [eq, Category.assoc]; congr 1
  apply Cofan.IsColimit.hom_ext hu
  intro j; rw [Cofan.IsColimit.fac, ← Category.assoc, Cofan.IsColimit.fac, Category.assoc, he]
variable [HasZeroObject C] [HasCoproducts.{u} C]
lemma single_fac (h : CycFac K G) {I : Type u} (X : I → CochainComplex C ℤ) (U : CochainComplex C ℤ) (t : ∀ i, X i ⟶ U) (ht : IsColimit (Cofan.mk U t)) : Fac K (fun a : ℤ × A => (single C c a.1).obj (G a.2)) X U t := by
  rintro ⟨n,a⟩ f
  let k := n+1
  let S := single C c n
  let e (b : C) := singleObjXSelf c n b
  let f' := (e (G a)).inv ≫ f.f n
  have qt (n : ℤ) := isColimitCofanMkObjOfIsColimit (eval C c n) X t ht
  have hf' : f' ≫ U.d n k = 0 := by simp [f',Category.assoc,f.comm]
  obtain ⟨J,s,p,hp,Y,v,hv,g,hJ,eq⟩ := h (fun i => (t i).f n) (fun i => (t i).f k) (qt n) (qt k) (fun i => (X i).d n k) (U.d n k) (fun i => (t i).comm n k) a f' hf'
  let p' (j : J) : S.obj (G (s j)) ⟶ X j.1 := mkHomFromSingle (p j) (by intro m hm; obtain rfl : m = k := hm.symm; exact hp j)
  let hv' := isColimitCofanMkObjOfIsColimit S (fun j => G (s j)) v hv
  refine ⟨J,fun j => (n,s j),p', S.obj Y,fun j => S.map (v j),hv',S.map g,hJ,?_⟩
  let D := Cofan.IsColimit.desc hv' (fun j => p' j ≫ t j.1)
  let d := Cofan.IsColimit.desc hv (fun j => p j ≫ (t j.1).f n)
  have hh : (e Y).inv ≫ D.f n = d := by
    apply Cofan.IsColimit.hom_ext hv
    intro j
    have eqj := congrArg (fun (f : S.obj (G (s j)) ⟶ U) => f.f n) (Cofan.IsColimit.fac hv' (fun j => p' j ≫ t j.1) j)
    change ((S.map (v j)).f n ≫ D.f n) = (p' j).f n ≫ _ at eqj
    simp only [S,single_map_f_self,p',mkHomFromSingle_f,Category.assoc] at eqj
    rw [Cofan.IsColimit.fac]
    apply (cancel_epi (e (G (s j))).hom).mp
    exact eqj
  apply from_single_hom_ext
  change f.f n = (S.map g).f n ≫ D.f n
  rw [single_map_f_self, Category.assoc,Category.assoc,hh]
  exact (Iso.inv_comp_eq _).mp eq
lemma single_nonzero (T : C) (h : ¬ IsZero T) (n : ℤ) : ¬ IsZero ((HomotopyCategory.singleFunctor C n).obj T) := by
  intro hx
  let Q := HomotopyCategory.quotient C c
  let S := (single C c n).obj T
  have eq : Q.map (𝟙 S) = 0 := (Q.map_id _).trans ((IsZero.iff_id_eq_zero _).mp hx)
  obtain ⟨hh⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).mp eq
  have he : 𝟙 (S.X n) = 0 := by simpa [dNext,prevD,S] using hh.comm n
  apply h
  rw [← single_obj_X_self c n T]
  exact (IsZero.iff_id_eq_zero _).mpr he
lemma conclude [HasBinaryBiproducts C] (h : CycFac K G) (a : A) (nz : ¬IsZero (G a)) (wide : ∀ k : Cardinal.{u}, k < K → Wide k.out (G a)) : OMA.S_mo_509666.HasExactGenerationRank K := by
  let Q := HomotopyCategory.quotient C c
  let H (b : ℤ × A) := (HomotopyCategory.singleFunctor C b.1).obj (G b.2)
  apply packaging K H _ _ (0,a) (single_nonzero _ nz 0) _
  · intro b n
    exact ⟨(b.1-n,b.2),⟨((HomotopyCategory.singleFunctors C).shiftIso n (b.1-n) b.1 (by omega)).app (G b.2)⟩⟩
  · intro I X U t ht
    let X' := fun i => (X i).as
    let hh := isColimitCofanMkObjOfIsColimit Q X' (Sigma.ι X') (coproductIsCoproduct X')
    exact fac_transfer hh ht (fac_map Q (single_fac h X' _ (Sigma.ι X') (coproductIsCoproduct X')))
  · intro k hk
    exact wide_map Q (wide_map (single C c 0) (wide k hk))
end
structure Space (K : Cardinal.{u}) where
  ix : Type u
variable {K : Cardinal.{u}} [Fact K.IsRegular]
abbrev V (X : Space K) := X.ix → ℚ
def Bound {X Y : Space K} (f : V Y →ₗ[ℚ] V X) := ∀ x : X.ix, ∃ s : Set Y.ix, HasCardinalLT s K ∧ ∀ v w : V Y, Set.EqOn v w s → f v x = f w x
lemma bid (X : Space K) : Bound (X := X) (Y := X) LinearMap.id := by
  intro x
  refine ⟨{x}, hasCardinalLT_of_finite _ _ (Fact.out : K.IsRegular).aleph0_le, ?_⟩
  exact fun v w h => h (Set.mem_singleton x)
lemma bcomp {X Y Z : Space K} {f : V Y →ₗ[ℚ] V X} {g : V Z →ₗ[ℚ] V Y} (hf : Bound (X := X) (Y := Y) f) (hg : Bound (X := Y) (Y := Z) g) : Bound (X := X) (Y := Z) (f.comp g) := by
  intro x
  obtain ⟨s, hs, h⟩ := hf x
  choose t ht e using hg
  refine ⟨⋃ i : s, t i, hasCardinalLT_iUnion _ hs (fun i => ht i), ?_⟩
  intro v w hh; apply h; intro i hi
  exact e i _ _ (hh.mono (Set.subset_iUnion_of_subset ⟨i,hi⟩ (by rfl)))
def group (X Y : Space K) : AddSubgroup (V Y →ₗ[ℚ] V X) where
  carrier := { f | Bound (X := X) (Y := Y) f }
  zero_mem' x := ⟨∅, hasCardinalLT_of_finite _ _ (Fact.out : K.IsRegular).aleph0_le, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨s,hs,h⟩ := hf x
    obtain ⟨t,ht,e⟩ := hg x
    exact ⟨s ∪ t, hasCardinalLT_union (Fact.out : K.IsRegular).aleph0_le hs ht,fun v w hh => congrArg₂ (· + ·) (h v w <| hh.mono Set.subset_union_left) (e v w <| hh.mono Set.subset_union_right)⟩
  neg_mem' := by
    intro f hf x
    obtain ⟨s,hs,h⟩ := hf x
    exact ⟨s,hs,fun v w hh => congrArg Neg.neg (h v w hh)⟩
instance : Category.{u} (Space K) where
  Hom X Y := group X Y
  id X := ⟨LinearMap.id, bid X⟩
  comp f g := ⟨f.val.comp g.val, bcomp f.property g.property⟩
instance : Preadditive (Space K) where
  homGroup X Y := inferInstanceAs (AddCommGroup (group X Y))
  add_comp X Y Z f g h := by apply Subtype.ext; rfl
  comp_add X Y Z f g h := by apply Subtype.ext; apply LinearMap.ext; intro v; exact map_add f.val _ _
variable {I : Type u} (X : I → Space K)
def tot : Space K := ⟨(i : I) × (X i).ix⟩
def inc (i : I) : X i ⟶ tot X := ⟨LinearMap.pi (fun j => LinearMap.proj ⟨i,j⟩), fun j => ⟨{⟨i,j⟩},hasCardinalLT_of_finite _ _ (Fact.out : K.IsRegular).aleph0_le, fun _ _ h => h (Set.mem_singleton _)⟩⟩
def desc {Y : Space K} (f : ∀ i, X i ⟶ Y) : tot X ⟶ Y := ⟨LinearMap.pi (fun j => (LinearMap.proj j.2).comp (f j.1).val), fun j => (f j.1).property j.2⟩
lemma htot : Nonempty (IsColimit (Cofan.mk (tot X) (inc X))) := by
  refine ⟨Cofan.IsColimit.mk _ (fun s => desc X s.inj) (fun _ _ => rfl) ?_⟩
  intro s m hm; apply Subtype.ext; apply LinearMap.ext; intro v; funext j
  exact congrArg (fun (a : X j.1 ⟶ s.pt) => a.val v j.2) (hm j.1)
lemma desc_eq {Y : Space K} (f : ∀ i, X i ⟶ Y) : Cofan.IsColimit.desc (htot X).some f = desc X f := by
  apply Cofan.IsColimit.hom_ext (htot X).some
  intro j; exact Cofan.IsColimit.fac (htot X).some f j
instance : HasCoproducts.{u} (Space K) := hasCoproducts_of_colimit_cofans (fun X => Cofan.mk (tot X) (inc X)) (fun X => (htot X).some)
instance : HasZeroObject (Space K) := by
  let Z : Space K := ⟨ULift Empty⟩
  refine ⟨Z, (IsZero.iff_id_eq_zero Z).mpr ?_⟩
  apply Subtype.ext; apply LinearMap.ext; intro _; funext j; exact j.down.elim
instance : HasFiniteCoproducts (Space K) := by
  letI := has_smallest_coproducts_of_hasCoproducts (C := Space K)
  infer_instance
instance : HasBinaryBiproducts (Space K) := HasBinaryBiproducts.of_hasBinaryCoproducts
lemma boundAll {X Y : Space K} (hy : HasCardinalLT Y.ix K) (f : V Y →ₗ[ℚ] V X) : Bound (X := X) (Y := Y) f := by
  exact fun x => ⟨Set.univ,hy.of_injective Subtype.val Subtype.val_injective,fun v w hh => by rw [funext (fun j => hh (x := j) trivial)]⟩
abbrev Idx (K : Cardinal.{u}) := { s : Set K.out // HasCardinalLT s K }
abbrev Ix {K : Cardinal.{u}} (a : Idx K) := ↥a.val
abbrev gen (a : Idx K) : Space K := ⟨Ix a⟩
lemma rep (Y : Type u) (hY : HasCardinalLT Y K) : ∃ a : Idx K, Nonempty (Y ≃ Ix a) := by
  have hy := (hasCardinalLT_iff_cardinal_mk_lt _ _).mp hY
  obtain ⟨f⟩ : Nonempty (Y ↪ K.out) := (show Cardinal.mk Y ≤ Cardinal.mk K.out by simpa using hy.le)
  let e := Equiv.ofInjective f f.injective
  exact ⟨⟨Set.range f,(hasCardinalLT_iff_of_equiv e _).mp hY⟩,⟨e⟩⟩
lemma nzgen : ∃ a : Idx K, ¬ IsZero (gen a) := by
  obtain ⟨a,⟨e⟩⟩ := rep (ULift.{u} Unit) (hasCardinalLT_of_finite _ _ (Fact.out : K.IsRegular).aleph0_le)
  refine ⟨a,fun hz => ?_⟩
  have h := (IsZero.iff_id_eq_zero _).mp hz
  exact one_ne_zero (congrArg (fun (f : gen a ⟶ gen a) => f.val (fun _ => 1) (e ⟨()⟩)) h)
lemma wide_sum (I : Type u) : ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, ∀ i : I, ∀ x : ℚ, f (Finsupp.single i x) = x := by
  let inc : (I →₀ ℚ) →ₗ[ℚ] (I → ℚ) := Finsupp.lcoeFun
  obtain ⟨r, hr⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  let s : (I →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lsum ℚ (fun _ => LinearMap.id)
  refine ⟨s.comp r, fun i x => ?_⟩
  change s ((r.comp inc) (Finsupp.single i x)) = x
  rw [hr]; simp [s]
lemma wideSpace (I : Type u) (hI : HasCardinalLT I K) (a : Idx K) : Wide I (gen a) := by
  classical
  let X := fun _ : I => gen a
  obtain ⟨l,hl⟩ := wide_sum I
  let d' : V (tot X) →ₗ[ℚ] V (gen a) := LinearMap.pi fun x => l.comp (LinearMap.pi fun i => LinearMap.proj ⟨i,x⟩)
  let d : gen a ⟶ tot X := ⟨d',boundAll (hasCardinalLT_sigma _ _ hI (fun _ => a.property)) d'⟩
  let p (j : I) := desc X (fun i => if i = j then (𝟙 (gen a)) else 0)
  refine ⟨tot X,inc X,htot X,d,p,?_,?_⟩
  · intro i j hij
    change (if i = j then 𝟙 (gen a) else 0) = _
    rw [if_neg hij]
  · intro j; apply Subtype.ext; apply LinearMap.ext; intro v; funext x
    change l _ = v x
    rw [← hl j (v x)]; congr 1; funext i
    change (if i = j then 𝟙 (gen a) else (0 : gen a ⟶ gen a)).val v x = (Finsupp.single j (v x)) i
    by_cases hi : i = j
    · subst i; simp <;> rfl
    · simp [hi,Ne.symm hi,Finsupp.single_apply] <;> rfl
lemma cycle_compress {I A : Type u} {X Z : I → Type u} (f : (Sigma X → ℚ) →ₗ[ℚ] (A → ℚ)) (d : ∀ i, (Z i → ℚ) →ₗ[ℚ] (X i → ℚ)) (hd : ∀ z : ∀ i, Z i → ℚ, f (fun j => d j.1 (z j.1) j.2) = 0) (s : Set (Sigma X)) (hs : ∀ v w, Set.EqOn v w s → f v = f w) :
    let T := fun i => { x : X i // Sigma.mk i x ∈ s }
    ∃ (p : ∀ i, (X i → ℚ) →ₗ[ℚ] (T i → ℚ)) (g : (Sigma T → ℚ) →ₗ[ℚ] (A → ℚ)), (∀ i, (p i).comp (d i) = 0) ∧ (∀ i v w, (∀ x : T i, v x = w x) → p i v = p i w) ∧ ∀ v : Sigma X → ℚ, f v = g (fun j => p j.1 (fun x => v ⟨j.1,x⟩) j.2) := by
  classical
  intro T
  let res (i : I) : (X i → ℚ) →ₗ[ℚ] (T i → ℚ) := LinearMap.pi (fun j => LinearMap.proj j.1)
  let D (i : I) := (res i).comp (d i)
  let W (i : I) := LinearMap.range (D i)
  choose U hU using fun i => Submodule.exists_isCompl (W i)
  let P (i : I) := (U i).projection (W i) (hU i).symm
  let p (i : I) := (P i).comp (res i)
  let E : (Sigma T → ℚ) →ₗ[ℚ] (Sigma X → ℚ) := LinearMap.pi fun j => if hj : j ∈ s then LinearMap.proj ⟨j.1,⟨j.2,hj⟩⟩ else 0
  refine ⟨p, f.comp E, ?_, ?_, ?_⟩
  · intro i; ext1 z; exact (Submodule.projection_apply_eq_zero_iff _).mpr (LinearMap.mem_range_self (D i) z)
  · intro i v w h; exact congrArg (P i) (funext h)
  · intro v
    let v₀ (i : I) := res i fun x => v ⟨i,x⟩
    have diff (i : I) : v₀ i - P i (v₀ i) ∈ W i := Submodule.sub_projection_mem _ _
    choose z hz using diff
    have he : f (v - (fun j => d j.1 (z j.1) j.2)) = f (E (fun j => p j.1 (fun x => v ⟨j.1,x⟩) j.2)) := by
      apply hs; intro j hj
      have h1 := congrFun (hz j.1) (⟨j.2,hj⟩ : T j.1)
      simp only [E, LinearMap.pi_apply, dif_pos hj, LinearMap.proj_apply, Pi.sub_apply]
      change v j - d j.1 (z j.1) j.2 = P j.1 (v₀ j.1) ⟨j.2,hj⟩
      change d j.1 (z j.1) j.2 = v j - P j.1 (v₀ j.1) ⟨j.2,hj⟩ at h1
      linarith
    rwa [map_sub, hd z, sub_zero] at he
lemma cycSpace : CycFac K (@gen K) := by
  apply cyc_from_special tot inc htot
  intro I X Z d D hd a f hf
  have hh (z : ∀ i, V (Z i)) : f.val (fun j => (d j.1).val (z j.1) j.2) = 0 := by
    let v : V (tot Z) := fun j => z j.1 j.2
    have eq : D.val v = fun j => (d j.1).val (z j.1) j.2 := by
      funext j; exact congrArg (fun (b : X j.1 ⟶ tot Z) => b.val v j.2) (hd j.1)
    rw [← eq]; exact congrArg (fun (b : gen a ⟶ tot Z) => b.val v) hf
  classical
  choose t ht he using f.property
  let S := ⋃ x, t x
  have hs : HasCardinalLT S K := hasCardinalLT_iUnion _ a.property ht
  let T (i : I) := {x : (X i).ix // Sigma.mk i x ∈ S}
  obtain ⟨p,g,h₁,h₂,h₃⟩ := cycle_compress f.val (fun i => (d i).val) hh S (fun v w hh => funext (fun x => he x _ _ (hh.mono (Set.subset_iUnion t x))))
  let J : Set I := Sigma.fst '' S
  have hJ : HasCardinalLT J K := hs.of_surjective (fun j => ⟨j.val.1,j.val,j.property,rfl⟩) (by rintro ⟨i,x,h,rfl⟩; exact ⟨⟨x,h⟩,rfl⟩)
  have hT i : HasCardinalLT (T i) K := hs.of_injective (fun x => (⟨⟨i,x.1⟩,x.2⟩ : S)) (by intro a b e; exact Subtype.ext (sigma_mk_injective (β := fun i => (X i).ix) (i := i) (congrArg Subtype.val e)))
  choose s es using fun j : J => rep (T j.1) (hT j.1)
  let E (j : J) := (es j).some
  let L := fun j => gen (s j)
  let jOf (b : Sigma T) : J := ⟨b.1,⟨⟨b.1,b.2.1⟩,b.2.2,rfl⟩⟩
  let p' (j : J) : L j ⟶ X j := ⟨LinearMap.pi (fun y => (LinearMap.proj ((E j).symm y)).comp (p j.1)),fun y => by
    let M : Set (X j.1).ix := fun x => Sigma.mk j.1 x ∈ S
    refine ⟨M,hT j.1,fun v w eq => ?_⟩
    exact congrFun (h₂ j.1 v w (fun x => eq x.2)) _⟩
  let R : V (tot L) →ₗ[ℚ] (Sigma T → ℚ) := LinearMap.pi fun b => LinearMap.proj ⟨jOf b,E (jOf b) b.2⟩
  let g' : gen a ⟶ tot L := ⟨g.comp R,boundAll (hasCardinalLT_sigma _ _ hJ (fun j => (s j).property)) _⟩
  refine ⟨J,s,p',?_,tot L,inc L,(htot L).some,g',(hasCardinalLT_iff_cardinal_mk_lt _ _).mp hJ,?_⟩
  · intro j; apply Subtype.ext; apply LinearMap.ext; intro z; funext y
    exact congrFun (LinearMap.congr_fun (h₁ j.1) z) _
  · rw [desc_eq]; apply Subtype.ext; apply LinearMap.ext; intro v
    refine (h₃ v).trans (congrArg g ?_)
    funext b
    exact (congrArg (p b.1 (fun x => v ⟨b.1,x⟩)) ((E (jOf b)).symm_apply_apply b.2)).symm
end Coord

theorem OMA.solution : type_of% @OMA.S_mo_509666.main := by
  intro K hK
  letI : Fact K.IsRegular := ⟨hK⟩
  obtain ⟨a,nz⟩ := Coord.nzgen (K := K)
  apply Coord.conclude (Coord.cycSpace (K := K)) a nz
  intro k hk
  exact Coord.wideSpace k.out ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (by simpa using hk)) a