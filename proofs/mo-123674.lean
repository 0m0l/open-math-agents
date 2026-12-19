import OMAStatements.S_mo_123674

/-
Crux. For every C : Type u with SmallCategory C, every E : Type v with Category.{u} E,
every L : (Cᵒᵖ ⥤ Type u) ⥤ E and R : E ⥤ Cᵒᵖ ⥤ Type u with L ⊣ R,
R.Full, R.Faithful and PreservesFiniteLimits L, every ι : Type w,
every P : Cᵒᵖ ⥤ Type u, every X : ι → (Cᵒᵖ ⥤ Type u), and every
p : ∀ i : ι, X i ⟶ P, if
  ∀ (U : Cᵒᵖ) (x : P.obj U), ∃ (i : ι) (y : (X i).obj U), (p i).app U y = x,
then
  Sieve.generateFamily (fun i ↦ L.obj (X i)) (fun i ↦ L.map (p i)) ∈
    Sheaf.canonicalTopology E (L.obj P).

To check the universal covering condition over T ⟶ L.obj P, pull back R.map f
along the unit at P. Applying L identifies this pullback with T. Pointwise
surjectivity gives effective descent before applying L, and the adjunction
transfers that descent to the pulled-back family in E.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace OMA

variable {C : Type u} [SmallCategory C]
variable {E : Type v} [Category.{u} E]

private theorem effectiveFamilyOfPointwise
    {ι : Type w} {P : Cᵒᵖ ⥤ Type u} {X : ι → Cᵒᵖ ⥤ Type u}
    (p : ∀ i, X i ⟶ P)
    (hp : ∀ (U : Cᵒᵖ) (x : P.obj U), ∃ (i : ι) (y : (X i).obj U), (p i).app U y = x) :
    EffectiveEpiFamily X p := by
  classical
  choose i y hy using hp
  have glue (Z : Cᵒᵖ ⥤ Type u) (e : ∀ j, X j ⟶ Z)
      (he : ∀ {T : Cᵒᵖ ⥤ Type u} j k (a : T ⟶ X j) (b : T ⟶ X k),
        a ≫ p j = b ≫ p k → a ≫ e j = b ≫ e k) :
      ∀ (U : Cᵒᵖ) (x : P.obj U) (j : ι) (z : (X j).obj U),
        (p j).app U z = x → (e (i U x)).app U (y U x) = (e j).app U z := by
    intro U x j z hz
    let a : yoneda.obj U.unop ⟶ X (i U x) := yonedaEquiv.symm (y U x)
    let b : yoneda.obj U.unop ⟶ X j := yonedaEquiv.symm z
    have h : a ≫ p (i U x) = b ≫ p j := by
      apply (yonedaEquiv (X := U.unop) (F := P)).injective
      simpa only [a, b, yonedaEquiv_comp, Equiv.apply_symm_apply] using (hy U x).trans hz.symm
    simpa only [a, b, yonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg (yonedaEquiv (X := U.unop) (F := Z)) (he _ _ a b h)
  refine ⟨⟨{
    desc := fun {Z} e he ↦ {
      app := fun U ↦ ↾fun x ↦ (e (i U x)).app U (y U x)
      naturality := ?_ }
    fac := ?_
    uniq := ?_ }⟩⟩
  · intro U V f
    ext x
    change (e (i V (P.map f x))).app V (y V (P.map f x)) =
      Z.map f ((e (i U x)).app U (y U x))
    rw [← NatTrans.naturality_apply]
    apply glue Z e he
    rw [NatTrans.naturality_apply, hy]
  · intro Z e he j
    ext U z
    exact glue Z e he U _ j z rfl
  · intro Z e he m hm
    ext U x
    change m.app U x = (e (i U x)).app U (y U x)
    calc
      m.app U x = m.app U ((p (i U x)).app U (y U x)) := congrArg (m.app U) (hy U x).symm
      _ = (e (i U x)).app U (y U x) := by
        simpa only [NatTrans.comp_app, comp_apply] using
          ConcreteCategory.congr_hom (NatTrans.congr_app (hm (i U x)) U) (y U x)

private theorem effectiveFamilyMap
    {D : Type*} [Category* D] {A : Type*} [Category* A]
    {L : D ⥤ A} {R : A ⥤ D} (adj : L ⊣ R)
    {ι : Type*} {P : D} {X : ι → D} (p : ∀ i, X i ⟶ P)
    [EffectiveEpiFamily X p] :
    EffectiveEpiFamily (fun i ↦ L.obj (X i)) (fun i ↦ L.map (p i)) := by
  have compat {Z : A} (e : ∀ i, L.obj (X i) ⟶ Z)
      (he : ∀ {T : A} j k (a : T ⟶ L.obj (X j)) (b : T ⟶ L.obj (X k)),
        a ≫ L.map (p j) = b ≫ L.map (p k) → a ≫ e j = b ≫ e k) :
      ∀ {T : D} j k (a : T ⟶ X j) (b : T ⟶ X k), a ≫ p j = b ≫ p k →
        a ≫ adj.homEquiv _ _ (e j) = b ≫ adj.homEquiv _ _ (e k) := by
    intro T j k a b hab
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    congr 1
    exact he j k (L.map a) (L.map b) (by rw [← L.map_comp, ← L.map_comp, hab])
  refine ⟨⟨{
    desc := fun {_} e he ↦ (adj.homEquiv _ _).symm
      (EffectiveEpiFamily.desc X p (fun i ↦ adj.homEquiv _ _ (e i)) (compat e he))
    fac := ?_
    uniq := ?_ }⟩⟩
  · intro Z e he j
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, EffectiveEpiFamily.fac]
  · intro Z e he m hm
    apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply EffectiveEpiFamily.uniq
    intro j
    rw [← adj.homEquiv_naturality_left, hm]

-- A family of presheaf maps surjective on sections at each object becomes
-- a canonical covering family after applying a left exact reflector.
private theorem mapPointwiseCover
    {L : (Cᵒᵖ ⥤ Type u) ⥤ E} {R : E ⥤ Cᵒᵖ ⥤ Type u}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L]
    {ι : Type w} {P : Cᵒᵖ ⥤ Type u} {X : ι → Cᵒᵖ ⥤ Type u}
    (p : ∀ i, X i ⟶ P)
    (hp : ∀ (U : Cᵒᵖ) (x : P.obj U), ∃ (i : ι) (y : (X i).obj U), (p i).app U y = x) :
    Sieve.generateFamily (fun i ↦ L.obj (X i)) (fun i ↦ L.map (p i)) ∈
      Sheaf.canonicalTopology E (L.obj P) := by
  apply Sheaf.mem_finestTopology_of_forall_isSheafFor
  rintro _ ⟨Z, rfl⟩ T f
  let Q := pullback (R.map f) (adj.unit.app P)
  let a : Q ⟶ R.obj T := pullback.fst _ _
  let b : Q ⟶ P := pullback.snd _ _
  let e : L.obj Q ⟶ T := L.map a ≫ adj.counit.app T
  have hunit : L.map (adj.unit.app P) = inv (adj.counit.app (L.obj P)) :=
    IsIso.eq_inv_of_inv_hom_id (adj.left_triangle_components P)
  haveI : IsIso (L.map (adj.unit.app P)) := by rw [hunit]; infer_instance
  haveI : IsIso (L.map a) :=
    ((IsPullback.of_hasPullback (R.map f) (adj.unit.app P)).map L).isIso_fst_of_isIso
  haveI : IsIso e := by dsimp [e]; infer_instance
  have he : e ≫ f = L.map b := by
    dsimp [e]
    rw [Category.assoc, ← adj.counit_naturality, ← Category.assoc, ← L.map_comp]
    rw [show a ≫ R.map f = b ≫ adj.unit.app P from pullback.condition]
    rw [L.map_comp, Category.assoc, adj.left_triangle_components, Category.comp_id]
  let X' i := pullback b (p i)
  let p' (i : ι) : X' i ⟶ Q := pullback.fst b (p i)
  let q' (i : ι) : X' i ⟶ X i := pullback.snd b (p i)
  have hpb (i : ι) : IsPullback (p' i) (q' i) b (p i) := IsPullback.of_hasPullback _ _
  haveI : EffectiveEpiFamily X' p' := effectiveFamilyOfPointwise p' (by
    intro U x
    obtain ⟨i, y, hy⟩ := hp U (b.app U x)
    have h : IsPullback ((p' i).app U) ((q' i).app U) (b.app U) ((p i).app U) :=
      (hpb i).map ((evaluation Cᵒᵖ (Type u)).obj U)
    have hx : x ∈ Set.range ((p' i).app U) := by
      rw [Types.range_fst_of_isPullback h]
      exact ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hx
    exact ⟨i, z, hz⟩)
  haveI : EffectiveEpiFamily (fun i ↦ L.obj (X' i)) (fun i ↦ L.map (p' i)) :=
    effectiveFamilyMap adj p'
  let k (i : ι) := L.map (p' i) ≫ e
  have hS : (Sieve.generateFamily (fun i ↦ L.obj (X i)) (fun i ↦ L.map (p i))).pullback f =
      Sieve.generateFamily (fun i ↦ L.obj (X' i)) k := by
    ext W g
    change (∃ (i : ι) (t : W ⟶ L.obj (X i)), t ≫ L.map (p i) = g ≫ f) ↔
      ∃ (i : ι) (s : W ⟶ L.obj (X' i)), s ≫ k i = g
    constructor
    · rintro ⟨i, t, ht⟩
      have hh := (hpb i).map L
      have h : (g ≫ inv e) ≫ L.map b = t ≫ L.map (p i) := by
        rw [← he]
        simpa using ht.symm
      refine ⟨i, hh.lift (g ≫ inv e) t h, ?_⟩
      simp [k, reassoc_of% (hh.lift_fst (g ≫ inv e) t h)]
    · rintro ⟨i, s, rfl⟩
      refine ⟨i, s ≫ L.map (q' i), ?_⟩
      change (s ≫ L.map (q' i)) ≫ L.map (p i) = (s ≫ (L.map (p' i) ≫ e)) ≫ f
      simp only [Category.assoc, he, ← L.map_comp, (hpb i).w]
  rw [hS, ← Sieve.generateFamily_eq]
  exact (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).mp
    ((Sieve.effectiveEpimorphic_family _ _).mpr (by dsimp [k]; infer_instance)) Z


private abbrev restricted (L : (Cᵒᵖ ⥤ Type u) ⥤ E) (F : Eᵒᵖ ⥤ Type u) :
    Cᵒᵖ ⥤ Type u := (yoneda ⋙ L).op ⋙ F

private def sectionToHom
    (L : (Cᵒᵖ ⥤ Type u) ⥤ E) (F : Eᵒᵖ ⥤ Type u)
    (P : Cᵒᵖ ⥤ Type u) (s : F.obj (op (L.obj P))) :
    P ⟶ restricted L F where
  app U := ↾fun x ↦ F.map (L.map (yonedaEquiv.symm x)).op s
  naturality U V f := by
    ext x
    change F.map (L.map (yonedaEquiv.symm (P.map f x))).op s =
      F.map (L.map (yoneda.map f.unop)).op (F.map (L.map (yonedaEquiv.symm x)).op s)
    rw [yonedaEquiv_symm_map, L.map_comp, op_comp, F.map_comp, comp_apply]

private lemma restrictHom
    (L : (Cᵒᵖ ⥤ Type u) ⥤ E) (F : Eᵒᵖ ⥤ Type u)
    {P : Cᵒᵖ ⥤ Type u} (τ : P ⟶ restricted L F)
    {U V : Cᵒᵖ} (a : yoneda.obj U.unop ⟶ yoneda.obj V.unop) (x : P.obj V) :
    F.map (L.map a).op (τ.app V x) =
      τ.app U (yonedaEquiv (a ≫ yonedaEquiv.symm x)) := by
  let f : U.unop ⟶ V.unop := yonedaEquiv a
  have hf : yoneda.map f = a := yonedaEquiv.injective (yonedaEquiv_yoneda_map f)
  rw [← hf, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact (τ.naturality_apply f.op x).symm

private theorem generatorSheaf
    {L : (Cᵒᵖ ⥤ Type u) ⥤ E} {R : E ⥤ Cᵒᵖ ⥤ Type u}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L]
    {F : Eᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (Sheaf.canonicalTopology E) F)
    (P : Cᵒᵖ ⥤ Type u) :
    (Presieve.ofArrows (fun k : Σ U : Cᵒᵖ, P.obj U ↦ L.obj (yoneda.obj k.1.unop))
      (fun k ↦ L.map (yonedaEquiv.symm k.2))).IsSheafFor F := by
  apply (Presieve.isSheafFor_iff_generate _).mpr
  rw [Sieve.generateFamily_eq]
  apply hF
  apply mapPointwiseCover adj
  intro U x
  exact ⟨⟨U, x⟩, 𝟙 _, Equiv.apply_symm_apply yonedaEquiv x⟩

private theorem sectionToHom_bijective
    {L : (Cᵒᵖ ⥤ Type u) ⥤ E} {R : E ⥤ Cᵒᵖ ⥤ Type u}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L]
    {F : Eᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (Sheaf.canonicalTopology E) F)
    (P : Cᵒᵖ ⥤ Type u) :
    Function.Bijective (sectionToHom L F P) := by
  have hP := generatorSheaf adj hF P
  constructor
  · intro s t h
    apply hP.isSeparatedFor.ext
    rintro _ _ ⟨⟨U, x⟩⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h U) x
  · intro τ
    let ι := Σ U : Cᵒᵖ, P.obj U
    let X (i : ι) := yoneda.obj i.1.unop
    let p (i : ι) : X i ⟶ P := yonedaEquiv.symm i.2
    let x (i : ι) : F.obj (op (L.obj (X i))) := τ.app i.1 i.2
    have hc : Presieve.Arrows.Compatible F (fun i ↦ L.map (p i)) x := by
      intro i j Z a b h
      let Q := pullback (p i) (p j)
      let l : Q ⟶ X i := pullback.fst _ _
      let r : Q ⟶ X j := pullback.snd _ _
      have hw : l ≫ p i = r ≫ p j := pullback.condition
      have he : F.map (L.map l).op (x i) = F.map (L.map r).op (x j) := by
        apply (generatorSheaf adj hF Q).isSeparatedFor.ext
        rintro _ _ ⟨⟨U, z⟩⟩
        let q : yoneda.obj U.unop ⟶ Q := yonedaEquiv.symm z
        change F.map (L.map q).op (F.map (L.map l).op (x i)) =
          F.map (L.map q).op (F.map (L.map r).op (x j))
        simp only [← comp_apply, ← Functor.map_comp, ← op_comp, ← L.map_comp]
        change F.map (L.map (q ≫ l)).op (τ.app i.1 i.2) =
          F.map (L.map (q ≫ r)).op (τ.app j.1 j.2)
        rw [restrictHom, restrictHom]
        exact congrArg (fun m : yoneda.obj U.unop ⟶ P ↦ τ.app U (yonedaEquiv m))
          (by simpa only [Category.assoc] using congrArg (q ≫ ·) hw)
      let hpb : IsPullback (L.map l) (L.map r) (L.map (p i)) (L.map (p j)) :=
        (IsPullback.of_hasPullback (p i) (p j)).map L
      let d := hpb.lift a b h
      have hl : d ≫ L.map l = a := hpb.lift_fst a b h
      have hr : d ≫ L.map r = b := hpb.lift_snd a b h
      rw [← hl, ← hr]
      simpa only [op_comp, F.map_comp, comp_apply] using congrArg (F.map d.op) he
    obtain ⟨s, hs, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hP x hc
    refine ⟨s, ?_⟩
    ext U z
    exact hs ⟨U, z⟩

private noncomputable def sectionIso
    {L : (Cᵒᵖ ⥤ Type u) ⥤ E} {R : E ⥤ Cᵒᵖ ⥤ Type u}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L]
    {F : Eᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (Sheaf.canonicalTopology E) F) :
    L.op ⋙ F ≅ yoneda.obj (restricted L F) :=
  NatIso.ofComponents
    (fun P ↦ (Equiv.ofBijective (sectionToHom L F P.unop)
      (sectionToHom_bijective adj hF P.unop)).toIso)
    (by
      intro P Q f
      apply ConcreteCategory.hom_ext
      intro s
      change sectionToHom L F Q.unop (F.map (L.map f.unop).op s) =
        f.unop ≫ sectionToHom L F P.unop s
      ext U x
      change F.map (L.map (yonedaEquiv.symm x)).op (F.map (L.map f.unop).op s) =
        F.map (L.map (yonedaEquiv.symm (f.unop.app U x))).op s
      rw [← comp_apply, ← F.map_comp, ← op_comp, ← L.map_comp,
        yonedaEquiv_symm_naturality_right])

private theorem preservesOfReflection
    {L : (Cᵒᵖ ⥤ Type u) ⥤ E} {R : E ⥤ Cᵒᵖ ⥤ Type u}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L]
    {F : Eᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (Sheaf.canonicalTopology E) F) :
    PreservesLimitsOfSize.{u, u} F := by
  haveI : PreservesLimitsOfSize.{u, u} (L.op ⋙ F) :=
    preservesLimits_of_natIso (sectionIso adj hF).symm
  haveI : PreservesLimitsOfSize.{u, u} L.op := adj.op.rightAdjoint_preservesLimits
  let e : R.op ⋙ L.op ≅ 𝟭 Eᵒᵖ :=
    (Functor.opComp R L).symm ≪≫ (NatIso.op (asIso adj.counit)).symm ≪≫ Functor.opId E
  refine ⟨fun {J} _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  let D := K ⋙ R.op
  let c := limit.isLimit D
  haveI : PreservesLimit (D ⋙ L.op) F :=
    preservesLimit_of_preserves_limit_cone (isLimitOfPreserves L.op c)
      (isLimitOfPreserves (L.op ⋙ F) c)
  exact preservesLimit_of_iso_diagram F
    (Functor.associator K R.op L.op ≪≫ Functor.isoWhiskerLeft K e ≪≫ K.rightUnitor)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_123674.main := by
  intro E _ hE F hF
  obtain ⟨C, catC, J, ⟨e⟩⟩ := hE
  letI := catC
  exact OMA.preservesOfReflection ((sheafificationAdjunction J (Type _)).comp
    e.symm.toAdjunction) hF
