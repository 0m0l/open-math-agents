import OMAStatements.S_mo_320728

-- Crux. For every universe u, let k = ULift.{u} (ZMod 2), A = k⟦X⟧,
-- R = TrivSqZeroExt A (A × k), T = TrivSqZeroExt A A, where A acts on k
-- by the constant coefficient map. Let g : Spec T ⟶ Spec R be induced
-- by (a, b, c) ↦ (a, b). Let e₀ be the section corresponding to (0, 0, 1)
-- under the global sections isomorphism Γ(Spec R, ⊤) ≃+* R.
-- The cokernel of multiplication by e₀ on the structure sheaf of Spec R
-- is isomorphic to the pushforward along g of the structure sheaf of Spec T.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_320728
universe u

noncomputable section


private abbrev topEval (X : Scheme.{u}) :=
  PresheafOfModules.evaluation.{u} X.ringCatSheaf.obj (op (⊤ : X.Opens))

private abbrev sheafify (X : Scheme.{u}) :=
  PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)

private theorem isoUnitTop {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (P : X.PresheafOfModules) :
    IsIso ((topEval X).map
      ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).unit.app P)) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let a := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (adj.unit.app P)
  have ha : a = CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier) P.presheaf := rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (a.app (op (⊤ : X.Opens)))
  have hi : CategoryTheory.Presheaf.IsLocallyInjective
      (Opens.grothendieckTopology X.carrier) a := by
    rw [ha]
    exact ((Opens.grothendieckTopology X.carrier).W_toSheafify P.presheaf).isLocallyInjective
  have hs : TopCat.Presheaf.IsLocallySurjective a := by
    unfold TopCat.Presheaf.IsLocallySurjective
    rw [ha]
    exact ((Opens.grothendieckTopology X.carrier).W_toSheafify P.presheaf).isLocallySurjective
  constructor
  · intro b c h
    have H := hi.equalizerSieve_mem b c h x (Set.mem_univ x)
    obtain ⟨U, i, he, hxU⟩ := H
    have hU := hx U hxU
    subst U
    have : i = 𝟙 _ := Subsingleton.elim _ _
    subst i
    change (P.presheaf.map (𝟙 (op (⊤ : X.Opens)))) b =
      (P.presheaf.map (𝟙 (op (⊤ : X.Opens)))) c at he
    simp only [P.presheaf.map_id] at he
    exact he
  · intro b
    obtain ⟨U, hU, ⟨c, hc⟩, hxU⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff a).mp hs (⊤ : X.Opens) b x
        (Set.mem_univ x)
    have he := hx U hxU
    subst U
    exact ⟨c, by simpa using hc⟩

private def topSheafifyIso {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (P : X.PresheafOfModules) :
    (topEval X).obj P ≅ (topEval X).obj ((sheafify X).obj P).val := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  letI := isoUnitTop x hx P
  exact asIso ((topEval X).map (adj.unit.app P)) ≪≫
    (ModuleCat.restrictScalarsId _).app _

private theorem topSheafifyIso_naturality {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤)
    {P Q : X.PresheafOfModules} (p : P ⟶ Q) :
    (topEval X).map p ≫ (topSheafifyIso x hx Q).hom =
      (topSheafifyIso x hx P).hom ≫ (topEval X).map ((sheafify X).map p).val := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  have h := congrArg (fun m => (topEval X).map m) (adj.unit.naturality p)
  simp only [Functor.map_comp, Functor.id_map] at h
  change (topEval X).map p ≫
    ((topEval X).map (adj.unit.app Q) ≫ _) = _
  rw [← Category.assoc, h, Category.assoc]
  congr 1

private def topExtIso {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (F : X.Modules)
    {I : X.Modules} (j : structureSheaf X ⟶ I) :
    (topEval X).obj (extOneFromEmbedding F j).val ≅
      cokernel ((topEval X).map (homPresheafMap F (cokernel.π j))) := by
  let p := homPresheafMap F (cokernel.π j)
  exact (topEval X).mapIso ((SheafOfModules.forget.{u} X.ringCatSheaf).mapIso
      (PreservesCokernel.iso (sheafify X) p).symm) ≪≫
    (topSheafifyIso x hx (cokernel p)).symm ≪≫ PreservesCokernel.iso (topEval X) p

private def topMapsEquiv {X : Scheme.{u}} (F G : X.Modules) :
    compatibleMaps F G ⊤ ≃ (F ⟶ G) where
  toFun a := ⟨{
    app U := ModuleCat.ofHom (a.val ⟨U.unop, le_top⟩)
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact (a.property ⟨U.unop, le_top⟩ ⟨V.unop, le_top⟩
        (leOfHom i.unop) y).symm }⟩
  invFun f := ⟨fun V => sectionMap f V.val, fun V W h y =>
    (PresheafOfModules.naturality_apply f.val (homOfLE h).op y).symm⟩
  left_inv a := by
    apply Subtype.ext
    funext U
    obtain ⟨U, hU⟩ := U
    rfl
  right_inv f := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    rfl

private theorem topExt_subsingleton_iff {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (F : X.Modules)
    {I : X.Modules} (j : structureSheaf X ⟶ I) :
    Subsingleton (Sections (extOneFromEmbedding F j) ⊤) ↔
      ∀ a : F ⟶ cokernel j, ∃ b : F ⟶ I, b ≫ cokernel.π j = a := by
  let p := (topEval X).map (homPresheafMap F (cokernel.π j))
  have H : Subsingleton (Sections (extOneFromEmbedding F j) ⊤) ↔ IsZero (cokernel p) :=
    ModuleCat.isZero_iff_subsingleton.symm.trans
      ⟨fun h => h.of_iso (topExtIso x hx F j).symm,
        fun h => h.of_iso (topExtIso x hx F j)⟩
  have hn (b : (topEval X).obj (homPresheaf F I)) :
      topMapsEquiv F (cokernel j) (p b) = topMapsEquiv F I b ≫ cokernel.π j := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    rfl
  rw [H, ← Preadditive.epi_iff_isZero_cokernel, ModuleCat.epi_iff_surjective]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h ((topMapsEquiv F _).symm a)
    refine ⟨topMapsEquiv F I b, ?_⟩
    have eq := congrArg (topMapsEquiv F (cokernel j)) hb
    simpa only [hn, Equiv.apply_symm_apply] using eq
  · intro h a
    obtain ⟨b, hb⟩ := h (topMapsEquiv F _ a)
    refine ⟨(topMapsEquiv F _).symm b, (topMapsEquiv F _).injective ?_⟩
    change topMapsEquiv F (cokernel j) (p ((topMapsEquiv F I).symm b)) = _
    exact (hn ((topMapsEquiv F I).symm b)).trans (by rwa [Equiv.apply_symm_apply])

private abbrev topSections (X : Scheme.{u}) : X.Modules ⥤ ModuleCat Γ(X, ⊤) :=
  SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))

private theorem topSections_preservesColimits {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) :
    PreservesFiniteColimits (topSections X) := by
  let S := topSections X
  let L := sheafify X
  let R := SheafOfModules.forget.{u} X.ringCatSheaf
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let e : topEval X ≅ L ⋙ S :=
    NatIso.ofComponents (topSheafifyIso x hx) (fun f => topSheafifyIso_naturality x hx f)
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  let P := K ⋙ R
  letI : PreservesColimitsOfSize.{0,0} (topEval X) :=
    preservesSmallestColimits_of_preservesColimits.{u,u,u,u+1,u+1,u} (topEval X)
  letI : PreservesColimitsOfShape J (topEval X) :=
    PreservesColimitsOfSize.preservesColimitsOfShape
  let hP : PreservesColimit P (topEval X) :=
    PreservesColimitsOfShape.preservesColimit
  letI : PreservesColimit P (L ⋙ S) := @preservesColimit_of_natIso _ _ _ _ _ _ P (topEval X) (L ⋙ S) e hP
  let hK : PreservesColimit ((K ⋙ R) ⋙ L) S :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit P))
      (isColimitOfPreserves (L ⋙ S) (colimit.isColimit P))
  let adj' : L ⊣ R := adj
  haveI : R.Full := (SheafOfModules.fullyFaithfulForget _).full
  haveI : R.Faithful := (SheafOfModules.fullyFaithfulForget _).faithful
  let d : R ⋙ L ≅ 𝟭 X.Modules := @asIso _ _ _ _ adj'.counit
    (Adjunction.counit_isIso_of_R_fully_faithful adj')
  exact @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ S
    (Functor.associator K R L ≪≫ Functor.isoWhiskerLeft K d ≪≫ K.rightUnitor) hK

private def sectionsFromTop {X : Scheme.{u}} (M : X.Modules) (z : Sections M ⊤) :
    M.sections :=
  M.val.sectionsMk (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op z)
    (by
      intro U V i
      have h := M.val.map_comp ((homOfLE (show U.unop ≤ ⊤ from le_top)).op) i
      exact (ConcreteCategory.congr_hom h z).symm)

private def unitMap {X : Scheme.{u}} {M : X.Modules} (z : Sections M ⊤) :
    structureSheaf X ⟶ M :=
  M.unitHomEquiv.symm (sectionsFromTop M z)

private abbrev onTop {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :=
  sectionMap f ⊤

private def atOne {X : Scheme.{u}} {M : X.Modules} (f : structureSheaf X ⟶ M) :
    Sections M ⊤ := onTop f (1 : Γ(X, ⊤))

private theorem atOne_injective {X : Scheme.{u}} (M : X.Modules) :
    Function.Injective (atOne (M := M)) := by
  intro f g h
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  let i : op (⊤ : X.Opens) ⟶ U := (homOfLE le_top).op
  rw [← (M.unitHomEquiv f).property i, ← (M.unitHomEquiv g).property i]
  exact congrArg (fun z : Sections M ⊤ => M.val.map i z) h

private theorem atOne_unitMap {X : Scheme.{u}} {M : X.Modules} (z : Sections M ⊤) :
    atOne (unitMap z) = z := by
  change (M.unitHomEquiv (M.unitHomEquiv.symm (sectionsFromTop M z))).val _ = _
  rw [Equiv.apply_symm_apply]
  change M.val.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op z = z
  have h : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [h, PresheafOfModules.map_id]
  rfl

private def mult {X : Scheme.{u}} (a : Γ(X, ⊤)) : structureSheaf X ⟶ structureSheaf X :=
  unitMap a

private theorem mult_onTop {X : Scheme.{u}} (a b : Γ(X, ⊤)) :
    onTop (mult a) b = b * a := by
  let a' : Sections (structureSheaf X) ⊤ := a
  let b' : Sections (structureSheaf X) ⊤ := b
  have h : onTop (mult a) (b • (1 : Γ(X, ⊤))) = b • atOne (mult a) :=
    (onTop (mult a)).map_smul b (1 : Γ(X, ⊤))
  have h₁ : (b • (1 : Γ(X, ⊤))) = b := by simp
  have h₂ : atOne (mult a) = a' := atOne_unitMap (M := structureSheaf X) a'
  have h₃ : b • a' = (b * a : Γ(X, ⊤)) := rfl
  change onTop (mult a) b' = _
  exact (congrArg (fun z : Sections (structureSheaf X) ⊤ => onTop (mult a) z) h₁.symm).trans
    (h.trans ((congrArg (fun z : Sections (structureSheaf X) ⊤ => b • z) h₂).trans h₃))

private theorem unitMap_comp_atOne {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (z : Sections M ⊤) :
    atOne (unitMap z ≫ f) = onTop f z := by
  change onTop f (atOne (unitMap z)) = _
  rw [atOne_unitMap]

private theorem mult_comp_atOne {X : Scheme.{u}} {M : X.Modules}
    (a : Γ(X, ⊤)) (f : structureSheaf X ⟶ M) :
    atOne (mult a ≫ f) = a • atOne f := by
  change atOne (unitMap (M := structureSheaf X) a ≫ f) = _
  refine (unitMap_comp_atOne f (show Sections (structureSheaf X) ⊤ from a)).trans ?_
  calc
    _ = sectionMap f ⊤ (a • (1 : Γ(X, ⊤))) := by simp
    _ = _ := (sectionMap f ⊤).map_smul _ _

private theorem atOne_zero {X : Scheme.{u}} (M : X.Modules) :
    atOne (0 : structureSheaf X ⟶ M) = 0 := by
  rfl

private theorem liftsCyclic_iff {X : Scheme.{u}} {M N : X.Modules}
    (a : Γ(X, ⊤)) (p : M ⟶ N) :
    (∀ f : cokernel (mult a) ⟶ N, ∃ g : cokernel (mult a) ⟶ M, g ≫ p = f) ↔
      ∀ z : Sections N ⊤, a • z = 0 → ∃ y : Sections M ⊤, a • y = 0 ∧ onTop p y = z := by
  have hz {P : X.Modules} (g : structureSheaf X ⟶ P) :
      mult a ≫ g = 0 ↔ a • atOne g = 0 := by
    rw [← mult_comp_atOne]
    exact ⟨fun h => by rw [h, atOne_zero],
      fun h => atOne_injective P (h.trans (atOne_zero P).symm)⟩
  constructor
  · intro h z hza
    let f := cokernel.desc (mult a) (unitMap z) ((hz _).mpr (by simpa only [atOne_unitMap]))
    obtain ⟨g, hg⟩ := h f
    have he : cokernel.π (mult a) ≫ g ≫ p = unitMap z := by
      rw [hg, cokernel.π_desc]
    refine ⟨atOne (cokernel.π (mult a) ≫ g), (hz _).mp (by simp), ?_⟩
    rw [← atOne_unitMap (M := N) z, ← he, ← Category.assoc]
    rfl
  · intro h f
    let z := atOne (cokernel.π (mult a) ≫ f)
    obtain ⟨y, hy, hp⟩ := h z ((hz _).mp (by simp))
    let g := cokernel.desc (mult a) (unitMap y) ((hz _).mpr (by simpa only [atOne_unitMap]))
    refine ⟨g, ?_⟩
    apply (cancel_epi (cokernel.π (mult a))).mp
    rw [← Category.assoc, cokernel.π_desc]
    apply atOne_injective N
    rw [unitMap_comp_atOne]
    exact hp

private theorem topSections_preservesLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (topSections X) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := X.ringCatSheaf) (op (⊤ : X.Opens))

private theorem top_injective {X : Scheme.{u}} {M N : X.Modules} (j : M ⟶ N) [Mono j] :
    Function.Injective (onTop j) := by
  letI := topSections_preservesLimits X
  letI := preserves_mono_of_preservesLimit (topSections X) j
  exact (ModuleCat.mono_iff_injective ((topSections X).map j)).mp inferInstance

private theorem top_exact_cokernel {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) {M N : X.Modules} (j : M ⟶ N) :
    Function.Exact (onTop j) (onTop (cokernel.π j)) := by
  letI := topSections_preservesColimits x hx
  letI : (topSections X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI := topSections_preservesLimits X
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((ShortComplex.exact_cokernel j).map (topSections X))

private theorem top_surjective_cokernel {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) {M N : X.Modules} (j : M ⟶ N) :
    Function.Surjective (onTop (cokernel.π j)) := by
  letI := topSections_preservesColimits x hx
  letI : (topSections X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact (ModuleCat.epi_iff_surjective ((topSections X).map (cokernel.π j))).mp
    (epi_of_isColimit_cofork (isColimitOfHasCokernelOfPreservesColimit (topSections X) j))

private theorem extUpper {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (a : Γ(X, ⊤))
    (ha : ∀ r : Γ(X, ⊤), (∀ b, b * a = 0 → b * r = 0) → ∃ q, a * q = r)
    {I : X.Modules} (j : structureSheaf X ⟶ I) [Mono j] :
    Subsingleton (Sections (extOneFromEmbedding (cokernel (mult a)) j) ⊤) := by
  apply (topExt_subsingleton_iff x hx _ j).mpr
  apply (liftsCyclic_iff a _).mpr
  intro z hz
  obtain ⟨y, rfl⟩ := top_surjective_cokernel x hx j z
  have hz' : onTop (cokernel.π j) (a • y) = 0 := by
    rw [(onTop (cokernel.π j)).map_smul]
    exact hz
  obtain ⟨r, hr⟩ := (top_exact_cokernel x hx j (a • y)).mp hz'
  have hji : Function.Injective (onTop j) := top_injective j
  let rRing : Γ(X, ⊤) := r
  have hAnn : ∀ b : Γ(X, ⊤), b * a = 0 → b * rRing = 0 := by
    intro b hb
    change b • r = (0 : Sections (structureSheaf X) ⊤)
    apply hji
    change onTop j (b • r) = onTop j 0
    rw [(onTop j).map_smul, hr, smul_smul, hb, zero_smul, map_zero]
  obtain ⟨q, hq⟩ := ha rRing hAnn
  refine ⟨y - onTop j q, ?_, ?_⟩
  · let q' : Sections (structureSheaf X) ⊤ := q
    have hqa : a • q' = r := hq
    change a • (y - onTop j q') = 0
    rw [smul_sub, ← (onTop j).map_smul a q', hqa, hr, sub_self]
  · rw [map_sub, (top_exact_cokernel x hx j (onTop j q)).mpr ⟨q, rfl⟩, sub_zero]

private theorem subsingletonBot {X : Scheme.{u}} (M : X.Modules) :
    Subsingleton (Sections M ⊥) := by
  let A := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let h := TopCat.Sheaf.isTerminalOfEmpty A
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    ((isZero_zero AddCommGrpCat).of_iso ((isZero_zero AddCommGrpCat).isoIsTerminal h).symm)

private theorem topFaithful {X : Scheme.{u}} (hx : ∀ U : X.Opens, U = ⊤ ∨ U = ⊥)
    {M N : X.Modules} {f g : M ⟶ N} (hf : onTop f = onTop g) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  cases' U with U
  obtain h | h := hx U
  · subst U
    exact ModuleCat.hom_ext hf
  · subst U
    ext y
    exact (subsingletonBot N).elim _ _

private theorem extLower {X : Scheme.{u}} (x : X)
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (hOpens : ∀ U : X.Opens, U = ⊤ ∨ U = ⊥)
    (a r : Γ(X, ⊤)) (hr : ∀ b, b * a = 0 → b * r = 0) (hr' : ¬ ∃ b, a * b = r)
    {I : X.Modules} [Injective I] (j : structureSheaf X ⟶ I) [Mono j]
    (F : X.Modules) (i : F ≅ cokernel (mult a)) :
    ¬ Subsingleton (Sections (extOneFromEmbedding F j) ⊤) := by
  intro h
  have hl := (topExt_subsingleton_iff x hx F j).mp h
  have hl' : ∀ f : cokernel (mult a) ⟶ cokernel j, ∃ g, g ≫ cokernel.π j = f := by
    intro f
    obtain ⟨g, hg⟩ := hl (i.hom ≫ f)
    exact ⟨i.inv ≫ g, by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩
  have hk : kernel.ι (mult a) ≫ mult r = 0 := by
    apply topFaithful hOpens
    ext b
    let b' : Γ(X, ⊤) := onTop (kernel.ι (mult a)) b
    change onTop (mult r) b' = 0
    refine (mult_onTop r b').trans (hr b' ?_)
    refine (mult_onTop a b').symm.trans ?_
    change sectionMap (kernel.ι (mult a) ≫ mult a) ⊤ b = 0
    rw [kernel.condition]
    rfl
  let g := cokernel.desc (kernel.ι (mult a)) (mult r) hk
  let m := Abelian.factorThruCoimage (mult a)
  let z := Injective.factorThru (g ≫ j) m
  have hz : mult a ≫ z = mult r ≫ j := by
    rw [← Abelian.coimage.fac (mult a), Category.assoc]
    change Abelian.coimage.π (mult a) ≫ m ≫ z = _
    rw [Injective.comp_factorThru]
    simp [g, Abelian.coimage.π]
  have hz' : a • atOne z = onTop j r := by
    rw [← mult_comp_atOne, hz]
    exact unitMap_comp_atOne j (r : Sections (structureSheaf X) ⊤)
  let q := onTop (cokernel.π j) (atOne z)
  have hq : a • q = 0 := by
    change a • onTop (cokernel.π j) (atOne z) = _
    rw [← (onTop (cokernel.π j)).map_smul, hz']
    exact (top_exact_cokernel x hx j _).mpr ⟨r, rfl⟩
  obtain ⟨y, hy, hp⟩ := (liftsCyclic_iff a _).mp hl' q hq
  have hpy : onTop (cokernel.π j) (atOne z - y) = 0 := by
    rw [map_sub, hp, sub_self]
  obtain ⟨w, hw⟩ := (top_exact_cokernel x hx j _).mp hpy
  apply hr'
  refine ⟨w, top_injective j ?_⟩
  change onTop j (a • w) = _
  rw [(onTop j).map_smul, hw, smul_sub, hy, sub_zero, hz']

private theorem zeroPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (E : X.Modules)
    (ht : Subsingleton (Sections E ⊤))
    (h : ∀ U : X.Opens, U = ⊤ ∨ g ⁻¹ᵁ U = ⊥) :
    IsZero ((Scheme.Modules.pullback g).obj E) := by
  let L := Scheme.Modules.pullback g
  let R := Scheme.Modules.pushforward g
  have hf : ∀ (N : Y.Modules) (a b : E ⟶ R.obj N), a = b := by
    intro N a b
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    cases' U with U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain rfl | hU := h U
    · have hz : z = 0 := ht.elim _ _
      rw [hz, map_zero, map_zero]
    · have hb : Subsingleton (Sections (R.obj N) U) := by
        change Subsingleton (Sections N (g ⁻¹ᵁ U))
        rw [hU]
        exact subsingletonBot N
      exact hb.elim _ _
  rw [IsZero.iff_id_eq_zero]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  exact hf _ _ _
open TrivSqZeroExt
private abbrev k : Type u := ULift.{u} (ZMod 2)
private abbrev A := PowerSeries k.{u}
private local instance : Module A.{u} k.{u} := Module.compHom k.{u} PowerSeries.constantCoeff

private local instance : Module A.{u}ᵐᵒᵖ k.{u} :=
  Module.compHom k.{u} {
    toFun := fun a => PowerSeries.constantCoeff a.unop
    map_zero' := map_zero _
    map_one' := map_one _
    map_add' a b := map_add PowerSeries.constantCoeff a.unop b.unop
    map_mul' a b := by
      change PowerSeries.constantCoeff (b.unop * a.unop) = _
      rw [mul_comm]
      exact map_mul PowerSeries.constantCoeff _ _ }

private local instance : IsCentralScalar A.{u} k.{u} where
  op_smul_eq_smul _ _ := rfl

private local instance : SMulCommClass A.{u} Aᵐᵒᵖ k.{u} where
  smul_comm a b x := mul_left_comm (PowerSeries.constantCoeff a) (PowerSeries.constantCoeff b.unop) x

private local instance : Module A.{u}ᵐᵒᵖ A.{u} := Module.compHom A.{u}
  { toFun := MulOpposite.unop
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun a b => mul_comm b.unop a.unop }

private local instance : IsCentralScalar A.{u} A.{u} where
  op_smul_eq_smul _ _ := rfl

private local instance : IsCentralScalar A.{u} (A.{u} × k.{u}) where
  op_smul_eq_smul a x := Prod.ext rfl rfl

private abbrev R := TrivSqZeroExt A.{u} (A.{u} × k.{u})
private abbrev T := TrivSqZeroExt A.{u} A.{u}
private abbrev S := TrivSqZeroExt k.{u} (k.{u} × k.{u})

private instance : CommRing R.{u} := inferInstanceAs (CommRing (TrivSqZeroExt A.{u} (A.{u} × k.{u})))
private instance : CommRing T.{u} := inferInstanceAs (CommRing (TrivSqZeroExt A.{u} A.{u}))
private instance : CommRing S.{u} := inferInstanceAs (CommRing (TrivSqZeroExt k.{u} (k.{u} × k.{u})))

private def rToT : R.{u} →+* T.{u} where
  toFun r := (r.fst, r.snd.1)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def rToS : R.{u} →+* S.{u} where
  toFun r := (PowerSeries.constantCoeff r.fst, (PowerSeries.constantCoeff r.snd.1, r.snd.2))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add PowerSeries.constantCoeff _ _
    · apply Prod.ext
      · exact map_add PowerSeries.constantCoeff _ _
      · rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul PowerSeries.constantCoeff _ _
    · let a : S.{u} := (PowerSeries.constantCoeff x.fst, (PowerSeries.constantCoeff x.snd.1, x.snd.2))
      let b : S.{u} := (PowerSeries.constantCoeff y.fst, (PowerSeries.constantCoeff y.snd.1, y.snd.2))
      change (PowerSeries.constantCoeff (x * y).snd.1, (x * y).snd.2) = (a * b).snd
      rw [snd_mul x y, snd_mul a b, op_smul_eq_smul, op_smul_eq_smul]
      apply Prod.ext
      · change PowerSeries.constantCoeff (x.fst * y.snd.1 + y.fst * x.snd.1) =
          PowerSeries.constantCoeff x.fst * PowerSeries.constantCoeff y.snd.1 +
          PowerSeries.constantCoeff y.fst * PowerSeries.constantCoeff x.snd.1
        simp only [map_add, map_mul]
      · rfl

private theorem rToT_surjective : Function.Surjective rToT :=
  fun r => ⟨(r.fst, (r.snd, 0)), rfl⟩

private theorem rToS_surjective : Function.Surjective rToS := by
  intro r
  exact ⟨(PowerSeries.C r.fst, (PowerSeries.C r.snd.1, r.snd.2)),
    TrivSqZeroExt.ext (PowerSeries.constantCoeff_C _) (Prod.ext (PowerSeries.constantCoeff_C _) rfl)⟩

private def e : R.{u} := inr (0, 1)
private def s : R.{u} := inl PowerSeries.X
private def v : S.{u} := inr (1, 0)

private theorem e_mul_r (a : R.{u}) :
    e * a = inr (0, PowerSeries.constantCoeff a.fst) := by
  apply TrivSqZeroExt.ext
  · change 0 * a.fst = 0
    exact zero_mul _
  · rw [snd_mul, op_smul_eq_smul]
    change (0 : A.{u}) • a.snd + a.fst • ((0, 1) : A.{u} × k.{u}) = _
    rw [zero_smul, zero_add]
    exact Prod.ext (mul_zero _) (mul_one _)

private theorem s_mul_r (a : R.{u}) :
    s * a = (PowerSeries.X * a.fst, (PowerSeries.X * a.snd.1, 0)) := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul]
    rfl
  · rw [snd_mul, op_smul_eq_smul]
    change PowerSeries.X • a.snd + a.fst • (0 : A.{u} × k.{u}) = _
    rw [smul_zero, add_zero]
    exact Prod.ext rfl (by change PowerSeries.constantCoeff PowerSeries.X * a.snd.2 = 0; simp)

private theorem s_ann_e : s.{u} * e = 0 := by
  rw [s_mul_r]
  change ((PowerSeries.X * 0, (PowerSeries.X * 0, 0)) : R.{u}) = 0
  simp

private theorem annihilator_twice_R (a : R.{u}) (ha : ∀ b : R.{u}, b * e = 0 → b * a = 0) :
    ∃ b : R.{u}, e * b = a := by
  have hs := ha s s_ann_e
  rw [s_mul_r] at hs
  have h₁ : PowerSeries.X * a.fst = 0 := congrArg TrivSqZeroExt.fst hs
  have h₂ : PowerSeries.X * a.snd.1 = 0 := congrArg (fun z : R.{u} => z.snd.1) hs
  refine ⟨inl (PowerSeries.C a.snd.2), ?_⟩
  rw [e_mul_r, TrivSqZeroExt.fst_inl, PowerSeries.constantCoeff_C]
  exact TrivSqZeroExt.ext
    ((mul_eq_zero.mp h₁).resolve_left PowerSeries.X_ne_zero).symm
    (Prod.ext ((mul_eq_zero.mp h₂).resolve_left PowerSeries.X_ne_zero).symm rfl)

private theorem fibre_obstruction :
    (∀ b : S.{u}, b * rToS e = 0 → b * v = 0) ∧ ¬ ∃ b : S.{u}, rToS e * b = v := by
  have he : rToS e = inr (0, 1) := by
    apply TrivSqZeroExt.ext
    · exact map_zero PowerSeries.constantCoeff
    · exact Prod.ext (map_zero PowerSeries.constantCoeff) rfl
  rw [he]
  constructor
  · intro b hb
    have hz : b.fst = 0 := by
      have h := congrArg (fun z : S.{u} => z.snd.2) hb
      rw [snd_mul, op_smul_eq_smul] at h
      change b.fst * 1 + 0 * b.snd.2 = 0 at h
      simpa using h
    apply TrivSqZeroExt.ext
    · change b.fst * 0 = 0
      simp
    · rw [snd_mul, op_smul_eq_smul]
      change b.fst • ((1, 0) : k.{u} × k.{u}) + (0 : k.{u}) • b.snd = 0
      simp [hz]
  · rintro ⟨b, hb⟩
    have h := congrArg (fun z : S.{u} => z.snd.1) hb
    rw [snd_mul, op_smul_eq_smul] at h
    change (0 : k.{u}) * b.snd.1 + b.fst * 0 = 1 at h
    simpa using h

private theorem rToT_ker : RingHom.ker rToT = Ideal.span {e} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro ha
    have h₁ : a.fst = 0 := congrArg TrivSqZeroExt.fst ha
    have h₂ : a.snd.1 = 0 := congrArg TrivSqZeroExt.snd ha
    refine ⟨inl (PowerSeries.C a.snd.2), ?_⟩
    rw [e_mul_r, TrivSqZeroExt.fst_inl, PowerSeries.constantCoeff_C]
    exact TrivSqZeroExt.ext h₁ (Prod.ext h₂ rfl)
  · rintro ⟨b, rfl⟩
    rw [e_mul_r]
    rfl

private theorem rToS_ker : RingHom.ker rToS.{u} = Ideal.span {s} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := PowerSeries.X_dvd_iff.mpr
      (show PowerSeries.constantCoeff a.fst = 0 from congrArg TrivSqZeroExt.fst ha)
    obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr
      (show PowerSeries.constantCoeff a.snd.1 = 0 from congrArg (fun z : S.{u} => z.snd.1) ha)
    have hz : a.snd.2 = 0 := congrArg (fun z : S.{u} => z.snd.2) ha
    let b : R.{u} := (x, (y, 0))
    refine ⟨b, ?_⟩
    rw [s_mul_r]
    exact TrivSqZeroExt.ext hx (Prod.ext hy hz)
  · rintro ⟨b, rfl⟩
    rw [s_mul_r]
    apply TrivSqZeroExt.ext
    · change PowerSeries.constantCoeff (PowerSeries.X * b.fst) = 0
      simp
    · apply Prod.ext
      · change PowerSeries.constantCoeff (PowerSeries.X * b.snd.1) = 0
        simp
      · rfl

private instance : IsLocalRing R.{u} := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_sub, fst_one] using
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst)

private instance : IsLocalRing S.{u} := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_sub, fst_one] using
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst)

private theorem R_noetherian : IsNoetherianRing R.{u} := by
  haveI : Module.Finite A.{u} k.{u} := by
    let f : A.{u} →ₗ[A.{u}] k := {
      toFun := PowerSeries.constantCoeff
      map_add' := map_add _
      map_smul' a b := map_mul PowerSeries.constantCoeff a b }
    exact Module.Finite.of_surjective f
      (fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩)
  haveI : Module.Finite A.{u} R := inferInstanceAs (Module.Finite A.{u} (A.{u} × (A.{u} × k.{u})))
  exact IsNoetherianRing.of_finite A.{u} R.{u}

private abbrev X₀ := Spec (CommRingCat.of R.{u})
private abbrev C₀ := Spec (CommRingCat.of (Polynomial k.{u}))
private abbrev Xₛ := Spec (CommRingCat.of S.{u})

private def polyToR : Polynomial k.{u} →+* R.{u} :=
  (TrivSqZeroExt.inlHom A.{u} (A.{u} × k.{u})).comp Polynomial.coeToPowerSeries.ringHom

private abbrev c₀ : C₀.{u} ⟶ Spec (CommRingCat.of k.{u}) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k.{u} →+* Polynomial k.{u}))

private abbrev f₀ : X₀.{u} ⟶ C₀.{u} := Spec.map (CommRingCat.ofHom polyToR)

private def eval₀ : Polynomial k.{u} →+* k.{u} := Polynomial.evalRingHom 0

private theorem eval₀_surj : Function.Surjective eval₀ :=
  fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩

private def t₀ : C₀.{u} :=
  (Spec.map (CommRingCat.ofHom eval₀.{u})) (IsLocalRing.closedPoint k.{u})

private theorem t₀_closed : IsClosed ({t₀.{u}} : Set C₀.{u}) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal t₀.{u}).mpr
  change (Ideal.comap eval₀.{u} (IsLocalRing.maximalIdeal k.{u})).IsMaximal
  exact Ideal.comap_isMaximal_of_surjective eval₀.{u} eval₀_surj

private theorem c₀_smooth : SmoothOfRelativeDimension 1 c₀.{u} := by
  let v : PEmpty.{1} → MvPolynomial PUnit.{1} k := PEmpty.elim
  let D : Ideal (MvPolynomial PUnit.{1} k.{u}) := Ideal.span (Set.range v)
  have hD : D = ⊥ := by simp [D, Set.range_eq_empty]
  let P : Algebra.PreSubmersivePresentation k.{u} ((MvPolynomial PUnit.{1} k.{u}) ⧸ D) PUnit.{1} PEmpty.{1} :=
    Algebra.PreSubmersivePresentation.naive (v := v) PEmpty.elim
      (fun a => a.elim)
  let Q : Algebra.SubmersivePresentation k.{u} ((MvPolynomial PUnit.{1} k.{u}) ⧸ D) PUnit.{1} PEmpty.{1} :=
    ⟨P, by rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Matrix.det_isEmpty, map_one]; exact isUnit_one⟩
  let eD : ((MvPolynomial PUnit.{1} k.{u}) ⧸ D) ≃ₐ[k.{u}] MvPolynomial PUnit.{1} k :=
    (Ideal.quotientEquivAlgOfEq k.{u} hD).trans (AlgEquiv.quotientBot k.{u} (MvPolynomial PUnit.{1} k.{u}))
  have hQ : Q.dimension = 1 := by simp [Algebra.Presentation.dimension]
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1 k.{u} (Polynomial k.{u}) :=
    (Q.ofAlgEquiv (eD.trans (MvPolynomial.pUnitAlgEquiv k.{u}))).isStandardSmoothOfRelativeDimension
      (by simpa using hQ)
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr inferInstance)

private theorem Xₛ_subsingleton : Subsingleton Xₛ.{u} := by
  constructor
  intro x y
  apply PrimeSpectrum.ext
  ext a
  have h (p : Xₛ.{u}) : a ∈ p.asIdeal ↔ a.fst = 0 := by
    constructor
    · intro ha
      by_contra hn
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
    · intro ha
      have hz : a * a = 0 := by
        apply TrivSqZeroExt.ext
        · simp [fst_mul, ha]
        · simp [snd_mul, ha]
      exact (p.isPrime.mem_or_mem (show a * a ∈ p.asIdeal by rw [hz]; exact Ideal.zero_mem _)).elim id id
  exact (h x).trans (h y).symm

private abbrev closed₀ : X₀ := IsLocalRing.closedPoint R.{u}

private theorem closed₀_mem (U : X₀.{u}.Opens) (h : closed₀.{u} ∈ U) : U = ⊤ :=
  (IsLocalRing.closedPoint_mem_iff U).mp h

private abbrev closedₛ : Xₛ := IsLocalRing.closedPoint S.{u}

private abbrev iₛ : Xₛ.{u} ⟶ X₀ := Spec.map (CommRingCat.ofHom rToS.{u})

private theorem iₛ_apply (x : Xₛ.{u}) : iₛ.{u} x = closed₀ := by
  letI := Xₛ_subsingleton
  rw [Subsingleton.elim x closedₛ.{u}]
  letI : IsLocalHom rToS := IsLocalHom.of_surjective rToS.{u} rToS_surjective
  exact IsLocalRing.comap_closedPoint rToS.{u}

private theorem iₛ_opens (U : X₀.{u}.Opens) : U = ⊤ ∨ iₛ.{u} ⁻¹ᵁ U = ⊥ := by
  by_cases h : closed₀.{u} ∈ U
  · exact Or.inl (closed₀_mem U h)
  · right
    apply le_antisymm _ bot_le
    intro x hx
    change iₛ.{u} x ∈ U at hx
    exact (h (iₛ_apply x ▸ hx)).elim

private def e₀ : Γ(X₀.{u}, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv e.{u}

private abbrev F₀ : X₀.{u}.Modules := cokernel (mult e₀.{u})

private theorem annihilator_twice_X₀ (a : Γ(X₀.{u}, ⊤))
    (ha : ∀ b, b * e₀.{u} = 0 → b * a = 0) : ∃ b, e₀.{u} * b = a := by
  let E := (Scheme.ΓSpecIso (CommRingCat.of R.{u})).commRingCatIsoToRingEquiv
  have he : E e₀.{u} = e :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv_hom_id e.{u}
  obtain ⟨b, hb⟩ := annihilator_twice_R (E a) (by
    intro b hb
    obtain ⟨c, rfl⟩ := E.surjective b
    rw [← he, ← map_mul, ← E.map_zero, E.injective.eq_iff] at hb
    rw [← map_mul, ha c hb, map_zero])
  obtain ⟨d, rfl⟩ := E.surjective b
  refine ⟨d, E.injective ?_⟩
  rw [map_mul, he, hb]


private abbrev G₀ := Spec (CommRingCat.of T.{u})
private abbrev g₀ : G₀.{u} ⟶ X₀ := Spec.map (CommRingCat.ofHom rToT)
private abbrev F₀' : X₀.{u}.Modules := (Scheme.Modules.pushforward g₀).obj (structureSheaf G₀)

private instance : IsClosedImmersion g₀.{u} :=
  IsClosedImmersion.spec_of_surjective _ rToT_surjective

private theorem g₀_comp_flat : Flat (g₀.{u} ≫ f₀) := by
  rw [← Spec.map_comp, Flat.SpecMap_iff]
  let B := Polynomial k.{u}
  let f : B →+* T.{u} := rToT.comp polyToR
  change f.Flat
  rw [RingHom.Flat]
  letI : Algebra B T.{u} := f.toAlgebra
  letI : Module B T.{u} := Algebra.toModule
  change Module.Flat B T.{u}
  letI : Module.IsTorsionFree B T.{u} := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro p b hb
    have h (x : A.{u}) (hx : (p : A.{u}) * x = 0) (hp : p ≠ 0) : x = 0 := by
      exact (mul_eq_zero.mp hx).resolve_left
        (fun hh => hp (Polynomial.coe_injective k.{u} (show (p : A.{u}) = (↑(0 : B) : A.{u}) by simpa using hh)))
    by_cases hp : p = 0
    · exact Or.inl hp
    · have hb' : f p * b = 0 := hb
      have hb₁ : (p : A.{u}) * b.fst = 0 := congrArg TrivSqZeroExt.fst hb'
      have hb₂ : (f p * b).snd = 0 := congrArg TrivSqZeroExt.snd hb'
      rw [snd_mul, op_smul_eq_smul] at hb₂
      change (p : A.{u}) * b.snd + b.fst * 0 = 0 at hb₂
      exact Or.inr (TrivSqZeroExt.ext (h _ hb₁ hp) (h _ (by simpa only [mul_zero, add_zero] using hb₂) hp))
  infer_instance

private theorem unit_fromTilde (D : CommRingCat.{u}) :
    IsIso ((structureSheaf (Spec D)).fromTildeΓ (R := D)) :=
  (isIso_fromTildeΓ_iff (R := D)).mpr ⟨ModuleCat.of D D, ⟨tildeSelf⟩⟩

private theorem F₀'_fromTilde : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R.{u}) F₀'.{u}) :=
  @isIso_fromTildeΓ_pushforward (CommRingCat.of R.{u}) (CommRingCat.of T.{u})
    (CommRingCat.ofHom rToT) (structureSheaf G₀) (unit_fromTilde (CommRingCat.of T.{u}))

private theorem coherent_F₀' : IsCoherent F₀'.{u} := by
  letI : IsNoetherianRing R.{u} := R_noetherian
  letI : IsLocallyNoetherian X₀.{u} := inferInstance
  refine ⟨(isQuasicoherent_iff_isIso_fromTildeΓ (R := CommRingCat.of R.{u}) _).mpr ?_, ?_⟩
  · exact F₀'_fromTilde.{u}
  · intro U hU
    letI := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    refine ⟨?_, fun n d => inferInstance⟩
    let p := (g₀.app U).hom
    let d : Γ(X₀, U) →ₗ[Γ(X₀, U)] Sections F₀' U :=
      { toFun := p
        map_add' := p.map_add
        map_smul' := p.map_mul }
    exact Module.Finite.of_surjective d (g₀.app_surjective U hU)

private def affineCokernelIso {D : CommRingCat.{u}} {M N P : (Spec D).Modules}
    (d : M ⟶ N) (q : N ⟶ P) (hdq : d ≫ q = 0)
    [hm : IsIso (M.fromTildeΓ (R := D))] [hn : IsIso (N.fromTildeΓ (R := D))]
    [hp : IsIso (P.fromTildeΓ (R := D))]
    (h : Function.Exact (onTop d) (onTop q)) (hq : Function.Surjective (onTop q)) :
    cokernel d ≅ P := by
  let G := moduleSpecΓFunctor (R := D)
  let L := tilde.functor D
  let t := Scheme.Modules.fromTildeΓNatTrans (R := D)
  have hc := ModuleCat.isColimitCokernelCofork (G.map d) (G.map q) h hq
  have hl := CokernelCofork.mapIsColimit _ hc L
  let em : L.obj (G.obj M) ≅ M := @asIso _ _ _ _ (t.app M) hm
  let en : L.obj (G.obj N) ≅ N := @asIso _ _ _ _ (t.app N) hn
  let ep : L.obj (G.obj P) ≅ P := @asIso _ _ _ _ (t.app P) hp
  have h₁ : em.hom ≫ d = L.map (G.map d) ≫ en.hom := by
    exact (t.naturality d).symm
  have h₂ : en.hom ≫ q = L.map (G.map q) ≫ ep.hom := by
    exact (t.naturality q).symm
  have ht := IsCokernel.ofIso (f := L.map (G.map d)) hl
    (CokernelCofork.ofπ q hdq) em en ep h₁ h₂
  exact (colimit.isColimit (parallelPair d (0 : M ⟶ N))).coconePointUniqueUpToIso ht

private def q₀ : structureSheaf X₀.{u} ⟶ F₀'.{u} :=
  SheafOfModules.unitToPushforwardObjUnit g₀.toRingCatSheafHom

private theorem appTop_g₀ (b : Γ(X₀.{u}, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of T.{u})).hom (g₀.appTop b) =
      rToT ((Scheme.ΓSpecIso (CommRingCat.of R.{u})).hom b) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom rToT)) b

private theorem q₀_exact : Function.Exact (onTop (mult e₀.{u})) (onTop q₀.{u}) := by
  change ∀ b : Γ(X₀.{u}, ⊤), g₀.appTop b = 0 ↔
    ∃ a : Γ(X₀.{u}, ⊤), onTop (mult e₀) a = b
  intro b
  let ER := (Scheme.ΓSpecIso (CommRingCat.of R.{u})).commRingCatIsoToRingEquiv
  let ET := (Scheme.ΓSpecIso (CommRingCat.of T.{u})).commRingCatIsoToRingEquiv
  have he : ER e₀.{u} = e := ER.apply_symm_apply _
  rw [← ET.injective.eq_iff, ET.map_zero]
  change (Scheme.ΓSpecIso _).hom (g₀.appTop b) = 0 ↔ _
  rw [appTop_g₀]
  change ER b ∈ RingHom.ker rToT ↔ _
  rw [rToT_ker, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨ER.symm a, ER.injective ?_⟩
    rw [mult_onTop, map_mul, he, ER.apply_symm_apply]
    exact (mul_comm a e).trans ha.symm
  · rintro ⟨a, ha⟩
    refine ⟨ER a, ?_⟩
    rw [← ha, mult_onTop, map_mul, he, mul_comm]

private theorem q₀_surj : Function.Surjective (onTop q₀.{u}) := by
  intro b
  change Γ(G₀.{u}, ⊤) at b
  let ER := (Scheme.ΓSpecIso (CommRingCat.of R.{u})).commRingCatIsoToRingEquiv
  let ET := (Scheme.ΓSpecIso (CommRingCat.of T.{u})).commRingCatIsoToRingEquiv
  obtain ⟨a, ha⟩ := rToT_surjective (ET b)
  refine ⟨ER.symm a, ET.injective ?_⟩
  change (Scheme.ΓSpecIso _).hom (g₀.appTop (ER.symm a)) = ET b
  rw [appTop_g₀]
  exact (congrArg rToT (ER.apply_symm_apply a)).trans ha

private def F₀_iso : F₀.{u} ≅ F₀'.{u} := by
  letI := F₀'_fromTilde.{u}
  letI := unit_fromTilde (CommRingCat.of R.{u})
  have h : mult e₀.{u} ≫ q₀.{u} = 0 :=
    atOne_injective _ ((q₀_exact.{u}.apply_apply_eq_zero _).trans (atOne_zero _).symm)
  exact affineCokernelIso (D := CommRingCat.of R.{u}) (mult e₀.{u}) q₀ h q₀_exact q₀_surj

private def evalIso {X : Scheme.{u}} {M N : X.Modules} (i : M ≅ N) (U : X.Opens) :
    Sections M U ≃ₗ[Γ(X, U)] Sections N U :=
  ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso i).toLinearEquiv

private theorem coherent_F₀ : IsCoherent F₀.{u} := by
  obtain ⟨hq, hf⟩ := coherent_F₀'.{u}
  refine ⟨(SheafOfModules.isQuasicoherent X₀.{u}.ringCatSheaf).prop_of_iso F₀_iso.{u}.symm hq, ?_⟩
  intro U hU
  letI : IsNoetherianRing R.{u} := R_noetherian
  letI : IsLocallyNoetherian X₀.{u} := inferInstance
  letI := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI := (hf U hU).1
  exact ⟨Module.Finite.of_surjective (evalIso F₀_iso.symm U).toLinearMap
    (evalIso F₀_iso.symm U).surjective, fun n d => inferInstance⟩

private theorem flat_F₀' : IsRelativelyFlat f₀.{u} F₀'.{u} := by
  intro U V hU hV h
  letI := g₀_comp_flat.{u}
  have hw : g₀.{u} ⁻¹ᵁ U ≤ (g₀ ≫ f₀) ⁻¹ᵁ V :=
    (Opens.map g₀.base).monotone h
  have hf := (g₀ ≫ f₀).flat_appLE hV (hU.preimage g₀) hw
  rw [← Scheme.Hom.appLE_comp_appLE g₀ f₀ V U (g₀ ⁻¹ᵁ U) h le_rfl,
    ← Scheme.Hom.app_eq_appLE] at hf
  exact hf

private theorem flat_F₀ : IsRelativelyFlat f₀.{u} F₀.{u} := by
  intro U V hU hV h
  let p := (f₀.appLE V U h).hom
  letI := Module.compHom (Sections F₀ U) p
  letI := Module.compHom (Sections F₀' U) p
  letI : Module.Flat Γ(C₀, V) (Sections F₀' U) := flat_F₀'.{u} U V hU hV h
  let i := evalIso F₀_iso.{u} U
  let e : Sections F₀ U ≃ₗ[Γ(C₀, V)] Sections F₀' U :=
    { i.toAddEquiv with
      map_smul' := fun a b => i.map_smul (p a) b }
  exact Module.Flat.of_linearEquiv e

private abbrev Y₀ := f₀.{u}.fiber t₀.{u}
private abbrev j₀ : Y₀.{u} ⟶ X₀ := f₀.{u}.fiberι t₀.{u}


private abbrev z₀ : Spec (CommRingCat.of k.{u}) ⟶ C₀.{u} :=
  Spec.map (CommRingCat.ofHom eval₀)

private def residueDesc : C₀.{u}.residueField t₀ ⟶ CommRingCat.of k.{u} :=
  @Scheme.descResidueField k.{u} inferInstance C₀.{u} t₀.{u}
    (Scheme.stalkClosedPointTo (R := CommRingCat.of k.{u}) z₀.{u})
    (Scheme.isLocalHom_stalkClosedPointTo (R := CommRingCat.of k.{u}) z₀.{u})

private theorem residueDesc_spec :
    Spec.map residueDesc.{u} ≫ C₀.fromSpecResidueField t₀ = z₀ :=
  Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k.{u} C₀.{u} z₀.{u}

private theorem residueDesc_iso : IsIso residueDesc.{u} := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨residueDesc.hom.injective, ?_⟩
  let K := Scheme.ΓSpecIso (CommRingCat.of k.{u})
  let P := Scheme.ΓSpecIso (CommRingCat.of (Polynomial k.{u}))
  let L := Scheme.ΓSpecIso (C₀.{u}.residueField t₀)
  have h : Function.Surjective z₀.{u}.appTop := by
    intro b
    obtain ⟨a, ha⟩ := eval₀_surj (K.hom b)
    refine ⟨P.inv a, K.commRingCatIsoToRingEquiv.injective ?_⟩
    have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom eval₀)) (P.inv a)
    exact hn.trans ((congrArg eval₀ (ConcreteCategory.congr_hom P.inv_hom_id a)).trans ha)
  intro b
  obtain ⟨a, ha⟩ := h (K.inv b)
  have eq := congrArg Scheme.Hom.appTop residueDesc_spec.{u}
  rw [Scheme.Hom.comp_appTop] at eq
  let c := (C₀.fromSpecResidueField t₀).appTop a
  refine ⟨L.hom c, ?_⟩
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality residueDesc) c).symm.trans
    ((congrArg (fun r => K.hom r) ((ConcreteCategory.congr_hom eq a).trans ha)).trans
      (ConcreteCategory.congr_hom K.inv_hom_id b))

private abbrev kToS : k.{u} →+* S.{u} := TrivSqZeroExt.inlHom k (k × k)

private theorem fibreSquare :
    (CommRingCat.ofHom polyToR.{u}) ≫ (CommRingCat.ofHom rToS) =
      (CommRingCat.ofHom eval₀) ≫ (CommRingCat.ofHom kToS) := by
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change (rToS.comp polyToR) (Polynomial.C a) = (kToS.comp eval₀) (Polynomial.C a)
    apply TrivSqZeroExt.ext
    · change PowerSeries.constantCoeff (↑(Polynomial.C a : Polynomial k) : A) = Polynomial.eval 0 (Polynomial.C a)
      rw [Polynomial.coe_C, PowerSeries.constantCoeff_C, Polynomial.eval_C]
    · exact Prod.ext PowerSeries.constantCoeff_zero rfl
  · change (rToS.comp polyToR) Polynomial.X = (kToS.comp eval₀) Polynomial.X
    apply TrivSqZeroExt.ext
    · change PowerSeries.constantCoeff (↑(Polynomial.X : Polynomial k) : A) = Polynomial.eval 0 Polynomial.X
      rw [Polynomial.coe_X, PowerSeries.constantCoeff_X, Polynomial.eval_X]
    · exact Prod.ext PowerSeries.constantCoeff_zero rfl

private theorem polyToR_X : polyToR.{u} Polynomial.X = s := by
  change TrivSqZeroExt.inl (↑(Polynomial.X : Polynomial k) : A) = _
  rw [Polynomial.coe_X]
  rfl

private theorem fibrePushout :
    IsPushout (CommRingCat.ofHom polyToR.{u}) (CommRingCat.ofHom eval₀)
      (CommRingCat.ofHom rToS) (CommRingCat.ofHom kToS) := by
  let lift (P : PushoutCocone (CommRingCat.ofHom polyToR.{u}) (CommRingCat.ofHom eval₀)) :
      { l : R →+* P.pt // RingHom.ker rToS ≤ RingHom.ker l } := by
    refine ⟨P.inl.hom, ?_⟩
    rw [rToS_ker, Ideal.span_le]
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    change s ∈ RingHom.ker P.inl.hom
    rw [RingHom.mem_ker, ← polyToR_X]
    have h := ConcreteCategory.congr_hom P.condition Polynomial.X
    change P.inl.hom (polyToR _) = P.inr.hom (eval₀ _) at h
    rw [h, show eval₀ Polynomial.X = 0 from Polynomial.eval_X, map_zero]
  let m (P : PushoutCocone (CommRingCat.ofHom polyToR.{u}) (CommRingCat.ofHom eval₀)) :=
    CommRingCat.ofHom (rToS.liftOfSurjective rToS_surjective (lift P))
  have hl P : (CommRingCat.ofHom rToS) ≫ m P = P.inl :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp rToS rToS_surjective (lift P))
  refine ⟨⟨fibreSquare⟩, ⟨PushoutCocone.IsColimit.mk _ m hl ?_ ?_⟩⟩
  · intro P
    apply ConcreteCategory.hom_ext
    intro b
    obtain ⟨a, rfl⟩ := eval₀_surj b
    have h := ConcreteCategory.congr_hom fibreSquare.{u} a
    change rToS (polyToR a) = kToS (eval₀ a) at h
    change m P (kToS (eval₀ a)) = P.inr (eval₀ a)
    rw [← h]
    exact (ConcreteCategory.congr_hom (hl P) (polyToR a)).trans
      (ConcreteCategory.congr_hom P.condition a)
  · intro P m' hm _
    apply ConcreteCategory.hom_ext
    intro b
    obtain ⟨a, rfl⟩ := rToS_surjective b
    exact (ConcreteCategory.congr_hom hm a).trans (ConcreteCategory.congr_hom (hl P) a).symm

private def fibreIso : Xₛ.{u} ≅ Y₀ := by
  letI := residueDesc_iso.{u}
  let e := asIso (Spec.map residueDesc.{u})
  let p := Spec.map (CommRingCat.ofHom kToS.{u})
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ fibrePushout.{u}
  have hq : IsPullback iₛ (p ≫ e.hom) f₀ (C₀.fromSpecResidueField t₀) :=
    hp.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by change p ≫ e.hom = _; simp) (by simp)
      (by change z₀.{u} ≫ 𝟙 _ = Spec.map residueDesc.{u} ≫ _; rw [Category.comp_id, residueDesc_spec])
  exact hq.isoPullback

private theorem fibreIso_fst : fibreIso.{u}.hom ≫ j₀ = iₛ := by
  unfold fibreIso
  exact IsPullback.isoPullback_hom_fst _

private theorem fibre_geometry :
    ∃ (x : Y₀.{u}) (E : Γ(Y₀.{u}, ⊤) ≃+* S.{u}),
      (∀ U : Y₀.{u}.Opens, x ∈ U → U = ⊤) ∧
      (∀ U : Y₀.{u}.Opens, U = ⊤ ∨ U = ⊥) ∧
      (∀ U : X₀.{u}.Opens, U = ⊤ ∨ j₀.{u} ⁻¹ᵁ U = ⊥) ∧
      E (j₀.{u}.appTop e₀.{u}) = rToS.{u} e := by
  let e : Xₛ.{u} ≅ Y₀ := fibreIso
  let x : Y₀.{u} := e.hom closedₛ
  let E := (Scheme.Γ.mapIso e.op ≪≫ Scheme.ΓSpecIso (CommRingCat.of S.{u})).commRingCatIsoToRingEquiv
  letI : Subsingleton Xₛ.{u} := Xₛ_subsingleton
  have hy (y : Y₀.{u}) : y = x := by
    have hh : e.inv y = closedₛ := Subsingleton.elim _ _
    have eq := ConcreteCategory.congr_hom
      (congrArg (fun f : Y₀.{u} ⟶ Y₀.{u} => f.base) e.inv_hom_id) y
    change e.hom (e.inv y) = y at eq
    rw [hh] at eq
    exact eq.symm
  have hx (U : Y₀.{u}.Opens) (h : x ∈ U) : U = ⊤ := by
    apply top_unique
    intro y _
    rw [hy y]
    exact h
  refine ⟨x, E, hx, ?_, ?_, ?_⟩
  · intro U
    by_cases h : x ∈ U
    · exact Or.inl (hx U h)
    · refine Or.inr (le_antisymm ?_ bot_le)
      intro y h'
      exact (h (hy y ▸ h')).elim
  · intro U
    by_cases h : closed₀.{u} ∈ U
    · exact Or.inl (closed₀_mem U h)
    · refine Or.inr (le_antisymm ?_ bot_le)
      intro y h'
      change j₀ y ∈ U at h'
      rw [hy y] at h'
      have heq : j₀ x = iₛ closedₛ :=
        ConcreteCategory.congr_hom
          (congrArg (fun f : Xₛ.{u} ⟶ X₀.{u} => f.base) fibreIso_fst) closedₛ
      rw [heq, iₛ_apply] at h'
      exact (h h').elim
  · have eq : j₀.appTop ≫ e.hom.appTop = iₛ.{u}.appTop :=
      (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop fibreIso_fst)
    change (e.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S.{u})).hom) (j₀.appTop e₀) = _
    have hc := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ ≫ (Scheme.ΓSpecIso (CommRingCat.of S.{u})).hom) eq) e₀
    change _ = _ at hc
    refine hc.trans ?_
    have en := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom rToS.{u})) e₀
    exact en.trans (congrArg rToS
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv_hom_id _))

set_option maxHeartbeats 600000 in
private theorem pullback_cyclic {X Y : Scheme.{u}} (g : Y ⟶ X) (a : Γ(X, ⊤)) :
    Nonempty ((Scheme.Modules.pullback g).obj (cokernel (mult a)) ≅
      cokernel (mult (g.appTop a))) := by
  let F := Opens.map g.base
  letI : PreservesLimit (Functor.empty.{0} X.Opens) F := by
    apply preservesTerminal_of_iso F
    refine F.mapIso ((Preorder.isTerminalTop X.Opens).uniqueUpToIso terminalIsTerminal).symm ≪≫ ?_
    exact eqToIso (show F.obj (⊤ : X.Opens) = ⊤ from g.preimage_top) ≪≫
      (Preorder.isTerminalTop Y.Opens).uniqueUpToIso terminalIsTerminal
  letI : F.Final := inferInstance
  let phi := g.toRingCatSheafHom
  letI : (SheafOfModules.pushforward.{u} phi).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward g).IsRightAdjoint)
  let L := Scheme.Modules.pullback g
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let m : L.obj (structureSheaf X) ⟶ structureSheaf Y :=
    SheafOfModules.pullbackObjUnitToUnit phi
  letI : IsIso m := by
    letI : (Opens.map g.base).Final := inferInstanceAs F.Final
    exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := F) phi
  let p : structureSheaf X ⟶ (Scheme.Modules.pushforward g).obj (structureSheaf Y) :=
    SheafOfModules.unitToPushforwardObjUnit phi
  have hp : adj.homEquiv _ _ m = p :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit phi
  have hcomm : L.map (mult a) ≫ m = m ≫ mult (g.appTop a) := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, hp]
    apply atOne_injective
    rw [mult_comp_atOne]
    change (g.appTop a : Γ(Y, ⊤)) * g.appTop (1 : Γ(X, ⊤)) =
      onTop (mult (g.appTop a)) (g.appTop (1 : Γ(X, ⊤)))
    rw [mult_onTop, map_one, mul_one, one_mul]
  letI : L.PreservesZeroMorphisms := inferInstance
  exact ⟨PreservesCokernel.iso L (mult a) ≪≫
    cokernel.mapIso _ _ (asIso m) (asIso m) hcomm⟩

private theorem pullback_F₀ :
    Nonempty ((Scheme.Modules.pullback j₀.{u}).obj F₀.{u} ≅ cokernel (mult (j₀.{u}.appTop e₀.{u}))) :=
  pullback_cyclic j₀.{u} e₀.{u}

private theorem witness_contradiction
    (h : Nonempty ((Scheme.Modules.pullback j₀.{u}).obj (extOne F₀) ≅
      extOne ((Scheme.Modules.pullback j₀.{u}).obj F₀))) : False := by
  obtain ⟨x, E, hx, hOpen, hPre, hE⟩ := fibre_geometry.{u}
  obtain ⟨i⟩ := pullback_F₀.{u}
  let a : Γ(Y₀, ⊤) := j₀.appTop e₀
  let r : Γ(Y₀, ⊤) := E.symm v
  have hr : ∀ b, b * a = 0 → b * r = 0 := by
    intro b hb
    apply E.injective
    rw [E.map_mul, E.map_zero, show E r = v from E.apply_symm_apply v]
    apply (fibre_obstruction.{u}).1
    change E a = rToS e at hE
    rw [← hE, ← E.map_mul, hb, E.map_zero]
  have hr' : ¬ ∃ b, a * b = r := by
    rintro ⟨b, hb⟩
    apply (fibre_obstruction.{u}).2
    refine ⟨E b, ?_⟩
    change E a = rToS e at hE
    rw [← hE, ← E.map_mul, hb]
    exact E.apply_symm_apply v
  letI : EnoughInjectives X₀.{u}.Modules :=
    inferInstanceAs (EnoughInjectives (SheafOfModules X₀.ringCatSheaf))
  letI : EnoughInjectives Y₀.{u}.Modules :=
    inferInstanceAs (EnoughInjectives (SheafOfModules Y₀.ringCatSheaf))
  have hU : Subsingleton (Sections (extOne F₀) ⊤) :=
    extUpper closed₀ closed₀_mem e₀ annihilator_twice_X₀ (Injective.ι (structureSheaf X₀))
  have hL : ¬ Subsingleton (Sections (extOne ((Scheme.Modules.pullback j₀).obj F₀)) ⊤) :=
    extLower x hx hOpen a r hr hr' (Injective.ι (structureSheaf Y₀)) _ i
  obtain ⟨iso⟩ := h
  apply hL
  have hz := (zeroPullback j₀ (extOne F₀) hU hPre).of_iso iso.symm
  let G := topSections Y₀ ⋙ forget₂ (ModuleCat Γ(Y₀, ⊤)) AddCommGrpCat
  letI : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (G.map_isZero hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320728.main) := by
  intro H
  exact witness_contradiction (@H k _ X₀ C₀ c₀ c₀_smooth inferInstance inferInstance
    f₀ t₀ F₀ t₀_closed coherent_F₀ flat_F₀)
