import OMAStatements.S_mo_331973
import Mathlib

namespace OMA.S_mo_331973

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf

section Gluing

universe u v w

variable {X : TopCat.{w}} {A : Type u} [Category.{v} A]
variable {FA : A → A → Type*} {CA : A → Type*}
variable [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]

private def restrict (F : TopCat.Presheaf A X) {V W : Opens X} (h : V ≤ W)
    (s : ToType (F.obj (op W))) : ToType (F.obj (op V)) :=
  F.map (homOfLE h).op s

private theorem restrict_refl (F : TopCat.Presheaf A X) (V : Opens X)
    (s : ToType (F.obj (op V))) : restrict F le_rfl s = s := by
  unfold restrict
  have he : (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [he, F.map_id, ConcreteCategory.id_apply]

private theorem restrict_comp (F : TopCat.Presheaf A X) {U V W : Opens X}
    (h : U ≤ V) (k : V ≤ W) (s : ToType (F.obj (op W))) :
    restrict F h (restrict F k s) = restrict F (h.trans k) s := by
  change F.map (homOfLE h).op (F.map (homOfLE k).op s) = _
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

private theorem pairwise_gluing {F : TopCat.Presheaf (Type v) X} {ι : Type w} (U : ι → Opens X) :
    Nonempty (IsLimit (F.mapCone (Pairwise.cocone U).op)) ↔
      ∀ sf : ∀ i, F.obj (op (U i)), IsCompatible F U sf →
        ∃! s : F.obj (op (iSup U)), IsGluing F U sf s := by
  rw [Types.isLimit_iff]
  constructor
  · intro h sf hsf
    simp_rw [isGluing_iff_pairwise]
    exact h _ hsf.sectionPairwise.prop
  · intro h s hs
    have hc : IsCompatible F U (fun i ↦ s (op (Pairwise.single i))) := by
      intro i j
      exact (hs (op (Pairwise.Hom.left i j))).trans (hs (op (Pairwise.Hom.right i j))).symm
    have he : objPairwiseOfFamily (fun i ↦ s (op (Pairwise.single i))) = s := by
      funext i
      rcases i with ⟨i | ⟨i, j⟩⟩
      · rfl
      · exact hs (op (Pairwise.Hom.left i j))
    refine (existsUnique_congr fun t => ?_).mp (h _ hc)
    exact (isGluing_iff_pairwise (F := F) (U := U)
      (sf := fun i ↦ s (op (Pairwise.single i))) (s := t)).trans
        ⟨fun ht i => (ht i).trans (congrFun he i),
          fun ht i => (ht i).trans (congrFun he i).symm⟩

variable [HasLimitsOfSize.{w, w} A] [(forget A).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget A)]

private theorem weak_iff_gluing (F : TopCat.Presheaf A X) :
    Weak X A F ↔
      ∀ ⦃ι : Type w⦄ (U : ι → Opens X), iSup U = ⊤ →
        ∀ sf : ∀ i, ToType (F.obj (op (U i))), IsCompatible F U sf →
          ∃! s : ToType (F.obj (op (⊤ : Opens X))), ∀ i, restrict F le_top s = sf i := by
  unfold Weak
  apply forall_congr'
  intro ι
  apply forall_congr'
  intro U
  apply forall_congr'
  intro hU
  have hFork :
      Nonempty (IsLimit (SheafConditionEqualizerProducts.fork F U)) ↔
        Nonempty (IsLimit (F.mapCone (Pairwise.cocone U).op)) :=
    ⟨fun ⟨h⟩ => ⟨SheafConditionPairwiseIntersections.isLimitMapConeOfIsLimitSheafConditionFork F U h⟩,
      fun ⟨h⟩ => ⟨SheafConditionPairwiseIntersections.isLimitSheafConditionForkOfIsLimitMapCone F U h⟩⟩
  let G : TopCat.Presheaf (Type _) X := F ⋙ forget A
  have hForget : Nonempty (IsLimit (F.mapCone (Pairwise.cocone U).op)) ↔
      Nonempty (IsLimit (G.mapCone (Pairwise.cocone U).op)) := by
    constructor
    · rintro ⟨h⟩
      exact ⟨isLimitOfPreserves (forget A) h⟩
    · rintro ⟨h⟩
      have := reflectsLimit_of_reflectsIsomorphisms ((Pairwise.diagram U).op ⋙ F) (forget A)
      exact ⟨isLimitOfReflects (forget A) h⟩
  rw [hFork, hForget, pairwise_gluing]
  apply forall_congr'
  intro sf
  change (IsCompatible F U sf → _) ↔ (IsCompatible F U sf → _)
  apply forall_congr'
  intro _
  let e : ToType (F.obj (op (iSup U))) ≃ ToType (F.obj (op (⊤ : Opens X))) :=
    { toFun := restrict F hU.ge
      invFun := restrict F hU.le
      left_inv := fun s => (restrict_comp F hU.le hU.ge s).trans (restrict_refl F _ s)
      right_inv := fun s => (restrict_comp F hU.ge hU.le s).trans (restrict_refl F _ s) }
  apply e.existsUnique_congr
  intro s
  change (∀ i, restrict F (le_iSup U i) s = sf i) ↔
    (∀ i, restrict F le_top (restrict F hU.ge s) = sf i)
  simp only [restrict_comp F le_top hU.ge]

private theorem weak_separated {F : TopCat.Presheaf A X} (hF : Weak X A F)
    {ι : Type w} (U : ι → Opens X) (hU : iSup U = ⊤)
    (s t : ToType (F.obj (op (⊤ : Opens X))))
    (h : ∀ i, restrict F (le_top : U i ≤ ⊤) s = restrict F (le_top : U i ≤ ⊤) t) : s = t := by
  have hc : IsCompatible F U (fun i => restrict F le_top s) := by
    intro i j
    change restrict F inf_le_left (restrict F le_top s) =
      restrict F inf_le_right (restrict F le_top s)
    rw [restrict_comp, restrict_comp]
  obtain ⟨glued, _, uniq⟩ := (weak_iff_gluing F).mp hF U hU _ hc
  exact (uniq s (fun _ => rfl)).trans (uniq t (fun i => (h i).symm)).symm

end Gluing

private def single (i : Fin 3) : Opens Three :=
  ⟨{i}, isOpen_discrete _⟩

private def pair (i : Fin 3) : Opens Three :=
  ⟨{j | j ≠ i}, isOpen_discrete _⟩

private theorem mem_single (i j : Fin 3) : j ∈ single i ↔ j = i := Iff.rfl
private theorem mem_pair (i j : Fin 3) : j ∈ pair i ↔ j ≠ i := Iff.rfl

private theorem iSup_single : iSup single = ⊤ := by
  apply top_unique
  intro i _
  exact Opens.mem_iSup.mpr ⟨i, (mem_single i i).mpr rfl⟩

private theorem iSup_pair : iSup pair = ⊤ := by
  apply top_unique
  intro i _
  obtain ⟨j, hj⟩ := exists_ne i
  exact Opens.mem_iSup.mpr ⟨j, (mem_pair j i).mpr (Ne.symm hj)⟩

private theorem pair_ne_top (i : Fin 3) : pair i ≠ ⊤ := by
  intro h
  have hi : i ∈ pair i := h.symm ▸ Opens.mem_top i
  exact (mem_pair i i).mp hi rfl

private theorem single_lt_pair {i j : Fin 3} (h : i ≠ j) : single i < pair j := by
  apply lt_of_le_of_ne
  · intro k hk
    exact (mem_pair j k).mpr (((mem_single i k).mp hk).trans_ne h)
  · have third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hki, hkj⟩ := third i j h
    intro he
    have hk : k ∈ single i := he.symm ▸ (mem_pair j k).mpr hkj
    exact hki ((mem_single i k).mp hk)

private theorem inf_pair_lt_left {i j : Fin 3} (h : i ≠ j) : pair i ⊓ pair j < pair i := by
  apply lt_of_le_of_ne inf_le_left
  intro e
  have hj : j ∈ pair i ⊓ pair j := e.symm ▸ (mem_pair i j).mpr h.symm
  exact (mem_pair j j).mp hj.2 rfl

private abbrev WS := (Weak Three (Type 0)).FullSubcategory

private def repr (U : Opens Three) : WS :=
  ⟨yoneda.obj U, by
    apply (weak_iff_gluing (yoneda.obj U)).mpr
    intro ι V hV sf _
    have hu : (⊤ : Opens Three) ≤ U := hV ▸ iSup_le (fun i => (sf i).le)
    refine ⟨homOfLE hu, ?_, ?_⟩
    · intro i
      exact Subsingleton.elim (α := V i ⟶ U) _ _
    · intro _ _
      exact Subsingleton.elim (α := (⊤ : Opens Three) ⟶ U) _ _⟩

private def reprMap {U V : Opens Three} (h : U ≤ V) : repr U ⟶ repr V :=
  ObjectProperty.homMk (yoneda.map (homOfLE h))

private def sectionAt {U : Opens Three} {F : WS} (f : repr U ⟶ F) : F.obj.obj (op U) :=
  yonedaEquiv f.hom

private theorem sectionAt_injective {U : Opens Three} {F : WS} :
    Function.Injective (@sectionAt U F) :=
  fun _ _ h => InducedCategory.hom_ext (yonedaEquiv.injective h)

private theorem restrict_sectionAt {U V : Opens Three} {F : WS} (h : U ≤ V)
    (f : repr V ⟶ F) : restrict F.obj h (sectionAt f) = sectionAt (reprMap h ≫ f) :=
  yonedaEquiv_naturality f.hom (homOfLE h)

private def properSieve (V : Opens Three) : Sieve V where
  arrows U _ := U < V
  downward_closed h g := g.le.trans_lt h

private def properSub (V : Opens Three) (hV : V ≠ ⊤) : WS :=
  ⟨(properSieve V).functor, by
    apply (weak_iff_gluing (properSieve V).functor).mpr
    intro ι U hU sf _
    have h : iSup U ≤ V := iSup_le fun i => (sf i).1.le
    rw [hU] at h
    exact (hV (top_unique h)).elim⟩

private def properIncl (V : Opens Three) (hV : V ≠ ⊤) : properSub V hV ⟶ repr V :=
  ObjectProperty.homMk (properSieve V).functorInclusion

private instance (V : Opens Three) (hV : V ≠ ⊤) : Mono (properIncl V hV) := by
  apply (Weak Three (Type 0)).ι.mono_of_mono_map
  change Mono ((properSieve V).functorInclusion)
  infer_instance

private def factorProper {U V : Opens Three} (hV : V ≠ ⊤) (h : U < V) :
    repr U ⟶ properSub V hV :=
  ObjectProperty.homMk ((properSieve V).toFunctor (homOfLE h.le) h)

private theorem factorProper_comp {U V : Opens Three} (hV : V ≠ ⊤) (h : U < V) :
    factorProper hV h ≫ properIncl V hV = reprMap h.le := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext Z
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := Z.unop ⟶ V) _ _

private def truthSection (c : Subobject.Classifier WS) (U : Opens Three) : c.Ω.obj.obj (op U) :=
  sectionAt (c.χ₀ (repr U) ≫ c.truth)

private theorem truth_restrict (c : Subobject.Classifier WS) {U V : Opens Three} (h : U ≤ V) :
    restrict c.Ω.obj h (truthSection c V) = truthSection c U := by
  rw [truthSection, restrict_sectionAt, ← Category.assoc]
  congr 2
  exact Subsingleton.elim (reprMap h ≫ c.χ₀ (repr V)) (c.χ₀ (repr U))

private def pairSection (c : Subobject.Classifier WS) (i : Fin 3) :
    c.Ω.obj.obj (op (pair i)) :=
  sectionAt (c.χ (properIncl (pair i) (pair_ne_top i)))

private theorem pair_restrict (c : Subobject.Classifier WS) {U : Opens Three} {i : Fin 3}
    (h : U < pair i) :
    restrict c.Ω.obj h.le (pairSection c i) = truthSection c U := by
  let m := properIncl (pair i) (pair_ne_top i)
  change restrict c.Ω.obj h.le (sectionAt (c.χ m)) = _
  rw [restrict_sectionAt, ← factorProper_comp (pair_ne_top i) h, Category.assoc,
    (c.isPullback m).w, ← Category.assoc]
  exact congrArg (fun f => sectionAt (f ≫ c.truth))
    (Subsingleton.elim (factorProper (pair_ne_top i) h ≫ c.χ₀ (properSub _ (pair_ne_top i)))
      (c.χ₀ (repr U)))

private theorem no_classifier : ¬ HasSubobjectClassifier WS := by
  rintro ⟨⟨c⟩⟩
  have hc : IsCompatible c.Ω.obj pair (pairSection c) := by
    intro i j
    by_cases e : i = j
    · subst j
      rfl
    · change restrict c.Ω.obj inf_le_left (pairSection c i) =
        restrict c.Ω.obj inf_le_right (pairSection c j)
      have hr : pair i ⊓ pair j < pair j := by
        rw [inf_comm]
        exact inf_pair_lt_left (Ne.symm e)
      rw [pair_restrict c (inf_pair_lt_left e), pair_restrict c hr]
  obtain ⟨s, hs, _⟩ := (weak_iff_gluing c.Ω.obj).mp c.Ω.property pair iSup_pair _ hc
  -- The global section has the same restriction as truth on every singleton.
  have htruth : s = truthSection c ⊤ := by
    apply weak_separated c.Ω.property single iSup_single
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    have h := single_lt_pair (Ne.symm hj)
    rw [← restrict_comp c.Ω.obj h.le le_top s, hs j, pair_restrict c h, truth_restrict]
  let m := properIncl (pair 0) (pair_ne_top 0)
  have hm : c.χ m = c.χ₀ (repr (pair 0)) ≫ c.truth := by
    apply sectionAt_injective
    change pairSection c 0 = truthSection c (pair 0)
    rw [← hs 0, htruth, truth_restrict]
  have hw : 𝟙 (repr (pair 0)) ≫ c.χ m = c.χ₀ (repr (pair 0)) ≫ c.truth := by
    simpa only [Category.id_comp] using hm
  let f := (c.isPullback m).lift (𝟙 (repr (pair 0))) (c.χ₀ (repr (pair 0))) hw
  exact lt_irrefl _ ((sectionAt f).2)

private abbrev WA := (Weak Three AddCommGrpCat.{0}).FullSubcategory

private def twoCover : Bool → Opens Three
  | false => single 2
  | true => pair 2

private theorem iSup_twoCover : iSup twoCover = ⊤ := by
  apply top_unique
  intro i _
  apply Opens.mem_iSup.mpr
  by_cases h : i = 2
  · exact ⟨false, (mem_single 2 i).mpr h⟩
  · exact ⟨true, (mem_pair 2 i).mpr h⟩

private theorem pair_inf_single : pair 2 ⊓ single 2 = ⊥ := by
  apply bot_unique
  intro i hi
  exact ((mem_pair 2 i).mp hi.1 ((mem_single 2 i).mp hi.2)).elim

private theorem restrict_zero (H : TopCat.Presheaf AddCommGrpCat.{0} Three) {U V : Opens Three}
    (h : U ≤ V) : restrict H h 0 = 0 :=
  (H.map (homOfLE h).op).hom.map_zero

private theorem restrict_sub (H : TopCat.Presheaf AddCommGrpCat.{0} Three) {U V : Opens Three}
    (h : U ≤ V) (x y : ToType (H.obj (op V))) :
    restrict H h (x - y) = restrict H h x - restrict H h y :=
  (H.map (homOfLE h).op).hom.map_sub x y

private theorem single_zero_lt : single 0 < pair 2 := single_lt_pair (by decide)
private theorem single_one_lt : single 1 < pair 2 := single_lt_pair (by decide)

private theorem pair_eq_zero {H : WA} (d : ToType (H.obj.obj (op (pair 2))))
    (h₀ : restrict H.obj single_zero_lt.le d = 0) (h₁ : restrict H.obj single_one_lt.le d = 0) :
    d = 0 := by
  have hb : restrict H.obj (bot_le : ⊥ ≤ pair 2) d = 0 := by
    rw [← restrict_comp H.obj (bot_le : ⊥ ≤ single 0) single_zero_lt.le d, h₀, restrict_zero]
  have hl : restrict H.obj (inf_le_left : pair 2 ⊓ single 2 ≤ pair 2) d = 0 := by
    rw [← restrict_comp H.obj pair_inf_single.le (bot_le : ⊥ ≤ pair 2) d, hb, restrict_zero]
  have hr : restrict H.obj (inf_le_right : single 2 ⊓ pair 2 ≤ pair 2) d = 0 := by
    have hbot : single 2 ⊓ pair 2 ≤ ⊥ := by rw [inf_comm, pair_inf_single]
    rw [← restrict_comp H.obj hbot (bot_le : ⊥ ≤ pair 2) d, hb, restrict_zero]
  let sf (i : Bool) : ToType (H.obj.obj (op (twoCover i))) :=
    match i with
    | false => 0
    | true => d
  have hc : IsCompatible H.obj twoCover sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (restrict_zero H.obj _).trans hr.symm
    · exact hl.trans (restrict_zero H.obj _).symm
    · rfl
  -- Glue on the pair and its complement, then detect zero on the singleton cover.
  obtain ⟨s, hs, _⟩ := (weak_iff_gluing H.obj).mp H.property twoCover iSup_twoCover sf hc
  have hp : restrict H.obj (le_top : pair 2 ≤ ⊤) s = d := hs true
  have hs₀ : restrict H.obj (le_top : single 0 ≤ ⊤) s = 0 := by
    rw [← restrict_comp H.obj single_zero_lt.le le_top s, hp, h₀]
  have hs₁ : restrict H.obj (le_top : single 1 ≤ ⊤) s = 0 := by
    rw [← restrict_comp H.obj single_one_lt.le le_top s, hp, h₁]
  have hs₂ : restrict H.obj (le_top : single 2 ≤ ⊤) s = 0 := hs false
  have hz : s = 0 := by
    apply weak_separated H.property single iSup_single
    intro i
    rw [restrict_zero]
    fin_cases i
    · exact hs₀
    · exact hs₁
    · exact hs₂
  rw [hz, restrict_zero] at hp
  exact hp.symm

private theorem pair_joint_injective {H : WA} {x y : ToType (H.obj.obj (op (pair 2)))}
    (h₀ : restrict H.obj single_zero_lt.le x = restrict H.obj single_zero_lt.le y)
    (h₁ : restrict H.obj single_one_lt.le x = restrict H.obj single_one_lt.le y) : x = y := by
  apply sub_eq_zero.mp
  apply pair_eq_zero
  · rw [restrict_sub, h₀, sub_self]
  · rw [restrict_sub, h₁, sub_self]

-- The restriction maps of a supported presheaf are subgroup inclusions.
private noncomputable def supportGroup (p : Opens Three → Prop) (U : Opens Three) :
    AddSubgroup (ZMod 2) := by
  classical
  exact if p U then ⊤ else ⊥

private theorem supportGroup_le {p q : Opens Three → Prop} {U V : Opens Three}
    (h : p U → q V) : supportGroup p U ≤ supportGroup q V := by
  classical
  by_cases hp : p U
  · simp [supportGroup, hp, h hp]
  · simp [supportGroup, hp]

private theorem supportGroup_zero {p : Opens Three → Prop} {U : Opens Three}
    (h : ¬ p U) (x : supportGroup p U) : (x : ZMod 2) = 0 := by
  classical
  simpa [supportGroup, h] using x.property

private noncomputable def groupPresheaf (p : Opens Three → Prop)
    (closed : ∀ ⦃U V⦄, U ≤ V → p V → p U) : TopCat.Presheaf AddCommGrpCat.{0} Three where
  obj U := AddCommGrpCat.of (supportGroup p U.unop)
  map f := AddCommGrpCat.ofHom (AddSubgroup.inclusion (supportGroup_le (closed f.unop.le)))
  map_id U := by
    apply AddCommGrpCat.ext
    intro x
    rfl
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro x
    rfl

private theorem groupPresheaf_weak (p : Opens Three → Prop)
    (closed : ∀ ⦃U V⦄, U ≤ V → p V → p U)
    (bound : ∀ ⦃U⦄, p U → U ≤ pair 2) : Weak Three AddCommGrpCat.{0} (groupPresheaf p closed) := by
  let F := groupPresheaf p closed
  apply (weak_iff_gluing F).mpr
  intro ι U hU sf hc
  have hmem : (2 : Fin 3) ∈ iSup U := hU.symm ▸ Opens.mem_top 2
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
  have hn : ¬ p (U j) := fun hh => (mem_pair 2 2).mp (bound hh hj) rfl
  have hz (i : ι) : (show supportGroup p (U i) from sf i).val = 0 := by
    have he : (show supportGroup p (U i) from sf i).val =
        (show supportGroup p (U j) from sf j).val :=
      congrArg (fun x : supportGroup p (U i ⊓ U j) => (x : ZMod 2)) (hc i j)
    exact he.trans (supportGroup_zero hn (sf j))
  refine ⟨0, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact (hz i).symm
  · intro s hs
    apply Subtype.ext
    exact (congrArg (fun x : supportGroup p (U j) => (x : ZMod 2)) (hs j)).trans (hz j)

private abbrev smallSupport (U : Opens Three) := U < pair 2
private abbrev largeSupport (U : Opens Three) := U ≤ pair 2

private noncomputable def smallGroup : WA :=
  ⟨groupPresheaf smallSupport (fun {_ _} h hp => h.trans_lt hp),
    groupPresheaf_weak smallSupport (fun {_ _} h hp => h.trans_lt hp) (fun {_} hp => hp.le)⟩

private noncomputable def largeGroup : WA :=
  ⟨groupPresheaf largeSupport (fun {_ _} h hp => h.trans hp),
    groupPresheaf_weak largeSupport (fun {_ _} h hp => h.trans hp) (fun {_} hp => hp)⟩

private noncomputable def groupIncl : smallGroup ⟶ largeGroup :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (AddSubgroup.inclusion (supportGroup_le (fun hp => hp.le)))
      naturality := by
        intro U V f
        apply AddCommGrpCat.ext
        intro x
        rfl }

private instance : Mono groupIncl := by
  apply (Weak Three AddCommGrpCat.{0}).ι.mono_of_mono_map
  apply +allowSynthFailures NatTrans.mono_of_mono_app
  intro U
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro x y h
  exact Subtype.ext (congrArg (fun z : supportGroup largeSupport U.unop => (z : ZMod 2)) h)

private theorem restrict_naturality {F H : TopCat.Presheaf AddCommGrpCat.{0} Three} (f : F ⟶ H)
    {U V : Opens Three} (h : U ≤ V) (x : ToType (F.obj (op V))) :
    restrict H h (f.app (op V) x) = f.app (op U) (restrict F h x) :=
  (f.naturality_apply (homOfLE h).op x).symm

private instance : Epi groupIncl := by
  constructor
  intro H f g e
  have other (U : Opens Three) (hU : U ≠ pair 2) (x : ToType (largeGroup.obj.obj (op U))) :
      f.hom.app (op U) x = g.hom.app (op U) x := by
    have hle : supportGroup largeSupport U ≤ supportGroup smallSupport U :=
      supportGroup_le (fun h => lt_of_le_of_ne h hU)
    let y : ToType (smallGroup.obj.obj (op U)) := ⟨x.val, hle x.property⟩
    have he := NatTrans.congr_app (congrArg InducedCategory.Hom.hom e) (op U)
    exact ConcreteCategory.congr_hom he y
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext U
  rcases U with ⟨U⟩
  apply AddCommGrpCat.ext
  intro x
  by_cases h : U = pair 2
  · subst U
    apply pair_joint_injective (H := H)
    · rw [restrict_naturality, restrict_naturality]
      exact other _ single_zero_lt.ne _
    · rw [restrict_naturality, restrict_naturality]
      exact other _ single_one_lt.ne _
  · exact other U h x

private theorem groupIncl_not_iso : ¬ IsIso groupIncl := by
  intro hi
  have : IsIso groupIncl := hi
  have ho : IsIso (groupIncl.hom.app (op (pair 2))) := inferInstance
  have hsurj := (AddCommGrpCat.epi_iff_surjective (groupIncl.hom.app (op (pair 2)))).mp inferInstance
  let y : supportGroup largeSupport (pair 2) := ⟨1, by
    classical
    simp [supportGroup, largeSupport]⟩
  obtain ⟨x, hx⟩ := hsurj y
  let x' : supportGroup smallSupport (pair 2) := x
  have hz : x'.val = 0 := supportGroup_zero (lt_irrefl (pair 2)) x'
  have h1 : x'.val = 1 :=
    congrArg (fun z : supportGroup largeSupport (pair 2) => (z : ZMod 2)) hx
  exact one_ne_zero (h1.symm.trans hz)

-- Infer balancedness using the abelian structure before specializing to weak sheaves.
private theorem iso_of_abelian_mono_epi {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f :=
  isIso_of_mono_of_epi f

private theorem not_abelian : IsEmpty (Abelian WA) :=
  ⟨fun h => groupIncl_not_iso
    (@iso_of_abelian_mono_epi WA _ h _ _ groupIncl inferInstance inferInstance)⟩

theorem main_proof :
    ¬ HasSubobjectClassifier (Weak Three (Type 0)).FullSubcategory ∧
      IsEmpty (Abelian (Weak Three AddCommGrpCat.{0}).FullSubcategory) :=
  ⟨no_classifier, not_abelian⟩

end OMA.S_mo_331973

theorem OMA.solution : type_of% @OMA.S_mo_331973.main := OMA.S_mo_331973.main_proof
