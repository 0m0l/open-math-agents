import OMAStatements.S_mo_259996

open OMA.S_mo_259996
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

universe v u

private lemma hasSection_of_isTrivial {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [HasPullbacks C] {G : C} [GrpObj G] {U : C} {F : GBundle G U} (hF : F.IsTrivial) :
    ∃ s : U ⟶ F.obj.left, s ≫ F.obj.hom = 𝟙 U := by
  obtain ⟨e, _⟩ := hF
  refine ⟨lift (toUnit U ≫ η[G]) (𝟙 U) ≫ e.inv.left, ?_⟩
  rw [Category.assoc, Over.w e.inv]; exact lift_snd _ _

private lemma isIso_canonicalMap_of_isTrivial {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [HasPullbacks C] {G : C} [GrpObj G] {U : C} {F : GBundle G U} (hF : F.IsTrivial) :
    IsIso F.canonicalMap := by
  obtain ⟨e, he⟩ := hF
  let P := Limits.pullback F.obj.hom F.obj.hom
  let p1 : P ⟶ G := Limits.pullback.fst F.obj.hom F.obj.hom ≫ e.hom.left ≫ fst G U
  let p2 : P ⟶ G := Limits.pullback.snd F.obj.hom F.obj.hom ≫ e.hom.left ≫ fst G U
  let invMap : P ⟶ G ⊗ F.obj.left := lift (p1 * p2⁻¹) (Limits.pullback.snd F.obj.hom F.obj.hom)
  have heq : ∀ {Z : C} (m : Z ⟶ G) (x : Z ⟶ F.obj.left),
      lift m x ≫ F.mod.smul ≫ e.hom.left ≫ fst G U = m * (x ≫ e.hom.left ≫ fst G U) := by
    intro Z m x; rw [← Category.assoc F.mod.smul, ← he, Category.assoc, Category.assoc]
    have hmul : (G ◁ e.hom.left) ≫ (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ fst G U =
        fst G F.obj.left * (snd G F.obj.left ≫ e.hom.left ≫ fst G U) := by
      rw [Hom.mul_def, whiskerRight_fst, ← Category.assoc, ← Category.assoc]
      congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    calc lift m x ≫ (G ◁ e.hom.left) ≫ (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ fst G U
        = lift m x ≫ (fst G F.obj.left * (snd G F.obj.left ≫ e.hom.left ≫ fst G U)) := by rw [hmul]
      _ = m * (x ≫ e.hom.left ≫ fst G U) := by simp [MonObj.comp_mul]
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv]
      have hp1 : F.canonicalMap ≫ p1 = fst G F.obj.left * (snd G F.obj.left ≫ e.hom.left ≫ fst G U) := by
        dsimp [p1, GBundle.canonicalMap]; rw [Limits.pullback.lift_fst_assoc]
        simpa using heq (fst G F.obj.left) (snd G F.obj.left)
      have hp2 : F.canonicalMap ≫ p2 = snd G F.obj.left ≫ e.hom.left ≫ fst G U := by
        dsimp [p2, GBundle.canonicalMap]; rw [Limits.pullback.lift_snd_assoc]
      rw [hp1, hp2, mul_inv_cancel_right, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]; exact Limits.pullback.lift_snd _ _ _
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, ← cancel_mono e.hom.left]; apply CartesianMonoidalCategory.hom_ext
      · dsimp [GBundle.canonicalMap]; rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
        simpa [p1, p2] using (heq (p1 * p2⁻¹) (Limits.pullback.snd F.obj.hom F.obj.hom)).trans
          (inv_mul_cancel_right p1 p2)
      · dsimp [GBundle.canonicalMap]; have hw : e.hom.left ≫ snd G U = F.obj.hom := Over.w e.hom
        rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, Category.id_comp, hw, F.smul_hom,
          lift_snd_assoc, Category.assoc, hw, Limits.pullback.condition]
    · rw [Category.assoc, Category.id_comp]; dsimp [GBundle.canonicalMap]
      rw [Limits.pullback.lift_snd]; exact lift_snd _ _

private lemma isTrivial_of_hasSection_of_isIso {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [HasPullbacks C] {G : C} [GrpObj G] {U : C} {F : GBundle G U}
    (hs : ∃ s : U ⟶ F.obj.left, s ≫ F.obj.hom = 𝟙 U) [IsIso F.canonicalMap] : F.IsTrivial := by
  obtain ⟨s, hs⟩ := hs
  let t : F.obj.left ⟶ Limits.pullback F.obj.hom F.obj.hom := Limits.pullback.lift (𝟙 _) (F.obj.hom ≫ s) (by simp [hs])
  let homMap : F.obj.left ⟶ G ⊗ U := lift (t ≫ inv F.canonicalMap ≫ fst G F.obj.left) F.obj.hom
  let invMap : G ⊗ U ⟶ F.obj.left := lift (fst G U) (snd G U ≫ s) ≫ F.mod.smul
  have hsnd : inv F.canonicalMap ≫ snd G F.obj.left = Limits.pullback.snd F.obj.hom F.obj.hom := by
    rw [IsIso.inv_comp_eq]; exact (Limits.pullback.lift_snd _ _ _).symm
  have htsnd : t ≫ inv F.canonicalMap ≫ snd G F.obj.left = F.obj.hom ≫ s := by
    rw [hsnd, Limits.pullback.lift_snd]
  have hhi : homMap ≫ invMap = 𝟙 F.obj.left := by
    dsimp [homMap, invMap]; rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, ← htsnd]
    have hcomp : lift (t ≫ inv F.canonicalMap ≫ fst G F.obj.left)
        (t ≫ inv F.canonicalMap ≫ snd G F.obj.left) = t ≫ inv F.canonicalMap := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hcomp, Category.assoc]
    have hfst : F.mod.smul = F.canonicalMap ≫ Limits.pullback.fst F.obj.hom F.obj.hom :=
      (Limits.pullback.lift_fst _ _ _).symm
    rw [hfst, IsIso.inv_hom_id_assoc, Limits.pullback.lift_fst]
  have hinvt : invMap ≫ t = lift (fst G U) (snd G U ≫ s) ≫ F.canonicalMap := by
    apply Limits.pullback.hom_ext
    · dsimp [invMap, t, GBundle.canonicalMap]
      rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.assoc, Limits.pullback.lift_fst]
    · dsimp [invMap, GBundle.canonicalMap]
      rw [Category.assoc, Category.assoc, Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd, ← Category.assoc _ F.obj.hom s, F.smul_hom]
      calc lift (fst G U) (snd G U ≫ s) ≫ (snd G F.obj.left ≫ F.obj.hom) ≫ s
          = (lift (fst G U) (snd G U ≫ s) ≫ snd G F.obj.left) ≫ F.obj.hom ≫ s := by simp only [Category.assoc]
        _ = snd G U ≫ (s ≫ F.obj.hom) ≫ s := by rw [lift_snd]; simp only [Category.assoc]
        _ = lift (fst G U) (snd G U ≫ s) ≫ snd G F.obj.left := by rw [hs, Category.id_comp, lift_snd]
  have hih : invMap ≫ homMap = 𝟙 (G ⊗ U) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, hinvt, Category.assoc,
        IsIso.hom_inv_id_assoc, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp, Category.assoc, F.smul_hom, lift_snd_assoc, Category.assoc, hs, Category.comp_id]
  let e : F.obj ≅ Over.mk (snd G U) := Over.isoMk ⟨homMap, invMap, hhi, hih⟩ (by simp [homMap])
  refine ⟨e, ?_⟩
  have : IsIso e.inv.left := ((Over.forget U).mapIso e).isIso_inv
  rw [← cancel_epi (G ◁ e.inv.left), ← Category.assoc, ← whiskerLeft_comp, ← Over.comp_left,
    Iso.inv_hom_id, Over.id_left, whiskerLeft_id, Category.id_comp, ← cancel_mono e.inv.left,
    Category.assoc, Category.assoc, Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
    Category.comp_id]
  change (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ invMap = (G ◁ invMap) ≫ F.mod.smul
  dsimp [invMap]
  have hmod : (G ◁ (lift (fst G U) (snd G U ≫ s) ≫ F.mod.smul)) ≫ F.mod.smul =
      (G ◁ lift (fst G U) (snd G U ≫ s)) ≫ (α_ G G F.obj.left).inv ≫
        (μ[G] ▷ F.obj.left) ≫ F.mod.smul := by
    have hm : (G ◁ F.mod.smul) ≫ F.mod.smul =
        (α_ G G F.obj.left).inv ≫ (μ[G] ▷ F.obj.left) ≫ F.mod.smul := by
      let _ : ModObj G F.obj.left := F.mod; exact ModObj.assoc_flip (M := G) F.obj.left
    rw [whiskerLeft_comp_assoc, hm]
  have h1 : (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ lift (fst G U) (snd G U ≫ s) =
      (G ◁ lift (fst G U) (snd G U ≫ s)) ≫ (α_ G G F.obj.left).inv ≫ (μ[G] ▷ F.obj.left) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst : (α_ G G U).inv ≫ fst (G ⊗ G) U = (G ◁ lift (fst G U) (snd G U ≫ s)) ≫
          (α_ G G F.obj.left).inv ≫ fst (G ⊗ G) F.obj.left := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      calc ((α_ G G U).inv ≫ (μ[G] ▷ U) ≫ lift (fst G U) (snd G U ≫ s)) ≫ fst G F.obj.left
          = (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ fst G U := by simp [Category.assoc]
        _ = ((α_ G G U).inv ≫ fst (G ⊗ G) U) ≫ μ[G] := by rw [whiskerRight_fst, Category.assoc]
        _ = ((G ◁ lift (fst G U) (snd G U ≫ s)) ≫ (α_ G G F.obj.left).inv ≫
              fst (G ⊗ G) F.obj.left) ≫ μ[G] := by rw [hfst]
        _ = ((G ◁ lift (fst G U) (snd G U ≫ s)) ≫ (α_ G G F.obj.left).inv ≫
              (μ[G] ▷ F.obj.left)) ≫ fst G F.obj.left := by simp only [Category.assoc, whiskerRight_fst]
    · simp
  calc (α_ G G U).inv ≫ (μ[G] ▷ U) ≫ invMap
      = ((α_ G G U).inv ≫ (μ[G] ▷ U) ≫ lift (fst G U) (snd G U ≫ s)) ≫ F.mod.smul := by
        dsimp [invMap]; rw [Category.assoc, Category.assoc]
    _ = ((G ◁ lift (fst G U) (snd G U ≫ s)) ≫ (α_ G G F.obj.left).inv ≫
          (μ[G] ▷ F.obj.left)) ≫ F.mod.smul := by rw [h1]
    _ = (G ◁ invMap) ≫ F.mod.smul := by dsimp [invMap]; rw [hmod]; simp only [Category.assoc]

private noncomputable def canonicalOverHom {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [HasPullbacks C] {G : C} [GrpObj G] {B : C}
    (E : GBundle G B) :
    Over.mk (snd G E.obj.left ≫ E.obj.hom) ⟶
      Over.mk (Limits.pullback.fst E.obj.hom E.obj.hom ≫ E.obj.hom) :=
  Over.homMk E.canonicalMap (by
    dsimp [GBundle.canonicalMap]; rw [Limits.pullback.lift_fst_assoc, E.smul_hom])

private lemma isIso_of_iso_conj {C : Type*} [Category* C] {A B A' B' : C}
    (eA : A ≅ A') (eB : B ≅ B') {f : A ⟶ B} {g : A' ⟶ B'} (h : f ≫ eB.hom = eA.hom ≫ g) :
    IsIso f ↔ IsIso g :=
  ⟨fun hf => by
    have : g = eA.inv ≫ f ≫ eB.hom := (Iso.eq_inv_comp eA).2 h.symm
    rw [this]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ eA.isIso_inv
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hf eB.isIso_hom),
   fun hg => by
    have : f = eA.hom ≫ g ≫ eB.inv := by
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ eA.isIso_hom
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hg eB.isIso_inv)⟩

private lemma isIso_canonicalMap_pullback_iff {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [HasPullbacks C] {G : C} [GrpObj G] {U B : C}
    (p : U ⟶ B) (E : GBundle G B) :
    IsIso (E.pullback p).canonicalMap ↔ IsIso ((Over.pullback p).map (canonicalOverHom E)).left := by
  let S_B := Over.mk (snd G E.obj.left ≫ E.obj.hom)
  let T_B := Over.mk (Limits.pullback.fst E.obj.hom E.obj.hom ≫ E.obj.hom)
  let p1 : Limits.pullback E.obj.hom p ⟶ E.obj.left := Limits.pullback.fst E.obj.hom p
  let p2 : Limits.pullback E.obj.hom p ⟶ U := Limits.pullback.snd E.obj.hom p
  have hp : p1 ≫ E.obj.hom = p2 ≫ p := Limits.pullback.condition
  let isoS : G ⊗ Limits.pullback E.obj.hom p ≅ Limits.pullback S_B.hom p :=
    { hom := Limits.pullback.lift (G ◁ p1) (snd G _ ≫ p2) (by
        dsimp [S_B]; rw [whiskerLeft_snd_assoc, Category.assoc, hp])
      inv := lift (Limits.pullback.fst _ _ ≫ fst G E.obj.left)
        (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ snd G E.obj.left)
          (Limits.pullback.snd _ _) (by simpa [S_B, Category.assoc] using Limits.pullback.condition))
      hom_inv_id := by
        dsimp [p1, p2]; apply CartesianMonoidalCategory.hom_ext
        · simp [Limits.pullback.lift_fst_assoc, whiskerLeft_fst]
        · apply Limits.pullback.hom_ext <;>
            simp [Category.assoc, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst,
              Limits.pullback.lift_snd, whiskerLeft_snd]
      inv_hom_id := by
        dsimp [p1, p2]; apply Limits.pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc, Limits.pullback.lift_fst]
        · rw [Category.assoc, Limits.pullback.lift_snd, lift_snd_assoc, Limits.pullback.lift_snd,
            Category.id_comp] }
  let isoT : Limits.pullback p2 p2 ≅ Limits.pullback T_B.hom p :=
    { hom := Limits.pullback.lift
        (Limits.pullback.lift (Limits.pullback.fst p2 p2 ≫ p1) (Limits.pullback.snd p2 p2 ≫ p1) (by
          rw [Category.assoc, hp, Category.assoc, hp, ← Category.assoc, Limits.pullback.condition,
            Category.assoc]))
        (Limits.pullback.fst p2 p2 ≫ p2) (by
          dsimp [T_B]; rw [Limits.pullback.lift_fst_assoc, Category.assoc, hp, Category.assoc])
      inv := Limits.pullback.lift
        (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _)
          (Limits.pullback.snd _ _) (by
            rw [Category.assoc]
            change Limits.pullback.fst T_B.hom p ≫ T_B.hom = Limits.pullback.snd T_B.hom p ≫ p
            exact Limits.pullback.condition))
        (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.snd _ _)
          (Limits.pullback.snd _ _) (by
            rw [Category.assoc, ← Limits.pullback.condition]
            change Limits.pullback.fst T_B.hom p ≫ T_B.hom = Limits.pullback.snd T_B.hom p ≫ p
            exact Limits.pullback.condition))
        (by rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd])
      hom_inv_id := by
        dsimp [p1, p2]; apply Limits.pullback.hom_ext <;> apply Limits.pullback.hom_ext <;>
          simp [Category.assoc, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst,
            Limits.pullback.lift_snd, Limits.pullback.condition]
      inv_hom_id := by
        dsimp [p1, p2]; apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext <;>
            simp [Category.assoc, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst,
              Limits.pullback.lift_snd_assoc, Limits.pullback.lift_snd]
        · simp [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_fst_assoc] }
  let canP : G ⊗ Limits.pullback E.obj.hom p ⟶ Limits.pullback p2 p2 := (E.pullback p).canonicalMap
  have hcan1 : canP ≫ Limits.pullback.fst p2 p2 = (E.pullback p).mod.smul := by
    dsimp [canP, GBundle.canonicalMap]; erw [Limits.pullback.lift_fst]
  have hcan2 : canP ≫ Limits.pullback.snd p2 p2 = snd G _ := by
    dsimp [canP, GBundle.canonicalMap]; erw [Limits.pullback.lift_snd]; rfl
  have hsq : canP ≫ isoT.hom = isoS.hom ≫ ((Over.pullback p).map (canonicalOverHom E)).left := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; dsimp only [isoT, isoS, Over.pullback]
      rw [Limits.pullback.lift_fst]; simp only [Over.homMk_left]
      erw [Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
      apply Limits.pullback.hom_ext
      · dsimp only [canonicalOverHom]; simp only [Over.homMk_left]
        rw [Category.assoc (G ◁ p1)]; dsimp only [GBundle.canonicalMap]; rw [Limits.pullback.lift_fst]
        rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, hcan1]
        dsimp [GBundle.pullback, p1]; erw [Limits.pullback.lift_fst]
      · dsimp only [canonicalOverHom]; simp only [Over.homMk_left]
        rw [Category.assoc (G ◁ p1)]; dsimp only [GBundle.canonicalMap]; rw [Limits.pullback.lift_snd]
        rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hcan2, whiskerLeft_snd]
    · rw [Category.assoc, Category.assoc]; dsimp only [isoT, isoS, Over.pullback]
      rw [Limits.pullback.lift_snd]; simp only [Over.homMk_left]
      rw [Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd, hcan1]
      dsimp only [p2]; exact (E.pullback p).smul_hom
  exact isIso_of_iso_conj isoS isoT hsq

private lemma reflectsIso_of_monadic {C D : Type*} [Category* C] [Category* D] {R : D ⥤ C}
    (hR : MonadicRightAdjoint R) {X Y : D} {f : X ⟶ Y} (hf : IsIso (R.map f)) : IsIso f := by
  have := hR.eqv
  have : IsIso ((hR.adj.toMonad.forget).map ((Monad.comparison hR.adj).map f)) := hf
  have : IsIso ((Monad.comparison hR.adj).map f) := isIso_of_reflects_iso _ hR.adj.toMonad.forget
  exact isIso_of_reflects_iso f (Monad.comparison hR.adj)

theorem OMA.solution : type_of% @OMA.S_mo_259996.main := by
  intro C _ _ _ G _ B E; constructor
  · rintro ⟨U, p, ⟨hdesc⟩, htriv⟩
    refine ⟨U, p, ⟨hdesc⟩, hasSection_of_isTrivial htriv, ?_⟩
    have : IsIso ((Over.forget U).map ((Over.pullback p).map (canonicalOverHom E))) :=
      (isIso_canonicalMap_pullback_iff p E).1 (isIso_canonicalMap_of_isTrivial htriv)
    have : IsIso ((Over.pullback p).map (canonicalOverHom E)) := isIso_of_reflects_iso _ (Over.forget U)
    have : IsIso (canonicalOverHom E) := reflectsIso_of_monadic hdesc this
    exact (Over.forget B).map_isIso (canonicalOverHom E)
  · rintro ⟨U, p, ⟨hdesc⟩, hs, hcan⟩
    refine ⟨U, p, ⟨hdesc⟩, ?_⟩
    have : IsIso ((Over.forget B).map (canonicalOverHom E)) := hcan
    have : IsIso (canonicalOverHom E) := isIso_of_reflects_iso _ (Over.forget B)
    have : IsIso (E.pullback p).canonicalMap := (isIso_canonicalMap_pullback_iff p E).2
      ((Over.forget U).map_isIso ((Over.pullback p).map (canonicalOverHom E)))
    exact isTrivial_of_hasSection_of_isIso hs
