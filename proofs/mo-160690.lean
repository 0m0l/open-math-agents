import OMAStatements.S_mo_160690

open OMA.S_mo_160690

-- ============================================================================
-- Section 1: General Category & Anafunctor Helpers
-- ============================================================================

private def functorMapIso {C D : Cat} (F : Functor C D) {X Y : C.Obj} (e : Iso C X Y) :
    Iso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private def homOfEq (C : Cat) {X Y : C.Obj} (h : X = Y) : C.Hom X Y := by
  cases h; exact C.id X

private lemma homOfEq_comp (C : Cat) {X Y Z : C.Obj} (h2 : Y = Z) (h1 : X = Y) :
    C.comp (homOfEq C h2) (homOfEq C h1) = homOfEq C (h1.trans h2) := by
  cases h1; cases h2; exact C.id_comp _

private lemma homOfEq_nat (C : Cat) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (h1 : X₁ = Z₁) (h2 : X₂ = Z₂) (k1 : Y₁ = Z₁) (k2 : Y₂ = Z₂)
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) (m : C.Hom Z₁ Z₂)
    (hf : h1 ▸ h2 ▸ f = m) (hg : k1 ▸ k2 ▸ g = m) :
    C.comp (homOfEq C (h2.trans k2.symm)) f = C.comp g (homOfEq C (h1.trans k1.symm)) := by
  cases h1; cases h2; cases k1; cases k2
  simp only [homOfEq] at hf hg ⊢
  rw [hf, hg, C.id_comp, C.comp_id]

private lemma ff_iso_of_obj_eq {S A : Cat} {p : Functor S A} (hp : IsFFSurj p)
    {s₁ s₂ : S.Obj} (h : p.obj s₁ = p.obj s₂) :
    ∃ e : Iso S s₁ s₂, p.map e.hom = homOfEq A h := by
  have hf : ∃ g : S.Hom s₁ s₂, p.map g = homOfEq A h := hp.full (homOfEq A h)
  have hb : ∃ g' : S.Hom s₂ s₁, p.map g' = homOfEq A h.symm := hp.full (homOfEq A h.symm)
  rcases hf with ⟨g, hg⟩
  rcases hb with ⟨g', hg'⟩
  have h1 : S.comp g g' = S.id s₂ := by
    apply hp.faithful
    rw [p.map_comp, p.map_id, hg, hg', homOfEq_comp]
    rfl
  have h2 : S.comp g' g = S.id s₁ := by
    apply hp.faithful
    rw [p.map_comp, p.map_id, hg, hg', homOfEq_comp]
    rfl
  exact ⟨⟨g, g', h1, h2⟩, hg⟩

private lemma splitting_natIso {A B : Cat} (F : Anafunctor A B)
    (s₁ s₂ : AnafunctorSplitting F) :
    Nonempty (NatIso (compFunctor F.q s₁.sect) (compFunctor F.q s₂.sect)) := by
  have hex : ∀ a : A.Obj,
      ∃ e : Iso F.Spec (s₁.sect.obj a) (s₂.sect.obj a),
        F.p.map e.hom = homOfEq A ((s₁.p_sect_obj a).trans (s₂.p_sect_obj a).symm) :=
    fun a => ff_iso_of_obj_eq F.p_ffsurj ((s₁.p_sect_obj a).trans (s₂.p_sect_obj a).symm)
  let e : ∀ a : A.Obj, Iso F.Spec (s₁.sect.obj a) (s₂.sect.obj a) :=
    fun a => Classical.choose (hex a)
  have he : ∀ a : A.Obj,
      F.p.map (e a).hom = homOfEq A ((s₁.p_sect_obj a).trans (s₂.p_sect_obj a).symm) :=
    fun a => Classical.choose_spec (hex a)
  refine ⟨{
    app := fun a => functorMapIso F.q (e a)
    naturality := fun {a₁ a₂} f => by
      change B.comp (F.q.map (e a₂).hom) (F.q.map (s₁.sect.map f)) =
        B.comp (F.q.map (s₂.sect.map f)) (F.q.map (e a₁).hom)
      rw [← F.q.map_comp, ← F.q.map_comp]
      congr 1
      apply F.p_ffsurj.faithful
      rw [F.p.map_comp, F.p.map_comp, he a₂, he a₁]
      exact homOfEq_nat A (s₁.p_sect_obj a₁) (s₁.p_sect_obj a₂)
        (s₂.p_sect_obj a₁) (s₂.p_sect_obj a₂)
        (F.p.map (s₁.sect.map f)) (F.p.map (s₂.sect.map f)) f
        (s₁.p_sect_map f) (s₂.p_sect_map f)
  }⟩

-- ============================================================================
-- Section 2: Hom-Category `H x y` on `(Arrow1 X x y, Cell2 X)`
-- ============================================================================

private lemma arrow1_ext {X : TwoTruncatedQuasicat} {x y : X.S0} {f g : Arrow1 X x y}
    (h : f.edge = g.edge) : f = g := by
  cases f; cases g; cases h; rfl

private lemma cell2_ext {X : TwoTruncatedQuasicat} {x y : X.S0} {f f' : Arrow1 X x y}
    {α β : Cell2 X f f'} (h : α.simp = β.simp) : α = β := by
  cases α; cases β; cases h; rfl

private def cell2Id (X : TwoTruncatedQuasicat) {x y : X.S0} (f : Arrow1 X x y) :
    Cell2 X f f where
  simp := X.s1_1 f.edge
  src_edge := X.d2_2_s1_1 f.edge
  tgt_edge := X.d2_1_s1_1 f.edge
  deg_edge := (X.d2_0_s1_1 f.edge).trans (congrArg X.s0_0 f.tgt)

private def cell2CompTheta (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f f' f'' : Arrow1 X x y} (β : Cell2 X f' f'') (α : Cell2 X f f') : X.S3 :=
  X.fill3_2 (X.s1_0 (X.s0_0 y)) β.simp α.simp
    (β.deg_edge.trans (X.d2_0_s1_0 (X.s0_0 y)).symm)
    ((α.deg_edge.trans (congrArg X.s0_0 (X.d1_1_s0_0 y).symm)).trans (X.d2_2_s1_0 (X.s0_0 y)).symm)
    (α.tgt_edge.trans β.src_edge.symm)

private def cell2Comp (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f f' f'' : Arrow1 X x y} (β : Cell2 X f' f'') (α : Cell2 X f f') : Cell2 X f f'' where
  simp := X.d3_2 (cell2CompTheta X β α)
  src_edge := (X.d2_2_d3_3 _).symm.trans (by rw [cell2CompTheta, X.fill3_2_d3, α.src_edge])
  tgt_edge := (X.d2_1_d3_2 _).trans (by rw [cell2CompTheta, X.fill3_2_d1, β.tgt_edge])
  deg_edge := (X.d2_0_d3_2 _).trans (by rw [cell2CompTheta, X.fill3_2_d0, X.d2_1_s1_0])

private lemma cell2_id_comp (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f f' : Arrow1 X x y} (α : Cell2 X f f') :
    cell2Comp X (cell2Id X f') α = α := by
  apply cell2_ext
  have hθ : cell2CompTheta X (cell2Id X f') α = X.s2_2 α.simp := by
    apply X.fill3_2_uniq
    · rw [cell2CompTheta, X.fill3_2_d0, X.d3_0_s2_2, α.deg_edge, X.s1_1_s0_0]
    · rw [cell2CompTheta, X.fill3_2_d1, X.d3_1_s2_2, α.tgt_edge]; rfl
    · rw [cell2CompTheta, X.fill3_2_d3, X.d3_3_s2_2]
  change X.d3_2 (cell2CompTheta X (cell2Id X f') α) = α.simp
  rw [hθ, X.d3_2_s2_2]

private lemma cell2_comp_id (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f f' : Arrow1 X x y} (α : Cell2 X f f') :
    cell2Comp X α (cell2Id X f) = α := by
  apply cell2_ext
  have hθ : cell2CompTheta X α (cell2Id X f) = X.s2_1 α.simp := by
    apply X.fill3_2_uniq
    · rw [cell2CompTheta, X.fill3_2_d0, X.d3_0_s2_1, α.deg_edge]
    · rw [cell2CompTheta, X.fill3_2_d1, X.d3_1_s2_1]
    · rw [cell2CompTheta, X.fill3_2_d3, X.d3_3_s2_1, α.src_edge]; rfl
  change X.d3_2 (cell2CompTheta X α (cell2Id X f)) = α.simp
  rw [hθ, X.d3_2_s2_1]

private lemma cell2_comp_assoc (X : TwoTruncatedQuasicat) {x y : X.S0}
    {f0 f1 f2 f3 : Arrow1 X x y}
    (γ : Cell2 X f2 f3) (β : Cell2 X f1 f2) (α : Cell2 X f0 f1) :
    cell2Comp X (cell2Comp X γ β) α = cell2Comp X γ (cell2Comp X β α) := by
  apply cell2_ext
  let deg2 := X.s1_0 (X.s0_0 y)
  have hdeg2_d1 : X.d2_1 deg2 = X.s0_0 y := X.d2_1_s1_0 (X.s0_0 y)
  have hdeg2_d2 : X.d2_2 deg2 = X.s0_0 y := (X.d2_2_s1_0 (X.s0_0 y)).trans (congrArg X.s0_0 (X.d1_1_s0_0 y))
  let θ0 := X.s2_0 deg2
  let θ1 := cell2CompTheta X γ β
  let θ3 := cell2CompTheta X (cell2Comp X γ β) α
  let θ4 := cell2CompTheta X β α
  have hfill := X.horn4_2_fill θ0 θ1 θ3 θ4
    (by simp only [θ0, θ1, cell2CompTheta, X.fill3_2_d0, X.d3_0_s2_0, deg2])
    (by simp only [θ0, θ3, cell2CompTheta, X.fill3_2_d0, X.d3_2_s2_0, hdeg2_d1, deg2])
    (by simp only [θ0, θ4, cell2CompTheta, X.fill3_2_d0, X.d3_3_s2_0, hdeg2_d2, deg2])
    (by simp only [θ1, θ3, cell2CompTheta, X.fill3_2_d1]; rfl)
    (by simp only [θ1, θ4, cell2CompTheta, X.fill3_2_d1, X.fill3_2_d3])
    (by simp only [θ3, θ4, cell2CompTheta, X.fill3_2_d3])
  rcases hfill with ⟨θ2, h0, h1, h2, h3⟩
  have hθ2 : θ2 = cell2CompTheta X γ (cell2Comp X β α) := by
    apply X.fill3_2_uniq
    · rw [h0, X.d3_1_s2_0, cell2CompTheta, X.fill3_2_d0]
    · rw [h1]; simp only [θ1, cell2CompTheta, X.fill3_2_d1]
    · rw [h3, cell2CompTheta, X.fill3_2_d3]; rfl
  change X.d3_2 θ3 = X.d3_2 (cell2CompTheta X γ (cell2Comp X β α))
  rw [← h2, hθ2]

private def homCatOps (X : TwoTruncatedQuasicat) (x y : X.S0) :
    CatOps (Arrow1 X x y) (Cell2 X) where
  id := cell2Id X
  comp := cell2Comp X
  id_comp := cell2_id_comp X
  comp_id := cell2_comp_id X
  comp_assoc := cell2_comp_assoc X

-- ============================================================================
-- Section 3: Composition Anafunctor `C x y z`
-- ============================================================================

private def compSpecCatOps (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    CatOps (CompSpec X x y z)
      (fun σ₁ σ₂ => Cell2 X σ₁.edge12 σ₂.edge12 × Cell2 X σ₁.edge01 σ₂.edge01) where
  id σ := (cell2Id X σ.edge12, cell2Id X σ.edge01)
  comp g f := (cell2Comp X g.1 f.1, cell2Comp X g.2 f.2)
  id_comp _ := Prod.ext (cell2_id_comp X _) (cell2_id_comp X _)
  comp_id _ := Prod.ext (cell2_comp_id X _) (cell2_comp_id X _)
  comp_assoc _ _ _ := Prod.ext (cell2_comp_assoc X _ _ _) (cell2_comp_assoc X _ _ _)

private def compP (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Functor (compSpecCatOps X x y z).toCat
      (prodCat (homCatOps X y z).toCat (homCatOps X x y).toCat) where
  obj σ := (σ.edge12, σ.edge01)
  map m := m
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma compP_ffsurj (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    IsFFSurj (compP X x y z) where
  surj_obj := fun ⟨g, f⟩ => by
    obtain ⟨σ, h2, h0⟩ := X.horn2_1_exists f.edge g.edge (f.tgt.trans g.src.symm)
    refine ⟨⟨σ, h2.symm ▸ f.src, h2.symm ▸ f.tgt, h0.symm ▸ g.tgt⟩, ?_⟩
    exact Prod.ext (arrow1_ext h0) (arrow1_ext h2)
  full := fun f => ⟨f, rfl⟩
  faithful := fun _ _ h => h

-- Step 1 of q.map: pull back σ₂ along α : f₁ ⇒ f₂ via Λ³₂
private def qTauTheta (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) : X.S3 :=
  X.fill3_2 (X.s1_0 σ₂.edge12.edge) σ₂.simp α.simp
    (X.d2_0_s1_0 _).symm
    ((α.deg_edge.trans (congrArg X.s0_0 σ₂.edge12.src.symm)).trans (X.d2_2_s1_0 _).symm)
    α.tgt_edge

private lemma qTauTheta_d0 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_0 (qTauTheta X α) = X.s1_0 σ₂.edge12.edge := X.fill3_2_d0 _ _ _ _ _ _

private lemma qTauTheta_d1 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_1 (qTauTheta X α) = σ₂.simp := X.fill3_2_d1 _ _ _ _ _ _

private lemma qTauTheta_d3 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_3 (qTauTheta X α) = α.simp := X.fill3_2_d3 _ _ _ _ _ _

private def qTau (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) : X.S2 :=
  X.d3_2 (qTauTheta X α)

private lemma qTau_d0 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d2_0 (qTau X α) = σ₂.edge12.edge := by
  rw [qTau, X.d2_0_d3_2, qTauTheta_d0, X.d2_1_s1_0]

private lemma qTau_d1 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d2_1 (qTau X α) = σ₂.edge02.edge := by
  rw [qTau, X.d2_1_d3_2, qTauTheta_d1]; rfl

private lemma qTau_d2 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z} (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d2_2 (qTau X α) = σ₁.edge01.edge := by
  rw [qTau, ← X.d2_2_d3_3, qTauTheta_d3, α.src_edge]

-- Step 2 of q.map: push forward along β : g₁ ⇒ g₂ via Λ³₁
private def qMapTheta (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z}
    (β : Cell2 X σ₁.edge12 σ₂.edge12) (α : Cell2 X σ₁.edge01 σ₂.edge01) : X.S3 :=
  X.fill3_1 β.simp (qTau X α) σ₁.simp
    ((qTau_d0 X α).trans β.tgt_edge.symm)
    β.src_edge.symm
    (qTau_d2 X α).symm

private lemma qMapTheta_d0 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z}
    (β : Cell2 X σ₁.edge12 σ₂.edge12) (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_0 (qMapTheta X β α) = β.simp := X.fill3_1_d0 _ _ _ _ _ _

private lemma qMapTheta_d2 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z}
    (β : Cell2 X σ₁.edge12 σ₂.edge12) (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_2 (qMapTheta X β α) = qTau X α := X.fill3_1_d2 _ _ _ _ _ _

private lemma qMapTheta_d3 (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z}
    (β : Cell2 X σ₁.edge12 σ₂.edge12) (α : Cell2 X σ₁.edge01 σ₂.edge01) :
    X.d3_3 (qMapTheta X β α) = σ₁.simp := X.fill3_1_d3 _ _ _ _ _ _

private def qMap (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ : CompSpec X x y z}
    (m : Cell2 X σ₁.edge12 σ₂.edge12 × Cell2 X σ₁.edge01 σ₂.edge01) :
    Cell2 X σ₁.edge02 σ₂.edge02 where
  simp := X.d3_1 (qMapTheta X m.1 m.2)
  src_edge := (X.d2_1_d3_3 _).symm.trans (by rw [qMapTheta_d3]; rfl)
  tgt_edge := (X.d2_1_d3_2 _).symm.trans (by rw [qMapTheta_d2, qTau_d1])
  deg_edge := (X.d2_0_d3_1 _).trans (by rw [qMapTheta_d0, m.1.deg_edge])

private lemma qMap_id (X : TwoTruncatedQuasicat) {x y z : X.S0} (σ : CompSpec X x y z) :
    qMap X (cell2Id X σ.edge12, cell2Id X σ.edge01) = cell2Id X σ.edge02 := by
  apply cell2_ext
  have htau : qTau X (cell2Id X σ.edge01) = σ.simp := by
    have hθ : qTauTheta X (cell2Id X σ.edge01) = X.s2_1 σ.simp := by
      apply X.fill3_2_uniq
      · rw [qTauTheta_d0, X.d3_0_s2_1]; rfl
      · rw [qTauTheta_d1, X.d3_1_s2_1]
      · rw [qTauTheta_d3, X.d3_3_s2_1]; rfl
    rw [qTau, hθ, X.d3_2_s2_1]
  have hθ : qMapTheta X (cell2Id X σ.edge12) (cell2Id X σ.edge01) = X.s2_2 σ.simp := by
    apply X.fill3_1_uniq
    · rw [qMapTheta_d0, X.d3_0_s2_2]; rfl
    · rw [qMapTheta_d2, htau, X.d3_2_s2_2]
    · rw [qMapTheta_d3, X.d3_3_s2_2]
  change X.d3_1 (qMapTheta X (cell2Id X σ.edge12) (cell2Id X σ.edge01)) = X.s1_1 σ.edge02.edge
  rw [hθ, X.d3_1_s2_2]; rfl

private lemma qMap_comp (X : TwoTruncatedQuasicat) {x y z : X.S0}
    {σ₁ σ₂ σ₃ : CompSpec X x y z}
    (β₂ : Cell2 X σ₂.edge12 σ₃.edge12) (α₂ : Cell2 X σ₂.edge01 σ₃.edge01)
    (β₁ : Cell2 X σ₁.edge12 σ₂.edge12) (α₁ : Cell2 X σ₁.edge01 σ₂.edge01) :
    qMap X (cell2Comp X β₂ β₁, cell2Comp X α₂ α₁) =
      cell2Comp X (qMap X (β₂, α₂)) (qMap X (β₁, α₁)) := by
  apply cell2_ext
  -- Step A: τ₁₂ := qTau (α₂ ∘ α₁) is also the d3_2 of fill3_2 (s1_0 g₃) (qTau α₂) α₁
  let τ₂ := qTau X α₂
  let τ₁ := qTau X α₁
  let τ₁₂ := qTau X (cell2Comp X α₂ α₁)
  let θ_τ₂_α₁ : X.S3 := X.fill3_2 (X.s1_0 σ₃.edge12.edge) τ₂ α₁.simp
    ((qTau_d0 X α₂).trans (X.d2_0_s1_0 _).symm)
    ((α₁.deg_edge.trans (congrArg X.s0_0 σ₃.edge12.src.symm)).trans (X.d2_2_s1_0 _).symm)
    (α₁.tgt_edge.trans (qTau_d2 X α₂).symm)
  have hτ₁₂_eq : X.d3_2 θ_τ₂_α₁ = τ₁₂ := by
    let θ0 := X.s2_0 (X.s1_0 σ₃.edge12.edge)
    let θ1 := qTauTheta X α₂
    let θ4 := cell2CompTheta X α₂ α₁
    have hfill := X.horn4_2_fill θ0 θ1 θ_τ₂_α₁ θ4
      (by simp only [θ0, θ1, qTauTheta_d0, X.d3_0_s2_0])
      (by simp only [θ0, θ_τ₂_α₁, X.fill3_2_d0, X.d3_2_s2_0, X.d2_1_s1_0])
      (by simp only [θ0, θ4, cell2CompTheta, X.fill3_2_d0, X.d3_3_s2_0, X.d2_2_s1_0, σ₃.edge12.src])
      (by simp only [θ1, θ_τ₂_α₁, X.fill3_2_d1]; rfl)
      (by simp only [θ1, θ4, qTauTheta_d3, cell2CompTheta, X.fill3_2_d1])
      (by simp only [θ4, θ_τ₂_α₁, cell2CompTheta, X.fill3_2_d3])
    rcases hfill with ⟨θ2, h0, h1, h2, h3⟩
    have hθ2 : θ2 = qTauTheta X (cell2Comp X α₂ α₁) := by
      apply X.fill3_2_uniq
      · rw [h0, X.d3_1_s2_0, qTauTheta_d0]
      · rw [h1, qTauTheta_d1, qTauTheta_d1]
      · rw [h3, qTauTheta_d3]; rfl
    rw [← h2, hθ2]; rfl
  -- Step B: By horn4_2_fill on (s2_0 β₂, qMapTheta β₂ α₂, θ_τ₂_α₁, qTauTheta α₁),
  --         we get θ_mid with d0 = β₂, d1 = qMap (β₂, α₂), d2 = τ₁₂, d3 = τ₁!
  have hfillB := X.horn4_2_fill (X.s2_0 β₂.simp) (qMapTheta X β₂ α₂) θ_τ₂_α₁ (qTauTheta X α₁)
    (by simp only [qMapTheta_d0, X.d3_0_s2_0])
    (by simp only [θ_τ₂_α₁, X.fill3_2_d0, X.d3_2_s2_0, β₂.tgt_edge])
    (by simp only [qTauTheta_d0, X.d3_3_s2_0, β₂.src_edge])
    (by simp only [θ_τ₂_α₁, qMapTheta_d2, X.fill3_2_d1]; rfl)
    (by simp only [qTauTheta_d1, qMapTheta_d3])
    (by simp only [θ_τ₂_α₁, qTauTheta_d3, X.fill3_2_d3])
  rcases hfillB with ⟨θ_mid, hm0, hm1, hm2, hm3⟩
  -- Step C: By horn4_1_fill on (cell2CompTheta β₂ β₁, θ_mid, qMapTheta (β₂ ∘ β₁) (α₂ ∘ α₁), qMapTheta β₁ α₁),
  --         we get θ_fin with d0 = s1_0 (s0_0 z), d1 = qMap (β₂, α₂), d2 = qMap (β₂ ∘ β₁, α₂ ∘ α₁), d3 = qMap (β₁, α₁)!
  have hfillC := X.horn4_1_fill (cell2CompTheta X β₂ β₁) θ_mid
    (qMapTheta X (cell2Comp X β₂ β₁) (cell2Comp X α₂ α₁)) (qMapTheta X β₁ α₁)
    (by rw [hm0, X.d3_1_s2_0, cell2CompTheta, X.fill3_2_d1])
    (by rw [qMapTheta_d0]; rfl)
    (by rw [qMapTheta_d0, cell2CompTheta, X.fill3_2_d3])
    (by rw [hm2, hτ₁₂_eq, qMapTheta_d2])
    (by rw [hm3, qMapTheta_d2]; rfl)
    (by rw [qMapTheta_d3, qMapTheta_d3])
  rcases hfillC with ⟨θ_fin, hf0, hf1, hf2, hf3⟩
  have hθ_fin : θ_fin = cell2CompTheta X (qMap X (β₂, α₂)) (qMap X (β₁, α₁)) := by
    apply X.fill3_2_uniq
    · rw [hf0, cell2CompTheta, X.fill3_2_d0, cell2CompTheta, X.fill3_2_d0]
    · rw [hf1, hm1, cell2CompTheta, X.fill3_2_d1]; rfl
    · rw [hf3, cell2CompTheta, X.fill3_2_d3]; rfl
  change X.d3_1 (qMapTheta X (cell2Comp X β₂ β₁) (cell2Comp X α₂ α₁)) =
    X.d3_2 (cell2CompTheta X (qMap X (β₂, α₂)) (qMap X (β₁, α₁)))
  rw [← hθ_fin, hf2]

private def compQ (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Functor (compSpecCatOps X x y z).toCat (homCatOps X x z).toCat where
  obj σ := σ.edge02
  map := qMap X
  map_id := qMap_id X
  map_comp := fun ⟨β₂, α₂⟩ ⟨β₁, α₁⟩ => qMap_comp X β₂ α₂ β₁ α₁

private def compAna (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Anafunctor (prodCat (homCatOps X y z).toCat (homCatOps X x y).toCat) (homCatOps X x z).toCat where
  Spec := (compSpecCatOps X x y z).toCat
  p := compP X x y z
  q := compQ X x y z
  p_ffsurj := compP_ffsurj X x y z

-- ============================================================================
-- Section 4: Choice-Free Associator
-- ============================================================================

private lemma associator_iso (X : TwoTruncatedQuasicat) (x y z w : X.S0)
    (τ₁ : CompSpec X x y z) (τ₂ : CompSpec X x z w)
    (σ₁ : CompSpec X y z w) (σ₂ : CompSpec X x y w)
    (h1 : τ₁.edge01 = σ₂.edge01)
    (h2 : τ₁.edge12 = σ₁.edge01)
    (h3 : τ₂.edge12 = σ₁.edge12)
    (h4 : τ₂.edge01 = τ₁.edge02)
    (h5 : σ₂.edge12 = σ₁.edge02) :
    Nonempty (Iso (homCatOps X x w).toCat τ₂.edge02 σ₂.edge02) := by
  let θ : X.S3 := X.fill3_1 σ₁.simp σ₂.simp τ₁.simp
    (congrArg Arrow1.edge h5)
    (congrArg Arrow1.edge h2)
    (congrArg Arrow1.edge h1)
  have hd0 : X.d3_0 θ = σ₁.simp := X.fill3_1_d0 _ _ _ _ _ _
  have hd2 : X.d3_2 θ = σ₂.simp := X.fill3_1_d2 _ _ _ _ _ _
  have hd3 : X.d3_3 θ = τ₁.simp := X.fill3_1_d3 _ _ _ _ _ _
  let τ₂' : CompSpec X x z w := {
    simp := X.d3_1 θ
    v0 := by rw [← X.d2_1_d3_3, hd3]; exact τ₁.edge02.src
    v1 := by rw [← X.d2_1_d3_3, hd3]; exact τ₁.edge02.tgt
    v2 := by rw [X.d2_0_d3_1, hd0]; exact σ₁.v2
  }
  have h12 : τ₂.edge12 = τ₂'.edge12 := by
    apply arrow1_ext
    change τ₂.edge12.edge = X.d2_0 (X.d3_1 θ)
    rw [X.d2_0_d3_1, hd0]
    exact congrArg Arrow1.edge h3
  have h01 : τ₂.edge01 = τ₂'.edge01 := by
    apply arrow1_ext
    change τ₂.edge01.edge = X.d2_2 (X.d3_1 θ)
    rw [← X.d2_1_d3_3, hd3]
    exact congrArg Arrow1.edge h4
  have h02 : τ₂'.edge02 = σ₂.edge02 := by
    apply arrow1_ext
    change X.d2_1 (X.d3_1 θ) = σ₂.edge02.edge
    rw [← X.d2_1_d3_2, hd2]; rfl
  have hp_eq : (compP X x z w).obj τ₂ = (compP X x z w).obj τ₂' :=
    Prod.ext h12 h01
  obtain ⟨e, _⟩ := ff_iso_of_obj_eq (compP_ffsurj X x z w) hp_eq
  have iso' : Iso (homCatOps X x w).toCat τ₂.edge02 τ₂'.edge02 :=
    functorMapIso (compQ X x z w) e
  rw [h02] at iso'
  exact ⟨iso'⟩

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_160690.main := by
  refine ⟨?_, ?_⟩
  · intro X
    refine ⟨homCatOps X, compAna X, ?_, ?_, ?_, ?_⟩
    · intro x y z
      exact ⟨compSpecCatOps X x y z, rfl⟩
    · intro x y z σ hEq
      exact ⟨rfl, rfl⟩
    · exact associator_iso X
    · intro x y z s₁ s₂
      exact splitting_natIso (compAna X x y z) s₁ s₂
  · intro A x y z g f
    refine ⟨(A.Comp x y z).p_ffsurj.surj_obj (g, f), ?_⟩
    intro σ₁ σ₂ h1 h2
    obtain ⟨e, _⟩ := ff_iso_of_obj_eq (A.Comp x y z).p_ffsurj (h1.trans h2.symm)
    exact ⟨functorMapIso (A.Comp x y z).q e⟩
