import OMAStatements.S_mo_151031

open CategoryTheory
open scoped Topology

namespace MO151031Proof

open OMA.S_mo_151031

/-! ### Part 0: Path-homotopy helpers via convexity -/

/-- Any two paths in a convex subset of a real vector space with the same endpoints are
path-homotopic via straight-line interpolation. -/
private lemma path_homotopic_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) {a b : S} (p q : Path a b) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun st =>
      ⟨(1 - (st.1 : ℝ)) • (p st.2 : E) + (st.1 : ℝ) • (q st.2 : E),
       hS (p st.2).2 (q st.2).2 (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun st : unitInterval × unitInterval => (1 - (st.1 : ℝ)) • (p st.2 : E)) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
      have h2 : Continuous (fun st : unitInterval × unitInterval => (st.1 : ℝ) • (q st.2 : E)) :=
        (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (q.continuous.comp continuous_snd))
      exact h1.add h2
    map_zero_left := fun t => by
      apply Subtype.ext
      simp
    map_one_left := fun t => by
      apply Subtype.ext
      simp
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · apply Subtype.ext
        change (1 - (s : ℝ)) • (p 0 : E) + (s : ℝ) • (q 0 : E) = (p 0 : E)
        have hp : (p 0 : E) = (a : E) := congrArg Subtype.val p.source
        have hq : (q 0 : E) = (a : E) := congrArg Subtype.val q.source
        rw [hp, hq, ← add_smul]
        simp
      · apply Subtype.ext
        change (1 - (s : ℝ)) • (p 1 : E) + (s : ℝ) • (q 1 : E) = (p 1 : E)
        have hp : (p 1 : E) = (b : E) := congrArg Subtype.val p.target
        have hq : (q 1 : E) = (b : E) := congrArg Subtype.val q.target
        rw [hp, hq, ← add_smul]
        simp
  }⟩

/-- Any two paths in `unitInterval × unitInterval` with the same endpoints are path-homotopic. -/
private lemma path_homotopic_unitSquare {a b : unitInterval × unitInterval} (p q : Path a b) :
    p.Homotopic q := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  let toS : C(unitInterval × unitInterval, S) :=
    ⟨fun x => ⟨((x.1 : ℝ), (x.2 : ℝ)), ⟨x.1.2, x.2.2⟩⟩,
     Continuous.subtype_mk
       ((continuous_subtype_val.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd)) _⟩
  let fromS : C(S, unitInterval × unitInterval) :=
    ⟨fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩),
     (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
       (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)⟩
  have h : (p.map toS.continuous).Homotopic (q.map toS.continuous) :=
    path_homotopic_of_convex hS (p.map toS.continuous) (q.map toS.continuous)
  have h' : ((p.map toS.continuous).map fromS.continuous).Homotopic
      ((q.map toS.continuous).map fromS.continuous) := h.map fromS
  have hp : (p.map toS.continuous).map fromS.continuous = p := by
    ext t <;> rfl
  have hq : (q.map toS.continuous).map fromS.continuous = q := by
    ext t <;> rfl
  rwa [hp, hq] at h'

/-- Any two paths in `unitInterval × TopSimplex k` with the same endpoints are path-homotopic. -/
private lemma path_homotopic_unitInterval_prod_simplex {k : ℕ}
    {a b : unitInterval × TopSimplex k} (p q : Path a b) :
    p.Homotopic q := by
  let S : Set (ℝ × (Fin (k + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ stdSimplex ℝ (Fin (k + 1))
  have hS : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod (convex_stdSimplex ℝ (Fin (k + 1)))
  let toS : C(unitInterval × TopSimplex k, S) :=
    ⟨fun x => ⟨((x.1 : ℝ), (x.2 : Fin (k + 1) → ℝ)), ⟨x.1.2, x.2.2⟩⟩,
     Continuous.subtype_mk
       ((continuous_subtype_val.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd)) _⟩
  let fromS : C(S, unitInterval × TopSimplex k) :=
    ⟨fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩),
     (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
       (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)⟩
  have h : (p.map toS.continuous).Homotopic (q.map toS.continuous) :=
    path_homotopic_of_convex hS (p.map toS.continuous) (q.map toS.continuous)
  have h' : ((p.map toS.continuous).map fromS.continuous).Homotopic
      ((q.map toS.continuous).map fromS.continuous) := h.map fromS
  have hp : (p.map toS.continuous).map fromS.continuous = p := by
    ext t <;> rfl
  have hq : (q.map toS.continuous).map fromS.continuous = q := by
    ext t <;> rfl
  rwa [hp, hq] at h'

/-- Helper: if two paths cast by the same endpoint equalities are homotopic, the original paths
are homotopic. -/
private lemma path_homotopic_of_cast {Y : Type*} [TopologicalSpace Y] {a a' b b' : Y}
    (hx : a' = a) (hy : b' = b) {p q : Path a b}
    (h : (p.cast hx hy).Homotopic (q.cast hx hy)) : p.Homotopic q := by
  subst hx
  subst hy
  exact h

/-- Square naturality for a homotopy `H : u₀.Homotopy u₁` along a path `p : Path x₁ x₂`. -/
private lemma homotopy_evalAt_naturality {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) {x₁ x₂ : K} (p : Path x₁ x₂) :
    ((p.map u₀.continuous).trans (H.evalAt x₂)).Homotopic
      ((H.evalAt x₁).trans (p.map u₁.continuous)) := by
  let M : C(unitInterval × unitInterval, Y) :=
    ⟨fun st => H (st.1, p st.2),
     H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  let bot : Path ((0 : unitInterval), (0 : unitInterval)) ((0 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t => (0, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  let right : Path ((0 : unitInterval), (1 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun s => (s, 1)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let left : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (0 : unitInterval)) :=
    { toFun := fun s => (s, 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let top : Path ((1 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t => (1, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  have hsq : (bot.trans right).Homotopic (left.trans top) :=
    path_homotopic_unitSquare (bot.trans right) (left.trans top)
  have hM : ((bot.trans right).map M.continuous).Homotopic ((left.trans top).map M.continuous) :=
    hsq.map M
  have hx : M (0, 0) = u₀ x₁ := by
    change H (0, p 0) = u₀ x₁
    rw [p.source, H.apply_zero]
  have hy : M (1, 1) = u₁ x₂ := by
    change H (1, p 1) = u₁ x₂
    rw [p.target, H.apply_one]
  have hL : (bot.trans right).map M.continuous =
      ((p.map u₀.continuous).trans (H.evalAt x₂)).cast hx hy := by
    ext t
    simp only [Path.map_trans, Path.trans_apply, Path.cast_coe]
    split_ifs
    · change H (0, p _) = u₀ (p _)
      exact H.apply_zero _
    · change H (_, p 1) = H (_, x₂)
      rw [p.target]
      rfl
  have hR : (left.trans top).map M.continuous =
      ((H.evalAt x₁).trans (p.map u₁.continuous)).cast hx hy := by
    ext t
    simp only [Path.map_trans, Path.trans_apply, Path.cast_coe]
    split_ifs
    · change H (_, p 0) = H (_, x₁)
      rw [p.source]
      rfl
    · change H (1, p _) = u₁ (p _)
      exact H.apply_one _
  rw [hL, hR] at hM
  exact path_homotopic_of_cast hx hy hM

/-! ### Part 1: Morphisms & isomorphisms of local systems, functoriality of chains and homology -/

/-- A natural transformation between local coefficient systems on `X`. -/
private structure LocalSystemHom {X : Type} [TopologicalSpace X] (L₁ L₂ : LocalSystem X) where
  app : ∀ x : X, L₁.fiber x ⟶ L₂.fiber x
  naturality : ∀ {x₁ x₂ : X} (γ : Path.Homotopic.Quotient x₁ x₂),
    L₁.transport γ ≫ app x₂ = app x₁ ≫ L₂.transport γ

private lemma LocalSystemHom.ext {X : Type} [TopologicalSpace X] {L₁ L₂ : LocalSystem X}
    {φ ψ : LocalSystemHom L₁ L₂} (h : ∀ x, φ.app x = ψ.app x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext x
  exact h x

private def LocalSystemHom.id {X : Type} [TopologicalSpace X] (L : LocalSystem X) :
    LocalSystemHom L L where
  app x := 𝟙 (L.fiber x)
  naturality _ := by simp

private def LocalSystemHom.comp {X : Type} [TopologicalSpace X] {L₁ L₂ L₃ : LocalSystem X}
    (ψ : LocalSystemHom L₂ L₃) (φ : LocalSystemHom L₁ L₂) : LocalSystemHom L₁ L₃ where
  app x := φ.app x ≫ ψ.app x
  naturality γ := by
    rw [← Category.assoc, φ.naturality γ, Category.assoc, ψ.naturality γ, ← Category.assoc]

private def LocalSystemHom.pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {L₁ L₂ : LocalSystem Y} (φ : LocalSystemHom L₁ L₂) (f : C(X, Y)) :
    LocalSystemHom (pullbackLocalSystem f L₁) (pullbackLocalSystem f L₂) where
  app x := φ.app (f x)
  naturality γ := φ.naturality (γ.map f)

/-- A natural isomorphism between local coefficient systems on `X`. -/
private structure LocalSystemIso {X : Type} [TopologicalSpace X] (L₁ L₂ : LocalSystem X) where
  toHom : LocalSystemHom L₁ L₂
  invHom : LocalSystemHom L₂ L₁
  hom_inv : ∀ x, toHom.app x ≫ invHom.app x = 𝟙 (L₁.fiber x)
  inv_hom : ∀ x, invHom.app x ≫ toHom.app x = 𝟙 (L₂.fiber x)

private def LocalSystemIso.symm {X : Type} [TopologicalSpace X] {L₁ L₂ : LocalSystem X}
    (e : LocalSystemIso L₁ L₂) : LocalSystemIso L₂ L₁ where
  toHom := e.invHom
  invHom := e.toHom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def LocalSystemIso.trans {X : Type} [TopologicalSpace X] {L₁ L₂ L₃ : LocalSystem X}
    (e₁ : LocalSystemIso L₁ L₂) (e₂ : LocalSystemIso L₂ L₃) : LocalSystemIso L₁ L₃ where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  hom_inv x := by
    simp only [LocalSystemHom.comp, Category.assoc]
    rw [← Category.assoc (e₂.toHom.app x), e₂.hom_inv x, Category.id_comp, e₁.hom_inv x]
  inv_hom x := by
    simp only [LocalSystemHom.comp, Category.assoc]
    rw [← Category.assoc (e₁.invHom.app x), e₁.inv_hom x, Category.id_comp, e₂.inv_hom x]

private def LocalSystemIso.pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {L₁ L₂ : LocalSystem Y} (e : LocalSystemIso L₁ L₂) (f : C(X, Y)) :
    LocalSystemIso (pullbackLocalSystem f L₁) (pullbackLocalSystem f L₂) where
  toHom := e.toHom.pullback f
  invHom := e.invHom.pullback f
  hom_inv x := e.hom_inv (f x)
  inv_hom x := e.inv_hom (f x)

/-- Natural isomorphism `g^* (f^* L) ≅ (f ∘ g)^* L`. -/
private def pullbackCompIso {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(W, X)) (f : C(X, Y)) (L : LocalSystem Y) :
    LocalSystemIso (pullbackLocalSystem g (pullbackLocalSystem f L))
      (pullbackLocalSystem (f.comp g) L) where
  toHom :=
    { app := fun w =>
        eqToHom (show (pullbackLocalSystem g (pullbackLocalSystem f L)).fiber w =
          (pullbackLocalSystem (f.comp g) L).fiber w from rfl)
      naturality := fun γ => by
        induction γ using Quotient.ind with
        | _ p =>
          change L.transport ⟦(p.map g.continuous).map f.continuous⟧ ≫ 𝟙 _ =
            𝟙 _ ≫ L.transport ⟦p.map (f.comp g).continuous⟧
          simp only [Category.comp_id, Category.id_comp]
          rfl }
  invHom :=
    { app := fun w =>
        eqToHom (show (pullbackLocalSystem (f.comp g) L).fiber w =
          (pullbackLocalSystem g (pullbackLocalSystem f L)).fiber w from rfl)
      naturality := fun γ => by
        induction γ using Quotient.ind with
        | _ p =>
          change L.transport ⟦p.map (f.comp g).continuous⟧ ≫ 𝟙 _ =
            𝟙 _ ≫ L.transport ⟦(p.map g.continuous).map f.continuous⟧
          simp only [Category.comp_id, Category.id_comp]
          rfl }
  hom_inv w := eqToHom_trans
    (show (pullbackLocalSystem g (pullbackLocalSystem f L)).fiber w =
      (pullbackLocalSystem (f.comp g) L).fiber w from rfl) rfl
  inv_hom w := eqToHom_trans
    (show (pullbackLocalSystem (f.comp g) L).fiber w =
      (pullbackLocalSystem g (pullbackLocalSystem f L)).fiber w from rfl) rfl

/-- Natural isomorphism `f₁^* L ≅ f₂^* L` when `f₁ = f₂`. -/
private def pullbackEqIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) (L : LocalSystem Y) :
    LocalSystemIso (pullbackLocalSystem f₁ L) (pullbackLocalSystem f₂ L) := by
  subst h
  exact
    { toHom := LocalSystemHom.id _
      invHom := LocalSystemHom.id _
      hom_inv := fun _ => Category.comp_id _
      inv_hom := fun _ => Category.comp_id _ }

private lemma pullbackEqIso_app {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) (L : LocalSystem Y) (x : X) :
    (pullbackEqIso h L).toHom.app x =
      eqToHom (congrArg (fun g : C(X, Y) => (pullbackLocalSystem g L).fiber x) h) := by
  subst h
  rfl

/-- Helper: `eqToHom` naturality with `LocalSystemHom`. -/
private lemma localSystemHom_eqToHom {X : Type} [TopologicalSpace X] {L₁ L₂ : LocalSystem X}
    (φ : LocalSystemHom L₁ L₂) {x y : X} (h : x = y) :
    eqToHom (congrArg L₁.fiber h) ≫ φ.app y = φ.app x ≫ eqToHom (congrArg L₂.fiber h) := by
  subst h
  simp

open Classical in
/-- Induced map on twisted `k`-chains from a morphism of local systems. -/
private noncomputable def mapLocalChainHom {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    LocalChain X L₁ k →+ LocalChain X L₂ k :=
  DFinsupp.sumAddHom fun σ : SingSimplex X k =>
    (DFinsupp.singleAddHom (fun τ : SingSimplex X k => (L₂.fiber (τ (stdVertex 0)) : Type)) σ).comp
      (φ.app (σ (stdVertex 0))).hom

open Classical in
private lemma mapLocalChainHom_single {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (φ : LocalSystemHom L₁ L₂) (k : ℕ)
    [inst : DecidableEq (SingSimplex X k)]
    (σ : SingSimplex X k) (ℓ : L₁.fiber (σ (stdVertex 0))) :
    mapLocalChainHom φ k
      (DFinsupp.single (β := fun τ : SingSimplex X k => (L₁.fiber (τ (stdVertex 0)) : Type)) σ ℓ) =
      DFinsupp.single (β := fun τ : SingSimplex X k => (L₂.fiber (τ (stdVertex 0)) : Type))
        σ ((φ.app (σ (stdVertex 0))).hom ℓ) := by
  have hdec : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst hdec
  simp [mapLocalChainHom]

private lemma mapLocalChainHom_id {X : Type} [TopologicalSpace X] (L : LocalSystem X) (k : ℕ) :
    mapLocalChainHom (LocalSystemHom.id L) k = AddMonoidHom.id _ := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp [mapLocalChainHom, LocalSystemHom.id]

private lemma mapLocalChainHom_comp {X : Type} [TopologicalSpace X]
    {L₁ L₂ L₃ : LocalSystem X} (ψ : LocalSystemHom L₂ L₃) (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    mapLocalChainHom (ψ.comp φ) k = (mapLocalChainHom ψ k).comp (mapLocalChainHom φ k) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp [mapLocalChainHom, LocalSystemHom.comp]

private lemma mapLocalChainHom_boundary {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (φ : LocalSystemHom L₁ L₂) (m : ℕ) :
    (mapLocalChainHom φ m).comp (localBoundaryStep L₁ m) =
      (localBoundaryStep L₂ m).comp (mapLocalChainHom φ (m + 1)) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.comp_apply, mapLocalChainHom, localBoundaryStep,
    DFinsupp.singleAddHom_apply, DFinsupp.sumAddHom_single, AddMonoidHom.add_apply,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, map_add, map_sum, map_zsmul]
  congr 1
  · have hnat := φ.naturality ⟦(simplexEdge m).map σ.continuous⟧
    have hnat' : (φ.app ((σ.comp (simplexFace 0)) (stdVertex 0))).hom
        ((L₁.transport ⟦(simplexEdge m).map σ.continuous⟧).hom ℓ) =
        (L₂.transport ⟦(simplexEdge m).map σ.continuous⟧).hom
        ((φ.app (σ (stdVertex 0))).hom ℓ) :=
      congrArg (fun g => g.hom ℓ) hnat
    rw [hnat']
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hv : stdVertex (k := m + 1) 0 = simplexFace i.succ (stdVertex 0) := by
      change stdVertex (k := m + 1) 0 = stdSimplex.map i.succ.succAbove (stdVertex 0)
      rw [stdSimplex.map_vertex]
      exact congrArg stdVertex (Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)).symm
    have hnat := localSystemHom_eqToHom φ (congrArg σ hv)
    have hnat' : (φ.app (σ (simplexFace i.succ (stdVertex 0)))).hom
        ((eqToHom (congrArg L₁.fiber (congrArg σ hv))).hom ℓ) =
        (eqToHom (congrArg L₂.fiber (congrArg σ hv))).hom
        ((φ.app (σ (stdVertex 0))).hom ℓ) := by
      simpa [AddCommGrpCat.hom_comp] using congrArg (fun g => g.hom ℓ) hnat
    congr 1

private lemma mapLocalChain_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) (m : ℕ) :
    (mapLocalChain f L m).comp (localBoundaryStep (pullbackLocalSystem f L) m) =
      (localBoundaryStep L m).comp (mapLocalChain f L (m + 1)) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.comp_apply, mapLocalChain, localBoundaryStep,
    DFinsupp.singleAddHom_apply, DFinsupp.sumAddHom_single, AddMonoidHom.add_apply,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, map_add, map_sum, map_zsmul]
  rfl

/-- Induced map on twisted homology from a morphism of local systems. -/
private noncomputable def mapLocalHomologyHom {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    LocalHomology X L₁ k →+ LocalHomology X L₂ k :=
  have hcycle : ∀ z : localCycle L₁ k, mapLocalChainHom φ k z.1 ∈ localCycle L₂ k := by
    intro z
    cases k with
    | zero => trivial
    | succ m =>
      change localBoundaryStep L₂ m (mapLocalChainHom φ (m + 1) z.1) = 0
      have h := congrArg (fun g => g z.1) (mapLocalChainHom_boundary φ m).symm
      simp only [AddMonoidHom.comp_apply] at h
      rw [h, show localBoundaryStep L₁ m z.1 = 0 from z.2, map_zero]
  let onCycle : localCycle L₁ k →+ localCycle L₂ k :=
    { toFun := fun z => ⟨mapLocalChainHom φ k z.1, hcycle z⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  QuotientAddGroup.map (localBoundarySub L₁ k) (localBoundarySub L₂ k) onCycle (by
    rintro z ⟨c, hc⟩
    refine ⟨mapLocalChainHom φ (k + 1) c, ?_⟩
    change localBoundaryStep L₂ k (mapLocalChainHom φ (k + 1) c) = mapLocalChainHom φ k z.1
    have h := congrArg (fun g => g c) (mapLocalChainHom_boundary φ k).symm
    simp only [AddMonoidHom.comp_apply] at h
    rw [h, hc]
    rfl)

private lemma mapLocalHomologyHom_mk {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (φ : LocalSystemHom L₁ L₂) (k : ℕ) (z : localCycle L₁ k) :
    mapLocalHomologyHom φ k (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk ⟨mapLocalChainHom φ k z.1, by
        cases k with
        | zero => trivial
        | succ m =>
          change localBoundaryStep L₂ m (mapLocalChainHom φ (m + 1) z.1) = 0
          have h := congrArg (fun g => g z.1) (mapLocalChainHom_boundary φ m).symm
          simp only [AddMonoidHom.comp_apply] at h
          rw [h, show localBoundaryStep L₁ m z.1 = 0 from z.2, map_zero]⟩ :=
  rfl

private lemma mapLocalHomologyHom_id {X : Type} [TopologicalSpace X] (L : LocalSystem X) (k : ℕ) :
    mapLocalHomologyHom (LocalSystemHom.id L) k = AddMonoidHom.id _ := by
  ext z
  change mapLocalHomologyHom (LocalSystemHom.id L) k (QuotientAddGroup.mk z) =
    QuotientAddGroup.mk z
  rw [mapLocalHomologyHom_mk]
  congr 1
  apply Subtype.ext
  simp [mapLocalChainHom_id]

private lemma mapLocalHomologyHom_comp {X : Type} [TopologicalSpace X]
    {L₁ L₂ L₃ : LocalSystem X} (ψ : LocalSystemHom L₂ L₃) (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    mapLocalHomologyHom (ψ.comp φ) k =
      (mapLocalHomologyHom ψ k).comp (mapLocalHomologyHom φ k) := by
  ext z
  change mapLocalHomologyHom (ψ.comp φ) k (QuotientAddGroup.mk z) =
    mapLocalHomologyHom ψ k (mapLocalHomologyHom φ k (QuotientAddGroup.mk z))
  simp only [mapLocalHomologyHom_mk]
  congr 1
  apply Subtype.ext
  simp [mapLocalChainHom_comp]

private lemma mapLocalHomologyHom_bijective_of_iso {X : Type} [TopologicalSpace X]
    {L₁ L₂ : LocalSystem X} (e : LocalSystemIso L₁ L₂) (k : ℕ) :
    Function.Bijective (mapLocalHomologyHom e.toHom k) := by
  have h1 : (mapLocalHomologyHom e.invHom k).comp (mapLocalHomologyHom e.toHom k) =
      AddMonoidHom.id _ := by
    rw [← mapLocalHomologyHom_comp]
    have : e.invHom.comp e.toHom = LocalSystemHom.id L₁ :=
      LocalSystemHom.ext fun x => e.hom_inv x
    rw [this, mapLocalHomologyHom_id]
  have h2 : (mapLocalHomologyHom e.toHom k).comp (mapLocalHomologyHom e.invHom k) =
      AddMonoidHom.id _ := by
    rw [← mapLocalHomologyHom_comp]
    have : e.toHom.comp e.invHom = LocalSystemHom.id L₂ :=
      LocalSystemHom.ext fun x => e.inv_hom x
    rw [this, mapLocalHomologyHom_id]
  refine ⟨Function.LeftInverse.injective (g := mapLocalHomologyHom e.invHom k) fun x =>
      congrArg (fun g => g x) h1,
    Function.RightInverse.surjective (g := mapLocalHomologyHom e.invHom k) fun y =>
      congrArg (fun g => g y) h2⟩

private lemma pullback_fiber_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) {k : ℕ} (σ : SingSimplex X k) :
    (pullbackLocalSystem f L).fiber (σ (stdVertex 0)) = L.fiber ((f.comp σ) (stdVertex 0)) :=
  rfl

private lemma eqToHom_hom_comp {A B C : AddCommGrpCat.{0}} (h1 : A = B) (h2 : B = C) (x : A) :
    (eqToHom h2).hom ((eqToHom h1).hom x) = (eqToHom (h1.trans h2)).hom x := by
  subst h1
  subst h2
  rfl

open Classical in
private lemma mapLocalChain_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : LocalSystem Y) (k : ℕ) [inst : DecidableEq (SingSimplex X k)]
    (σ : SingSimplex X k) (ℓ : (pullbackLocalSystem f L).fiber (σ (stdVertex 0))) :
    mapLocalChain f L k
      (DFinsupp.single
        (β := fun τ : SingSimplex X k => ((pullbackLocalSystem f L).fiber (τ (stdVertex 0)) : Type))
        σ ℓ) =
      DFinsupp.single (β := fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type))
        (f.comp σ) ((eqToHom (pullback_fiber_comp f L σ)).hom ℓ) := by
  have hdec : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst hdec
  simp [mapLocalChain]

/-- Naturality of `mapLocalChain` with respect to morphisms of local systems. -/
private lemma mapLocalChain_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {L₁ L₂ : LocalSystem Y} (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    (mapLocalChainHom φ k).comp (mapLocalChain f L₁ k) =
      (mapLocalChain f L₂ k).comp (mapLocalChainHom (φ.pullback f) k) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply,
    mapLocalChain_single, mapLocalChainHom_single]
  rfl

/-- Naturality of `mapLocalHomology` with respect to morphisms of local systems. -/
private lemma mapLocalHomology_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {L₁ L₂ : LocalSystem Y} (φ : LocalSystemHom L₁ L₂) (k : ℕ) :
    (mapLocalHomologyHom φ k).comp (mapLocalHomology f L₁ k) =
      (mapLocalHomology f L₂ k).comp (mapLocalHomologyHom (φ.pullback f) k) := by
  ext z
  change QuotientAddGroup.mk (⟨mapLocalChainHom φ k (mapLocalChain f L₁ k z.1), _⟩ : localCycle L₂ k) =
    QuotientAddGroup.mk (⟨mapLocalChain f L₂ k (mapLocalChainHom (φ.pullback f) k z.1), _⟩ : localCycle L₂ k)
  congr 1
  apply Subtype.ext
  exact congrArg (fun g => g z.1) (mapLocalChain_naturality f φ k)

/-- Functoriality of `mapLocalChain` under composition of continuous maps. -/
private lemma mapLocalChain_comp {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(W, X)) (f : C(X, Y)) (L : LocalSystem Y) (k : ℕ) :
    (mapLocalChain f L k).comp (mapLocalChain g (pullbackLocalSystem f L) k) =
      (mapLocalChain (f.comp g) L k).comp (mapLocalChainHom (pullbackCompIso g f L).toHom k) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply,
    mapLocalChain_single, mapLocalChainHom_single, pullbackCompIso]
  rw [eqToHom_hom_comp, eqToHom_hom_comp]
  rfl

/-- Functoriality of `mapLocalHomology` under composition of continuous maps. -/
private lemma mapLocalHomology_comp {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(W, X)) (f : C(X, Y)) (L : LocalSystem Y) (k : ℕ) :
    (mapLocalHomology f L k).comp (mapLocalHomology g (pullbackLocalSystem f L) k) =
      (mapLocalHomology (f.comp g) L k).comp
        (mapLocalHomologyHom (pullbackCompIso g f L).toHom k) := by
  ext z
  change QuotientAddGroup.mk
      (⟨mapLocalChain f L k (mapLocalChain g (pullbackLocalSystem f L) k z.1), _⟩ : localCycle L k) =
    QuotientAddGroup.mk
      (⟨mapLocalChain (f.comp g) L k (mapLocalChainHom (pullbackCompIso g f L).toHom k z.1), _⟩ : localCycle L k)
  congr 1
  apply Subtype.ext
  exact congrArg (fun h => h z.1) (mapLocalChain_comp g f L k)

/-- Congruence of `mapLocalChain` when `f₁ = f₂`. -/
private lemma mapLocalChain_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) (L : LocalSystem Y) (k : ℕ) :
    mapLocalChain f₁ L k =
      (mapLocalChain f₂ L k).comp (mapLocalChainHom (pullbackEqIso h L).toHom k) := by
  subst h
  simp [pullbackEqIso, mapLocalChainHom_id]

/-- Injectivity of `mapLocalChain` when `f` is injective. -/
private lemma mapLocalChain_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : Function.Injective f) (L : LocalSystem Y) (k : ℕ) :
    Function.Injective (mapLocalChain f L k) := by
  classical
  have hcomp_inj : Function.Injective (fun σ : SingSimplex X k => f.comp σ) := by
    intro σ₁ σ₂ h
    ext t
    exact hf (congrArg (fun τ => τ t) h)
  rw [injective_iff_map_eq_zero]
  intro z hz
  ext σ
  have hval : (mapLocalChain f L k z) (f.comp σ) = 0 := by rw [hz]; rfl
  have heval : ∀ c : LocalChain X (pullbackLocalSystem f L) k,
      (mapLocalChain f L k c) (f.comp σ) =
        (eqToHom (pullback_fiber_comp f L σ)).hom (c σ) := by
    intro c
    induction c using DFinsupp.induction with
    | h0 => simp
    | ha τ ℓ c hτ _ ih =>
      rw [map_add, DFinsupp.add_apply, ih, DFinsupp.add_apply, map_add, mapLocalChain_single]
      congr 1
      by_cases hστ : τ = σ
      · subst hστ
        simp
      · have hne : f.comp τ ≠ f.comp σ := fun h => hστ (hcomp_inj h)
        rw [DFinsupp.single_eq_of_ne hne.symm, DFinsupp.single_eq_of_ne (Ne.symm hστ), map_zero]
  rw [heval] at hval
  exact hval

/-! ### Part 2: Twisted Prism Homotopy Operator -/

/-- The natural isomorphism `τ_H : u₀^* L ≅ u₁^* L` induced by a homotopy `H : u₀.Homotopy u₁`. -/
private noncomputable def homotopyNatIso {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) :
    LocalSystemIso (pullbackLocalSystem u₀ L) (pullbackLocalSystem u₁ L) where
  toHom :=
    { app := fun x => L.transport (Path.Homotopic.Quotient.mk (H.evalAt x))
      naturality := fun γ => by
        induction γ using Quotient.ind with
        | _ p =>
          change L.transport (Path.Homotopic.Quotient.mk (p.map u₀.continuous)) ≫
              L.transport (Path.Homotopic.Quotient.mk (H.evalAt _)) =
            L.transport (Path.Homotopic.Quotient.mk (H.evalAt _)) ≫
              L.transport (Path.Homotopic.Quotient.mk (p.map u₁.continuous))
          rw [← L.transport_trans, ← L.transport_trans]
          congr 1
          exact Quotient.sound (homotopy_evalAt_naturality H p) }
  invHom :=
    { app := fun x => L.transport (Path.Homotopic.Quotient.mk (H.evalAt x).symm)
      naturality := fun γ => by
        induction γ using Quotient.ind with
        | _ p =>
          change L.transport (Path.Homotopic.Quotient.mk (p.map u₁.continuous)) ≫
              L.transport (Path.Homotopic.Quotient.mk (H.evalAt _).symm) =
            L.transport (Path.Homotopic.Quotient.mk (H.evalAt _).symm) ≫
              L.transport (Path.Homotopic.Quotient.mk (p.map u₀.continuous))
          rw [← L.transport_trans, ← L.transport_trans]
          congr 1
          have h := homotopy_evalAt_naturality H p
          have h3 : (((p.map u₁.continuous).trans (H.evalAt _).symm)).Homotopic
              (((H.evalAt _).symm.trans (p.map u₀.continuous))) := by
            have h4 := (h.symm.hcomp (Path.Homotopic.refl (H.evalAt _).symm))
            have h5 : (((H.evalAt _).trans (p.map u₁.continuous)).trans (H.evalAt _).symm).Homotopic
                (((p.map u₀.continuous).trans ((H.evalAt _).trans (H.evalAt _).symm))) :=
              h4.trans (Path.Homotopic.trans_assoc _ _ _)
            have h6 : (((H.evalAt _).symm.trans
                (((H.evalAt _).trans (p.map u₁.continuous)).trans (H.evalAt _).symm))).Homotopic
                (((H.evalAt _).symm.trans
                  ((p.map u₀.continuous).trans ((H.evalAt _).trans (H.evalAt _).symm)))) :=
              (Path.Homotopic.refl _).hcomp h5
            have hL : (((H.evalAt _).symm.trans
                (((H.evalAt _).trans (p.map u₁.continuous)).trans (H.evalAt _).symm))).Homotopic
                ((p.map u₁.continuous).trans (H.evalAt _).symm) := by
              refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
              refine ((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (Path.Homotopic.refl _)).trans ?_
              refine (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).hcomp
                (Path.Homotopic.refl _)).trans ?_
              exact (Path.Homotopic.refl_trans _).hcomp (Path.Homotopic.refl _)
            have hR : (((H.evalAt _).symm.trans
                ((p.map u₀.continuous).trans ((H.evalAt _).trans (H.evalAt _).symm)))).Homotopic
                ((H.evalAt _).symm.trans (p.map u₀.continuous)) := by
              refine (Path.Homotopic.refl _).hcomp ?_
              exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm _)).trans
                (Path.Homotopic.trans_refl _)
            exact hL.symm.trans (h6.trans hR)
          exact Quotient.sound h3 }
  hom_inv x := by
    change L.transport (Path.Homotopic.Quotient.mk (H.evalAt x)) ≫
      L.transport (Path.Homotopic.Quotient.mk (H.evalAt x).symm) = 𝟙 (L.fiber (u₀ x))
    rw [← L.transport_trans]
    have : (Path.Homotopic.Quotient.mk (H.evalAt x)).trans
        (Path.Homotopic.Quotient.mk (H.evalAt x).symm) =
        Path.Homotopic.Quotient.refl _ :=
      Quotient.sound (Path.Homotopic.trans_symm (H.evalAt x))
    rw [this, L.transport_refl]
  inv_hom x := by
    change L.transport (Path.Homotopic.Quotient.mk (H.evalAt x).symm) ≫
      L.transport (Path.Homotopic.Quotient.mk (H.evalAt x)) = 𝟙 (L.fiber (u₁ x))
    rw [← L.transport_trans]
    have : (Path.Homotopic.Quotient.mk (H.evalAt x).symm).trans
        (Path.Homotopic.Quotient.mk (H.evalAt x)) =
        Path.Homotopic.Quotient.refl _ :=
      Quotient.sound (Path.Homotopic.symm_trans (H.evalAt x))
    rw [this, L.transport_refl]

/-- Surjection `Fin (k + 2) → Fin (k + 1)` collapsing `j` and `j + 1` to `j`. -/
private def prismProj {k : ℕ} (j : Fin (k + 1)) (a : Fin (k + 2)) : Fin (k + 1) :=
  if h : a.1 ≤ j.1 then ⟨a.1, Nat.lt_of_le_of_lt h j.2⟩
  else ⟨a.1 - 1, by omega⟩

/-- The `j`-th prism simplex `Δ^{k+1} → I × Δ^k`. -/
private noncomputable def prismMap (k : ℕ) (j : Fin (k + 1)) :
    C(TopSimplex (k + 1), unitInterval × TopSimplex k) where
  toFun t :=
    (⟨∑ r : Fin (k + 2), if j.1 < r.1 then (t : Fin (k + 2) → ℝ) r else 0,
      ⟨Finset.sum_nonneg fun r _ => by
          split_ifs
          · exact stdSimplex.zero_le t r
          · exact le_rfl,
       by
         calc
           (∑ r : Fin (k + 2), if j.1 < r.1 then (t : Fin (k + 2) → ℝ) r else 0)
             ≤ ∑ r : Fin (k + 2), (t : Fin (k + 2) → ℝ) r := by
                 refine Finset.sum_le_sum fun r _ => ?_
                 split_ifs
                 · exact le_rfl
                 · exact stdSimplex.zero_le t r
           _ = 1 := stdSimplex.sum_eq_one t⟩⟩,
     stdSimplex.map (prismProj j) t)
  continuous_toFun := by
    refine Continuous.prodMk ?_ (stdSimplex.continuous_map (prismProj j))
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum _ fun r _ => ?_
    by_cases hr : j.1 < r.1
    · simp only [hr, ite_true]
      exact (continuous_apply r).comp continuous_subtype_val
    · simp only [hr, ite_false]
      exact continuous_const

/-- Key sum formula for evaluating the `I`-coordinate of `prismMap` on `stdSimplex.map g t`. -/
private lemma prismMap_fst_map {k m : ℕ} (j : Fin (k + 1)) (g : Fin (m + 1) → Fin (k + 2))
    (t : TopSimplex m) :
    ((prismMap k j (stdSimplex.map g t)).1 : ℝ) =
      ∑ a : Fin (m + 1), if j.1 < (g a).1 then (t : Fin (m + 1) → ℝ) a else 0 := by
  simp only [prismMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  trans (∑ r : Fin (k + 2), ∑ a ∈ Finset.univ.filter (fun a => g a = r),
      if j.1 < (g a).1 then (t : Fin (m + 1) → ℝ) a else 0)
  · refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : j.1 < r.1
    · simp only [hr, ite_true]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hga : g a = r := (Finset.mem_filter.mp ha).2
      simp [hga, hr]
    · simp only [hr, ite_false]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have hga : g a = r := (Finset.mem_filter.mp ha).2
      simp [hga, hr]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

private lemma prismMap_v0 (k : ℕ) (j : Fin (k + 1)) :
    prismMap k j (stdVertex (k := k + 1) 0) = ((0 : unitInterval), stdVertex (k := k) 0) := by
  apply Prod.ext
  · apply Subtype.ext
    change (∑ r : Fin (k + 2), if j.1 < r.1 then (stdVertex (k := k + 1) 0 : Fin (k + 2) → ℝ) r else 0) = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · have hne : r ≠ 0 := by
        intro h0
        subst h0
        exact Nat.not_lt_zero j.1 hr
      simp [hne]
    · rfl
  · change stdSimplex.map (prismProj j) (stdSimplex.vertex 0) = stdSimplex.vertex 0
    rw [stdSimplex.map_vertex]
    exact congrArg stdSimplex.vertex (Fin.ext (by simp [prismProj]))

private lemma prismMap_zero_v1 (k : ℕ) :
    prismMap k 0 (simplexFace (k := k) 0 (stdVertex 0)) = ((1 : unitInterval), stdVertex (k := k) 0) := by
  have hv1 : simplexFace (k := k) 0 (stdVertex 0) = stdVertex (k := k + 1) ⟨1, by omega⟩ := by
    change stdSimplex.map (0 : Fin (k + 2)).succAbove (stdSimplex.vertex 0) = _
    rw [stdSimplex.map_vertex]
    rfl
  rw [hv1]
  apply Prod.ext
  · apply Subtype.ext
    change (∑ r : Fin (k + 2), if (0 : Fin (k + 1)).1 < r.1 then
        (stdVertex (k := k + 1) ⟨1, by omega⟩ : Fin (k + 2) → ℝ) r else 0) = 1
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro r _ hne
      split_ifs
      · rw [stdSimplex.vertex_coe]
        exact Pi.single_eq_of_ne hne 1
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · change stdSimplex.map (prismProj 0) (stdSimplex.vertex ⟨1, by omega⟩) = stdSimplex.vertex 0
    rw [stdSimplex.map_vertex]
    exact congrArg stdSimplex.vertex (Fin.ext (by simp [prismProj]))

private lemma prismMap_succ_v1 (m : ℕ) (r : Fin (m + 1)) :
    prismMap (m + 1) r.succ (simplexFace (k := m + 1) 0 (stdVertex 0)) =
      ((0 : unitInterval), simplexFace (k := m) 0 (stdVertex 0)) := by
  have hv1 : simplexFace (k := m + 1) 0 (stdVertex 0) = stdVertex (k := m + 2) ⟨1, by omega⟩ := by
    change stdSimplex.map (0 : Fin (m + 3)).succAbove (stdSimplex.vertex 0) = _
    rw [stdSimplex.map_vertex]
    rfl
  have hv1' : simplexFace (k := m) 0 (stdVertex 0) = stdVertex (k := m + 1) ⟨1, by omega⟩ := by
    change stdSimplex.map (0 : Fin (m + 2)).succAbove (stdSimplex.vertex 0) = _
    rw [stdSimplex.map_vertex]
    rfl
  rw [hv1, hv1']
  apply Prod.ext
  · apply Subtype.ext
    change (∑ a : Fin (m + 3), if r.succ.1 < a.1 then
        (stdVertex (k := m + 2) ⟨1, by omega⟩ : Fin (m + 3) → ℝ) a else 0) = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · have hne : a ≠ ⟨1, by omega⟩ := by
        intro h1
        rw [h1] at ha
        simp only [Fin.val_succ] at ha
        omega
      rw [stdSimplex.vertex_coe]
      exact Pi.single_eq_of_ne hne 1
    · rfl
  · change stdSimplex.map (prismProj r.succ) (stdSimplex.vertex ⟨1, by omega⟩) =
        stdSimplex.vertex ⟨1, by omega⟩
    rw [stdSimplex.map_vertex]
    exact congrArg stdSimplex.vertex (Fin.ext (by simp [prismProj]))

/-- Face identity Case 1: `prismMap k 0 ∘ simplexFace 0 = (1, id)`. -/
private lemma prismMap_comp_face_zero_zero (k : ℕ) :
    (prismMap k 0).comp (simplexFace 0) =
      (ContinuousMap.const _ (1 : unitInterval)).prodMk (ContinuousMap.id _) := by
  ext t
  · change ((prismMap k 0 (stdSimplex.map (0 : Fin (k + 2)).succAbove t)).1 : ℝ) = 1
    rw [prismMap_fst_map]
    have : ∀ a : Fin (k + 1), (0 : Fin (k + 1)).1 < ((0 : Fin (k + 2)).succAbove a).1 := by
      intro a
      simp
    simp_rw [this, ite_true]
    exact stdSimplex.sum_eq_one t
  · change (stdSimplex.map (prismProj 0) (stdSimplex.map (0 : Fin (k + 2)).succAbove t) :
        Fin (k + 1) → ℝ) _ = (t : Fin (k + 1) → ℝ) _
    rw [stdSimplex.map_comp_apply]
    have hcomp : prismProj 0 ∘ (0 : Fin (k + 2)).succAbove = id := by
      funext a
      apply Fin.ext
      simp [prismProj, Fin.succAbove_zero]
    rw [hcomp, stdSimplex.map_id_apply]

/-- Face identity Case 2: `prismMap k (last k) ∘ simplexFace (last (k+1)) = (0, id)`. -/
private lemma prismMap_comp_face_last_last (k : ℕ) :
    (prismMap k (Fin.last k)).comp (simplexFace (Fin.last (k + 1))) =
      (ContinuousMap.const _ (0 : unitInterval)).prodMk (ContinuousMap.id _) := by
  ext t
  · change ((prismMap k (Fin.last k) (stdSimplex.map (Fin.last (k + 1)).succAbove t)).1 : ℝ) = 0
    rw [prismMap_fst_map]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hnot : ¬ (Fin.last k).1 < ((Fin.last (k + 1)).succAbove a).1 := by
      simp only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc]
      omega
    rw [if_neg hnot]
  · change (stdSimplex.map (prismProj (Fin.last k))
        (stdSimplex.map (Fin.last (k + 1)).succAbove t) : Fin (k + 1) → ℝ) _ =
      (t : Fin (k + 1) → ℝ) _
    rw [stdSimplex.map_comp_apply]
    have hcomp : prismProj (Fin.last k) ∘ (Fin.last (k + 1)).succAbove = id := by
      funext a
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, prismProj, Fin.succAbove_last, Fin.val_castSucc,
        Fin.val_last]
      have ha : a.1 ≤ k := Nat.le_of_lt_succ a.2
      simp [ha]
    rw [hcomp, stdSimplex.map_id_apply]

/-- Face identity Case 3 (diagonal cancellation):
`prismMap (m+1) r.castSucc ∘ simplexFace r.succ.castSucc = prismMap (m+1) r.succ ∘ simplexFace r.succ.castSucc`. -/
private lemma prismMap_comp_face_diag (m : ℕ) (r : Fin (m + 1)) :
    (prismMap (m + 1) r.castSucc).comp (simplexFace r.succ.castSucc) =
      (prismMap (m + 1) r.succ).comp (simplexFace r.succ.castSucc) := by
  ext t
  · change ((prismMap (m + 1) r.castSucc
        (stdSimplex.map r.succ.castSucc.succAbove t)).1 : ℝ) =
      ((prismMap (m + 1) r.succ
        (stdSimplex.map r.succ.castSucc.succAbove t)).1 : ℝ)
    rw [prismMap_fst_map, prismMap_fst_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : r.castSucc.1 < (r.succ.castSucc.succAbove a).1 ↔
        r.succ.1 < (r.succ.castSucc.succAbove a).1 := by
      by_cases ha : a.castSucc < r.succ.castSucc
      · rw [Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
        omega
    rw [if_congr hiff rfl rfl]
  · change (stdSimplex.map (prismProj r.castSucc)
        (stdSimplex.map r.succ.castSucc.succAbove t) : Fin (m + 2) → ℝ) _ =
      (stdSimplex.map (prismProj r.succ)
        (stdSimplex.map r.succ.castSucc.succAbove t) : Fin (m + 2) → ℝ) _
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    have hcomp : prismProj r.castSucc ∘ r.succ.castSucc.succAbove =
        prismProj r.succ ∘ r.succ.castSucc.succAbove := by
      funext a
      apply Fin.ext
      by_cases ha : a.castSucc < r.succ.castSucc
      · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha
        simp only [prismProj, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      · rw [Function.comp_apply, Function.comp_apply,
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha
        simp only [prismProj, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
    rw [hcomp]

/-- Face identity Subcases 5a & 5b (`p.1 ≤ r.1`):
`prismMap (m+1) r.succ ∘ simplexFace p.castSucc = (id × simplexFace p) ∘ prismMap m r`. -/
private lemma prismMap_comp_face_upper (m : ℕ) (r : Fin (m + 1)) (p : Fin (m + 2))
    (hpr : p.1 ≤ r.1) :
    (prismMap (m + 1) r.succ).comp (simplexFace p.castSucc) =
      ((ContinuousMap.id unitInterval).prodMap (simplexFace p)).comp (prismMap m r) := by
  ext t
  · change ((prismMap (m + 1) r.succ (stdSimplex.map p.castSucc.succAbove t)).1 : ℝ) =
      ((prismMap m r t).1 : ℝ)
    rw [prismMap_fst_map]
    change (∑ a : Fin (m + 2), if r.succ.1 < (p.castSucc.succAbove a).1 then
        (t : Fin (m + 2) → ℝ) a else 0) =
      ∑ a : Fin (m + 2), if r.1 < a.1 then (t : Fin (m + 2) → ℝ) a else 0
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : r.succ.1 < (p.castSucc.succAbove a).1 ↔ r.1 < a.1 := by
      by_cases ha : a.castSucc < p.castSucc
      · rw [Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
        omega
    rw [if_congr hiff rfl rfl]
  · change (stdSimplex.map (prismProj r.succ)
        (stdSimplex.map p.castSucc.succAbove t) : Fin (m + 2) → ℝ) _ =
      (stdSimplex.map p.succAbove (stdSimplex.map (prismProj r) t) : Fin (m + 2) → ℝ) _
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    have hcomp : prismProj r.succ ∘ p.castSucc.succAbove = p.succAbove ∘ prismProj r := by
      funext a
      apply Fin.ext
      by_cases ha : a.castSucc < p.castSucc
      · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc] at ha
        have h1 : a.1 ≤ r.1 := by omega
        have ha' : (⟨a.1, Nat.lt_of_le_of_lt h1 r.2⟩ : Fin (m + 1)).castSucc < p := by
          change a.1 < p.1; exact ha
        simp only [prismProj, h1, dite_true, Fin.succAbove_of_castSucc_lt _ _ ha',
          Fin.val_castSucc, Fin.val_succ]
        split_ifs
        · dsimp
        · dsimp; omega
      · rw [Function.comp_apply, Function.comp_apply,
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc] at ha
        by_cases har : a.1 ≤ r.1
        · have ha' : p ≤ (⟨a.1, Nat.lt_of_le_of_lt har r.2⟩ : Fin (m + 1)).castSucc := by
            change p.1 ≤ a.1; omega
          simp only [prismProj, har, dite_true, Fin.succAbove_of_le_castSucc _ _ ha',
            Fin.val_succ]
          split_ifs
          · dsimp
          · dsimp; omega
        · have ha' : p ≤ (⟨a.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by
            change p.1 ≤ a.1 - 1; omega
          simp only [prismProj, har, dite_false, Fin.succAbove_of_le_castSucc _ _ ha',
            Fin.val_succ]
          split_ifs
          · dsimp; omega
          · dsimp; omega
    rw [hcomp]

/-- Face identity Subcase 5c (`r.1 < p.1`):
`prismMap (m+1) r.castSucc ∘ simplexFace p.succ = (id × simplexFace p) ∘ prismMap m r`. -/
private lemma prismMap_comp_face_lower (m : ℕ) (r : Fin (m + 1)) (p : Fin (m + 2))
    (hrp : r.1 < p.1) :
    (prismMap (m + 1) r.castSucc).comp (simplexFace p.succ) =
      ((ContinuousMap.id unitInterval).prodMap (simplexFace p)).comp (prismMap m r) := by
  ext t
  · change ((prismMap (m + 1) r.castSucc (stdSimplex.map p.succ.succAbove t)).1 : ℝ) =
      ((prismMap m r t).1 : ℝ)
    rw [prismMap_fst_map]
    change (∑ a : Fin (m + 2), if r.castSucc.1 < (p.succ.succAbove a).1 then
        (t : Fin (m + 2) → ℝ) a else 0) =
      ∑ a : Fin (m + 2), if r.1 < a.1 then (t : Fin (m + 2) → ℝ) a else 0
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : r.castSucc.1 < (p.succ.succAbove a).1 ↔ r.1 < a.1 := by
      by_cases ha : a.castSucc < p.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha ⊢
        omega
    rw [if_congr hiff rfl rfl]
  · change (stdSimplex.map (prismProj r.castSucc)
        (stdSimplex.map p.succ.succAbove t) : Fin (m + 2) → ℝ) _ =
      (stdSimplex.map p.succAbove (stdSimplex.map (prismProj r) t) : Fin (m + 2) → ℝ) _
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    have hcomp : prismProj r.castSucc ∘ p.succ.succAbove = p.succAbove ∘ prismProj r := by
      funext a
      apply Fin.ext
      by_cases ha : a.castSucc < p.succ
      · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ ha]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha
        by_cases har : a.1 ≤ r.1
        · have ha' : (⟨a.1, Nat.lt_of_le_of_lt har r.2⟩ : Fin (m + 1)).castSucc < p := by
            change a.1 < p.1; omega
          simp only [prismProj, har, dite_true, Fin.succAbove_of_castSucc_lt _ _ ha',
            Fin.val_castSucc, Fin.val_mk]
        · have ha' : (⟨a.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < p := by
            change a.1 - 1 < p.1; omega
          simp only [prismProj, har, dite_false, Fin.succAbove_of_castSucc_lt _ _ ha',
            Fin.val_castSucc, Fin.val_mk]
      · rw [Function.comp_apply, Function.comp_apply,
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at ha
        have har : ¬ a.1 ≤ r.1 := by omega
        have ha' : p ≤ (⟨a.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by
          change p.1 ≤ a.1 - 1; omega
        simp only [prismProj, har, dite_false, Fin.succAbove_of_le_castSucc _ _ ha',
          Fin.val_succ, Fin.val_castSucc]
        split_ifs
        · dsimp; omega
        · dsimp; omega
    rw [hcomp]

open Classical in
/-- Helper: `DFinsupp.single` congruence when both simplex and coefficient are related by `eqToHom`. -/
private lemma dfinsupp_single_congr {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y) {k : ℕ}
    {σ₁ σ₂ : SingSimplex Y k} (hσ : σ₁ = σ₂)
    (ℓ₁ : L.fiber (σ₁ (stdVertex 0))) (ℓ₂ : L.fiber (σ₂ (stdVertex 0)))
    (hℓ : (eqToHom (congrArg (fun τ : SingSimplex Y k => L.fiber (τ (stdVertex 0))) hσ)).hom ℓ₁ = ℓ₂) :
    DFinsupp.single (β := fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type)) σ₁ ℓ₁ =
      DFinsupp.single (β := fun τ : SingSimplex Y k => (L.fiber (τ (stdVertex 0)) : Type)) σ₂ ℓ₂ := by
  subst hσ
  simp only [eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply] at hℓ
  rw [hℓ]

/-- The `j`-th prism singular `(k+1)`-simplex associated to `H` and `σ : SingSimplex K k`. -/
private noncomputable def prismSimplex {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) {k : ℕ} (σ : SingSimplex K k) (j : Fin (k + 1)) :
    SingSimplex Y (k + 1) :=
  H.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap k j))

private lemma prismSimplex_v0 {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) {k : ℕ} (σ : SingSimplex K k) (j : Fin (k + 1)) :
    prismSimplex H σ j (stdVertex 0) = u₀ (σ (stdVertex 0)) := by
  change H (prismMap k j (stdVertex 0) |>.1, σ (prismMap k j (stdVertex 0) |>.2)) = _
  rw [prismMap_v0]
  exact H.apply_zero (σ (stdVertex 0))

private lemma prismSimplex_fiber_eq {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) {k : ℕ} (σ : SingSimplex K k)
    (j : Fin (k + 1)) :
    (pullbackLocalSystem u₀ L).fiber (σ (stdVertex 0)) =
      L.fiber (prismSimplex H σ j (stdVertex 0)) :=
  congrArg L.fiber (prismSimplex_v0 H σ j).symm

open Classical in
/-- Twisted prism operator `P_k : C_k(K; u₀^* L) →+ C_{k+1}(Y; L)`. -/
private noncomputable def prismOp {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) (k : ℕ) :
    LocalChain K (pullbackLocalSystem u₀ L) k →+ LocalChain Y L (k + 1) :=
  DFinsupp.sumAddHom fun σ : SingSimplex K k =>
    ∑ j : Fin (k + 1),
      ((-1 : ℤ) ^ j.1) •
        (DFinsupp.singleAddHom
          (fun τ : SingSimplex Y (k + 1) => (L.fiber (τ (stdVertex 0)) : Type))
          (prismSimplex H σ j)).comp
          (eqToHom (prismSimplex_fiber_eq H L σ j)).hom

open Classical in
private lemma prismOp_single {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) (k : ℕ)
    [inst : DecidableEq (SingSimplex K k)]
    (σ : SingSimplex K k) (ℓ : (pullbackLocalSystem u₀ L).fiber (σ (stdVertex 0))) :
    prismOp H L k
      (DFinsupp.single
        (β := fun τ : SingSimplex K k => ((pullbackLocalSystem u₀ L).fiber (τ (stdVertex 0)) : Type))
        σ ℓ) =
      ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.1) •
        DFinsupp.single (β := fun τ : SingSimplex Y (k + 1) => (L.fiber (τ (stdVertex 0)) : Type))
          (prismSimplex H σ j) ((eqToHom (prismSimplex_fiber_eq H L σ j)).hom ℓ) := by
  have hdec : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst hdec
  simp [prismOp]

/-- Helper: `L.transport` along a path homotopic to a mapped edge, respecting `eqToHom` at endpoints. -/
private lemma transport_eqToHom_of_homotopic {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y)
    {x₁ x₂ y₁ y₂ : Y} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : Path x₁ y₁) (q : Path x₂ y₂)
    (h : (p.cast hx.symm hy.symm).Homotopic q) :
    L.transport (⟦p⟧ : Path.Homotopic.Quotient _ _) ≫ eqToHom (congrArg L.fiber hy) =
      eqToHom (congrArg L.fiber hx) ≫ L.transport (⟦q⟧ : Path.Homotopic.Quotient _ _) := by
  subst hx
  subst hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  congr 1
  exact Quotient.sound h

/-- Edge path of `prismSimplex H σ 0` is homotopic to `H.evalAt (σ v₀)`. -/
private lemma prism_edge_zero_homotopic {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) {k : ℕ} (σ : SingSimplex K k) :
    (((simplexEdge k).map (prismSimplex H σ 0).continuous).cast
      (prismSimplex_v0 H σ 0).symm
      (by
        symm
        change H (prismMap k 0 (simplexFace 0 (stdVertex 0)) |>.1,
          σ (prismMap k 0 (simplexFace 0 (stdVertex 0)) |>.2)) = u₁ (σ (stdVertex 0))
        rw [prismMap_zero_v1]
        exact H.apply_one (σ (stdVertex 0)))).Homotopic
      (H.evalAt (σ (stdVertex 0))) := by
  let M : C(unitInterval × TopSimplex k, Y) :=
    H.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap σ)
  let p₁ : Path ((0 : unitInterval), stdVertex (k := k) 0) ((1 : unitInterval), stdVertex (k := k) 0) :=
    ((simplexEdge k).map (prismMap k 0).continuous).cast (prismMap_v0 k 0).symm (prismMap_zero_v1 k).symm
  let p₂ : Path ((0 : unitInterval), stdVertex (k := k) 0) ((1 : unitInterval), stdVertex (k := k) 0) :=
    { toFun := fun t => (t, stdVertex 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  have hp : p₁.Homotopic p₂ := path_homotopic_unitInterval_prod_simplex p₁ p₂
  have hM : (p₁.map M.continuous).Homotopic (p₂.map M.continuous) := hp.map M
  have hx : M (0, stdVertex 0) = u₀ (σ (stdVertex 0)) := H.apply_zero _
  have hy : M (1, stdVertex 0) = u₁ (σ (stdVertex 0)) := H.apply_one _
  have hL : p₁.map M.continuous =
      (((simplexEdge k).map (prismSimplex H σ 0).continuous).cast
        (prismSimplex_v0 H σ 0).symm
        (by
          symm
          change H (prismMap k 0 (simplexFace 0 (stdVertex 0)) |>.1,
            σ (prismMap k 0 (simplexFace 0 (stdVertex 0)) |>.2)) = u₁ (σ (stdVertex 0))
          rw [prismMap_zero_v1]
          exact H.apply_one (σ (stdVertex 0)))).cast hx hy := by
    ext t; rfl
  have hR : p₂.map M.continuous = (H.evalAt (σ (stdVertex 0))).cast hx hy := by
    ext t; rfl
  rw [hL, hR] at hM
  exact path_homotopic_of_cast hx hy hM

/-- Edge path of `prismSimplex H σ r.succ` is homotopic to `(simplexEdge m).map (u₀ ∘ σ)`. -/
private lemma prism_edge_succ_homotopic {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) {m : ℕ} (σ : SingSimplex K (m + 1)) (r : Fin (m + 1)) :
    (((simplexEdge (m + 1)).map (prismSimplex H σ r.succ).continuous).cast
      (prismSimplex_v0 H σ r.succ).symm
      (by
        symm
        change H (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.1,
          σ (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.2)) =
          u₀ (σ (simplexFace 0 (stdVertex 0)))
        rw [prismMap_succ_v1]
        exact H.apply_zero _)).Homotopic
      ((simplexEdge m).map (u₀.comp σ).continuous) := by
  let M : C(unitInterval × TopSimplex (m + 1), Y) :=
    H.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap σ)
  let p₁ : Path ((0 : unitInterval), stdVertex (k := m + 1) 0)
      ((0 : unitInterval), simplexFace (k := m) 0 (stdVertex 0)) :=
    ((simplexEdge (m + 1)).map (prismMap (m + 1) r.succ).continuous).cast
      (prismMap_v0 (m + 1) r.succ).symm (prismMap_succ_v1 m r).symm
  let p₂ : Path ((0 : unitInterval), stdVertex (k := m + 1) 0)
      ((0 : unitInterval), simplexFace (k := m) 0 (stdVertex 0)) :=
    { toFun := fun t => (0, simplexEdge m t)
      continuous_toFun := continuous_const.prodMk (simplexEdge m).continuous
      source' := by simp
      target' := by simp }
  have hp : p₁.Homotopic p₂ := path_homotopic_unitInterval_prod_simplex p₁ p₂
  have hM : (p₁.map M.continuous).Homotopic (p₂.map M.continuous) := hp.map M
  have hx : M (0, stdVertex 0) = (u₀.comp σ) (stdVertex 0) := H.apply_zero _
  have hy : M (0, simplexFace 0 (stdVertex 0)) = (u₀.comp σ) (simplexFace 0 (stdVertex 0)) :=
    H.apply_zero _
  have hL : p₁.map M.continuous =
      (((simplexEdge (m + 1)).map (prismSimplex H σ r.succ).continuous).cast
        (prismSimplex_v0 H σ r.succ).symm
        (by
          symm
          change H (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.1,
            σ (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.2)) =
            u₀ (σ (simplexFace 0 (stdVertex 0)))
          rw [prismMap_succ_v1]
          exact H.apply_zero _)).cast hx hy := by
    ext t; rfl
  have hR : p₂.map M.continuous = ((simplexEdge m).map (u₀.comp σ).continuous).cast hx hy := by
    ext t
    change H (0, σ (simplexEdge m t)) = u₀ (σ (simplexEdge m t))
    exact H.apply_zero _
  rw [hL, hR] at hM
  exact path_homotopic_of_cast hx hy hM

open Classical in
/-- The `i`-th face summand of `localBoundaryStep L k` applied to `(τ, v)`. -/
private noncomputable def boundaryFaceTerm {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y)
    {k : ℕ} (τ : SingSimplex Y (k + 1)) (v : L.fiber (τ (stdVertex 0))) (i : Fin (k + 2)) :
    LocalChain Y L k :=
  Fin.cases
    (DFinsupp.single (β := fun η : SingSimplex Y k => (L.fiber (η (stdVertex 0)) : Type))
      (τ.comp (simplexFace 0)) ((L.transport ⟦(simplexEdge k).map τ.continuous⟧).hom v))
    (fun s => ((-1 : ℤ) ^ (s.1 + 1)) •
      DFinsupp.single (β := fun η : SingSimplex Y k => (L.fiber (η (stdVertex 0)) : Type))
        (τ.comp (simplexFace s.succ))
        ((eqToHom (congrArg (fun x => L.fiber (τ x))
          (by
            change stdVertex (k := k + 1) 0 = stdSimplex.map s.succ.succAbove (stdVertex 0)
            rw [stdSimplex.map_vertex]
            exact congrArg stdVertex (Fin.succAbove_of_castSucc_lt s.succ 0 (Fin.succ_pos s)).symm))).hom v))
    i

open Classical in
private lemma localBoundaryStep_single_eq_sum {Y : Type} [TopologicalSpace Y] (L : LocalSystem Y)
    (k : ℕ) [inst : DecidableEq (SingSimplex Y (k + 1))]
    (τ : SingSimplex Y (k + 1)) (v : L.fiber (τ (stdVertex 0))) :
    localBoundaryStep L k
      (DFinsupp.single (β := fun η : SingSimplex Y (k + 1) => (L.fiber (η (stdVertex 0)) : Type)) τ v) =
      ∑ i : Fin (k + 2), boundaryFaceTerm L τ v i := by
  have hdec : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst hdec
  rw [Fin.sum_univ_succ]
  simp only [localBoundaryStep, DFinsupp.sumAddHom_single, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
    DFinsupp.singleAddHom_apply, boundaryFaceTerm, Fin.cases_zero, Fin.cases_succ]

/-- Degree-0 prism homotopy identity: `∂₁ P₀ = u₁_# τ_H - u₀_#`. -/
private lemma prism_homotopy_zero {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) :
    (localBoundaryStep L 0).comp (prismOp H L 0) =
      (mapLocalChain u₁ L 0).comp (mapLocalChainHom (homotopyNatIso H L).toHom 0) -
        mapLocalChain u₀ L 0 := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, DFinsupp.singleAddHom_apply]
  rw [prismOp_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
    mapLocalChainHom_single, mapLocalChain_single, mapLocalChain_single]
  rw [localBoundaryStep_single_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [boundaryFaceTerm, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, zero_add, pow_one,
    neg_one_zsmul]
  rw [sub_eq_add_neg]
  congr 1
  · have hσ : (prismSimplex H σ 0).comp (simplexFace 0) = u₁.comp σ := by
      ext t
      change H (((prismMap 0 0).comp (simplexFace 0) t).1, σ (((prismMap 0 0).comp (simplexFace 0) t).2)) =
        u₁ (σ t)
      rw [prismMap_comp_face_zero_zero]
      exact H.apply_one (σ t)
    refine dfinsupp_single_congr L hσ _ _ ?_
    have htr := transport_eqToHom_of_homotopic L (prismSimplex_v0 H σ 0)
      (by
        change H (prismMap 0 0 (simplexFace 0 (stdVertex 0)) |>.1,
          σ (prismMap 0 0 (simplexFace 0 (stdVertex 0)) |>.2)) = u₁ (σ (stdVertex 0))
        rw [prismMap_zero_v1]
        exact H.apply_one (σ (stdVertex 0)))
      ((simplexEdge 0).map (prismSimplex H σ 0).continuous)
      (H.evalAt (σ (stdVertex 0)))
      (prism_edge_zero_homotopic H σ)
    have htr' := congrArg (fun g => g.hom ((eqToHom (prismSimplex_fiber_eq H L σ 0)).hom ℓ)) htr
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at htr'
    rw [eqToHom_hom_comp] at htr'
    exact htr'.trans rfl
  · congr 1
    have hσ : (prismSimplex H σ 0).comp (simplexFace (Fin.last 1)) = u₀.comp σ := by
      ext t
      change H (((prismMap 0 (Fin.last 0)).comp (simplexFace (Fin.last 1)) t).1,
        σ (((prismMap 0 (Fin.last 0)).comp (simplexFace (Fin.last 1)) t).2)) = u₀ (σ t)
      rw [prismMap_comp_face_last_last]
      exact H.apply_zero (σ t)
    refine dfinsupp_single_congr L hσ _ _ ?_
    rw [eqToHom_hom_comp, eqToHom_hom_comp]

/-- Combinatorial identity: splitting a double sum over `j : Fin (m + 2)` and `i : Fin (m + 3)`
into the diagonal telescope (`i = j`, `i = j + 1`), upper triangle (`i < j`), and lower triangle
(`j + 1 < i`). -/
private lemma double_sum_prism_split {G : Type*} [AddCommGroup G] (m : ℕ)
    (A : Fin (m + 3) → Fin (m + 2) → G) :
    (∑ j : Fin (m + 2), ∑ i : Fin (m + 3), A i j) =
      (∑ j : Fin (m + 2), (A j.castSucc j + A j.succ j)) +
      (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => p.1 ≤ r.1),
        A p.castSucc r.succ) +
      (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => r.1 < p.1),
        A p.succ r.castSucc) := by
  have hinner : ∀ j : Fin (m + 2),
      (∑ i : Fin (m + 3), A i j) =
        (A j.castSucc j + A j.succ j) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < j.1), A i j) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => j.1 + 1 < i.1), A i j) := by
    intro j
    let s1 : Finset (Fin (m + 3)) := {j.castSucc, j.succ}
    let s2 : Finset (Fin (m + 3)) := Finset.univ.filter (fun i : Fin (m + 3) => i.1 < j.1)
    let s3 : Finset (Fin (m + 3)) := Finset.univ.filter (fun i : Fin (m + 3) => j.1 + 1 < i.1)
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [s1, Finset.mem_insert, Finset.mem_singleton] at hi1
      simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      rcases hi1 with rfl | rfl <;> simp at hi2
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]
      intro i hi12 hi3
      simp only [s1, s2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hi12
      simp only [s3, Finset.mem_filter, Finset.mem_univ, true_and] at hi3
      rcases hi12 with (rfl | rfl) | hlt
      · simp at hi3
      · simp at hi3
      · omega
    have hunion : s1 ∪ s2 ∪ s3 = Finset.univ := by
      ext i
      simp only [s1, s2, s3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : i.1 < j.1
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : i.1 = j.1
        · exact Or.inl (Or.inl (Or.inl (Fin.ext h2)))
        · by_cases h3 : i.1 = j.1 + 1
          · exact Or.inl (Or.inl (Or.inr (Fin.ext h3)))
          · exact Or.inr (by omega)
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hd123, Finset.sum_union hd12, Finset.sum_pair hne]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Fin.sum_univ_succ]
    have h0 : Finset.univ.filter (fun i : Fin (m + 3) => i.1 < (0 : Fin (m + 2)).1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => Nat.not_lt_zero i.1
    rw [h0, Finset.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine (Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · intro p₁ _ p₂ _ h
      exact Fin.castSucc_injective _ h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : i.1 < m + 2 := by
        simp only [Fin.val_succ] at hi
        omega
      refine ⟨⟨i.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Fin.val_succ] at hi
        omega
      · exact Fin.ext rfl
    · intro _ _; rfl
  · rw [Fin.sum_univ_castSucc]
    have hlast : Finset.univ.filter (fun i : Fin (m + 3) => (Fin.last (m + 1)).1 + 1 < i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.val_last]
      omega
    rw [hlast, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine (Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · intro p₁ _ p₂ _ h
      exact Fin.succ_injective _ h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_castSucc] at hi
      have hpos : 0 < i.1 := by omega
      refine ⟨⟨i.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Fin.ext
        simp only [Fin.val_succ]
        omega
    · intro _ _; rfl

/-- Degree-(m+1) prism homotopy identity: `∂_{m+2} P_{m+1} + P_m ∂_{m+1} = u₁_# τ_H - u₀_#`. -/
private lemma prism_homotopy_succ {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) (m : ℕ) :
    (localBoundaryStep L (m + 1)).comp (prismOp H L (m + 1)) +
        (prismOp H L m).comp (localBoundaryStep (pullbackLocalSystem u₀ L) m) =
      (mapLocalChain u₁ L (m + 1)).comp (mapLocalChainHom (homotopyNatIso H L).toHom (m + 1)) -
        mapLocalChain u₀ L (m + 1) := by
  classical
  refine DFinsupp.addHom_ext' fun σ => AddMonoidHom.ext fun ℓ => ?_
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
    DFinsupp.singleAddHom_apply, mapLocalChain_single, mapLocalChainHom_single]
  let A : Fin (m + 3) → Fin (m + 2) → LocalChain Y L (m + 1) := fun i j =>
    ((-1 : ℤ) ^ j.1) •
      boundaryFaceTerm L (prismSimplex H σ j)
        ((eqToHom (prismSimplex_fiber_eq H L σ j)).hom ℓ) i
  let B : Fin (m + 2) → Fin (m + 1) → LocalChain Y L (m + 1) := fun p r =>
    Fin.cases
      (((-1 : ℤ) ^ r.1) •
        DFinsupp.single (β := fun η : SingSimplex Y (m + 1) => (L.fiber (η (stdVertex 0)) : Type))
          (prismSimplex H (σ.comp (simplexFace 0)) r)
          ((eqToHom (prismSimplex_fiber_eq H L (σ.comp (simplexFace 0)) r)).hom
            (((pullbackLocalSystem u₀ L).transport ⟦(simplexEdge m).map σ.continuous⟧).hom ℓ)))
      (fun q => ((-1 : ℤ) ^ (q.1 + 1)) • ((-1 : ℤ) ^ r.1) •
        DFinsupp.single (β := fun η : SingSimplex Y (m + 1) => (L.fiber (η (stdVertex 0)) : Type))
          (prismSimplex H (σ.comp (simplexFace q.succ)) r)
          ((eqToHom (prismSimplex_fiber_eq H L (σ.comp (simplexFace q.succ)) r)).hom
            ((eqToHom (congrArg (fun v => (pullbackLocalSystem u₀ L).fiber (σ v))
              (by
                change stdVertex (k := m + 1) 0 = stdSimplex.map q.succ.succAbove (stdVertex 0)
                rw [stdSimplex.map_vertex]
                exact congrArg stdVertex (Fin.succAbove_of_castSucc_lt q.succ 0 (Fin.succ_pos q)).symm))).hom ℓ)))
      p
  have hLHS1 : localBoundaryStep L (m + 1) (prismOp H L (m + 1)
      (DFinsupp.single (β := fun τ : SingSimplex K (m + 1) =>
        ((pullbackLocalSystem u₀ L).fiber (τ (stdVertex 0)) : Type)) σ ℓ)) =
      ∑ j : Fin (m + 2), ∑ i : Fin (m + 3), A i j := by
    rw [prismOp_single, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, localBoundaryStep_single_eq_sum, Finset.smul_sum]
  have hLHS2 : prismOp H L m (localBoundaryStep (pullbackLocalSystem u₀ L) m
      (DFinsupp.single (β := fun τ : SingSimplex K (m + 1) =>
        ((pullbackLocalSystem u₀ L).fiber (τ (stdVertex 0)) : Type)) σ ℓ)) =
      ∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r := by
    rw [Finset.sum_comm]
    simp only [localBoundaryStep, DFinsupp.sumAddHom_single, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      DFinsupp.singleAddHom_apply, map_add, map_sum, map_zsmul]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · rw [prismOp_single]
      rfl
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [prismOp_single, Finset.smul_sum]
      rfl
  -- (1) Diagonal telescope: ∑ j, (A j.castSucc j + A j.succ j) = A 0 0 + A last last
  have hsucc_eq : ∀ r : Fin (m + 1), r.succ.castSucc = r.castSucc.succ := fun r =>
    Fin.ext (by simp)
  have hdiag_cancel : ∀ r : Fin (m + 1), A r.succ.castSucc r.succ + A r.castSucc.succ r.castSucc = 0 := by
    intro r
    simp only [A, hsucc_eq r, boundaryFaceTerm, Fin.cases_succ]
    have hσ : (prismSimplex H σ r.succ).comp (simplexFace r.castSucc.succ) =
        (prismSimplex H σ r.castSucc).comp (simplexFace r.castSucc.succ) := by
      have hpr := prismMap_comp_face_diag m r
      rw [hsucc_eq r] at hpr
      ext t
      change H (((prismMap (m + 1) r.succ).comp (simplexFace r.castSucc.succ) t).1,
        σ (((prismMap (m + 1) r.succ).comp (simplexFace r.castSucc.succ) t).2)) =
        H (((prismMap (m + 1) r.castSucc).comp (simplexFace r.castSucc.succ) t).1,
          σ (((prismMap (m + 1) r.castSucc).comp (simplexFace r.castSucc.succ) t).2))
      rw [hpr]
    have hv : stdVertex (k := m + 2) 0 = simplexFace r.castSucc.succ (stdVertex 0) := by
      change stdVertex (k := m + 2) 0 = stdSimplex.map r.castSucc.succ.succAbove (stdVertex 0)
      rw [stdSimplex.map_vertex]
      exact congrArg stdVertex (Fin.succAbove_of_castSucc_lt r.castSucc.succ 0 (Fin.succ_pos r.castSucc)).symm
    have hsingle :
        DFinsupp.single (β := fun η : SingSimplex Y (m + 1) => (L.fiber (η (stdVertex 0)) : Type))
          ((prismSimplex H σ r.succ).comp (simplexFace r.castSucc.succ))
          ((eqToHom (congrArg (fun x => L.fiber (prismSimplex H σ r.succ x)) hv)).hom
            ((eqToHom (prismSimplex_fiber_eq H L σ r.succ)).hom ℓ)) =
        DFinsupp.single (β := fun η : SingSimplex Y (m + 1) => (L.fiber (η (stdVertex 0)) : Type))
          ((prismSimplex H σ r.castSucc).comp (simplexFace r.castSucc.succ))
          ((eqToHom (congrArg (fun x => L.fiber (prismSimplex H σ r.castSucc x)) hv)).hom
            ((eqToHom (prismSimplex_fiber_eq H L σ r.castSucc)).hom ℓ)) := by
      refine dfinsupp_single_congr L hσ _ _ ?_
      rw [eqToHom_hom_comp, eqToHom_hom_comp, eqToHom_hom_comp]
    rw [hsingle, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
    have hsign : (-1 : ℤ) ^ r.succ.1 * (-1 : ℤ) ^ (r.castSucc.1 + 1) +
        (-1 : ℤ) ^ r.castSucc.1 * (-1 : ℤ) ^ (r.castSucc.1 + 1) = 0 := by
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    rw [hsign, zero_zsmul]
  have hdiag : (∑ j : Fin (m + 2), (A j.castSucc j + A j.succ j)) =
      A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1)) := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ (f := fun j : Fin (m + 2) => A j.castSucc j),
      Fin.sum_univ_castSucc (f := fun j : Fin (m + 2) => A j.succ j)]
    have h1 : (0 : Fin (m + 2)).castSucc = 0 := rfl
    have h2 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    rw [h1, h2]
    calc
      A 0 0 + (∑ r : Fin (m + 1), A r.succ.castSucc r.succ) +
          ((∑ r : Fin (m + 1), A r.castSucc.succ r.castSucc) +
            A (Fin.last (m + 2)) (Fin.last (m + 1)))
        = A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1)) +
            ∑ r : Fin (m + 1), (A r.succ.castSucc r.succ + A r.castSucc.succ r.castSucc) := by
          rw [Finset.sum_add_distrib]; abel
      _ = A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1)) := by
          simp_rw [hdiag_cancel, Finset.sum_const_zero, add_zero]
  -- (2) Corner terms A 0 0 and A last last
  have hA00 : A 0 0 =
      DFinsupp.single (β := fun τ : SingSimplex Y (m + 1) => (L.fiber (τ (stdVertex 0)) : Type))
        (u₁.comp σ)
        ((eqToHom (pullback_fiber_comp u₁ L σ)).hom
          (((homotopyNatIso H L).toHom.app (σ (stdVertex 0))).hom ℓ)) := by
    simp only [A, Fin.val_zero, pow_zero, one_zsmul, boundaryFaceTerm, Fin.cases_zero]
    have hσ : (prismSimplex H σ 0).comp (simplexFace 0) = u₁.comp σ := by
      ext t
      change H (((prismMap (m + 1) 0).comp (simplexFace 0) t).1,
        σ (((prismMap (m + 1) 0).comp (simplexFace 0) t).2)) = u₁ (σ t)
      rw [prismMap_comp_face_zero_zero]
      exact H.apply_one (σ t)
    refine dfinsupp_single_congr L hσ _ _ ?_
    have htr := transport_eqToHom_of_homotopic L (prismSimplex_v0 H σ 0)
      (by
        change H (prismMap (m + 1) 0 (simplexFace 0 (stdVertex 0)) |>.1,
          σ (prismMap (m + 1) 0 (simplexFace 0 (stdVertex 0)) |>.2)) = u₁ (σ (stdVertex 0))
        rw [prismMap_zero_v1]
        exact H.apply_one (σ (stdVertex 0)))
      ((simplexEdge (m + 1)).map (prismSimplex H σ 0).continuous)
      (H.evalAt (σ (stdVertex 0)))
      (prism_edge_zero_homotopic H σ)
    have htr' := congrArg (fun g => g.hom ((eqToHom (prismSimplex_fiber_eq H L σ 0)).hom ℓ)) htr
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at htr'
    rw [eqToHom_hom_comp] at htr'
    exact htr'.trans rfl
  have hAlast : A (Fin.last (m + 2)) (Fin.last (m + 1)) =
      - DFinsupp.single (β := fun τ : SingSimplex Y (m + 1) => (L.fiber (τ (stdVertex 0)) : Type))
        (u₀.comp σ)
        ((eqToHom (pullback_fiber_comp u₀ L σ)).hom ℓ) := by
    have hlast_eq : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
    simp only [A, hlast_eq, boundaryFaceTerm, Fin.cases_succ, ← mul_zsmul]
    have hsign : (-1 : ℤ) ^ (Fin.last (m + 1)).1 * (-1 : ℤ) ^ ((Fin.last (m + 1)).1 + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← sq, ← pow_mul]
      have : (-1 : ℤ) ^ ((Fin.last (m + 1)).1 * 2) = 1 := by
        rw [mul_comm, pow_mul]
        norm_num
      rw [this, one_mul]
    rw [hsign, neg_one_zsmul]
    congr 1
    have hσ : (prismSimplex H σ (Fin.last (m + 1))).comp (simplexFace (Fin.last (m + 2))) = u₀.comp σ := by
      ext t
      change H (((prismMap (m + 1) (Fin.last (m + 1))).comp (simplexFace (Fin.last (m + 2))) t).1,
        σ (((prismMap (m + 1) (Fin.last (m + 1))).comp (simplexFace (Fin.last (m + 2))) t).2)) = u₀ (σ t)
      rw [prismMap_comp_face_last_last]
      exact H.apply_zero (σ t)
    refine dfinsupp_single_congr L hσ _ _ ?_
    rw [eqToHom_hom_comp, eqToHom_hom_comp]
  -- (3) Upper triangle cancellation: for p.1 ≤ r.1, A p.castSucc r.succ = - B p r
  have hupper : ∀ (r : Fin (m + 1)) (p : Fin (m + 2)), p.1 ≤ r.1 →
      A p.castSucc r.succ = - B p r := by
    intro r p hpr
    have hσ : (prismSimplex H σ r.succ).comp (simplexFace p.castSucc) =
        prismSimplex H (σ.comp (simplexFace p)) r := by
      ext t
      change H (((prismMap (m + 1) r.succ).comp (simplexFace p.castSucc) t).1,
        σ (((prismMap (m + 1) r.succ).comp (simplexFace p.castSucc) t).2)) =
        H ((prismMap m r t).1, σ (simplexFace p (prismMap m r t).2))
      rw [prismMap_comp_face_upper m r p hpr]
      rfl
    cases p using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (m + 2)).castSucc = 0 := rfl
      simp only [A, B, h0, boundaryFaceTerm, Fin.cases_zero, Fin.val_succ, pow_succ, mul_neg_one,
        neg_zsmul]
      congr 1
      congr 1
      refine dfinsupp_single_congr L hσ _ _ ?_
      have hy0 : (prismSimplex H σ r.succ) (simplexFace 0 (stdVertex 0)) =
          u₀ (σ (simplexFace 0 (stdVertex 0))) := by
        change H (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.1,
          σ (prismMap (m + 1) r.succ (simplexFace 0 (stdVertex 0)) |>.2)) =
          u₀ (σ (simplexFace 0 (stdVertex 0)))
        rw [prismMap_succ_v1]
        exact H.apply_zero _
      have htr := transport_eqToHom_of_homotopic L (prismSimplex_v0 H σ r.succ) hy0
        ((simplexEdge (m + 1)).map (prismSimplex H σ r.succ).continuous)
        ((simplexEdge m).map (u₀.comp σ).continuous)
        (prism_edge_succ_homotopic H σ r)
      have htr' := congrArg (fun g => g.hom ((eqToHom (prismSimplex_fiber_eq H L σ r.succ)).hom ℓ)) htr
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at htr'
      rw [eqToHom_hom_comp] at htr'
      have htr'' := congrArg
        (eqToHom (congrArg L.fiber (prismSimplex_v0 H (σ.comp (simplexFace 0)) r).symm)).hom htr'
      rw [eqToHom_hom_comp] at htr''
      exact htr''.trans rfl
    | succ q =>
      have hq : q.succ.castSucc = q.castSucc.succ := by apply Fin.ext; simp
      simp only [A, B, hq, boundaryFaceTerm, Fin.cases_succ, ← mul_zsmul]
      have hsign : (-1 : ℤ) ^ r.succ.1 * (-1 : ℤ) ^ (q.castSucc.1 + 1) =
          - ((-1 : ℤ) ^ (q.1 + 1) * (-1 : ℤ) ^ r.1) := by
        simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      rw [hsign, neg_zsmul]
      congr 1
      congr 1
      have hσ' : (prismSimplex H σ r.succ).comp (simplexFace q.castSucc.succ) =
          prismSimplex H (σ.comp (simplexFace q.succ)) r := hq ▸ hσ
      refine dfinsupp_single_congr L hσ' _ _ ?_
      rw [eqToHom_hom_comp, eqToHom_hom_comp, eqToHom_hom_comp]
  -- (4) Lower triangle cancellation: for r.1 < p.1, A p.succ r.castSucc = - B p r
  have hlower : ∀ (r : Fin (m + 1)) (p : Fin (m + 2)), r.1 < p.1 →
      A p.succ r.castSucc = - B p r := by
    intro r p hrp
    have hσ : (prismSimplex H σ r.castSucc).comp (simplexFace p.succ) =
        prismSimplex H (σ.comp (simplexFace p)) r := by
      ext t
      change H (((prismMap (m + 1) r.castSucc).comp (simplexFace p.succ) t).1,
        σ (((prismMap (m + 1) r.castSucc).comp (simplexFace p.succ) t).2)) =
        H ((prismMap m r t).1, σ (simplexFace p (prismMap m r t).2))
      rw [prismMap_comp_face_lower m r p hrp]
      rfl
    cases p using Fin.cases with
    | zero => exact absurd hrp (Nat.not_lt_zero _)
    | succ q =>
      simp only [A, B, boundaryFaceTerm, Fin.cases_succ, ← mul_zsmul]
      have hsign : (-1 : ℤ) ^ r.castSucc.1 * (-1 : ℤ) ^ (q.succ.1 + 1) =
          - ((-1 : ℤ) ^ (q.1 + 1) * (-1 : ℤ) ^ r.1) := by
        simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      rw [hsign, neg_zsmul]
      congr 1
      congr 1
      refine dfinsupp_single_congr L hσ _ _ ?_
      rw [eqToHom_hom_comp, eqToHom_hom_comp, eqToHom_hom_comp]
  -- (5) Combine everything!
  have htri :
      (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => p.1 ≤ r.1),
          A p.castSucc r.succ) +
      (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => r.1 < p.1),
          A p.succ r.castSucc) =
      - ∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun p hp => hupper r p (Finset.mem_filter.mp hp).2),
      Finset.sum_congr rfl (fun p hp => hlower r p (Finset.mem_filter.mp hp).2),
      Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← neg_add]
    congr 1
    have hcomp : Finset.univ.filter (fun p : Fin (m + 2) => r.1 < p.1) =
        (Finset.univ.filter (fun p : Fin (m + 2) => p.1 ≤ r.1))ᶜ := by
      ext p; simp [not_le]
    rw [hcomp, Finset.sum_add_sum_compl]
  rw [hLHS1, hLHS2, double_sum_prism_split m A, hdiag]
  have hcancel :
      (A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1))) +
        (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => p.1 ≤ r.1),
          A p.castSucc r.succ) +
        (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => r.1 < p.1),
          A p.succ r.castSucc) +
        (∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r) =
      A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1)) := by
    calc
      _ = (A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1))) +
            ((∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => p.1 ≤ r.1),
              A p.castSucc r.succ) +
            (∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) => r.1 < p.1),
              A p.succ r.castSucc)) +
            (∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r) := by abel
      _ = (A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1))) +
            (- ∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r) +
            (∑ r : Fin (m + 1), ∑ p : Fin (m + 2), B p r) := by rw [htri]
      _ = A 0 0 + A (Fin.last (m + 2)) (Fin.last (m + 1)) := by abel
  rw [hcancel, hA00, hAlast, sub_eq_add_neg]

/-- Homotopy invariance of twisted singular homology:
if `H : u₀.Homotopy u₁`, then `u₀_* = u₁_* ∘ (τ_H)_*`. -/
private lemma mapLocalHomology_homotopy {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y]
    {u₀ u₁ : C(K, Y)} (H : u₀.Homotopy u₁) (L : LocalSystem Y) (k : ℕ) :
    mapLocalHomology u₀ L k =
      (mapLocalHomology u₁ L k).comp (mapLocalHomologyHom (homotopyNatIso H L).toHom k) := by
  ext z
  change QuotientAddGroup.mk (⟨mapLocalChain u₀ L k z.1, _⟩ : localCycle L k) =
    QuotientAddGroup.mk
      (⟨mapLocalChain u₁ L k (mapLocalChainHom (homotopyNatIso H L).toHom k z.1), _⟩ : localCycle L k)
  rw [QuotientAddGroup.eq]
  refine ⟨prismOp H L k z.1, ?_⟩
  change localBoundaryStep L k (prismOp H L k z.1) =
    - mapLocalChain u₀ L k z.1 + mapLocalChain u₁ L k (mapLocalChainHom (homotopyNatIso H L).toHom k z.1)
  rw [neg_add_eq_sub]
  cases k with
  | zero =>
    exact congrArg (fun g => g z.1) (prism_homotopy_zero H L)
  | succ m =>
    have h := congrArg (fun g => g z.1) (prism_homotopy_succ H L m)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply] at h
    have hz : localBoundaryStep (pullbackLocalSystem u₀ L) m z.1 = 0 := z.2
    rw [hz, map_zero, add_zero] at h
    exact h

/-! ### Part 3: Global Automorphism Extension from Abelian Monodromy -/

/-- Path-homotopy quotient algebra helpers. -/
private lemma pathQuot_trans_assoc {Y : Type} [TopologicalSpace Y] {a b c d : Y}
    (γ₁ : Path.Homotopic.Quotient a b) (γ₂ : Path.Homotopic.Quotient b c)
    (γ₃ : Path.Homotopic.Quotient c d) :
    (γ₁.trans γ₂).trans γ₃ = γ₁.trans (γ₂.trans γ₃) := by
  induction γ₁ using Quotient.ind with
  | _ p₁ =>
    induction γ₂ using Quotient.ind with
    | _ p₂ =>
      induction γ₃ using Quotient.ind with
      | _ p₃ => exact Quotient.sound (Path.Homotopic.trans_assoc p₁ p₂ p₃)

private lemma pathQuot_refl_trans {Y : Type} [TopologicalSpace Y] {a b : Y}
    (γ : Path.Homotopic.Quotient a b) :
    (Path.Homotopic.Quotient.refl a).trans γ = γ := by
  induction γ using Quotient.ind with
  | _ p => exact Quotient.sound (Path.Homotopic.refl_trans p)

private lemma pathQuot_trans_refl {Y : Type} [TopologicalSpace Y] {a b : Y}
    (γ : Path.Homotopic.Quotient a b) :
    γ.trans (Path.Homotopic.Quotient.refl b) = γ := by
  induction γ using Quotient.ind with
  | _ p => exact Quotient.sound (Path.Homotopic.trans_refl p)

private lemma pathQuot_symm_trans {Y : Type} [TopologicalSpace Y] {a b : Y}
    (γ : Path.Homotopic.Quotient a b) :
    γ.symm.trans γ = Path.Homotopic.Quotient.refl b := by
  induction γ using Quotient.ind with
  | _ p => exact Quotient.sound (Path.Homotopic.symm_trans p)

private lemma pathQuot_trans_symm {Y : Type} [TopologicalSpace Y] {a b : Y}
    (γ : Path.Homotopic.Quotient a b) :
    γ.trans γ.symm = Path.Homotopic.Quotient.refl a := by
  induction γ using Quotient.ind with
  | _ p => exact Quotient.sound (Path.Homotopic.trans_symm p)

/-- On a path-connected space `Y`, if `L` has abelian monodromy, then transport along a loop `γ₀`
at a basepoint `y₀` extends to a global natural automorphism `Ω : L ≅ L`. -/
private noncomputable def globalAutOfLoop {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    (L : LocalSystem Y) (hab : HasAbelianMonodromy L) {y₀ : Y}
    (γ₀ : Path.Homotopic.Quotient y₀ y₀) : LocalSystemIso L L :=
  let α : ∀ y : Y, Path.Homotopic.Quotient y₀ y := fun y =>
    ⟦PathConnectedSpace.somePath y₀ y⟧
  have hnat : ∀ (δ : Path.Homotopic.Quotient y₀ y₀) {y₁ y₂ : Y}
      (γ : Path.Homotopic.Quotient y₁ y₂),
      L.transport γ ≫ L.transport ((α y₂).symm.trans (δ.trans (α y₂))) =
        L.transport ((α y₁).symm.trans (δ.trans (α y₁))) ≫ L.transport γ := by
    intro δ y₁ y₂ γ
    rw [← L.transport_trans, ← L.transport_trans]
    let β : Path.Homotopic.Quotient y₀ y₀ := (α y₁).trans (γ.trans (α y₂).symm)
    have h1 : γ.trans ((α y₂).symm.trans (δ.trans (α y₂))) =
        (α y₁).symm.trans ((β.trans δ).trans (α y₂)) := by
      calc
        γ.trans ((α y₂).symm.trans (δ.trans (α y₂)))
          = (Path.Homotopic.Quotient.refl y₁).trans (γ.trans ((α y₂).symm.trans (δ.trans (α y₂)))) :=
              (pathQuot_refl_trans _).symm
        _ = ((α y₁).symm.trans (α y₁)).trans (γ.trans ((α y₂).symm.trans (δ.trans (α y₂)))) := by
              rw [pathQuot_symm_trans]
        _ = (α y₁).symm.trans ((α y₁).trans (γ.trans ((α y₂).symm.trans (δ.trans (α y₂))))) :=
              pathQuot_trans_assoc _ _ _
        _ = (α y₁).symm.trans (((α y₁).trans (γ.trans (α y₂).symm)).trans (δ.trans (α y₂))) := by
              congr 1
              rw [pathQuot_trans_assoc, pathQuot_trans_assoc]
        _ = (α y₁).symm.trans ((β.trans δ).trans (α y₂)) := by
              congr 1
              exact (pathQuot_trans_assoc β δ (α y₂)).symm
    have h2 : ((α y₁).symm.trans (δ.trans (α y₁))).trans γ =
        (α y₁).symm.trans ((δ.trans β).trans (α y₂)) := by
      calc
        ((α y₁).symm.trans (δ.trans (α y₁))).trans γ
          = (α y₁).symm.trans ((δ.trans (α y₁)).trans (γ.trans (Path.Homotopic.Quotient.refl y₂))) := by
              rw [pathQuot_trans_refl, pathQuot_trans_assoc]
        _ = (α y₁).symm.trans ((δ.trans (α y₁)).trans (γ.trans ((α y₂).symm.trans (α y₂)))) := by
              rw [pathQuot_symm_trans]
        _ = (α y₁).symm.trans ((δ.trans ((α y₁).trans (γ.trans (α y₂).symm))).trans (α y₂)) := by
              congr 1
              rw [pathQuot_trans_assoc, pathQuot_trans_assoc, pathQuot_trans_assoc,
                pathQuot_trans_assoc]
        _ = (α y₁).symm.trans ((δ.trans β).trans (α y₂)) := rfl
    rw [h1, h2, L.transport_trans (α y₁).symm, L.transport_trans (β.trans δ),
      L.transport_trans (α y₁).symm, L.transport_trans (δ.trans β), hab y₀ β δ]
  { toHom :=
      { app := fun y => L.transport ((α y).symm.trans (γ₀.trans (α y)))
        naturality := fun γ => hnat γ₀ γ }
    invHom :=
      { app := fun y => L.transport ((α y).symm.trans (γ₀.symm.trans (α y)))
        naturality := fun γ => hnat γ₀.symm γ }
    hom_inv := fun y => by
      rw [← L.transport_trans]
      have : ((α y).symm.trans (γ₀.trans (α y))).trans ((α y).symm.trans (γ₀.symm.trans (α y))) =
          Path.Homotopic.Quotient.refl y := by
        rw [pathQuot_trans_assoc, pathQuot_trans_assoc,
          ← pathQuot_trans_assoc (α y) (α y).symm, pathQuot_trans_symm, pathQuot_refl_trans,
          ← pathQuot_trans_assoc γ₀ γ₀.symm, pathQuot_trans_symm, pathQuot_refl_trans,
          pathQuot_symm_trans]
      rw [this, L.transport_refl]
    inv_hom := fun y => by
      rw [← L.transport_trans]
      have : ((α y).symm.trans (γ₀.symm.trans (α y))).trans ((α y).symm.trans (γ₀.trans (α y))) =
          Path.Homotopic.Quotient.refl y := by
        rw [pathQuot_trans_assoc, pathQuot_trans_assoc,
          ← pathQuot_trans_assoc (α y) (α y).symm, pathQuot_trans_symm, pathQuot_refl_trans,
          ← pathQuot_trans_assoc γ₀.symm γ₀, pathQuot_symm_trans, pathQuot_refl_trans,
          pathQuot_symm_trans]
      rw [this, L.transport_refl] }

private lemma globalAutOfLoop_app_base {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    (L : LocalSystem Y) (hab : HasAbelianMonodromy L) {y₀ : Y}
    (γ₀ : Path.Homotopic.Quotient y₀ y₀) :
    (globalAutOfLoop L hab γ₀).toHom.app y₀ = L.transport γ₀ := by
  let α₀ : Path.Homotopic.Quotient y₀ y₀ := ⟦PathConnectedSpace.somePath y₀ y₀⟧
  change L.transport (α₀.symm.trans (γ₀.trans α₀)) = L.transport γ₀
  rw [L.transport_trans, hab y₀ γ₀ α₀, ← L.transport_trans,
    ← pathQuot_trans_assoc, pathQuot_symm_trans, pathQuot_refl_trans]

/-- Two morphisms of local systems on a path-connected space that agree at one point are equal. -/
private lemma localSystemHom_eq_of_pathConnected {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] {M₁ M₂ : LocalSystem K}
    (φ ψ : LocalSystemHom M₁ M₂) {k₀ : K} (hk₀ : φ.app k₀ = ψ.app k₀) :
    φ = ψ := by
  refine LocalSystemHom.ext fun x => ?_
  let γ : Path.Homotopic.Quotient k₀ x := ⟦PathConnectedSpace.somePath k₀ x⟧
  have hφ := φ.naturality γ
  have hψ := ψ.naturality γ
  have hinv : M₁.transport γ.symm ≫ M₁.transport γ = 𝟙 (M₁.fiber x) := by
    rw [← M₁.transport_trans, pathQuot_symm_trans, M₁.transport_refl]
  calc
    φ.app x = 𝟙 (M₁.fiber x) ≫ φ.app x := (Category.id_comp _).symm
    _ = (M₁.transport γ.symm ≫ M₁.transport γ) ≫ φ.app x := by rw [hinv]
    _ = M₁.transport γ.symm ≫ (M₁.transport γ ≫ φ.app x) := Category.assoc _ _ _
    _ = M₁.transport γ.symm ≫ (φ.app k₀ ≫ M₂.transport γ) := by rw [hφ]
    _ = M₁.transport γ.symm ≫ (ψ.app k₀ ≫ M₂.transport γ) := by rw [hk₀]
    _ = M₁.transport γ.symm ≫ (M₁.transport γ ≫ ψ.app x) := by rw [hψ]
    _ = (M₁.transport γ.symm ≫ M₁.transport γ) ≫ ψ.app x := (Category.assoc _ _ _).symm
    _ = ψ.app x := by rw [hinv, Category.id_comp]

/-! ### Part 4: CW Complex Topology -/

open Topology

private lemma isPathConnected_closedCell {X : Type} [TopologicalSpace X]
    [CWComplex (Set.univ : Set X)] (n : ℕ) (i : RelCWComplex.cell (Set.univ : Set X) n) :
    IsPathConnected (RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) := by
  have hball : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact hball.image' (RelCWComplex.continuousOn (C := (Set.univ : Set X)) n i)

/-- Every connected CW complex is path-connected. -/
private lemma pathConnectedSpace_of_connected_cw {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [ConnectedSpace X] :
    PathConnectedSpace X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let S : Set X := {x : X | Joined x₀ x}
  have hcell : ∀ (n : ℕ) (i : RelCWComplex.cell (Set.univ : Set X) n),
      (S ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i =
          RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) ∨
        (S ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i = ∅) := by
    intro n i
    by_cases hne : (S ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i).Nonempty
    · left
      refine Set.inter_eq_right.mpr fun y hy => ?_
      rcases hne with ⟨z, hzS, hzC⟩
      have hj : Joined z y :=
        ((isPathConnected_closedCell n i).joinedIn z hzC y hy).joined
      exact hzS.trans hj
    · right
      exact Set.not_nonempty_iff_eq_empty.mp hne
  have hS_closed : IsClosed S := by
    rw [CWComplex.closed (Set.univ : Set X) S (Set.subset_univ _)]
    intro n i
    rcases hcell n i with h | h
    · rw [h]; exact RelCWComplex.isClosed_closedCell
    · rw [h]; exact isClosed_empty
  have hSc_closed : IsClosed Sᶜ := by
    rw [CWComplex.closed (Set.univ : Set X) Sᶜ (Set.subset_univ _)]
    intro n i
    rcases hcell n i with h | h
    · have hsub : RelCWComplex.closedCell (C := (Set.univ : Set X)) n i ⊆ S :=
        Set.inter_eq_right.mp h
      have hemp : Sᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hnS, hyC⟩ => hnS (hsub hyC)
      rw [hemp]; exact isClosed_empty
    · have hdisj : Sᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i =
          RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := by
        refine Set.inter_eq_right.mpr fun y hy hyS => ?_
        have : y ∈ S ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := ⟨hyS, hy⟩
        rw [h] at this
        exact this
      rw [hdisj]; exact RelCWComplex.isClosed_closedCell
  have hclopen : IsClopen S := ⟨hS_closed, isClosed_compl_iff.mp hSc_closed⟩
  have huniv : S = Set.univ := hclopen.eq_univ ⟨x₀, Joined.refl x₀⟩
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  have hx : Joined x₀ x := by
    have : x ∈ S := by rw [huniv]; trivial
    exact this
  have hy : Joined x₀ y := by
    have : y ∈ S := by rw [huniv]; trivial
    exact this
  exact hx.symm.trans hy

/-- Empty subcomplex of `Set.univ`. -/
private noncomputable def subcomplexBot {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] :
    CWComplex.Subcomplex (Set.univ : Set X) :=
  CWComplex.Subcomplex.mk' (Set.univ : Set X) ∅ (fun _ => ∅)
    (fun _ i => i.2.elim)
    (by
      ext x
      simp)

private lemma finite_subcomplexBot {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] :
    RelCWComplex.Finite (subcomplexBot (X := X) : Set X) := by
  refine RelCWComplex.finite_of_finite_cells ?_
  have : IsEmpty (Σ n, (subcomplexBot (X := X)).I n) := ⟨fun ⟨_, i⟩ => i.2⟩
  infer_instance

/-- Binary union of two subcomplexes. -/
private noncomputable def subcomplexSup {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)]
    (E₁ E₂ : CWComplex.Subcomplex (Set.univ : Set X)) :
    CWComplex.Subcomplex (Set.univ : Set X) :=
  CWComplex.Subcomplex.mk' (Set.univ : Set X) ((E₁ : Set X) ∪ (E₂ : Set X))
    (fun n => E₁.I n ∪ E₂.I n)
    (fun n i => by
      rcases i.2 with h1 | h2
      · exact (E₁.closedCell_subset_of_mem h1).trans Set.subset_union_left
      · exact (E₂.closedCell_subset_of_mem h2).trans Set.subset_union_right)
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨n, ⟨j, hj | hj⟩, hx⟩
        · left; exact E₁.openCell_subset_of_mem hj hx
        · right; exact E₂.openCell_subset_of_mem hj hx
      · rintro (hx | hx)
        · rw [← CWComplex.Subcomplex.union (E := E₁)] at hx
          rcases Set.mem_iUnion.mp hx with ⟨n, hx⟩
          rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
          exact ⟨n, ⟨j.1, Or.inl j.2⟩, hx⟩
        · rw [← CWComplex.Subcomplex.union (E := E₂)] at hx
          rcases Set.mem_iUnion.mp hx with ⟨n, hx⟩
          rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
          exact ⟨n, ⟨j.1, Or.inr j.2⟩, hx⟩)

private lemma finite_subcomplexSup {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)]
    {E₁ E₂ : CWComplex.Subcomplex (Set.univ : Set X)}
    (h₁ : RelCWComplex.Finite (E₁ : Set X)) (h₂ : RelCWComplex.Finite (E₂ : Set X)) :
    RelCWComplex.Finite ((subcomplexSup E₁ E₂ : CWComplex.Subcomplex (Set.univ : Set X)) : Set X) := by
  have : _root_.Finite (Σ n, E₁.I n) := RelCWComplex.finite_cells_of_finite (finite := h₁)
  have : _root_.Finite (Σ n, E₂.I n) := RelCWComplex.finite_cells_of_finite (finite := h₂)
  refine RelCWComplex.finite_of_finite_cells ?_
  let f : (Σ n, E₁.I n) ⊕ (Σ n, E₂.I n) → Σ n, (subcomplexSup E₁ E₂).I n :=
    Sum.elim (fun ⟨n, i⟩ => ⟨n, ⟨i.1, Or.inl i.2⟩⟩) (fun ⟨n, i⟩ => ⟨n, ⟨i.1, Or.inr i.2⟩⟩)
  refine Finite.of_surjective f ?_
  rintro ⟨n, ⟨i, hi | hi⟩⟩
  · exact ⟨Sum.inl ⟨n, ⟨i, hi⟩⟩, rfl⟩
  · exact ⟨Sum.inr ⟨n, ⟨i, hi⟩⟩, rfl⟩

/-- Finite union of a family of finite subcomplexes indexed by a `Finset`. -/
private lemma exists_finite_subcomplex_biUnion {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {ι : Type*} (s : Finset ι)
    (F : ι → CWComplex.Subcomplex (Set.univ : Set X))
    (hF : ∀ a ∈ s, RelCWComplex.Finite ((F a : CWComplex.Subcomplex (Set.univ : Set X)) : Set X)) :
    ∃ E : CWComplex.Subcomplex (Set.univ : Set X),
      (E : Set X) = (⋃ a ∈ s, (F a : Set X)) ∧
      (∀ n, E.I n = ⋃ a ∈ s, (F a).I n) ∧
      RelCWComplex.Finite (E : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨subcomplexBot, ?_, fun n => ?_, finite_subcomplexBot⟩
    · simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]; rfl
    · simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]; rfl
  | @insert a s ha ih =>
    obtain ⟨E₀, hE₀, hI₀, hfin₀⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    refine ⟨subcomplexSup (F a) E₀, ?_, ?_,
      finite_subcomplexSup (hF a (Finset.mem_insert_self a s)) hfin₀⟩
    · change (F a : Set X) ∪ (E₀ : Set X) = _
      rw [hE₀]
      ext x
      simp
    · intro n
      change (F a).I n ∪ E₀.I n = _
      rw [hI₀ n]
      ext j
      simp

/-- Every cell `(n, i)` is contained in a finite path-connected subcomplex. -/
private lemma exists_finite_pathConnected_subcomplex_of_cell {X : Type} [TopologicalSpace X]
    [T2Space X] [CWComplex (Set.univ : Set X)] :
    ∀ (n : ℕ) (i : RelCWComplex.cell (Set.univ : Set X) n),
      ∃ E : CWComplex.Subcomplex (Set.univ : Set X),
        i ∈ E.I n ∧
        IsPathConnected (E : Set X) ∧
        RelCWComplex.Finite (E : Set X) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (Set.univ : Set X)) n i
    let S : Finset (Σ m : Fin n, RelCWComplex.cell (Set.univ : Set X) m.1) :=
      (Finset.univ.sigma fun m : Fin n => J m.1).filter fun c =>
        (RelCWComplex.cellFrontier (C := (Set.univ : Set X)) n i ∩
          RelCWComplex.openCell (C := (Set.univ : Set X)) c.1.1 c.2).Nonempty
    have hsub : ∀ c : Σ m : Fin n, RelCWComplex.cell (Set.univ : Set X) m.1,
        ∃ E : CWComplex.Subcomplex (Set.univ : Set X),
          c.2 ∈ E.I c.1.1 ∧ IsPathConnected (E : Set X) ∧ RelCWComplex.Finite (E : Set X) :=
      fun c => ih c.1.1 c.1.2 c.2
    choose E_c hmem_c hpc_c hfin_c using hsub
    obtain ⟨U, hU, hIU, hfinU⟩ := exists_finite_subcomplex_biUnion S E_c (fun c _ => hfin_c c)
    let carrier : Set X := (U : Set X) ∪ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
    let I : ∀ k, Set (RelCWComplex.cell (Set.univ : Set X) k) := fun k =>
      U.I k ∪ {j | ∃ h : k = n, h ▸ j = i}
    let E : CWComplex.Subcomplex (Set.univ : Set X) :=
      CWComplex.Subcomplex.mk' (Set.univ : Set X) carrier I
        (fun k ⟨j, hj⟩ => by
          rcases hj with hjU | ⟨hkn, hji⟩
          · exact (U.closedCell_subset_of_mem hjU).trans Set.subset_union_left
          · subst hkn; subst hji; exact Set.subset_union_right)
        (by
          ext x
          simp only [Set.mem_iUnion, carrier, Set.mem_union]
          constructor
          · rintro ⟨k, ⟨j, hjU | ⟨hkn, hji⟩⟩, hx⟩
            · left; exact U.openCell_subset_of_mem hjU hx
            · subst hkn; subst hji; right; exact RelCWComplex.openCell_subset_closedCell k j hx
          · rintro (hxU | hxC)
            · rw [← CWComplex.Subcomplex.union (E := U)] at hxU
              rcases Set.mem_iUnion.mp hxU with ⟨k, hxU⟩
              rcases Set.mem_iUnion.mp hxU with ⟨j, hxU⟩
              exact ⟨k, ⟨j.1, Or.inl j.2⟩, hxU⟩
            · rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxC
              rcases hxC with hxF | hxO
              · have hxJ := hJ hxF
                simp only [Set.mem_iUnion, exists_prop] at hxJ
                rcases hxJ with ⟨m, hmn, j, hjJ, hxj⟩
                let c : Σ m' : Fin n, RelCWComplex.cell (Set.univ : Set X) m'.1 := ⟨⟨m, hmn⟩, j⟩
                have hcS : c ∈ S := by
                  simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]
                  exact ⟨hjJ, ⟨x, hxF, hxj⟩⟩
                have hjU : j ∈ U.I m := by
                  rw [hIU m]
                  exact Set.mem_biUnion hcS (hmem_c c)
                exact ⟨m, ⟨j, Or.inl hjU⟩, hxj⟩
              · exact ⟨n, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, hxO⟩)
    refine ⟨E, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · -- Path-connectedness of E
      let x₀ : X := RelCWComplex.map (C := (Set.univ : Set X)) n i 0
      have hx₀C : x₀ ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i :=
        RelCWComplex.map_zero_mem_closedCell n i
      have hx₀E : x₀ ∈ (E : Set X) := Or.inr hx₀C
      refine ⟨x₀, hx₀E, fun y hy => ?_⟩
      change y ∈ (U : Set X) ∪ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i at hy
      rcases hy with hyU | hyC
      · rw [hU] at hyU
        rcases Set.mem_iUnion₂.mp hyU with ⟨c, hcS, hyc⟩
        have hne : (RelCWComplex.cellFrontier (C := (Set.univ : Set X)) n i ∩
            RelCWComplex.openCell (C := (Set.univ : Set X)) c.1.1 c.2).Nonempty :=
          (Finset.mem_filter.mp hcS).2
        rcases hne with ⟨z, hzF, hzO⟩
        have hzC : z ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i :=
          RelCWComplex.cellFrontier_subset_closedCell n i hzF
        have hzc : z ∈ (E_c c : Set X) := (E_c c).openCell_subset_of_mem (hmem_c c) hzO
        have h1 : JoinedIn (E : Set X) x₀ z :=
          ((isPathConnected_closedCell n i).joinedIn x₀ hx₀C z hzC).mono Set.subset_union_right
        have hcsub : (E_c c : Set X) ⊆ (E : Set X) := by
          intro w hw
          left
          rw [hU]
          exact Set.mem_biUnion hcS hw
        have h2 : JoinedIn (E : Set X) z y := ((hpc_c c).joinedIn z hzc y hyc).mono hcsub
        exact h1.trans h2
      · exact ((isPathConnected_closedCell n i).joinedIn x₀ hx₀C y hyC).mono Set.subset_union_right
    · -- Finiteness of E
      have : _root_.Finite (Σ k, U.I k) := RelCWComplex.finite_cells_of_finite (finite := hfinU)
      refine RelCWComplex.finite_of_finite_cells ?_
      let f : Option (Σ k, U.I k) → Σ k, E.I k := fun
        | none => ⟨n, ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
        | some ⟨k, j⟩ => ⟨k, ⟨j.1, Or.inl j.2⟩⟩
      refine Finite.of_surjective f ?_
      rintro ⟨k, ⟨j, hjU | ⟨hkn, hji⟩⟩⟩
      · exact ⟨some ⟨k, ⟨j, hjU⟩⟩, rfl⟩
      · subst hkn; subst hji; exact ⟨none, rfl⟩

/-- Every compact subset of a CW complex is contained in a finite subcomplex; moreover, if `K` is
path-connected, the finite subcomplex can be chosen path-connected. -/
private lemma exists_finite_subcomplex_of_isCompact {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {K : Set X} (hK : IsCompact K) :
    ∃ E : CWComplex.Subcomplex (Set.univ : Set X),
      K ⊆ (E : Set X) ∧
      RelCWComplex.Finite (E : Set X) ∧
      (IsPathConnected K → IsPathConnected (E : Set X)) := by
  classical
  let T : Set (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
    {c | (K ∩ RelCWComplex.openCell (C := (Set.univ : Set X)) c.1 c.2).Nonempty}
  have hT_fin : T.Finite := by
    by_contra hinf
    let x : T → X := fun c => Classical.choose c.2
    have hxK : ∀ c : T, x c ∈ K := fun c => (Classical.choose_spec c.2).1
    have hxO : ∀ c : T, x c ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) c.1.1 c.1.2 :=
      fun c => (Classical.choose_spec c.2).2
    have hx_inj : Function.Injective x := by
      intro c₁ c₂ heq
      apply Subtype.ext
      by_contra hne
      have hdisj := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hne
      exact Set.disjoint_left.mp hdisj (hxO c₁) (heq ▸ hxO c₂)
    let A : Set X := Set.range x
    have hAK : A ⊆ K := by
      rintro _ ⟨c, rfl⟩
      exact hxK c
    have hB_closed : ∀ B : Set X, B ⊆ A → IsClosed B := by
      intro B hBA
      rw [CWComplex.closed (Set.univ : Set X) B (Set.subset_univ _)]
      intro n i
      obtain ⟨Ec, hiEc, _, hfinEc⟩ := exists_finite_pathConnected_subcomplex_of_cell (X := X) n i
      have : _root_.Finite (Σ m, Ec.I m) := RelCWComplex.finite_cells_of_finite (finite := hfinEc)
      have hBfin : (B ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i).Finite := by
        let g : ↥(B ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) → Σ m, Ec.I m := fun y =>
          have hyA : y.1 ∈ A := hBA y.2.1
          let c : T := Classical.choose hyA
          have hc_eq : x c = y.1 := Classical.choose_spec hyA
          have hyEc : y.1 ∈ (Ec : Set X) := Ec.closedCell_subset_of_mem hiEc y.2.2
          have hcEc : c.1.2 ∈ Ec.I c.1.1 := by
            by_contra hnot
            have hdisj := Ec.disjoint_openCell_subcomplex_of_not_mem hnot
            exact Set.disjoint_left.mp hdisj (hc_eq ▸ hxO c) hyEc
          ⟨c.1.1, ⟨c.1.2, hcEc⟩⟩
        have hg_inj : Function.Injective g := by
          intro y₁ y₂ hge
          apply Subtype.ext
          have hy₁A : y₁.1 ∈ A := hBA y₁.2.1
          have hy₂A : y₂.1 ∈ A := hBA y₂.2.1
          let c₁ : T := Classical.choose hy₁A
          let c₂ : T := Classical.choose hy₂A
          have hc₁ : x c₁ = y₁.1 := Classical.choose_spec hy₁A
          have hc₂ : x c₂ = y₂.1 := Classical.choose_spec hy₂A
          have h12 : c₁ = c₂ := by
            apply Subtype.ext
            exact congrArg (fun p : Σ m, Ec.I m =>
              (⟨p.1, p.2.1⟩ : Σ m, RelCWComplex.cell (Set.univ : Set X) m)) hge
          rw [← hc₁, ← hc₂, h12]
        exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
      exact hBfin.isClosed
    have hA_comp : IsCompact A := hK.of_isClosed_subset (hB_closed A subset_rfl) hAK
    have hU_open : ∀ a : A, IsOpen (A \ {a.1})ᶜ := fun a =>
      isOpen_compl_iff.mpr (hB_closed (A \ {a.1}) Set.sdiff_subset)
    have hcov : A ⊆ ⋃ a : A, (A \ {a.1})ᶜ := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simp⟩
    obtain ⟨s, hs⟩ := hA_comp.elim_finite_subcover (fun a : A => (A \ {a.1})ᶜ) hU_open hcov
    have hA_sub : A ⊆ s.image Subtype.val := by
      intro y hy
      have hy' := hs hy
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hy'
      rcases hy' with ⟨a, ha, hnot⟩
      have hya : y = a.1 := by
        by_contra hne
        exact hnot ⟨hy, hne⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, hya.symm⟩)
    have hA_fin : A.Finite := (s.image Subtype.val).finite_toSet.subset hA_sub
    have : _root_.Finite A := Set.finite_coe_iff.mpr hA_fin
    have hT_fin' : _root_.Finite T :=
      Finite.of_injective (fun c : T => (⟨x c, ⟨c, rfl⟩⟩ : A)) (fun c₁ c₂ h =>
        hx_inj (congrArg Subtype.val h))
    exact hinf (Set.finite_coe_iff.mp hT_fin')
  choose E_c hmem_c hpc_c hfin_c using
    fun c : Σ n, RelCWComplex.cell (Set.univ : Set X) n =>
      exists_finite_pathConnected_subcomplex_of_cell (X := X) c.1 c.2
  obtain ⟨E, hE, _, hfinE⟩ :=
    exists_finite_subcomplex_biUnion hT_fin.toFinset E_c (fun c _ => hfin_c c)
  have hKE : K ⊆ (E : Set X) := by
    intro y hyK
    have hyU : y ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n),
        RelCWComplex.openCell (C := (Set.univ : Set X)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      trivial
    rcases Set.mem_iUnion.mp hyU with ⟨n, hyU⟩
    rcases Set.mem_iUnion.mp hyU with ⟨j, hyO⟩
    let c : Σ m, RelCWComplex.cell (Set.univ : Set X) m := ⟨n, j⟩
    have hcT : c ∈ hT_fin.toFinset := hT_fin.mem_toFinset.mpr ⟨y, hyK, hyO⟩
    rw [hE]
    exact Set.mem_biUnion hcT ((E_c c).openCell_subset_of_mem (hmem_c c) hyO)
  refine ⟨E, hKE, hfinE, fun hpcK => ?_⟩
  rcases hpcK with ⟨x₀, hx₀K, hx₀join⟩
  refine ⟨x₀, hKE hx₀K, fun y hyE => ?_⟩
  rw [hE] at hyE
  rcases Set.mem_iUnion₂.mp hyE with ⟨c, hcT, hyc⟩
  have hne : (K ∩ RelCWComplex.openCell (C := (Set.univ : Set X)) c.1 c.2).Nonempty :=
    hT_fin.mem_toFinset.mp hcT
  rcases hne with ⟨z, hzK, hzO⟩
  have hzc : z ∈ (E_c c : Set X) := (E_c c).openCell_subset_of_mem (hmem_c c) hzO
  have h1 : JoinedIn (E : Set X) x₀ z := (hx₀join hzK).mono hKE
  have hcsub : (E_c c : Set X) ⊆ (E : Set X) := by
    intro w hw
    rw [hE]
    exact Set.mem_biUnion hcT hw
  have h2 : JoinedIn (E : Set X) z y := ((hpc_c c).joinedIn z hzc y hyc).mono hcsub
  exact h1.trans h2

/-- Every compact subset of a connected CW complex is contained in a nonempty finite
path-connected subcomplex. -/
private lemma exists_finite_pathConnected_subcomplex_of_isCompact {X : Type} [TopologicalSpace X]
    [T2Space X] [CWComplex (Set.univ : Set X)] [ConnectedSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∃ E : CWComplex.Subcomplex (Set.univ : Set X),
      K ⊆ (E : Set X) ∧
      IsPathConnected (E : Set X) ∧
      RelCWComplex.Finite (E : Set X) := by
  have : PathConnectedSpace X := pathConnectedSpace_of_connected_cw
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨E₀, hE₀, hfinE₀, _⟩ :=
    exists_finite_subcomplex_of_isCompact (hK.union (isCompact_singleton (x := x₀)))
  have : _root_.Finite (Σ n, E₀.I n) := RelCWComplex.finite_cells_of_finite (finite := hfinE₀)
  let _ : Fintype (Σ n, E₀.I n) := Fintype.ofFinite _
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)
  have hF : ∀ c : Σ n, E₀.I n,
      ∃ F : CWComplex.Subcomplex (Set.univ : Set X),
        Set.range (PathConnectedSpace.somePath x₀ (RelCWComplex.map (C := (Set.univ : Set X)) c.1 c.2.1 0)) ⊆
          (F : Set X) ∧
        RelCWComplex.Finite (F : Set X) ∧
        IsPathConnected (F : Set X) := by
    intro c
    let γ := PathConnectedSpace.somePath x₀ (RelCWComplex.map (C := (Set.univ : Set X)) c.1 c.2.1 0)
    obtain ⟨F, hsub, hfin, hpc⟩ :=
      exists_finite_subcomplex_of_isCompact (isCompact_range γ.continuous)
    exact ⟨F, hsub, hfin, hpc (isPathConnected_range γ.continuous)⟩
  choose F hFsub hFfin hFpc using hF
  obtain ⟨U, hU, _, hfinU⟩ :=
    exists_finite_subcomplex_biUnion (Finset.univ : Finset (Σ n, E₀.I n)) F (fun c _ => hFfin c)
  let E := subcomplexSup E₀ U
  refine ⟨E, Set.subset_union_left.trans (hE₀.trans Set.subset_union_left), ?_,
    finite_subcomplexSup hfinE₀ hfinU⟩
  have hx₀E₀ : x₀ ∈ (E₀ : Set X) := hE₀ (Or.inr rfl)
  have hx₀E : x₀ ∈ (E : Set X) := Or.inl hx₀E₀
  refine ⟨x₀, hx₀E, fun y hyE => ?_⟩
  change y ∈ (E₀ : Set X) ∪ (U : Set X) at hyE
  rcases hyE with hyE₀ | hyU
  · rw [← CWComplex.Subcomplex.union_closedCell E₀] at hyE₀
    rcases Set.mem_iUnion.mp hyE₀ with ⟨n, hyE₀⟩
    rcases Set.mem_iUnion.mp hyE₀ with ⟨j, hyC⟩
    let c : Σ m, E₀.I m := ⟨n, j⟩
    let z : X := RelCWComplex.map (C := (Set.univ : Set X)) n j.1 0
    have hzC : z ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) n j.1 :=
      RelCWComplex.map_zero_mem_closedCell n j.1
    have hx₀F : x₀ ∈ (F c : Set X) := by
      refine hFsub c ⟨0, ?_⟩
      exact (PathConnectedSpace.somePath x₀ z).source
    have hzF : z ∈ (F c : Set X) := by
      refine hFsub c ⟨1, ?_⟩
      exact (PathConnectedSpace.somePath x₀ z).target
    have hFcsub : (F c : Set X) ⊆ (E : Set X) := fun w hw =>
      Or.inr (by rw [hU]; exact Set.mem_biUnion (Finset.mem_univ c) hw)
    have h1 : JoinedIn (E : Set X) x₀ z := ((hFpc c).joinedIn x₀ hx₀F z hzF).mono hFcsub
    have hCsub : RelCWComplex.closedCell (C := (Set.univ : Set X)) n j.1 ⊆ (E : Set X) :=
      (E₀.closedCell_subset_of_mem j.2).trans Set.subset_union_left
    have h2 : JoinedIn (E : Set X) z y :=
      ((isPathConnected_closedCell n j.1).joinedIn z hzC y hyC).mono hCsub
    exact h1.trans h2
  · rw [hU] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨c, _, hyFc⟩
    let z : X := RelCWComplex.map (C := (Set.univ : Set X)) c.1 c.2.1 0
    have hx₀F : x₀ ∈ (F c : Set X) := by
      refine hFsub c ⟨0, ?_⟩
      exact (PathConnectedSpace.somePath x₀ z).source
    have hFcsub : (F c : Set X) ⊆ (E : Set X) := fun w hw =>
      Or.inr (by rw [hU]; exact Set.mem_biUnion (Finset.mem_univ c) hw)
    exact ((hFpc c).joinedIn x₀ hx₀F y hyFc).mono hFcsub

/-- Every finite subcomplex is compact. -/
private lemma isCompact_of_finite_subcomplex {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (E : CWComplex.Subcomplex (Set.univ : Set X))
    (hfin : RelCWComplex.Finite (E : Set X)) :
    IsCompact (E : Set X) := by
  have : _root_.Finite (Σ n, E.I n) := RelCWComplex.finite_cells_of_finite (finite := hfin)
  rw [← CWComplex.Subcomplex.union_closedCell E]
  have heq : (⋃ (n : ℕ) (j : E.I n), RelCWComplex.closedCell (C := (Set.univ : Set X)) n j.1) =
      ⋃ c : Σ n, E.I n, RelCWComplex.closedCell (C := (Set.univ : Set X)) c.1 c.2.1 := by
    ext x
    simp
  rw [heq]
  exact isCompact_iUnion fun c => RelCWComplex.isCompact_closedCell

open Classical in
/-- Endow the subtype `↥(E : Set X)` of a finite subcomplex `E` with a finite CW complex structure
on `Set.univ`. -/
private noncomputable def subtypeCWComplex {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (E : CWComplex.Subcomplex (Set.univ : Set X))
    (hfin : RelCWComplex.Finite (E : Set X)) :
    Σ' (_ : CWComplex (Set.univ : Set ↥(E : Set X))),
      RelCWComplex.Finite (Set.univ : Set ↥(E : Set X)) := by
  let cellSub : ℕ → Type := fun n => E.I n
  let mapSub : ∀ (n : ℕ) (i : cellSub n), PartialEquiv (Fin n → ℝ) ↥(E : Set X) := fun n i =>
    let m := RelCWComplex.map (C := (Set.univ : Set X)) n i.1
    { toFun := fun v =>
        if hv : m v ∈ (E : Set X) then ⟨m v, hv⟩
        else ⟨m 0, E.closedCell_subset_of_mem i.2 (RelCWComplex.map_zero_mem_closedCell n i.1)⟩
      invFun := fun y => m.symm y.1
      source := m.source
      target := Subtype.val ⁻¹' m.target
      map_source' := fun v hv => by
        have hmem : m v ∈ (E : Set X) := by
          have hv' : v ∈ Metric.ball 0 1 := by
            rwa [RelCWComplex.source_eq (C := (Set.univ : Set X)) n i.1] at hv
          exact E.openCell_subset_of_mem i.2 ⟨v, hv', rfl⟩
        simp only [Set.mem_preimage, hmem, dite_true]
        exact m.map_source hv
      map_target' := fun y hy => m.map_target hy
      left_inv' := fun v hv => by
        have hmem : m v ∈ (E : Set X) := by
          have hv' : v ∈ Metric.ball 0 1 := by
            rwa [RelCWComplex.source_eq (C := (Set.univ : Set X)) n i.1] at hv
          exact E.openCell_subset_of_mem i.2 ⟨v, hv', rfl⟩
        simp only [hmem, dite_true]
        exact m.left_inv hv
      right_inv' := fun y hy => by
        have hrm : m (m.symm y.1) = y.1 := m.right_inv hy
        apply Subtype.ext
        simp only [hrm, y.2, dite_true] }
  have hval_closed : ∀ (n : ℕ) (i : cellSub n) (v : Fin n → ℝ),
      v ∈ Metric.closedBall 0 1 → (mapSub n i v).1 = RelCWComplex.map (C := (Set.univ : Set X)) n i.1 v := by
    intro n i v hv
    have hmem : RelCWComplex.map (C := (Set.univ : Set X)) n i.1 v ∈ (E : Set X) :=
      E.closedCell_subset_of_mem i.2 ⟨v, hv, rfl⟩
    simp [mapSub, hmem]
  have hval_ball : ∀ (n : ℕ) (i : cellSub n) (v : Fin n → ℝ),
      v ∈ Metric.ball 0 1 → (mapSub n i v).1 = RelCWComplex.map (C := (Set.univ : Set X)) n i.1 v :=
    fun n i v hv => hval_closed n i v (Metric.ball_subset_closedBall hv)
  have hsource : ∀ n i, (mapSub n i).source = Metric.ball 0 1 := fun n i =>
    RelCWComplex.source_eq (C := (Set.univ : Set X)) n i.1
  have hcont : ∀ n i, ContinuousOn (mapSub n i) (Metric.closedBall 0 1) := by
    intro n i
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hbase := (continuousOn_iff_continuous_domRestrict.mp
      (RelCWComplex.continuousOn (C := (Set.univ : Set X)) n i.1))
    convert hbase using 1
    funext ⟨v, hv⟩
    exact hval_closed n i v hv
  have hcont_symm : ∀ n i, ContinuousOn (mapSub n i).symm (mapSub n i).target := by
    intro n i
    exact (RelCWComplex.continuousOn_symm (C := (Set.univ : Set X)) n i.1).comp
      continuous_subtype_val.continuousOn (fun _ hy => hy)
  have hdisj : (Set.univ : Set (Σ n, cellSub n)).PairwiseDisjoint
      (fun ni => mapSub ni.1 ni.2 '' Metric.ball 0 1) := by
    intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨v, hv, rfl⟩ ⟨w, hw, heq⟩
    have hne' : (⟨n, i.1⟩ : Σ k, RelCWComplex.cell (Set.univ : Set X) k) ≠ ⟨m, j.1⟩ := by
      intro h
      apply hne
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      cases h
      rfl
    have hval := congrArg Subtype.val heq
    rw [hval_ball n i v hv, hval_ball m j w hw] at hval
    have hdisj' := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hne'
    exact Set.disjoint_left.mp hdisj' ⟨v, hv, rfl⟩ ⟨w, hw, hval⟩
  have hmapsTo : ∀ n i, Set.MapsTo (mapSub n i) (Metric.sphere 0 1)
      (⋃ (m < n) (j : cellSub m), mapSub m j '' Metric.closedBall 0 1) := by
    intro n i v hv
    obtain ⟨J, hJ⟩ := RelCWComplex.mapsTo (C := (E : Set X)) n i
    have hxJ := hJ hv
    simp only [Set.empty_union, Set.mem_iUnion, exists_prop] at hxJ
    rcases hxJ with ⟨m, hmn, j, _, w, hw, hwm⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨m, hmn, j, w, hw, ?_⟩
    apply Subtype.ext
    rw [hval_closed m j w hw, hval_closed n i v (Metric.sphere_subset_closedBall hv)]
    exact hwm
  have hunion : (⋃ (n : ℕ) (j : cellSub n), mapSub n j '' Metric.closedBall 0 1) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : y.1 ∈ ⋃ (n : ℕ) (j : E.I n),
        RelCWComplex.closedCell (C := (Set.univ : Set X)) n j.1 := by
      rw [CWComplex.Subcomplex.union_closedCell E]
      exact y.2
    rcases Set.mem_iUnion.mp hy with ⟨n, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, v, hv, hvy⟩
    refine ⟨n, j, v, hv, ?_⟩
    apply Subtype.ext
    rw [hval_closed n j v hv]
    exact hvy
  letI cw := CWComplex.mkFinite (Set.univ : Set ↥(E : Set X)) cellSub mapSub
    hfin.eventually_isEmpty_cell hfin.finite_cell hsource hcont hcont_symm hdisj hmapsTo hunion
  exact ⟨cw, CWComplex.finite_mkFinite (Set.univ : Set ↥(E : Set X)) cellSub mapSub
    hfin.eventually_isEmpty_cell hfin.finite_cell hsource hcont hcont_symm hdisj hmapsTo hunion⟩

/-! ### Part 5: Factorization of Chains into Subcomplexes -/

open Classical in
/-- The support of a twisted `k`-chain inside `Z`: union of images of all simplices appearing in it. -/
private noncomputable def chainSupport {Z : Type} [TopologicalSpace Z] {M : LocalSystem Z} {k : ℕ}
    (z : LocalChain Z M k) : Set Z :=
  ⋃ σ ∈ z.support, Set.range σ

private lemma isCompact_chainSupport {Z : Type} [TopologicalSpace Z] {M : LocalSystem Z} {k : ℕ}
    (z : LocalChain Z M k) : IsCompact (chainSupport z) := by
  classical
  refine z.support.isCompact_biUnion fun σ _ => ?_
  have : CompactSpace (TopSimplex k) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (k + 1)))
  rw [← Set.image_univ]
  exact isCompact_univ.image σ.continuous

/-- Continuous inclusion `↥E → Z` of a subset `E : Set Z`. -/
private def subtypeInclusion {Z : Type} [TopologicalSpace Z] (E : Set Z) : C(↥E, Z) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Every chain whose support lies in `E` lifts to a chain on `↥E`. -/
private lemma lift_chain_to_subset {Z : Type} [TopologicalSpace Z] (M : LocalSystem Z) (k : ℕ)
    (E : Set Z) (z : LocalChain Z M k) (hz : chainSupport z ⊆ E) :
    ∃ z₀ : LocalChain ↥E (pullbackLocalSystem (subtypeInclusion E) M) k,
      mapLocalChain (subtypeInclusion E) M k z₀ = z := by
  classical
  induction z using DFinsupp.induction with
  | h0 => exact ⟨0, map_zero _⟩
  | ha σ ℓ c hσ hℓ ih =>
    have hsub_single : Set.range σ ⊆ E := by
      intro x hx
      apply hz
      refine Set.mem_biUnion ?_ hx
      rw [Finset.mem_coe, DFinsupp.mem_support_iff, DFinsupp.add_apply, DFinsupp.single_eq_same,
        hσ, add_zero]
      exact hℓ
    have hsub_c : chainSupport c ⊆ E := by
      intro x hx
      apply hz
      rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hxτ⟩
      refine Set.mem_biUnion ?_ hxτ
      rw [DFinsupp.mem_support_iff] at hτ
      rw [Finset.mem_coe, DFinsupp.mem_support_iff, DFinsupp.add_apply]
      have hne : τ ≠ σ := by
        rintro rfl
        exact hτ hσ
      rw [DFinsupp.single_eq_of_ne hne, zero_add]
      exact hτ
    obtain ⟨c₀, hc₀⟩ := ih hsub_c
    let σ₀ : SingSimplex ↥E k :=
      ⟨fun t => ⟨σ t, hsub_single ⟨t, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩
    have hσ₀ : (subtypeInclusion E).comp σ₀ = σ := by
      ext t; rfl
    let ℓ₀ : (pullbackLocalSystem (subtypeInclusion E) M).fiber (σ₀ (stdVertex 0)) :=
      (eqToHom (pullback_fiber_comp (subtypeInclusion E) M σ₀).symm).hom
        ((eqToHom (congrArg (fun τ : SingSimplex Z k => M.fiber (τ (stdVertex 0))) hσ₀.symm)).hom ℓ)
    refine ⟨DFinsupp.single
        (β := fun τ : SingSimplex ↥E k =>
          ((pullbackLocalSystem (subtypeInclusion E) M).fiber (τ (stdVertex 0)) : Type))
        σ₀ ℓ₀ + c₀, ?_⟩
    rw [map_add, hc₀, mapLocalChain_single]
    congr 1

/-! ### Part 6: Surjectivity, Injectivity, and Main Theorem -/

private lemma mapLocalHomology_surjective
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)]
    (f : C(X, Y))
    (hbij : ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
      [RelCWComplex.Finite (Set.univ : Set K)],
      Function.Bijective (mapFreeHomotopy (K := K) f))
    (L : LocalSystem Y) (k : ℕ) :
    Function.Surjective (mapLocalHomology f L k) := by
  intro ξ
  induction ξ using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨E, hE, hfinE, _⟩ := exists_finite_subcomplex_of_isCompact (isCompact_chainSupport z.1)
    let K := ↥(E : Set Y)
    let ι : C(K, Y) := subtypeInclusion (E : Set Y)
    obtain ⟨z₀_raw, hz₀_raw⟩ := lift_chain_to_subset L k (E : Set Y) z.1 hE
    have hz₀_cyc : z₀_raw ∈ localCycle (pullbackLocalSystem ι L) k := by
      cases k with
      | zero => trivial
      | succ m =>
        change localBoundaryStep (pullbackLocalSystem ι L) m z₀_raw = 0
        apply mapLocalChain_injective (f := ι) Subtype.val_injective L m
        have hcomm := congrArg (fun g => g z₀_raw) (mapLocalChain_boundary ι L m)
        simp only [AddMonoidHom.comp_apply] at hcomm
        rw [hcomm, hz₀_raw, show localBoundaryStep L m z.1 = 0 from z.2, map_zero]
    let z₀ : localCycle (pullbackLocalSystem ι L) k := ⟨z₀_raw, hz₀_cyc⟩
    have hz_eq : mapLocalHomology ι L k (QuotientAddGroup.mk z₀) = QuotientAddGroup.mk z := by
      change QuotientAddGroup.mk ⟨mapLocalChain ι L k z₀_raw, _⟩ = QuotientAddGroup.mk z
      congr 1
      exact Subtype.ext hz₀_raw
    obtain ⟨cwK, finK⟩ := subtypeCWComplex E hfinE
    have hsurjK := (hbij K).2
    obtain ⟨sClass, hsClass⟩ := hsurjK (Quotient.mk (FreeHomotopySetoid K Y) ι)
    induction sClass using Quotient.ind with
    | _ s =>
      have hH : Nonempty ((f.comp s).Homotopy ι) := Quotient.exact hsClass
      obtain ⟨H⟩ := hH
      let τH := homotopyNatIso H L
      let α := (pullbackCompIso s f L).trans τH
      let w : LocalHomology K (pullbackLocalSystem s (pullbackLocalSystem f L)) k :=
        mapLocalHomologyHom α.invHom k (QuotientAddGroup.mk z₀)
      refine ⟨mapLocalHomology s (pullbackLocalSystem f L) k w, ?_⟩
      have h1 := congrArg (fun g => g w) (mapLocalHomology_comp s f L k)
      simp only [AddMonoidHom.comp_apply] at h1
      rw [h1]
      have h2 := congrArg (fun g => g (mapLocalHomologyHom (pullbackCompIso s f L).toHom k w))
        (mapLocalHomology_homotopy H L k)
      simp only [AddMonoidHom.comp_apply] at h2
      rw [h2]
      have h3 : mapLocalHomologyHom τH.toHom k
          (mapLocalHomologyHom (pullbackCompIso s f L).toHom k w) = QuotientAddGroup.mk z₀ := by
        simp only [w]
        change ((mapLocalHomologyHom τH.toHom k).comp
          ((mapLocalHomologyHom (pullbackCompIso s f L).toHom k).comp
            (mapLocalHomologyHom α.invHom k))) (QuotientAddGroup.mk z₀) = _
        rw [← mapLocalHomologyHom_comp, ← mapLocalHomologyHom_comp]
        have hid : (τH.toHom.comp ((pullbackCompIso s f L).toHom.comp α.invHom)) =
            LocalSystemHom.id (pullbackLocalSystem ι L) := by
          refine LocalSystemHom.ext fun x => ?_
          simpa [α, LocalSystemIso.trans, LocalSystemHom.comp, LocalSystemHom.id,
            Category.assoc] using α.inv_hom x
        rw [hid, mapLocalHomologyHom_id, AddMonoidHom.id_apply]
      rw [h3, hz_eq]

private lemma mapLocalHomology_injective
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [ConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)]
    [ConnectedSpace Y]
    (f : C(X, Y))
    (hbij : ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
      [RelCWComplex.Finite (Set.univ : Set K)],
      Function.Bijective (mapFreeHomotopy (K := K) f))
    (L : LocalSystem Y) (hab : HasAbelianMonodromy L) (k : ℕ) :
    Function.Injective (mapLocalHomology f L k) := by
  have : PathConnectedSpace Y := pathConnectedSpace_of_connected_cw
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  induction ξ using QuotientAddGroup.induction_on with
  | H z =>
    -- Step 1: Extract bounding chain b on Y with ∂ b = f_# z
    have hmem : (⟨mapLocalChain f L k z.1, by
        cases k with
        | zero => trivial
        | succ m =>
          change localBoundaryStep L m (mapLocalChain f L (m + 1) z.1) = 0
          have hc := congrArg (fun g => g z.1) (mapLocalChain_boundary f L m).symm
          simp only [AddMonoidHom.comp_apply] at hc
          rw [hc, show localBoundaryStep (pullbackLocalSystem f L) m z.1 = 0 from z.2, map_zero]⟩ :
        localCycle L k) ∈ localBoundarySub L k :=
      (QuotientAddGroup.eq_zero_iff _).mp hξ
    obtain ⟨b, hb⟩ := hmem
    change localBoundaryStep L k b = mapLocalChain f L k z.1 at hb
    -- Step 2: Nonempty finite path-connected subcomplex E₀ ⊆ X supporting z
    obtain ⟨E₀, hE₀, hpcE₀, hfinE₀⟩ :=
      exists_finite_pathConnected_subcomplex_of_isCompact (isCompact_chainSupport z.1)
    let K₀ := ↥(E₀ : Set X)
    have : PathConnectedSpace K₀ := isPathConnected_iff_pathConnectedSpace.mp hpcE₀
    obtain ⟨k₀⟩ := (inferInstance : Nonempty K₀)
    let i₀ : C(K₀, X) := subtypeInclusion (E₀ : Set X)
    obtain ⟨z₀_raw, hz₀_raw⟩ :=
      lift_chain_to_subset (pullbackLocalSystem f L) k (E₀ : Set X) z.1 hE₀
    have hz₀_cyc : z₀_raw ∈ localCycle (pullbackLocalSystem i₀ (pullbackLocalSystem f L)) k := by
      cases k with
      | zero => trivial
      | succ m =>
        change localBoundaryStep (pullbackLocalSystem i₀ (pullbackLocalSystem f L)) m z₀_raw = 0
        apply mapLocalChain_injective (f := i₀) Subtype.val_injective (pullbackLocalSystem f L) m
        have hc := congrArg (fun g => g z₀_raw) (mapLocalChain_boundary i₀ (pullbackLocalSystem f L) m)
        simp only [AddMonoidHom.comp_apply] at hc
        rw [hc, hz₀_raw, show localBoundaryStep (pullbackLocalSystem f L) m z.1 = 0 from z.2, map_zero]
    let z₀ : localCycle (pullbackLocalSystem i₀ (pullbackLocalSystem f L)) k := ⟨z₀_raw, hz₀_cyc⟩
    have hz_from_z₀ : mapLocalHomology i₀ (pullbackLocalSystem f L) k (QuotientAddGroup.mk z₀) =
        QuotientAddGroup.mk z := by
      change QuotientAddGroup.mk ⟨mapLocalChain i₀ (pullbackLocalSystem f L) k z₀_raw, _⟩ =
        QuotientAddGroup.mk z
      congr 1
      exact Subtype.ext hz₀_raw
    -- Step 3: Finite subcomplex E₁ ⊆ Y containing f(E₀) ∪ supp(b)
    have hK₁_comp : IsCompact (f '' (E₀ : Set X) ∪ chainSupport b) :=
      ((isCompact_of_finite_subcomplex E₀ hfinE₀).image f.continuous).union (isCompact_chainSupport b)
    obtain ⟨E₁, hE₁, hfinE₁, _⟩ := exists_finite_subcomplex_of_isCompact hK₁_comp
    let K₁ := ↥(E₁ : Set Y)
    let ι : C(K₁, Y) := subtypeInclusion (E₁ : Set Y)
    let j : C(K₀, K₁) :=
      ⟨fun x => ⟨f x.1, hE₁ (Or.inl ⟨x.1, x.2, rfl⟩)⟩,
       Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
    have hιj : ι.comp j = f.comp i₀ := by ext x; rfl
    -- Transfer z₀ along α : i₀^* f^* L ≅ j^* ι^* L
    let α : LocalSystemIso (pullbackLocalSystem i₀ (pullbackLocalSystem f L))
        (pullbackLocalSystem j (pullbackLocalSystem ι L)) :=
      ((pullbackCompIso i₀ f L).trans (pullbackEqIso hιj.symm L)).trans
        (pullbackCompIso j ι L).symm
    let z₀' : LocalHomology K₀ (pullbackLocalSystem j (pullbackLocalSystem ι L)) k :=
      mapLocalHomologyHom α.toHom k (QuotientAddGroup.mk z₀)
    -- Show j_* z₀' = 0 in H_k(K₁; ι^* L)
    have hj_zero : mapLocalHomology j (pullbackLocalSystem ι L) k z₀' = 0 := by
      obtain ⟨b₁, hb₁⟩ := lift_chain_to_subset L (k + 1) (E₁ : Set Y) b
        (Set.subset_union_right.trans hE₁)
      change QuotientAddGroup.mk
          (⟨mapLocalChain j (pullbackLocalSystem ι L) k (mapLocalChainHom α.toHom k z₀_raw), _⟩ :
            localCycle (pullbackLocalSystem ι L) k) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨b₁, ?_⟩
      change localBoundaryStep (pullbackLocalSystem ι L) k b₁ =
        mapLocalChain j (pullbackLocalSystem ι L) k (mapLocalChainHom α.toHom k z₀_raw)
      apply mapLocalChain_injective (f := ι) Subtype.val_injective L k
      have hcomm_b := congrArg (fun g => g b₁) (mapLocalChain_boundary ι L k)
      simp only [AddMonoidHom.comp_apply] at hcomm_b
      rw [hcomm_b, hb₁, hb, ← hz₀_raw]
      have hL := congrArg (fun g => g z₀_raw) (mapLocalChain_comp i₀ f L k)
      have hR := congrArg (fun g => g (mapLocalChainHom α.toHom k z₀_raw)) (mapLocalChain_comp j ι L k)
      have hC := congrArg (fun g => g (mapLocalChainHom (pullbackCompIso i₀ f L).toHom k z₀_raw))
        (mapLocalChain_congr hιj.symm L k)
      simp only [AddMonoidHom.comp_apply] at hL hR hC
      rw [hL, hR]
      rw [← AddMonoidHom.comp_apply (mapLocalChainHom (pullbackCompIso j ι L).toHom k),
        ← mapLocalChainHom_comp]
      have hcomp_eq : (pullbackCompIso j ι L).toHom.comp α.toHom =
          (pullbackEqIso hιj.symm L).toHom.comp (pullbackCompIso i₀ f L).toHom := by
        refine LocalSystemHom.ext fun x => ?_
        simp only [α, LocalSystemIso.trans, LocalSystemIso.symm, LocalSystemHom.comp,
          Category.assoc]
        rw [(pullbackCompIso j ι L).inv_hom x, Category.comp_id]
      rw [hcomp_eq, mapLocalChainHom_comp, AddMonoidHom.comp_apply]
      exact hC
    -- Step 4: Lift ι : K₁ → Y along f_* : [K₁, X] → [K₁, Y]
    obtain ⟨cwK₁, finK₁⟩ := subtypeCWComplex E₁ hfinE₁
    obtain ⟨sClass, hsClass⟩ := (hbij K₁).2 (Quotient.mk (FreeHomotopySetoid K₁ Y) ι)
    induction sClass using Quotient.ind with
    | _ s =>
      obtain ⟨H⟩ : Nonempty ((f.comp s).Homotopy ι) := Quotient.exact hsClass
      let τH := homotopyNatIso H L
      -- Step 5: Show [s ∘ j] = [i₀] in [K₀, X] via injectivity of f_* on [K₀, X]
      obtain ⟨cwK₀, finK₀⟩ := subtypeCWComplex E₀ hfinE₀
      have hHj : Nonempty ((f.comp (s.comp j)).Homotopy (f.comp i₀)) := by
        refine ⟨{
          toFun := fun p => H (p.1, j p.2)
          continuous_toFun := H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))
          map_zero_left := fun x => H.apply_zero (j x)
          map_one_left := fun x => H.apply_one (j x)
        }⟩
      have hfree_eq : mapFreeHomotopy (K := K₀) f (Quotient.mk (FreeHomotopySetoid K₀ X) (s.comp j)) =
          mapFreeHomotopy (K := K₀) f (Quotient.mk (FreeHomotopySetoid K₀ X) i₀) :=
        Quotient.sound hHj
      have hsj_eq : Quotient.mk (FreeHomotopySetoid K₀ X) (s.comp j) =
          Quotient.mk (FreeHomotopySetoid K₀ X) i₀ := (hbij K₀).1 hfree_eq
      obtain ⟨G⟩ : Nonempty ((s.comp j).Homotopy i₀) := Quotient.exact hsj_eq
      let τG := homotopyNatIso G (pullbackLocalSystem f L)
      -- Step 6: Build ω : i₀^* f^* L ≅ i₀^* f^* L and match it with global Ω : L ≅ L
      let β : LocalSystemIso (pullbackLocalSystem j (pullbackLocalSystem (f.comp s) L))
          (pullbackLocalSystem (s.comp j) (pullbackLocalSystem f L)) :=
        ((pullbackCompIso s f L).symm.pullback j).trans
          (pullbackCompIso j s (pullbackLocalSystem f L))
      let ω : LocalSystemIso (pullbackLocalSystem i₀ (pullbackLocalSystem f L))
          (pullbackLocalSystem i₀ (pullbackLocalSystem f L)) :=
        ((α.trans (τH.symm.pullback j)).trans β).trans τG
      let γ₀ : Path.Homotopic.Quotient (f (i₀ k₀)) (f (i₀ k₀)) :=
        (Path.Homotopic.Quotient.mk (((H.evalAt (j k₀)).symm).cast rfl rfl)).trans
          (Path.Homotopic.Quotient.mk ((G.evalAt k₀).map f.continuous))
      let Ω := globalAutOfLoop L hab γ₀
      have hω_at_k₀ : ω.toHom.app k₀ = ((Ω.toHom.pullback f).pullback i₀).app k₀ := by
        have hΩk₀ : ((Ω.toHom.pullback f).pullback i₀).app k₀ = L.transport γ₀ :=
          globalAutOfLoop_app_base L hab γ₀
        rw [hΩk₀]
        have hαk₀ : α.toHom.app k₀ =
            eqToHom (show (pullbackLocalSystem i₀ (pullbackLocalSystem f L)).fiber k₀ =
              (pullbackLocalSystem j (pullbackLocalSystem ι L)).fiber k₀ from rfl) := by
          simp only [α, LocalSystemIso.trans, LocalSystemIso.symm, LocalSystemHom.comp,
            pullbackCompIso, pullbackEqIso_app]
          rw [eqToHom_trans, eqToHom_trans]
        have hβk₀ : β.toHom.app k₀ =
            eqToHom (show (pullbackLocalSystem j (pullbackLocalSystem (f.comp s) L)).fiber k₀ =
              (pullbackLocalSystem (s.comp j) (pullbackLocalSystem f L)).fiber k₀ from rfl) := by
          change 𝟙 (L.fiber (f (s (j k₀)))) ≫ 𝟙 (L.fiber (f (s (j k₀)))) =
            𝟙 (L.fiber (f (s (j k₀))))
          exact Category.id_comp _
        change (α.toHom.app k₀ ≫ (τH.symm.toHom.pullback j).app k₀ ≫ β.toHom.app k₀) ≫
            τG.toHom.app k₀ = L.transport γ₀
        rw [hαk₀, hβk₀]
        change (𝟙 _ ≫ L.transport (Path.Homotopic.Quotient.mk (((H.evalAt (j k₀)).symm).cast rfl rfl)) ≫ 𝟙 _) ≫
            L.transport (Path.Homotopic.Quotient.mk ((G.evalAt k₀).map f.continuous)) =
          L.transport γ₀
        simp only [Category.id_comp, Category.comp_id]
        rw [← L.transport_trans]
        rfl
      have hω_eq : ω.toHom = (Ω.toHom.pullback f).pullback i₀ :=
        localSystemHom_eq_of_pathConnected ω.toHom ((Ω.toHom.pullback f).pullback i₀) hω_at_k₀
      -- Step 7: Show (Ω.pullback f)_* [z] = 0, then cancel automorphism Ω.pullback f!
      have hΩ_zero : mapLocalHomologyHom (Ω.toHom.pullback f) k (QuotientAddGroup.mk z) = 0 := by
        rw [← hz_from_z₀]
        have hnat := congrArg (fun g => g (QuotientAddGroup.mk z₀))
          (mapLocalHomology_naturality i₀ (Ω.toHom.pullback f) k)
        simp only [AddMonoidHom.comp_apply] at hnat
        rw [hnat, ← hω_eq]
        -- Expand ω = τG ∘ β ∘ (τH⁻¹.pullback j) ∘ α
        let w₁ : LocalHomology K₀ (pullbackLocalSystem j (pullbackLocalSystem (f.comp s) L)) k :=
          mapLocalHomologyHom (τH.invHom.pullback j) k z₀'
        let w₂ : LocalHomology K₀ (pullbackLocalSystem (s.comp j) (pullbackLocalSystem f L)) k :=
          mapLocalHomologyHom β.toHom k w₁
        have hω_apply : mapLocalHomologyHom ω.toHom k (QuotientAddGroup.mk z₀) =
            mapLocalHomologyHom τG.toHom k w₂ := by
          simp only [w₂, w₁, z₀', ω, LocalSystemIso.trans, LocalSystemIso.symm,
            LocalSystemIso.pullback, mapLocalHomologyHom_comp, AddMonoidHom.comp_apply]
        rw [hω_apply]
        have hG := congrArg (fun g => g w₂)
          (mapLocalHomology_homotopy G (pullbackLocalSystem f L) k)
        simp only [AddMonoidHom.comp_apply] at hG
        rw [← hG]
        -- Factor (s ∘ j)_* w₂ through s_* (j_* ...)
        have hsj := congrArg (fun g => g (mapLocalHomologyHom ((pullbackCompIso s f L).invHom.pullback j) k w₁))
          (mapLocalHomology_comp j s (pullbackLocalSystem f L) k)
        simp only [AddMonoidHom.comp_apply] at hsj
        have hw₂ : w₂ = mapLocalHomologyHom (pullbackCompIso j s (pullbackLocalSystem f L)).toHom k
            (mapLocalHomologyHom ((pullbackCompIso s f L).invHom.pullback j) k w₁) := by
          simp only [w₂, β, LocalSystemIso.trans, LocalSystemIso.symm, LocalSystemIso.pullback,
            mapLocalHomologyHom_comp, AddMonoidHom.comp_apply]
        rw [hw₂, ← hsj]
        have hnat_β := congrArg (fun g => g w₁)
          (mapLocalHomology_naturality j (pullbackCompIso s f L).invHom k)
        simp only [AddMonoidHom.comp_apply] at hnat_β
        rw [← hnat_β]
        have hnat_τH := congrArg (fun g => g z₀')
          (mapLocalHomology_naturality j τH.invHom k)
        simp only [AddMonoidHom.comp_apply] at hnat_τH
        change mapLocalHomology s (pullbackLocalSystem f L) k
            (mapLocalHomologyHom (pullbackCompIso s f L).invHom k
              (mapLocalHomology j (pullbackLocalSystem (f.comp s) L) k
                (mapLocalHomologyHom (τH.invHom.pullback j) k z₀'))) = 0
        rw [← hnat_τH, hj_zero, map_zero, map_zero, map_zero]
      have hinj := (mapLocalHomologyHom_bijective_of_iso (Ω.pullback f) k).1
      exact hinj (by
        change mapLocalHomologyHom (Ω.toHom.pullback f) k (QuotientAddGroup.mk z) =
          mapLocalHomologyHom (Ω.toHom.pullback f) k 0
        rw [hΩ_zero, map_zero])

end MO151031Proof

theorem OMA.solution : type_of% @OMA.S_mo_151031.main := by
  intro X Y _ _ _ _ _ _ _ _ f hbij L hab k
  exact ⟨MO151031Proof.mapLocalHomology_injective f hbij L hab k,
    MO151031Proof.mapLocalHomology_surjective f hbij L k⟩
