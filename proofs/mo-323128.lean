import OMAStatements.S_mo_323128

open OMA.S_mo_323128

namespace OMA.P_mo_323128

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Category

universe u v w t

section

variable {C : Type u} [Category.{v} C] [Abelian C]

open HomologicalComplex DerivedCategory

lemma efface_derived [HasDerivedCategory.{w} C] {B : C} {K : CochainComplex C ℤ} {i : ℤ}
    (φ : Q.obj K ⟶ Q.obj ((single C (ComplexShape.up ℤ) i).obj B))
    (n : ℤ) (hn : i < n) [K.IsStrictlyGE n] :
    ∃ (M : C) (j : B ⟶ M), Mono j ∧
      φ ≫ Q.map ((single C (ComplexShape.up ℤ) i).map j) = 0 := by
  obtain ⟨L, _, g, ι, h, rfl⟩ := left_fac_of_isStrictlyGE φ i
  rw [isIso_Q_map_iff_quasiIso] at h
  have : QuasiIsoAt ι i := inferInstance
  have hα' : ι.f i ≫ L.pOpcycles i = (singleObjXSelf (ComplexShape.up ℤ) i B).hom ≫
      (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap ι i ≫ L.homologyι i := by
    rw [homologyι_naturality, singleObjHomologySelfIso_inv_homologyι_assoc,
      ← pOpcycles_singleObjOpcyclesSelfIso_inv_assoc, Iso.inv_hom_id_assoc, p_opcyclesMap]
  have hmono : Mono (ι.f i) := by
    have : Mono (ι.f i ≫ L.pOpcycles i) := by
      rw [hα']
      infer_instance
    exact mono_of_mono _ (L.pOpcycles i)
  let r : L ⟶ (single C (ComplexShape.up ℤ) i).obj (L.X i) :=
    mkHomToSingle (𝟙 _) (by
      rintro j rfl
      apply (L.isZero_of_isStrictlyGE (j + 1) j (by simp)).eq_of_src)
  refine ⟨L.X i, (singleObjXSelf (ComplexShape.up ℤ) i B).inv ≫ ι.f i, ?_, ?_⟩
  · infer_instance
  · have h1 : ι ≫ r = (single C (ComplexShape.up ℤ) i).map
        ((singleObjXSelf (ComplexShape.up ℤ) i B).inv ≫ ι.f i) := by
      apply HomologicalComplex.to_single_hom_ext
      rw [HomologicalComplex.comp_f, mkHomToSingle_f, single_map_f_self]
      simp
    have h2 : g ≫ r = 0 := by
      apply HomologicalComplex.to_single_hom_ext
      apply (K.isZero_of_isStrictlyGE n i hn).eq_of_src
    rw [← h1, Q.map_comp, assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, h2, Q.map_zero]

lemma efface [HasExt.{w} C] {X B : C} {n : ℕ} (x : Ext X B (n + 1)) :
    ∃ (M : C) (j : B ⟶ M), Mono j ∧ x.comp (Ext.mk₀ j) (add_zero _) = 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  have := K.isStrictlyGE_of_ge (-n) 0 (by lia)
  let := HasDerivedCategory.standard C
  let E := (singleFunctors C).shiftIso ((n + 1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℤ)) 0 (by lia)
  obtain ⟨M, j, hj, hφ⟩ := efface_derived (K := K) (i := -((n + 1 : ℕ) : ℤ))
    (x.hom ≫ E.hom.app B) (-n) (by lia)
  refine ⟨M, j, hj, ?_⟩
  apply Ext.homEquiv.injective
  simp only [← cancel_mono (E.hom.app M), Ext.zero_hom, Limits.zero_comp]
  have hnat := E.hom.naturality j
  change ((singleFunctor C 0).map j)⟦((n + 1 : ℕ) : ℤ)⟧' ≫ E.hom.app M =
    E.hom.app B ≫ (singleFunctor C _).map j at hnat
  change (x.comp (Ext.mk₀ j) (add_zero _)).hom ≫ E.hom.app M = 0
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, assoc, hnat, ← assoc]
  exact hφ

end

theorem helper :
    ∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
      (J : GrothendieckTopology C) (K : GrothendieckTopology D)
      [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
      [HasExt.{t} (Sheaf J AddCommGrpCat.{w})] [HasExt.{t} (Sheaf K AddCommGrpCat.{w})]
      (f : D ⥤ C) [f.IsContinuous K J]
      (L : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w})
      (_adj : L ⊣ f.sheafPushforwardContinuous AddCommGrpCat.{w} K J)
      [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.PreservesZeroMorphisms]
      (γ : ∀ F : Sheaf K AddCommGrpCat.{w}, F.H 0 →+ (L.obj F).H 0),
      (∀ {F G} (g : F ⟶ G) (x : F.H 0),
        γ G (x.comp (Ext.mk₀ g) rfl) = (γ F x).comp (Ext.mk₀ (L.map g)) rfl) →
      ∃! φ : ∀ (n : ℕ) (F : Sheaf K AddCommGrpCat.{w}), F.H n →+ (L.obj F).H n,
        φ 0 = γ ∧
        (∀ (n : ℕ) {F G} (g : F ⟶ G) (x : F.H n),
          φ n G (x.comp (Ext.mk₀ g) rfl) =
            (φ n F x).comp (Ext.mk₀ (L.map g)) rfl) ∧
        (∀ (n : ℕ) (S : ShortComplex (Sheaf K AddCommGrpCat.{w}))
          (h : S.ShortExact) (x : S.X₃.H n),
          φ (n + 1) S.X₁ (x.comp h.extClass rfl) =
            (φ n S.X₃ x).comp (h.map_of_exact L).extClass rfl) := by
  intro C D _ _ J K _ _ _ _ f _ L _adj _ _ _ γ hγ
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let Z := (constantSheaf K AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))
  let c := γ Z (Ext.mk₀ (𝟙 Z))
  let φ : ∀ (n : ℕ) (F : Sheaf K AddCommGrpCat.{w}), F.H n →+ (L.obj F).H n := fun n F =>
    { toFun := fun x => c.comp (x.mapExactFunctor L) (zero_add n)
      map_zero' := by simp
      map_add' := fun a b => by simp [Ext.comp_add] }
  have hφ0 : φ 0 = γ := by
    funext F
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have := hγ g (Ext.mk₀ (𝟙 Z))
    rw [Ext.mk₀_id_comp] at this
    rw [this]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Ext.mapExactFunctor_mk₀]
  have hφ1 : ∀ (n : ℕ) {F G} (g : F ⟶ G) (x : F.H n),
      φ n G (x.comp (Ext.mk₀ g) rfl) = (φ n F x).comp (Ext.mk₀ (L.map g)) rfl := by
    intro n F G g x
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  have hφ2 : ∀ (n : ℕ) (S : ShortComplex (Sheaf K AddCommGrpCat.{w}))
      (h : S.ShortExact) (x : S.X₃.H n),
      φ (n + 1) S.X₁ (x.comp h.extClass rfl) =
        (φ n S.X₃ x).comp (h.map_of_exact L).extClass rfl := by
    intro n S h x
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm
  refine ⟨φ, ⟨hφ0, hφ1, hφ2⟩, ?_⟩
  rintro ψ ⟨hψ0, -, hψ2⟩
  funext n
  induction n with
  | zero => rw [hψ0, hφ0]
  | succ n ih =>
    funext F
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨M, j, hj, hx⟩ := efface x
    let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel j)) hj
        (inferInstanceAs (Epi (cokernel.π j)))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
    have e1 := hψ2 n S hS y
    have e2 := hφ2 n S hS y
    rw [ih] at e1
    exact e1.trans e2.symm

end OMA.P_mo_323128

theorem OMA.solution : type_of% @OMA.S_mo_323128.main := OMA.P_mo_323128.helper
