import OMAStatements.S_mo_321045

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex.HomComplex

namespace WG
universe u v w
section General
variable {C : Type*} [Category C] [Abelian C]
abbrev HC (C : Type*) [Category C] [Preadditive C] := HomotopyCategory C (ComplexShape.up ℤ)
abbrev Q (C : Type*) [Category C] [Preadditive C] := HomotopyCategory.quotient C (ComplexShape.up ℤ)
noncomputable abbrev S (C : Type*) [Category C] [Preadditive C] [HasZeroObject C] := HomologicalComplex.single C (ComplexShape.up ℤ) 0
noncomputable abbrev H (C : Type*) [Category C] [Abelian C] := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
noncomputable def fac (X : CochainComplex C ℤ) : (H C).obj ((Q C).obj X) ≅ X.homology 0 :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).app X
noncomputable def se {M : C} {X : CochainComplex C ℤ} (f : (Q C).obj ((S C).obj M) ⟶ (Q C).obj X) : M ⟶ X.homology 0 :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv ≫ (fac ((S C).obj M)).inv ≫ (H C).map f ≫ (fac X).hom
lemma map_fac {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    (H C).map ((Q C).map f) ≫ (fac N).hom = (fac M).hom ≫ homologyMap f 0 :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).hom.naturality f
lemma map_fac_inv {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    (fac M).inv ≫ (H C).map ((Q C).map f) = homologyMap f 0 ≫ (fac N).inv :=
  ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).inv.naturality f).symm
lemma se_pre {M N : C} {X : CochainComplex C ℤ} (g : M ⟶ N) (f : (Q C).obj ((S C).obj N) ⟶ (Q C).obj X) :
    se ((Q C).map ((S C).map g) ≫ f) = g ≫ se f := by
  simp only [se, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (fac ((S C).obj M)).inv, map_fac_inv, Category.assoc, singleObjHomologySelfIso_inv_naturality_assoc]
lemma se_map {M : C} {X : CochainComplex C ℤ} (f : (S C).obj M ⟶ X) :
    se ((Q C).map f) = (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 M).inv ≫ cyclesMap f 0 ≫ X.homologyπ 0 := by
  rw [se, map_fac f, Iso.inv_hom_id_assoc, ← homologyπ_naturality, ← Category.assoc]
  congr 1
lemma cval {M : C} {X : CochainComplex C ℤ} (f : M ⟶ X.X 0) (hf : f ≫ X.d 0 1 = 0) :
    (Cocycle.fromSingleMk f (add_zero 0) 1 (by decide) hf).homOf.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ f := by
  let c := Cocycle.fromSingleMk f (add_zero 0) 1 (by decide) hf
  have hc : Cochain.ofHom c.homOf = (c : Cochain ((CochainComplex.singleFunctor C 0).obj M) X 0) := congrArg (fun q : Cocycle ((CochainComplex.singleFunctor C 0).obj M) X 0 => (q : Cochain ((CochainComplex.singleFunctor C 0).obj M) X 0)) ((Cocycle.equivHom _ _).apply_symm_apply c)
  simpa only [c, Cochain.ofHom_v, Cocycle.fromSingleMk_coe, Cochain.fromSingleMk_v] using
    congrArg (fun z : Cochain ((CochainComplex.singleFunctor C 0).obj M) X 0 => z.v 0 0 (add_zero 0)) hc
lemma cycle_repr {M : C} {X : CochainComplex C ℤ} (f : (S C).obj M ⟶ X) :
    ∃ (x : M ⟶ X.cycles 0) (hx : (x ≫ X.iCycles 0) ≫ X.d 0 1 = 0),
       x = (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 M).inv ≫ cyclesMap f 0 ∧
       f = (Cocycle.fromSingleMk (x ≫ X.iCycles 0) (add_zero 0) 1 (by decide) hx).homOf := by
  let x := (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 M).inv ≫ cyclesMap f 0
  have hx : (x ≫ X.iCycles 0) ≫ X.d 0 1 = 0 := by simp [Category.assoc]
  refine ⟨x, hx, rfl, ?_⟩
  apply from_single_hom_ext
  rw [cval]
  have he : x ≫ X.iCycles 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ f.f 0 := by
    simp [x, Category.assoc, cyclesMap_i]
  rw [he, Iso.hom_inv_id_assoc]
lemma stalk_zero_of_boundary {M : C} {X : CochainComplex C ℤ} (f : M ⟶ X.X 0) (hf : f ≫ X.d 0 1 = 0)
    (g : M ⟶ X.X (-1)) (hg : g ≫ X.d (-1) 0 = f) :
    (Q C).map (Cocycle.fromSingleMk f (add_zero 0) 1 (by decide) hf).homOf = 0 := by
  let c := Cocycle.fromSingleMk f (add_zero 0) 1 (by decide) hf
  let z := Cochain.fromSingleMk g (n := -1) (by decide : (0 : ℤ) + -1 = -1)
  have h := (Cochain.equivHomotopy c.homOf 0).symm ⟨z, by
    simp only [Cochain.ofHom_zero, add_zero]
    rw [Cochain.δ_fromSingleMk g (by decide) 0 0 (by decide), hg]
    exact congrArg (fun q : Cocycle ((S C).obj M) X 0 => (q : Cochain ((S C).obj M) X 0)) ((Cocycle.equivHom _ _).apply_symm_apply c)⟩
  rw [← (Q C).map_zero]
  exact HomotopyCategory.eq_of_homotopy _ _ h
lemma se_bij (M : C) [Projective M] (X : CochainComplex C ℤ) : Function.Bijective (se (M := M) (X := X)) := by
  constructor
  · suffices hz : ∀ f, se (M := M) (X := X) f = 0 → f = 0 by
      intro a b h
      apply sub_eq_zero.mp (hz (a-b) ?_)
      have hs : se (a-b) = se a - se b := by
        simp only [se, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]
      rw [hs, h, sub_self]
    intro f hf
    obtain ⟨f, rfl⟩ := (Q C).map_surjective f
    obtain ⟨x, hx, he, hr⟩ := cycle_repr f
    have hz : x ≫ X.homologyπ 0 = 0 := by rw [he, Category.assoc, ← se_map]; exact hf
    let sc := ShortComplex.mk (X.toCycles (-1) 0) (X.homologyπ 0) (X.toCycles_comp_homologyπ _ _)
    have hex : sc.Exact := sc.exact_of_g_is_cokernel (X.homologyIsCokernel (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by decide)))
    let g := hex.liftFromProjective x hz
    have hg : g ≫ X.toCycles (-1) 0 = x := hex.liftFromProjective_comp x hz
    have hg' : g ≫ X.d (-1) 0 = x ≫ X.iCycles 0 := by
      simpa [Category.assoc] using congrArg (fun l => l ≫ X.iCycles 0) hg
    rw [hr]
    exact stalk_zero_of_boundary _ hx g hg'
  · intro f
    obtain ⟨x, hx⟩ := Projective.factors f (X.homologyπ 0)
    have hz : (x ≫ X.iCycles 0) ≫ X.d 0 1 = 0 := by simp [Category.assoc]
    let g : (S C).obj M ⟶ X := (Cocycle.fromSingleMk (x ≫ X.iCycles 0) (add_zero 0) 1 (by decide) hz).homOf
    refine ⟨(Q C).map g, ?_⟩
    rw [se_map, ← hx, ← Category.assoc]
    congr 1
    apply (cancel_mono (X.iCycles 0)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
    dsimp only [g]
    rw [cval, Iso.inv_hom_id_assoc]

lemma bij_sq {A B D E : Type*} {f : A → B} {g : D → E} (a : A ≃ D) (b : B ≃ E)
    (h : ∀ x, b (f x) = g (a x)) : Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · intro hf
    have hg := b.bijective.comp (hf.comp a.symm.bijective)
    convert hg using 1
    funext x
    change g x = b (f (a.symm x))
    rw [h, a.apply_symm_apply]
  · intro hg
    have hf := b.symm.bijective.comp (hg.comp a.bijective)
    convert hf using 1
    funext x
    change f x = b.symm (g (a x))
    rw [← h, b.symm_apply_apply]
noncomputable def post {D : Type*} [Category D] (T : D) {X Y : D} (e : X ≅ Y) : (T ⟶ X) ≃ (T ⟶ Y) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp [Category.assoc]
  right_inv f := by simp [Category.assoc]
def preBij {D : Type*} [Category D] {U V : D} (f : U ⟶ V) (X : D) := Function.Bijective (fun g : V ⟶ X => f ≫ g)
lemma pre_iso {D : Type*} [Category D] {U V Y Z : D} (f : U ⟶ V) (e : Y ≅ Z) : preBij f Y ↔ preBij f Z :=
  bij_sq (post V e) (post U e) (fun _ => Category.assoc _ _ _)
lemma pre_stalk {U V : C} [Projective U] [Projective V] (f : U ⟶ V) (X : CochainComplex C ℤ) :
    preBij ((Q C).map ((S C).map f)) ((Q C).obj X) ↔ preBij f (X.homology 0) :=
  bij_sq (Equiv.ofBijective _ (se_bij V X)) (Equiv.ofBijective _ (se_bij U X)) (se_pre f)

def van (P X : HC C) := ∀ (n : ℤ) (f : P ⟶ X⟦n⟧), f = 0
lemma van_src_shift {P X : HC C} (h : van P X) (i n : ℤ) (f : P⟦i⟧ ⟶ X⟦n⟧) : f = 0 := by
  let j := -i
  let e := (shiftFunctorCompIsoId (HC C) i j (by dsimp [j]; omega)).app P
  let d := (shiftFunctorAdd (HC C) n j).app X
  have hh := h (n + j) (e.inv ≫ f⟦j⟧' ≫ d.inv)
  have hz : f⟦j⟧' = 0 := by
    simpa [Category.assoc] using congrArg (fun g => e.hom ≫ g ≫ d.hom) hh
  exact (shiftFunctor (HC C) j).map_injective (by simpa only [Functor.map_zero] using hz)
lemma triangle_pre (T : Triangle (HC C)) (hd : T ∈ distinguishedTriangles) (X : HC C) :
    van T.obj₃ X ↔ ∀ n : ℤ, preBij T.mor₁ (X⟦n⟧) := by
  constructor
  · intro h n
    constructor
    · intro a b hab
      change T.mor₁ ≫ a = T.mor₁ ≫ b at hab
      have hz : T.mor₁ ≫ (a - b) = 0 := by rw [Preadditive.comp_sub, hab, sub_self]
      obtain ⟨g, hg⟩ := T.yoneda_exact₂ hd _ hz
      exact sub_eq_zero.mp (by rw [hg, h n g, comp_zero])
    · intro a
      have hz : T.invRotate.mor₁ ≫ a = 0 := van_src_shift h (-1) n _
      obtain ⟨g, hg⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hd) a hz
      exact ⟨g, hg.symm⟩
  · intro h n g
    have hh : T.mor₂ ≫ g = 0 := (h n).injective (by
      change T.mor₁ ≫ (T.mor₂ ≫ g) = T.mor₁ ≫ 0
      simp [← Category.assoc, comp_distTriang_mor_zero₁₂ T hd])
    obtain ⟨b, hb⟩ := T.yoneda_exact₃ hd g hh
    have hz : ∃ a : T.obj₂⟦(1 : ℤ)⟧ ⟶ X⟦n⟧, T.mor₁⟦(1 : ℤ)⟧' ≫ a = b := by
      let e := shiftEquiv (HC C) (1 : ℤ)
      let d : X⟦n - 1⟧⟦(1 : ℤ)⟧ ≅ X⟦n⟧ := ((shiftFunctorAdd' (HC C) (n - 1) (1 : ℤ) n (by omega)).app X).symm
      let bb : T.obj₁ ⟶ X⟦n - 1⟧ := e.functor.preimage (b ≫ d.inv)
      obtain ⟨a, ha⟩ := (h (n - 1)).surjective bb
      refine ⟨a⟦(1 : ℤ)⟧' ≫ d.hom, ?_⟩
      change T.mor₁ ≫ a = bb at ha
      rw [← Category.assoc, ← Functor.map_comp, ha]
      change e.functor.map bb ≫ d.hom = b
      rw [show e.functor.map bb = b ≫ d.inv from e.functor.map_preimage _]
      exact (post _ d).apply_symm_apply b
    obtain ⟨a, ha⟩ := hz
    rw [hb, ← ha, ← Category.assoc, comp_distTriang_mor_zero₃₁ T hd, zero_comp]
noncomputable abbrev Cone {M N : C} (f : M ⟶ N) := CochainComplex.mappingCone ((S C).map f)
lemma cone_bij {U V : C} [Projective U] [Projective V] (f : U ⟶ V) (X : CochainComplex C ℤ) :
    van ((Q C).obj (Cone f)) ((Q C).obj X) ↔ ∀ n : ℤ, preBij f ((X⟦n⟧).homology 0) := by
  let t := CochainComplex.mappingCone.triangleh ((S C).map f)
  have ht := triangle_pre t (HomotopyCategory.mappingCone_triangleh_distinguished ((S C).map f)) ((Q C).obj X)
  change van ((Q C).obj (Cone f)) ((Q C).obj X) ↔
    ∀ n : ℤ, preBij ((Q C).map ((S C).map f)) (((Q C).obj X)⟦n⟧) at ht
  rw [ht]
  apply forall_congr'
  intro n
  exact (pre_iso _ (((Q C).commShiftIso n).app X)).symm.trans (pre_stalk f (X⟦n⟧))
lemma van_pair (D E X : CochainComplex C ℤ) :
    van ((Q C).obj (D ⊞ E)) ((Q C).obj X) ↔ van ((Q C).obj D) ((Q C).obj X) ∧ van ((Q C).obj E) ((Q C).obj X) := by
  let F := Q C
  constructor
  · intro h
    constructor
    · intro n g
      have hg := h n (F.map biprod.fst ≫ g)
      have hh := congrArg (fun l => F.map (biprod.inl : D ⟶ D ⊞ E) ≫ l) hg
      simpa [← Category.assoc, ← F.map_comp] using hh
    · intro n g
      have hg := h n (F.map biprod.snd ≫ g)
      have hh := congrArg (fun l => F.map (biprod.inr : E ⟶ D ⊞ E) ≫ l) hg
      simpa [← Category.assoc, ← F.map_comp] using hh
  · rintro ⟨hD, hE⟩ n g
    have he : (biprod.fst : D ⊞ E ⟶ D) ≫ biprod.inl + (biprod.snd : D ⊞ E ⟶ E) ≫ biprod.inr = 𝟙 (D ⊞ E) := by
      apply biprod.hom_ext' <;> simp
    have Fadd : F.Additive := inferInstanceAs ((Q C).Additive)
    have hs := congrArg (fun a : D ⊞ E ⟶ D ⊞ E => F.map a ≫ g) he
    change F.map _ ≫ g = F.map (𝟙 _) ≫ g at hs
    rw [F.map_id, Category.id_comp] at hs
    simp only [Functor.map_add, Functor.map_comp, Preadditive.add_comp, Category.assoc] at hs
    rw [hD n (F.map (biprod.inl : D ⟶ D ⊞ E) ≫ g), hE n (F.map (biprod.inr : E ⟶ D ⊞ E) ≫ g), comp_zero, comp_zero, add_zero] at hs
    exact hs.symm
lemma acyclic_zero (X : CochainComplex C ℤ) (d : ℤ) [X.IsStrictlyLE d] [∀ i, Projective (X.X i)] (h : X.Acyclic) : IsZero ((Q C).obj X) := by
  let := CochainComplex.isKProjective_of_projective X d
  rw [IsZero.iff_id_eq_zero, ← (Q C).map_id, ← (Q C).map_zero]
  exact HomotopyCategory.eq_of_homotopy (𝟙 X) 0 (CochainComplex.IsKProjective.homotopyZero (𝟙 X) h)
lemma res [HasProjectiveResolutions C] (M : C) : ∃ (X : CochainComplex C ℤ), X.IsStrictlyLE 0 ∧ (∀ i, Projective (X.X i)) ∧
    ∃ f : X ⟶ (S C).obj M, QuasiIso f := by
  let p := projectiveResolution M
  let e := ComplexShape.embeddingDownNat
  refine ⟨p.complex.extend e, inferInstance, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ j, e.f j = i
    · obtain ⟨j, hj⟩ := hi
      exact Projective.of_iso (p.complex.extendXIso e hj).symm inferInstance
    · exact (p.complex.isZero_extend_X e i (fun j h => hi ⟨j,h⟩)).projective
  · let f := extendMap p.π e
    have : QuasiIso f := inferInstance
    have iso : ((ChainComplex.single₀ C).obj M).extend e ≅ (S C).obj M := by
      apply extendSingleIso
      rfl
    exact ⟨f ≫ iso.hom, inferInstance⟩
lemma bip_zero {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D] {a b : D} (ha : IsZero a) (hb : IsZero b) : IsZero (a ⊞ b) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext'
  · exact ha.eq_of_src _ _
  · exact hb.eq_of_src _ _
lemma coneLE {M N : C} (f : M ⟶ N) : (Cone f).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (CochainComplex.mappingCone.isZero_X_iff _ i).mpr ⟨isZero_single_obj_X _ _ _ _ (by omega), isZero_single_obj_X _ _ _ _ (by omega)⟩
lemma coneGE {M N : C} (f : M ⟶ N) : (Cone f).IsStrictlyGE (-1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (CochainComplex.mappingCone.isZero_X_iff _ i).mpr ⟨isZero_single_obj_X _ _ _ _ (by omega), isZero_single_obj_X _ _ _ _ (by omega)⟩
lemma stk_prj (M : C) (h : Projective M) (i : ℤ) : Projective (((S C).obj M).X i) := by
  by_cases hi : i = 0
  · subst i; exact Projective.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 M).symm h
  · exact (isZero_single_obj_X _ _ _ _ hi).projective
lemma cone_prj {M N : C} (f : M ⟶ N) (hm : Projective M) (hn : Projective N) (i : ℤ) : Projective ((Cone f).X i) := by
  have := stk_prj M hm (i+1)
  have := stk_prj N hn i
  exact Projective.of_iso (homotopyCofiber.XIsoBiprod ((S C).map f) i (i + 1) rfl).symm inferInstance
noncomputable def pairH {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D]
    (A B Z : D) : ((A ⊞ B) ⟶ Z) ≃ (A ⟶ Z) × (B ⟶ Z) where
  toFun g := (biprod.inl ≫ g, biprod.inr ≫ g)
  invFun p := biprod.desc p.1 p.2
  left_inv g := by apply biprod.hom_ext' <;> simp
  right_inv p := by ext <;> simp
end General

section Modules
variable {R : Type v} [Ring R]
lemma finite_iso {M N : ModuleCat.{w} R} (e : M ≅ N) [Finite N] : Finite M :=
  Finite.of_injective e.hom (ModuleCat.mono_iff_injective _ |>.mp inferInstance)
lemma finite_bip {M N : ModuleCat.{w} R} [Finite M] [Finite N] : Finite (M ⊞ N : ModuleCat.{w} R) :=
  finite_iso (ModuleCat.biprodIsoProd M N)
lemma finite_zero {M : ModuleCat.{w} R} (h : IsZero M) : Finite M := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance
lemma stk_fin (M : ModuleCat.{w} R) [Finite M] (i : ℤ) : Finite (((S (ModuleCat.{w} R)).obj M).X i) := by
  by_cases hi : i = 0
  · subst i; exact finite_iso (singleObjXSelf (ComplexShape.up ℤ) 0 M)
  · exact finite_zero (isZero_single_obj_X _ _ _ _ hi)
lemma cone_fin {M N : ModuleCat.{w} R} (f : M ⟶ N) [Finite M] [Finite N] (i : ℤ) : Finite ((Cone f).X i) := by
  have := stk_fin M (i+1)
  have := stk_fin N i
  have := finite_bip (M := ((S _).obj M).X (i+1)) (N := ((S _).obj N).X i)
  exact finite_iso (homotopyCofiber.XIsoBiprod ((S _).map f) i (i + 1) rfl)
lemma fin_homology (X : CochainComplex (ModuleCat.{w} R) ℤ) (i : ℤ) [Finite (X.X i)] : Finite (X.homology i) := by
  have : Finite (X.cycles i) := Finite.of_injective (X.iCycles i) ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Finite.of_surjective (X.homologyπ i) ((ModuleCat.epi_iff_surjective _).mp inferInstance)

variable [Finite R]
noncomputable def prj (e : R) : Submodule R R := LinearMap.range (LinearMap.mulRight R e)
noncomputable def E (e : R) : ModuleCat.{w} R := ModuleCat.of R (Shrink.{w} (prj e))
noncomputable def rg (e : R) : E.{v,w} e ≃ₗ[R] prj e := Shrink.linearEquiv R _
instance (e : R) : Finite (E.{v,w} e) := Finite.of_injective (rg e) (rg e).injective
noncomputable def elem (e : R) : E.{v,w} e := (rg e).symm ⟨e, ⟨1, one_mul e⟩⟩
noncomputable def gen {M : ModuleCat.{w} R} (e : R) (m : M) : E e ⟶ M :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton R M m).comp ((prj e).subtype.comp (rg e).toLinearMap))
lemma gen_val {M : ModuleCat.{w} R} (e : R) (m : M) (a : E.{v,w} e) :
    (gen e m).hom a = (rg e a).val • m := rfl
lemma rg_elem (e : R) : (rg e (elem.{v,w} e)).val = e := by rw [elem, LinearEquiv.apply_symm_apply]
lemma smul_elem (e : R) (he : e * e = e) : e • elem.{v,w} e = elem.{v,w} e := by
  apply (rg e).injective
  rw [map_smul]
  apply Subtype.ext
  change e * (rg e (elem.{v,w} e)).val = (rg e (elem.{v,w} e)).val
  rw [rg_elem, he]
noncomputable def eval {M : ModuleCat.{w} R} (e : R) (he : e * e = e) : (E e ⟶ M) ≃ {x : M // e • x = x} where
  toFun g := ⟨g.hom (elem e), by rw [← map_smul, smul_elem _ he]⟩
  invFun x := gen e x.val
  left_inv g := by
    ext z
    obtain ⟨y, hy⟩ := (rg e z).property
    change y * e = (rg e z).val at hy
    change (gen e (g.hom (elem e))).hom z = g.hom z
    rw [gen_val, ← hy, mul_smul, ← map_smul, smul_elem _ he, ← map_smul]
    congr 1
    apply (rg e).injective
    rw [map_smul]
    apply Subtype.ext
    change y * (rg e (elem.{v,w} e)).val = (rg e z).val
    rw [rg_elem, hy]
  right_inv m := by
    apply Subtype.ext
    change (gen e m.val).hom (elem e) = m.val
    rw [gen_val, rg_elem, m.property]
lemma projective_E (e : R) (he : e * e = e) : Projective (E.{v,w} e) := by
  constructor
  intro U V f g hg
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective g).mp hg (f.hom (elem e))
  refine ⟨gen e z, (eval e he).injective (Subtype.ext ?_)⟩
  change g.hom ((gen e z).hom (elem e)) = f.hom (elem e)
  rw [gen_val, rg_elem, map_smul]
  change g.hom z = _ at hz
  rw [hz, ← map_smul, smul_elem _ he]
noncomputable def arrow (e f a : R) : E.{v,w} f ⟶ E.{v,w} e :=
  gen f ((rg e).symm ⟨a * e, ⟨a, rfl⟩⟩)
lemma eval_arrow {M : ModuleCat.{w} R} (e f a : R) (he : e * e = e) (hf : f * f = f)
    (hb : f * a = a) (g : E e ⟶ M) :
    ((eval f hf) (arrow e f a ≫ g)).val = a • ((eval e he) g).val := by
  change g.hom ((gen f ((rg e).symm ⟨a * e, ⟨a,rfl⟩⟩)).hom (elem f)) = a • g.hom (elem e)
  rw [gen_val, rg_elem, ← g.hom.map_smul a (elem e)]
  congr 1
  apply (rg e).injective
  rw [map_smul (rg e), map_smul (rg e), LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change f * (a * e) = a * (rg e (elem.{v,w} e)).val
  rw [rg_elem, ← mul_assoc, hb]
lemma eval_add_val {M : ModuleCat.{w} R} (e : R) (he : e * e = e) (g h : E e ⟶ M) :
    ((eval e he) (g + h)).val = ((eval e he) g).val + ((eval e he) h).val := rfl
lemma small_zero {e f : R} (he : e*e = e) (hf : f*f = f) (hs : e+f = 1)
    {M : ModuleCat.{w} R} [Finite M] {p : E e ⟶ E f} {q : E e ⟶ E f ⊞ E f}
    (hp : preBij p M) (hq : preBij q M) : IsZero M := by
  have : Finite (E e ⟶ M) := Finite.of_injective _ (eval (M := M) e he).injective
  have : Finite (E f ⟶ M) := Finite.of_injective _ (eval (M := M) f hf).injective
  have h₁ := Nat.card_congr (Equiv.ofBijective _ hp)
  have h₂ := Nat.card_congr ((Equiv.ofBijective _ hq).symm.trans (pairH (E f) (E f) M))
  rw [Nat.card_prod, ← h₁] at h₂
  have hpos : 0 < Nat.card (E f ⟶ M) := Nat.card_pos
  have hon : Nat.card (E f ⟶ M) = 1 := by nlinarith
  have zs : Subsingleton (E f ⟶ M) := (Nat.card_eq_one_iff_unique.mp hon).1
  have zt : Subsingleton (E e ⟶ M) := (Nat.card_eq_one_iff_unique.mp (h₁.symm.trans hon)).1
  have ht (m : M) : m = 0 := by
    have hh (r : R) [Subsingleton (E r ⟶ M)] : r • m = 0 := by
      have h := congrArg (fun l : E r ⟶ M => l.hom (elem r)) (Subsingleton.elim (gen r m) 0)
      rw [gen_val, rg_elem] at h
      exact h
    have h := add_smul e f m
    rw [hs, one_smul, hh e, hh f, add_zero] at h
    exact h
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (ht x).trans (ht y).symm⟩
end Modules

abbrev K := ZMod 2
abbrev B := K × K
abbrev W := Fin 3 → K
instance : Module B W := Module.compHom W (RingHom.fst K K)
instance : Module Bᵐᵒᵖ W := Module.compHom W ((RingHom.snd K K).comp (RingEquiv.toOpposite B).symm.toRingHom)
@[simp] lemma lsm (b : B) (w : W) (i : Fin 3) : (b • w) i = b.1 * w i := rfl
@[simp] lemma rsm (b : Bᵐᵒᵖ) (w : W) (i : Fin 3) : (b • w) i = b.unop.2 * w i := rfl
instance : SMulCommClass B Bᵐᵒᵖ W where
  smul_comm b c w := by ext i; simp [mul_left_comm]
instance : IsScalarTower K B W where
  smul_assoc r b w := by change (r * b.1) • w = r • b.1 • w; rw [mul_smul]
instance : IsScalarTower K Bᵐᵒᵖ W where
  smul_assoc r b w := by change (r * b.unop.2) • w = r • b.unop.2 • w; rw [mul_smul]
abbrev R₀ := TrivSqZeroExt B W
instance : Finite R₀ := Finite.of_equiv (B × W) (Equiv.refl _)
abbrev LK := ULift.{u} K
abbrev LA := (ULift.{v} R₀)ᵐᵒᵖ
abbrev RR := LA.{v}ᵐᵒᵖ
instance : Finite LA := Finite.of_equiv (ULift R₀) MulOpposite.opEquiv
instance : Finite RR := Finite.of_equiv (ULift R₀) (RingEquiv.opOp _).toEquiv
instance : Algebra LK LA :=
  ((algebraMap K LA).comp (ULift.ringEquiv : LK ≃+* K).toRingHom).toAlgebra' (by
    intro r a
    exact Algebra.commutes (R := K) r.down a)
instance : FiniteDimensional LK LA := Module.Finite.of_finite
abbrev rr : RR.{v} ≃+* R₀ := (RingEquiv.opOp (ULift R₀)).symm.trans ULift.ringEquiv
abbrev xd : R₀ := TrivSqZeroExt.inl (1, 0)
abbrev yd : R₀ := TrivSqZeroExt.inl (0, 1)
noncomputable abbrev ad (i : Fin 3) : R₀ := TrivSqZeroExt.inr (Pi.single i 1)
lemma xd2 : xd * xd = xd := by ext <;> simp [xd]
lemma yd2 : yd * yd = yd := by ext <;> simp [yd]
lemma xy1 : xd + yd = 1 := by ext <;> simp [xd, yd]
lemma ax (i : Fin 3) : xd * ad i = ad i := by ext <;> simp [xd, ad]
abbrev L := ℕ → K
abbrev N := L × L
abbrev pack (x y : L) : L := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)
lemma pack_bij : Function.Bijective (fun z : L × L => pack z.1 z.2) := by
  constructor
  · intro a b h
    apply Prod.ext
    · funext n
      have hh := congrFun h (2 * n)
      simpa [pack, show (2*n) % 2 = 0 by omega, show (2*n) / 2 = n by omega] using hh
    · funext n
      have hh := congrFun h (2 * n + 1)
      simpa [pack, show (2*n+1) % 2 ≠ 0 by omega, show (2*n+1) / 2 = n by omega] using hh
  · intro z
    refine ⟨(fun n => z (2*n), fun n => z (2*n+1)), ?_⟩
    funext n
    change pack _ _ n = z n
    simp only [pack]
    split <;> congr 1 <;> omega
abbrev act (a : R₀) (m : N) : N :=
  (a.fst.1 • m.1 + a.snd 0 • m.2 + a.snd 1 • pack m.2 0 + a.snd 2 • pack 0 m.2, a.fst.2 • m.2)
instance : Module R₀ N where
  smul := act
  one_smul m := by change act 1 m = m; simp [act]
  zero_smul m := by change act 0 m = 0; simp [act]
  smul_zero a := by change act a 0 = 0; ext i <;> simp [pack]
  smul_add a m n := by
    change act a (m+n) = act a m + act a n
    ext i <;> by_cases hi : i % 2 = 0 <;> simp [act, pack, hi] <;> ring
  add_smul a b m := by
    change act (a+b) m = act a m + act b m
    ext i <;> by_cases hi : i % 2 = 0 <;> simp [act, pack, hi] <;> ring
  mul_smul a b m := by
    change act (a*b) m = act a (act b m)
    ext i <;> by_cases hi : i % 2 = 0 <;> simp [pack, hi] <;> ring
abbrev LN := ULift.{w} N
instance : Module RR.{v} LN.{w} := Module.compHom _ (rr : RR.{v} ≃+* R₀).toRingHom
abbrev x : RR.{v} := rr.symm xd
abbrev y : RR.{v} := rr.symm yd
noncomputable abbrev a (i : Fin 3) : RR.{v} := rr.symm (ad i)
lemma x2 : (x : RR.{v}) * x = x := by rw [← map_mul, xd2]
lemma y2 : (y : RR.{v}) * y = y := by rw [← map_mul, yd2]
lemma xys : (x : RR.{v}) + y = 1 := by rw [← map_add, xy1, map_one]
lemma xa (i : Fin 3) : (x : RR.{v}) * a i = a i := by rw [← map_mul, ax]
lemma smul_opt (r : RR.{v}) (n : LN.{w}) : (r • n).down = act (rr r) n.down := rfl
lemma x_act (n : LN.{w}) : ((x : RR.{v}) • n).down = (n.down.1, 0) := by simp [smul_opt, act, xd]
lemma y_act (n : LN.{w}) : ((y : RR.{v}) • n).down = (0, n.down.2) := by simp [smul_opt, act, yd]
lemma a0_act (n : LN.{w}) : ((a 0 : RR.{v}) • n).down = (n.down.2, 0) := by simp [smul_opt, act, ad]
lemma a1_act (n : LN.{w}) : ((a 1 : RR.{v}) • n).down = (pack n.down.2 0, 0) := by simp [smul_opt, act, ad]
lemma a2_act (n : LN.{w}) : ((a 2 : RR.{v}) • n).down = (pack 0 n.down.2, 0) := by simp [smul_opt, act, ad, show (0 : Fin 3) ≠ 2 by decide]
noncomputable def ex : {n : LN.{w} // (x : RR.{v}) • n = n} ≃ L where
  toFun n := n.val.down.1
  invFun l := ⟨⟨(l, 0)⟩, ULift.down_injective (by rw [x_act])⟩
  left_inv n := by
    apply Subtype.ext
    apply ULift.down_injective
    have h := congrArg ULift.down n.property
    rwa [x_act] at h
  right_inv _ := rfl
noncomputable def ey : {n : LN.{w} // (y : RR.{v}) • n = n} ≃ L where
  toFun n := n.val.down.2
  invFun l := ⟨⟨(0, l)⟩, ULift.down_injective (by rw [y_act])⟩
  left_inv n := by
    apply Subtype.ext
    apply ULift.down_injective
    have h := congrArg ULift.down n.property
    rwa [y_act] at h
  right_inv _ := rfl
lemma pack_add (p q : L) : pack p 0 + pack 0 q = pack p q := by
  funext i
  by_cases h : i % 2 = 0 <;> simp [pack,h]

abbrev MC := ModuleCat.{w} RR.{v}
abbrev Big : MC.{v,w} := ModuleCat.of RR.{v} LN.{w}
instance : Projective (E.{v,w} x.{v}) := projective_E _ x2
instance : Projective (E.{v,w} y.{v}) := projective_E _ y2
noncomputable def p : E.{v,w} x.{v} ⟶ E.{v,w} y.{v} := arrow y x (a 0)
noncomputable def q : E.{v,w} x.{v} ⟶ E.{v,w} y.{v} ⊞ E.{v,w} y.{v} := arrow y x (a 1) ≫ biprod.inl + arrow y x (a 2) ≫ biprod.inr
noncomputable def bx : (E x ⟶ Big.{v,w}) ≃ L := (eval x x2).trans ex
noncomputable def byy : (E y ⟶ Big.{v,w}) ≃ L := (eval y y2).trans ey
lemma p_big : preBij p.{v,w} Big.{v,w} := by
  apply (bij_sq byy.{v,w} bx.{v,w} (g := id) ?_).mpr Function.bijective_id
  intro g
  change (((eval x x2) (arrow y x (a 0) ≫ g)).val : LN.{w}).down.1 = (((eval y y2) g).val : LN.{w}).down.2
  rw [eval_arrow _ _ _ _ _ (xa 0), a0_act]
lemma q_big : preBij q.{v,w} Big.{v,w} := by
  apply (bij_sq ((pairH (E y) (E y) Big).trans (Equiv.prodCongr byy byy)) bx.{v,w} ?_).mpr pack_bij
  intro g
  change (((eval x x2) (q ≫ g)).val : LN.{w}).down.1 = pack
    (((eval y y2) (biprod.inl ≫ g)).val : LN.{w}).down.2 (((eval y y2) (biprod.inr ≫ g)).val : LN.{w}).down.2
  rw [q, Preadditive.add_comp, Category.assoc, Category.assoc, eval_add_val,
    eval_arrow _ _ _ _ _ (xa 1), eval_arrow _ _ _ _ _ (xa 2)]
  change (((a 1 : RR.{v}) • _ : LN.{w}).down.1 + ((a 2 : RR.{v}) • _ : LN.{w}).down.1) = _
  rw [a1_act, a2_act]
  exact pack_add _ _
lemma big_nzero : ¬ IsZero Big.{v,w} := by
  intro hz
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  let a : Big.{v,w} := ⟨(1, 0)⟩
  have hh : a = 0 := hs.elim _ _
  have hn : (1 : K) = 0 := congrArg (fun z : Big.{v,w} => z.down.1 0) hh
  exact one_ne_zero hn

noncomputable def P : CochainComplex MC.{v,w} ℤ := Cone p.{v,w} ⊞ Cone q.{v,w}
lemma P_le : P.{v,w}.IsStrictlyLE 0 := by
  have := coneLE p.{v,w}
  have := coneLE q.{v,w}
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (bip_zero ((Cone p).isZero_of_isStrictlyLE 0 i hi) ((Cone q).isZero_of_isStrictlyLE 0 i hi)).of_iso (biprodXIso _ _ i)
lemma P_ge : P.{v,w}.IsStrictlyGE (-1) := by
  have := coneGE p.{v,w}
  have := coneGE q.{v,w}
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (bip_zero ((Cone p).isZero_of_isStrictlyGE (-1) i hi) ((Cone q).isZero_of_isStrictlyGE (-1) i hi)).of_iso (biprodXIso _ _ i)
lemma P_prj (i : ℤ) : Module.Projective RR.{v} (P.{v,w}.X i) := by
  have := cone_prj p.{v,w} inferInstance inferInstance i
  have := cone_prj q.{v,w} inferInstance inferInstance i
  have : Projective (P.{v,w}.X i) := Projective.of_iso (biprodXIso (Cone p) (Cone q) i).symm inferInstance
  infer_instance
lemma P_fin (i : ℤ) : Module.Finite RR.{v} (P.{v,w}.X i) := by
  have := finite_bip (M := E.{v,w} y) (N := E.{v,w} y)
  have := cone_fin p.{v,w} i
  have := cone_fin q.{v,w} i
  have := finite_bip (M := (Cone p.{v,w}).X i) (N := (Cone q.{v,w}).X i)
  have : Finite (P.{v,w}.X i) := finite_iso (biprodXIso (Cone p) (Cone q) i)
  exact Module.Finite.of_finite
lemma P_iff (X : CochainComplex MC.{v,w} ℤ) :
    van ((Q MC).obj P) ((Q MC).obj X) ↔
      (∀ m : ℤ, preBij p ((X⟦m⟧).homology 0)) ∧ (∀ m : ℤ, preBij q ((X⟦m⟧).homology 0)) :=
  (van_pair (Cone p) (Cone q) X).trans (and_congr (cone_bij p X) (cone_bij q X))
lemma P_detects (X : CochainComplex MC.{v,w} ℤ) (hX : ∃ n, X.IsStrictlyLE n)
    (hp : ∀ i, Module.Projective RR.{v} (X.X i)) (hf : ∀ i, Module.Finite RR.{v} (X.X i)) :
    OMA.S_mo_321045.DetectsZero P X := by
  intro h
  obtain ⟨d, hd⟩ := hX
  have : ∀ i, Projective (X.X i) := fun i => ModuleCat.projective_of_categoryTheory_projective _
  apply acyclic_zero X d
  intro i
  have he : (X⟦i⟧).homology 0 ≅ X.homology i := (CochainComplex.ShiftSequence.shiftIso MC i 0 i (add_zero i)).app X
  have : Finite (X.X i) := Module.finite_of_finite RR.{v}
  have := fin_homology X i
  have := finite_iso he
  obtain ⟨h₁, h₂⟩ := (P_iff X).mp h
  exact (X.exactAt_iff_isZero_homology i).mpr ((small_zero x2 y2 xys (h₁ i) (h₂ i)).of_iso he.symm)
lemma counterexample : ∃ X : CochainComplex MC.{v,w} ℤ, X.IsStrictlyLE 0 ∧ (∀ i, Module.Projective RR.{v} (X.X i)) ∧
    ¬ OMA.S_mo_321045.DetectsZero P X := by
  obtain ⟨X, hX, hp, f, hf⟩ := res Big.{v,w}
  let e (i : ℤ) : X.homology i ≅ ((S MC).obj Big).homology i := asIso (homologyMap f i)
  let e0 : X.homology 0 ≅ Big.{v,w} := e 0 ≪≫ singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Big
  refine ⟨X, hX, fun i => ModuleCat.projective_of_module_projective _, ?_⟩
  intro h
  have hz : IsZero ((Q MC).obj X) := h ((P_iff X).mpr (by
    have hi (i : ℤ) : preBij p (X.homology i) ∧ preBij q (X.homology i) := by
      by_cases hz : i = 0
      · subst i
        exact ⟨(pre_iso p e0).mpr p_big, (pre_iso q e0).mpr q_big⟩
      · have hzero := (isZero_single_obj_homology (ComplexShape.up ℤ) 0 Big i hz).of_iso (e i)
        constructor <;> exact ⟨fun a b _ => hzero.eq_of_tgt _ _, fun a => ⟨0, hzero.eq_of_tgt _ _⟩⟩
    constructor <;> intro i
    · exact (pre_iso p ((CochainComplex.ShiftSequence.shiftIso MC i 0 i (add_zero i)).app X)).mpr (hi i).1
    · exact (pre_iso q ((CochainComplex.ShiftSequence.shiftIso MC i 0 i (add_zero i)).app X)).mpr (hi i).2))
  exact big_nzero (((H MC).map_isZero hz).of_iso (fac X ≪≫ e0).symm)
end WG

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321045.main) := by
  intro h
  have t := @h WG.LK WG.LA inferInstance inferInstance inferInstance inferInstance
  obtain ⟨X, hd, hp, hn⟩ := WG.counterexample
  exact hn (t WG.P ⟨0, WG.P_le⟩ ⟨-1, WG.P_ge⟩ WG.P_prj WG.P_fin WG.P_detects X ⟨0,hd⟩ hp)
