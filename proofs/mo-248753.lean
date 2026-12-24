import OMAStatements.S_mo_248753

open OMA.S_mo_248753
open CategoryTheory Limits ZeroObject Pretriangulated

namespace OMA.P_mo_248753

structure Obj where
  dim : ℕ
  act : ℕ → (Fin dim → ZMod 2) →ₗ[ZMod 2] (Fin dim → ZMod 2)

structure Hom (X Y : Obj) where
  toLinearMap : (Fin X.dim → ZMod 2) →ₗ[ZMod 2] (Fin Y.dim → ZMod 2)
  comm : ∀ i, toLinearMap ∘ₗ X.act i = Y.act i ∘ₗ toLinearMap

lemma Hom.ext {X Y : Obj} {f g : Hom X Y} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; simp_all

instance : SmallCategory Obj where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ => by ext; simp⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun i => by
    rw [LinearMap.comp_assoc, f.comm i, ← LinearMap.comp_assoc, g.comm i, LinearMap.comp_assoc]⟩
  id_comp _ := Hom.ext (by ext; simp)
  comp_id _ := Hom.ext (by ext; simp)
  assoc _ _ _ := Hom.ext (by ext; simp)

@[simp] lemma id_toLinearMap (X : Obj) : (𝟙 X : Hom X X).toLinearMap = LinearMap.id := rfl
@[simp] lemma comp_toLinearMap {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

instance (X Y : Obj) : Finite (X ⟶ Y) :=
  Finite.of_injective
    (fun (f : X ⟶ Y) => (f.toLinearMap : (Fin X.dim → ZMod 2) → (Fin Y.dim → ZMod 2)))
    (fun _ _ h => Hom.ext (LinearMap.ext (congr_fun h)))

instance (X Y : Obj) : AddCommGroup (X ⟶ Y) where
  add f g := ⟨f.toLinearMap + g.toLinearMap, fun i => by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm i, g.comm i]⟩
  zero := ⟨0, fun _ => by simp⟩
  neg f := ⟨-f.toLinearMap, fun i => by
    rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm i]⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, fun i => by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm i, g.comm i]⟩
  nsmul n f := ⟨n • f.toLinearMap, fun i => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm i]⟩
  zsmul n f := ⟨n • f.toLinearMap, fun i => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm i]⟩
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  add_comm _ _ := Hom.ext (add_comm _ _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Hom.ext (zero_nsmul _)
  nsmul_succ _ _ := Hom.ext (succ_nsmul _ _)
  zsmul_zero' _ := Hom.ext (zero_zsmul _)
  zsmul_succ' n f := Hom.ext (SubNegMonoid.zsmul_succ' n f.toLinearMap)
  zsmul_neg' n f := Hom.ext (SubNegMonoid.zsmul_neg' n f.toLinearMap)

@[simp] lemma zero_toLinearMap (X Y : Obj) : (0 : X ⟶ Y).toLinearMap = 0 := rfl
@[simp] lemma add_toLinearMap {X Y : Obj} (f g : X ⟶ Y) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl
@[simp] lemma neg_toLinearMap {X Y : Obj} (f : X ⟶ Y) :
    (-f).toLinearMap = -f.toLinearMap := rfl
@[simp] lemma sub_toLinearMap {X Y : Obj} (f g : X ⟶ Y) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

instance : Preadditive Obj where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

def zeroObj : Obj := ⟨0, fun _ => 0⟩

lemma isZero_zeroObj : IsZero zeroObj := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => Hom.ext ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => Hom.ext ?_⟩⟩⟩
  · ext v i; exact Fin.elim0 v
  · ext v i; exact Fin.elim0 i

instance : HasZeroObject Obj := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

section Biproducts

def fstLM (n m : ℕ) : (Fin (n + m) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v i := v (Fin.castAdd m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndLM (n m : ℕ) : (Fin (n + m) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v j := v (Fin.natAdd n j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inlLM (n m : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + m) → ZMod 2) where
  toFun v k := if h : k.1 < n then v ⟨k.1, h⟩ else 0
  map_add' _ _ := by ext k; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp; split_ifs <;> simp

def inrLM (n m : ℕ) : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (n + m) → ZMod 2) where
  toFun v k := if h : k.1 < n then 0 else v ⟨k.1 - n, by omega⟩
  map_add' _ _ := by ext k; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp; split_ifs <;> simp

lemma fstLM_inlLM (n m : ℕ) : fstLM n m ∘ₗ inlLM n m = LinearMap.id := by
  ext v i; simp [fstLM, inlLM]

lemma sndLM_inrLM (n m : ℕ) : sndLM n m ∘ₗ inrLM n m = LinearMap.id := by
  ext v j
  have h : ¬ (n + j.1 < n) := by omega
  simp [sndLM, inrLM, h]

lemma fstLM_inrLM (n m : ℕ) : fstLM n m ∘ₗ inrLM n m = 0 := by
  ext v i; simp [fstLM, inrLM]

lemma sndLM_inlLM (n m : ℕ) : sndLM n m ∘ₗ inlLM n m = 0 := by
  ext v j
  have h : ¬ (n + j.1 < n) := by omega
  simp [sndLM, inlLM, h]

lemma inlLM_fstLM_add_inrLM_sndLM (n m : ℕ) :
    inlLM n m ∘ₗ fstLM n m + inrLM n m ∘ₗ sndLM n m = LinearMap.id := by
  ext v k
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    inlLM, inrLM, fstLM, sndLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  split_ifs with h
  · simp
  · have hk : Fin.natAdd n ⟨k.1 - n, by omega⟩ = k := by
      ext; dsimp; omega
    simp [hk]

abbrev biprodObj (X Y : Obj) : Obj where
  dim := X.dim + Y.dim
  act i := inlLM X.dim Y.dim ∘ₗ X.act i ∘ₗ fstLM X.dim Y.dim +
           inrLM X.dim Y.dim ∘ₗ Y.act i ∘ₗ sndLM X.dim Y.dim

def biprodBicone (X Y : Obj) : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := ⟨fstLM X.dim Y.dim, fun i => by
    dsimp [biprodObj]
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      fstLM_inlLM, LinearMap.id_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      fstLM_inrLM, LinearMap.zero_comp, LinearMap.zero_comp, add_zero]⟩
  snd := ⟨sndLM X.dim Y.dim, fun i => by
    dsimp [biprodObj]
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      sndLM_inlLM, LinearMap.zero_comp, LinearMap.zero_comp, zero_add,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, sndLM_inrLM, LinearMap.id_comp]⟩
  inl := ⟨inlLM X.dim Y.dim, fun i => by
    dsimp [biprodObj]
    rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, fstLM_inlLM,
      LinearMap.comp_id, LinearMap.comp_assoc, LinearMap.comp_assoc, sndLM_inlLM,
      LinearMap.comp_zero, LinearMap.comp_zero, add_zero]⟩
  inr := ⟨inrLM X.dim Y.dim, fun i => by
    dsimp [biprodObj]
    rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, fstLM_inrLM,
      LinearMap.comp_zero, LinearMap.comp_zero, zero_add,
      LinearMap.comp_assoc, LinearMap.comp_assoc, sndLM_inrLM, LinearMap.comp_id]⟩
  inl_fst := Hom.ext (fstLM_inlLM X.dim Y.dim)
  inl_snd := Hom.ext (sndLM_inlLM X.dim Y.dim)
  inr_fst := Hom.ext (fstLM_inrLM X.dim Y.dim)
  inr_snd := Hom.ext (sndLM_inrLM X.dim Y.dim)

instance : HasBinaryBiproducts Obj where
  has_binary_biproduct X Y := by
    refine HasBinaryBiproduct.mk ⟨biprodBicone X Y, ?_⟩
    exact isBinaryBilimitOfTotal (biprodBicone X Y)
      (Hom.ext (inlLM_fstLM_add_inrLM_sndLM X.dim Y.dim))

end Biproducts

def forgetU : Obj ⥤ ModuleCat.{0} (ZMod 2) where
  obj X := ModuleCat.of (ZMod 2) (Fin X.dim → ZMod 2)
  map f := ModuleCat.ofHom f.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forgetU.Additive where
  map_add := rfl

def isBounded (K : CochainComplex Obj ℤ) : Prop :=
  ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b

def bounded : ObjectProperty (HomotopyCategory Obj (.up ℤ)) :=
  fun X => isBounded X.as

lemma isStrictlyLE_mappingCone {K L : CochainComplex Obj ℤ} (f : K ⟶ L)
    (b₁ b₂ b : ℤ) [K.IsStrictlyLE b₁] [L.IsStrictlyLE b₂] (hb₁ : b₁ ≤ b + 1) (hb₂ : b₂ ≤ b) :
    (CochainComplex.mappingCone f).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  simp only [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE b₁ (i + 1) (by omega),
         L.isZero_of_isStrictlyLE b₂ i (by omega)⟩

instance : bounded.ContainsZero where
  exists_zero :=
    ⟨(HomotopyCategory.quotient Obj (.up ℤ)).obj 0,
      Functor.map_isZero _ (Limits.isZero_zero _),
      ⟨0, 0,
        (by change CochainComplex.IsStrictlyGE (0 : CochainComplex Obj ℤ) 0; infer_instance),
        (by change CochainComplex.IsStrictlyLE (0 : CochainComplex Obj ℤ) 0; infer_instance)⟩⟩

instance : bounded.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift X hX := by
        obtain ⟨K, rfl⟩ := X.quotient_obj_surjective
        obtain ⟨a, b, hGE, hLE⟩ := hX
        haveI : CochainComplex.IsStrictlyGE K a := hGE
        haveI : CochainComplex.IsStrictlyLE K b := hLE
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        exact ⟨a - n, b - n,
          CochainComplex.isStrictlyGE_shift K a n (a - n) (by omega),
          CochainComplex.isStrictlyLE_shift K b n (b - n) (by omega)⟩ }

instance : bounded.IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨a₁, b₁, _, _⟩ := h₁
    obtain ⟨a₂, b₂, _, _⟩ := h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient Obj (.up ℤ)).map_surjective T.mor₁
    refine ⟨_, ?_,
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _)
        (by
          change T.mor₁ ≫ 𝟙 T.obj₂ = 𝟙 T.obj₁ ≫ (HomotopyCategory.quotient Obj (.up ℤ)).map f
          rw [hf, Category.comp_id]
          exact (Category.id_comp T.mor₁).symm))⟩⟩
    refine ⟨min (a₁ - 1) a₂, max b₁ b₂,
      CochainComplex.isStrictlyGE_mappingCone f a₁ a₂ (min (a₁ - 1) a₂) (by omega) (by omega),
      isStrictlyLE_mappingCone f b₁ b₂ (max b₁ b₂) (by omega) (by omega)⟩

instance : bounded.IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

abbrev D : Type := bounded.FullSubcategory

instance finite_hom_D (X Y : D) : Finite (X ⟶ Y) := by
  obtain ⟨a, b, hGE, hLE⟩ := X.property
  have hfin_ch : Finite (X.obj.as ⟶ Y.obj.as) := by
    refine Finite.of_injective
      (f := fun (φ : X.obj.as ⟶ Y.obj.as) (i : Finset.Icc a b) => φ.f i.1) ?_
    intro φ ψ h
    ext i : 2
    by_cases hi : a ≤ i ∧ i ≤ b
    · exact congr_fun h ⟨i, Finset.mem_Icc.mpr hi⟩
    · have hz : IsZero (X.obj.as.X i) := by
        rcases lt_or_ge i a with hlt | hge
        · exact CochainComplex.isZero_of_isStrictlyGE X.obj.as a i hlt
        · exact CochainComplex.isZero_of_isStrictlyLE X.obj.as b i (by omega)
      exact hz.eq_of_src _ _
  have hsurj : Function.Surjective
      (fun (φ : X.obj.as ⟶ Y.obj.as) =>
        (ObjectProperty.homMk
          ((HomotopyCategory.quotient Obj (.up ℤ)).map φ) : X ⟶ Y)) := by
    intro g
    obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient Obj (.up ℤ)).map_surjective g.hom
    exact ⟨φ, InducedCategory.hom_ext hφ⟩
  exact Finite.of_surjective _ hsurj

noncomputable abbrev U_K :
    HomotopyCategory Obj (.up ℤ) ⥤ HomotopyCategory (ModuleCat.{0} (ZMod 2)) (.up ℤ) :=
  forgetU.mapHomotopyCategory (.up ℤ)

noncomputable abbrev P : ObjectProperty D :=
  (HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} (ZMod 2))).inverseImage
    (bounded.ι ⋙ U_K)

instance : P.IsTriangulated := inferInstance

lemma mem_P_trW_iff {X Y : D} (φ : X.obj.as ⟶ Y.obj.as) :
    P.trW (ObjectProperty.homMk
      ((HomotopyCategory.quotient Obj (.up ℤ)).map φ)) ↔
      ∀ n : ℤ, IsIso (HomologicalComplex.homologyMap
        ((forgetU.mapHomologicalComplex (.up ℤ)).map φ) n) := by
  dsimp [P]
  rw [ObjectProperty.inverseImage_trW_iff]
  dsimp [U_K]
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  change HomotopyCategory.quasiIso (ModuleCat.{0} (ZMod 2)) (.up ℤ)
    ((forgetU.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient Obj (.up ℤ)).map φ)) ↔ _
  have hfac : (forgetU.mapHomotopyCategory (.up ℤ)).map
      ((HomotopyCategory.quotient Obj (.up ℤ)).map φ) =
      (HomotopyCategory.quotient (ModuleCat.{0} (ZMod 2)) (.up ℤ)).map
        ((forgetU.mapHomologicalComplex (.up ℤ)).map φ) := rfl
  rw [hfac]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff
    ((forgetU.mapHomologicalComplex (.up ℤ)).map φ)).trans (by
      simp only [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff,
        quasiIsoAt_iff_isIso_homologyMap])

abbrev SObj : Obj := ⟨1, fun _ => 0⟩

def eActLM : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v j := if j = 0 then v 1 else 0
  map_add' _ _ := by ext j; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext j; dsimp; split_ifs <;> simp

abbrev EObj (k : ℕ) : Obj :=
  ⟨2, fun i => if i = k then eActLM else 0⟩

def ιE (k : ℕ) : SObj ⟶ EObj k where
  toLinearMap :=
    { toFun := fun v j => if j = 0 then v 0 else 0
      map_add' := fun _ _ => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ => by ext j; dsimp; split_ifs <;> simp }
  comm i := by
    ext v j
    dsimp [SObj, EObj, eActLM]
    split_ifs <;> simp

def πE (k : ℕ) : EObj k ⟶ SObj where
  toLinearMap :=
    { toFun := fun v _ => v 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm i := by
    ext v j
    dsimp [SObj, EObj, eActLM]
    split_ifs <;> simp

lemma ιE_comp_πE (k : ℕ) : ιE k ≫ πE k = 0 := by
  apply Hom.ext
  ext v j
  simp [ιE, πE]

def S0Ch : CochainComplex Obj ℤ where
  X i := if i = 0 then SObj else zeroObj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def S1Ch : CochainComplex Obj ℤ where
  X i := if i = 1 then SObj else zeroObj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def YCh (k : ℕ) : CochainComplex Obj ℤ where
  X i := if i = 0 then EObj k else if i = 1 then SObj else zeroObj
  d i j :=
    if hi : i = 0 then
      if hj : j = 1 then
        eqToHom (by simp [hi]) ≫ πE k ≫ eqToHom (by simp [hj])
      else 0
    else 0
  shape i j hij := by
    by_cases hi : i = 0
    · by_cases hj : j = 1
      · exfalso; apply hij; simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j l _ _ := by
    by_cases hi : i = 0 <;> by_cases hj : j = 1 <;> by_cases hl : l = 1 <;>
      simp [hi, hj, hl, Limits.zero_comp, Limits.comp_zero]

lemma S0Ch_bounded : isBounded S0Ch := by
  refine ⟨0, 0, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have h : i ≠ 0 := by omega
    simpa [S0Ch, h] using isZero_zeroObj
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have h : i ≠ 0 := by omega
    simpa [S0Ch, h] using isZero_zeroObj

lemma S1Ch_bounded : isBounded S1Ch := by
  refine ⟨1, 1, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have h : i ≠ 1 := by omega
    simpa [S1Ch, h] using isZero_zeroObj
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have h : i ≠ 1 := by omega
    simpa [S1Ch, h] using isZero_zeroObj

lemma YCh_bounded (k : ℕ) : isBounded (YCh k) := by
  refine ⟨0, 1, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simpa [YCh, h0, h1] using isZero_zeroObj
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simpa [YCh, h0, h1] using isZero_zeroObj

def S0 : D := ⟨(HomotopyCategory.quotient Obj (.up ℤ)).obj S0Ch, S0Ch_bounded⟩
def S1 : D := ⟨(HomotopyCategory.quotient Obj (.up ℤ)).obj S1Ch, S1Ch_bounded⟩
def YObj (k : ℕ) : D := ⟨(HomotopyCategory.quotient Obj (.up ℤ)).obj (YCh k), YCh_bounded k⟩

def sCh (k : ℕ) : S0Ch ⟶ YCh k where
  f i :=
    if hi : i = 0 then
      eqToHom (by simp [S0Ch, hi]) ≫ ιE k ≫ eqToHom (by simp [YCh, hi])
    else 0
  comm' i j _ := by
    dsimp [S0Ch, YCh]
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 1
      · subst hj
        change (eqToHom rfl ≫ ιE k ≫ eqToHom rfl) ≫ (eqToHom rfl ≫ πE k ≫ eqToHom rfl) = 0 ≫ 0
        simp [ιE_comp_πE]
      · simp [hj]
    · simp [hi]; exact Hom.ext (LinearMap.comp_zero _)

def fCh (k : ℕ) : S1Ch ⟶ YCh k where
  f i :=
    if hi : i = 1 then
      eqToHom (by simp [S1Ch, hi]) ≫ 𝟙 SObj ≫ eqToHom (by simp [YCh, hi])
    else 0
  comm' i j _ := by
    dsimp [S1Ch, YCh]
    by_cases hi : i = 1
    · subst hi; simp
    · simp [hi]; exact Hom.ext (LinearMap.comp_zero _)

lemma YCh_d_0_1 (k : ℕ) : (YCh k).d 0 1 = πE k := by
  change eqToHom rfl ≫ πE k ≫ eqToHom rfl = πE k; simp

lemma sCh_f_0 (k : ℕ) : (sCh k).f 0 = ιE k := by
  change eqToHom rfl ≫ ιE k ≫ eqToHom rfl = ιE k; simp

lemma fCh_f_1 (k : ℕ) : (fCh k).f 1 = 𝟙 SObj := by
  change eqToHom rfl ≫ 𝟙 SObj ≫ eqToHom rfl = 𝟙 SObj; simp

def sMor (k : ℕ) : S0 ⟶ YObj k :=
  ObjectProperty.homMk ((HomotopyCategory.quotient Obj (.up ℤ)).map (sCh k))

def fMor (k : ℕ) : S1 ⟶ YObj k :=
  ObjectProperty.homMk ((HomotopyCategory.quotient Obj (.up ℤ)).map (fCh k))

lemma moduleCat_homologyMap_π {K L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ}
    (Φ : K ⟶ L) (x : LinearMap.ker (K.sc 0).g.hom) :
    ((K.sc 0).moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map Φ) ≫
      (L.sc 0).moduleCatHomologyIso.hom)
      ((K.sc 0).moduleCatLeftHomologyData.π x) =
    (L.sc 0).moduleCatLeftHomologyData.π ⟨(Φ.f 0) x.1, by
      change (L.d 0 ((ComplexShape.up ℤ).next 0)) ((Φ.f 0) x.1) = 0
      have hx : (K.d 0 ((ComplexShape.up ℤ).next 0)) x.1 = 0 := x.2
      have hcomm : (L.d 0 ((ComplexShape.up ℤ).next 0)) ((Φ.f 0) x.1) =
          (Φ.f ((ComplexShape.up ℤ).next 0)) ((K.d 0 ((ComplexShape.up ℤ).next 0)) x.1) :=
        congr_arg (fun m => m x.1) (Φ.comm 0 ((ComplexShape.up ℤ).next 0))
      rw [hcomm, hx, map_zero]⟩ := by
  let φsc : K.sc 0 ⟶ L.sc 0 := (HomologicalComplex.shortComplexFunctor _ _ 0).map Φ
  calc
    ((K.sc 0).moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φsc ≫
        (L.sc 0).moduleCatHomologyIso.hom) ((K.sc 0).moduleCatLeftHomologyData.π x)
      = (((K.sc 0).moduleCatLeftHomologyData.π ≫ (K.sc 0).moduleCatHomologyIso.inv) ≫
          ShortComplex.homologyMap φsc ≫ (L.sc 0).moduleCatHomologyIso.hom) x := rfl
    _ = ((K.sc 0).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
          (L.sc 0).moduleCatCyclesIso.hom ≫ (L.sc 0).moduleCatLeftHomologyData.π) x := by
        rw [← ShortComplex.moduleCatCyclesIso_inv_π]
        simp only [Category.assoc, ShortComplex.homologyπ_naturality_assoc,
          ShortComplex.π_moduleCatCyclesIso_hom]
    _ = (L.sc 0).moduleCatLeftHomologyData.π
          (((K.sc 0).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
            (L.sc 0).moduleCatCyclesIso.hom) x) := rfl
    _ = _ := by
        congr 1
        apply Subtype.ext
        have hi : ((K.sc 0).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
            (L.sc 0).moduleCatCyclesIso.hom ≫ (L.sc 0).moduleCatLeftHomologyData.i) x =
            ((K.sc 0).moduleCatLeftHomologyData.i ≫ φsc.τ₂) x := by
          rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
            ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
        exact hi

lemma sMor_mem_trW (k : ℕ) : P.trW (sMor k) := by
  refine (mem_P_trW_iff (X := S0) (Y := YObj k) (sCh k)).mpr ?_
  intro n
  let Φ := (forgetU.mapHomologicalComplex (.up ℤ)).map (sCh k)
  change IsIso (HomologicalComplex.homologyMap Φ n)
  by_cases hn0 : n = 0
  · subst hn0
    let S₁ := ((forgetU.mapHomologicalComplex (.up ℤ)).obj S0Ch).sc 0
    let S₂ := ((forgetU.mapHomologicalComplex (.up ℤ)).obj (YCh k)).sc 0
    have hiso : IsIso (ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ 0 |>.map Φ)) := by
      let e₁ := S₁.moduleCatHomologyIso
      let e₂ := S₂.moduleCatHomologyIso
      suffices hbij : Function.Bijective (e₁.inv ≫
          ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ 0 |>.map Φ) ≫ e₂.hom) by
        have : IsIso (e₁.inv ≫
            ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ 0 |>.map Φ) ≫ e₂.hom) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr hbij
        have hcomp : ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ 0 |>.map Φ) =
            e₁.hom ≫ (e₁.inv ≫
              ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ 0 |>.map Φ) ≫ e₂.hom) ≫
              e₂.inv := by simp
        rw [hcomp]
        infer_instance
      have hprev : (ComplexShape.up ℤ).prev 0 = -1 :=
        (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
      have hnext : (ComplexShape.up ℤ).next 0 = 1 :=
        (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by simp)
      have hS₂_f : S₂.f = 0 := by
        change forgetU.map ((YCh k).d ((ComplexShape.up ℤ).prev 0) 0) = 0
        rw [hprev]
        rfl
      constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        have hab' := (moduleCat_homologyMap_π Φ x).symm.trans (hab.trans (moduleCat_homologyMap_π Φ y))
        have hsub : _ - _ ∈ LinearMap.range S₂.moduleCatToCycles :=
          (Submodule.Quotient.eq _).mp hab'
        rcases hsub with ⟨u, hu⟩
        have hu0 : (S₂.moduleCatToCycles u).1 = 0 := by
          change (S₂.f) u = 0
          rw [hS₂_f]; rfl
        have hxy_val : (Φ.f 0) x.1 = (Φ.f 0) y.1 := by
          have h1 := congr_arg Subtype.val hu
          dsimp at h1
          rw [hu0] at h1
          exact (sub_eq_zero.mp h1.symm)
        have hxy : x = y := by
          apply Subtype.ext
          let xv : Fin 1 → ZMod 2 := x.1
          let yv : Fin 1 → ZMod 2 := y.1
          change xv = yv
          funext j
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have h0 : (ιE k).toLinearMap xv = (ιE k).toLinearMap yv := by
            rw [← sCh_f_0]; exact hxy_val
          simpa [ιE] using congr_fun h0 0
        rw [hxy]
      · intro b
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        let yv : Fin 2 → ZMod 2 := y.1
        have hy1 : yv 1 = 0 := by
          have hy : ((YCh k).d 0 ((ComplexShape.up ℤ).next 0)).toLinearMap y.1 = 0 := y.2
          rw [hnext, YCh_d_0_1] at hy
          exact congr_fun (show (πE k).toLinearMap yv = 0 from hy) 0
        let x : LinearMap.ker S₁.g.hom := ⟨fun _ => yv 0, rfl⟩
        refine ⟨S₁.moduleCatLeftHomologyData.π x, ?_⟩
        rw [moduleCat_homologyMap_π Φ x]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
        congr 1
        apply Subtype.ext
        change ((sCh k).f 0).toLinearMap x.1 = yv
        rw [sCh_f_0]
        funext j
        fin_cases j
        · rfl
        · exact hy1.symm
    exact hiso
  · by_cases hn1 : n = 1
    · subst hn1
      have h1 : IsZero (((forgetU.mapHomologicalComplex (.up ℤ)).obj S0Ch).homology 1) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
          ShortComplex.moduleCat_exact_iff]
        intro v _
        refine ⟨0, ?_⟩
        rw [map_zero]
        change (0 : Fin 0 → ZMod 2) = v
        ext j; exact Fin.elim0 j
      have h2 : IsZero (((forgetU.mapHomologicalComplex (.up ℤ)).obj (YCh k)).homology 1) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology]
        rw [HomologicalComplex.exactAt_iff' _ 0 1 2
          ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 0 1 by simp))
          ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 1 2 by simp))]
        rw [ShortComplex.moduleCat_exact_iff]
        intro v _
        let vv : Fin 1 → ZMod 2 := v
        refine ⟨fun j : Fin 2 => if j = 1 then vv 0 else 0, ?_⟩
        change ((YCh k).d 0 1).toLinearMap (fun j : Fin 2 => if j = 1 then vv 0 else 0) = vv
        rw [YCh_d_0_1]
        change (πE k).toLinearMap (fun j : Fin 2 => if j = 1 then vv 0 else 0) = vv
        funext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        rfl
      exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
    · have h1 : IsZero (((forgetU.mapHomologicalComplex (.up ℤ)).obj S0Ch).homology n) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
          ShortComplex.moduleCat_exact_iff]
        intro v _
        refine ⟨0, ?_⟩
        rw [map_zero]
        change (0 : Fin (S0Ch.X n).dim → ZMod 2) = v
        ext j
        dsimp [S0Ch] at j
        rw [if_neg hn0] at j
        exact Fin.elim0 j
      have h2 : IsZero (((forgetU.mapHomologicalComplex (.up ℤ)).obj (YCh k)).homology n) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
          ShortComplex.moduleCat_exact_iff]
        intro v _
        refine ⟨0, ?_⟩
        rw [map_zero]
        change (0 : Fin ((YCh k).X n).dim → ZMod 2) = v
        ext j
        dsimp [YCh] at j
        rw [if_neg hn0, if_neg hn1] at j
        exact Fin.elim0 j
      exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

def frac (k : ℕ) : P.trW.LeftFraction S1 S0 where
  Y' := YObj k
  f := fMor k
  s := sMor k
  hs := sMor_mem_trW k

noncomputable def locMor (k : ℕ) : P.trW.Q.obj S1 ⟶ P.trW.Q.obj S0 :=
  (frac k).map P.trW.Q (Localization.inverts P.trW.Q P.trW)

lemma locMor_injective : Function.Injective locMor := by
  intro k l hkl
  have hrel : P.trW.LeftFractionRel (frac k) (frac l) :=
    (MorphismProperty.LeftFraction.map_eq_iff P.trW.Q P.trW (frac k) (frac l)).mp hkl
  obtain ⟨Z, t₁, t₂, hst, hft, ht⟩ := hrel
  obtain ⟨t₁_ch, ht₁⟩ := (HomotopyCategory.quotient Obj (.up ℤ)).map_surjective t₁.hom
  obtain ⟨t₂_ch, ht₂⟩ := (HomotopyCategory.quotient Obj (.up ℤ)).map_surjective t₂.hom
  have hft_q : (HomotopyCategory.quotient Obj (.up ℤ)).map (fCh k ≫ t₁_ch) =
      (HomotopyCategory.quotient Obj (.up ℤ)).map (fCh l ≫ t₂_ch) := by
    have h := congr_arg InducedCategory.Hom.hom hft
    simp only [frac, fMor, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom] at h
    rw [Functor.map_comp, Functor.map_comp, ht₁, ht₂]
    exact h
  let hf_hom := HomotopyCategory.homotopyOfEq _ _ hft_q
  have ht_q : P.trW (ObjectProperty.homMk (X := S0) (Y := Z)
      ((HomotopyCategory.quotient Obj (.up ℤ)).map (sCh k ≫ t₁_ch))) := by
    have heq : (ObjectProperty.homMk (X := S0) (Y := Z)
        ((HomotopyCategory.quotient Obj (.up ℤ)).map (sCh k ≫ t₁_ch))) =
        (frac k).s ≫ t₁ := by
      apply InducedCategory.hom_ext
      simp only [frac, sMor, Functor.map_comp, ht₁]
      rfl
    rw [heq]; exact ht
  have hiso0 : IsIso (HomologicalComplex.homologyMap
      ((forgetU.mapHomologicalComplex (.up ℤ)).map (sCh k ≫ t₁_ch)) 0) :=
    (mem_P_trW_iff (X := S0) (Y := Z) (sCh k ≫ t₁_ch)).mp ht_q 0
  let Φ := (forgetU.mapHomologicalComplex (.up ℤ)).map (sCh k ≫ t₁_ch)
  let S₁ := ((forgetU.mapHomologicalComplex (.up ℤ)).obj S0Ch).sc 0
  let S₂ := ((forgetU.mapHomologicalComplex (.up ℤ)).obj Z.1.as).sc 0
  let e₁ := S₁.moduleCatHomologyIso
  let e₂ := S₂.moduleCatHomologyIso
  haveI : IsIso (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map Φ)) := hiso0
  have hbij : Function.Bijective (e₁.inv ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map Φ) ≫ e₂.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hmap_π := moduleCat_homologyMap_π Φ
  -- Now perform the 5-line linear algebra calculation in Z.obj.as.X 0.
  let oneS : Fin (S0Ch.X 0).dim → ZMod 2 := fun _ => 1
  let oneS1 : Fin (S1Ch.X 1).dim → ZMod 2 := fun _ => 1
  let e1_k : Fin ((YCh k).X 0).dim → ZMod 2 := fun j => if j.1 = 1 then 1 else 0
  let e1_l : Fin ((YCh l).X 0).dim → ZMod 2 := fun j => if j.1 = 1 then 1 else 0
  let v : Fin (Z.obj.as.X 0).dim → ZMod 2 := (hf_hom.hom 1 0).toLinearMap oneS1
  have hv_act : (Z.obj.as.X 0).act k v = 0 := by
    have hc := LinearMap.ext_iff.mp ((hf_hom.hom 1 0).comm k) oneS1
    dsimp [v] at hc ⊢
    rw [← hc]
    have h0 : (S1Ch.X 1).act k oneS1 = 0 := rfl
    rw [h0, map_zero]
  have hf_deg1 : (t₁_ch.f 1).toLinearMap ((fCh k).f 1 |>.toLinearMap oneS1) -
      (t₂_ch.f 1).toLinearMap ((fCh l).f 1 |>.toLinearMap oneS1) =
      (Z.obj.as.d 0 1).toLinearMap v := by
    have hcomm := hf_hom.comm 1
    rw [dNext_eq hf_hom.hom (show (ComplexShape.up ℤ).Rel 1 2 by simp),
        prevD_eq hf_hom.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp)] at hcomm
    have hd0 : S1Ch.d 1 2 = 0 := rfl
    rw [hd0, Limits.zero_comp, zero_add] at hcomm
    have h1 := congr_arg (fun m => m.toLinearMap oneS1) hcomm
    simp only [HomologicalComplex.comp_f, comp_toLinearMap, LinearMap.comp_apply,
      add_toLinearMap, LinearMap.add_apply] at h1
    rw [sub_eq_iff_eq_add]
    simpa [v, add_comm] using h1
  let w : Fin (Z.obj.as.X 0).dim → ZMod 2 :=
    (t₁_ch.f 0).toLinearMap e1_k - (t₂_ch.f 0).toLinearMap e1_l - v
  have hw_cocycle : (Z.obj.as.d 0 1).toLinearMap w = 0 := by
    have ht1c := congr_arg (fun m => m.toLinearMap e1_k) (t₁_ch.comm 0 1)
    have ht2c := congr_arg (fun m => m.toLinearMap e1_l) (t₂_ch.comm 0 1)
    simp only [comp_toLinearMap, LinearMap.comp_apply] at ht1c ht2c
    have hπk : ((YCh k).d 0 1).toLinearMap e1_k = ((fCh k).f 1).toLinearMap oneS1 := by
      rw [YCh_d_0_1, fCh_f_1]; ext j; rfl
    have hπl : ((YCh l).d 0 1).toLinearMap e1_l = ((fCh l).f 1).toLinearMap oneS1 := by
      rw [YCh_d_0_1, fCh_f_1]; ext j; rfl
    rw [hπk] at ht1c
    rw [hπl] at ht2c
    dsimp [w]
    rw [map_sub, map_sub, ht1c, ht2c, hf_deg1, sub_self]
  -- By surjectivity of H^0(Φ), w = Φ.f 0 c + Z.d (-1) 0 u for some c, u.
  have hnext : (ComplexShape.up ℤ).next 0 = 1 :=
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  have hw_mem_ker : w ∈ LinearMap.ker S₂.g.hom := by
    change (Z.obj.as.d 0 ((ComplexShape.up ℤ).next 0)).toLinearMap w = 0
    rw [hnext]
    exact hw_cocycle
  obtain ⟨a, ha⟩ := hbij.2 (S₂.moduleCatLeftHomologyData.π ⟨w, hw_mem_ker⟩)
  obtain ⟨c_ker, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have ha' := (hmap_π c_ker).symm.trans ha
  have hdiff : _ - ⟨w, hw_mem_ker⟩ ∈
      LinearMap.range S₂.moduleCatToCycles :=
    (Submodule.Quotient.eq _).mp ha'
  rcases hdiff with ⟨u, hu⟩
  let p : ℤ := (ComplexShape.up ℤ).prev 0
  have hu_eq : (Z.obj.as.d p 0).toLinearMap u =
      (t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap c_ker.1) - w :=
    congr_arg Subtype.val hu
  -- Apply (Z.obj.as.X 0).act k to both sides!
  have hact_c : (Z.obj.as.X 0).act k ((t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap c_ker.1)) = 0 := by
    have hc : (t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap ((S0Ch.X 0).act k c_ker.1)) =
        (Z.obj.as.X 0).act k ((t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap c_ker.1)) :=
      LinearMap.ext_iff.mp (((sCh k ≫ t₁_ch).f 0).comm k) c_ker.1
    rw [← hc]
    have h0 : (S0Ch.X 0).act k c_ker.1 = 0 := rfl
    rw [h0, map_zero, map_zero]
  have hact_k : (Z.obj.as.X 0).act k ((t₁_ch.f 0).toLinearMap e1_k) =
      (t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap oneS) := by
    have hc := LinearMap.ext_iff.mp ((t₁_ch.f 0).comm k) e1_k
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, sCh_f_0]
    congr 1
    ext j
    fin_cases j <;> (simp [YCh, EObj, eActLM, ιE, e1_k, oneS]; rfl)
  by_contra hne
  have hact_l0 : (Z.obj.as.X 0).act k ((t₂_ch.f 0).toLinearMap e1_l) = 0 := by
    have hc := LinearMap.ext_iff.mp ((t₂_ch.f 0).comm k) e1_l
    simp only [LinearMap.comp_apply] at hc
    rw [← hc]
    have h0 : ((YCh l).X 0).act k e1_l = 0 := by
      ext j; simp [YCh, EObj, hne]; rfl
    rw [h0, map_zero]
  have hact_w : (Z.obj.as.X 0).act k w =
      (t₁_ch.f 0).toLinearMap (((sCh k).f 0).toLinearMap oneS) := by
    dsimp [w]
    rw [map_sub, map_sub, hact_k, hact_l0, hv_act, sub_zero, sub_zero]
  have hcobound : (Φ.f 0) oneS = (Z.obj.as.d p 0).toLinearMap (-((Z.obj.as.X p).act k u)) := by
    have hcomm_d : (Z.obj.as.d p 0).toLinearMap ((Z.obj.as.X p).act k u) =
        (Z.obj.as.X 0).act k ((Z.obj.as.d p 0).toLinearMap u) :=
      LinearMap.ext_iff.mp ((Z.obj.as.d p 0).comm k) u
    have h1 := congr_arg ((Z.obj.as.X 0).act k) hu_eq
    rw [map_sub, hact_c, zero_sub, hact_w, ← hcomm_d] at h1
    rw [map_neg, h1, neg_neg]
    rfl
  -- Now Φ.f 0 oneS is a coboundary, contradicting injectivity of H^0(Φ)!
  let x1 : LinearMap.ker S₁.g.hom := ⟨oneS, rfl⟩
  have hzero : (e₁.inv ≫ ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map Φ) ≫ e₂.hom)
      (S₁.moduleCatLeftHomologyData.π x1) =
      (e₁.inv ≫ ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map Φ) ≫ e₂.hom)
      (S₁.moduleCatLeftHomologyData.π 0) := by
    refine (hmap_π x1).trans (Eq.trans ?_ (hmap_π 0).symm)
    refine (Submodule.Quotient.eq _).mpr ?_
    refine ⟨-((Z.obj.as.X p).act k u), ?_⟩
    apply Subtype.ext
    change (Z.obj.as.d p 0).toLinearMap (-((Z.obj.as.X p).act k u)) =
      (Φ.f 0) oneS - (Φ.f 0) 0
    rw [map_zero, sub_zero]
    exact hcobound.symm
  have hx1_eq : S₁.moduleCatLeftHomologyData.π x1 = S₁.moduleCatLeftHomologyData.π 0 :=
    hbij.1 hzero
  have hx1_mem : x1 - 0 ∈ LinearMap.range S₁.moduleCatToCycles :=
    (Submodule.Quotient.eq _).mp hx1_eq
  rcases hx1_mem with ⟨u0, hu0⟩
  have hS₁_f : S₁.f = 0 := rfl
  have hu0_val : (S₁.moduleCatToCycles u0).1 = 0 := by
    change (S₁.f) u0 = 0
    rw [hS₁_f]; rfl
  have h0 := congr_fun (congr_arg Subtype.val hu0) ⟨0, by decide⟩
  rw [hu0_val] at h0
  change (0 : Fin (S0Ch.X 0).dim → ZMod 2) ⟨0, by decide⟩ =
    ((x1 - 0 : LinearMap.ker S₁.g.hom).1) ⟨0, by decide⟩ at h0
  simp [x1, oneS] at h0

end OMA.P_mo_248753

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248753.main) := by
  intro h
  obtain ⟨r, ⟨e⟩⟩ := h OMA.P_mo_248753.D OMA.P_mo_248753.P
  let A := OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1
  let B := OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S0
  let X : OMA.P_mo_248753.D := (e.inverse.obj A).as
  let Y : OMA.P_mo_248753.D := (e.inverse.obj B).as
  have hfin_q : Finite (e.inverse.obj A ⟶ e.inverse.obj B) :=
    Finite.of_surjective ((CategoryTheory.Quotient.functor r).map (X := X) (Y := Y))
      (fun f => (CategoryTheory.Quotient.functor r).map_surjective f)
  have hfin_loc : Finite (A ⟶ B) :=
    Finite.of_injective (e.inverse.map (X := A) (Y := B)) e.inverse.map_injective
  have hfin_nat : Finite ℕ :=
    Finite.of_injective OMA.P_mo_248753.locMor OMA.P_mo_248753.locMor_injective
  exact not_finite ℕ
