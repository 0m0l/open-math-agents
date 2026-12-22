import OMAStatements.S_mo_498243
/- References:
David Corwin, MathOverflow question 498243 (2025), https://mathoverflow.net/questions/498243
Pierre Deligne, Catégories tannakiennes (1990), Theorem 1.12 and §6, https://www.math.columbia.edu/~dejong/tannakian/Deligne-Categories-tannakiennes.pdf
Annette Huber and Martin Kalck, Dimension formulas for period spaces via motives and species (2024), Theorem 4.2, https://arxiv.org/abs/2405.21053 (related abelian construction)
-/
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.MO498243

open CategoryTheory.Abelian

universe u v w

variable {D : Type u} [Category.{v} D] [Abelian D]

section Derived

variable [HasDerivedCategory.{w} D]

lemma derived_epi_effacement {X : D} {L : CochainComplex D ℤ}
    (φ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor D 0).obj X) ⟶
      DerivedCategory.Q.obj L) (hL : IsZero (L.X 0)) :
    ∃ (E : D) (p : E ⟶ X), Epi p ∧
      DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map p) ≫ φ = 0 := by
  obtain ⟨K, _, π, hπ, g, hg⟩ := DerivedCategory.right_fac_of_isStrictlyLE φ 0
  let E := K.cycles 0
  change K ⟶ (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj X at π
  have hq : QuasiIso π := (DerivedCategory.isIso_Q_map_iff_quasiIso D π).mp hπ
  let p := K.iCycles 0 ≫ π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom
  have hp : p = K.homologyπ 0 ≫ HomologicalComplex.homologyMap π 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).hom := by
    dsimp only [p]
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    conv_lhs => rw [← Category.assoc, ← HomologicalComplex.cyclesMap_i, Category.assoc]
    congr 1
  haveI hpEpi : Epi p := by rw [hp]; infer_instance
  let s : (CochainComplex.singleFunctor D 0).obj E ⟶ K :=
    HomologicalComplex.mkHomFromSingle (K.iCycles 0)
      (fun j hj => by subst j; have := K.iCycles_d 0 1; simpa using this)
  have hs : s ≫ π = (CochainComplex.singleFunctor D 0).map p := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f]
    change _ = ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map p).f 0
    rw [HomologicalComplex.single_map_f_self]
    dsimp only [p, E]
    with_unfolding_all simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact Category.assoc _ _ _
  have hs' : s ≫ g = 0 :=
    HomologicalComplex.from_single_hom_ext (hL.eq_of_tgt _ _)
  refine ⟨E, p, inferInstance, ?_⟩
  rw [← hs]
  change DerivedCategory.Q.map (s ≫ π) ≫ φ = 0
  let Q := DerivedCategory.Q (C := D)
  change Q.map (s ≫ π) ≫ φ = 0
  have hh : Q.map π ≫ φ = Q.map g := by
    have hg' : φ = inv (Q.map π) ≫ Q.map g := hg
    rw [hg', IsIso.hom_inv_id_assoc]
  calc
    _ = Q.map s ≫ (Q.map π ≫ φ) :=
      (congrArg (· ≫ φ) (Q.map_comp s π)).trans (Category.assoc _ _ _)
    _ = Q.map (s ≫ g) := (congrArg (Q.map s ≫ ·) hh).trans (Q.map_comp s g).symm
    _ = 0 := by rw [hs', Q.map_zero]


lemma ext_epi_effacement [HasExt D] {X Y : D} {n : ℕ} (hn : 0 < n)
    (e : Ext X Y n) : ∃ (E : D) (p : E ⟶ X), Epi p ∧
      (Ext.mk₀ p).comp e (Nat.zero_add n) = 0 := by
  let Y₀ := (CochainComplex.singleFunctor D 0).obj Y
  let i := Functor.commShiftIso (DerivedCategory.Q (C := D)) (n : ℤ)
  let ψ : (shiftFunctor (DerivedCategory D) (n : ℤ)).obj
      ((DerivedCategory.singleFunctor D 0).obj Y) ⟶
      DerivedCategory.Q.obj ((CochainComplex.shiftFunctor D (n : ℤ)).obj Y₀) := i.inv.app Y₀
  have hmono : Mono ψ := by
    change Mono (i.app Y₀).inv
    infer_instance
  let φ := e.hom ≫ ψ
  have hzero : IsZero (((CochainComplex.shiftFunctor D (n : ℤ)).obj Y₀).X 0) := by
    rw [CochainComplex.shiftFunctor_obj_X, zero_add]
    exact HomologicalComplex.isZero_single_obj_X _ 0 Y _ (by omega)
  obtain ⟨E, p, hp, he⟩ := derived_epi_effacement φ hzero
  refine ⟨E, p, hp, ?_⟩
  apply Ext.homEquiv.injective
  change ((Ext.mk₀ p).comp e _).hom = (0 : Ext E Y n).hom
  rw [← Ext.singleFunctor_map_comp_hom, Ext.zero_hom]
  apply (cancel_mono ψ).mp
  rw [Category.assoc, zero_comp]
  exact he


lemma ext_factor_succ [HasExt D] {X Y : D} (n : ℕ) (e : Ext X Y (n + 1)) :
    ∃ (E : D) (p : E ⟶ X)
      (h : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact)
      (δ : Ext (kernel p) Y n), h.extClass.comp δ (Nat.add_comm 1 n) = e := by
  obtain ⟨E, p, hp, hp₀⟩ := ext_epi_effacement (Nat.succ_pos _) e
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have h : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (kernelIsKernel p)) inferInstance hp
  obtain ⟨δ, hδ⟩ := Ext.contravariant_sequence_exact₃ h Y e hp₀ (Nat.add_comm 1 n)
  exact ⟨E, p, h, δ, hδ⟩

end Derived

lemma hereditary_of_splice
    (h : ∀ {X E W : D} (p : E ⟶ X) (q : W ⟶ kernel p)
      (hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact)
      (hT : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact),
        ∃ (S : ShortComplex D) (hU : S.ShortExact)
          (f : S ⟶ ShortComplex.mk (kernel.ι p) p (kernel.condition p))
          (i : S.X₁ ≅ W) (j : S.X₃ ≅ X),
          f.τ₁ = i.hom ≫ q ∧ f.τ₃ = j.hom) :
    OMA.S_mo_498243.IsHereditary D := by
  letI := HasDerivedCategory.standard D
  letI := HasExt.standard D
  have htwo {X Y : D} (e : Ext X Y 2) : e = 0 := by
    obtain ⟨E, p, hS, δ, rfl⟩ := ext_factor_succ 1 e
    obtain ⟨W, q, hT, ε, rfl⟩ := ext_factor_succ 0 δ
    obtain ⟨U, hU, f, i, j, hi, hj⟩ := h p q hS hT
    have eq : hU.extClass.comp (Ext.mk₀ (i.hom ≫ q)) (Nat.add_zero 1) =
        (Ext.mk₀ j.hom).comp hS.extClass (Nat.zero_add 1) := by
      simpa only [hi, hj] using hU.extClass_naturality hS f
    have he : ((Ext.mk₀ j.hom).comp hS.extClass (Nat.zero_add 1)).comp hT.extClass rfl = 0 := by
      rw [← eq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero, Ext.comp_zero]
    have hz : hS.extClass.comp hT.extClass rfl = 0 := by
      have he' := congrArg (fun e => (Ext.mk₀ j.inv).comp e (Nat.zero_add 2)) he
      rw [Ext.comp_assoc (Ext.mk₀ j.hom) hS.extClass hT.extClass
          (Nat.zero_add 1) rfl rfl,
        ← Ext.comp_assoc (Ext.mk₀ j.inv) (Ext.mk₀ j.hom)
          (hS.extClass.comp hT.extClass rfl) rfl rfl rfl,
        Ext.mk₀_comp_mk₀, j.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] at he'
      exact he'
    rw [← Ext.comp_assoc hS.extClass hT.extClass ε rfl rfl rfl, hz, Ext.zero_comp]
  have hnzero (n : ℕ) (hn : 2 ≤ n) {X Y : D} (e : Ext X Y n) : e = 0 := by
    induction n generalizing X Y with
    | zero => omega
    | succ n ih =>
      by_cases h₂ : n = 1
      · subst n
        exact htwo e
      · obtain ⟨E, p, hS, δ, rfl⟩ := ext_factor_succ n e
        rw [ih (by omega) δ, Ext.comp_zero]
  intro X
  apply HasProjectiveDimensionLT.mk
  intro n hn Y e
  exact hnzero n hn e


end OMA.MO498243


open CategoryTheory CategoryTheory.Limits

namespace OMA.MO498243

universe u v u' v' w

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

structure Gluing (k : Type w) (L R : A ⥤ B) where
  obj : A
  comparison : L.obj obj ≅ R.obj obj

namespace Gluing

variable {L R : A ⥤ B}

section Category

variable {k : Type w} [Field k] [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
variable [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]

def homSubmodule (X Y : Gluing k L R) : Submodule k (X.obj ⟶ Y.obj) where
  carrier := { f | L.map f ≫ Y.comparison.hom = X.comparison.hom ≫ R.map f }
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change L.map (f + g) ≫ Y.comparison.hom = X.comparison.hom ≫ R.map (f + g)
    simpa only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] using
      congrArg₂ (· + ·) hf hg
  smul_mem' := by
    intro a f hf
    change L.map (a • f) ≫ Y.comparison.hom = X.comparison.hom ≫ R.map (a • f)
    simpa only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul] using congrArg (a • ·) hf

instance category : Category.{v} (Gluing k L R) where
  Hom X Y := ↥(homSubmodule X Y)
  id X := ⟨𝟙 _, by change L.map (𝟙 _) ≫ _ = _ ≫ R.map (𝟙 _); simp⟩
  comp {X Y Z} f g := ⟨f.val ≫ g.val, by
    change L.map (f.val ≫ g.val) ≫ Z.comparison.hom =
      X.comparison.hom ≫ R.map (f.val ≫ g.val)
    have hf : L.map f.val ≫ Y.comparison.hom = X.comparison.hom ≫ R.map f.val := f.property
    have hg : L.map g.val ≫ Z.comparison.hom = Y.comparison.hom ≫ R.map g.val := g.property
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc,
      hf, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

abbrev forget : Gluing k L R ⥤ A where
  obj X := X.obj
  map f := f.val

instance forget_faithful : (forget (k := k) (L := L) (R := R)).Faithful where
  map_injective := Subtype.ext

instance preadditive : Preadditive (Gluing k L R) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ↥(homSubmodule _ _))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance linear : Linear k (Gluing k L R) where
  homModule _ _ := inferInstanceAs (Module k ↥(homSubmodule _ _))
  smul_comp X Y Z a f g := Subtype.ext (Linear.smul_comp X.obj Y.obj Z.obj a f.val g.val)
  comp_smul X Y Z f a g := Subtype.ext (Linear.comp_smul X.obj Y.obj Z.obj f.val a g.val)

@[simp] lemma forget_obj (X : Gluing k L R) : (forget (k := k)).obj X = X.obj := rfl

@[simp] lemma forget_map {X Y : Gluing k L R} (f : X ⟶ Y) : (forget (k := k)).map f = f.val := rfl

instance forget_additive : (forget (k := k) (L := L) (R := R)).Additive where
  map_add := by intros; rfl

instance forget_linear : (forget (k := k) (L := L) (R := R)).Linear k where
  map_smul := by intros; rfl

lemma naturality {X Y : Gluing k L R} (f : X ⟶ Y) :
    L.map f.val ≫ Y.comparison.hom = X.comparison.hom ≫ R.map f.val := f.property

def isoOfIso {X Y : Gluing k L R} (e : X.obj ≅ Y.obj)
    (h : L.map e.hom ≫ Y.comparison.hom = X.comparison.hom ≫ R.map e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    change L.map e.inv ≫ X.comparison.hom = Y.comparison.hom ≫ R.map e.inv
    calc
      L.map e.inv ≫ X.comparison.hom =
          L.map e.inv ≫ X.comparison.hom ≫ R.map e.hom ≫ R.map e.inv := by
        simp [← Functor.map_comp]
      _ = Y.comparison.hom ≫ R.map e.inv := by
        rw [← Category.assoc X.comparison.hom, ← h]
        simp [← Category.assoc, ← Functor.map_comp]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance forget_reflectsIsomorphisms : (forget (k := k) (L := L) (R := R)).ReflectsIsomorphisms where
  reflects f hf := by
    haveI : IsIso f.val := hf
    exact (isoOfIso (asIso f.val) (naturality f)).isIso_hom



section UpperTriangular

variable [HasBinaryBiproducts A]

lemma biprod_map_hom_ext (F : A ⥤ B) [F.Additive] {X Y : A} {Z : B}
    {f g : F.obj (X ⊞ Y) ⟶ Z}
    (h₁ : F.map biprod.inl ≫ f = F.map biprod.inl ≫ g)
    (h₂ : F.map biprod.inr ≫ f = F.map biprod.inr ≫ g) : f = g := by
  have h := congrArg (fun (p : (X ⊞ Y) ⟶ (X ⊞ Y)) => F.map p) (biprod.total (X := X) (Y := Y))
  simp only [Functor.map_add, Functor.map_comp] at h
  rw [F.map_id] at h
  calc
    f = 𝟙 _ ≫ f := by simp
    _ = 𝟙 _ ≫ g := by rw [← h]; simp only [Preadditive.add_comp, Category.assoc, h₁, h₂]
    _ = g := by simp

variable (X Y : Gluing k L R) (b : L.obj Y.obj ⟶ R.obj X.obj)

noncomputable def triangularHom : L.obj (X.obj ⊞ Y.obj) ⟶ R.obj (X.obj ⊞ Y.obj) :=
  L.map biprod.fst ≫ X.comparison.hom ≫ R.map biprod.inl +
    L.map biprod.snd ≫ b ≫ R.map biprod.inl +
    L.map biprod.snd ≫ Y.comparison.hom ≫ R.map biprod.inr

lemma triangularHom_inl :
    L.map biprod.inl ≫ triangularHom X Y b = X.comparison.hom ≫ R.map biprod.inl := by
  simp only [triangularHom, Preadditive.comp_add, ← L.map_comp_assoc,
    biprod.inl_fst, biprod.inl_snd, Functor.map_id, Functor.map_zero, Category.id_comp,
    zero_comp, add_zero]
  rw [L.map_id, Category.id_comp]

lemma triangularHom_inr :
    L.map biprod.inr ≫ triangularHom X Y b =
      b ≫ R.map biprod.inl + Y.comparison.hom ≫ R.map biprod.inr := by
  simp only [triangularHom, Preadditive.comp_add, ← L.map_comp_assoc,
    biprod.inr_snd, biprod.inr_fst, Functor.map_id, Functor.map_zero, Category.id_comp,
    zero_comp, zero_add]
  simp only [L.map_id, Category.id_comp]

noncomputable def triangularInv : R.obj (X.obj ⊞ Y.obj) ⟶ L.obj (X.obj ⊞ Y.obj) :=
  R.map biprod.fst ≫ X.comparison.inv ≫ L.map biprod.inl +
    R.map biprod.snd ≫ (-(Y.comparison.inv ≫ b ≫ X.comparison.inv)) ≫ L.map biprod.inl +
    R.map biprod.snd ≫ Y.comparison.inv ≫ L.map biprod.inr

lemma triangularInv_inl :
    R.map biprod.inl ≫ triangularInv X Y b = X.comparison.inv ≫ L.map biprod.inl := by
  simp only [triangularInv, Preadditive.comp_add, ← R.map_comp_assoc,
    biprod.inl_fst, biprod.inl_snd, Functor.map_id, Functor.map_zero, Category.id_comp,
    zero_comp, add_zero]
  rw [R.map_id, Category.id_comp]

lemma triangularInv_inr :
    R.map biprod.inr ≫ triangularInv X Y b =
      -(Y.comparison.inv ≫ b ≫ X.comparison.inv ≫ L.map biprod.inl) +
        Y.comparison.inv ≫ L.map biprod.inr := by
  simp only [triangularInv, Preadditive.comp_add, ← R.map_comp_assoc,
    biprod.inr_snd, biprod.inr_fst, Functor.map_id, Functor.map_zero, Category.id_comp,
    zero_comp, zero_add, Preadditive.neg_comp, Category.assoc]
  simp only [R.map_id, Category.id_comp]

noncomputable def triangularIso : L.obj (X.obj ⊞ Y.obj) ≅ R.obj (X.obj ⊞ Y.obj) where
  hom := triangularHom X Y b
  inv := triangularInv X Y b
  hom_inv_id := by
    apply biprod_map_hom_ext L
    · rw [← Category.assoc, triangularHom_inl, Category.assoc, triangularInv_inl]
      simp
    · rw [← Category.assoc, triangularHom_inr, Preadditive.add_comp]
      simp only [Category.assoc, triangularInv_inl, triangularInv_inr,
        Preadditive.comp_add, Preadditive.comp_neg, Iso.hom_inv_id_assoc, add_neg_cancel_left,
        Category.comp_id]
  inv_hom_id := by
    apply biprod_map_hom_ext R
    · rw [← Category.assoc, triangularInv_inl, Category.assoc, triangularHom_inl]
      simp
    · rw [← Category.assoc, triangularInv_inr, Preadditive.add_comp, Preadditive.neg_comp]
      simp only [Category.assoc, triangularHom_inl, triangularHom_inr, Iso.inv_hom_id_assoc,
        Preadditive.comp_add, neg_add_cancel_left, Category.comp_id]

noncomputable def triangular : Gluing k L R := ⟨X.obj ⊞ Y.obj, triangularIso X Y b⟩

noncomputable def triangular_inl : X ⟶ triangular X Y b :=
  ⟨biprod.inl, triangularHom_inl X Y b⟩

noncomputable def triangular_snd : triangular X Y b ⟶ Y :=
  ⟨biprod.snd, by
    change L.map biprod.snd ≫ Y.comparison.hom = triangularHom X Y b ≫ R.map biprod.snd
    simp only [triangularHom, Preadditive.add_comp, Category.assoc, ← R.map_comp,
      biprod.inl_snd, biprod.inr_snd, Functor.map_zero, Functor.map_id, comp_zero,
      zero_add, Category.comp_id]
    rw [R.map_id, Category.comp_id]⟩

end UpperTriangular

section Limits

universe j₁ j₂

abbrev forgetBase : Gluing k L R ⥤ A := forget

variable {J : Type j₁} [Category.{j₂} J] (P : J ⥤ Gluing k L R)

def diagramIso : (P ⋙ forgetBase) ⋙ L ≅ (P ⋙ forgetBase) ⋙ R :=
  NatIso.ofComponents (fun j => (P.obj j).comparison) (fun f => naturality (P.map f))

variable [HasLimit (P ⋙ forgetBase)] [PreservesLimit (P ⋙ forgetBase) L]
  [PreservesLimit (P ⋙ forgetBase) R]

noncomputable def limitComparison :
    L.obj (limit (P ⋙ forgetBase)) ≅ R.obj (limit (P ⋙ forgetBase)) :=
  preservesLimitIso L (P ⋙ forgetBase) ≪≫ HasLimit.isoOfNatIso (diagramIso P) ≪≫
    (preservesLimitIso R (P ⋙ forgetBase)).symm

lemma limitComparison_naturality (j : J) :
    (limitComparison P).hom ≫ R.map (limit.π (P ⋙ forgetBase) j) =
      L.map (limit.π (P ⋙ forgetBase) j) ≫ (P.obj j).comparison.hom := by
  simp only [limitComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    preservesLimitIso_inv_π, HasLimit.isoOfNatIso_hom_π, preservesLimitIso_hom_π_assoc]
  rfl

noncomputable def gluingLimitCone : Cone P where
  pt := ⟨limit (P ⋙ forgetBase), limitComparison P⟩
  π :=
    { app j := ⟨limit.π (P ⋙ forgetBase) j, (limitComparison_naturality P j).symm⟩
      naturality j j' f := Subtype.ext (by
        change 𝟙 _ ≫ limit.π (P ⋙ forgetBase) j' =
          limit.π (P ⋙ forgetBase) j ≫ (P ⋙ forgetBase).map f
        rw [Category.id_comp]
        exact (limit.w (P ⋙ forgetBase) f).symm) }

noncomputable def gluingLimit : IsLimit (gluingLimitCone P) where
  lift s := ⟨limit.lift (P ⋙ forgetBase) (forgetBase.mapCone s), by
    let p := limit.lift (P ⋙ forgetBase) (forgetBase.mapCone s)
    change L.map p ≫ (limitComparison P).hom = s.pt.comparison.hom ≫ R.map p
    apply (isLimitOfPreserves R (limit.isLimit (P ⋙ forgetBase))).hom_ext
    intro j
    change (L.map p ≫ (limitComparison P).hom) ≫ R.map (limit.π (P ⋙ forgetBase) j) =
      (s.pt.comparison.hom ≫ R.map p) ≫ R.map (limit.π (P ⋙ forgetBase) j)
    simp only [Category.assoc, limitComparison_naturality]
    rw [← L.map_comp_assoc, ← R.map_comp]
    dsimp only [p]
    rw [limit.lift_π]
    exact naturality (s.π.app j)⟩
  fac s j := Subtype.ext (limit.lift_π (forgetBase.mapCone s) j)
  uniq s m hm := by
    apply Subtype.ext
    apply limit.hom_ext
    intro j
    rw [limit.lift_π]
    exact congrArg Subtype.val (hm j)

instance : HasLimit P := ⟨⟨gluingLimitCone P, gluingLimit P⟩⟩

instance : PreservesLimit P (forgetBase (k := k) (L := L) (R := R)) := by
  apply preservesLimit_of_preserves_limit_cone (gluingLimit P)
  exact limit.isLimit (P ⋙ forgetBase)

end Limits


section Colimits

universe j₁ j₂

variable {J : Type j₁} [Category.{j₂} J] (P : J ⥤ Gluing k L R)
variable [HasColimit (P ⋙ forgetBase)] [PreservesColimit (P ⋙ forgetBase) L]
  [PreservesColimit (P ⋙ forgetBase) R]

noncomputable def colimitComparison :
    L.obj (colimit (P ⋙ forgetBase)) ≅ R.obj (colimit (P ⋙ forgetBase)) :=
  preservesColimitIso L (P ⋙ forgetBase) ≪≫ HasColimit.isoOfNatIso (diagramIso P) ≪≫
    (preservesColimitIso R (P ⋙ forgetBase)).symm

lemma colimitComparison_naturality (j : J) :
    L.map (colimit.ι (P ⋙ forgetBase) j) ≫ (colimitComparison P).hom =
      (P.obj j).comparison.hom ≫ R.map (colimit.ι (P ⋙ forgetBase) j) := by
  simp only [colimitComparison, Iso.trans_hom, Iso.symm_hom,
    ι_preservesColimitIso_hom_assoc, HasColimit.isoOfNatIso_ι_hom_assoc,
    ι_preservesColimitIso_inv]
  rfl

noncomputable def gluingColimitCocone : Cocone P where
  pt := ⟨colimit (P ⋙ forgetBase), colimitComparison P⟩
  ι :=
    { app j := ⟨colimit.ι (P ⋙ forgetBase) j, colimitComparison_naturality P j⟩
      naturality j j' f := Subtype.ext (by
        change (P ⋙ forgetBase).map f ≫ colimit.ι (P ⋙ forgetBase) j' =
          colimit.ι (P ⋙ forgetBase) j ≫ 𝟙 _
        rw [Category.comp_id]
        exact colimit.w (P ⋙ forgetBase) f) }

noncomputable def gluingColimit : IsColimit (gluingColimitCocone P) where
  desc s := ⟨colimit.desc (P ⋙ forgetBase) (forgetBase.mapCocone s), by
    let p := colimit.desc (P ⋙ forgetBase) (forgetBase.mapCocone s)
    change L.map p ≫ s.pt.comparison.hom = (colimitComparison P).hom ≫ R.map p
    apply (isColimitOfPreserves L (colimit.isColimit (P ⋙ forgetBase))).hom_ext
    intro j
    change L.map (colimit.ι (P ⋙ forgetBase) j) ≫ L.map p ≫ s.pt.comparison.hom =
      L.map (colimit.ι (P ⋙ forgetBase) j) ≫ (colimitComparison P).hom ≫ R.map p
    rw [← L.map_comp_assoc, ← Category.assoc _ (colimitComparison P).hom,
      colimitComparison_naturality, Category.assoc, ← R.map_comp]
    dsimp only [p]
    rw [colimit.ι_desc]
    exact naturality (s.ι.app j)⟩
  fac s j := Subtype.ext (colimit.ι_desc (forgetBase.mapCocone s) j)
  uniq s m hm := by
    apply Subtype.ext
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    exact congrArg Subtype.val (hm j)

instance : HasColimit P := ⟨⟨gluingColimitCocone P, gluingColimit P⟩⟩

instance : PreservesColimit P (forgetBase (k := k) (L := L) (R := R)) := by
  apply preservesColimit_of_preserves_colimit_cocone (gluingColimit P)
  exact colimit.isColimit (P ⋙ forgetBase)

end Colimits

section Abelian

variable [HasFiniteLimits A] [HasFiniteColimits A]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

instance : HasFiniteLimits (Gluing k L R) where
  out J _ _ := ⟨fun _ => inferInstance⟩

instance : HasFiniteColimits (Gluing k L R) where
  out J _ _ := ⟨fun _ => inferInstance⟩

instance : PreservesFiniteLimits (forgetBase (k := k) (L := L) (R := R)) where
  preservesFiniteLimits := by
    intro J _ _
    constructor
    intro P
    infer_instance

instance : PreservesFiniteColimits (forgetBase (k := k) (L := L) (R := R)) where
  preservesFiniteColimits := by
    intro J _ _
    constructor
    intro P
    infer_instance

end Abelian

end Category

section AbelianCategory

variable {k : Type w} [Field k] [Abelian A] [Preadditive B] [Linear k A] [Linear k B]
  [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

noncomputable instance abelian : Abelian (Gluing k L R) := by
  haveI {X Y : Gluing k L R} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    let U : Gluing k L R ⥤ A := forget
    have he := Abelian.PreservesCoimage.hom_coimageImageComparison U f
    have hi : IsIso (U.map (Abelian.coimageImageComparison f) ≫
        (Abelian.PreservesImage.iso U f).hom) := by
      rw [← he]
      infer_instance
    haveI : IsIso (U.map (Abelian.coimageImageComparison f)) :=
      IsIso.of_isIso_comp_right _ (Abelian.PreservesImage.iso U f).hom
    exact isIso_of_reflects_iso _ U
  exact Abelian.ofCoimageImageComparisonIsIso


lemma gluing_blend
    (split : ∀ {X Y : A} (e : X ⟶ Y) [Epi e], IsSplitEpi e)
    {X E W : Gluing k L R} (p : E ⟶ X) (q : W ⟶ kernel p)
    (hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact)
    (hT : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact) :
    ∃ (U : ShortComplex (Gluing k L R)) (_ : U.ShortExact)
      (f : U ⟶ ShortComplex.mk (kernel.ι p) p (kernel.condition p))
      (i : U.X₁ ≅ W) (j : U.X₃ ≅ X), f.τ₁ = i.hom ≫ q ∧ f.τ₃ = j.hom := by
  classical
  let F : Gluing k L R ⥤ A := forget
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  let T := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hSA : (S.map F).ShortExact := hS.map_of_exact F
  have hTA : (T.map F).ShortExact := hT.map_of_exact F
  have hq : Epi q.val := hTA.epi_g
  have hp : Epi p.val := hSA.epi_g
  letI hp' : IsSplitEpi (F.map p) := split (F.map p)
  letI hq' : IsSplitEpi (F.map q) := split (F.map q)
  let σ : X.obj ⟶ E.obj := section_ (F.map p)
  let σq : (kernel p).obj ⟶ W.obj := section_ (F.map q)
  have hσq : σq ≫ q.val = 𝟙 _ := IsSplitEpi.id (F.map q)
  let sp : (S.map F).Splitting := ShortComplex.Splitting.ofExactOfSection _ hSA.exact
    σ (IsSplitEpi.id (F.map p)) hSA.mono_f
  let r : E.obj ⟶ (kernel p).obj := sp.r
  have hσ : σ ≫ p.val = 𝟙 _ := IsSplitEpi.id (F.map p)
  let c : L.obj X.obj ⟶ R.obj (kernel p).obj := L.map σ ≫ E.comparison.hom ≫ R.map r
  let b : L.obj X.obj ⟶ R.obj W.obj := c ≫ R.map σq
  let Y := triangular W X b
  let V := ShortComplex.mk (triangular_inl W X b) (triangular_snd W X b)
    (Subtype.ext (biprod.inl_snd : (biprod.inl : W.obj ⟶ _) ≫
      (biprod.snd : _ ⟶ X.obj) = 0))
  have hVA : (V.map F).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct W.obj X.obj).shortExact
  have hV : V.ShortExact := ShortComplex.ShortExact.mk'
    ((V.exact_map_iff_of_faithful F).mp hVA.exact)
    (F.mono_of_mono_map hVA.mono_f) (F.epi_of_epi_map hVA.epi_g)
  let g₀ : W.obj ⊞ X.obj ⟶ E.obj := biprod.desc (q.val ≫ (kernel.ι p).val) σ
  have hb : b ≫ R.map q.val = c := by
    change (c ≫ R.map σq) ≫ R.map q.val = c
    rw [Category.assoc, ← R.map_comp, hσq, R.map_id, Category.comp_id]
  have hp' : L.map σ ≫ E.comparison.hom ≫ R.map p.val = X.comparison.hom := by
    rw [← naturality p, ← L.map_comp_assoc]
    rw [hσ, L.map_id, Category.id_comp]
  have hcomp : L.map σ ≫ E.comparison.hom =
      c ≫ R.map (kernel.ι p).val + X.comparison.hom ≫ R.map σ := by
    have hs : r ≫ (kernel.ι p).val + p.val ≫ σ = 𝟙 _ := sp.id
    calc
      _ = L.map σ ≫ E.comparison.hom ≫ R.map (r ≫ (kernel.ι p).val + p.val ≫ σ) := by
        rw [hs, R.map_id, Category.comp_id]
      _ = _ := by
        simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add, Category.assoc]
        have he := congrArg (· ≫ R.map σ) hp'
        simp only [Category.assoc] at he
        rw [he]
        simp only [c, Category.assoc]
  let g : Y ⟶ E := ⟨g₀, by
    change L.map g₀ ≫ E.comparison.hom = triangularHom W X b ≫ R.map g₀
    apply biprod_map_hom_ext L
    · rw [← Category.assoc, ← L.map_comp,
        ← Category.assoc (L.map biprod.inl) (triangularHom W X b), triangularHom_inl,
        Category.assoc, ← R.map_comp]
      have hg : biprod.inl ≫ g₀ = q.val ≫ (kernel.ι p).val := biprod.inl_desc _ _
      rw [hg]
      exact naturality (q ≫ kernel.ι p)
    · rw [← Category.assoc, ← L.map_comp,
        ← Category.assoc (L.map biprod.inr) (triangularHom W X b), triangularHom_inr, Preadditive.add_comp]
      simp only [Category.assoc, ← R.map_comp]
      have hg₁ : biprod.inl ≫ g₀ = q.val ≫ (kernel.ι p).val := biprod.inl_desc _ _
      have hg₂ : biprod.inr ≫ g₀ = σ := biprod.inr_desc _ _
      rw [hg₁, hg₂, R.map_comp, ← Category.assoc b, hb]
      exact hcomp⟩
  have hg₁ : V.f ≫ g = q ≫ S.f := Subtype.ext (biprod.inl_desc _ _)
  have hg₂ : g ≫ S.g = V.g := Subtype.ext (by
    change g₀ ≫ p.val = biprod.snd
    apply biprod.hom_ext'
    · rw [← Category.assoc]
      dsimp only [g₀]
      rw [biprod.inl_desc, Category.assoc]
      have hs := congrArg Subtype.val (kernel.condition p)
      change (kernel.ι p).val ≫ p.val = 0 at hs
      rw [hs, comp_zero, biprod.inl_snd]
    · rw [← Category.assoc]
      dsimp only [g₀]
      rw [biprod.inr_desc, biprod.inr_snd]
      exact hσ)
  let f : V ⟶ S :=
    { τ₁ := q
      τ₂ := g
      τ₃ := 𝟙 X
      comm₁₂ := hg₁.symm
      comm₂₃ := hg₂.trans (Category.comp_id _).symm }
  exact ⟨V, hV, f, Iso.refl _, Iso.refl _, by simp [f], rfl⟩

end AbelianCategory

end Gluing

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace OMA.MO498243.Gluing

open MonoidalCategory

universe u v u' v' w
variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  {k : Type w} [Field k] [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
  {L R : A ⥤ B} [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]
  [MonoidalCategory A] [MonoidalCategory B]

section TensorCategory

variable [L.Monoidal] [R.Monoidal]

abbrev μL (X Y : A) := Functor.Monoidal.μIso L X Y
abbrev μR (X Y : A) := Functor.Monoidal.μIso R X Y

noncomputable def tensorComparison (X Y : Gluing k L R) :
    L.obj (X.obj ⊗ Y.obj) ≅ R.obj (X.obj ⊗ Y.obj) :=
  (μL (L := L) X.obj Y.obj).symm ≪≫ (X.comparison ⊗ᵢ Y.comparison) ≪≫ μR (R := R) X.obj Y.obj

noncomputable abbrev tensorObj (X Y : Gluing k L R) : Gluing k L R :=
  ⟨X.obj ⊗ Y.obj, tensorComparison X Y⟩

noncomputable abbrev tensorUnit : Gluing k L R :=
  ⟨𝟙_ A, (Functor.Monoidal.εIso L).symm ≪≫ Functor.Monoidal.εIso R⟩

lemma μ_tensorComparison (X Y : Gluing k L R) :
    Functor.LaxMonoidal.μ L X.obj Y.obj ≫ (tensorComparison X Y).hom =
      (X.comparison.hom ⊗ₘ Y.comparison.hom) ≫ Functor.LaxMonoidal.μ R X.obj Y.obj := by
  change (μL (L := L) X.obj Y.obj).hom ≫ _ = _ ≫ (μR (R := R) X.obj Y.obj).hom
  simp [tensorComparison, Category.assoc]

lemma μ_tensorComparison_assoc (X Y : Gluing k L R) {Z : B}
    (f : R.obj (X.obj ⊗ Y.obj) ⟶ Z) :
    Functor.LaxMonoidal.μ L X.obj Y.obj ≫ (tensorComparison X Y).hom ≫ f =
      (X.comparison.hom ⊗ₘ Y.comparison.hom) ≫ Functor.LaxMonoidal.μ R X.obj Y.obj ≫ f := by
  rw [← Category.assoc, μ_tensorComparison, Category.assoc]

lemma ε_tensorUnit :
    Functor.LaxMonoidal.ε L ≫ (tensorUnit (k := k) (L := L) (R := R)).comparison.hom =
      Functor.LaxMonoidal.ε R := by
  change (Functor.Monoidal.εIso L).hom ≫ _ = (Functor.Monoidal.εIso R).hom
  simp [tensorUnit, Category.assoc]

lemma tensor_hom_comm {X X' Y Y' : Gluing k L R} (f : X ⟶ X') (g : Y ⟶ Y') :
    L.map (f.val ⊗ₘ g.val) ≫ (tensorComparison X' Y').hom =
      (tensorComparison X Y).hom ≫ R.map (f.val ⊗ₘ g.val) := by
  apply (cancel_epi (μL (L := L) X.obj Y.obj).hom).mp
  change Functor.LaxMonoidal.μ L X.obj Y.obj ≫ L.map (f.val ⊗ₘ g.val) ≫
      (tensorComparison X' Y').hom =
    Functor.LaxMonoidal.μ L X.obj Y.obj ≫ (tensorComparison X Y).hom ≫
      R.map (f.val ⊗ₘ g.val)
  rw [← Functor.LaxMonoidal.μ_natural_assoc L, μ_tensorComparison, μ_tensorComparison_assoc,
    ← Functor.LaxMonoidal.μ_natural R]
  simp only [tensorHom_comp_tensorHom_assoc, naturality]

lemma left_unitor_comm (X : Gluing k L R) :
    L.map (λ_ X.obj).hom ≫ X.comparison.hom =
      (tensorComparison (tensorUnit (k := k)) X).hom ≫ R.map (λ_ X.obj).hom := by
  let U : Gluing k L R := tensorUnit
  let e := (Functor.LaxMonoidal.ε L ▷ L.obj X.obj) ≫ Functor.LaxMonoidal.μ L U.obj X.obj
  have he : Epi e := by dsimp only [e, U, tensorUnit]; infer_instance
  apply (cancel_epi e).mp
  change _ = e ≫ (tensorComparison U X).hom ≫ R.map (λ_ X.obj).hom
  have hL := Functor.LaxMonoidal.left_unitality L X.obj
  have hR := Functor.LaxMonoidal.left_unitality R X.obj
  have hU : Functor.LaxMonoidal.ε L ≫ U.comparison.hom = Functor.LaxMonoidal.ε R :=
    ε_tensorUnit
  have hl : (Functor.LaxMonoidal.ε L ▷ L.obj X.obj) ≫
      Functor.LaxMonoidal.μ L U.obj X.obj ≫ L.map (λ_ X.obj).hom ≫ X.comparison.hom =
      (λ_ (L.obj X.obj)).hom ≫ X.comparison.hom :=
    (Functor.LaxMonoidal.left_unitality_assoc L X.obj X.comparison.hom).symm
  simp only [e, Category.assoc, μ_tensorComparison_assoc]
  rw [hl, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hU]
  rw [show Functor.LaxMonoidal.ε R ⊗ₘ X.comparison.hom =
      (𝟙 (𝟙_ B) ⊗ₘ X.comparison.hom) ≫ (Functor.LaxMonoidal.ε R ▷ _) from by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]]
  have hr : Functor.LaxMonoidal.ε R ▷ R.obj X.obj ≫
      Functor.LaxMonoidal.μ R U.obj X.obj ≫ R.map (λ_ X.obj).hom =
      (λ_ (R.obj X.obj)).hom := hR.symm
  simp only [Category.assoc, id_tensorHom]
  rw [hr]
  exact (leftUnitor_naturality X.comparison.hom).symm

lemma right_unitor_comm (X : Gluing k L R) :
    L.map (ρ_ X.obj).hom ≫ X.comparison.hom =
      (tensorComparison X (tensorUnit (k := k))).hom ≫ R.map (ρ_ X.obj).hom := by
  let U : Gluing k L R := tensorUnit
  let e := (L.obj X.obj ◁ Functor.LaxMonoidal.ε L) ≫ Functor.LaxMonoidal.μ L X.obj U.obj
  have he : Epi e := by dsimp only [e, U, tensorUnit]; infer_instance
  apply (cancel_epi e).mp
  change _ = e ≫ (tensorComparison X U).hom ≫ R.map (ρ_ X.obj).hom
  have hL := Functor.LaxMonoidal.right_unitality L X.obj
  have hR := Functor.LaxMonoidal.right_unitality R X.obj
  have hU : Functor.LaxMonoidal.ε L ≫ U.comparison.hom = Functor.LaxMonoidal.ε R :=
    ε_tensorUnit
  have hl : (L.obj X.obj ◁ Functor.LaxMonoidal.ε L) ≫
      Functor.LaxMonoidal.μ L X.obj U.obj ≫ L.map (ρ_ X.obj).hom ≫ X.comparison.hom =
      (ρ_ (L.obj X.obj)).hom ≫ X.comparison.hom :=
    (Functor.LaxMonoidal.right_unitality_assoc L X.obj X.comparison.hom).symm
  simp only [e, Category.assoc, μ_tensorComparison_assoc]
  rw [hl, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hU]
  rw [show X.comparison.hom ⊗ₘ Functor.LaxMonoidal.ε R =
      (X.comparison.hom ⊗ₘ 𝟙 (𝟙_ B)) ≫ (_ ◁ Functor.LaxMonoidal.ε R) from by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]]
  have hr : R.obj X.obj ◁ Functor.LaxMonoidal.ε R ≫
      Functor.LaxMonoidal.μ R X.obj U.obj ≫ R.map (ρ_ X.obj).hom =
      (ρ_ (R.obj X.obj)).hom := hR.symm
  simp only [Category.assoc, tensorHom_id]
  rw [hr]
  exact (rightUnitor_naturality X.comparison.hom).symm

lemma assoc_comm (X Y Z : Gluing k L R) :
    L.map (α_ X.obj Y.obj Z.obj).hom ≫ (tensorComparison X (tensorObj Y Z)).hom =
      (tensorComparison (tensorObj X Y) Z).hom ≫ R.map (α_ X.obj Y.obj Z.obj).hom := by
  let e := (Functor.LaxMonoidal.μ L X.obj Y.obj ▷ L.obj Z.obj) ≫
    Functor.LaxMonoidal.μ L (X.obj ⊗ Y.obj) Z.obj
  have he : Epi e := by dsimp only [e]; infer_instance
  apply (cancel_epi e).mp
  have hL := Functor.LaxMonoidal.associativity L X.obj Y.obj Z.obj
  have hR := Functor.LaxMonoidal.associativity R X.obj Y.obj Z.obj
  have hl : (Functor.LaxMonoidal.μ L X.obj Y.obj ▷ L.obj Z.obj) ≫
      Functor.LaxMonoidal.μ L (X.obj ⊗ Y.obj) Z.obj ≫
      L.map (α_ X.obj Y.obj Z.obj).hom ≫ (tensorComparison X (tensorObj Y Z)).hom =
      (α_ (L.obj X.obj) (L.obj Y.obj) (L.obj Z.obj)).hom ≫
        (L.obj X.obj ◁ Functor.LaxMonoidal.μ L Y.obj Z.obj) ≫
        Functor.LaxMonoidal.μ L X.obj (Y.obj ⊗ Z.obj) ≫ (tensorComparison X (tensorObj Y Z)).hom :=
    Functor.LaxMonoidal.associativity_assoc L X.obj Y.obj Z.obj _
  simp only [e, Category.assoc, μ_tensorComparison_assoc]
  rw [hl, μ_tensorComparison X (tensorObj Y Z), μ_tensorComparison_assoc (tensorObj X Y) Z]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  change (α_ (L.obj X.obj) (L.obj Y.obj) (L.obj Z.obj)).hom ≫
      (X.comparison.hom ⊗ₘ
        (Functor.LaxMonoidal.μ L Y.obj Z.obj ≫ (tensorComparison Y Z).hom)) ≫ _ =
    ((Functor.LaxMonoidal.μ L X.obj Y.obj ≫ (tensorComparison X Y).hom) ⊗ₘ
      Z.comparison.hom) ≫ _ ≫ _
  rw [μ_tensorComparison, μ_tensorComparison]
  have h₁ : X.comparison.hom ⊗ₘ ((Y.comparison.hom ⊗ₘ Z.comparison.hom) ≫
      Functor.LaxMonoidal.μ R Y.obj Z.obj) =
      (X.comparison.hom ⊗ₘ (Y.comparison.hom ⊗ₘ Z.comparison.hom)) ≫
        (R.obj X.obj ◁ Functor.LaxMonoidal.μ R Y.obj Z.obj) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : ((X.comparison.hom ⊗ₘ Y.comparison.hom) ≫
      Functor.LaxMonoidal.μ R X.obj Y.obj) ⊗ₘ Z.comparison.hom =
      ((X.comparison.hom ⊗ₘ Y.comparison.hom) ⊗ₘ Z.comparison.hom) ≫
        (Functor.LaxMonoidal.μ R X.obj Y.obj ▷ R.obj Z.obj) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂]
  simp only [Category.assoc, hR, associator_naturality_assoc]

noncomputable instance monoidalStruct : MonoidalCategoryStruct (Gluing k L R) where
  tensorObj := tensorObj
  tensorUnit := tensorUnit
  tensorHom f g := ⟨f.val ⊗ₘ g.val, tensor_hom_comm f g⟩
  whiskerLeft X {Y₁ Y₂} f := ⟨X.obj ◁ f.val, by
    change L.map (X.obj ◁ f.val) ≫ (tensorComparison X Y₂).hom =
      (tensorComparison X Y₁).hom ≫ R.map (X.obj ◁ f.val)
    simpa only [show ((𝟙 X : X ⟶ X).val) = 𝟙 X.obj from rfl, id_tensorHom] using tensor_hom_comm (𝟙 X) f⟩
  whiskerRight {Y₁ Y₂} f X := ⟨f.val ▷ X.obj, by
    change L.map (f.val ▷ X.obj) ≫ (tensorComparison Y₂ X).hom =
      (tensorComparison Y₁ X).hom ≫ R.map (f.val ▷ X.obj)
    simpa only [show ((𝟙 X : X ⟶ X).val) = 𝟙 X.obj from rfl, tensorHom_id] using tensor_hom_comm f (𝟙 X)⟩
  associator X Y Z := isoOfIso (α_ X.obj Y.obj Z.obj) (assoc_comm X Y Z)
  leftUnitor X := isoOfIso (λ_ X.obj) (left_unitor_comm X)
  rightUnitor X := isoOfIso (ρ_ X.obj) (right_unitor_comm X)

noncomputable def μInducing : Monoidal.InducingFunctorData (forget (k := k) (L := L) (R := R)) where
  μIso X Y := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X Y₁ Y₂ f := by
    change X.obj ◁ f.val = _
    simp only [Iso.refl_hom, Iso.refl_inv]
    exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  whiskerRight_eq f X := by
    change f.val ▷ X.obj = _
    simp only [Iso.refl_hom, Iso.refl_inv]
    exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  tensorHom_eq f g := by
    change (f.val ⊗ₘ g.val) = _
    simp only [Iso.refl_hom, Iso.refl_inv]
    exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = _
    with_unfolding_all simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom,
      tensorHom_id, id_tensorHom, id_whiskerRight, whiskerLeft_id, Category.assoc, Category.id_comp,
      Category.comp_id]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = _
    with_unfolding_all simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom,
      tensorHom_id, id_tensorHom, id_whiskerRight, Category.assoc, Category.id_comp]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = _
    with_unfolding_all simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom,
      tensorHom_id, id_tensorHom, whiskerLeft_id, Category.assoc, Category.id_comp]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]

noncomputable instance monoidal : MonoidalCategory (Gluing k L R) :=
  Monoidal.induced (forget (k := k) (L := L) (R := R)) μInducing

noncomputable instance forget_monoidal : (forget (k := k) (L := L) (R := R)).Monoidal :=
  Monoidal.fromInducedMonoidal _ μInducing


end TensorCategory

section Symmetric

variable [SymmetricCategory A] [SymmetricCategory B] [L.Braided] [R.Braided]

lemma braiding_comm (X Y : Gluing k L R) :
    L.map (β_ X.obj Y.obj).hom ≫ (tensorComparison Y X).hom =
      (tensorComparison X Y).hom ≫ R.map (β_ X.obj Y.obj).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.μ L X.obj Y.obj)).mp
  have hL := congrArg (· ≫ (tensorComparison Y X).hom)
    (Functor.Braided.braided (F := L) X.obj Y.obj)
  simp only [Category.assoc] at hL
  rw [hL, μ_tensorComparison Y X, μ_tensorComparison_assoc X Y,
    Functor.Braided.braided (F := R) X.obj Y.obj]
  have hb := congrArg (· ≫ Functor.LaxMonoidal.μ R Y.obj X.obj)
    (BraidedCategory.braiding_naturality X.comparison.hom Y.comparison.hom)
  simpa only [Category.assoc] using hb.symm

noncomputable def gluingBraiding (X Y : Gluing k L R) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfIso (β_ X.obj Y.obj) (braiding_comm X Y)

noncomputable instance braided : BraidedCategory (Gluing k L R) :=
  BraidedCategory.ofFaithful (forget (k := k) (L := L) (R := R)) gluingBraiding
    (fun X Y => by
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      simp)

noncomputable instance forget_braided : (forget (k := k) (L := L) (R := R)).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

noncomputable instance symmetric : SymmetricCategory (Gluing k L R) :=
  SymmetricCategory.ofFaithful (forget (k := k) (L := L) (R := R))

end Symmetric

end OMA.MO498243.Gluing


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

namespace OMA.MO498243

universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

section Mapping

variable (F : C ⥤ D) [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

lemma assoc_cross (X Y Z : C) :
    (δ F X Y ▷ F.obj Z) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        (F.obj X ◁ μ F Y Z) =
      μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) := by
  apply (cancel_epi (δ F (X ⊗ Y) Z)).mp
  calc
    _ = (δ F (X ⊗ Y) Z ≫ (δ F X Y ▷ F.obj Z) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ≫ (F.obj X ◁ μ F Y Z) := by
      simp only [Category.assoc]
    _ = F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) := by
      rw [Functor.OplaxMonoidal.associativity]
      simp only [Category.assoc, ← whiskerLeft_comp, δ_μ, whiskerLeft_id, Category.comp_id]
    _ = _ := by simp only [← Category.assoc, δ_μ, Category.id_comp]

lemma assoc_cross_inv (X Y Z : C) :
    (F.obj X ◁ δ F Y Z) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        (μ F X Y ▷ F.obj Z) =
      μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z := by
  have h :
      δ F X (Y ⊗ Z) ≫ (F.obj X ◁ δ F Y Z) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv =
        F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z ≫ (δ F X Y ▷ F.obj Z) := by
    apply (cancel_mono (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.OplaxMonoidal.associativity,
      ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  apply (cancel_epi (δ F X (Y ⊗ Z))).mp
  calc
    _ = (δ F X (Y ⊗ Z) ≫ (F.obj X ◁ δ F Y Z) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv) ≫ (μ F X Y ▷ F.obj Z) := by
      simp only [Category.assoc]
    _ = F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z := by
      rw [h]
      simp only [Category.assoc, ← comp_whiskerRight, δ_μ, id_whiskerRight, Category.comp_id]
    _ = _ := by simp only [← Category.assoc, δ_μ, Category.id_comp]

def mapCoevaluation (X Y : C) [ExactPairing X Y] : 𝟙_ D ⟶ F.obj X ⊗ F.obj Y :=
  ε F ≫ F.map (η_ X Y) ≫ δ F X Y

def mapEvaluation (X Y : C) [ExactPairing X Y] : F.obj Y ⊗ F.obj X ⟶ 𝟙_ D :=
  μ F Y X ≫ F.map (ε_ X Y) ≫ η F

noncomputable def mapPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := mapCoevaluation F X Y
  evaluation' := mapEvaluation F X Y
  evaluation_coevaluation' := by
    have ha := congrArg (· ≫ (F.obj X ◁ F.map (ε_ X Y)) ≫ (F.obj X ◁ η F))
      (assoc_cross F X Y X)
    simp only [Category.assoc] at ha
    simp only [mapCoevaluation, mapEvaluation, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [ha, Functor.LaxMonoidal.μ_natural_left_assoc, Functor.OplaxMonoidal.δ_natural_right_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc]
    have hx : (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y =
        (λ_ X).hom ≫ (ρ_ X).inv := ExactPairing.evaluation_coevaluation'
    simp only [Category.assoc]
    rw [hx, F.map_comp, Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
      ← Functor.OplaxMonoidal.right_unitality]
  coevaluation_evaluation' := by
    have ha := congrArg (· ≫ (F.map (ε_ X Y) ▷ F.obj Y) ≫ (η F ▷ F.obj Y))
      (assoc_cross_inv F Y X Y)
    simp only [Category.assoc] at ha
    simp only [mapCoevaluation, mapEvaluation, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [ha, Functor.LaxMonoidal.μ_natural_right_assoc, Functor.OplaxMonoidal.δ_natural_left_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc]
    have hy : Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y =
        (ρ_ Y).hom ≫ (λ_ Y).inv := ExactPairing.coevaluation_evaluation'
    simp only [Category.assoc]
    rw [hy, F.map_comp, Category.assoc, ← Functor.LaxMonoidal.right_unitality_assoc,
      ← Functor.OplaxMonoidal.left_unitality]

end Mapping

section Inverting

lemma paired_isIso {X Y X' Y' : D} [ExactPairing X Y] [ExactPairing X' Y']
    (f : X ⟶ X') (g : Y ⟶ Y')
    (he : (g ⊗ₘ f) ≫ ε_ X' Y' = ε_ X Y)
    (hc : η_ X Y ≫ (f ⊗ₘ g) = η_ X' Y') : IsIso f := by
  let h := (tensorLeftHomEquiv X' X Y (𝟙_ D)) ((g ▷ X') ≫ ε_ X' Y')
  let r := h ≫ (ρ_ X).hom
  have hf : f ≫ r = 𝟙 X := by
    have ht : f ≫ h = (tensorLeftHomEquiv X X Y (𝟙_ D)) (ε_ X Y) := by
      dsimp only [h]
      apply (tensorLeftHomEquiv X X Y (𝟙_ D)).symm.injective
      rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id, he]
    have ht' : (tensorLeftHomEquiv X X Y (𝟙_ D)) (ε_ X Y) = (ρ_ X).inv := by
      change (λ_ X).inv ≫ (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y = _
      have hx : (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y =
          (λ_ X).hom ≫ (ρ_ X).inv := ExactPairing.evaluation_coevaluation'
      rw [hx, Iso.inv_hom_id_assoc]
    dsimp only [r]
    rw [← Category.assoc, ht, ht', Iso.inv_hom_id]
  have hr : r ≫ f = 𝟙 X' := by
    have h : η_ X' Y' ≫ ((r ≫ f) ▷ Y') = η_ X' Y' ≫ ((𝟙 X') ▷ Y') := by
      conv_lhs => rw [← hc]
      rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
        ← Category.assoc f r, hf, Category.id_comp, Category.comp_id, hc, id_whiskerRight,
        Category.comp_id]
    have hh := congrArg ((tensorRightHomEquiv (𝟙_ D) X' Y' X').symm) h
    rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at hh
    exact (cancel_epi (λ_ X').hom).mp hh
  exact ⟨⟨r, hf, hr⟩⟩

end Inverting


section MonoidalNatural

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (t : F ⟶ G) [t.IsMonoidal]

lemma mapped_eval_naturality (X Y : C) [ExactPairing X Y] :
    (t.app Y ⊗ₘ t.app X) ≫ mapEvaluation G X Y = mapEvaluation F X Y := by
  have hu : t.app (𝟙_ C) ≫ η G = η F := by
    apply (cancel_epi (ε F)).mp
    rw [← Category.assoc, NatTrans.IsMonoidal.unit, ε_η, ε_η]
  simp only [mapEvaluation, ← NatTrans.IsMonoidal.tensor_assoc, Category.assoc,
    ← t.naturality_assoc, hu]

lemma mapped_coeval_naturality (X Y : C) [ExactPairing X Y] :
    mapCoevaluation F X Y ≫ (t.app X ⊗ₘ t.app Y) = mapCoevaluation G X Y := by
  apply (cancel_mono (μ G X Y)).mp
  simp only [mapCoevaluation, Category.assoc, ← NatTrans.IsMonoidal.tensor, δ_μ_assoc,
    t.naturality, ← t.naturality_assoc, NatTrans.IsMonoidal.unit, δ_μ, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ G.map (η_ X Y)) (NatTrans.IsMonoidal.unit (τ := t)))

lemma monoidalNat_app_isIso [RightRigidCategory C] (X : C) : IsIso (t.app X) := by
  letI := mapPairing F X Xᘁ
  letI := mapPairing G X Xᘁ
  exact paired_isIso (t.app X) (t.app Xᘁ)
    (mapped_eval_naturality t X Xᘁ) (mapped_coeval_naturality t X Xᘁ)

end MonoidalNatural

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

namespace OMA.MO498243

universe u v u' v' w

section DualMaps

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B]
  {X X' : B} [HasRightDual X] [HasRightDual X']

def rightMateIso (e : X ≅ X') : Xᘁ ≅ X'ᘁ where
  hom := rightAdjointMate e.inv
  inv := rightAdjointMate e.hom
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

lemma rightMateIso_eval (e : X ≅ X') :
    ((rightMateIso e).hom ⊗ₘ e.hom) ≫ ε_ X' X'ᘁ = ε_ X Xᘁ := by
  have he := congrArg (fun f => (Xᘁ ◁ e.hom) ≫ f) (rightAdjointMate_comp_evaluation e.inv)
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id] at he
  change ((rightMateIso e).hom ⊗ₘ e.hom) ≫ ε_ X' X'ᘁ = _ at he
  simpa only [tensorHom_id, id_whiskerRight, Category.id_comp] using he

lemma rightMateIso_coeval (e : X ≅ X') :
    η_ X Xᘁ ≫ (e.hom ⊗ₘ (rightMateIso e).hom) = η_ X' X'ᘁ := by
  have he := congrArg (fun f => f ≫ (e.hom ▷ X'ᘁ)) (coevaluation_comp_rightAdjointMate e.inv)
  simp only [Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id] at he
  simp only [tensorHom_id, id_whiskerRight, Category.comp_id] at he
  exact he

end DualMaps

namespace Gluing

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  {k : Type w} [Field k] [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
  [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B]
  {L R : A ⥤ B} [L.Additive] [R.Additive] [L.Linear k] [R.Linear k] [L.Braided] [R.Braided]
  [RightRigidCategory A]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

noncomputable abbrev rightDualObject (X : Gluing k L R) : Gluing k L R :=
  letI : HasRightDual (L.obj X.obj) :=
    { rightDual := L.obj X.objᘁ
      exact := mapPairing L X.obj X.objᘁ }
  letI : HasRightDual (R.obj X.obj) :=
    { rightDual := R.obj X.objᘁ
      exact := mapPairing R X.obj X.objᘁ }
  ⟨X.objᘁ, rightMateIso X.comparison⟩

lemma eval_comm (X : Gluing k L R) :
    L.map (ε_ X.obj X.objᘁ) ≫ (tensorUnit (k := k) (L := L) (R := R)).comparison.hom =
      (tensorComparison (rightDualObject X) X).hom ≫ R.map (ε_ X.obj X.objᘁ) := by
  letI : HasRightDual (L.obj X.obj) :=
    { rightDual := L.obj X.objᘁ
      exact := mapPairing L X.obj X.objᘁ }
  letI : HasRightDual (R.obj X.obj) :=
    { rightDual := R.obj X.objᘁ
      exact := mapPairing R X.obj X.objᘁ }
  have he : ((rightDualObject X).comparison.hom ⊗ₘ X.comparison.hom) ≫
        μ R X.objᘁ X.obj ≫ R.map (ε_ X.obj X.objᘁ) ≫ η R =
      μ L X.objᘁ X.obj ≫ L.map (ε_ X.obj X.objᘁ) ≫ η L := by
    exact rightMateIso_eval X.comparison
  apply (cancel_epi (μ L X.objᘁ X.obj)).mp
  apply (cancel_mono (η R)).mp
  have hu : (tensorUnit (k := k) (L := L) (R := R)).comparison.hom ≫ η R = η L := by
    change (η L ≫ ε R) ≫ η R = η L
    rw [Category.assoc, ε_η, Category.comp_id]
  simp only [Category.assoc]
  rw [hu]
  have hh := μ_tensorComparison_assoc (rightDualObject X) X
    (R.map (ε_ X.obj X.objᘁ) ≫ η R)
  erw [hh]
  exact he.symm

lemma coeval_comm (X : Gluing k L R) :
    L.map (η_ X.obj X.objᘁ) ≫ (tensorComparison X (rightDualObject X)).hom =
      (tensorUnit (k := k) (L := L) (R := R)).comparison.hom ≫ R.map (η_ X.obj X.objᘁ) := by
  letI : HasRightDual (L.obj X.obj) :=
    { rightDual := L.obj X.objᘁ
      exact := mapPairing L X.obj X.objᘁ }
  letI : HasRightDual (R.obj X.obj) :=
    { rightDual := R.obj X.objᘁ
      exact := mapPairing R X.obj X.objᘁ }
  have he : (ε L ≫ L.map (η_ X.obj X.objᘁ) ≫ δ L X.obj X.objᘁ) ≫
      (X.comparison.hom ⊗ₘ (rightDualObject X).comparison.hom) =
    ε R ≫ R.map (η_ X.obj X.objᘁ) ≫ δ R X.obj X.objᘁ :=
    rightMateIso_coeval X.comparison
  apply (cancel_epi (ε L)).mp
  apply (cancel_mono (δ R X.obj X.objᘁ)).mp
  have ht : (tensorComparison X (rightDualObject X)).hom ≫ δ R X.obj X.objᘁ =
      δ L X.obj X.objᘁ ≫ (X.comparison.hom ⊗ₘ (rightDualObject X).comparison.hom) := by
    change (δ L X.obj X.objᘁ ≫
      (X.comparison.hom ⊗ₘ (rightDualObject X).comparison.hom) ≫ μ R X.obj X.objᘁ) ≫
        δ R X.obj X.objᘁ = _
    erw [Category.assoc, Category.assoc, μ_δ, Category.comp_id]
  have hu := congrArg (· ≫ R.map (η_ X.obj X.objᘁ) ≫ δ R X.obj X.objᘁ)
    (ε_tensorUnit (k := k) (L := L) (R := R))
  have hl := congrArg (fun t => ε L ≫ L.map (η_ X.obj X.objᘁ) ≫ t) ht
  calc
    _ = (ε L ≫ L.map (η_ X.obj X.objᘁ) ≫ δ L X.obj X.objᘁ) ≫
        (X.comparison.hom ⊗ₘ (rightDualObject X).comparison.hom) := by
      simpa only [Category.assoc] using hl
    _ = ε R ≫ R.map (η_ X.obj X.objᘁ) ≫ δ R X.obj X.objᘁ := he
    _ = _ := by simpa only [Category.assoc] using hu.symm

noncomputable def gluingExactPairing (X : Gluing k L R) : ExactPairing X (rightDualObject X) := by
  let U : Gluing k L R ⥤ A := forget
  letI : ExactPairing (U.obj X) (U.obj (rightDualObject X)) :=
    inferInstanceAs (ExactPairing X.obj X.objᘁ)
  exact ExactPairing.ofFaithful U
    ⟨ε_ X.obj X.objᘁ, eval_comm X⟩ ⟨η_ X.obj X.objᘁ, coeval_comm X⟩
    (by exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (by exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

noncomputable instance rightRigid : RightRigidCategory (Gluing k L R) where
  rightDual X := { rightDual := rightDualObject X, exact := gluingExactPairing X }

noncomputable instance rigid : RigidCategory (Gluing k L R) where
  leftDual X := { leftDual := Xᘁ, exact := BraidedCategory.exactPairing_swap _ _ }

end Gluing

section Bilinear

variable {A : Type u} [Category.{v} A] [Preadditive A] [MonoidalCategory A]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [MonoidalCategory B]
  [MonoidalPreadditive B] (F : A ⥤ B) [F.Additive] [F.Monoidal] [F.Faithful]

lemma map_whisker_left (X : A) {Y Z : A} (f : Y ⟶ Z) :
    F.map (X ◁ f) =
      Functor.OplaxMonoidal.δ F X Y ≫ (F.obj X ◁ F.map f) ≫ Functor.LaxMonoidal.μ F X Z := by
  apply (cancel_epi (Functor.LaxMonoidal.μ F X Y)).mp
  simp [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right]

lemma map_whisker_right {Y Z : A} (f : Y ⟶ Z) (X : A) :
    F.map (f ▷ X) =
      Functor.OplaxMonoidal.δ F Y X ≫ (F.map f ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F Z X := by
  apply (cancel_epi (Functor.LaxMonoidal.μ F Y X)).mp
  simp [Category.assoc, ← Functor.LaxMonoidal.μ_natural_left]

lemma monoidalPreadditive_of_functor (G : A ⥤ B) [G.Additive] [G.Monoidal] [G.Faithful] : MonoidalPreadditive A where
  whiskerLeft_zero := by
    intro X Y Z
    apply G.map_injective
    simp [map_whisker_left]
  zero_whiskerRight := by
    intro X Y Z
    apply G.map_injective
    simp [map_whisker_right]
  whiskerLeft_add := by
    intro X Y Z f g
    apply G.map_injective
    simp only [map_whisker_left, Functor.map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight := by
    intro X Y Z f g
    apply G.map_injective
    simp only [map_whisker_right, Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

end Bilinear

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits OMA.S_mo_498243
open scoped MonoidalCategory

namespace OMA.MO498243

universe w
variable (K : Type w) [Field K]

noncomputable instance finiteVectorsRightRigid : RightRigidCategory (FGModuleCat.{w} K) where
  rightDual X :=
    { rightDual := FGModuleCat.FGModuleCatDual K X
      exact := FGModuleCat.exactPairing K X }

noncomputable instance finiteVectorsRigid : RigidCategory (FGModuleCat.{w} K) where
  leftDual X :=
    letI := FGModuleCat.exactPairing K X
    { leftDual := FGModuleCat.FGModuleCatDual K X
      exact := BraidedCategory.exactPairing_swap _ _ }

lemma finiteVectorsProjective (X : FGModuleCat.{w} K) : Projective X := by
  let F := forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K)
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  have hX : Projective (F.obj X) := ModuleCat.projective_of_free (Module.finBasis K ↥X)
  constructor
  intro Y Z f p hp
  have h : Epi (F.map p) := inferInstance
  refine ⟨ff.preimage (Projective.factorThru (F.map f) (F.map p)), F.map_injective ?_⟩
  rw [Functor.map_comp, ff.map_preimage, Projective.factorThru_comp]

lemma finiteVectors_splitEpi {X Y : FGModuleCat.{w} K} (p : X ⟶ Y) [Epi p] : IsSplitEpi p := by
  have hY := finiteVectorsProjective K Y
  exact ⟨⟨⟨Projective.factorThru (𝟙 Y) p, Projective.factorThru_comp _ _⟩⟩⟩

lemma finiteVectors_hereditary : IsHereditary (FGModuleCat.{w} K) := by
  intro X
  have := finiteVectorsProjective K X
  exact hasProjectiveDimensionLT_of_ge X 1 2 (by decide)

lemma finiteVectors_scalar_bijective :
    Function.Bijective (fun a : K => a • 𝟙 (𝟙_ (FGModuleCat.{w} K))) := by
  constructor
  · intro a b h
    have h' := congrArg (fun f => f.hom.hom (1 : K)) h
    change a * 1 = b * 1 at h'
    simpa using h'
  · intro f
    refine ⟨f.hom.hom (1 : K), ?_⟩
    apply (forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K)).map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change K at x
    change f.hom.hom (1 : K) * x = f.hom.hom x
    conv_rhs => rw [show x = x • (1 : K) by simp, map_smul, smul_eq_mul, mul_comm]

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace OMA.MO498243

universe u w
variable (K : Type w) [Field K]

abbrev standardVec (n : ℕ) : FGModuleCat.{w} K :=
  FGModuleCat.of K (Fin n → K)

noncomputable def standardVecIso (X : FGModuleCat.{w} K) :
    standardVec K (Module.finrank K X) ≅ X :=
  (Functor.FullyFaithful.ofFullyFaithful (forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K))).preimageIso
    (Module.finBasis K ↥X).equivFun.symm.toModuleIso

abbrev VecSkeleton := InducedCategory (FGModuleCat.{w} K) (standardVec K)

abbrev VecSkeleton_functor : VecSkeleton K ⥤ FGModuleCat.{w} K :=
  inducedFunctor (standardVec K)

instance VecSkeleton_essSurj : (VecSkeleton_functor K).EssSurj where
  mem_essImage X := ⟨Module.finrank K X, ⟨standardVecIso K X⟩⟩

instance VecSkeleton_isEquivalence : (VecSkeleton_functor K).IsEquivalence :=
  Functor.IsEquivalence.mk

noncomputable def VecSkeleton_equiv : VecSkeleton K ≌ FGModuleCat.{w} K :=
  (VecSkeleton_functor K).asEquivalence

noncomputable abbrev SmallVectors := Monoidal.Transported (VecSkeleton_equiv K).symm

noncomputable abbrev smallVectorsEquiv : SmallVectors K ≌ FGModuleCat.{w} K :=
  (Monoidal.equivalenceTransported (VecSkeleton_equiv K).symm).symm


noncomputable instance smallVectorsFunctor_braided : (smallVectorsEquiv K).functor.Braided where
  braided X Y := by
    let V := (VecSkeleton_equiv K).symm
    let f := (β_ (V.inverse.obj X) (V.inverse.obj Y)).hom
    change V.unitIso.hom.app (V.inverse.obj X ⊗ V.inverse.obj Y) ≫ V.inverse.map (V.functor.map f) =
      f ≫ V.unitIso.hom.app (V.inverse.obj Y ⊗ V.inverse.obj X)
    exact (V.unitIso.hom.naturality f).symm

noncomputable instance smallVectorsInverse_braided : (smallVectorsEquiv K).inverse.Braided where
  braided X Y := by
    let V := (smallVectorsEquiv K).inverse
    let U := (smallVectorsEquiv K).functor
    letI : (V ⋙ U).Braided :=
      Monoidal.transportedFunctorCompInverseBraided (VecSkeleton_equiv K).symm
    apply U.map_injective
    apply (cancel_epi (Functor.LaxMonoidal.μ U (V.obj X) (V.obj Y))).mp
    have hc := Functor.Braided.braided (F := V ⋙ U) X Y
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc] at hc
    change Functor.LaxMonoidal.μ U (V.obj X) (V.obj Y) ≫
      U.map (Functor.LaxMonoidal.μ V X Y ≫ V.map (β_ X Y).hom) =
      Functor.LaxMonoidal.μ U (V.obj X) (V.obj Y) ≫
        U.map ((β_ (V.obj X) (V.obj Y)).hom ≫ Functor.LaxMonoidal.μ V Y X)
    simp only [U.map_comp, Category.assoc]
    rw [← Category.assoc _ (U.map (β_ (V.obj X) (V.obj Y)).hom),
      Functor.Braided.braided (F := U), Category.assoc]
    exact hc

instance smallVectors_preadditive : Preadditive (SmallVectors K) :=
  inferInstanceAs (Preadditive (VecSkeleton K))

instance smallVectors_linear {k : Type u} [Field k] [Algebra k K] : Linear k (SmallVectors K) :=
  inferInstanceAs (Linear k (VecSkeleton K))

instance smallVectorsFunctor_additive : (smallVectorsEquiv K).functor.Additive where
  map_add := by intros; rfl

noncomputable instance smallVectorsInverse_additive : (smallVectorsEquiv K).inverse.Additive :=
  (smallVectorsEquiv K).inverse.additive_of_preserves_binary_products

instance smallVectorsFunctor_linear {k : Type u} [Field k] [Algebra k K] :
    (smallVectorsEquiv K).functor.Linear k where
  map_smul := by intros; rfl

noncomputable instance smallVectorsInverse_linear {k : Type u} [Field k] [Algebra k K] :
    (smallVectorsEquiv K).inverse.Linear k :=
  Equivalence.inverseLinear k (smallVectorsEquiv K)

instance smallVectors_hasFiniteLimits : HasFiniteLimits (SmallVectors K) where
  out J _ _ := Adjunction.hasLimitsOfShape_of_equivalence (smallVectorsEquiv K).functor

instance smallVectors_hasFiniteColimits : HasFiniteColimits (SmallVectors K) where
  out J _ _ := Adjunction.hasColimitsOfShape_of_equivalence (smallVectorsEquiv K).functor

noncomputable instance smallVectors_abelian : Abelian (SmallVectors K) :=
  abelianOfEquivalence (smallVectorsEquiv K).functor

noncomputable instance smallVectorsRightRigid : RightRigidCategory (SmallVectors K) where
  rightDual X := by
    let U := (smallVectorsEquiv K).functor
    let V := (smallVectorsEquiv K).inverse
    let Y := FGModuleCat.FGModuleCatDual K (U.obj X)
    letI : ExactPairing (U.obj X) Y := FGModuleCat.exactPairing K (U.obj X)
    let e : U.obj (V.obj Y) ≅ Y := (smallVectorsEquiv K).counitIso.app Y
    letI : ExactPairing (U.obj X) (U.obj (V.obj Y)) := exactPairingCongrRight e
    exact
      { rightDual := V.obj Y
        exact := ExactPairing.ofFullyFaithful U X (V.obj Y) }

noncomputable instance smallVectorsRigid : RigidCategory (SmallVectors K) where
  leftDual X :=
    { leftDual := Xᘁ
      exact := BraidedCategory.exactPairing_swap _ _ }

lemma smallVectors_splitEpi {X Y : SmallVectors K} (p : X ⟶ Y) [Epi p] : IsSplitEpi p := by
  let U := (smallVectorsEquiv K).functor
  let ff := Functor.FullyFaithful.ofFullyFaithful U
  have hp : Epi (U.map p) := inferInstance
  letI := finiteVectors_splitEpi K (U.map p)
  refine ⟨⟨⟨ff.preimage (section_ (U.map p)), U.map_injective ?_⟩⟩⟩
  rw [Functor.map_comp, ff.map_preimage, IsSplitEpi.id]
  exact (U.map_id Y).symm

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits

namespace OMA.MO498243

universe u v w

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C]
variable (F : C ⥤ FGModuleCat.{w} K)

abbrev linearMap {X Y : C} (f : X ⟶ Y) : F.obj X →ₗ[K] F.obj Y :=
  (F.map f).hom.hom

@[simp] lemma linearMap_id (X : C) : linearMap F (𝟙 X) = LinearMap.id := by
  simp [linearMap]

@[simp] lemma linearMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearMap F (f ≫ g) = (linearMap F g).comp (linearMap F f) := by
  unfold linearMap
  rw [Functor.map_comp]
  rfl

structure Coeff where
  X : C
  vec : F.obj X
  dual : F.obj X →ₗ[K] K

def Coeff.Compatible (a b : Coeff F) : Prop :=
  ∃ (Z : C) (f : Z ⟶ a.X) (g : Z ⟶ b.X) (z : F.obj Z),
    linearMap F f z = a.vec ∧ linearMap F g z = b.vec ∧
    a.dual.comp (linearMap F f) = b.dual.comp (linearMap F g)

lemma Coeff.compatible_refl (a : Coeff F) : a.Compatible F a :=
  ⟨a.X, 𝟙 _, 𝟙 _, a.vec, by simp, by simp, rfl⟩

lemma Coeff.compatible_symm {a b : Coeff F} (h : a.Compatible F b) :
    b.Compatible F a := by
  obtain ⟨Z, f, g, z, hf, hg, he⟩ := h
  exact ⟨Z, g, f, z, hg, hf, he.symm⟩

section Abelian

variable [Abelian C] [PreservesFiniteLimits F]

lemma fibre_pullback {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    {x : F.obj X} {y : F.obj Y} (h : linearMap F f x = linearMap F g y) :
    ∃ z : F.obj (pullback f g),
      linearMap F (pullback.fst f g) z = x ∧ linearMap F (pullback.snd f g) z = y := by
  let G : C ⥤ Type w :=
    F ⋙ forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K) ⋙ forget (ModuleCat.{w} K)
  have hp : IsPullback (G.map (pullback.fst f g)) (G.map (pullback.snd f g))
      (G.map f) (G.map g) := (IsPullback.of_hasPullback f g).map G
  exact (Types.isPullback_iff _ _ _ _).mp hp |>.2.2 x y h

lemma Coeff.compatible_trans {a b c : Coeff F}
    (hab : a.Compatible F b) (hbc : b.Compatible F c) : a.Compatible F c := by
  obtain ⟨X, fa, fb, x, ha, hb, hab⟩ := hab
  obtain ⟨Y, gb, gc, y, hb', hc, hbc⟩ := hbc
  obtain ⟨z, hz₁, hz₂⟩ := fibre_pullback F fb gb (hb.trans hb'.symm)
  refine ⟨pullback fb gb, pullback.fst fb gb ≫ fa, pullback.snd fb gb ≫ gc, z, ?_, ?_, ?_⟩
  · simpa only [linearMap_comp, LinearMap.comp_apply, hz₁] using ha
  · simpa only [linearMap_comp, LinearMap.comp_apply, hz₂] using hc
  simp only [linearMap_comp, ← LinearMap.comp_assoc, hab, ← hbc]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← linearMap_comp, ← linearMap_comp,
    pullback.condition]

def Coeff.setoid : Setoid (Coeff F) where
  r := Coeff.Compatible F
  iseqv := ⟨Coeff.compatible_refl F, Coeff.compatible_symm F, Coeff.compatible_trans F⟩

def CoeffSpace := Quotient (Coeff.setoid F)

abbrev coeff (X : C) (x : F.obj X) (a : F.obj X →ₗ[K] K) : CoeffSpace F :=
  Quotient.mk _ ⟨X, x, a⟩

lemma coeff_natural {X Y : C} (f : X ⟶ Y) (x : F.obj X) (a : F.obj Y →ₗ[K] K) :
    coeff F Y (linearMap F f x) a = coeff F X x (a.comp (linearMap F f)) := by
  apply Quotient.sound (s := Coeff.setoid F)
  exact ⟨X, f, 𝟙 _, x, rfl, by simp, by simp⟩

lemma coeff_eq_zero_iff {X : C} (x : F.obj X) (a : F.obj X →ₗ[K] K) :
    coeff F X x a = coeff F X x 0 ↔
      ∃ (Y : C) (f : Y ⟶ X) (y : F.obj Y), linearMap F f y = x ∧
        a.comp (linearMap F f) = 0 := by
  constructor
  · intro h
    have h' : (Coeff.mk X x a).Compatible F (Coeff.mk X x 0) :=
      Quotient.exact (s := Coeff.setoid F) h
    obtain ⟨Y, f, g, y, hf, hg, ha⟩ := h'
    exact ⟨Y, f, y, hf, by simpa using ha⟩
  · rintro ⟨Y, f, y, hf, ha⟩
    apply Quotient.sound (s := Coeff.setoid F)
    exact ⟨Y, f, f, y, hf, hf, by simpa using ha⟩


lemma min_fibre_range {X : C} (x : F.obj X) :
    ∃ (Y : C) (f : Y ⟶ X), x ∈ (linearMap F f).range ∧
      ∀ (Z : C) (g : Z ⟶ X), x ∈ (linearMap F g).range →
        (linearMap F f).range ≤ (linearMap F g).range := by
  classical
  let P (n : ℕ) : Prop :=
    ∃ (Y : C) (f : Y ⟶ X), x ∈ (linearMap F f).range ∧
      Module.finrank K (linearMap F f).range = n
  have hex : ∃ n, P n :=
    ⟨_, X, 𝟙 X, ⟨x, by simp⟩, rfl⟩
  obtain ⟨Y, f, hx, hdim⟩ := Nat.find_spec hex
  refine ⟨Y, f, hx, ?_⟩
  intro Z g hx'
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := hx'
  obtain ⟨t, ht₁, ht₂⟩ := fibre_pullback F f g (hy.trans hz.symm)
  let l := pullback.fst f g ≫ f
  have hl : x ∈ (linearMap F l).range := ⟨t, by
    simpa only [l, linearMap_comp, LinearMap.comp_apply, ht₁] using hy⟩
  have hf : (linearMap F l).range ≤ (linearMap F f).range := by
    dsimp only [l]
    rw [linearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hg : (linearMap F l).range ≤ (linearMap F g).range := by
    dsimp only [l]
    rw [pullback.condition, linearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hmin : Module.finrank K (linearMap F f).range ≤
      Module.finrank K (linearMap F l).range := by
    rw [hdim]
    exact Nat.find_min' hex ⟨_, l, hl, rfl⟩
  rwa [Submodule.eq_of_le_of_finrank_le hf hmin] at hg

lemma fibre_range_le_of_annihilation {X : C} (W : Submodule K (F.obj X)) (x : F.obj X)
    (h : ∀ a : F.obj X →ₗ[K] K, W ≤ a.ker → coeff F X x a = coeff F X x 0) :
    ∃ (Y : C) (f : Y ⟶ X), x ∈ (linearMap F f).range ∧ (linearMap F f).range ≤ W := by
  obtain ⟨Y, f, hx, hmin⟩ := min_fibre_range F x
  refine ⟨Y, f, hx, ?_⟩
  intro v hv
  by_contra hv'
  obtain ⟨a, hav, hW⟩ := Submodule.exists_le_ker_of_notMem hv'
  obtain ⟨Z, g, z, hz, ha⟩ := (coeff_eq_zero_iff F x a).mp (h a hW)
  obtain ⟨z', hz'⟩ := hmin Z g ⟨z, hz⟩ hv
  apply hav
  rw [← hz']
  exact DFunLike.congr_fun ha z'

section Additive

variable [F.Additive]

@[simp] lemma linearMap_zero (X Y : C) : linearMap F (0 : X ⟶ Y) = 0 := by
  simp [linearMap]

@[simp] lemma linearMap_add {X Y : C} (f g : X ⟶ Y) :
    linearMap F (f + g) = linearMap F f + linearMap F g := by
  unfold linearMap
  rw [Functor.map_add]
  rfl

lemma fibre_range_sum {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ X) :
    (linearMap F (biprod.desc f g)).range =
      (linearMap F f).range ⊔ (linearMap F g).range := by
  have hd : biprod.desc f g = biprod.fst ≫ f + biprod.snd ≫ g := by
    apply biprod.hom_ext'
    · simp [Preadditive.comp_add]
    · simp [Preadditive.comp_add]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [hd]
    simp only [linearMap_add, linearMap_comp, LinearMap.add_apply, LinearMap.comp_apply]
    exact Submodule.mem_sup.mpr ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
  · apply sup_le
    · calc
        _ = (linearMap F (biprod.inl ≫ biprod.desc f g)).range := by simp
        _ ≤ _ := by rw [linearMap_comp]; exact LinearMap.range_comp_le_range _ _
    · calc
        _ = (linearMap F (biprod.inr ≫ biprod.desc f g)).range := by simp
        _ ≤ _ := by rw [linearMap_comp]; exact LinearMap.range_comp_le_range _ _

lemma descend_subspace_range {X : C} (W : Submodule K (F.obj X))
    (h : ∀ x ∈ W, ∀ a : F.obj X →ₗ[K] K, W ≤ a.ker →
      coeff F X x a = coeff F X x 0) :
    ∃ (Y : C) (f : Y ⟶ X), (linearMap F f).range = W := by
  classical
  let P (n : ℕ) :=
    ∃ (Y : C) (f : Y ⟶ X), (linearMap F f).range ≤ W ∧
      Module.finrank K (linearMap F f).range + n = Module.finrank K W
  have hex : ∃ n, P n := ⟨Module.finrank K W, X, 0, by simp, by simp⟩
  obtain ⟨Y, f, hW, hdim⟩ := Nat.find_spec hex
  refine ⟨Y, f, le_antisymm hW ?_⟩
  intro x hx
  obtain ⟨Z, g, hxg, hg⟩ := fibre_range_le_of_annihilation F W x (h x hx)
  let T := (linearMap F (biprod.desc f g)).range
  have hr : T = (linearMap F f).range ⊔ (linearMap F g).range := fibre_range_sum F f g
  have hT : T ≤ W := by rw [hr]; exact sup_le hW hg
  have hfin := Submodule.finrank_mono hT
  have hn : Nat.find hex ≤ Module.finrank K W - Module.finrank K T :=
    Nat.find_min' hex ⟨_, biprod.desc f g, hT, by
      change Module.finrank K T + _ = _
      omega⟩
  have ht₂ : Module.finrank K T ≤ Module.finrank K (linearMap F f).range := by omega
  have ht₁ : (linearMap F f).range ≤ T := by rw [hr]; exact le_sup_left
  have he := Submodule.eq_of_le_of_finrank_le ht₁ ht₂
  rw [he, hr]
  exact (show (linearMap F g).range ≤ _ from le_sup_right) hxg

lemma descend_subspace [PreservesFiniteColimits F] {X : C} (W : Submodule K (F.obj X))
    (h : ∀ x ∈ W, ∀ a : F.obj X →ₗ[K] K, W ≤ a.ker →
      coeff F X x a = coeff F X x 0) :
    ∃ (Y : C) (f : Y ⟶ X), Mono f ∧ (linearMap F f).range = W := by
  obtain ⟨Y, f, rfl⟩ := descend_subspace_range F W h
  refine ⟨image f, image.ι f, inferInstance, ?_⟩
  let G := F ⋙ forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K)
  have hg : Function.Surjective (linearMap F (factorThruImage f)) :=
    (ModuleCat.epi_iff_surjective (G.map (factorThruImage f))).mp inferInstance
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨y, by simp only [← LinearMap.comp_apply, ← linearMap_comp, image.fac]⟩
  · have heq : (linearMap F (image.ι f)).comp (linearMap F (factorThruImage f)) =
        linearMap F f := by rw [← linearMap_comp, image.fac]
    rw [← heq]
    exact LinearMap.range_comp_le_range _ _


noncomputable abbrev Coeff.add (a b : Coeff F) : Coeff F where
  X := a.X ⊞ b.X
  vec := linearMap F biprod.inl a.vec + linearMap F biprod.inr b.vec
  dual := a.dual.comp (linearMap F biprod.fst) + b.dual.comp (linearMap F biprod.snd)

abbrev Coeff.neg (a : Coeff F) : Coeff F := ⟨a.X, a.vec, -a.dual⟩

lemma Coeff.compatible_add {a a' b b' : Coeff F}
    (ha : a.Compatible F a') (hb : b.Compatible F b') :
    (a.add F b).Compatible F (a'.add F b') := by
  obtain ⟨X, f, g, x, hfa, hga, ha⟩ := ha
  obtain ⟨Y, f', g', y, hfb, hgb, hb⟩ := hb
  refine ⟨X ⊞ Y, biprod.map f f', biprod.map g g',
    linearMap F biprod.inl x + linearMap F biprod.inr y, ?_, ?_, ?_⟩
  · simp only [Coeff.add, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    rw [biprod.inl_map, biprod.inr_map]
    simp [hfa, hfb]
  · simp only [Coeff.add, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    rw [biprod.inl_map, biprod.inr_map]
    simp [hga, hgb]
  · simp only [Coeff.add, LinearMap.add_comp, LinearMap.comp_assoc, ← linearMap_comp]
    rw [biprod.map_fst, biprod.map_snd, biprod.map_fst, biprod.map_snd]
    simp only [linearMap_comp, ← LinearMap.comp_assoc, ha, hb]

lemma Coeff.compatible_neg {a b : Coeff F} (h : a.Compatible F b) :
    (a.neg F).Compatible F (b.neg F) := by
  obtain ⟨X, f, g, x, hf, hg, e⟩ := h
  exact ⟨X, f, g, x, hf, hg, by simp only [Coeff.neg, LinearMap.neg_comp, e]⟩

noncomputable instance : Add (CoeffSpace F) where
  add := Quotient.map₂ (Coeff.add F) (fun _ _ ha _ _ hb => Coeff.compatible_add F ha hb)

instance : Neg (CoeffSpace F) where
  neg := Quotient.map (Coeff.neg F) (fun _ _ h => Coeff.compatible_neg F h)

noncomputable instance : Zero (CoeffSpace F) where
  zero := coeff F (⊥_ C) 0 0

@[simp] lemma coeff_zero_dual (X : C) (v : F.obj X) : coeff F X v 0 = 0 := by
  change coeff F X v 0 = coeff F (⊥_ C) 0 0
  simpa using (coeff_natural F (0 : X ⟶ ⊥_ C) v 0).symm

@[simp] lemma coeff_neg (X : C) (v : F.obj X) (a : F.obj X →ₗ[K] K) :
    coeff F X v (-a) = -coeff F X v a := rfl

lemma coeff_add (X : C) (v : F.obj X) (a b : F.obj X →ₗ[K] K) :
    coeff F X v (a + b) = coeff F X v a + coeff F X v b := by
  have hs : biprod.lift (𝟙 X) (𝟙 X) = biprod.inl + biprod.inr := by
    apply biprod.hom_ext
    · simp [Preadditive.add_comp]
    · simp [Preadditive.add_comp]
  have hv : linearMap F (biprod.lift (𝟙 X) (𝟙 X)) v =
      linearMap F biprod.inl v + linearMap F biprod.inr v := by rw [hs]; simp
  have hd : (a.comp (linearMap F biprod.fst) + b.comp (linearMap F biprod.snd)).comp
      (linearMap F (biprod.lift (𝟙 X) (𝟙 X))) = a + b := by
    simp only [LinearMap.add_comp, LinearMap.comp_assoc, ← linearMap_comp]
    simp
  have he := coeff_natural F (biprod.lift (𝟙 X) (𝟙 X)) v
    (a.comp (linearMap F biprod.fst) + b.comp (linearMap F biprod.snd))
  rw [hv, hd] at he
  exact he.symm

lemma coeff_common₂ (a b : CoeffSpace F) :
    ∃ (X : C) (v : F.obj X) (p q : F.obj X →ₗ[K] K), a = coeff F X v p ∧ b = coeff F X v q := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  let v := linearMap F biprod.inl a.vec + linearMap F biprod.inr b.vec
  have h₁ : linearMap F biprod.fst v = a.vec := by
    simp only [v, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  have h₂ : linearMap F biprod.snd v = b.vec := by
    simp only [v, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  refine ⟨a.X ⊞ b.X, v, a.dual.comp (linearMap F biprod.fst),
    b.dual.comp (linearMap F biprod.snd), ?_, ?_⟩
  · simpa only [h₁] using coeff_natural F biprod.fst v a.dual
  · simpa only [h₂] using coeff_natural F biprod.snd v b.dual

lemma coeff_common₃ (a b c : CoeffSpace F) :
    ∃ (X : C) (v : F.obj X) (p q r : F.obj X →ₗ[K] K),
      a = coeff F X v p ∧ b = coeff F X v q ∧ c = coeff F X v r := by
  obtain ⟨X, v, p, q, rfl, rfl⟩ := coeff_common₂ F a b
  refine Quotient.inductionOn c ?_
  intro c
  let w := linearMap F biprod.inl v + linearMap F biprod.inr c.vec
  have h₁ : linearMap F biprod.fst w = v := by
    simp only [w, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  have h₂ : linearMap F biprod.snd w = c.vec := by
    simp only [w, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  refine ⟨X ⊞ c.X, w, p.comp (linearMap F biprod.fst), q.comp (linearMap F biprod.fst),
    c.dual.comp (linearMap F biprod.snd), ?_, ?_, ?_⟩
  · simpa only [h₁] using coeff_natural F biprod.fst w p
  · simpa only [h₁] using coeff_natural F biprod.fst w q
  · simpa only [h₂] using coeff_natural F biprod.snd w c.dual

noncomputable instance : AddCommGroup (CoeffSpace F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    obtain ⟨X, v, p, q, r, rfl, rfl, rfl⟩ := coeff_common₃ F a b c
    rw [← coeff_add, ← coeff_add, ← coeff_add, ← coeff_add, add_assoc]
  add_comm a b := by
    obtain ⟨X, v, p, q, rfl, rfl⟩ := coeff_common₂ F a b
    rw [← coeff_add, ← coeff_add, add_comm]
  zero_add a := Quotient.inductionOn a fun ⟨X, v, p⟩ => by
    change 0 + coeff F X v p = coeff F X v p
    rw [← coeff_zero_dual F X v, ← coeff_add, zero_add]
  add_zero a := Quotient.inductionOn a fun ⟨X, v, p⟩ => by
    change coeff F X v p + 0 = coeff F X v p
    rw [← coeff_zero_dual F X v, ← coeff_add, add_zero]
  neg_add_cancel a := Quotient.inductionOn a fun ⟨X, v, p⟩ => by
    change -coeff F X v p + coeff F X v p = 0
    rw [← coeff_neg, ← coeff_add, neg_add_cancel, coeff_zero_dual]



lemma coeff_zero_vec (X : C) (a : F.obj X →ₗ[K] K) : coeff F X 0 a = 0 := by
  simpa only [linearMap_zero, LinearMap.zero_apply, LinearMap.comp_zero, coeff_zero_dual] using
    (coeff_natural F (0 : (⊥_ C) ⟶ X) 0 a)

lemma coeff_add_vec (X : C) (x y : F.obj X) (a : F.obj X →ₗ[K] K) :
    coeff F X (x + y) a = coeff F X x a + coeff F X y a := by
  let v := linearMap F biprod.inl x + linearMap F biprod.inr y
  have hf : linearMap F biprod.fst v = x := by
    simp only [v, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  have hg : linearMap F biprod.snd v = y := by
    simp only [v, map_add, ← LinearMap.comp_apply, ← linearMap_comp]
    simp
  have h₁ := coeff_natural F biprod.fst v a
  have h₂ := coeff_natural F biprod.snd v a
  rw [hf] at h₁
  rw [hg] at h₂
  rw [h₁, h₂, ← coeff_add]
  let f : X ⊞ X ⟶ X := biprod.fst + biprod.snd
  have hv : linearMap F f v = x + y := by
    dsimp only [f]
    rw [linearMap_add, LinearMap.add_apply, hf, hg]
  have hd : a.comp (linearMap F f) =
      a.comp (linearMap F biprod.fst) + a.comp (linearMap F biprod.snd) := by
    rw [show linearMap F f = linearMap F biprod.fst + linearMap F biprod.snd from linearMap_add F _ _,
      LinearMap.comp_add]
  have he := coeff_natural F f v a
  rw [hv, hd] at he
  exact he

section Tensor

open scoped MonoidalCategory TensorProduct

variable [MonoidalCategory C] [SymmetricCategory C] [F.Braided]

abbrev homLM {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) : X →ₗ[K] Y := f.hom.hom

@[simp] lemma homLM_id (X : FGModuleCat.{w} K) : homLM (𝟙 X) = LinearMap.id := rfl

lemma homLM_comp {X Y Z : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homLM (f ≫ g) = (homLM g).comp (homLM f) := rfl

@[simp] lemma homLM_tensor {X Y X' Y' : FGModuleCat.{w} K}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    homLM (f ⊗ₘ g) (x ⊗ₜ[K] y) = homLM f x ⊗ₜ[K] homLM g y := rfl

abbrev tensorVec {X Y : C} (x : F.obj X) (y : F.obj Y) : F.obj (X ⊗ Y) :=
  homLM (Functor.Monoidal.μIso F X Y).hom (x ⊗ₜ[K] y)

def tensorDual {X Y : C} (a : F.obj X →ₗ[K] K) (b : F.obj Y →ₗ[K] K) :
    F.obj (X ⊗ Y) →ₗ[K] K :=
  (LinearMap.mul' K K).comp ((TensorProduct.map a b).comp (homLM (Functor.Monoidal.μIso F X Y).inv))

lemma tensorDual_tensorVec {X Y : C} (a : F.obj X →ₗ[K] K) (b : F.obj Y →ₗ[K] K)
    (x : F.obj X) (y : F.obj Y) :
    tensorDual F a b (tensorVec F x y) = a x * b y := by
  unfold tensorDual
  have h := congrArg homLM (Functor.Monoidal.μIso F X Y).hom_inv_id
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
    using congrArg (fun t : (F.obj X ⊗ F.obj Y : FGModuleCat.{w} K) =>
      (LinearMap.mul' K K) (TensorProduct.map a b t))
      (show homLM (Functor.Monoidal.μIso F X Y).inv (tensorVec F x y) = x ⊗ₜ[K] y from
        DFunLike.congr_fun h (x ⊗ₜ[K] y))

lemma tensorVec_ext {X Y : C} {L M : F.obj (X ⊗ Y) →ₗ[K] K}
    (h : ∀ (x : F.obj X) (y : F.obj Y), L (tensorVec F x y) = M (tensorVec F x y)) : L = M := by
  let e := Functor.Monoidal.μIso F X Y
  have h' : L.comp (homLM e.hom) = M.comp (homLM e.hom) := by
    apply TensorProduct.ext
    ext x y
    exact h x y
  have hh := congrArg (fun a : (F.obj X ⊗ F.obj Y : FGModuleCat.{w} K) →ₗ[K] K =>
    a.comp (homLM e.inv)) h'
  simpa only [LinearMap.comp_assoc, ← homLM_comp, e.inv_hom_id, homLM_id, LinearMap.comp_id] using hh

lemma tensorVec_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : F.obj X) (y : F.obj Y) :
    linearMap F (f ⊗ₘ g) (tensorVec F x y) =
      tensorVec F (linearMap F f x) (linearMap F g y) := by
  have he := DFunLike.congr_fun (congrArg homLM (Functor.LaxMonoidal.μ_natural F f g))
    (x ⊗ₜ[K] y)
  exact he.symm

lemma tensorVec_assoc {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    linearMap F (α_ X Y Z).hom (tensorVec F (tensorVec F x y) z) =
      tensorVec F x (tensorVec F y z) := by
  have he := DFunLike.congr_fun (congrArg homLM (Functor.LaxMonoidal.associativity F X Y Z))
    ((x ⊗ₜ[K] y) ⊗ₜ[K] z)
  exact he

lemma tensorVec_braid {X Y : C} (x : F.obj X) (y : F.obj Y) :
    linearMap F (β_ X Y).hom (tensorVec F x y) = tensorVec F y x := by
  have he := DFunLike.congr_fun (congrArg homLM (Functor.Braided.braided (F := F) X Y))
    (x ⊗ₜ[K] y)
  exact he

abbrev unitVec : F.obj (𝟙_ C) := homLM (Functor.Monoidal.εIso F).hom (1 : K)

abbrev unitDual : F.obj (𝟙_ C) →ₗ[K] K := homLM (Functor.Monoidal.εIso F).inv

lemma tensorVec_left {X : C} (x : F.obj X) :
    linearMap F (λ_ X).hom (tensorVec F (unitVec F) x) = x := by
  have he := DFunLike.congr_fun (congrArg homLM (Functor.LaxMonoidal.left_unitality F X))
    ((1 : K) ⊗ₜ[K] x)
  change (1 : K) • x = linearMap F (λ_ X).hom (tensorVec F (unitVec F) x) at he
  rw [one_smul] at he
  exact he.symm

lemma unitDual_unitVec : unitDual F (unitVec F) = 1 :=
  DFunLike.congr_fun (congrArg homLM (Functor.Monoidal.εIso F).hom_inv_id) (1 : K)


abbrev tensorVecRight {X Y : C} (y : F.obj Y) :
    F.obj X →ₗ[K] F.obj (X ⊗ Y) :=
  (homLM (Functor.Monoidal.μIso F X Y).hom).comp
    ((TensorProduct.mk K (F.obj X) (F.obj Y)).flip y)

lemma tensorVec_ext₃ {X Y Z : C} {L M : F.obj ((X ⊗ Y) ⊗ Z) →ₗ[K] K}
    (h : ∀ (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      L (tensorVec F (tensorVec F x y) z) = M (tensorVec F (tensorVec F x y) z)) : L = M := by
  apply tensorVec_ext F
  intro xy z
  have he : L.comp (tensorVecRight F z) = M.comp (tensorVecRight F z) :=
    tensorVec_ext F (fun x y => h x y z)
  exact DFunLike.congr_fun he xy

abbrev Coeff.mul (a b : Coeff F) : Coeff F :=
  ⟨a.X ⊗ b.X, tensorVec F a.vec b.vec, tensorDual F a.dual b.dual⟩

lemma Coeff.compatible_mul {a a' b b' : Coeff F}
    (ha : a.Compatible F a') (hb : b.Compatible F b') :
    (a.mul F b).Compatible F (a'.mul F b') := by
  obtain ⟨X, f, g, x, hf, hg, hfg⟩ := ha
  obtain ⟨Y, f', g', y, hf', hg', hfg'⟩ := hb
  refine ⟨X ⊗ Y, f ⊗ₘ f', g ⊗ₘ g', tensorVec F x y, ?_, ?_, ?_⟩
  · change linearMap F (f ⊗ₘ f') (tensorVec F x y) = tensorVec F a.vec b.vec
    rw [tensorVec_natural, hf, hf']
  · change linearMap F (g ⊗ₘ g') (tensorVec F x y) = tensorVec F a'.vec b'.vec
    rw [tensorVec_natural, hg, hg']
  · apply tensorVec_ext F
    intro u v
    change tensorDual F a.dual b.dual (linearMap F (f ⊗ₘ f') (tensorVec F u v)) =
      tensorDual F a'.dual b'.dual (linearMap F (g ⊗ₘ g') (tensorVec F u v))
    rw [tensorVec_natural, tensorVec_natural, tensorDual_tensorVec, tensorDual_tensorVec]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hfg u) (DFunLike.congr_fun hfg' v)

instance : Mul (CoeffSpace F) where
  mul := Quotient.map₂ (Coeff.mul F) (fun _ _ ha _ _ hb => Coeff.compatible_mul F ha hb)

instance : One (CoeffSpace F) where
  one := coeff F (𝟙_ C) (unitVec F) (unitDual F)

lemma coeff_mul {X Y : C} (x : F.obj X) (y : F.obj Y)
    (a : F.obj X →ₗ[K] K) (b : F.obj Y →ₗ[K] K) :
    coeff F X x a * coeff F Y y b =
      coeff F (X ⊗ Y) (tensorVec F x y) (tensorDual F a b) := rfl

lemma coeff_mul_comm (a b : CoeffSpace F) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  change coeff F _ _ _ = coeff F _ _ _
  have hd : (tensorDual F b.dual a.dual).comp (linearMap F (β_ a.X b.X).hom) =
      tensorDual F a.dual b.dual := by
    apply tensorVec_ext F
    intro x y
    simp only [LinearMap.comp_apply, tensorVec_braid, tensorDual_tensorVec, mul_comm]
  have h := coeff_natural F (β_ a.X b.X).hom
    (tensorVec F a.vec b.vec) (tensorDual F b.dual a.dual)
  rw [tensorVec_braid, hd] at h
  exact h.symm

lemma coeff_mul_assoc (a b c : CoeffSpace F) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  have hd : (tensorDual F a.dual (tensorDual F b.dual c.dual)).comp
      (linearMap F (α_ a.X b.X c.X).hom) =
      tensorDual F (tensorDual F a.dual b.dual) c.dual := by
    apply tensorVec_ext₃ F
    intro x y z
    simp only [LinearMap.comp_apply, tensorVec_assoc, tensorDual_tensorVec, mul_assoc]
  have h := coeff_natural F (α_ a.X b.X c.X).hom
    (tensorVec F (tensorVec F a.vec b.vec) c.vec) (tensorDual F a.dual (tensorDual F b.dual c.dual))
  rw [tensorVec_assoc, hd] at h
  exact h.symm

lemma coeff_one_mul (a : CoeffSpace F) : 1 * a = a := by
  refine Quotient.inductionOn a ?_
  intro a
  have hscalar (r : F.obj (𝟙_ C)) : r = unitDual F r • unitVec F := by
    have h := congrArg homLM (Functor.Monoidal.εIso F).inv_hom_id
    have hr := DFunLike.congr_fun h r
    change homLM (Functor.Monoidal.εIso F).hom (unitDual F r) = r at hr
    calc
      r = homLM (Functor.Monoidal.εIso F).hom (unitDual F r) := hr.symm
      _ = _ := by
        simpa only [smul_eq_mul, mul_one] using
          (homLM (Functor.Monoidal.εIso F).hom).map_smul (unitDual F r) (1 : K)
  have hd : a.dual.comp (linearMap F (λ_ a.X).hom) = tensorDual F (unitDual F) a.dual := by
    apply tensorVec_ext F
    intro r x
    calc
      a.dual (linearMap F (λ_ a.X).hom (tensorVec F r x)) =
          unitDual F r * a.dual (linearMap F (λ_ a.X).hom (tensorVec F (unitVec F) x)) := by
        have e : tensorVec F r x = unitDual F r • tensorVec F (unitVec F) x := by
          conv_lhs => rw [hscalar r]
          change tensorVecRight F x (unitDual F r • unitVec F) =
            unitDual F r • tensorVecRight F x (unitVec F)
          rw [map_smul]
        rw [e, map_smul, map_smul, smul_eq_mul]
      _ = _ := by rw [tensorVec_left, tensorDual_tensorVec]
  have h := coeff_natural F (λ_ a.X).hom (tensorVec F (unitVec F) a.vec) a.dual
  rw [tensorVec_left, hd] at h
  exact h.symm

lemma coeff_zero_mul (a : CoeffSpace F) : 0 * a = 0 := by
  refine Quotient.inductionOn a ?_
  intro a
  have hd : tensorDual F (0 : F.obj (⊥_ C) →ₗ[K] K) a.dual = 0 := by
    apply tensorVec_ext F
    intro x y
    rw [tensorDual_tensorVec, LinearMap.zero_apply, zero_mul, LinearMap.zero_apply]
  change coeff F _ _ (tensorDual F (0 : F.obj (⊥_ C) →ₗ[K] K) a.dual) = _
  rw [hd, coeff_zero_dual]

lemma coeff_mul_add (a b c : CoeffSpace F) : a * (b + c) = a * b + a * c := by
  obtain ⟨Y, y, p, q, rfl, rfl⟩ := coeff_common₂ F b c
  refine Quotient.inductionOn a ?_
  intro a
  rw [← coeff_add]
  change coeff F _ _ _ = coeff F _ _ _ + coeff F _ _ _
  rw [← coeff_add]
  congr 1
  apply tensorVec_ext F
  intro x z
  simp only [LinearMap.add_apply, tensorDual_tensorVec, mul_add]

noncomputable instance : CommRing (CoeffSpace F) where
  toAddCommGroup := inferInstance
  mul_comm := coeff_mul_comm F
  mul_assoc := coeff_mul_assoc F
  one_mul := coeff_one_mul F
  mul_one a := (coeff_mul_comm F _ _).trans (coeff_one_mul F a)
  zero_mul := coeff_zero_mul F
  mul_zero a := (coeff_mul_comm F _ _).trans (coeff_zero_mul F a)
  left_distrib := coeff_mul_add F
  right_distrib a b c := by rw [coeff_mul_comm F _ c, coeff_mul_add,
    coeff_mul_comm F c a, coeff_mul_comm F c b]


lemma tensorVec_smul {X Y : C} (a : K) (x : F.obj X) (y : F.obj Y) :
    tensorVec F (a • x) y = a • tensorVec F x y :=
  (tensorVecRight F y).map_smul a x

lemma tensorVec_smul_right {X Y : C} (a : K) (x : F.obj X) (y : F.obj Y) :
    tensorVec F x (a • y) = a • tensorVec F x y :=
  ((homLM (Functor.Monoidal.μIso F X Y).hom).comp
    ((TensorProduct.mk K (F.obj X) (F.obj Y)) x)).map_smul a y

lemma unitVec_eq_smul (r : F.obj (𝟙_ C)) : r = unitDual F r • unitVec F := by
  have h := congrArg homLM (Functor.Monoidal.εIso F).inv_hom_id
  have hr := DFunLike.congr_fun h r
  change homLM (Functor.Monoidal.εIso F).hom (unitDual F r) = r at hr
  calc
    r = homLM (Functor.Monoidal.εIso F).hom (unitDual F r) := hr.symm
    _ = _ := by
      simpa only [smul_eq_mul, mul_one] using
        (homLM (Functor.Monoidal.εIso F).hom).map_smul (unitDual F r) (1 : K)

lemma coeff_smul_dual {X : C} (r : K) (x : F.obj X) (a : F.obj X →ₗ[K] K) :
    coeff F (𝟙_ C) (unitVec F) (r • unitDual F) * coeff F X x a = coeff F X x (r • a) := by
  have hd : (r • a).comp (linearMap F (λ_ X).hom) =
      tensorDual F (r • unitDual F) a := by
    apply tensorVec_ext F
    intro z y
    have hz : linearMap F (λ_ X).hom (tensorVec F z y) = unitDual F z • y := by
      conv_lhs => rw [unitVec_eq_smul F z]
      rw [tensorVec_smul, map_smul, tensorVec_left]
    rw [LinearMap.comp_apply, hz, tensorDual_tensorVec, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h := coeff_natural F (λ_ X).hom (tensorVec F (unitVec F) x) (r • a)
  rw [tensorVec_left, hd] at h
  exact h.symm

lemma coeff_smul_vec {X : C} (r : K) (x : F.obj X) (a : F.obj X →ₗ[K] K) :
    coeff F (𝟙_ C) (r • unitVec F) (unitDual F) * coeff F X x a = coeff F X (r • x) a := by
  have hd : a.comp (linearMap F (λ_ X).hom) = tensorDual F (unitDual F) a := by
    apply tensorVec_ext F
    intro z y
    have hz : linearMap F (λ_ X).hom (tensorVec F z y) = unitDual F z • y := by
      conv_lhs => rw [unitVec_eq_smul F z]
      rw [tensorVec_smul, map_smul, tensorVec_left]
    rw [LinearMap.comp_apply, hz, tensorDual_tensorVec, map_smul, smul_eq_mul]
  have h := coeff_natural F (λ_ X).hom (tensorVec F (r • unitVec F) x) a
  rw [tensorVec_smul, map_smul, tensorVec_left, hd] at h
  rw [coeff_mul, tensorVec_smul]
  exact h.symm

noncomputable def dualRingHom : K →+* CoeffSpace F where
  toFun r := coeff F (𝟙_ C) (unitVec F) (r • unitDual F)
  map_zero' := by simp
  map_one' := by rw [one_smul]; rfl
  map_add' r s := by rw [add_smul, coeff_add]
  map_mul' r s := by rw [coeff_smul_dual, mul_smul]

noncomputable def vecRingHom : K →+* CoeffSpace F where
  toFun r := coeff F (𝟙_ C) (r • unitVec F) (unitDual F)
  map_zero' := by simp [coeff_zero_vec]
  map_one' := by rw [one_smul]; rfl
  map_add' r s := by rw [add_smul, coeff_add_vec]
  map_mul' r s := by rw [coeff_smul_vec, mul_smul]

instance : Nontrivial (CoeffSpace F) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro e
  have hz : coeff F (𝟙_ C) (unitVec F) (unitDual F) = coeff F (𝟙_ C) (unitVec F) 0 :=
    e.trans (coeff_zero_dual F _ _).symm
  obtain ⟨Y, f, y, hy, hf⟩ := (coeff_eq_zero_iff F _ _).mp hz
  have h := DFunLike.congr_fun hf y
  rw [LinearMap.comp_apply, hy, unitDual_unitVec, LinearMap.zero_apply] at h
  exact one_ne_zero h

end Tensor

end Additive

end Abelian

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace OMA.MO498243

universe w z

variable {K R : Type w} [Field K] [CommRing R] (f : K →+* R)

noncomputable abbrev extend : ModuleCat.{w} K ⥤ ModuleCat.{w} R := ModuleCat.extendScalars f

noncomputable abbrev onGenerator (M : ModuleCat.{w} K) (x : M) :
    (extend f).obj M :=
  letI := f.toAlgebra
  (1 : R) ⊗ₜ[K] x

@[simp] lemma extend_map_generator {M N : ModuleCat.{w} K} (g : M ⟶ N) (x : M) :
    ((extend f).map g).hom (onGenerator f M x) = onGenerator f N (g.hom x) :=
  ModuleCat.ExtendScalars.map_tmul f g 1 x

lemma extend_hom_ext {M : ModuleCat.{w} K} {N : ModuleCat.{w} R}
    {g h : (extend f).obj M ⟶ N}
    (e : ∀ x : M, g.hom (onGenerator f M x) = h.hom (onGenerator f M x)) : g = h := by
  letI := f.toAlgebra
  letI : Module K N := Module.compHom _ f
  letI : IsScalarTower K R N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply ModuleCat.hom_ext
  apply TensorProduct.AlgebraTensorModule.ext (R := K) (A := R) (M := R) (N := M) (P := N)
  intro r x
  have hr : (r • onGenerator f M x : (extend f).obj M) = (r ⊗ₜ[K] x) := by
    change r • ((1 : R) ⊗ₜ[K] x) = r ⊗ₜ[K] x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change g.hom (r ⊗ₜ[K] x) = h.hom (r ⊗ₜ[K] x)
  calc
    _ = g.hom (r • onGenerator f M x) := congrArg g.hom hr.symm
    _ = h.hom (r • onGenerator f M x) := by rw [map_smul, map_smul, e]
    _ = _ := congrArg h.hom hr

@[simp] lemma onGenerator_zero (M : ModuleCat.{w} K) : onGenerator f M 0 = 0 := by
  letI := f.toAlgebra
  exact TensorProduct.tmul_zero _ _

lemma onGenerator_add (M : ModuleCat.{w} K) (x y : M) :
    onGenerator f M (x + y) = onGenerator f M x + onGenerator f M y := by
  letI := f.toAlgebra
  exact TensorProduct.tmul_add _ _ _

instance extend_preservesFiniteLimits : PreservesFiniteLimits (extend f) := by
  apply ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  letI := f.toAlgebra
  change Module.Flat K R
  infer_instance

noncomputable instance extend_braided : (extend f).Braided where
  braided X Y := by
    let G := extend f
    have he : G.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ G Y X =
        Functor.OplaxMonoidal.δ G X Y ≫ (β_ (G.obj X) (G.obj Y)).hom := by
      apply extend_hom_ext f
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [onGenerator_zero, map_zero, map_zero]
      | add x y hx hy => rw [onGenerator_add, map_add, map_add, hx, hy]
      | tmul x y =>
        change (Functor.OplaxMonoidal.δ G Y X).hom
            ((G.map (β_ X Y).hom).hom (onGenerator f (X ⊗ Y) (x ⊗ₜ[K] y))) =
          (β_ (G.obj X) (G.obj Y)).hom.hom
            ((Functor.OplaxMonoidal.δ G X Y).hom (onGenerator f (X ⊗ Y) (x ⊗ₜ[K] y)))
        rw [extend_map_generator]
        exact rfl
    apply (cancel_mono (Functor.OplaxMonoidal.δ G Y X)).mp
    simp [G, Category.assoc, he]

section Linear

variable {k : Type z} [Field k] [Algebra k K] [Algebra k R]

lemma extend_linear (h : ∀ a : k, f (algebraMap k K a) = algebraMap k R a) :
    (extend f).Linear k where
  map_smul := by
    intro X Y g a
    apply extend_hom_ext f
    intro x
    letI := f.toAlgebra
    rw [extend_map_generator]
    change (1 : R) ⊗ₜ[K] ((algebraMap k K a) • g.hom x) =
      (algebraMap k R a) • ((extend f).map g).hom (onGenerator f X x)
    rw [extend_map_generator]
    change (1 : R) ⊗ₜ[K] ((algebraMap k K a) • g.hom x) =
      (algebraMap k R a) • ((1 : R) ⊗ₜ[K] g.hom x)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    change (f (algebraMap k K a) * 1) ⊗ₜ[K] g.hom x = _
    rw [h, TensorProduct.smul_tmul', smul_eq_mul]

end Linear
end OMA.MO498243


open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace OMA.MO498243

universe u v w z

section ModuleComparison

variable {K R : Type w} [Field K] [CommRing R] (f : K →+* R)

noncomputable def baseBasis {ι : Type u} (X : ModuleCat.{w} K) (b : Module.Basis ι K X) :
    Module.Basis ι R ((extend f).obj X) :=
  letI := f.toAlgebra
  b.baseChange R

lemma baseBasis_apply {ι : Type u} {X : ModuleCat.{w} K} (b : Module.Basis ι K X) (i : ι) :
    baseBasis f X b i = onGenerator f X (b i) := by
  letI := f.toAlgebra
  exact Module.Basis.baseChange_apply R b i

lemma baseBasis_repr {ι : Type u} {X : ModuleCat.{w} K} (b : Module.Basis ι K X)
    (x : X) (i : ι) :
    ((baseBasis f X b).repr (onGenerator f X x)) i = f (b.repr x i) := by
  letI := f.toAlgebra
  have h := Module.Basis.baseChange_repr_tmul R b (1 : R) x i
  change _ = (b.repr x i) • (1 : R) at h
  change _ = f (b.repr x i)
  exact h.trans (by rw [Algebra.smul_def, mul_one]; rfl)

noncomputable def evaluate {X : ModuleCat.{w} K} (a : X →ₗ[K] K) :
    (extend f).obj X ⟶ ModuleCat.of R R :=
  (extend f).map (ModuleCat.ofHom a) ≫ Functor.OplaxMonoidal.η (extend f)

lemma evaluate_generator {X : ModuleCat.{w} K} (a : X →ₗ[K] K) (x : X) :
    (evaluate f a).hom (onGenerator f X x) = f (a x) := by
  letI := f.toAlgebra
  change (Functor.OplaxMonoidal.η (extend f)).hom
    (((extend f).map (ModuleCat.ofHom a)).hom (onGenerator f X x)) = _
  rw [extend_map_generator, ModuleCat.extendScalars_η]
  change (TensorProduct.AlgebraTensorModule.rid K R R) (1 ⊗ₜ[K] a x) = f (a x)
  simp [Algebra.smul_def]
  rfl

lemma evaluate_comp {X Y : ModuleCat.{w} K} (g : X ⟶ Y) (a : Y →ₗ[K] K) :
    (extend f).map g ≫ evaluate f a = evaluate f (a.comp g.hom) := by
  unfold evaluate
  rw [← Functor.map_comp_assoc]
  rfl

lemma evaluate_coord {ι : Type u} {X : ModuleCat.{w} K} (b : Module.Basis ι K X) (i : ι) :
    (evaluate f (b.coord i)).hom = (baseBasis f X b).coord i := by
  classical
  apply (baseBasis f X b).ext
  intro j
  conv_lhs => rw [baseBasis_apply, evaluate_generator]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

lemma evaluate_separates {X : ModuleCat.{w} K} [Module.Finite K X]
    {x y : (extend f).obj X}
    (hx : ∀ a : X →ₗ[K] K, (evaluate f a).hom x = (evaluate f a).hom y) : x = y := by
  let b := Module.finBasis K X
  apply (baseBasis f X b).ext_elem
  intro i
  have h := hx (b.coord i)
  rw [evaluate_coord] at h
  exact h


lemma evaluate_zero {X : ModuleCat.{w} K} : evaluate f (0 : X →ₗ[K] K) = 0 := by
  unfold evaluate
  rw [show (ModuleCat.ofHom (0 : X →ₗ[K] K)) = 0 from rfl, Functor.map_zero, zero_comp]

lemma evaluate_square {s t : K →+* R} {U X : ModuleCat.{w} K} (m : U ⟶ X)
    (a : X →ₗ[K] K) (x : U) (l : (extend s).obj X ⟶ (extend t).obj X)
    (r : (extend s).obj U ⟶ (extend t).obj U)
    (h : (extend s).map m ≫ l = r ≫ (extend t).map m) :
    (evaluate t a).hom (l.hom (onGenerator s X (m.hom x))) =
      (evaluate t (a.comp m.hom)).hom (r.hom (onGenerator s U x)) := by
  rw [← extend_map_generator, ← evaluate_comp]
  exact congrArg (fun t' : (extend s).obj U ⟶ (extend t).obj X =>
    (evaluate t a).hom (t'.hom (onGenerator s U x))) h

end ModuleComparison

section CoefficientComparison

variable {K : Type (max u w)} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [SymmetricCategory C]
  (F : C ⥤ FGModuleCat.{max u w} K) [F.Additive] [F.Braided] [PreservesFiniteLimits F]

abbrev baseModule (X : C) : ModuleCat.{max u w} K := (F.obj X).obj

noncomputable abbrev sourceMap := vecRingHom F
noncomputable abbrev targetMap := dualRingHom F

def coeffVectorHom {X : C} (a : F.obj X →ₗ[K] K) : F.obj X →+ CoeffSpace F where
  toFun x := coeff F X x a
  map_zero' := coeff_zero_vec F X a
  map_add' x y := coeff_add_vec F X x y a

def coeffDualHom {X : C} (x : F.obj X) : (F.obj X →ₗ[K] K) →+ CoeffSpace F where
  toFun a := coeff F X x a
  map_zero' := coeff_zero_dual F X x
  map_add' a b := coeff_add F X x a b

noncomputable def comparison (X : C) :
    (extend (sourceMap F)).obj (baseModule F X) ⟶ (extend (targetMap F)).obj (baseModule F X) :=
  let b := Module.finBasis K (baseModule F X)
  let bₛ := baseBasis (sourceMap F) (baseModule F X) b
  let bₜ := baseBasis (targetMap F) (baseModule F X) b
  (ModuleCat.homLinearEquiv (R := CoeffSpace F) (S := CoeffSpace F)
    (M := (extend (sourceMap F)).obj (baseModule F X))
    (N := (extend (targetMap F)).obj (baseModule F X))).symm
    (bₛ.constr (CoeffSpace F) fun j => ∑ i, coeff F X (b j) (b.coord i) • bₜ i)

lemma comparison_generator (X : C) (x : baseModule F X) :
    (comparison F X).hom (onGenerator (sourceMap F) (baseModule F X) x) =
      ∑ i, coeff F X x ((Module.finBasis K (baseModule F X)).coord i) •
        baseBasis (targetMap F) (baseModule F X) (Module.finBasis K (baseModule F X)) i := by
  let b := Module.finBasis K (baseModule F X)
  let bₛ := baseBasis (sourceMap F) (baseModule F X) b
  let bₜ := baseBasis (targetMap F) (baseModule F X) b
  let xₛ := onGenerator (sourceMap F) (baseModule F X) x
  change (bₛ.constr (CoeffSpace F) (fun j => ∑ i, coeff F X (b j) (b.coord i) • bₜ i)) xₛ =
    ∑ i, coeff F X x (b.coord i) • bₜ i
  conv_lhs => rw [← bₛ.sum_repr xₛ]
  rw [map_sum]
  simp only [map_smul, Module.Basis.constr_basis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_smul]
  congr 1
  have hv : ∑ j, coeff F X ((b.repr x j) • b j) (b.coord i) =
      coeff F X x (b.coord i) := by
    have h := (map_sum (coeffVectorHom F (b.coord i)) (fun j => (b.repr x j) • b j) Finset.univ).symm
    change (∑ j, coeff F X ((b.repr x j) • b j) (b.coord i)) =
      coeff F X (∑ j, (b.repr x j) • b j) (b.coord i) at h
    rw [b.sum_repr] at h
    exact h
  rw [← hv]
  apply Finset.sum_congr rfl
  intro j hj
  change ((baseBasis (sourceMap F) (baseModule F X) b).repr
    (onGenerator (sourceMap F) (baseModule F X) x)) j * _ = _
  rw [baseBasis_repr]
  exact coeff_smul_vec F _ _ _

lemma comparison_evaluate (X : C) (x : baseModule F X)
    (a : baseModule F X →ₗ[K] K) :
    (evaluate (targetMap F) a).hom
      ((comparison F X).hom (onGenerator (sourceMap F) (baseModule F X) x)) =
    coeff F X x a := by
  let b := Module.finBasis K (baseModule F X)
  rw [comparison_generator, map_sum]
  simp only [map_smul, baseBasis_apply, evaluate_generator, smul_eq_mul]
  have hd : ∑ i, a (b i) • b.coord i = a := by
    apply b.ext
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp
  conv_rhs => rw [← hd]
  rw [show coeff F X x (∑ i, a (b i) • b.coord i) =
      ∑ i, coeff F X x (a (b i) • b.coord i) from
    map_sum (coeffDualHom F x) _ _]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm, evaluate_generator]
  exact coeff_smul_dual F _ _ _

lemma comparison_naturality {X Y : C} (g : X ⟶ Y) :
    (extend (sourceMap F)).map (F.map g).hom ≫ comparison F Y =
      comparison F X ≫ (extend (targetMap F)).map (F.map g).hom := by
  apply extend_hom_ext (sourceMap F) (M := baseModule F X)
  intro x
  apply evaluate_separates (targetMap F) (X := baseModule F Y)
  intro a
  let v := onGenerator (sourceMap F) (baseModule F X) x
  let y := (comparison F X).hom v
  let g' : baseModule F X ⟶ baseModule F Y := (F.map g).hom
  calc
    _ = coeff F Y (linearMap F g x) a := by
      change (evaluate (targetMap F) a).hom
        ((comparison F Y).hom (((extend (sourceMap F)).map g').hom v)) = _
      dsimp only [v]
      rw [extend_map_generator, comparison_evaluate]
    _ = coeff F X x (a.comp (linearMap F g)) := coeff_natural F g x a
    _ = _ := by
      rw [← comparison_evaluate]
      exact (DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom (evaluate_comp (targetMap F) g' a)) y).symm


lemma comparison_descend [PreservesFiniteColimits F] {X : C}
    {U : ModuleCat.{max u w} K} (m : U ⟶ baseModule F X)
    (d : (extend (sourceMap F)).obj U ⟶ (extend (targetMap F)).obj U)
    (h : (extend (sourceMap F)).map m ≫ comparison F X =
      d ≫ (extend (targetMap F)).map m) :
    ∃ (Y : C) (f : Y ⟶ X), Mono f ∧ (linearMap F f).range = m.hom.range := by
  refine descend_subspace F (X := X) m.hom.range ?_
  rintro _ ⟨x, rfl⟩ a ha
  have hz : a.comp m.hom = 0 := by
    apply LinearMap.ext
    intro y
    exact ha (LinearMap.mem_range_self _ y)
  have he := evaluate_square m a x (comparison F X) d h
  rw [comparison_evaluate, hz, evaluate_zero] at he
  rw [coeff_zero_dual]
  exact he

section GroundField

variable {k : Type z} [Field k] [Algebra k K] [Linear k C]

noncomputable def comparisonGroundAlgebra : Algebra k (CoeffSpace F) :=
  ((sourceMap F).comp (algebraMap k K)).toAlgebra

lemma comparison_ground_agree
    (hF : ∀ (X Y : C) (a : k) (f : X ⟶ Y),
      F.map (a • f) = algebraMap k K a • F.map f) (a : k) :
    sourceMap F (algebraMap k K a) = targetMap F (algebraMap k K a) := by
  have h := coeff_natural F (a • 𝟙 (𝟙_ C)) (unitVec F) (unitDual F)
  have he : linearMap F (a • 𝟙 (𝟙_ C)) =
      (algebraMap k K a) • LinearMap.id := by
    unfold linearMap
    rw [hF, F.map_id]
    rfl
  change coeff F (𝟙_ C) ((algebraMap k K a) • unitVec F) (unitDual F) =
    coeff F (𝟙_ C) (unitVec F) ((algebraMap k K a) • unitDual F)
  simpa only [he, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_smul,
    LinearMap.comp_id] using h

end GroundField

end CoefficientComparison
end OMA.MO498243


open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace OMA.MO498243

universe u v w

section ScalarTensor

variable {K R : Type w} [Field K] [CommRing R] (f : K →+* R)

lemma extend_tensor_hom_ext {X Y : ModuleCat.{w} K} [Module.Finite K X] [Module.Finite K Y]
    {Z : ModuleCat.{w} R} {g h : (extend f).obj X ⊗ (extend f).obj Y ⟶ Z}
    (he : ∀ (x : X) (y : Y),
      g.hom (onGenerator f X x ⊗ₜ[R] onGenerator f Y y) =
      h.hom (onGenerator f X x ⊗ₜ[R] onGenerator f Y y)) : g = h := by
  apply ModuleCat.hom_ext
  let a := baseBasis f X (Module.finBasis K X)
  let b := baseBasis f Y (Module.finBasis K Y)
  apply (a.tensorProduct b).ext
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply]
  dsimp only [a, b]
  rw [baseBasis_apply, baseBasis_apply]
  exact he (Module.finBasis K X i) (Module.finBasis K Y j)

lemma μ_extend_generator (X Y : ModuleCat.{w} K) (x : X) (y : Y) :
    (Functor.LaxMonoidal.μ (extend f) X Y).hom
      (onGenerator f X x ⊗ₜ[R] onGenerator f Y y) = onGenerator f (X ⊗ Y) (x ⊗ₜ[K] y) := by
  have he := ModuleCat.extendScalars_δ_tmul f X Y x y
  change (Functor.OplaxMonoidal.δ (extend f) X Y).hom
    (onGenerator f (X ⊗ Y) (x ⊗ₜ[K] y)) =
      onGenerator f X x ⊗ₜ[R] onGenerator f Y y at he
  rw [← he]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Functor.Monoidal.μIso (extend f) X Y).inv_hom_id) (onGenerator f (X ⊗ Y) (x ⊗ₜ[K] y))

end ScalarTensor

section FibreTensor

variable {K : Type (max u w)} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [SymmetricCategory C]
  (F : C ⥤ FGModuleCat.{max u w} K) [F.Additive] [F.Braided] [PreservesFiniteLimits F]

abbrev fibreModule : C ⥤ ModuleCat.{max u w} K :=
  F ⋙ forget₂ (FGModuleCat.{max u w} K) (ModuleCat.{max u w} K)

variable {S : Type (max u w)} [CommRing S] (g : K →+* S)

noncomputable abbrev changedFibre := fibreModule F ⋙ extend g

lemma μ_fibre_generator (X Y : C) (x : baseModule F X) (y : baseModule F Y) :
    (Functor.LaxMonoidal.μ (changedFibre F g) X Y).hom
      (onGenerator g (baseModule F X) x ⊗ₜ[S] onGenerator g (baseModule F Y) y) =
    onGenerator g (baseModule F (X ⊗ Y)) (tensorVec F x y) := by
  change ((extend g).map (Functor.LaxMonoidal.μ F X Y).hom).hom
    ((Functor.LaxMonoidal.μ (extend g) (baseModule F X) (baseModule F Y)).hom
      (onGenerator g (baseModule F X) x ⊗ₜ[S] onGenerator g (baseModule F Y) y)) = _
  rw [μ_extend_generator, extend_map_generator]
  rfl

lemma ε_fibre_one :
    (Functor.LaxMonoidal.ε (changedFibre F g)).hom 1 =
      onGenerator g (baseModule F (𝟙_ C)) (unitVec F) := by
  change ((extend g).map (Functor.LaxMonoidal.ε F).hom).hom
    ((Functor.LaxMonoidal.ε (extend g)).hom 1) = _
  rw [show (Functor.LaxMonoidal.ε (extend g)).hom 1 =
    onGenerator g (𝟙_ (ModuleCat.{max u w} K)) 1 from rfl, extend_map_generator]
  rfl

lemma evaluate_tensor (X Y : C) (a : baseModule F X →ₗ[K] K) (b : baseModule F Y →ₗ[K] K)
    (x : (changedFibre F g).obj X) (y : (changedFibre F g).obj Y) :
    (evaluate g (tensorDual F a b)).hom
      ((Functor.LaxMonoidal.μ (changedFibre F g) X Y).hom (x ⊗ₜ[S] y)) =
      (evaluate g a).hom x * (evaluate g b).hom y := by
  have h :
      Functor.LaxMonoidal.μ (changedFibre F g) X Y ≫ evaluate g (tensorDual F a b) =
      (evaluate g a ⊗ₘ evaluate g b) ≫ (λ_ (𝟙_ (ModuleCat.{max u w} S))).hom := by
    apply extend_tensor_hom_ext g (X := baseModule F X) (Y := baseModule F Y)
    intro v w
    change (evaluate g (tensorDual F a b)).hom
      ((Functor.LaxMonoidal.μ (changedFibre F g) X Y).hom
        (onGenerator g (baseModule F X) v ⊗ₜ[S] onGenerator g (baseModule F Y) w)) = _
    rw [μ_fibre_generator, evaluate_generator, tensorDual_tensorVec, map_mul]
    have hx := evaluate_generator g a v
    have hy := evaluate_generator g b w
    exact congrArg₂ (· * ·) hx.symm hy.symm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (x ⊗ₜ[S] y)

noncomputable def tensorFibreBasis (X Y : C) :
    Module.Basis (Fin (Module.finrank K (baseModule F X)) × Fin (Module.finrank K (baseModule F Y)))
      K (baseModule F (X ⊗ Y)) :=
  let a := Module.finBasis K (baseModule F X)
  let b := Module.finBasis K (baseModule F Y)
  let e := (forget₂ (FGModuleCat.{max u w} K) (ModuleCat.{max u w} K)).mapIso
    (Functor.Monoidal.μIso F X Y)
  (a.tensorProduct b).map e.toLinearEquiv

lemma tensorFibreBasis_apply (X Y : C) (i : Fin (Module.finrank K (baseModule F X)))
    (j : Fin (Module.finrank K (baseModule F Y))) :
    tensorFibreBasis F X Y (i, j) =
      tensorVec F (Module.finBasis K (baseModule F X) i) (Module.finBasis K (baseModule F Y) j) := by
  rw [tensorFibreBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
  rfl

lemma tensorFibreBasis_coord (X Y : C) (i : Fin (Module.finrank K (baseModule F X)))
    (j : Fin (Module.finrank K (baseModule F Y))) :
    (tensorFibreBasis F X Y).coord (i, j) =
      tensorDual F ((Module.finBasis K (baseModule F X)).coord i)
        ((Module.finBasis K (baseModule F Y)).coord j) := by
  classical
  apply (tensorFibreBasis F X Y).ext
  rintro ⟨i', j'⟩
  conv_rhs => rw [tensorFibreBasis_apply, tensorDual_tensorVec]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

lemma evaluate_tensor_separates (X Y : C) {x y : (changedFibre F g).obj (X ⊗ Y)}
    (h : ∀ (a : baseModule F X →ₗ[K] K) (b : baseModule F Y →ₗ[K] K),
      (evaluate g (tensorDual F a b)).hom x = (evaluate g (tensorDual F a b)).hom y) : x = y := by
  let c := tensorFibreBasis F X Y
  apply (baseBasis g (baseModule F (X ⊗ Y)) c).ext_elem
  rintro ⟨i, j⟩
  change (baseBasis g _ c).coord (i, j) x = (baseBasis g _ c).coord (i, j) y
  rw [← evaluate_coord, tensorFibreBasis_coord]
  exact h _ _

noncomputable def comparisonNat : changedFibre F (sourceMap F) ⟶ changedFibre F (targetMap F) where
  app := comparison F
  naturality _ _ h := comparison_naturality F h

lemma fibre_tensor_compatibility {S : Type (max u w)} [CommRing S]
    (s t : K →+* S)
    (m : ∀ X : C, (changedFibre F s).obj X ⟶ (changedFibre F t).obj X)
    (co : ∀ X : C, baseModule F X → (baseModule F X →ₗ[K] K) → S)
    (evm : ∀ X x a, (evaluate t a).hom ((m X).hom (onGenerator s (baseModule F X) x)) = co X x a)
    (mulco : ∀ (X Y : C) (x : baseModule F X) (y : baseModule F Y)
        (a : baseModule F X →ₗ[K] K) (b : baseModule F Y →ₗ[K] K),
      co (X ⊗ Y) (tensorVec F x y) (tensorDual F a b) = co X x a * co Y y b)
    (X Y : C) :
    Functor.LaxMonoidal.μ (changedFibre F s) X Y ≫ m (X ⊗ Y) =
      (m X ⊗ₘ m Y) ≫ Functor.LaxMonoidal.μ (changedFibre F t) X Y := by
  apply extend_tensor_hom_ext s (X := baseModule F X) (Y := baseModule F Y)
  intro x y
  let V := changedFibre F t
  let xₛ := onGenerator s (baseModule F X) x
  let yₛ := onGenerator s (baseModule F Y) y
  let xₜ : V.obj X := (m X).hom xₛ
  let yₜ : V.obj Y := (m Y).hom yₛ
  let l : V.obj (X ⊗ Y) :=
    (m (X ⊗ Y)).hom ((Functor.LaxMonoidal.μ (changedFibre F s) X Y).hom
      (xₛ ⊗ₜ[S] yₛ))
  let r : V.obj (X ⊗ Y) :=
    (Functor.LaxMonoidal.μ V X Y).hom (xₜ ⊗ₜ[S] yₜ)
  change l = r
  refine evaluate_tensor_separates F t X Y ?_
  intro a b
  let ev := evaluate t (tensorDual F a b)
  have hl : ev.hom l = co (X ⊗ Y) (tensorVec F x y) (tensorDual F a b) := by
    have h₁ : ev.hom l = ev.hom ((m (X ⊗ Y)).hom
        (onGenerator s (baseModule F (X ⊗ Y)) (tensorVec F x y))) :=
      congrArg (fun z : (changedFibre F s).obj (X ⊗ Y) => ev.hom ((m (X ⊗ Y)).hom z))
        (μ_fibre_generator F s X Y x y)
    rw [h₁]
    exact evm (X ⊗ Y) (tensorVec F x y) (tensorDual F a b)
  have hr : ev.hom r = co X x a * co Y y b := by
    exact (evaluate_tensor F t X Y a b xₜ yₜ).trans
      (congrArg₂ (· * ·) (evm X x a) (evm Y y b))
  exact hl.trans ((mulco X Y x y a b).trans hr.symm)

def TensorCompatibility {S : Type (max u w)} [CommRing S]
    (s t : K →+* S)
    (m : ∀ X : C, (changedFibre F s).obj X ⟶ (changedFibre F t).obj X) : Prop :=
  ∀ X Y, Functor.LaxMonoidal.μ (changedFibre F s) X Y ≫ m (X ⊗ Y) =
      (m X ⊗ₘ m Y) ≫ Functor.LaxMonoidal.μ (changedFibre F t) X Y

lemma comparison_tensor_coefficient (A B : C) (x : baseModule F A) (y : baseModule F B)
    (a : baseModule F A →ₗ[K] K) (b : baseModule F B →ₗ[K] K) :
    coeff F (A ⊗ B) (tensorVec F (X := A) (Y := B) x y) (tensorDual F (X := A) (Y := B) a b) = coeff F A x a * coeff F B y b :=
  (coeff_mul F (X := A) (Y := B) x y a b).symm

lemma comparison_tensor_rule {S : Type (max u w)} [CommRing S]
    (s t : K →+* S)
    (m : ∀ X : C, (changedFibre F s).obj X ⟶ (changedFibre F t).obj X)
    (co : ∀ X : C, baseModule F X → (baseModule F X →ₗ[K] K) → S)
    (evm : ∀ X x a, (evaluate t a).hom ((m X).hom (onGenerator s (baseModule F X) x)) = co X x a)
    (mulco : ∀ (X Y : C) (x : baseModule F X) (y : baseModule F Y)
        (a : baseModule F X →ₗ[K] K) (b : baseModule F Y →ₗ[K] K),
      co (X ⊗ Y) (tensorVec F x y) (tensorDual F a b) = co X x a * co Y y b) :
    TensorCompatibility F s t m :=
  fibre_tensor_compatibility F s t m co evm mulco

lemma comparison_tensor :
    TensorCompatibility F (sourceMap F) (targetMap F) (comparisonNat F).app := by
  refine comparison_tensor_rule F (sourceMap F) (targetMap F) (comparisonNat F).app
    (coeff F) ?_ (comparison_tensor_coefficient F)
  intro X x a
  change (evaluate (targetMap F) a).hom
    ((comparison F X).hom (onGenerator (sourceMap F) (baseModule F X) x)) = coeff F X x a
  exact comparison_evaluate F X x a

lemma comparison_unit :
    Functor.LaxMonoidal.ε (changedFibre F (sourceMap F)) ≫ comparison F (𝟙_ C) =
      Functor.LaxMonoidal.ε (changedFibre F (targetMap F)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let s := sourceMap F
  let t := targetMap F
  let V := changedFibre F t
  let l : V.obj (𝟙_ C) := (comparison F (𝟙_ C)).hom
    ((Functor.LaxMonoidal.ε (changedFibre F s)).hom (1 : CoeffSpace F))
  let r : V.obj (𝟙_ C) := (Functor.LaxMonoidal.ε V).hom (1 : CoeffSpace F)
  change l = r
  refine evaluate_separates t (X := baseModule F (𝟙_ C)) ?_
  intro a
  have hl : (evaluate t a).hom l = coeff F (𝟙_ C) (unitVec F) a := by
    have h : (evaluate t a).hom l = (evaluate t a).hom ((comparison F (𝟙_ C)).hom
        (onGenerator s (baseModule F (𝟙_ C)) (unitVec F))) :=
      congrArg (fun z : (changedFibre F s).obj (𝟙_ C) =>
        (evaluate t a).hom ((comparison F (𝟙_ C)).hom z)) (ε_fibre_one F s)
    rw [h]
    exact comparison_evaluate F (𝟙_ C) (unitVec F) a
  have hr : (evaluate t a).hom r = t (a (unitVec F)) :=
    (congrArg (evaluate t a).hom (ε_fibre_one F t)).trans
      (evaluate_generator t a (unitVec F))
  have ha : (a (unitVec F)) • unitDual F = a := by
    apply LinearMap.ext
    intro z
    conv_rhs => rw [unitVec_eq_smul F z]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have h₃ : coeff F (𝟙_ C) (unitVec F) a = t (a (unitVec F)) :=
    congrArg (coeff F (𝟙_ C) (unitVec F)) ha.symm
  exact hl.trans (h₃.trans hr.symm)

instance comparisonMonoidal : (comparisonNat F).IsMonoidal where
  tensor := fun X Y => comparison_tensor F X Y
  unit := comparison_unit F

end FibreTensor
end OMA.MO498243


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory TensorProduct

namespace OMA.MO498243

universe u v w z

variable {k : Type z} [Field k]

section Lift

variable {K S : Type w} [Field K] [CommRing S]

noncomputable abbrev Lift (s : K →+* S) : SmallVectors K ⥤ ModuleCat.{w} S :=
  (smallVectorsEquiv K).functor ⋙ forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K) ⋙ extend s

noncomputable instance forgetFG_braided :
    (forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K)).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

noncomputable instance lift_braided (s : K →+* S) : (Lift s).Braided := by
  unfold Lift
  infer_instance

instance lift_additive (s : K →+* S) : (Lift s).Additive :=
  (Lift s).additive_of_preserves_binary_products

noncomputable abbrev Ambient (k : Type z) (s t : K →+* S) := Gluing k (Lift s) (Lift t)

variable [Algebra k K] [Algebra k S] {s t : K →+* S}
  [(Lift s).Linear k] [(Lift t).Linear k]

noncomputable abbrev ambientFibre : Ambient k s t ⥤ FGModuleCat.{w} K :=
  Gluing.forget ⋙ (smallVectorsEquiv K).functor

instance ambientReflectsLimits :
    ReflectsFiniteLimits (Gluing.forget (k := k) (L := Lift s) (R := Lift t)) where
  reflects := by
    intro J _ _
    constructor
    intro P
    exact reflectsLimit_of_reflectsIsomorphisms P _

instance ambientReflectsColimits :
    ReflectsFiniteColimits (Gluing.forget (k := k) (L := Lift s) (R := Lift t)) where
  reflects := by
    intro J _ _
    constructor
    intro P
    exact reflectsColimit_of_reflectsIsomorphisms P _

end Lift

variable {k : Type z} [Field k] {K : Type (max u w)} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C]
  (H : C ⥤ SmallVectors K) [H.Additive] [H.Linear k] [H.Faithful]
  [H.Braided] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

noncomputable abbrev omega : C ⥤ FGModuleCat.{max u w} K :=
  H ⋙ (smallVectorsEquiv K).functor



variable {S : Type (max u w)} [CommRing S] [Algebra k S]
  {s t : K →+* S} [(Lift s).Linear k] [(Lift t).Linear k]

variable (k)

variable (α : changedFibre (omega H) s ⟶ changedFibre (omega H) t)
  [α.IsMonoidal] (hiso : ∀ X, IsIso (α.app X))

def Descent : Prop :=
  ∀ (X : C) (M : ModuleCat.{max u w} K) [Module.Finite K M]
    (m : M ⟶ baseModule (omega H) X)
    (j : (extend s).obj M ⟶ (extend t).obj M),
    (extend s).map m ≫ α.app X = j ≫ (extend t).map m →
    ∃ (Z : C) (f : Z ⟶ X), Mono f ∧ (linearMap (omega H) f).range = m.hom.range

noncomputable def embed : C ⥤ Ambient k s t where
  obj X :=
    letI := hiso X
    ⟨H.obj X, asIso (α.app X)⟩
  map f := ⟨H.map f, α.naturality f⟩
  map_id X := Subtype.ext (H.map_id X)
  map_comp f g := Subtype.ext (H.map_comp f g)

instance embed_faithful : (embed k H α hiso).Faithful where
  map_injective h := H.map_injective (congrArg Subtype.val h)

instance embed_additive : (embed k H α hiso).Additive where
  map_add := by intros; apply Subtype.ext; exact H.map_add

instance embed_linear : (embed k H α hiso).Linear k where
  map_smul := by
    intro X Y f a
    exact Subtype.ext (H.map_smul a f)

instance embed_preservesLimits : PreservesFiniteLimits (embed k H α hiso) := by
  let U : Ambient k s t ⥤ SmallVectors K := Gluing.forget
  haveI : PreservesFiniteLimits ((embed k H α hiso) ⋙ U) := by
    change PreservesFiniteLimits H
    infer_instance
  letI : ReflectsFiniteLimits U := ambientReflectsLimits (k := k) (s := s) (t := t)
  exact preservesFiniteLimits_of_reflects_of_preserves _ U

instance embed_preservesColimits : PreservesFiniteColimits (embed k H α hiso) := by
  let U : Ambient k s t ⥤ SmallVectors K := Gluing.forget
  haveI : PreservesFiniteColimits ((embed k H α hiso) ⋙ U) := by
    change PreservesFiniteColimits H
    infer_instance
  letI : ReflectsFiniteColimits U := ambientReflectsColimits (k := k) (s := s) (t := t)
  exact preservesFiniteColimits_of_reflects_of_preserves _ U

namespace Embedding

lemma image_lifts_mono (hd : Descent H α) {X : C} {Y : Ambient k s t} (i : Y ⟶ (embed k H α hiso).obj X) [Mono i] :
    ∃ (Z : C) (f : Z ⟶ X) (e : Y ≅ (embed k H α hiso).obj Z),
      i = e.hom ≫ (embed k H α hiso).map f := by
  let V := (smallVectorsEquiv K).functor
  let F := omega H
  let m := (V.map i.val).hom
  have hi : Mono m := inferInstanceAs
    (Mono ((ambientFibre (k := k) (s := s) (t := t) ⋙ forget₂ (FGModuleCat.{max u w} K) (ModuleCat.{max u w} K)).map i))
  have hcomp : (extend s).map m ≫ α.app X =
      Y.comparison.hom ≫ (extend t).map m :=
    Gluing.naturality i
  obtain ⟨Z, f, hf, hr⟩ := hd X _ m Y.comparison.hom hcomp
  let f₀ := (F.map f).hom
  have hmono : Mono f₀ := inferInstanceAs
    (Mono ((F ⋙ forget₂ (FGModuleCat.{max u w} K) (ModuleCat.{max u w} K)).map f))
  have hm := (ModuleCat.mono_iff_injective m).mp hi
  have hf₀ := (ModuleCat.mono_iff_injective f₀).mp hmono
  let eₘ := LinearEquiv.ofInjective m.hom hm
  let eₙ := LinearEquiv.ofInjective f₀.hom hf₀
  let e : (V.obj Y.obj) ≃ₗ[K] (F.obj Z) :=
    eₘ.trans ((LinearEquiv.ofEq _ _ hr.symm).trans eₙ.symm)
  let Q := V ⋙ forget₂ (FGModuleCat.{max u w} K) (ModuleCat.{max u w} K)
  let ff := Functor.FullyFaithful.ofFullyFaithful Q
  let e₀ : Y.obj ≅ H.obj Z := ff.preimageIso e.toModuleIso
  have he : e₀.hom ≫ H.map f = i.val := by
    apply Q.map_injective
    rw [Q.map_comp]
    have hQ : Q.map e₀.hom = e.toModuleIso.hom := ff.map_preimage _
    rw [hQ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f₀.hom (e x) = m.hom x
    have hh := eₙ.apply_symm_apply ((LinearEquiv.ofEq _ _ hr.symm) (eₘ x))
    exact congrArg Subtype.val hh
  have he' : (Lift s).map e₀.hom ≫ ((embed k H α hiso).obj Z).comparison.hom =
      Y.comparison.hom ≫ (Lift t).map e₀.hom := by
    let L := Lift s
    let R := Lift t
    let cZ : L.obj (H.obj Z) ⟶ R.obj (H.obj Z) := α.app Z
    let cX : L.obj (H.obj X) ⟶ R.obj (H.obj X) := α.app X
    let cY : L.obj Y.obj ⟶ R.obj Y.obj := Y.comparison.hom
    let m₀ : Y.obj ⟶ H.obj X := i.val
    have hf₀ : e₀.hom ≫ H.map f = m₀ := he
    have hc : L.map (H.map f) ≫ cX = cZ ≫ R.map (H.map f) := α.naturality f
    have hci : L.map m₀ ≫ cX = cY ≫ R.map m₀ := Gluing.naturality i
    have hmono₀ : Mono (R.map (H.map f)) := inferInstance
    change L.map e₀.hom ≫ cZ = cY ≫ R.map e₀.hom
    apply (cancel_mono (R.map (H.map f))).mp
    have hl : (L.map e₀.hom ≫ cZ) ≫ R.map (H.map f) = L.map m₀ ≫ cX := by
      rw [Category.assoc (L.map e₀.hom), ← hc, ← L.map_comp_assoc, hf₀]
    have hr : (cY ≫ R.map e₀.hom) ≫ R.map (H.map f) = cY ≫ R.map m₀ := by
      rw [Category.assoc cY, ← R.map_comp, hf₀]
    exact hl.trans (hci.trans hr.symm)
  exact ⟨Z, f, Gluing.isoOfIso e₀ he', Subtype.ext he.symm⟩

lemma embed_full (hd : Descent H α) : (embed k H α hiso).Full where
  map_surjective {X Y} g := by
    let E := embed k H α hiso
    let p := PreservesLimitPair.iso E X Y
    let i := Limits.prod.lift (𝟙 (E.obj X)) g ≫ p.inv
    have h₁ : i ≫ E.map (Limits.prod.fst : X ⨯ Y ⟶ X) = 𝟙 _ := by
      simp only [i, p, Category.assoc, PreservesLimitPair.iso_inv_fst]
      exact Limits.prod.lift_fst _ _
    have h₂ : i ≫ E.map (Limits.prod.snd : X ⨯ Y ⟶ Y) = g := by
      simp only [i, p, Category.assoc, PreservesLimitPair.iso_inv_snd, Limits.prod.lift_snd]
    have hi : Mono i := mono_of_mono_fac h₁
    obtain ⟨Z, f, e, he⟩ := image_lifts_mono k H α hiso hd i
    let f₁ := f ≫ (Limits.prod.fst : X ⨯ Y ⟶ X)
    let f₂ := f ≫ (Limits.prod.snd : X ⨯ Y ⟶ Y)
    have hmap₁ : e.hom ≫ E.map f₁ = 𝟙 _ := by
      rw [E.map_comp, ← Category.assoc, ← he, h₁]
    have hmap₂ : e.hom ≫ E.map f₂ = g := by
      rw [E.map_comp, ← Category.assoc, ← he, h₂]
    have he₁ : E.map f₁ = e.inv := by
      rw [← cancel_epi e.hom, hmap₁, Iso.hom_inv_id]
    have hm : Mono (E.map f₁) := by rw [he₁]; infer_instance
    have hp : Epi (E.map f₁) := by rw [he₁]; infer_instance
    haveI : IsIso f₁ := by
      haveI := E.mono_of_mono_map hm
      haveI := E.epi_of_epi_map hp
      exact isIso_of_mono_of_epi f₁
    refine ⟨inv f₁ ≫ f₂, ?_⟩
    have hi : E.map (inv f₁) = e.hom := by
      apply (cancel_mono (E.map f₁)).mp
      rw [← E.map_comp, IsIso.inv_hom_id, E.map_id, hmap₁]
    rw [E.map_comp, hi, hmap₂]

lemma embed_subobjects (hd : Descent H α) {X : C} {Y : Ambient k s t} (i : Y ⟶ (embed k H α hiso).obj X) [Mono i] :
    (embed k H α hiso).essImage Y := by
  obtain ⟨Z, _, e, _⟩ := image_lifts_mono k H α hiso hd i
  exact ⟨Z, ⟨e.symm⟩⟩

lemma embed_quotients (hd : Descent H α) {X : C} {Y : Ambient k s t} (p : (embed k H α hiso).obj X ⟶ Y) [Epi p] :
    (embed k H α hiso).essImage Y := by
  let E := embed k H α hiso
  obtain ⟨Z, f, e, he⟩ := image_lifts_mono k H α hiso hd (kernel.ι p)
  let c := Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
    (kernelIsKernel p)
  have hc : cokernel (kernel.ι p) ≅ Y :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p)) c
  have he' : kernel.ι p ≫ (Iso.refl (E.obj X)).hom = e.hom ≫ E.map f :=
    (Category.comp_id _).trans he
  exact ⟨cokernel f, ⟨PreservesCokernel.iso E f ≪≫
    (cokernel.mapIso (kernel.ι p) (E.map f) e (Iso.refl _) he').symm ≪≫ hc⟩⟩

end Embedding


section Tensor

open Functor.LaxMonoidal Functor.Monoidal

lemma embed_unit_comm :
    (Lift s).map (εIso H).hom ≫ ((embed k H α hiso).obj (𝟙_ C)).comparison.hom =
      (Gluing.tensorUnit (k := k) (L := Lift s) (R := Lift t)).comparison.hom ≫ (Lift t).map (εIso H).hom := by
  let L := Lift s
  let R := Lift t
  have h₀ : ε L ≫ L.map (ε H) ≫ α.app (𝟙_ C) =
      ε R ≫ R.map (ε H) := by
    simpa only [changedFibre, fibreModule, omega, L, R, Lift, comp_ε,
      Functor.comp_map, Functor.map_comp, Category.assoc] using NatTrans.IsMonoidal.unit (τ := α)
  apply (cancel_epi (ε L)).mp
  change ε L ≫ L.map (ε H) ≫ α.app (𝟙_ C) =
    ε L ≫ (Gluing.tensorUnit (k := k) (L := L) (R := R)).comparison.hom ≫ R.map (ε H)
  exact h₀.trans (by
    rw [← Category.assoc, Gluing.ε_tensorUnit (k := k) (L := L) (R := R)])

lemma embed_tensor_comm (X Y : C) :
    (Lift s).map (μIso H X Y).hom ≫ ((embed k H α hiso).obj (X ⊗ Y)).comparison.hom =
      (Gluing.tensorComparison ((embed k H α hiso).obj X) ((embed k H α hiso).obj Y)).hom ≫
        (Lift t).map (μIso H X Y).hom := by
  let L := Lift s
  let R := Lift t
  have h₀ : μ L (H.obj X) (H.obj Y) ≫ L.map (μ H X Y) ≫ α.app (X ⊗ Y) =
      (α.app X ⊗ₘ α.app Y) ≫
        μ R (H.obj X) (H.obj Y) ≫ R.map (μ H X Y) := by
    simpa only [changedFibre, fibreModule, omega, L, R, Lift, comp_μ,
      Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc] using
        NatTrans.IsMonoidal.tensor (τ := α) X Y
  apply (cancel_epi (μ L (H.obj X) (H.obj Y))).mp
  exact h₀.trans (Gluing.μ_tensorComparison_assoc ((embed k H α hiso).obj X)
    ((embed k H α hiso).obj Y) (R.map (μ H X Y))).symm

noncomputable def embedCore : (embed k H α hiso).CoreMonoidal where
  εIso := Gluing.isoOfIso (εIso H) (embed_unit_comm k H α hiso)
  μIso X Y := Gluing.isoOfIso (μIso H X Y) (embed_tensor_comm k H α hiso X Y)
  μIso_hom_natural_left f X := Subtype.ext (Functor.LaxMonoidal.μ_natural_left H f X)
  μIso_hom_natural_right X f := Subtype.ext (Functor.LaxMonoidal.μ_natural_right H X f)
  associativity X Y Z := Subtype.ext (Functor.LaxMonoidal.associativity H X Y Z)
  left_unitality X := Subtype.ext (Functor.LaxMonoidal.left_unitality H X)
  right_unitality X := Subtype.ext (Functor.LaxMonoidal.right_unitality H X)

noncomputable instance embed_monoidal : (embed k H α hiso).Monoidal :=
  (embedCore k H α hiso).toMonoidal

noncomputable instance embed_braided : (embed k H α hiso).Braided where
  braided X Y := Subtype.ext (Functor.Braided.braided (F := H) X Y)

end Tensor

end OMA.MO498243


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_mo_498243 OMA.MO498243
open scoped MonoidalCategory

namespace OMA.MO498243

universe u v w
variable {k : Type w} [Field k] {K : Type u} [Field K] [Algebra k K]

instance forgetFG_linear : (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).Linear k where
  map_smul := by intros; rfl

instance fgVectors_monoidalLinear : MonoidalLinear k (FGModuleCat.{u} K) where
  whiskerLeft_smul X {Y Z} a f :=
    MonoidalLinear.whiskerLeft_smul (R := K) X (algebraMap k K a) f
  smul_whiskerRight a {Y Z} f X :=
    MonoidalLinear.smul_whiskerRight (R := K) (algebraMap k K a) f X

lemma scalar_bijective_of_full {C : Type u} {D : Type v} [Category C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.Linear k] [F.Monoidal]
    (h : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C))) :
    Function.Bijective (fun a : k => a • 𝟙 (𝟙_ D)) := by
  let e := Functor.Monoidal.εIso F
  have he : Function.Bijective e.conj := e.conj.bijective
  have hmap : Function.Bijective (F.map (X := 𝟙_ C) (Y := 𝟙_ C)) :=
    ⟨F.map_injective, F.map_surjective⟩
  apply (he.of_comp_iff' _).mp
  have h' : e.conj ∘ (fun a : k => a • 𝟙 (𝟙_ D)) =
      F.map ∘ (fun a : k => a • 𝟙 (𝟙_ C)) := by
    funext a
    change e.inv ≫ (a • 𝟙 (𝟙_ D)) ≫ e.hom = F.map (a • 𝟙 (𝟙_ C))
    simp [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  rw [h']
  exact hmap.comp h

end OMA.MO498243

namespace OMA.MO498243

universe z

def HasHereditaryEmbedding
    (k : Type z) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] : Prop :=
  ∃ (D : Type (max u v z)) (_ : Category.{max u v z} D) (_ : Abelian D)
    (_ : Linear k D) (_ : MonoidalCategory D) (_ : SymmetricCategory D) (E : C ⥤ D),
    IsTannakian k D ∧ IsHereditary D ∧ IsTannakianEmbedding k E

theorem embedding_from_datum
    (k : Type z) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]
    (K S : Type (max u v z)) [Field K] [Algebra k K] [CommRing S] [Algebra k S]
    (s t : K →+* S) [(Lift s).Linear k] [(Lift t).Linear k]
    (H : C ⥤ SmallVectors K) [H.Additive] [H.Linear k] [H.Faithful] [H.Braided]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (α : changedFibre.{u, v, max v z} (omega.{u, v, max v z} H) s ⟶ changedFibre.{u, v, max v z} (omega.{u, v, max v z} H) t)
    [α.IsMonoidal] (hd : Descent.{u, v, max v z} H α)
    (hScalar : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C))) :
    HasHereditaryEmbedding k C := by
  let hIso (X : C) : IsIso (α.app X) := monoidalNat_app_isIso α X
  let E := embed.{u, v, max v z, z} k H α hIso
  letI : E.Full := Embedding.embed_full.{u, v, max v z, z} k H α hIso hd
  let D := Ambient k s t
  let U := ambientFibre (k := k) (s := s) (t := t)
  letI : MonoidalPreadditive D := monoidalPreadditive_of_functor U
  letI : MonoidalLinear k D := MonoidalLinear.ofFaithful k U
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      E, ?_, ?_, ?_⟩
  · refine ⟨⟨inferInstance⟩, ⟨inferInstance, inferInstance⟩,
      scalar_bijective_of_full E hScalar, ?_⟩
    refine ⟨K, inferInstance, inferInstance, U, inferInstance, ⟨inferInstance⟩,
      inferInstance, inferInstance, ?_⟩
    intro X Y a f
    exact U.map_smul a f
  · exact hereditary_of_splice (D := D) (Gluing.gluing_blend (k := k) (L := Lift s) (R := Lift t) (smallVectors_splitEpi K))
  · exact ⟨⟨Functor.FullyFaithful.ofFullyFaithful E⟩, inferInstance,
      ⟨inferInstance⟩, inferInstance, inferInstance, fun _ _ i _ =>
        Embedding.embed_subobjects.{u, v, max v z, z} k H α hIso hd i, fun _ _ p _ =>
        Embedding.embed_quotients.{u, v, max v z, z} k H α hIso hd p⟩

theorem embedding_from_fibre
    (k : Type z) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]
    (K : Type (max u v z)) [Field K] [Algebra k K]
    (F : C ⥤ FGModuleCat.{max u v z} K) [F.Additive] [F.Linear k] [F.Faithful]
    [F.Braided] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hScalar : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C))) :
    HasHereditaryEmbedding k C := by
  let H := F ⋙ (smallVectorsEquiv K).inverse
  let W := omega.{u, v, max v z} H
  letI : Algebra k (CoeffSpace W) := comparisonGroundAlgebra.{u, v, max v z, z} (k := k) W
  let s := sourceMap.{u, v, max v z} W
  let t := targetMap.{u, v, max v z} W
  have hLeft (a : k) : s (algebraMap k K a) = algebraMap k (CoeffSpace W) a := rfl
  have hW (X Y : C) (a : k) (f : X ⟶ Y) :
      W.map (a • f) = algebraMap k K a • W.map f :=
    W.map_smul (R := k) a f
  have hAgree (a : k) : s (algebraMap k K a) = t (algebraMap k K a) :=
    comparison_ground_agree.{u, v, max v z, z} W hW a
  have hRight (a : k) : t (algebraMap k K a) = algebraMap k (CoeffSpace W) a :=
    (hAgree a).symm.trans (hLeft a)
  letI : (extend s).Linear k := extend_linear s hLeft
  letI : (extend t).Linear k := extend_linear t hRight
  letI : (Lift s).Linear k := by unfold Lift; infer_instance
  letI : (Lift t).Linear k := by unfold Lift; infer_instance
  let α := comparisonNat.{u, v, max v z} W
  exact embedding_from_datum k C K (CoeffSpace W) s t H α
    (fun X M _ m j h => comparison_descend.{u, v, max v z} W m j h) hScalar

end OMA.MO498243

theorem OMA.solution : type_of% @OMA.S_mo_498243.main := by
  intro k _ C _ _ _ _ _ hC
  obtain ⟨⟨hRigid⟩, _, hScalar, hFibre⟩ := hC
  letI := hRigid
  obtain ⟨K, hK, hAlg, F, hFaith, ⟨hBraid⟩, hLim, hColim, hLinear⟩ := hFibre
  letI := hK
  letI := hAlg
  letI := hFaith
  letI := hBraid
  letI := hLim
  letI := hColim
  letI : F.Additive := F.additive_of_preserves_binary_products
  letI : F.Linear k := ⟨fun {X Y} f a => hLinear X Y a f⟩
  exact embedding_from_fibre k C K F hScalar
