import OMAStatements.S_mo_137323

-- Crux. For every commutative ring R, every field S, every ring homomorphism
-- g : R →+* S, and every t : R for which multiplication by t is injective,
-- form the cochain complex K in degrees 0, 1, and 2 with modules
-- R ⊕ R, (R / (t)) ⊕ R, and R / (t), and differentials
-- (a, b) ↦ (a mod t, t * b) and (a mod t, b) ↦ b mod t.
-- Then H⁰(S ⊗[R] K) is isomorphic to S, and whenever g(t) = 0,
-- the comparison S ⊗[R] H⁰(K) ⟶ H⁰(S ⊗[R] K) is zero.

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry ZeroObject
open OMA.S_mo_137323

namespace OMA.Mo137323
noncomputable section

def threeX {C : Type*} [Category C] [HasZeroObject C] (A B D : C) (j : ℤ) : C :=
  if j = 0 then A else if j = 1 then B else if j = 2 then D else 0

def three {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (hab : a ≫ b = 0) : CochainComplex C ℤ where
  X := threeX A B D
  d i j :=
    if h : i = 0 ∧ j = 1 then by
      obtain ⟨rfl, rfl⟩ := h
      exact a
    else if h : i = 1 ∧ j = 2 then by
      obtain ⟨rfl, rfl⟩ := h
      exact b
    else 0
  shape i j h := by
    dsimp
    split_ifs with h₁ h₂
    · obtain ⟨rfl, rfl⟩ := h₁
      exact (h rfl).elim
    · obtain ⟨rfl, rfl⟩ := h₂
      exact (h rfl).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h₁ : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h₁
      by_cases h : k = 2
      · subst k
        exact hab
      · simp [h]
    · by_cases h₂ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := h₂
        simp
      · simp [h₁, h₂]

lemma three_d01 {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (h : a ≫ b = 0) :
    (three a b h).d 0 1 = a := rfl

lemma three_d12 {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (h : a ≫ b = 0) :
    (three a b h).d 1 2 = b := rfl

def threeIso {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {A B D A' B' D' : C} {a : A ⟶ B} {b : B ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'}
    (h : a ≫ b = 0) (h' : a' ≫ b' = 0) (e₀ : A ≅ A') (e₁ : B ≅ B') (e₂ : D ≅ D')
    (h₁ : a ≫ e₁.hom = e₀.hom ≫ a') (h₂ : b ≫ e₂.hom = e₁.hom ≫ b') :
    three a b h ≅ three a' b' h' := by
  let e (j : ℤ) : (three a b h).X j ≅ (three a' b' h').X j := by
    by_cases h : j = 0
    · subst j; exact e₀
    by_cases h' : j = 1
    · subst j; exact e₁
    by_cases h'' : j = 2
    · subst j; exact e₂
    exact eqToIso (by simp [three, threeX, h, h', h''])
  refine HomologicalComplex.Hom.isoOfComponents e (fun i j _ => ?_)
  by_cases h₀₁ : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h₀₁
    exact h₁.symm
  by_cases h₁₂ : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h₁₂
    exact h₂.symm
  · simp [three, h₀₁, h₁₂]

def mapThreeIso {C D : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [Category D] [Preadditive D] [HasZeroObject D] (H : C ⥤ D) [H.PreservesZeroMorphisms]
    {A B T : C} (a : A ⟶ B) (b : B ⟶ T) (h : a ≫ b = 0) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (three a b h) ≅
      three (H.map a) (H.map b) (by rw [← H.map_comp, h, H.map_zero]) := by
  let e (j : ℤ) : ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (three a b h)).X j ≅
      (three (H.map a) (H.map b) (by rw [← H.map_comp, h, H.map_zero])).X j :=
    if hj : j = 0 then by subst j; exact Iso.refl _
    else if hj' : j = 1 then by subst j; exact Iso.refl _
    else if hj'' : j = 2 then by subst j; exact Iso.refl _
    else by
      simp only [Functor.mapHomologicalComplex_obj_X, three, threeX, if_neg hj, if_neg hj', if_neg hj'']
      exact (H.map_isZero (isZero_zero C)).isoZero
  refine HomologicalComplex.Hom.isoOfComponents e (fun i j _ => ?_)
  by_cases h₀₁ : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h₀₁
    simp only [e, dif_pos rfl, dif_neg (by decide : (1 : ℤ) ≠ 0), Iso.refl_hom,
      three_d01, Functor.mapHomologicalComplex_obj_d]
    change (𝟙 (H.obj A)) ≫ H.map a = H.map a ≫ (𝟙 (H.obj B))
    simp
  by_cases h₁₂ : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h₁₂
    simp only [e, dif_neg (by decide : (1 : ℤ) ≠ 0), dif_neg (by decide : (2 : ℤ) ≠ 0),
      dif_neg (by decide : (2 : ℤ) ≠ 1), dif_pos rfl, Iso.refl_hom,
      three_d12, Functor.mapHomologicalComplex_obj_d]
    change (𝟙 (H.obj B)) ≫ H.map b = H.map b ≫ (𝟙 (H.obj T))
    simp
  · simp only [Functor.mapHomologicalComplex_obj_d, three, dif_neg h₀₁, dif_neg h₁₂,
      H.map_zero, comp_zero, zero_comp]
    exact zero_comp.symm

section Abstract

variable {C : Type*} [Category C] [Abelian C] {A : C} (t : A ⟶ A)

def first : A ⊞ A ⟶ cokernel t ⊞ A := biprod.map (cokernel.π t) t

def second : cokernel t ⊞ A ⟶ cokernel t := biprod.snd ≫ cokernel.π t

def model : CochainComplex C ℤ := three (first t) (second t) (by
  simp [first, second, cokernel.condition])

def kerFirst [Mono t] : IsLimit (KernelFork.ofι (t ≫ biprod.inl) (f := first t) (by
    apply biprod.hom_ext <;> simp [first, cokernel.condition])) := by
  refine KernelFork.IsLimit.ofι' _ _ (fun k hk => ?_)
  have h₁ : (k ≫ biprod.fst) ≫ cokernel.π t = 0 := by
    simpa [first] using congrArg (fun f => f ≫ biprod.fst) hk
  have h₂ : (k ≫ biprod.snd) ≫ t = 0 := by
    simpa [first] using congrArg (fun f => f ≫ biprod.snd) hk
  have hz : k ≫ biprod.snd = 0 := (cancel_mono t).mp (by simpa using h₂)
  refine ⟨Abelian.monoLift _ _ h₁, ?_⟩
  apply biprod.hom_ext <;> simp [hz]

lemma exactMiddle [Mono t] : (ShortComplex.mk (first t) (second t) (by
    simp [first, second, cokernel.condition])).Exact := by
  let h : cokernel t ⊞ A ⟶ cokernel t ⊞ A := biprod.map (𝟙 _) t
  have hz : h ≫ second t = 0 := by
    apply biprod.hom_ext' <;> simp [h, second, cokernel.condition]
  letI : Mono h := by dsimp [h]; infer_instance
  let hk := KernelFork.IsLimit.ofι' h hz (fun k hzero => by
    have hs : (k ≫ biprod.snd) ≫ cokernel.π t = 0 := by simpa [second] using hzero
    refine ⟨biprod.lift (k ≫ biprod.fst) (Abelian.monoLift _ _ hs), ?_⟩
    apply biprod.hom_ext <;> simp [h])
  let S := ShortComplex.mk (first t) (second t) (by simp [first, second, cokernel.condition])
  change S.Exact
  rw [S.exact_iff_epi_toCycles]
  let e := S.isoCyclesOfIsLimit hk
  have he : biprod.map (cokernel.π t) (𝟙 A) ≫ e.hom = S.toCycles := by
    apply (cancel_mono S.iCycles).mp
    rw [Category.assoc, ShortComplex.isoCyclesOfIsLimit_hom_iCycles, S.toCycles_i]
    change _ ≫ h = first t
    apply biprod.hom_ext <;> simp [h, first]
  rw [← he]
  infer_instance

def kerAtZero (ht : t = 0) : IsLimit (KernelFork.ofι biprod.inr (f := first t) (by
    simp [first, ht])) := by
  letI : IsIso (cokernel.π t) := cokernel.π_of_zero ht
  refine KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨k ≫ biprod.snd, ?_⟩)
  have hz : k ≫ biprod.fst = 0 := (cancel_mono (cokernel.π t)).mp (by
    simpa [first] using congrArg (fun f => f ≫ biprod.fst) hk)
  apply biprod.hom_ext <;> simp [hz]

def kerAtUnit [IsIso t] : IsLimit (KernelFork.ofι biprod.inl (f := first t) (by
    simp [first, cokernel.π_of_epi])) := by
  refine KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨k ≫ biprod.fst, ?_⟩)
  have hz : k ≫ biprod.snd = 0 := (cancel_mono t).mp (by
    simpa [first] using congrArg (fun f => f ≫ biprod.snd) hk)
  apply biprod.hom_ext <;> simp [hz]

def mapModelIso {D : Type*} [Category D] [Abelian D]
    (H : C ⥤ D) [H.PreservesZeroMorphisms] [PreservesBinaryBiproducts H]
    [PreservesColimit (parallelPair t 0) H] :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (model t) ≅ model (H.map t) := by
  let e := PreservesCokernel.iso H t
  have he : H.map (cokernel.π t) ≫ e.hom = cokernel.π (H.map t) := by simp [e]
  refine mapThreeIso H _ _ _ ≪≫ threeIso _ _
    (H.mapBiprod _ _) (H.mapBiprod _ _ ≪≫ biprod.mapIso e (Iso.refl _)) e ?_ ?_
  · have hf : H.map (first t) ≫ H.map biprod.fst =
          H.map biprod.fst ≫ H.map (cokernel.π t) := by
      rw [← H.map_comp, first, biprod.map_fst, H.map_comp]
    have hs : H.map (first t) ≫ H.map biprod.snd =
          H.map biprod.snd ≫ H.map t := by
      rw [← H.map_comp, first, biprod.map_snd, H.map_comp]
    apply biprod.hom_ext
    · simp only [Iso.trans_hom, biprod.mapIso, Iso.refl_hom, Category.assoc,
        biprod.map_fst, biprod.map_fst_assoc, Functor.mapBiprod_hom,
        biprod.lift_fst_assoc, first]
      change H.map (first t) ≫ H.map biprod.fst ≫ e.hom = _
      rw [← Category.assoc, hf, Category.assoc, he]
    · simp only [Iso.trans_hom, biprod.mapIso, Iso.refl_hom, Category.assoc,
        biprod.map_snd, biprod.map_snd_assoc, Category.comp_id, Functor.mapBiprod_hom,
        biprod.lift_snd_assoc, biprod.lift_snd, first]
      exact hs
  · simp only [second, H.map_comp, Category.assoc, he, Iso.trans_hom,
      biprod.mapIso, Iso.refl_hom, biprod.map_snd_assoc, Category.id_comp,
      Functor.mapBiprod_hom, biprod.lift_snd_assoc]

def cyclesOfKernel {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) {j : ℤ} (hj : (ComplexShape.up ℤ).next 0 = j)
    {W : C} (k : W ⟶ K.X 0) (hk : k ≫ K.d 0 j = 0)
    (e : IsLimit (KernelFork.ofι k hk)) : K.cycles 0 ≅ W :=
  (K.cyclesIsKernel 0 j hj).conePointUniqueUpToIso e

lemma cyclesOfKernel_inv_comp {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) {j : ℤ} (hj : (ComplexShape.up ℤ).next 0 = j)
    {W : C} (k : W ⟶ K.X 0) (hk : k ≫ K.d 0 j = 0)
    (e : IsLimit (KernelFork.ofι k hk)) :
    (cyclesOfKernel K hj k hk e).inv ≫ K.iCycles 0 = k :=
  IsLimit.conePointUniqueUpToIso_inv_comp (K.cyclesIsKernel 0 j hj) e WalkingParallelPair.zero

def h0OfKernel {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) (h0 : K.d (-1) 0 = 0) {W : C} (k : W ⟶ K.X 0)
    (hk : k ≫ K.d 0 1 = 0) (e : IsLimit (KernelFork.ofι k hk)) : K.homology 0 ≅ W :=
  (K.isoHomologyπ (-1) 0 (by simp) h0).symm ≪≫ cyclesOfKernel K (by simp) k hk e

def modelH0 [Mono t] : (model t).homology 0 ≅ A :=
  h0OfKernel _ rfl (t ≫ biprod.inl) _ (kerFirst t)

def modelH0Zero (ht : t = 0) : (model t).homology 0 ≅ A :=
  h0OfKernel _ rfl biprod.inr _ (kerAtZero t ht)

def modelH0Unit [IsIso t] : (model t).homology 0 ≅ A :=
  h0OfKernel _ rfl biprod.inl _ (kerAtUnit t)

lemma modelHOther [Mono t] (j : ℤ) (hj : j ≠ 0) : IsZero ((model t).homology j) := by
  by_cases h₁ : j = 1
  · subst j
    apply HomologicalComplex.ExactAt.isZero_homology
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
    exact exactMiddle t
  by_cases h₂ : j = 2
  · subst j
    apply HomologicalComplex.ExactAt.isZero_homology
    rw [HomologicalComplex.exactAt_iff' _ 1 2 3 (by simp) (by simp)]
    let S := (model t).sc' 1 2 3
    have : Epi S.f := by
      change Epi (second t)
      dsimp [second]
      infer_instance
    exact (S.exact_iff_epi rfl).mpr inferInstance
  have hX : IsZero ((model t).X j) := by
    simpa [model, three, threeX, hj, h₁, h₂] using isZero_zero C
  exact ((HomologicalComplex.ExactAt.of_isZero hX).isZero_homology)

end Abstract
end
end OMA.Mo137323

namespace OMA.Mo137323

noncomputable section

universe u

abbrev unitSheaf (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def mult {R : Type u} [CommRing R] (s : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (s • LinearMap.id)

def sheafMult (X : Scheme.{u}) (s : Γ(X, ⊤)) : unitSheaf X ⟶ unitSheaf X :=
  { val :=
      { app := fun U => mult (R := Γ(X, U.unop)) (X.presheaf.map U.unop.leTop.op s)
        naturality := by
          intro U V i
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          change ∀ x : Γ(X, U.unop),
            X.presheaf.map V.unop.leTop.op s * (X.presheaf.map i).hom x =
              (X.presheaf.map i).hom (X.presheaf.map U.unop.leTop.op s * x)
          intro x
          rw [map_mul]
          congr 1
          exact congr($(X.presheaf.map_comp U.unop.leTop.op i).hom s) } }

lemma sheafMult_mono {X : Scheme.{u}} [IsIntegral X] {s : Γ(X, ⊤)} (hs : s ≠ 0) :
    Mono (sheafMult X s) := by
  constructor
  intro M a b hab
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let a' : Γ(X, V) := a.app V x
  let b' : Γ(X, V) := b.app V x
  let ev : (M ⟶ unitSheaf X) → Γ(X, V) := fun f => f.app V x
  have h := congrArg ev hab
  change (X.presheaf.map V.leTop.op s) * a' = (X.presheaf.map V.leTop.op s) * b' at h
  change a' = b'
  by_cases hV : Nonempty V
  · letI := hV
    exact mul_left_cancel₀ (fun hh => hs ((map_injective_of_isIntegral X V.leTop)
      (hh.trans (map_zero _).symm))) h
  · have hv : V = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      exact (hV ⟨⟨z, hz⟩⟩).elim
    subst V
    apply Subsingleton.elim (α := Γ(X, ⊥))

def sectionFunctor (X : Scheme.{u}) (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

def relativeAt (X : Scheme.{u}) (V : Set.Iic ((𝟙 X : X ⟶ X) ⁻¹ᵁ ⊤)) :
    X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  relativePresheaf (𝟙 X) ⊤ ⋙ (evaluation _ _).obj (op V)

def relativeTop (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  relativeAt X ⟨(𝟙 X : X ⟶ X) ⁻¹ᵁ ⊤, Set.mem_Iic.mpr le_rfl⟩

instance (X : Scheme.{u}) : (relativeTop X).PreservesZeroMorphisms := by
  unfold relativeTop relativeAt
  infer_instance

def relativeAtIso (X : Scheme.{u}) (V : Set.Iic ((𝟙 X : X ⟶ X) ⁻¹ᵁ ⊤))
    (hV : V.1 = ⊤) : relativeAt X V ≅ sectionFunctor X ⊤ := by
  obtain ⟨V, hle⟩ := V
  change V = ⊤ at hV
  subst V
  let g := ((𝟙 X : X ⟶ X).appLE ⊤ ⊤ hle).hom
  have h : g = RingHom.id Γ(X, ⊤) := by
    have he : (homOfLE hle).op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
    let ι : op (⊤ : X.Opens) ⟶ op ⊤ := (homOfLE hle).op
    change (𝟙 Γ(X, ⊤) ≫ X.presheaf.map ι).hom = RingHom.id Γ(X, ⊤)
    rw [show ι = 𝟙 _ from he]
    exact congrArg CommRingCat.Hom.hom ((Category.id_comp _).trans (X.presheaf.map_id _))
  change sectionFunctor X ⊤ ⋙ ModuleCat.restrictScalars g ≅ sectionFunctor X ⊤
  exact Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsId' g h) ≪≫ Functor.rightUnitor _

def relativeTopIso (X : Scheme.{u}) : relativeTop X ≅ sectionFunctor X ⊤ :=
  relativeAtIso X ⟨(𝟙 X : X ⟶ X) ⁻¹ᵁ ⊤, Set.mem_Iic.mpr le_rfl⟩ (by simp)

instance (X : Scheme.{u}) : PreservesFiniteLimits (sectionFunctor X ⊤) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation _ _))

instance (X : Scheme.{u}) : PreservesBinaryBiproducts (sectionFunctor X ⊤) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

lemma relativeTop_cech (X : Scheme.{u}) [IsAffine X]
    (c : AffineCoverOver (𝟙 X) ⊤) (F : CochainComplex X.Modules ℤ) :
    cechTotal (𝟙 X) ⊤ c F = ((relativeTop X).mapHomologicalComplex (ComplexShape.up ℤ)).obj F := by
  unfold cechTotal
  have h : IsAffineOpen ((𝟙 X : X ⟶ X) ⁻¹ᵁ (⊤ : X.Opens)) := by
    simpa using isAffineOpen_top X
  rw [if_pos h]
  rfl

def topCover (X : Scheme.{u}) [IsAffine X] : AffineCoverOver (𝟙 X) ⊤ where
  size := 1
  opens _ := ⟨(𝟙 X : X ⟶ X) ⁻¹ᵁ ⊤, Set.mem_Iic.mpr le_rfl⟩
  affine _ := by simpa using isAffineOpen_top X
  cover := by simp

lemma flat_unit (X : Scheme.{u}) : FlatOver (𝟙 X) (unitSheaf X) := by
  intro U hU V hV
  exact (𝟙 X : X ⟶ X).flat_appLE hU hV V.2

lemma flat_zero_obj {X : Scheme.{u}} {M : X.Modules} (h : IsZero M) : FlatOver (𝟙 X) M := by
  intro U _ V _
  have hz := ((relativePresheaf (𝟙 X) U) ⋙ (evaluation _ _).obj (op V)).map_isZero h
  haveI : Subsingleton (relativeSections (𝟙 X) U V M) := ModuleCat.isZero_iff_subsingleton.mp hz
  infer_instance

lemma flat_over_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : FlatOver (𝟙 X) N) : FlatOver (𝟙 X) M := by
  intro U hU V hV
  let H := relativePresheaf (𝟙 X) U ⋙ (evaluation _ _).obj (op V)
  letI : Module.Flat Γ(X, U) (H.obj N) := h U hU V hV
  exact Module.Flat.of_linearEquiv (H.mapIso e).toLinearEquiv

def pullbackEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackId _).symm ≪≫
      eqToIso (congrArg Scheme.Modules.pullback e.inv_hom_id.symm) ≪≫
      (Scheme.Modules.pullbackComp e.inv e.hom).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫
      eqToIso (congrArg Scheme.Modules.pullback e.hom_inv_id) ≪≫
      Scheme.Modules.pullbackId _)

def affineModuleFunctor {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    ModuleCat.{u} Γ(X, V) ⥤ V.toScheme.Modules :=
  tilde.functor _ ⋙ Scheme.Modules.pullback hV.isoSpec.hom

instance {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    (affineModuleFunctor hV).Full := by
  letI : (Scheme.Modules.pullback hV.isoSpec.hom).IsEquivalence :=
    (pullbackEquiv hV.isoSpec).isEquivalence_functor
  dsimp [affineModuleFunctor]
  infer_instance

instance {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    (affineModuleFunctor hV).IsLeftAdjoint := by
  dsimp [affineModuleFunctor]
  infer_instance

lemma coherent_unit (X : Scheme.{u}) : Coherent (unitSheaf X) := by
  intro V hV
  refine ⟨ModuleCat.of _ Γ(X, V), inferInstance, ⟨?_⟩⟩
  exact Scheme.Modules.restrictUnitIso V.ι ≪≫
    (Scheme.Modules.restrictUnitIso hV.isoSpec.hom).symm ≪≫
    (Scheme.Modules.restrictFunctor _).mapIso tildeSelf.symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app _

lemma coherent_zero (X : Scheme.{u}) : Coherent (0 : X.Modules) := by
  intro V hV
  let A := ModuleCat.of Γ(X, V) PUnit
  refine ⟨A, inferInstance, ⟨?_⟩⟩
  exact IsZero.iso ((Scheme.Modules.restrictFunctor V.ι).map_isZero (isZero_zero _))
    ((affineModuleFunctor hV).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr inferInstance))

lemma coherent_cokernel {X : Scheme.{u}} {M N : X.Modules} (d : M ⟶ N)
    (hM : Coherent M) (hN : Coherent N) : Coherent (cokernel d) := by
  intro V hV
  obtain ⟨A, _, ⟨eA'⟩⟩ := hM V hV
  obtain ⟨B, hB, ⟨eB'⟩⟩ := hN V hV
  let S := Scheme.Modules.restrictFunctor V.ι
  let T := affineModuleFunctor hV
  let eA : S.obj M ≅ T.obj A := eA'
  let eB : S.obj N ≅ T.obj B := eB'
  let d' := T.preimage (eA.inv ≫ S.map d ≫ eB.hom)
  refine ⟨cokernel d', ?_, ⟨?_⟩⟩
  · letI := hB
    exact Module.Finite.of_surjective (cokernel.π d').hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  · exact PreservesCokernel.iso S d ≪≫
      cokernel.mapIso (S.map d) (T.map d') eA eB (by simp [d']) ≪≫
      (PreservesCokernel.iso T d').symm

lemma coherent_biprod {X : Scheme.{u}} {M N : X.Modules} (hM : Coherent M) (hN : Coherent N) :
    Coherent (M ⊞ N) := by
  intro V hV
  obtain ⟨A, hA, ⟨eA'⟩⟩ := hM V hV
  obtain ⟨B, hB, ⟨eB'⟩⟩ := hN V hV
  let S := Scheme.Modules.restrictFunctor V.ι
  let T := affineModuleFunctor hV
  letI : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let eA : S.obj M ≅ T.obj A := eA'
  let eB : S.obj N ≅ T.obj B := eB'
  letI := hA
  letI := hB
  refine ⟨ModuleCat.of _ (A × B), inferInstance, ⟨?_⟩⟩
  exact S.mapBiprod _ _ ≪≫ biprod.mapIso eA eB ≪≫ (T.mapBiprod _ _).symm ≪≫
    T.mapIso (ModuleCat.biprodIsoProd A B)

lemma sectionFunctor_mult (X : Scheme.{u}) (s : Γ(X, ⊤)) :
    (sectionFunctor X ⊤).map (sheafMult X s) = mult s := by
  change mult ((X.presheaf.map (⊤ : X.Opens).leTop.op) s) = mult s
  have he : (⊤ : X.Opens).leTop.op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  have hi : X.presheaf.map (⊤ : X.Opens).leTop.op = 𝟙 Γ(X, ⊤) :=
    (congrArg X.presheaf.map he).trans (X.presheaf.map_id _)
  exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ(X, ⊤) => mult (f s)) hi

section Spectrum

variable (R : CommRingCat.{u})

def gammaRestriction :
    ModuleCat.{u} Γ(Spec R, ⊤) ≌ ModuleCat.{u} R :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv

def gammaRestrictionIso :
    sectionFunctor (Spec R) ⊤ ⋙ (gammaRestriction R).functor ≅ moduleSpecΓFunctor (R := R) := by
  let P := sectionFunctor (Spec R) ⊤ ⋙ (gammaRestriction R).functor
  let G := moduleSpecΓFunctor (R := R)
  let e (M : (Spec R).Modules) : P.obj M ≅ G.obj M := by
    let E : P.obj M ≃+ G.obj M := AddEquiv.refl _
    let L : P.obj M ≃ₗ[R] G.obj M := E.toLinearEquiv (fun r x => by
      let z : Γ(M, (⊤ : (Spec R).Opens)) := x
      let a : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv r
      change a • z = (Spec R).presheaf.map (⊤ : (Spec R).Opens).leTop.op a • z
      have he : (⊤ : (Spec R).Opens).leTop.op = 𝟙 (op (⊤ : (Spec R).Opens)) := Subsingleton.elim _ _
      have hi : (Spec R).presheaf.map (⊤ : (Spec R).Opens).leTop.op = 𝟙 Γ(Spec R, ⊤) :=
        (congrArg (Spec R).presheaf.map he).trans ((Spec R).presheaf.map_id _)
      exact congrArg (fun f : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => f a • z) hi.symm)
    exact L.toModuleIso
  refine NatIso.ofComponents e (fun f => ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

set_option maxHeartbeats 800000 in
lemma sectionFunctor_preserves_cokernel {s : Γ(Spec R, ⊤)} :
    PreservesColimit (parallelPair (sheafMult (Spec R) s) 0) (sectionFunctor (Spec R) ⊤) := by
  let L := tilde.functor R
  let G := moduleSpecΓFunctor (R := R)
  let A := ModuleCat.of R R
  let t : L.obj A ⟶ L.obj A := sheafMult (Spec R) s
  let t' : A ⟶ A := L.preimage t
  let D := parallelPair t' 0
  letI : PreservesColimit D (L ⋙ G) := preservesColimit_of_natIso D tilde.toTildeΓNatIso
  have hd : PreservesColimit (D ⋙ L) G :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit D))
      (isColimitOfPreserves (L ⋙ G) (colimit.isColimit D))
  let e : (D ⋙ L) ≅ parallelPair t 0 := by
    have e' := diagramIsoParallelPair (D ⋙ L)
    change (D ⋙ L) ≅ parallelPair (L.map t') (L.map (0 : _ ⟶ _)) at e'
    rw [L.map_zero] at e'
    have hh : L.map t' = t := L.map_preimage (X := A) (Y := A) t
    rw [hh] at e'
    exact e'
  letI : PreservesColimit (parallelPair t 0) G := preservesColimit_of_iso_diagram G e
  let J := (gammaRestriction R).functor
  letI : J.IsEquivalence := (gammaRestriction R).isEquivalence_functor
  letI : PreservesColimit (parallelPair t 0) (sectionFunctor (Spec R) ⊤ ⋙ J) :=
    preservesColimit_of_natIso _ (gammaRestrictionIso R).symm
  change PreservesColimit (parallelPair t 0) (sectionFunctor (Spec R) ⊤)
  exact preservesColimit_of_reflects_of_preserves (K := parallelPair t 0)
    (F := sectionFunctor (Spec R) ⊤) (G := J)

end Spectrum

end

end OMA.Mo137323
namespace OMA.Mo137323

noncomputable section

open scoped TensorProduct ChangeOfRings

universe u

def extendRegular {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) :
    (ModuleCat.extendScalars g).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  letI : Algebra R S := g.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

lemma extend_mult {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (s : R) :
    (ModuleCat.extendScalars g).map (mult s) ≫ (extendRegular g).hom =
      (extendRegular g).hom ≫ mult (g s) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  letI : Algebra R S := g.toAlgebra
  change TensorProduct.AlgebraTensorModule.rid R S S ((1 : S) ⊗ₜ[R] (s * (x : R))) =
    g s * TensorProduct.AlgebraTensorModule.rid R S S ((1 : S) ⊗ₜ[R] (x : R))
  simp only [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, mul_one, map_mul]

lemma extend_mult_zero {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (s : R)
    (hs : g s = 0) : (ModuleCat.extendScalars g).map (mult s) = 0 := by
  apply (cancel_mono (extendRegular g).hom).mp
  rw [extend_mult, hs]
  simp [mult]

lemma mult_iso {S : Type u} [Field S] (s : S) (hs : s ≠ 0) : IsIso (mult s) := by
  refine ⟨⟨mult s⁻¹, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change s⁻¹ * (s * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change s * (s⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

lemma extend_mult_iso {R S : Type u} [CommRing R] [Field S] (g : R →+* S) (s : R)
    (hs : g s ≠ 0) : IsIso ((ModuleCat.extendScalars g).map (mult s)) := by
  let e := extendRegular g
  have h : (ModuleCat.extendScalars g).map (mult s) = e.hom ≫ mult (g s) ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simpa [e] using extend_mult g s
  letI := mult_iso (g s) hs
  rw [h]
  infer_instance

def specializedH0 {R S : Type u} [CommRing R] [Field S] (g : R →+* S) (s : R)
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ model (mult s)) :
    (((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology 0 ≅
      ModuleCat.of S S := by
  let E := ModuleCat.extendScalars g
  let P := E.mapHomologicalComplex (ComplexShape.up ℤ)
  letI : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let e' := (HomologicalComplex.homologyFunctor _ _ 0).mapIso
    (P.mapIso e ≪≫ mapModelIso (mult s) E)
  refine e' ≪≫ ?_ ≪≫ extendRegular g
  by_cases h : g s = 0
  · exact modelH0Zero _ (extend_mult_zero g s h)
  · letI := extend_mult_iso g s h
    exact modelH0Unit _

lemma specialized_rank {R S : Type u} [CommRing R] [Field S] (g : R →+* S) (s : R)
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ model (mult s)) :
    Module.rank S (((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
      |>.homology 0) = 1 :=
  (specializedH0 g s e).toLinearEquiv.rank_eq.trans (Module.rank_self S)

lemma comparison_zero_of_map_iCycles_zero {R S : Type u} [CommRing R] [CommRing S]
    (g : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (h : (ModuleCat.extendScalars g).map (K.iCycles i) = 0) : comparison g K i = 0 := by
  let E := ModuleCat.extendScalars g
  let G := ModuleCat.restrictScalars g
  let adj := ModuleCat.extendRestrictScalarsAdj g
  let L := (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let α : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
    { f := fun j ↦ adj.unit.app (K.X j)
      comm' := fun j l _ ↦ (adj.unit.naturality (K.d j l)).symm }
  have hz : HomologicalComplex.cyclesMap α i = 0 := by
    apply (cancel_mono (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).iCycles i)).mp
    rw [HomologicalComplex.cyclesMap_i, zero_comp]
    change K.iCycles i ≫ adj.unit.app (K.X i) = 0
    have hn := adj.unit.naturality (K.iCycles i)
    change K.iCycles i ≫ adj.unit.app (K.X i) =
      adj.unit.app (K.cycles i) ≫ G.map ((ModuleCat.extendScalars g).map (K.iCycles i)) at hn
    rw [hn, h, G.map_zero, comp_zero]
  have hh : HomologicalComplex.homologyMap α i = 0 := by
    apply (cancel_epi (K.homologyπ i)).mp
    rw [HomologicalComplex.homologyπ_naturality, hz, zero_comp, comp_zero]
  let β : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology i ⟶ G.obj (L.homology i) :=
    (ShortComplex.homologyFunctorIso G).hom.app ((HomologicalComplex.shortComplexFunctor _ _ i).obj L)
  apply (adj.homEquiv _ _).injective
  change (adj.homEquiv _ _) ((adj.homEquiv _ _).symm
    (HomologicalComplex.homologyMap α i ≫ β)) = (adj.homEquiv _ _) 0
  rw [Equiv.apply_symm_apply, hh, zero_comp, Adjunction.homEquiv_unit, G.map_zero, comp_zero]

lemma specializedComparisonZero {R S : Type u} [CommRing R] [Field S]
    (g : R →+* S) (s : R) [Mono (mult s)]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ model (mult s)) (hs : g s = 0) :
    comparison g K 0 = 0 := by
  let E := ModuleCat.extendScalars g
  let I := model (mult s)
  let c := cyclesOfKernel I (by simp : (ComplexShape.up ℤ).next 0 = 1)
    (mult s ≫ biprod.inl) _ (kerFirst (mult s))
  have hc : c.inv ≫ I.iCycles 0 = mult s ≫ biprod.inl :=
    cyclesOfKernel_inv_comp I _ _ _ _
  have hi : E.map (I.iCycles 0) = 0 := by
    apply (cancel_epi (E.map c.inv)).mp
    rw [← E.map_comp, hc]
    change E.map (mult s ≫ biprod.inl : ModuleCat.of R R ⟶ ModuleCat.of R R ⊞ ModuleCat.of R R) = _
    rw [E.map_comp, extend_mult_zero g s hs, zero_comp, comp_zero]
    rfl
  apply comparison_zero_of_map_iCycles_zero
  change E.map (K.iCycles 0) = 0
  let j : K.X 0 ⟶ I.X 0 := ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).mapIso e).hom
  letI : IsIso j := ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).mapIso e).isIso_hom
  apply (cancel_mono (E.map j)).mp
  rw [← E.map_comp, zero_comp]
  change E.map (K.iCycles 0 ≫ e.hom.f 0) = 0
  rw [← HomologicalComplex.cyclesMap_i, E.map_comp, hi, comp_zero]

lemma comparison_not_iso {R S : Type u} [CommRing R] [Field S]
    (g : R →+* S) (s : R) [Mono (mult s)]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ model (mult s)) (hs : g s = 0) :
    ¬ IsIso (comparison g K 0) := by
  intro h
  let h₀ := specializedH0 g s e
  have hzero : 𝟙 (ModuleCat.of S S) = 0 := by
    have hh := IsIso.inv_hom_id (comparison g K 0)
    have hz : inv (comparison g K 0) ≫ comparison g K 0 = 0 :=
      (congrArg (fun a => inv (comparison g K 0) ≫ a) (specializedComparisonZero g s e hs)).trans comp_zero
    rw [hz] at hh
    rw [← h₀.inv_hom_id, ← Category.id_comp h₀.hom, ← hh, zero_comp, comp_zero]
  exact (zero_ne_one (α := S)) (by
    simpa using congrArg (fun f : ModuleCat.of S S ⟶ _ => f (1 : S)) hzero.symm)

end

end OMA.Mo137323
namespace OMA.Mo137323

noncomputable section

universe u

lemma mult_mono {R : Type u} [CommRing R] [IsDomain R] {s : R} (hs : s ≠ 0) :
    Mono (mult s) := by
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  exact mul_left_cancel₀ hs hab

def cechModelIso (R : CommRingCat.{u}) (s : Γ(Spec R, ⊤))
    (c : AffineCoverOver (𝟙 (Spec R)) ⊤) :
    cechTotal (𝟙 (Spec R)) ⊤ c (model (sheafMult (Spec R) s)) ≅ model (mult s) := by
  let X := Spec R
  let t := sheafMult X s
  let H := sectionFunctor X ⊤
  letI : PreservesColimit (parallelPair t 0) H := sectionFunctor_preserves_cokernel R
  rw [relativeTop_cech]
  exact (NatIso.mapHomologicalComplex (relativeTopIso X) (ComplexShape.up ℤ)).app (model t) ≪≫
    mapModelIso t H ≪≫ eqToIso (congrArg model (sectionFunctor_mult X s))

def origin (k : Type u) [Field k] : Spec (CommRingCat.of (Polynomial k)) :=
  PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) (⊥ : PrimeSpectrum k)

lemma eval_origin {k : Type u} [Field k] :
    (Spec (CommRingCat.of (Polynomial k))).Γevaluation (origin k)
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv (Polynomial.X : Polynomial k)) = 0 := by
  let R := CommRingCat.of (Polynomial k)
  let X := Spec R
  apply (Scheme.evaluation_eq_zero_iff_notMem_basicOpen X (U := ⊤) (origin k) trivial _).mpr
  rw [basicOpen_eq_of_affine]
  intro h
  apply (PrimeSpectrum.mem_basicOpen (Polynomial.X : Polynomial k)
    (show PrimeSpectrum (Polynomial k) from origin k)).mp h
  change Polynomial.evalRingHom (0 : k) Polynomial.X ∈ (⊥ : Ideal k)
  simp

lemma model_bounded {X : Scheme.{u}} (s : Γ(X, ⊤)) :
    ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j → IsZero ((model (sheafMult X s)).X j) := by
  refine ⟨0, 2, fun j hj => ?_⟩
  rw [show (model (sheafMult X s)).X j = 0 by
    simp [model, three, threeX, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]]
  exact isZero_zero _

lemma model_coherent (X : Scheme.{u}) (s : Γ(X, ⊤)) (j : ℤ) :
    Coherent ((model (sheafMult X s)).X j) := by
  have hu := coherent_unit X
  have hc := coherent_cokernel (sheafMult X s) hu hu
  by_cases h₀ : j = 0
  · subst j
    exact coherent_biprod hu hu
  by_cases h₁ : j = 1
  · subst j
    exact coherent_biprod hc hu
  by_cases h₂ : j = 2
  · subst j
    exact hc
  simpa [model, three, threeX, h₀, h₁, h₂] using coherent_zero X

lemma model_flat {X : Scheme.{u}} [IsIntegral X] {s : Γ(X, ⊤)} (hs : s ≠ 0) (j : ℤ) :
    FlatOver (𝟙 X) ((model (sheafMult X s)).homology j) := by
  letI := sheafMult_mono hs
  by_cases h : j = 0
  · subst j
    exact flat_over_iso (modelH0 (sheafMult X s)) (flat_unit X)
  · exact flat_zero_obj (modelHOther (sheafMult X s) j h)

end
end OMA.Mo137323

open OMA.Mo137323

set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137323.main) := by
  intro h
  let k := ULift.{_} ℚ
  let R := CommRingCat.of (Polynomial k)
  let X := Spec R
  let p : X ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  letI : LocallyOfFiniteType p := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : IsIntegral X := inferInstanceAs (IsIntegral (Spec R))
  letI : IsAffine X := inferInstanceAs (IsAffine (Spec R))
  letI : IsSeparated p := IsSeparated.of_isAffineHom p
  letI : CompactSpace X := inferInstance
  let s : Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv (Polynomial.X : Polynomial k)
  have hs : s ≠ 0 := by
    intro he
    apply Polynomial.X_ne_zero (R := k)
    exact (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.injective (he.trans (map_zero _).symm)
  let F := model (sheafMult X s)
  let c := topCover X
  let K := cechTotal (𝟙 X) ⊤ c F
  let e : K ≅ model (mult s) := cechModelIso R s c
  have hconstant : ∃ d : Cardinal, ∀ (y : X), ∃ (U : X.Opens) (hy : y ∈ U)
      (_ : IsAffineOpen U) (c : AffineCoverOver (𝟙 X) U),
      Module.rank (X.residueField y) ((fiberComplex (𝟙 X) U y hy c F).homology 0) = d := by
    refine ⟨1, fun y => ⟨⊤, trivial, isAffineOpen_top X, c, ?_⟩⟩
    exact specialized_rank (X.Γevaluation y).hom s e
  have hi := h k X X p p (𝟙 X) (Category.id_comp p) F
    (model_bounded s) (model_coherent X s) (model_flat hs) 0 hconstant
  let y : X := origin k
  let r := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  letI : IsDomain Γ(X, ⊤) := r.injective.isDomain r
  letI : Mono (mult s) := mult_mono hs
  exact comparison_not_iso (X.Γevaluation y).hom s e (eval_origin (k := k))
    (hi y ⊤ trivial (isAffineOpen_top X) c)
