import OMAStatements.S_mo_335890
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.Algebra.Module.ULift

/-
Crux. For all fields k₁ and k₂, preadditive categories B, C₀, D and S₀
with D linear over k₂ and S₀ linear over k₁, additive equivalences
F : B ⥤ C₀ and equivalences G : D ⥤ S₀, exact structures E on C₀,
functors Q : C₀ ⥤ S₀, and autoequivalences T₀ of S₀ and T of D,
take any s : IsStableSuspension (k := k₁) E Q T₀, any proof that
T.functor is k₂-linear, and any natural isomorphism
τ : G ⋙ T₀.functor ≅ T.functor ⋙ G. Then T presents a stable
suspension for the pullback exact structure on B and the quotient
functor F ⋙ Q ⋙ G.asEquivalence.inverse.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_335890

namespace OMA.Mo335890

noncomputable section

private abbrev V := ModuleCat.{0} ℚ

private def shape : ComplexShape Bool where
  Rel i j := j = !i
  next_eq a b := a.trans b.symm
  prev_eq := by decide

private abbrev A := HomologicalComplex V shape

private def balanced : ObjectProperty A := fun X =>
  (∀ i, FiniteDimensional ℚ (X.X i)) ∧
    Module.finrank ℚ (X.X false) = Module.finrank ℚ (X.X true)

private abbrev C := balanced.FullSubcategory

private instance : Preadditive (V × V) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (_ × _))
  add_comp _ _ _ f g h := Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g h := Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _)

private instance : Linear ℚ (V × V) where
  homModule _ _ := inferInstanceAs (Module ℚ (_ × _))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ r f g := Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

private def stableDim : ObjectProperty (V × V) := fun X =>
  FiniteDimensional ℚ X.1 ∧ FiniteDimensional ℚ X.2 ∧
    Module.finrank ℚ X.1 = Module.finrank ℚ X.2

private abbrev S := stableDim.FullSubcategory

private def flip : S ⥤ S where
  obj X := ⟨(X.obj.2, X.obj.1), X.property.2.1, X.property.1, X.property.2.2.symm⟩
  map f := ObjectProperty.homMk (f.hom.2, f.hom.1)

private def swap : S ≌ S where
  functor := flip
  inverse := flip
  unitIso := NatIso.ofComponents (fun X => stableDim.isoMk (Iso.refl X.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    change f.hom ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.hom
    simp)
  counitIso := NatIso.ofComponents (fun X => stableDim.isoMk (Iso.refl X.obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    change f.hom ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.hom
    simp)
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    exact Category.id_comp _

private instance : flip.Linear ℚ where
  map_smul := by intros; rfl

private def homPair (X Y : S) :
    (X ⟶ Y) ≃ₗ[ℚ] ((X.obj.1 →ₗ[ℚ] Y.obj.1) × (X.obj.2 →ₗ[ℚ] Y.obj.2)) :=
  InducedCategory.homLinearEquiv.trans
    (ModuleCat.homLinearEquiv.prodCongr ModuleCat.homLinearEquiv)

private instance stableFinite (X Y : S) : FiniteDimensional ℚ (X ⟶ Y) := by
  haveI := X.property.1
  haveI := X.property.2.1
  haveI := Y.property.1
  haveI := Y.property.2.1
  exact (homPair X Y).symm.finiteDimensional

private lemma stableRank (X Y : S) :
    Module.finrank ℚ (X ⟶ Y) =
      Module.finrank ℚ (Y ⟶ swap.functor.obj X) := by
  haveI := X.property.1
  haveI := X.property.2.1
  haveI := Y.property.1
  haveI := Y.property.2.1
  change Module.finrank ℚ (X ⟶ Y) = Module.finrank ℚ (Y ⟶ flip.obj X)
  rw [(homPair X Y).finrank_eq, (homPair Y (flip.obj X)).finrank_eq]
  change Module.finrank ℚ ((X.obj.1 →ₗ[ℚ] Y.obj.1) × (X.obj.2 →ₗ[ℚ] Y.obj.2)) =
    Module.finrank ℚ ((Y.obj.1 →ₗ[ℚ] X.obj.2) × (Y.obj.2 →ₗ[ℚ] X.obj.1))
  simp only [Module.finrank_prod, Module.finrank_linearMap]
  rw [X.property.2.2, Y.property.2.2]
  ac_rfl

private abbrev dN (X : A) (i : Bool) := X.d i (!i)

private lemma dNN (X : A) (i : Bool) : dN X i ≫ X.d (!i) i = 0 :=
  X.d_comp_d _ _ _

private lemma dDiag (X : A) (i : Bool) : X.d i i = 0 :=
  X.shape _ _ (by change ¬ i = !i; cases i <;> decide)

private def mkComplex (U : Bool → V) (d : ∀ i, U i ⟶ U (!i))
    (w : d false ≫ d true = 0) (w' : d true ≫ d false = 0) : A where
  X := U
  d
    | false, true => d false
    | true, false => d true
    | _, _ => 0
  shape := by
    rintro (f | t) (f' | t') h
    all_goals first | rfl | exact False.elim (h rfl)
  d_comp_d' := by
    rintro (f | t) (f' | t') (f'' | t'') _ _
    all_goals first | exact w | exact w' | simp

private def mkMap {X Y : A} (f : ∀ i, X.X i ⟶ Y.X i)
    (comm : ∀ i, f i ≫ dN Y i = dN X i ≫ f (!i)) : X ⟶ Y where
  f := f
  comm' := by
    intro i j h
    change j = !i at h
    subst j
    exact comm i

private def pure (U : Bool → V) : A :=
  mkComplex U (fun _ => 0) (by simp) (by simp)

@[simp] private lemma pure_d (U : Bool → V) (i j : Bool) : (pure U).d i j = 0 := by
  cases i <;> cases j <;> rfl

private abbrev diskTerm (U : Bool → V) (i : Bool) :=
  ModuleCat.of ℚ (U i × U (!i))

private def diskDiff (U : Bool → V) (i : Bool) :
    diskTerm U i ⟶ diskTerm U (!i) := by
  cases i
  · exact ModuleCat.ofHom ((0 : (U false × U true) →ₗ[ℚ] U true).prod
      (LinearMap.fst ℚ (U false) (U true)))
  · exact ModuleCat.ofHom ((0 : (U true × U false) →ₗ[ℚ] U false).prod
      (LinearMap.fst ℚ (U true) (U false)))

private def disk (U : Bool → V) : A :=
  mkComplex (diskTerm U) (diskDiff U)
    (by ext x <;> rfl) (by ext x <;> rfl)

@[simp] private lemma disk_d_apply (U : Bool → V) (i : Bool) (x : (disk U).X i) :
    dN (disk U) i x = (0, cast (by cases i <;> rfl) x.1) := by
  cases i <;> rfl

private lemma disk_balanced (U : Bool → V) (h : ∀ i, FiniteDimensional ℚ (U i)) :
    balanced (disk U) := by
  haveI := h false
  haveI := h true
  constructor
  · intro i
    cases i
    · exact inferInstanceAs (FiniteDimensional ℚ (U false × U true))
    · exact inferInstanceAs (FiniteDimensional ℚ (U true × U false))
  · change Module.finrank ℚ (U false × U true) = Module.finrank ℚ (U true × U false)
    simp only [Module.finrank_prod]
    omega

private def diskObj (X : C) : C := ⟨disk X.obj.X, disk_balanced _ X.property.1⟩

private def swapComplex (X : A) : A :=
  mkComplex (fun i => X.X (!i)) (fun i => by cases i <;> exact -dN X _)
    (by change (-dN X true) ≫ (-dN X false) = 0; rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]; exact X.d_comp_d _ _ _)
    (by change (-dN X false) ≫ (-dN X true) = 0; rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]; exact X.d_comp_d _ _ _)

@[simp] private lemma swapComplex_d (X : A) (i : Bool) :
    dN (swapComplex X) i = (show _ ⟶ _ from by cases i <;> exact -dN X _) := by
  cases i <;> rfl

private def shifted (X : C) : C :=
  ⟨swapComplex X.obj, fun i => X.property.1 (!i), X.property.2.symm⟩

private def toDiskComponent (X : A) (U : Bool → V)
    (f : ∀ i, X.X i ⟶ U (!i)) : ∀ i, X.X i ⟶ (disk U).X i
  | false => ModuleCat.ofHom ((dN X false ≫ f true).hom.prod (f false).hom)
  | true => ModuleCat.ofHom ((dN X true ≫ f false).hom.prod (f true).hom)

private def toDisk (X : A) (U : Bool → V) (f : ∀ i, X.X i ⟶ U (!i)) :
    X ⟶ disk U :=
  mkMap (toDiskComponent X U f) (by
    intro i
    cases i
    all_goals
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · change 0 = (dN X _ ≫ dN X _ ≫ f _) x
        rw [← Category.assoc, X.d_comp_d, zero_comp]; rfl
      · rfl)

private def fromDisk (X : A) (U : Bool → V) (f : ∀ i, U i ⟶ X.X i) :
    disk U ⟶ X :=
  mkMap (fun i => ModuleCat.ofHom ((f i).hom.coprod (f (!i) ≫ X.d (!i) i).hom)) (by
    intro i
    cases i
    all_goals
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change dN X _ (f _ x.1 + X.d _ _ (f _ x.2)) =
        f _ 0 + dN X _ (f _ x.1)
      rw [map_zero, zero_add, map_add]
      change _ + (dN X _ ≫ dN X _) (f _ x.2) = _
      rw [X.d_comp_d]; exact add_zero _)

private def embedding (X : C) : X ⟶ diskObj (shifted X) :=
  ObjectProperty.homMk (toDisk X.obj (swapComplex X.obj).X (fun i => by cases i <;> exact 𝟙 _))

private def projection (X : C) : diskObj X ⟶ X :=
  ObjectProperty.homMk (fromDisk X.obj X.obj.X (fun _ => 𝟙 _))

private lemma balancedIso {X Y : A} (e : X ≅ Y) (h : balanced X) : balanced Y := by
  let e' (i : Bool) := ((HomologicalComplex.eval V shape i).mapIso e).toLinearEquiv
  exact ⟨fun i => by letI : FiniteDimensional ℚ ((HomologicalComplex.eval V shape i).obj X) := h.1 i; exact (e' i).finiteDimensional,
    (e' false).finrank_eq.symm.trans (h.2.trans (e' true).finrank_eq)⟩

private lemma balanceShort {T : ShortComplex A} (h : T.ShortExact) :
    (balanced T.X₁ → balanced T.X₂ → balanced T.X₃) ∧
    (balanced T.X₁ → balanced T.X₃ → balanced T.X₂) ∧
    (balanced T.X₂ → balanced T.X₃ → balanced T.X₁) := by
  let U (i : Bool) := T.map (HomologicalComplex.eval V shape i)
  have hU (i : Bool) : (U i).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact T).mp h i
  have left (h₂ : balanced T.X₂) (i : Bool) : FiniteDimensional ℚ (T.X₁.X i) := by
    letI : FiniteDimensional ℚ (U i).X₂ := h₂.1 i
    exact FiniteDimensional.of_injective (U i).f.hom (hU i).moduleCat_injective_f
  have right (h₂ : balanced T.X₂) (i : Bool) : FiniteDimensional ℚ (T.X₃.X i) := by
    letI : FiniteDimensional ℚ (U i).X₂ := h₂.1 i
    exact FiniteDimensional.of_surjective (U i).g.hom (hU i).moduleCat_surjective_g
  have middle (h₁ : ∀ i, FiniteDimensional ℚ (T.X₁.X i))
      (h₃ : ∀ i, FiniteDimensional ℚ (T.X₃.X i)) (i : Bool) :
      FiniteDimensional ℚ (T.X₂.X i) := by
    letI : FiniteDimensional ℚ (U i).X₁ := h₁ i
    letI : FiniteDimensional ℚ (U i).X₃ := h₃ i
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hU i).exact)
      (hU i).moduleCat_surjective_g
  have rank (h₁ : ∀ i, FiniteDimensional ℚ (T.X₁.X i))
      (h₃ : ∀ i, FiniteDimensional ℚ (T.X₃.X i)) (i : Bool) :
      Module.finrank ℚ (T.X₂.X i) = Module.finrank ℚ (T.X₁.X i) + Module.finrank ℚ (T.X₃.X i) := by
    letI : FiniteDimensional ℚ (U i).X₁ := h₁ i
    letI : FiniteDimensional ℚ (U i).X₃ := h₃ i
    exact ModuleCat.free_shortExact_finrank_add (hU i) rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · intro h₁ h₂
    have hf := rank h₁.1 (right h₂) false
    have ht := rank h₁.1 (right h₂) true
    have hx := h₁.2
    have hy := h₂.2
    exact ⟨right h₂, by omega⟩
  · intro h₁ h₃
    have hf := rank h₁.1 h₃.1 false
    have ht := rank h₁.1 h₃.1 true
    have hx := h₁.2
    have hy := h₃.2
    exact ⟨middle h₁.1 h₃.1, by omega⟩
  · intro h₂ h₃
    have hf := rank (left h₂) h₃.1 false
    have ht := rank (left h₂) h₃.1 true
    have hx := h₂.2
    have hy := h₃.2
    exact ⟨left h₂, by omega⟩

private def conflates {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ w : i.hom ≫ p.hom = 0, (ShortComplex.mk i.hom p.hom w).ShortExact

private lemma cokernelShort {X Y : A} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    (show Mono f from inferInstance) inferInstance

private lemma kernelShort {X Y : A} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.kernelSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    inferInstance (show Epi f from inferInstance)

private def exactC : ExactStructure C where
  conflation := conflates
  kernel_cokernel := by
    rintro X Y Z i p ⟨w, h⟩
    have w' : i ≫ p = 0 := ObjectProperty.hom_ext balanced w
    refine ⟨w', ⟨isLimitOfReflects balanced.ι ?_⟩, ⟨isColimitOfReflects balanced.ι ?_⟩⟩
    · exact (KernelFork.isLimitMapConeEquiv _ _).symm h.fIsKernel
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm h.gIsCokernel
  iso_closed := by
    rintro X Y Z X' Y' Z' i p i' p' ⟨w, h⟩ a b c h₁ h₂
    have e₁ : i.hom ≫ b.hom.hom = a.hom.hom ≫ i'.hom := congrArg (fun f => f.hom) h₁
    have e₂ : p.hom ≫ c.hom.hom = b.hom.hom ≫ p'.hom := congrArg (fun f => f.hom) h₂
    haveI : IsIso a.hom.hom := (balanced.ι.mapIso a).isIso_hom
    have w' : i'.hom ≫ p'.hom = 0 := by
      rw [← cancel_epi a.hom.hom, comp_zero, ← Category.assoc]
      rw [← e₁, Category.assoc]
      rw [← e₂, ← Category.assoc, w, zero_comp]
    refine ⟨w', ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (balanced.ι.mapIso a) (balanced.ι.mapIso b) (balanced.ι.mapIso c) ?_ ?_) h⟩
    · exact e₁.symm
    · exact e₂.symm
  id_inflation X := by
    let Z : C := ⟨cokernel (𝟙 X.obj), (balanceShort (cokernelShort (𝟙 X.obj))).1 X.property X.property⟩
    exact ⟨Z, ObjectProperty.homMk (cokernel.π _), cokernel.condition _, cokernelShort _⟩
  id_deflation Z := by
    let X : C := ⟨kernel (𝟙 Z.obj), (balanceShort (kernelShort (𝟙 Z.obj))).2.2 Z.property Z.property⟩
    exact ⟨X, ObjectProperty.homMk (kernel.ι _), kernel.condition _, kernelShort _⟩
  comp_inflation := by
    rintro W X Y Z Z' i j p q ⟨wi, hi⟩ ⟨wj, hj⟩
    haveI := hi.mono_f
    haveI := hj.mono_f
    let V : C := ⟨cokernel (i.hom ≫ j.hom),
      (balanceShort (cokernelShort (i.hom ≫ j.hom))).1 W.property Y.property⟩
    exact ⟨V, ObjectProperty.homMk (cokernel.π _), cokernel.condition _, cokernelShort (i.hom ≫ j.hom)⟩
  comp_deflation := by
    rintro W W' X Y Z i j p q ⟨wi, hi⟩ ⟨wj, hj⟩
    haveI := hi.epi_g
    haveI := hj.epi_g
    let V : C := ⟨kernel (p.hom ≫ q.hom),
      (balanceShort (kernelShort (p.hom ≫ q.hom))).2.2 X.property Z.property⟩
    exact ⟨V, ObjectProperty.homMk (kernel.ι _), kernel.condition _, kernelShort (p.hom ≫ q.hom)⟩
  pushout_inflation := by
    rintro X Y Z X' i p ⟨w, h⟩ f
    haveI := h.mono_f
    let b := pushout.inr i.hom f.hom
    have s := IsPushout.of_hasPushout i.hom f.hom
    haveI := isIso_cokernel_map_of_isPushout s
    let e : cokernel i.hom ≅ Z.obj := colimit.isoColimitCocone ⟨_, h.gIsCokernel⟩
    let e' : cokernel b ≅ Z.obj := (asIso (cokernel.map _ _ _ _ s.w)).symm ≪≫ e
    have hb : balanced (cokernel b) := balancedIso e'.symm Z.property
    let Y' : C := ⟨pushout i.hom f.hom, (balanceShort (cokernelShort b)).2.1 X'.property hb⟩
    refine ⟨Y', ⟨cokernel b, hb⟩, ObjectProperty.homMk (pushout.inl _ _),
      ObjectProperty.homMk b, ObjectProperty.homMk (cokernel.π b), ?_, cokernel.condition b, cokernelShort b⟩
    apply IsPushout.of_map_of_faithful balanced.ι
    exact s
  pullback_deflation := by
    rintro X Y Z Z' i p ⟨w, h⟩ f
    haveI := h.epi_g
    let t := pullback.snd p.hom f.hom
    have s := IsPullback.of_hasPullback p.hom f.hom
    haveI := isIso_kernel_map_of_isPullback s.flip
    let e : kernel p.hom ≅ X.obj := limit.isoLimitCone ⟨_, h.fIsKernel⟩
    let e' : kernel t ≅ X.obj := asIso (kernel.map _ _ _ _ s.flip.w) ≪≫ e
    have ht : balanced (kernel t) := balancedIso e'.symm X.property
    let Y' : C := ⟨pullback p.hom f.hom, (balanceShort (kernelShort t)).2.1 ht Z'.property⟩
    refine ⟨⟨kernel t, ht⟩, Y', ObjectProperty.homMk (pullback.fst _ _),
      ObjectProperty.homMk (kernel.ι t), ObjectProperty.homMk t, ?_, kernel.condition t, kernelShort t⟩
    apply IsPullback.of_map_of_faithful balanced.ι
    exact s

private def diskInl (U : Bool → V) (i : Bool) : U i ⟶ (disk U).X i :=
  ModuleCat.ofHom (LinearMap.inl ℚ (U i) (U (!i)))

private def diskSnd (U : Bool → V) (i : Bool) : (disk U).X i ⟶ U (!i) :=
  ModuleCat.ofHom (LinearMap.snd ℚ (U i) (U (!i)))

private lemma diskInl_fromDisk (X : A) (U : Bool → V)
    (f : ∀ i, U i ⟶ X.X i) (i : Bool) :
    diskInl U i ≫ (fromDisk X U f).f i = f i := by
  apply ModuleCat.hom_ext
  ext x
  change f i x + X.d (!i) i (f (!i) 0) = f i x
  simp

private lemma toDisk_diskSnd (X : A) (U : Bool → V)
    (f : ∀ i, X.X i ⟶ U (!i)) (i : Bool) :
    (toDisk X U f).f i ≫ diskSnd U i = f i := by
  cases i <;> rfl

private lemma diskHomExt {X : A} {U : Bool → V} {f g : disk U ⟶ X}
    (h : ∀ i, diskInl U i ≫ f.f i = diskInl U i ≫ g.f i) : f = g := by
  ext i x
  have e (j : Bool) (y : U j) : f.f j (y, 0) = g.f j (y, 0) :=
    congrArg (fun q : U j ⟶ X.X j => q y) (h j)
  have b (q : disk U ⟶ X) (y : U (!i)) :
      q.f i (0, y) = X.d (!i) i (q.f (!i) (y, 0)) := by
    cases i
    · exact (congrArg (fun z => z (y, 0)) (q.comm true false)).symm
    · exact (congrArg (fun z => z (y, 0)) (q.comm false true)).symm
  have hx : x = (x.1, 0) + (0, x.2) := by
    apply Prod.ext
    · exact (add_zero x.1).symm
    · exact (zero_add x.2).symm
  calc
    f.f i x = f.f i ((x.1, 0) + (0, x.2)) := congrArg _ hx
    _ = g.f i ((x.1, 0) + (0, x.2)) := by
      change (f.f i).hom ((x.1, 0) + (0, x.2)) = (g.f i).hom ((x.1, 0) + (0, x.2))
      have hf := (f.f i).hom.map_add (x.1, 0) (0, x.2)
      have hg := (g.f i).hom.map_add (x.1, 0) (0, x.2)
      exact hf.trans ((congrArg₂ (· + ·) (e i x.1)
        ((b f x.2).trans ((congrArg (X.d (!i) i) (e (!i) x.2)).trans (b g x.2).symm))).trans hg.symm)
    _ = g.f i x := congrArg _ hx.symm

private lemma homDiskExt {X : A} {U : Bool → V} {f g : X ⟶ disk U}
    (h : ∀ i, f.f i ≫ diskSnd U i = g.f i ≫ diskSnd U i) : f = g := by
  ext i x
  apply Prod.ext
  · cases i
    · have b (q : X ⟶ disk U) :
          (q.f false x).1 = (q.f true (dN X false x)).2 :=
        congrArg (fun z => (z x).2) (q.comm false true)
      rw [b f, b g]
      exact congrArg (fun z => z (dN X false x)) (h true)
    · have b (q : X ⟶ disk U) :
          (q.f true x).1 = (q.f false (dN X true x)).2 :=
        congrArg (fun z => (z x).2) (q.comm true false)
      rw [b f, b g]
      exact congrArg (fun z => z (dN X true x)) (h false)
  · exact congrArg (fun z => z x) (h i)

private lemma moduleSection {X Y : V} (f : X ⟶ Y) (h : Function.Surjective f) :
    ∃ g : Y ⟶ X, g ≫ f = 𝟙 Y := by
  letI : Module.Projective ℚ Y := Module.Projective.of_basis (Module.Free.chooseBasis ℚ Y)
  obtain ⟨g, hg⟩ := f.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

private lemma moduleRetraction {X Y : V} (f : X ⟶ Y) (h : Function.Injective f) :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨g, hg⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

private lemma diskProjective (U : Bool → V) (hU : ∀ i, FiniteDimensional ℚ (U i)) :
    exactC.IsProjective ⟨disk U, disk_balanced U hU⟩ := by
  rintro X Y Z i p ⟨w, h⟩ f
  have h' (j : Bool) := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h j
  choose s hs using fun j => moduleSection (p.hom.f j) (h' j).moduleCat_surjective_g
  let g := fromDisk Y.obj U (fun j => diskInl U j ≫ f.hom.f j ≫ s j)
  refine ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext balanced (diskHomExt fun j => ?_)⟩
  change diskInl U j ≫ g.f j ≫ p.hom.f j = diskInl U j ≫ f.hom.f j
  rw [← Category.assoc, diskInl_fromDisk]
  simp [Category.assoc, hs]

private lemma diskInjective (U : Bool → V) (hU : ∀ i, FiniteDimensional ℚ (U i)) :
    exactC.IsInjective ⟨disk U, disk_balanced U hU⟩ := by
  rintro X Y Z i p ⟨w, h⟩ f
  have h' (j : Bool) := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h j
  choose r hr using fun j => moduleRetraction (i.hom.f j) (h' j).moduleCat_injective_f
  let g := toDisk Y.obj U (fun j => r j ≫ f.hom.f j ≫ diskSnd U j)
  refine ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext balanced (homDiskExt fun j => ?_)⟩
  change (i.hom.f j ≫ g.f j) ≫ diskSnd U j = f.hom.f j ≫ diskSnd U j
  rw [Category.assoc, toDisk_diskSnd]
  simp [← Category.assoc, hr]

private lemma projectionEpi (X : C) : Epi (projection X).hom := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  rw [ModuleCat.epi_iff_surjective]
  intro x
  exact ⟨(x, 0), by change x + X.obj.d (!i) i (0 : X.obj.X (!i)) = x; simp⟩

private lemma graphExact {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] (d : M →ₗ[ℚ] N) :
    Function.Exact (fun x => (d x, x)) (fun y : N × M => y.1 + -(d y.2)) := by
  intro y
  constructor
  · intro h
    exact ⟨y.2, Prod.ext (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)).symm rfl⟩
  · rintro ⟨x, rfl⟩
    exact add_neg_cancel _

private lemma graphSurjective {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] (d : M →ₗ[ℚ] N) :
    Function.Surjective (fun y : N × M => y.1 + -(d y.2)) :=
  fun y => ⟨(y, 0), by simp⟩

private lemma embeddingShort (X : C) :
    exactC.conflation (embedding X) (projection (shifted X)) := by
  have w : (embedding X).hom ≫ (projection (shifted X)).hom = 0 := by
    ext j x
    cases j
    all_goals
      change dN X.obj _ x + -dN X.obj _ x = 0
      exact add_neg_cancel _
  refine ⟨w, (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2 fun j => ?_⟩
  cases j
  · exact ModuleCat.shortComplex_shortExact _ (graphExact (dN X.obj false).hom)
      (fun _ _ h => congrArg Prod.snd h) (graphSurjective (dN X.obj false).hom)
  · exact ModuleCat.shortComplex_shortExact _ (graphExact (dN X.obj true).hom)
      (fun _ _ h => congrArg Prod.snd h) (graphSurjective (dN X.obj true).hom)

private theorem frobeniusC : exactC.IsFrobenius := by
  have hp (Z : C) : ∃ (X P : C) (i : X ⟶ P) (p : P ⟶ Z),
      exactC.IsProjective P ∧ exactC.IsInjective P ∧ exactC.conflation i p := by
    haveI := projectionEpi Z
    let T := ShortComplex.kernelSequence (projection Z).hom
    let X : C := ⟨T.X₁, (balanceShort (kernelShort (projection Z).hom)).2.2
      (diskObj Z).property Z.property⟩
    exact ⟨X, diskObj Z, ObjectProperty.homMk T.f, projection Z,
      diskProjective _ Z.property.1, diskInjective _ Z.property.1, T.zero, kernelShort _⟩
  have hi (X : C) : ∃ (I Z : C) (i : X ⟶ I) (p : I ⟶ Z),
      exactC.IsProjective I ∧ exactC.IsInjective I ∧ exactC.conflation i p :=
    ⟨diskObj (shifted X), shifted X, embedding X, projection (shifted X),
      diskProjective _ (shifted X).property.1, diskInjective _ (shifted X).property.1, embeddingShort X⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Z
    obtain ⟨X, P, i, p, hP, _, h⟩ := hp Z
    exact ⟨X, P, i, p, hP, h⟩
  · intro X
    obtain ⟨I, Z, i, p, _, hI, h⟩ := hi X
    exact ⟨I, Z, i, p, hI, h⟩
  · intro X
    constructor
    · intro pX A B D i p h f
      obtain ⟨K, P, a, b, _, iP, hK⟩ := hp X
      obtain ⟨s, hs⟩ := pX hK (𝟙 X)
      obtain ⟨g, hg⟩ := iP h (f ≫ s)
      exact ⟨g ≫ b, by rw [← Category.assoc, hg, Category.assoc, hs, Category.comp_id]⟩
    · intro iX A B D i p h f
      obtain ⟨I, K, a, b, pI, _, hK⟩ := hi X
      obtain ⟨r, hr⟩ := iX hK (𝟙 X)
      obtain ⟨g, hg⟩ := pI h (r ≫ f)
      exact ⟨a ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hr, Category.id_comp]⟩

private lemma nextBool (i : Bool) : shape.next i = !i :=
  shape.next_eq' rfl

private lemma prevBool (i : Bool) : shape.prev i = !i :=
  shape.prev_eq' (by cases i <;> rfl)

private abbrev scBool (X : A) (i : Bool) := X.sc' (!i) i (!i)

private def explicitHomology (X : A) (i : Bool) :
    X.homology i ≅ (scBool X i).moduleCatLeftHomologyData.H :=
  X.homologyIsoSc' _ _ _ (prevBool i) (nextBool i) ≪≫ (scBool X i).moduleCatHomologyIso

private lemma homologyFinite (X : C) (i : Bool) : FiniteDimensional ℚ (X.obj.homology i) := by
  letI : FiniteDimensional ℚ (scBool X.obj i).X₂ := X.property.1 i
  haveI : FiniteDimensional ℚ ((scBool X.obj i).moduleCatLeftHomologyData.H) :=
    inferInstanceAs (FiniteDimensional ℚ
      (LinearMap.ker (scBool X.obj i).g.hom ⧸ LinearMap.range (scBool X.obj i).moduleCatToCycles))
  exact (explicitHomology X.obj i).symm.toLinearEquiv.finiteDimensional

private lemma homologyRank (X : C) (i : Bool) :
    Module.finrank ℚ (X.obj.homology i) +
      Module.finrank ℚ (LinearMap.range (X.obj.d (!i) i).hom) +
      Module.finrank ℚ (LinearMap.range (dN X.obj i).hom) =
    Module.finrank ℚ (X.obj.X i) := by
  let T := scBool X.obj i
  letI : FiniteDimensional ℚ T.X₁ := X.property.1 (!i)
  letI : FiniteDimensional ℚ T.X₂ := X.property.1 i
  have e := (explicitHomology X.obj i).toLinearEquiv.finrank_eq
  change Module.finrank ℚ (X.obj.homology i) =
    Module.finrank ℚ (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) at e
  have hr := LinearMap.finrank_range_add_finrank_ker T.f.hom
  have hr' := LinearMap.finrank_range_add_finrank_ker T.moduleCatToCycles
  have hk : LinearMap.ker T.moduleCatToCycles = LinearMap.ker T.f.hom :=
    LinearMap.ker_codRestrict _ _ _
  rw [hk] at hr' 
  have hg := LinearMap.finrank_range_add_finrank_ker T.g.hom
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range T.moduleCatToCycles)
  change _ + Module.finrank ℚ (LinearMap.range T.f.hom) +
    Module.finrank ℚ (LinearMap.range T.g.hom) = Module.finrank ℚ T.X₂
  omega

private lemma homologyBalance (X : C) :
    Module.finrank ℚ (X.obj.homology false) = Module.finrank ℚ (X.obj.homology true) := by
  have hf := homologyRank X false
  have ht := homologyRank X true
  have hx := X.property.2
  change _ + Module.finrank ℚ (LinearMap.range (dN X.obj true).hom) + _ = _ at hf
  change _ + Module.finrank ℚ (LinearMap.range (dN X.obj false).hom) + _ = _ at ht
  omega

private abbrev hMap {X Y : A} (f : X ⟶ Y) (i : Bool) :=
  HomologicalComplex.homologyMap f i

private def quotient : C ⥤ S where
  obj X := ⟨(X.obj.homology false, X.obj.homology true),
    homologyFinite X false, homologyFinite X true, homologyBalance X⟩
  map f := ObjectProperty.homMk (hMap f.hom false, hMap f.hom true)
  map_id X := by
    apply ObjectProperty.hom_ext
    exact Prod.ext (HomologicalComplex.homologyMap_id _ _) (HomologicalComplex.homologyMap_id _ _)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact Prod.ext (HomologicalComplex.homologyMap_comp _ _ _) (HomologicalComplex.homologyMap_comp _ _ _)

private instance : quotient.Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact (HomologicalComplex.homologyFunctor V shape false).map_add
    · exact (HomologicalComplex.homologyFunctor V shape true).map_add

private lemma diskExact (U : Bool → V) (i : Bool) : (scBool (disk U) i).Exact := by
  apply ModuleCat.shortComplex_exact
  cases i
  all_goals
    intro x
    constructor
    · intro hx
      have hx' : x.1 = 0 := congrArg Prod.snd hx
      exact ⟨(x.2, 0), Prod.ext hx'.symm rfl⟩
    · rintro ⟨y, rfl⟩
      rfl

private lemma diskZero (U : Bool → V) (i : Bool) : IsZero ((disk U).homology i) :=
  IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (diskExact U i))
    ((disk U).homologyIsoSc' _ _ _ (prevBool i) (nextBool i))

private def shiftSC (X : C) : ShortComplex A :=
  ShortComplex.mk (embedding X).hom (projection (shifted X)).hom ((embeddingShort X).choose)

private lemma shiftSC_shortExact (X : C) : (shiftSC X).ShortExact :=
  (embeddingShort X).choose_spec

private def connecting (X : C) (i : Bool) :
    (shifted X).obj.homology i ≅ X.obj.homology (!i) :=
  (shiftSC_shortExact X).δIso i (!i) rfl
    (diskZero (swapComplex X.obj).X i) (diskZero (swapComplex X.obj).X (!i))

private def suspensionC : IsStableSuspension (k := ℚ) exactC quotient swap where
  linear := inferInstanceAs (flip.Linear ℚ)
  injectiveObject X := diskObj (shifted X)
  cokernelObject := shifted
  ι := embedding
  π X := projection (shifted X)
  injective X := diskInjective _ (shifted X).property.1
  conflation := embeddingShort
  iso X := stableDim.isoMk (Iso.prod (connecting X false) (connecting X true))
  map_eq := by
    intro X Y f g h h₁ h₂
    let φ : shiftSC X ⟶ shiftSC Y :=
      ShortComplex.homMk f.hom g.hom h.hom
        (congrArg (fun t => t.hom) h₁) (congrArg (fun t => t.hom) h₂)
    apply ObjectProperty.hom_ext
    exact Prod.ext
      (HomologicalComplex.HomologySequence.δ_naturality φ (shiftSC_shortExact X)
        (shiftSC_shortExact Y) false true rfl).symm
      (HomologicalComplex.HomologySequence.δ_naturality φ (shiftSC_shortExact X)
        (shiftSC_shortExact Y) true false rfl).symm

private def pureHomology (U : Bool → V) (i : Bool) : (pure U).homology i ≅ U i :=
  ((pure U).isoHomologyπ (!i) i (prevBool i) (pure_d U _ _)).symm ≪≫
    (pure U).iCyclesIso i (!i) (nextBool i) (pure_d U _ _)

private lemma quotientEssSurj : quotient.EssSurj where
  mem_essImage Y := by
    let U : Bool → V := fun i => if i then Y.obj.2 else Y.obj.1
    let X : C := ⟨pure U, (fun i => by cases i; exact Y.property.1; exact Y.property.2.1),
      Y.property.2.2⟩
    exact ⟨X, ⟨stableDim.isoMk (Iso.prod (pureHomology U false) (pureHomology U true))⟩⟩

private lemma moduleProjective (X : V) : Projective X :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ X)

private lemma moduleInjective (X : V) : Injective X where
  factors f i mono := by
    obtain ⟨r, hr⟩ := moduleRetraction i ((ModuleCat.mono_iff_injective i).mp inferInstance)
    exact ⟨r ≫ f, by rw [← Category.assoc, hr, Category.id_comp]⟩

private lemma liftHomologyPair {X Y : A}
    (t : ∀ i, X.homology i ⟶ Y.homology i) :
    ∃ f : X ⟶ Y, ∀ i, hMap f i = t i := by
  choose r hr using fun i => moduleRetraction (X.homologyι i)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  choose s hs using fun i => moduleSection (Y.homologyπ i)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let map (i : Bool) := X.pOpcycles i ≫ r i ≫ t i ≫ s i ≫ Y.iCycles i
  let f := mkMap map (by
    intro i
    simp [map, HomologicalComplex.d_pOpcycles_assoc])
  refine ⟨f, fun i => ?_⟩
  have hc : HomologicalComplex.cyclesMap f i = X.homologyπ i ≫ t i ≫ s i := by
    rw [← cancel_mono (Y.iCycles i), HomologicalComplex.cyclesMap_i]
    change X.iCycles i ≫ map i = _
    simp only [map, ← HomologicalComplex.homology_π_ι_assoc]
    rw [← Category.assoc (X.homologyι i), hr, Category.id_comp]
    simp only [Category.assoc]
  change HomologicalComplex.homologyMap f i = t i
  rw [← cancel_epi (X.homologyπ i), HomologicalComplex.homologyπ_naturality, hc]
  simp [Category.assoc, hs]

private lemma quotientFull : quotient.Full where
  map_surjective {X Y} t := by
    let α : ∀ i, X.obj.homology i ⟶ Y.obj.homology i
      | false => t.hom.1
      | true => t.hom.2
    obtain ⟨f, h⟩ := liftHomologyPair α
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext stableDim (Prod.ext (h false) (h true))⟩

private def nullMap {X Y : A} (h : ∀ i, X.X i ⟶ Y.X (!i)) : X ⟶ Y :=
  Homotopy.nullHomotopicMap (fun i j => if w : j = !i then h i ≫ eqToHom (congrArg Y.X w.symm) else 0)

private lemma nullMap_f {X Y : A} (h : ∀ i, X.X i ⟶ Y.X (!i)) (i : Bool) :
    (nullMap h).f i =
      X.d i (!i) ≫ h (!i) ≫ eqToHom (by cases i <;> rfl) +
      h i ≫ Y.d (!i) i := by
  simp only [nullMap, Homotopy.nullHomotopicMap]
  have hn : shape.Rel i (!i) := rfl
  have hp : shape.Rel (!i) i := by cases i <;> rfl
  rw [dNext_eq _ hn, prevD_eq _ hp]
  cases i <;> rfl

private lemma nullMap_factors {X Y : C} (h : ∀ i, X.obj.X i ⟶ Y.obj.X (!i)) :
    ∃ g : diskObj (shifted X) ⟶ Y, (embedding X).hom ≫ g.hom = nullMap h := by
  let r : ∀ i, X.obj.X (!i) ⟶ Y.obj.X i
    | false => h true
    | true => h false
  refine ⟨ObjectProperty.homMk (fromDisk Y.obj (swapComplex X.obj).X r), ?_⟩
  ext i x
  rw [nullMap_f]
  cases i <;> rfl

private lemma nullMap_add {X Y : A} (h t : ∀ i, X.X i ⟶ Y.X (!i)) :
    nullMap (fun i => h i + t i) = nullMap h + nullMap t := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i <;>
    simp [nullMap_f, HomologicalComplex.add_f_apply, Preadditive.comp_add, Preadditive.add_comp,
      add_assoc, add_comm, add_left_comm]

private lemma recoverBoundary {X Y : A} (f : X ⟶ Y) (hf : ∀ i, hMap f i = 0) (i : Bool) :
    ∃ b : X.cycles i ⟶ Y.X (!i), b ≫ Y.d (!i) i = X.iCycles i ≫ f.f i := by
  let T := ShortComplex.mk (Y.toCycles (!i) i) (Y.homologyπ i)
    (Y.toCycles_comp_homologyπ (!i) i)
  have eT : T.Exact := ShortComplex.exact_of_g_is_cokernel T (Y.homologyIsCokernel (!i) i (prevBool i))
  letI := moduleProjective (X.cycles i)
  have z : HomologicalComplex.cyclesMap f i ≫ Y.homologyπ i = 0 := by
    rw [← HomologicalComplex.homologyπ_naturality]
    change X.homologyπ i ≫ hMap f i = 0
    rw [hf, comp_zero]
  let b := eT.liftFromProjective (HomologicalComplex.cyclesMap f i) z
  have hb : b ≫ Y.toCycles (!i) i = HomologicalComplex.cyclesMap f i :=
    eT.liftFromProjective_comp _ _
  refine ⟨b, ?_⟩
  rw [← Y.toCycles_i (!i) i, ← Category.assoc, hb, HomologicalComplex.cyclesMap_i]

private lemma homologyZeroIsNull {X Y : A} (f : X ⟶ Y) (hf : ∀ i, hMap f i = 0) :
    ∃ h : ∀ i, X.X i ⟶ Y.X (!i), f = nullMap h := by
  choose b hb using recoverBoundary f hf
  choose r hr using fun i => moduleRetraction (X.iCycles i)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let h (i : Bool) := r i ≫ b i
  let g := f - nullMap h
  have hg (i : Bool) : X.iCycles i ≫ g.f i = 0 := by
    change X.iCycles i ≫ (f.f i - (nullMap h).f i) = _
    rw [Preadditive.comp_sub, nullMap_f, Preadditive.comp_add]
    rw [HomologicalComplex.iCycles_d_assoc, zero_comp, zero_add]
    change X.iCycles i ≫ f.f i - X.iCycles i ≫ (r i ≫ b i) ≫ Y.d (!i) i = 0
    rw [← Category.assoc (X.iCycles i) (r i ≫ b i), ← Category.assoc (X.iCycles i) (r i), hr,
      Category.id_comp, hb, sub_self]
  have kg (i : Bool) : g.f i ≫ Y.d i (!i) = 0 := by
    rw [g.comm i (!i), ← HomologicalComplex.toCycles_i_assoc, hg, comp_zero]
  let k (i : Bool) := Y.liftCycles (g.f i) (!i) (nextBool i) (kg i)
  have hk (i : Bool) : X.iCycles i ≫ k i = 0 := by
    rw [← cancel_mono (Y.iCycles i), Category.assoc, HomologicalComplex.liftCycles_i, zero_comp, hg]
  let T (i : Bool) := ShortComplex.mk (X.iCycles i) (X.d i (!i)) (X.iCycles_d i (!i))
  have hT (i : Bool) : (T i).Exact :=
    ShortComplex.exact_of_f_is_kernel (T i) (X.cyclesIsKernel i (!i) (nextBool i))
  letI (i : Bool) : Injective (Y.cycles i) := moduleInjective _
  let v (i : Bool) : X.X (!i) ⟶ Y.cycles i := (hT i).descToInjective (k i) (hk i)
  have hv (i : Bool) : X.d i (!i) ≫ v i = k i :=
    (hT i).comp_descToInjective _ _
  let u : ∀ i, X.X i ⟶ Y.X (!i)
    | false => v true ≫ Y.iCycles true
    | true => v false ≫ Y.iCycles false
  have hu : g = nullMap u := by
    apply HomologicalComplex.Hom.ext
    funext i
    rw [nullMap_f]
    cases i
    · have z : (u false ≫ Y.d true false : X.X false ⟶ Y.X false) = 0 := by
        change (v true ≫ Y.iCycles true) ≫ Y.d true false = 0
        rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
      change g.f false =
        X.d false true ≫ (v false ≫ Y.iCycles false) ≫ 𝟙 _ +
          (u false ≫ Y.d true false : X.X false ⟶ Y.X false)
      have e : X.d false true ≫ v false = k false := hv false
      rw [z, add_zero, Category.comp_id, ← Category.assoc, e]
      exact (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
    · have z : (u true ≫ Y.d false true : X.X true ⟶ Y.X true) = 0 := by
        change (v false ≫ Y.iCycles false) ≫ Y.d false true = 0
        rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
      change g.f true =
        X.d true false ≫ (v true ≫ Y.iCycles true) ≫ 𝟙 _ +
          (u true ≫ Y.d false true : X.X true ⟶ Y.X true)
      have e : X.d true false ≫ v true = k true := hv true
      rw [z, add_zero, Category.comp_id, ← Category.assoc, e]
      exact (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
  refine ⟨fun i => u i + h i, ?_⟩
  rw [nullMap_add, ← hu]
  exact (sub_add_cancel f (nullMap h)).symm

private lemma quotientKernel {X Y : C} (f : X ⟶ Y) : quotient.map f = 0 ↔
    ∃ (P : C) (g : X ⟶ P) (h : P ⟶ Y), exactC.IsProjective P ∧ f = g ≫ h := by
  constructor
  · intro z
    have hf (i : Bool) : hMap f.hom i = 0 := by
      cases i
      · exact congrArg (fun g => g.hom.1) z
      · exact congrArg (fun g => g.hom.2) z
    obtain ⟨u, hu⟩ := homologyZeroIsNull f.hom hf
    obtain ⟨h, hh⟩ := nullMap_factors u
    exact ⟨diskObj (shifted X), embedding X, h, diskProjective _ (shifted X).property.1,
      ObjectProperty.hom_ext balanced (hu.trans hh.symm)⟩
  · rintro ⟨P, g, h, hp, rfl⟩
    have hp' : exactC.IsInjective P := (frobeniusC.projective_iff_injective P).mp hp
    obtain ⟨r, hr⟩ := hp' (embeddingShort P) (𝟙 P)
    have z : quotient.map (embedding P) = 0 := by
      apply ObjectProperty.hom_ext
      exact Prod.ext ((diskZero (swapComplex P.obj).X false).eq_of_tgt _ _)
        ((diskZero (swapComplex P.obj).X true).eq_of_tgt _ _)
    have hP : quotient.map (𝟙 P) = 0 := by
      rw [← hr, Functor.map_comp, z, zero_comp]
    have hG : quotient.map g = 0 := calc
      _ = quotient.map (g ≫ 𝟙 P) := by rw [Category.comp_id]
      _ = _ := by rw [Functor.map_comp, hP, comp_zero]
    rw [Functor.map_comp, hG, zero_comp]

private theorem stableC : IsStableQuotient exactC quotient :=
  ⟨inferInstance, quotientFull, quotientEssSurj, quotientKernel⟩

private instance : HasFiniteBiproducts C where
  out n := ⟨fun f => by
    classical
    let F (j : Fin n) := (f j).obj
    letI : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
    let B : A := ⨁ F
    let e (i : Bool) : B.X i ≅ ModuleCat.of ℚ (∀ j, (F j).X i) :=
      (HomologicalComplex.eval V shape i).mapBiproduct F ≪≫
        ModuleCat.biproductIsoPi (fun j => (F j).X i)
    have fin (i : Bool) : FiniteDimensional ℚ (B.X i) := by
      letI (j : Fin n) : FiniteDimensional ℚ ((F j).X i) := (f j).property.1 i
      letI : FiniteDimensional ℚ (ModuleCat.of ℚ (∀ j, (F j).X i)) :=
        inferInstanceAs (FiniteDimensional ℚ (∀ j, (F j).X i))
      exact (e i).symm.toLinearEquiv.finiteDimensional
    have rank (i : Bool) : Module.finrank ℚ (B.X i) = ∑ j, Module.finrank ℚ ((F j).X i) := by
      letI (j : Fin n) : FiniteDimensional ℚ ((F j).X i) := (f j).property.1 i
      exact (e i).toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype ℚ)
    let b : Bicone f :=
      { pt := ⟨B, fin, by
          rw [rank, rank]
          exact Finset.sum_congr rfl (fun j _ => (f j).property.2)⟩
        π := fun j => ObjectProperty.homMk (biproduct.π F j)
        ι := fun j => ObjectProperty.homMk (biproduct.ι F j)
        ι_π := by
          intro j k
          split_ifs with h
          · subst k
            exact ObjectProperty.hom_ext balanced (bicone_ι_π_self (biproduct.bicone F) j)
          · exact ObjectProperty.hom_ext balanced (by simpa [h] using (biproduct.bicone F).ι_π j k) }
    refine hasBiproduct_of_total b (balanced.ι.map_injective ?_)
    simp only [Functor.map_sum, Functor.map_comp, Functor.map_id]
    change (∑ j, biproduct.π F j ≫ biproduct.ι F j) = 𝟙 (⨁ F)
    exact biproduct.total⟩


private abbrev W (n : ℕ) := ModuleCat.of ℚ (Fin n → ℚ)

private def coordIso (M : V) [FiniteDimensional ℚ M] (n : ℕ)
    (h : Module.finrank ℚ M = n) : M ≅ W n :=
  (Module.finBasisOfFinrankEq ℚ M h).equivFun.toModuleIso

private structure ComplexCode where
  n : ℕ
  d₀ : W n ⟶ W n
  d₁ : W n ⟶ W n
  zero₀ : d₀ ≫ d₁ = 0
  zero₁ : d₁ ≫ d₀ = 0

private def complexModel (a : ComplexCode) : C :=
  ⟨mkComplex (fun _ => W a.n) (fun i => if i then a.d₁ else a.d₀) a.zero₀ a.zero₁,
    fun _ => inferInstanceAs (FiniteDimensional ℚ (Fin a.n → ℚ)), rfl⟩

private lemma complexModel_surj (X : C) : ∃ a, Nonempty (complexModel a ≅ X) := by
  letI (i : Bool) : FiniteDimensional ℚ (X.obj.X i) := X.property.1 i
  let n := Module.finrank ℚ (X.obj.X false)
  let e : ∀ i, X.obj.X i ≅ W n
    | false => coordIso _ n rfl
    | true => coordIso _ n X.property.2.symm
  let a : ComplexCode :=
    ⟨n, (e false).inv ≫ dN X.obj false ≫ (e true).hom,
      (e true).inv ≫ dN X.obj true ≫ (e false).hom,
      by
        have z : X.obj.d false true ≫ X.obj.d true false = 0 := X.obj.d_comp_d _ _ _
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        change (e false).inv ≫ X.obj.d false true ≫ X.obj.d true false ≫ (e false).hom = 0
        rw [← Category.assoc (X.obj.d false true), z, zero_comp, comp_zero],
      by
        have z : X.obj.d true false ≫ X.obj.d false true = 0 := X.obj.d_comp_d _ _ _
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        change (e true).inv ≫ X.obj.d true false ≫ X.obj.d false true ≫ (e true).hom = 0
        rw [← Category.assoc (X.obj.d true false), z, zero_comp, comp_zero]⟩
  refine ⟨a, ⟨balanced.isoMk (HomologicalComplex.Hom.isoOfComponents (fun i => (e i).symm) ?_)⟩⟩
  intro i j h
  change j = !i at h
  subst j
  cases i
  · change (e false).inv ≫ dN X.obj false =
      ((e false).inv ≫ dN X.obj false ≫ (e true).hom) ≫ (e true).inv
    simp
  · change (e true).inv ≫ dN X.obj true =
      ((e true).inv ≫ dN X.obj true ≫ (e false).hom) ≫ (e false).inv
    simp

private def stableModel (n : ℕ) : S :=
  ⟨(W n, W n), inferInstance, inferInstance, rfl⟩

private lemma stableModel_surj (X : S) : ∃ n, Nonempty (stableModel n ≅ X) := by
  haveI := X.property.1
  haveI := X.property.2.1
  let n := Module.finrank ℚ X.obj.1
  exact ⟨n, ⟨stableDim.isoMk
    (Iso.prod (coordIso X.obj.1 n rfl).symm
      (coordIso X.obj.2 n X.property.2.2.symm).symm)⟩⟩

universe um vm uk

private def Model.{u} {D : Type*} {T : Type} (_ : T → D) : Type u :=
  ULift.{u} T

private instance modelCategory {D : Type*} [Category.{0} D] {T : Type}
    (model : T → D) : Category.{vm} (Model.{um} model) where
  Hom X Y := ULift.{vm} (model X.down ⟶ model Y.down)
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := ULift.ext _ _ (Category.id_comp f.down)
  comp_id f := ULift.ext _ _ (Category.comp_id f.down)
  assoc f g h := ULift.ext _ _ (Category.assoc f.down g.down h.down)

private def modelFunctor {D : Type*} [Category.{0} D] {T : Type}
    (model : T → D) : @Functor (Model.{um} model) (modelCategory.{um, vm} model) D _ where
  obj X := model X.down
  map f := f.down

private def modelFullyFaithful {D : Type*} [Category.{0} D] {T : Type}
    (model : T → D) : (modelFunctor.{um, vm} model).FullyFaithful where
  preimage f := ⟨f⟩

private instance modelPreadditive {D : Type*} [Category.{0} D] [Preadditive D] {T : Type}
    (model : T → D) : @Preadditive (Model.{um} model) (modelCategory.{um, vm} model) :=
  Preadditive.ofFullyFaithful (modelFullyFaithful model)

private instance modelAdditive {D : Type*} [Category.{0} D] [Preadditive D] {T : Type}
    (model : T → D) : (modelFunctor.{um, vm} model).Additive :=
  (modelFullyFaithful model).additive_ofFullyFaithful

private def modelEquivalence {D : Type*} [Category.{0} D] {T : Type} (model : T → D)
    (h : ∀ X, ∃ a, Nonempty (model a ≅ X)) :
    Model.{um} model ≌ D := by
  let F := modelFunctor.{um, vm} model
  let hF := modelFullyFaithful.{um, vm} model
  letI : F.Full := hF.full
  letI : F.Faithful := hF.faithful
  letI : F.EssSurj := ⟨fun X => by
    obtain ⟨a, ha⟩ := h X
    exact ⟨⟨a⟩, ha⟩⟩
  letI : F.IsEquivalence := { }
  exact F.asEquivalence

private instance stableModelLinear : @Linear (ULift.{uk} ℚ) _ (Model.{um} stableModel)
    (modelCategory.{um, vm} stableModel) (modelPreadditive.{um, vm} stableModel) where
  homModule X Y := inferInstanceAs (Module (ULift.{uk} ℚ)
    (ULift.{vm} (stableModel X.down ⟶ stableModel Y.down)))
  smul_comp X Y Z r f g := ULift.ext _ _ (Linear.smul_comp _ _ _ r.down f.down g.down)
  comp_smul X Y Z r f g := ULift.ext _ _ (Linear.comp_smul _ _ _ r.down f.down g.down)

section Transport

variable {B D : Type*} [Category B] [Category D] [Preadditive B] [Preadditive D]
variable (F : B ⥤ D) [F.IsEquivalence] [F.Additive]

private abbrev sourceObj (Y : D) : B := F.asEquivalence.inverse.obj Y

private def sourceIso (Y : D) : F.obj (sourceObj F Y) ≅ Y :=
  F.asEquivalence.counitIso.app Y

private def intoSource {X : B} {Y : D} (f : F.obj X ⟶ Y) : X ⟶ sourceObj F Y :=
  F.preimage (f ≫ (sourceIso F Y).inv)

private def fromSource {X : D} {Y : B} (f : X ⟶ F.obj Y) : sourceObj F X ⟶ Y :=
  F.preimage ((sourceIso F X).hom ≫ f)

private def betweenSource {X Y : D} (f : X ⟶ Y) :
    sourceObj F X ⟶ sourceObj F Y :=
  F.preimage ((sourceIso F X).hom ≫ f ≫ (sourceIso F Y).inv)

@[simp] private lemma mapIntoSource {X : B} {Y : D} (f : F.obj X ⟶ Y) :
    F.map (intoSource F f) = f ≫ (sourceIso F Y).inv := F.map_preimage _

@[simp] private lemma mapFromSource {X : D} {Y : B} (f : X ⟶ F.obj Y) :
    F.map (fromSource F f) = (sourceIso F X).hom ≫ f := F.map_preimage _

@[simp] private lemma mapBetweenSource {X Y : D} (f : X ⟶ Y) :
    F.map (betweenSource F f) = (sourceIso F X).hom ≫ f ≫ (sourceIso F Y).inv :=
  F.map_preimage _

private def pullExact (E : ExactStructure D) : ExactStructure B where
  conflation i p := E.conflation (F.map i) (F.map p)
  kernel_cokernel := by
    intro X Y Z i p h
    obtain ⟨w, ⟨hi⟩, ⟨hp⟩⟩ := E.kernel_cokernel h
    have w' : i ≫ p = 0 := F.map_injective (by simpa only [Functor.map_comp, Functor.map_zero])
    exact ⟨w',
      ⟨isLimitOfReflects F ((KernelFork.isLimitMapConeEquiv _ _).symm hi)⟩,
      ⟨isColimitOfReflects F ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hp)⟩⟩
  iso_closed := by
    intro X Y Z X' Y' Z' i p i' p' h a b c h₁ h₂
    exact E.iso_closed h (F.mapIso a) (F.mapIso b) (F.mapIso c)
      (by simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg F.map h₁)
      (by simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg F.map h₂)
  id_inflation X := by
    obtain ⟨Z, p, hp⟩ := E.id_inflation (F.obj X)
    refine ⟨sourceObj F Z, intoSource F p, ?_⟩
    rw [F.map_id]
    exact E.iso_closed hp (Iso.refl _) (Iso.refl _) (sourceIso F Z).symm (by simp) (by simp)
  id_deflation Z := by
    obtain ⟨X, i, hi⟩ := E.id_deflation (F.obj Z)
    refine ⟨sourceObj F X, fromSource F i, ?_⟩
    rw [F.map_id]
    exact E.iso_closed hi (sourceIso F X).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  comp_inflation := by
    intro W X Y Z Z' i j p q hp hq
    obtain ⟨V, r, hr⟩ := E.comp_inflation hp hq
    refine ⟨sourceObj F V, intoSource F r, ?_⟩
    rw [Functor.map_comp]
    exact E.iso_closed hr (Iso.refl _) (Iso.refl _) (sourceIso F V).symm (by simp) (by simp)
  comp_deflation := by
    intro W W' X Y Z i j p q hp hq
    obtain ⟨V, r, hr⟩ := E.comp_deflation hp hq
    refine ⟨sourceObj F V, fromSource F r, ?_⟩
    rw [Functor.map_comp]
    exact E.iso_closed hr (sourceIso F V).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  pushout_inflation := by
    intro X Y Z X' i p hp f
    obtain ⟨Y', Z', g, j, q, w, h⟩ := E.pushout_inflation hp (F.map f)
    refine ⟨sourceObj F Y', sourceObj F Z', intoSource F g, intoSource F j,
      betweenSource F q, ?_, ?_⟩
    · apply IsPushout.of_map_of_faithful F
      exact w.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (sourceIso F Y').symm
        (by simp) (by simp) (by simp) (by simp)
    · exact E.iso_closed h (Iso.refl _) (sourceIso F Y').symm (sourceIso F Z').symm
        (by simp) (by simp)
  pullback_deflation := by
    intro X Y Z Z' i p hp f
    obtain ⟨X', Y', g, j, q, w, h⟩ := E.pullback_deflation hp (F.map f)
    refine ⟨sourceObj F X', sourceObj F Y', fromSource F g, betweenSource F j,
      fromSource F q, ?_, ?_⟩
    · apply IsPullback.of_map_of_faithful F
      exact w.of_iso (sourceIso F Y').symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    · exact E.iso_closed h (sourceIso F X').symm (sourceIso F Y').symm (Iso.refl _)
        (by simp) (by simp)

end Transport

section FrobTransport

variable {B D : Type*} [Category B] [Category D] [Preadditive B] [Preadditive D]
variable (F : B ⥤ D) [F.IsEquivalence] [F.Additive] (E : ExactStructure D)

private lemma betweenConflation {X Y Z : D} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hp : E.conflation i p) :
    (pullExact F E).conflation (betweenSource F i) (betweenSource F p) :=
  E.iso_closed hp (sourceIso F X).symm (sourceIso F Y).symm (sourceIso F Z).symm
    (by simp) (by simp)

private lemma projectivePull (P : B) :
    (pullExact F E).IsProjective P ↔ E.IsProjective (F.obj P) := by
  constructor
  · intro h X Y Z i p hp f
    obtain ⟨g, hg⟩ := h (betweenConflation F E hp) (intoSource F f)
    refine ⟨F.map g ≫ (sourceIso F Y).hom, ?_⟩
    have w := congrArg F.map hg
    simp only [Functor.map_comp, mapBetweenSource, mapIntoSource] at w
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (fun a => a ≫ (sourceIso F Z).hom) w
  · intro h X Y Z i p hp f
    obtain ⟨g, hg⟩ := h hp (F.map f)
    exact ⟨F.preimage g, F.map_injective (by simpa only [Functor.map_comp, F.map_preimage])⟩

private lemma injectivePull (I : B) :
    (pullExact F E).IsInjective I ↔ E.IsInjective (F.obj I) := by
  constructor
  · intro h X Y Z i p hp f
    obtain ⟨g, hg⟩ := h (betweenConflation F E hp) (fromSource F f)
    refine ⟨(sourceIso F Y).inv ≫ F.map g, ?_⟩
    have w := congrArg F.map hg
    simp only [Functor.map_comp, mapBetweenSource, mapFromSource] at w
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg (fun a => (sourceIso F X).inv ≫ a) w
  · intro h X Y Z i p hp f
    obtain ⟨g, hg⟩ := h hp (F.map f)
    exact ⟨F.preimage g, F.map_injective (by simpa only [Functor.map_comp, F.map_preimage])⟩

private lemma projectiveIso {P P' : D} (e : P ≅ P') (h : E.IsProjective P') :
    E.IsProjective P := by
  intro X Y Z i p hp f
  obtain ⟨g, hg⟩ := h hp (e.inv ≫ f)
  exact ⟨e.hom ≫ g, by simp [Category.assoc, hg]⟩

private lemma injectiveIso {I I' : D} (e : I ≅ I') (h : E.IsInjective I') :
    E.IsInjective I := by
  intro X Y Z i p hp f
  obtain ⟨g, hg⟩ := h hp (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

private lemma frobeniusPull (h : E.IsFrobenius) : (pullExact F E).IsFrobenius where
  enough_projectives Z := by
    obtain ⟨X, P, i, p, hp, h'⟩ := h.enough_projectives (F.obj Z)
    refine ⟨sourceObj F X, sourceObj F P, betweenSource F i, fromSource F p,
      (projectivePull F E _).mpr (projectiveIso E (sourceIso F P) hp), ?_⟩
    exact E.iso_closed h' (sourceIso F X).symm (sourceIso F P).symm (Iso.refl _)
      (by simp) (by simp)
  enough_injectives X := by
    obtain ⟨I, Z, i, p, hi, h'⟩ := h.enough_injectives (F.obj X)
    refine ⟨sourceObj F I, sourceObj F Z, intoSource F i, betweenSource F p,
      (injectivePull F E _).mpr (injectiveIso E (sourceIso F I) hi), ?_⟩
    exact E.iso_closed h' (Iso.refl _) (sourceIso F I).symm (sourceIso F Z).symm
      (by simp) (by simp)
  projective_iff_injective X :=
    (projectivePull F E X).trans ((h.projective_iff_injective _).trans (injectivePull F E X).symm)

end FrobTransport

private def modelFlip : @Functor (Model.{um} stableModel) (modelCategory.{um, vm} stableModel)
    (Model.{um} stableModel) (modelCategory.{um, vm} stableModel) where
  obj X := X
  map f := ⟨ObjectProperty.homMk (f.down.hom.2, f.down.hom.1)⟩

private def modelSwap : @CategoryTheory.Equivalence (Model.{um} stableModel) (Model.{um} stableModel)
    (modelCategory.{um, vm} stableModel) (modelCategory.{um, vm} stableModel) where
  functor := modelFlip
  inverse := modelFlip
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun _ => by simp; rfl)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun _ => by simp; rfl)

private instance : (modelFlip.{um, vm}).Linear (ULift.{uk} ℚ) where
  map_smul := by intros; rfl

private def modelFlipComm :
    modelFunctor.{um, vm} stableModel ⋙ flip ≅ modelFlip.{um, vm} ⋙ modelFunctor stableModel :=
  NatIso.ofComponents (fun X => stableDim.isoMk (Iso.refl (stableModel X.down).obj)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private lemma modelNoDuality :
    ¬ HasCalabiYauDuality (ULift.{uk} ℚ) (modelSwap.{um, vm}).functor := by
  rintro ⟨α, h₁, h₂⟩
  let X : Model.{um} stableModel := ⟨1⟩
  let e : X ⟶ X := ⟨ObjectProperty.homMk (𝟙 _, 0)⟩
  have comm (f : X ⟶ X) : e ≫ f = f ≫ e := by
    apply ULift.ext
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact (Category.id_comp f.down.hom.1).trans (Category.comp_id f.down.hom.1).symm
    · exact zero_comp.trans comp_zero.symm
  have hf : Linear.leftComp (ULift.{uk} ℚ) X e = Linear.rightComp (ULift.{uk} ℚ) X e :=
    LinearMap.ext comm
  let t : X ⟶ (modelSwap.{um, vm}).functor.obj X := e
  obtain ⟨ℓ, hℓ⟩ := (α X X).surjective t
  have bad : t ≫ (modelSwap.{um, vm}).functor.map e = e ≫ t := by
    rw [← hℓ, ← h₁ e ℓ, ← h₂ e ℓ, hf]
  have hb := congrArg (fun f : X ⟶ (modelSwap.{um, vm}).functor.obj X =>
    f.down.hom.1.hom (fun _ => (1 : ℚ)) (show Fin 1 from 0)) bad
  change (0 : ℚ) = 1 at hb
  exact zero_ne_one hb

private def modelHomBasis (X Y : Model.{um} stableModel) :
    Module.Basis (Fin (Module.finrank ℚ (stableModel X.down ⟶ stableModel Y.down)))
      (ULift.{uk} ℚ) (X ⟶ Y) := by
  change Module.Basis _ (ULift.{uk} ℚ) (ULift.{vm} (stableModel X.down ⟶ stableModel Y.down))
  exact ((Module.finBasis ℚ _).map ULift.moduleEquiv.symm).mapCoeffs
    (ULift.ringEquiv : ULift.{uk} ℚ ≃+* ℚ).symm (fun _ _ => rfl)

private lemma modelHomFinite (X Y : Model.{um} stableModel) :
    FiniteDimensional (ULift.{uk} ℚ) (X ⟶ Y) :=
  Module.Finite.of_basis (modelHomBasis X Y)

private lemma modelHomRank (X Y : Model.{um} stableModel) :
    Module.finrank (ULift.{uk} ℚ) (X ⟶ Y) =
      Module.finrank ℚ (stableModel X.down ⟶ stableModel Y.down) :=
  (Module.finrank_eq_card_basis (modelHomBasis X Y)).trans (Fintype.card_fin _)

section PullStable

variable {B C₀ D S₀ : Type*} [Category B] [Category C₀] [Category D] [Category S₀]
  [Preadditive B] [Preadditive C₀] [Preadditive D] [Preadditive S₀]
variable (F : B ⥤ C₀) [F.IsEquivalence] [F.Additive]
  (G : D ⥤ S₀) [G.IsEquivalence] [G.Additive]
  (E : ExactStructure C₀) (Q : C₀ ⥤ S₀)

private abbrev pullQ : B ⥤ D := F ⋙ Q ⋙ G.asEquivalence.inverse

private lemma quotientPull (hQ : IsStableQuotient E Q) :
    IsStableQuotient (pullExact F E) (pullQ F G Q) := by
  letI := hQ.additive
  letI := hQ.full
  letI := hQ.essSurj
  letI : G.asEquivalence.functor.Additive := ‹G.Additive›
  letI : G.asEquivalence.inverse.Additive := G.asEquivalence.inverse_additive
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro X Y f
  have hz : (pullQ F G Q).map f = 0 ↔ Q.map (F.map f) = 0 := by
    change G.asEquivalence.inverse.map (Q.map (F.map f)) = 0 ↔ _
    rw [← Functor.map_zero G.asEquivalence.inverse, Functor.map_injective_iff]
  rw [hz, hQ.kernel]
  constructor
  · rintro ⟨P, g, h, hp, eq⟩
    refine ⟨sourceObj F P, intoSource F g, fromSource F h,
      (projectivePull F E _).mpr (projectiveIso E (sourceIso F P) hp), ?_⟩
    apply F.map_injective
    simpa using eq
  · rintro ⟨P, g, h, hp, rfl⟩
    exact ⟨F.obj P, F.map g, F.map h, (projectivePull F E _).mp hp, F.map_comp _ _⟩

end PullStable

section PullSuspension

variable {B C₀ D S₀ : Type*} [Category B] [Category C₀] [Category D] [Category S₀]
  [Preadditive B] [Preadditive C₀] [Preadditive D] [Preadditive S₀]
variable (F : B ⥤ C₀) [F.IsEquivalence] [F.Additive]
  (G : D ⥤ S₀) [G.IsEquivalence]
  (E : ExactStructure C₀) (Q : C₀ ⥤ S₀)

private def quotientCounit : pullQ F G Q ⋙ G ≅ F ⋙ Q :=
  NatIso.ofComponents (fun X => sourceIso G (Q.obj (F.obj X))) (by
    intro X Y f
    exact G.asEquivalence.counitIso.hom.naturality (Q.map (F.map f)))

private def suspensionPull {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    [Linear k₁ S₀] [Linear k₂ D] (T₀ : S₀ ≌ S₀) (T : D ≌ D)
    (s : IsStableSuspension (k := k₁) E Q T₀) (hT : T.functor.Linear k₂)
    (τ : G ⋙ T₀.functor ≅ T.functor ⋙ G) :
    IsStableSuspension (k := k₂) (pullExact F E) (pullQ F G Q) T := by
  let Q' := pullQ F G Q
  let I (X : B) := s.injectiveObject (F.obj X)
  let Z (X : B) := s.cokernelObject (F.obj X)
  let c := quotientCounit F G Q
  let δ (X : B) : G.obj (Q'.obj (sourceObj F (Z X))) ≅ G.obj (T.functor.obj (Q'.obj X)) :=
    c.app (sourceObj F (Z X)) ≪≫ Q.mapIso (sourceIso F (Z X)) ≪≫ s.iso (F.obj X) ≪≫
      T₀.functor.mapIso (c.app X).symm ≪≫ τ.app (Q'.obj X)
  refine
    { linear := hT
      injectiveObject := fun X => sourceObj F (I X)
      cokernelObject := fun X => sourceObj F (Z X)
      ι := fun X => intoSource F (s.ι (F.obj X))
      π := fun X => betweenSource F (s.π (F.obj X))
      injective := fun X => (injectivePull F E _).mpr
        (injectiveIso E (sourceIso F (I X)) (s.injective (F.obj X)))
      conflation := fun X => E.iso_closed (s.conflation (F.obj X))
        (Iso.refl _) (sourceIso F (I X)).symm (sourceIso F (Z X)).symm
        (by simp) (by simp)
      iso := fun X => G.preimageIso (δ X)
      map_eq := ?_ }
  intro X Y f g h w₁ w₂
  let g' := (sourceIso F (I X)).inv ≫ F.map g ≫ (sourceIso F (I Y)).hom
  let h' := (sourceIso F (Z X)).inv ≫ F.map h ≫ (sourceIso F (Z Y)).hom
  have w₁' : F.map f ≫ s.ι (F.obj Y) = s.ι (F.obj X) ≫ g' := by
    have w := congrArg F.map w₁
    simp only [Functor.map_comp, mapIntoSource] at w
    simpa only [g', Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun a => a ≫ (sourceIso F (I Y)).hom) w
  have w₂' : g' ≫ s.π (F.obj Y) = s.π (F.obj X) ≫ h' := by
    have w := congrArg F.map w₂
    simp only [Functor.map_comp, mapBetweenSource] at w
    simpa only [g', h', Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using
      congrArg (fun a => (sourceIso F (I X)).inv ≫ a ≫ (sourceIso F (Z Y)).hom) w
  have eq := s.map_eq (F.map f) g' h' w₁' w₂'
  have hc : G.map (Q'.map h) ≫ (c.app (sourceObj F (Z Y))).hom =
      (c.app (sourceObj F (Z X))).hom ≫ Q.map (F.map h) :=
    c.hom.naturality h
  have hz : Q.map (F.map h) ≫ Q.map (sourceIso F (Z Y)).hom =
      Q.map (sourceIso F (Z X)).hom ≫ Q.map h' := by
    rw [← Q.map_comp, ← Q.map_comp]
    simp [h']
  have hf : Q.map (F.map f) ≫ (c.app Y).inv = (c.app X).inv ≫ G.map (Q'.map f) :=
    c.inv.naturality f
  have hTf : T₀.functor.map (Q.map (F.map f)) ≫ T₀.functor.map (c.app Y).inv =
      T₀.functor.map (c.app X).inv ≫ T₀.functor.map (G.map (Q'.map f)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  have hτ : T₀.functor.map (G.map (Q'.map f)) ≫ (τ.app (Q'.obj Y)).hom =
      (τ.app (Q'.obj X)).hom ≫ G.map (T.functor.map (Q'.map f)) :=
    τ.hom.naturality (Q'.map f)
  apply G.map_injective
  simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  change G.map (Q'.map h) ≫ (δ Y).hom = (δ X).hom ≫ G.map (T.functor.map (Q'.map f))
  simp only [δ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (G.map (Q'.map h)), hc]
  simp only [Category.assoc]
  rw [← Category.assoc (Q.map (F.map h)), hz]
  simp only [Category.assoc]
  rw [← Category.assoc (Q.map h'), eq]
  simp only [Category.assoc]
  rw [← Category.assoc (T₀.functor.map (Q.map (F.map f))), hTf]
  simp only [Category.assoc]
  rw [hτ]

end PullSuspension

universe uC vC uS vS

private lemma liftedCounterexample (H :
    ∀ {k : Type uk} {B : Type uC} {D : Type uS} [Field k]
      [Category.{vC} B] [Preadditive B] [Category.{vS} D] [Preadditive D] [Linear k D]
      [HasFiniteBiproducts B] (E : ExactStructure B) (_ : E.IsFrobenius)
      (Q : B ⥤ D) (_ : IsStableQuotient E Q)
      (T : D ≌ D) (_ : IsStableSuspension (k := k) E Q T) (m : ℤ)
      (_ : ∀ X Y : B, FiniteDimensional k (Q.obj X ⟶ Q.obj Y))
      (_ : ∀ X Y : B, Module.finrank k (Q.obj X ⟶ Q.obj Y) =
        Module.finrank k (Q.obj Y ⟶ (T ^ m).functor.obj (Q.obj X))),
      HasCalabiYauDuality k (T ^ m).functor) : False := by
  let F := modelFunctor.{uC, vC} complexModel
  let G := modelFunctor.{uS, vS} stableModel
  letI : F.IsEquivalence := (modelEquivalence complexModel complexModel_surj).isEquivalence_functor
  letI : G.IsEquivalence := (modelEquivalence stableModel stableModel_surj).isEquivalence_functor
  letI : HasFiniteProducts (Model.{uC} complexModel) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  letI : HasFiniteBiproducts (Model.{uC} complexModel) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let Q := pullQ F G quotient
  let T := modelSwap.{uS, vS}
  have h := @H (ULift.{uk} ℚ) (Model.{uC} complexModel) (Model.{uS} stableModel)
    _ _ _ _ _ _ _ (pullExact F exactC) (frobeniusPull F exactC frobeniusC)
    Q (quotientPull F G exactC quotient stableC)
    T (suspensionPull F G exactC quotient swap T suspensionC
      (inferInstanceAs (modelFlip.{uS, vS}.Linear (ULift.{uk} ℚ))) modelFlipComm)
    1 (fun X Y => modelHomFinite (Q.obj X) (Q.obj Y)) (by
      intro X Y
      rw [CategoryTheory.Equivalence.pow_one]
      change Module.finrank (ULift.{uk} ℚ) (Q.obj X ⟶ Q.obj Y) =
        Module.finrank (ULift.{uk} ℚ) (Q.obj Y ⟶ Q.obj X)
      rw [modelHomRank, modelHomRank]
      exact stableRank (stableModel (Q.obj X).down) (stableModel (Q.obj Y).down))
  rw [CategoryTheory.Equivalence.pow_one] at h
  exact modelNoDuality h

end

end OMA.Mo335890

open OMA.Mo335890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335890.main) := by
  intro H
  exact liftedCounterexample H
