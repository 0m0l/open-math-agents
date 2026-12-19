import OMAStatements.S_mo_479793

/-!
# Disproof of mo-479793: Quasi-abelian categories and vector spaces

Source: https://mathoverflow.net/questions/479793
Credit: @Andyi955

We construct an abelian (hence quasi-abelian and Quillen exact), Artinian,
C-linear, essentially small, Hom-finite category C that admits no exact
faithful functor to the category of finite-dimensional complex vector spaces.

Specifically, C is the full subcategory of `ℕᵒᵖ ⥤ FGModuleCat.{0} ℂ` consisting
of diagrams `V₀ ← V₁ ← V₂ ← ...` of finite-dimensional complex vector spaces
whose transition maps `V_{n+1} → V_n` are isomorphisms for all sufficiently
large n. The constant diagram `M_ge 0` (ℂ at every vertex, identity transition
maps) is Artinian yet contains an infinite strictly ascending chain of
subobjects `M_le 0 ⊂ M_le 1 ⊂ ... ⊂ M_ge 0` with nonzero quotients `S (k + 1)`,
making any exact faithful functor to finite-dimensional vector spaces impossible.
-/

namespace OMA.S_mo_479793_Proof

open CategoryTheory Limits Opposite ZeroObject
open OMA.S_mo_479793

/-! ### Part 1: Canonical Quillen exact structure on any abelian category -/

section AbelianExact

private lemma shortExact_of_mono_cokernel {C : Type 1} [Category.{0} C] [Abelian C]
    {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact where
  exact := by
    have hK : IsLimit (KernelFork.ofι i (cokernel.condition i)) :=
      Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ (cokernel.π i) (cokernel.condition i))
        (cokernelIsCokernel i)
    exact ShortComplex.exact_of_f_is_kernel _ hK
  mono_f := inferInstance
  epi_g := inferInstance

private lemma shortExact_of_epi_kernel {C : Type 1} [Category.{0} C] [Abelian C]
    {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact where
  exact := by
    have hC : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
      Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
        (kernelIsKernel p)
    exact ShortComplex.exact_of_g_is_cokernel _ hC
  mono_f := inferInstance
  epi_g := inferInstance

private lemma isInflation_of_mono {C : Type 1} [Category.{0} C] [Abelian C]
    {X Y : C} (i : X ⟶ Y) [Mono i] :
    IsInflation { S : ShortComplex C | S.ShortExact } i :=
  ⟨cokernel i, cokernel.π i, cokernel.condition i, shortExact_of_mono_cokernel i⟩

private lemma isDeflation_of_epi {C : Type 1} [Category.{0} C] [Abelian C]
    {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    IsDeflation { S : ShortComplex C | S.ShortExact } p :=
  ⟨kernel p, kernel.ι p, kernel.condition p, shortExact_of_epi_kernel p⟩

private lemma mono_of_isInflation {C : Type 1} [Category.{0} C] [Abelian C]
    {X Y : C} {i : X ⟶ Y}
    (hi : IsInflation { S : ShortComplex C | S.ShortExact } i) : Mono i := by
  rcases hi with ⟨_, _, _, hS⟩
  exact hS.mono_f

private lemma epi_of_isDeflation {C : Type 1} [Category.{0} C] [Abelian C]
    {Y Z : C} {p : Y ⟶ Z}
    (hp : IsDeflation { S : ShortComplex C | S.ShortExact } p) : Epi p := by
  rcases hp with ⟨_, _, _, hS⟩
  exact hS.epi_g

/-- Every abelian category carries a canonical Quillen exact structure whose
conflations are all short exact sequences. -/
private def abelianExactStructure (C : Type 1) [Category.{0} C] [Abelian C] :
    QuillenExactStructure C where
  conflations := { S : ShortComplex C | S.ShortExact }
  isKernelCokernelPair S hS := ⟨⟨hS.fIsKernel⟩, ⟨hS.gIsCokernel⟩⟩
  closed_iso := fun ⟨e⟩ hS => ShortComplex.shortExact_of_iso e hS
  id_inflation X := isInflation_of_mono (𝟙 X)
  id_deflation X := isDeflation_of_epi (𝟙 X)
  comp_inflation := fun {X Y Z} {i j} hi hj => by
    have : Mono i := mono_of_isInflation hi
    have : Mono j := mono_of_isInflation hj
    exact isInflation_of_mono (i ≫ j)
  comp_deflation := fun {X Y Z} {p q} hp hq => by
    have : Epi p := epi_of_isDeflation hp
    have : Epi q := epi_of_isDeflation hq
    exact isDeflation_of_epi (p ≫ q)
  pushout_inflation := fun {X Y X'} {i} u hi => by
    have : Mono i := mono_of_isInflation hi
    have : Mono (pushout.inr i u) := Abelian.mono_pushout_of_mono_f i u
    exact ⟨pushout i u, pushout.inl i u, pushout.inr i u,
      IsPushout.of_hasPushout i u, isInflation_of_mono (pushout.inr i u)⟩
  pullback_deflation := fun {Y Z Z'} {p} v hp => by
    have : Epi p := epi_of_isDeflation hp
    have : Epi (pullback.snd p v) := Abelian.epi_pullback_of_epi_f p v
    exact ⟨pullback p v, pullback.fst p v, pullback.snd p v,
      IsPullback.of_hasPullback p v, isDeflation_of_epi (pullback.snd p v)⟩

end AbelianExact

/-! ### Part 2: The stabilizing functor category -/

private abbrev BaseCat := ℕᵒᵖ ⥤ FGModuleCat.{0} ℂ

private def stepHom (n : ℕ) : Opposite.op (n + 1) ⟶ Opposite.op n :=
  (homOfLE (Nat.le_succ n)).op

private def leHom {m n : ℕ} (h : m ≤ n) : Opposite.op n ⟶ Opposite.op m :=
  (homOfLE h).op

/-- A functor `ℕᵒᵖ ⥤ FGModuleCat ℂ` is stabilizing if its transition maps
`F(n+1) → F(n)` are isomorphisms for all sufficiently large `n`. -/
private def isStabilizing : ObjectProperty BaseCat :=
  fun F => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsIso (F.map (stepHom n))

private lemma isStabilizing_of_iso {F G : BaseCat} (e : F ≅ G) (hF : isStabilizing F) :
    isStabilizing G := by
  rcases hF with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  have hcomm : G.map (stepHom n) =
      e.inv.app (op (n + 1)) ≫ F.map (stepHom n) ≫ e.hom.app (op n) := by
    rw [e.hom.naturality (stepHom n), Iso.inv_hom_id_app_assoc]
  rw [hcomm]
  infer_instance

private instance : isStabilizing.IsClosedUnderIsomorphisms where
  of_iso e hF := isStabilizing_of_iso e hF

private instance : isStabilizing.ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero BaseCat, ⟨0, fun n _ => by
    have hz1 : IsZero ((0 : BaseCat).obj (op (n + 1))) :=
      (Limits.isZero_zero BaseCat).obj _
    have hz2 : IsZero ((0 : BaseCat).obj (op n)) :=
      (Limits.isZero_zero BaseCat).obj _
    exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩⟩⟩

private lemma isIso_map_of_isLimit_binaryFan {F G : BaseCat}
    {B : BinaryFan F G} (hB : IsLimit B) (n : ℕ)
    [hF : IsIso (F.map (stepHom n))] [hG : IsIso (G.map (stepHom n))] :
    IsIso (B.pt.map (stepHom n)) := by
  let ev1 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op (n + 1))
  let ev0 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)
  let bF1 : B.pt.obj (op (n + 1)) ⟶ F.obj (op (n + 1)) := B.fst.app (op (n + 1))
  let bG1 : B.pt.obj (op (n + 1)) ⟶ G.obj (op (n + 1)) := B.snd.app (op (n + 1))
  let bF0 : B.pt.obj (op n) ⟶ F.obj (op n) := B.fst.app (op n)
  let bG0 : B.pt.obj (op n) ⟶ G.obj (op n) := B.snd.app (op n)
  let hB1 : IsLimit (BinaryFan.mk bF1 bG1) :=
    BinaryFan.isLimitMapConeEquiv (isLimitOfPreserves ev1 hB)
  let hB0 : IsLimit (BinaryFan.mk bF0 bG0) :=
    BinaryFan.isLimitMapConeEquiv (isLimitOfPreserves ev0 hB)
  let invMap : B.pt.obj (op n) ⟶ B.pt.obj (op (n + 1)) :=
    hB1.lift (BinaryFan.mk (bF0 ≫ inv (F.map (stepHom n))) (bG0 ≫ inv (G.map (stepHom n))))
  have hnatL : B.pt.map (stepHom n) ≫ bF0 = bF1 ≫ F.map (stepHom n) :=
    B.fst.naturality (stepHom n)
  have hnatR : B.pt.map (stepHom n) ≫ bG0 = bG1 ≫ G.map (stepHom n) :=
    B.snd.naturality (stepHom n)
  have hfacL : invMap ≫ bF1 = bF0 ≫ inv (F.map (stepHom n)) :=
    hB1.fac _ ⟨WalkingPair.left⟩
  have hfacR : invMap ≫ bG1 = bG0 ≫ inv (G.map (stepHom n)) :=
    hB1.fac _ ⟨WalkingPair.right⟩
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply BinaryFan.IsLimit.hom_ext hB1
    · change (B.pt.map (stepHom n) ≫ invMap) ≫ bF1 = 𝟙 _ ≫ bF1
      rw [Category.assoc, Category.id_comp, hfacL, reassoc_of% hnatL,
        IsIso.hom_inv_id, Category.comp_id]
    · change (B.pt.map (stepHom n) ≫ invMap) ≫ bG1 = 𝟙 _ ≫ bG1
      rw [Category.assoc, Category.id_comp, hfacR, reassoc_of% hnatR,
        IsIso.hom_inv_id, Category.comp_id]
  · apply BinaryFan.IsLimit.hom_ext hB0
    · change (invMap ≫ B.pt.map (stepHom n)) ≫ bF0 = 𝟙 _ ≫ bF0
      rw [Category.assoc, Category.id_comp, hnatL, reassoc_of% hfacL,
        IsIso.inv_hom_id, Category.comp_id]
    · change (invMap ≫ B.pt.map (stepHom n)) ≫ bG0 = 𝟙 _ ≫ bG0
      rw [Category.assoc, Category.id_comp, hnatR, reassoc_of% hfacR,
        IsIso.inv_hom_id, Category.comp_id]

private instance : isStabilizing.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have hL : isStabilizing (p.diag.obj ⟨WalkingPair.left⟩) := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hR : isStabilizing (p.diag.obj ⟨WalkingPair.right⟩) := p.prop_diag_obj ⟨WalkingPair.right⟩
    rcases hL with ⟨N₁, hN₁⟩
    rcases hR with ⟨N₂, hN₂⟩
    let B : BinaryFan (p.diag.obj ⟨WalkingPair.left⟩) (p.diag.obj ⟨WalkingPair.right⟩) :=
      BinaryFan.mk (p.π.app ⟨WalkingPair.left⟩) (p.π.app ⟨WalkingPair.right⟩)
    have hB : IsLimit B := by
      refine BinaryFan.IsLimit.mk _
        (fun f g => p.isLimit.lift
          { pt := _
            π := Discrete.natTrans (fun ⟨j⟩ => match j with
              | WalkingPair.left => f
              | WalkingPair.right => g) })
        (fun f g => p.isLimit.fac _ ⟨WalkingPair.left⟩)
        (fun f g => p.isLimit.fac _ ⟨WalkingPair.right⟩)
        (fun f g m hm₁ hm₂ => by
          let c : Cone p.diag :=
            { pt := _
              π := Discrete.natTrans (fun ⟨j⟩ => match j with
                | WalkingPair.left => f
                | WalkingPair.right => g) }
          exact p.isLimit.hom_ext (fun ⟨j⟩ => by
            cases j
            · exact hm₁.trans (p.isLimit.fac c ⟨WalkingPair.left⟩).symm
            · exact hm₂.trans (p.isLimit.fac c ⟨WalkingPair.right⟩).symm))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have := hN₁ n (le_trans (le_max_left _ _) hn)
    have := hN₂ n (le_trans (le_max_right _ _) hn)
    exact isIso_map_of_isLimit_binaryFan hB n

private instance : isStabilizing.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

private lemma isIso_map_of_isLimit_kernelFork {F G : BaseCat} {f : F ⟶ G}
    {k : KernelFork f} (hk : IsLimit k) (n : ℕ)
    [IsIso (F.map (stepHom n))] [IsIso (G.map (stepHom n))] :
    IsIso (k.pt.map (stepHom n)) := by
  let ev1 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op (n + 1))
  let ev0 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)
  have hzero1 : k.ι.app (op (n + 1)) ≫ f.app (op (n + 1)) = 0 :=
    congrArg (fun t : k.pt ⟶ G => t.app (op (n + 1))) k.condition
  have hzero0 : k.ι.app (op n) ≫ f.app (op n) = 0 :=
    congrArg (fun t : k.pt ⟶ G => t.app (op n)) k.condition
  let hk1 : IsLimit (KernelFork.ofι (k.ι.app (op (n + 1))) hzero1) :=
    (KernelFork.isLimitMapConeEquiv k ev1).1 (isLimitOfPreserves ev1 hk)
  let hk0 : IsLimit (KernelFork.ofι (k.ι.app (op n)) hzero0) :=
    (KernelFork.isLimitMapConeEquiv k ev0).1 (isLimitOfPreserves ev0 hk)
  have hcond : (k.ι.app (op n) ≫ inv (F.map (stepHom n))) ≫ f.app (op (n + 1)) = 0 := by
    rw [← cancel_mono (G.map (stepHom n)), Category.assoc, Category.assoc,
      ← f.naturality (stepHom n), IsIso.inv_hom_id_assoc, hzero0, zero_comp]
  let invMap : k.pt.obj (op n) ⟶ k.pt.obj (op (n + 1)) :=
    hk1.lift (KernelFork.ofι (k.ι.app (op n) ≫ inv (F.map (stepHom n))) hcond)
  have hfac : invMap ≫ k.ι.app (op (n + 1)) = k.ι.app (op n) ≫ inv (F.map (stepHom n)) :=
    hk1.fac _ WalkingParallelPair.zero
  have hnat : k.pt.map (stepHom n) ≫ k.ι.app (op n) =
      k.ι.app (op (n + 1)) ≫ F.map (stepHom n) := k.ι.naturality (stepHom n)
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply Fork.IsLimit.hom_ext hk1
    simp only [KernelFork.ι_ofι, Category.assoc, Category.id_comp, hfac, reassoc_of% hnat,
      IsIso.hom_inv_id, Category.comp_id]
  · apply Fork.IsLimit.hom_ext hk0
    simp only [KernelFork.ι_ofι, Category.assoc, Category.id_comp, hnat, reassoc_of% hfac,
      IsIso.inv_hom_id, Category.comp_id]

private instance : isStabilizing.IsClosedUnderKernels where
  kernels_le := by
    rintro X ⟨f, k, hk, hF, hG⟩
    rcases hF with ⟨N₁, hN₁⟩
    rcases hG with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have := hN₁ n (le_trans (le_max_left _ _) hn)
    have := hN₂ n (le_trans (le_max_right _ _) hn)
    exact isIso_map_of_isLimit_kernelFork hk n

private lemma isIso_map_of_isColimit_cokernelCofork {F G : BaseCat} {f : F ⟶ G}
    {c : CokernelCofork f} (hc : IsColimit c) (n : ℕ)
    [IsIso (F.map (stepHom n))] [IsIso (G.map (stepHom n))] :
    IsIso (c.pt.map (stepHom n)) := by
  let ev1 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op (n + 1))
  let ev0 := (evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)
  have hzero1 : f.app (op (n + 1)) ≫ c.π.app (op (n + 1)) = 0 :=
    congrArg (fun t : F ⟶ c.pt => t.app (op (n + 1))) c.condition
  have hzero0 : f.app (op n) ≫ c.π.app (op n) = 0 :=
    congrArg (fun t : F ⟶ c.pt => t.app (op n)) c.condition
  let hc1 : IsColimit (CokernelCofork.ofπ (c.π.app (op (n + 1))) hzero1) :=
    (CokernelCofork.isColimitMapCoconeEquiv c ev1).1 (isColimitOfPreserves ev1 hc)
  let hc0 : IsColimit (CokernelCofork.ofπ (c.π.app (op n)) hzero0) :=
    (CokernelCofork.isColimitMapCoconeEquiv c ev0).1 (isColimitOfPreserves ev0 hc)
  have hcond : f.app (op n) ≫ (inv (G.map (stepHom n)) ≫ c.π.app (op (n + 1))) = 0 := by
    rw [← cancel_epi (F.map (stepHom n)), ← Category.assoc, ← Category.assoc,
      f.naturality (stepHom n), Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
      hzero1, comp_zero]
  let invMap : c.pt.obj (op n) ⟶ c.pt.obj (op (n + 1)) :=
    hc0.desc (CokernelCofork.ofπ (inv (G.map (stepHom n)) ≫ c.π.app (op (n + 1))) hcond)
  have hfac : c.π.app (op n) ≫ invMap = inv (G.map (stepHom n)) ≫ c.π.app (op (n + 1)) :=
    hc0.fac _ WalkingParallelPair.one
  have hnat : G.map (stepHom n) ≫ c.π.app (op n) =
      c.π.app (op (n + 1)) ≫ c.pt.map (stepHom n) := c.π.naturality (stepHom n)
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply Cofork.IsColimit.hom_ext hc1
    simp only [CokernelCofork.π_ofπ]
    rw [← Category.assoc, ← hnat, Category.assoc, hfac, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · apply Cofork.IsColimit.hom_ext hc0
    simp only [CokernelCofork.π_ofπ]
    rw [← Category.assoc, hfac, Category.assoc, ← hnat, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

private instance : isStabilizing.IsClosedUnderCokernels where
  cokernels_le := by
    rintro X ⟨f, c, hc, hF, hG⟩
    rcases hF with ⟨N₁, hN₁⟩
    rcases hG with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have := hN₁ n (le_trans (le_max_left _ _) hn)
    have := hN₂ n (le_trans (le_max_right _ _) hn)
    exact isIso_map_of_isColimit_cokernelCofork hc n

private abbrev StabCat : Type 1 := isStabilizing.FullSubcategory

private lemma isIso_leHom {F : BaseCat} {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → IsIso (F.map (stepHom n))) :
    ∀ {m n : ℕ} (_ : N ≤ m) (hmn : m ≤ n), IsIso (F.map (leHom hmn)) := by
  intro m n hm hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    have : leHom hmn = 𝟙 (op 0) := Subsingleton.elim _ _
    rw [this, F.map_id]
    infer_instance
  | succ n ih =>
    by_cases h : m ≤ n
    · have hcomp : leHom hmn = stepHom n ≫ leHom h := Subsingleton.elim _ _
      rw [hcomp, F.map_comp]
      have := hN n (le_trans hm h)
      have := ih h
      infer_instance
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      have : leHom hmn = 𝟙 (op (n + 1)) := Subsingleton.elim _ _
      rw [this, F.map_id]
      infer_instance

/-! ### Part 3: EssentiallySmall, Hom-finite, and Artinian for `StabCat` -/

private instance : EssentiallySmall.{0} BaseCat := by
  let e : FGModuleCat.{0} ℂ ≌ SmallModel.{0} (FGModuleCat.{0} ℂ) :=
    equivSmallModel.{0} (FGModuleCat.{0} ℂ)
  let eF : BaseCat ≌ (ℕᵒᵖ ⥤ SmallModel.{0} (FGModuleCat.{0} ℂ)) :=
    Equivalence.congrRight e
  exact ⟨ℕᵒᵖ ⥤ SmallModel.{0} (FGModuleCat.{0} ℂ), inferInstance, ⟨eF⟩⟩

private instance : EssentiallySmall.{0} StabCat :=
  essentiallySmall_of_fully_faithful isStabilizing.ι

private lemma stabCat_hom_finite (X Y : StabCat) : Module.Finite ℂ (X ⟶ Y) := by
  rcases X.property with ⟨N₁, _⟩
  rcases Y.property with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  let φ : (X ⟶ Y) →ₗ[ℂ] (∀ i : Fin (N + 1), X.obj.obj (op i.val) ⟶ Y.obj.obj (op i.val)) :=
    { toFun := fun f i => f.hom.app (op i.val)
      map_add' := fun f g => by ext i; rfl
      map_smul' := fun c f => by ext i; rfl }
  have hφ : Function.Injective φ := by
    intro f g hfg
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨n⟩
    induction n with
    | zero =>
      exact congrFun hfg ⟨0, Nat.zero_lt_succ N⟩
    | succ n ih =>
      by_cases hlt : n + 1 < N + 1
      · exact congrFun hfg ⟨n + 1, hlt⟩
      · have hge : N₂ ≤ n := by omega
        have := hN₂ n hge
        rw [← cancel_mono (Y.obj.map (stepHom n))]
        have hf := f.hom.naturality (stepHom n)
        have hg := g.hom.naturality (stepHom n)
        rw [← hf, ← hg, ih]
  have : ∀ i : Fin (N + 1), Module.Finite ℂ (X.obj.obj (op i.val) ⟶ Y.obj.obj (op i.val)) := by
    intro i
    let e : (X.obj.obj (op i.val) ⟶ Y.obj.obj (op i.val)) ≃ₗ[ℂ]
        (X.obj.obj (op i.val) →ₗ[ℂ] Y.obj.obj (op i.val)) :=
      { toFun := fun f => f.hom.hom
        invFun := fun f => FGModuleCat.ofHom f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e.symm
  exact Module.Finite.of_injective φ hφ

private lemma mono_app_injective {X Y : StabCat} (f : X ⟶ Y) [Mono f] (n : ℕ) :
    Function.Injective (f.hom.app (op n)).hom.hom := by
  have : Mono f.hom := (isStabilizing.preservesMonomorphisms_ι_of_isNormalEpiCategory).preserves f
  have : Mono (f.hom.app (op n)) :=
    ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)).map_mono f.hom
  have hm : Mono ((forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)).map (f.hom.app (op n))) :=
    inferInstance
  exact (ModuleCat.mono_iff_injective _).1 hm

private noncomputable def subobjRange {X : StabCat} (S : Subobject X) (n : ℕ) :
    Submodule ℂ (X.obj.obj (op n)) :=
  LinearMap.range (S.arrow.hom.app (op n)).hom.hom

private lemma subobjRange_mono {X : StabCat} {S₁ S₂ : Subobject X} (h : S₁ ≤ S₂) (n : ℕ) :
    subobjRange S₁ n ≤ subobjRange S₂ n := by
  rintro x ⟨y, rfl⟩
  let g : (S₁ : StabCat) ⟶ (S₂ : StabCat) := Subobject.ofLE S₁ S₂ h
  refine ⟨(g.hom.app (op n)).hom.hom y, ?_⟩
  have hcomp : g ≫ S₂.arrow = S₁.arrow := Subobject.ofLE_arrow h
  have happ := congrArg (fun t : (S₁ : StabCat) ⟶ X => (t.hom.app (op n)).hom.hom y) hcomp
  simpa using happ

private lemma subobject_le_of_range_le {X : StabCat} {S₁ S₂ : Subobject X}
    (h : ∀ n : ℕ, subobjRange S₁ n ≤ subobjRange S₂ n) : S₁ ≤ S₂ := by
  have hinj : ∀ n : ℕ, Function.Injective (S₂.arrow.hom.app (op n)).hom.hom :=
    mono_app_injective S₂.arrow
  have hex : ∀ (n : ℕ) (y : (S₁ : StabCat).obj.obj (op n)),
      ∃ z : (S₂ : StabCat).obj.obj (op n),
        (S₂.arrow.hom.app (op n)).hom.hom z = (S₁.arrow.hom.app (op n)).hom.hom y := by
    intro n y
    exact h n ⟨y, rfl⟩
  let appFun : ∀ n : ℕ, (S₁ : StabCat).obj.obj (op n) → (S₂ : StabCat).obj.obj (op n) :=
    fun n y => Classical.choose (hex n y)
  have happSpec : ∀ (n : ℕ) (y : (S₁ : StabCat).obj.obj (op n)),
      (S₂.arrow.hom.app (op n)).hom.hom (appFun n y) = (S₁.arrow.hom.app (op n)).hom.hom y :=
    fun n y => Classical.choose_spec (hex n y)
  let appLin : ∀ n : ℕ, (S₁ : StabCat).obj.obj (op n) ⟶ (S₂ : StabCat).obj.obj (op n) :=
    fun n => FGModuleCat.ofHom
      { toFun := appFun n
        map_add' := fun a b => hinj n (by
          rw [map_add, happSpec, happSpec, happSpec, map_add])
        map_smul' := fun c a => hinj n (by
          rw [map_smul, happSpec, happSpec, map_smul, RingHom.id_apply]) }
  let g : (S₁ : StabCat) ⟶ (S₂ : StabCat) :=
    ObjectProperty.homMk
      { app := fun ⟨n⟩ => appLin n
        naturality := fun ⟨m⟩ ⟨n⟩ f => by
          ext y
          apply hinj n
          have hlhs : (S₂.arrow.hom.app (op n)).hom.hom
              ((((S₁ : StabCat).obj.map f ≫ appLin n).hom).hom y) =
              (S₁.arrow.hom.app (op n)).hom.hom (((S₁ : StabCat).obj.map f).hom.hom y) :=
            happSpec n (((S₁ : StabCat).obj.map f).hom.hom y)
          have hrhs : (S₂.arrow.hom.app (op n)).hom.hom
              (((appLin m ≫ (S₂ : StabCat).obj.map f).hom).hom y) =
              (X.obj.map f).hom.hom ((S₁.arrow.hom.app (op m)).hom.hom y) := by
            have hnat2 := congrArg (fun t : (S₂ : StabCat).obj.obj (op m) ⟶ X.obj.obj (op n) =>
              t.hom.hom (appFun m y)) (S₂.arrow.hom.naturality f)
            dsimp at hnat2
            rw [← happSpec m y]
            exact hnat2
          have hnat1 := congrArg (fun t : (S₁ : StabCat).obj.obj (op m) ⟶ X.obj.obj (op n) =>
            t.hom.hom y) (S₁.arrow.hom.naturality f)
          dsimp at hnat1
          exact hlhs.trans (hnat1.trans hrhs.symm) }
  refine Subobject.le_of_comm g ?_
  apply ObjectProperty.hom_ext
  ext ⟨n⟩ y
  exact happSpec n y

private lemma subobject_eq_of_range_eq {X : StabCat} {S₁ S₂ : Subobject X}
    (h : ∀ n : ℕ, subobjRange S₁ n = subobjRange S₂ n) : S₁ = S₂ :=
  le_antisymm
    (subobject_le_of_range_le (fun n => (h n).le))
    (subobject_le_of_range_le (fun n => (h n).ge))

private lemma stabCat_isArtinianObject (X : StabCat) : IsArtinianObject X := by
  rw [isArtinianObject_iff_antitone_chain_condition]
  intro U
  let V : ℕ → Subobject X := fun k => OrderDual.ofDual (U k)
  have hV_anti : ∀ k₁ k₂, k₁ ≤ k₂ → V k₂ ≤ V k₁ := fun _ _ hk => U.monotone hk
  rcases X.property with ⟨N, hN⟩
  have hIso : ∀ {m n : ℕ} (hm : N ≤ m) (hmn : m ≤ n), IsIso (X.obj.map (leHom hmn)) :=
    isIso_leHom hN
  let W : ℕ → ℕ → Submodule ℂ (X.obj.obj (op N)) := fun k d =>
    (subobjRange (V k) (N + d)).map (X.obj.map (leHom (Nat.le_add_right N d))).hom.hom
  have hW_anti_d : ∀ k d₁ d₂, d₁ ≤ d₂ → W k d₂ ≤ W k d₁ := by
    intro k d₁ d₂ hd
    rintro v ⟨x, ⟨y, rfl⟩, rfl⟩
    let step : Opposite.op (N + d₂) ⟶ Opposite.op (N + d₁) := leHom (Nat.add_le_add_left hd N)
    refine ⟨(X.obj.map step).hom.hom (((V k).arrow.hom.app (op (N + d₂))).hom.hom y), ?_, ?_⟩
    · refine ⟨(((V k : StabCat).obj.map step).hom.hom y), ?_⟩
      have hnat := congrArg (fun t : (V k : StabCat).obj.obj (op (N + d₂)) ⟶ X.obj.obj (op (N + d₁)) =>
        t.hom.hom y) ((V k).arrow.hom.naturality step)
      exact hnat
    · have hcomp : step ≫ leHom (Nat.le_add_right N d₁) = leHom (Nat.le_add_right N d₂) :=
        Subsingleton.elim _ _
      have hmap : X.obj.map step ≫ X.obj.map (leHom (Nat.le_add_right N d₁)) =
          X.obj.map (leHom (Nat.le_add_right N d₂)) := by
        rw [← X.obj.map_comp, hcomp]
      have happ := congrArg (fun t : X.obj.obj (op (N + d₂)) ⟶ X.obj.obj (op N) =>
        t.hom.hom (((V k).arrow.hom.app (op (N + d₂))).hom.hom y)) hmap
      exact happ
  have hW_anti_k : ∀ k₁ k₂ d, k₁ ≤ k₂ → W k₂ d ≤ W k₁ d := by
    intro k₁ k₂ d hk
    exact Submodule.map_mono (subobjRange_mono (hV_anti k₁ k₂ hk) (N + d))
  have hstab_d : ∀ k : ℕ, ∃ m : ℕ, ∀ d : ℕ, m ≤ d → W k d = W k m := by
    intro k
    let f : ℕ →o (Submodule ℂ (X.obj.obj (op N)))ᵒᵈ :=
      ⟨fun d => OrderDual.toDual (W k d), fun a b hab => hW_anti_d k a b hab⟩
    rcases WellFoundedGT.monotone_chain_condition f with ⟨m, hm⟩
    exact ⟨m, fun d hd => (hm d hd).symm⟩
  let mOf : ℕ → ℕ := fun k => Classical.choose (hstab_d k)
  have hmOf : ∀ k d, mOf k ≤ d → W k d = W k (mOf k) :=
    fun k => Classical.choose_spec (hstab_d k)
  let Winf : ℕ → Submodule ℂ (X.obj.obj (op N)) := fun k => W k (mOf k)
  have hWinf_anti : ∀ k₁ k₂, k₁ ≤ k₂ → Winf k₂ ≤ Winf k₁ := by
    intro k₁ k₂ hk
    let d := max (mOf k₁) (mOf k₂)
    calc Winf k₂ = W k₂ d := (hmOf k₂ d (le_max_right _ _)).symm
      _ ≤ W k₁ d := hW_anti_k k₁ k₂ d hk
      _ = Winf k₁ := hmOf k₁ d (le_max_left _ _)
  have hstab_k : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Winf k = Winf k₀ := by
    let f : ℕ →o (Submodule ℂ (X.obj.obj (op N)))ᵒᵈ :=
      ⟨fun k => OrderDual.toDual (Winf k), fun a b hab => hWinf_anti a b hab⟩
    rcases WellFoundedGT.monotone_chain_condition f with ⟨k₀, hk₀⟩
    exact ⟨k₀, fun k hk => (hk₀ k hk).symm⟩
  rcases hstab_k with ⟨k₀, hk₀⟩
  let M := N + mOf k₀
  have htail : ∀ k n, k₀ ≤ k → M ≤ n → subobjRange (V k) n = subobjRange (V k₀) n := by
    intro k n hk hn
    let d := n - N
    have hnd : N + d = n := by omega
    have hdM : mOf k₀ ≤ d := by omega
    have hW_eq : W k d = W k₀ d := by
      have h1 : Winf k ≤ W k d := by
        let d' := max d (mOf k)
        calc Winf k = W k d' := (hmOf k d' (le_max_right _ _)).symm
          _ ≤ W k d := hW_anti_d k d d' (le_max_left _ _)
      have h2 : W k d ≤ W k₀ d := hW_anti_k k₀ k d hk
      have h3 : W k₀ d = Winf k₀ := hmOf k₀ d hdM
      have h4 : Winf k = Winf k₀ := hk₀ k hk
      exact le_antisymm h2 (by rw [h3, ← h4]; exact h1)
    have : IsIso (X.obj.map (leHom (Nat.le_add_right N d))) :=
      hIso (le_refl N) (Nat.le_add_right N d)
    have hinj : Function.Injective (X.obj.map (leHom (Nat.le_add_right N d))).hom.hom := by
      have hm : Mono ((forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)).map
          (X.obj.map (leHom (Nat.le_add_right N d)))) := inferInstance
      exact (ModuleCat.mono_iff_injective _).1 hm
    have hsub : subobjRange (V k) (N + d) = subobjRange (V k₀) (N + d) :=
      Submodule.map_injective_of_injective hinj hW_eq
    rw [← hnd]
    exact hsub
  let rk : ℕ → ℕ := fun k => ∑ i : Fin M, Module.finrank ℂ (subobjRange (V k) i.val)
  have hrk_anti : ∀ k₁ k₂, k₁ ≤ k₂ → rk k₂ ≤ rk k₁ := by
    intro k₁ k₂ hk
    apply Finset.sum_le_sum
    intro i _
    exact Submodule.finrank_mono (subobjRange_mono (hV_anti k₁ k₂ hk) i.val)
  have hmin : ∃ k₁ : ℕ, k₀ ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k → rk k = rk k₁ := by
    classical
    have hex : ∃ n : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ rk k = n := ⟨rk k₀, k₀, le_refl k₀, rfl⟩
    let n₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨k₁, hk₁, hrk₁⟩
    refine ⟨k₁, hk₁, fun k hk => ?_⟩
    have hle : rk k ≤ n₀ := (hrk_anti k₁ k hk).trans (le_of_eq hrk₁)
    have hge : n₀ ≤ rk k := Nat.find_min' hex ⟨k, le_trans hk₁ hk, rfl⟩
    omega
  rcases hmin with ⟨k₁, hk₁, hrk_stab⟩
  refine ⟨k₁, fun k hk => ?_⟩
  change V k₁ = V k
  apply subobject_eq_of_range_eq
  intro n
  by_cases hn : n < M
  · have hle_all : ∀ i : Fin M,
        Module.finrank ℂ (subobjRange (V k) i.val) ≤
        Module.finrank ℂ (subobjRange (V k₁) i.val) :=
      fun i => Submodule.finrank_mono (subobjRange_mono (hV_anti k₁ k hk) i.val)
    have hsum_eq : ∑ i : Fin M, Module.finrank ℂ (subobjRange (V k) i.val) =
        ∑ i : Fin M, Module.finrank ℂ (subobjRange (V k₁) i.val) := hrk_stab k hk
    have hfin_eq : Module.finrank ℂ (subobjRange (V k) n) =
        Module.finrank ℂ (subobjRange (V k₁) n) :=
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun i _ => hle_all i)).1 hsum_eq ⟨n, hn⟩ (Finset.mem_univ _)
    exact (Submodule.eq_of_le_of_finrank_eq
      (subobjRange_mono (hV_anti k₁ k hk) n) hfin_eq).symm
  · have hgeM : M ≤ n := by omega
    rw [htail k₁ n hk₁ hgeM, htail k n (le_trans hk₁ hk) hgeM]

/-! ### Part 4: Interval objects, short exact sequences, and the contradiction -/

private noncomputable def fgC : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ ℂ
private noncomputable def fgZ : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ PUnit

private lemma isZero_fgZ : IsZero fgZ := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim (α := PUnit) _ _

private lemma isZero_ite_fgZ {p : Prop} [Decidable p] (hp : ¬ p) :
    IsZero (if p then fgC else fgZ) := by
  rw [if_neg hp]
  exact isZero_fgZ

private noncomputable def intervalObj (P : ℕ → Prop) [DecidablePred P]
    (hconv : ∀ a b c : ℕ, a ≤ b → b ≤ c → P a → P c → P b) : BaseCat where
  obj n := if P n.unop then fgC else fgZ
  map {m n} _ :=
    if hm : P m.unop then
      if hn : P n.unop then
        eqToHom (if_pos hm) ≫ eqToHom (if_pos hn).symm
      else 0
    else 0
  map_id n := by
    by_cases hn : P n.unop
    · simp [dif_pos hn]
    · simp only [dif_neg hn]
      exact (isZero_ite_fgZ hn).eq_of_src _ _
  map_comp {l m n} f g := by
    have hml : m.unop ≤ l.unop := leOfHom f.unop
    have hnm : n.unop ≤ m.unop := leOfHom g.unop
    by_cases hl : P l.unop
    · by_cases hn : P n.unop
      · have hm : P m.unop := hconv n.unop m.unop l.unop hnm hml hn hl
        simp [dif_pos hl, dif_pos hm, dif_pos hn]
      · by_cases hm : P m.unop <;> simp [hl, hm, hn]
    · simp [hl]

private lemma intervalObj_map_pos {P : ℕ → Prop} [DecidablePred P]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {m n : ℕᵒᵖ} (f : m ⟶ n) (hm : P m.unop) (hn : P n.unop) :
    (intervalObj P hP).map f = eqToHom (if_pos hm) ≫ eqToHom (if_pos hn).symm := by
  change (if hm' : P m.unop then if hn' : P n.unop then
    eqToHom (if_pos hm') ≫ eqToHom (if_pos hn').symm else 0 else 0) = _
  rw [dif_pos hm, dif_pos hn]

private lemma intervalObj_map_neg_left {P : ℕ → Prop} [DecidablePred P]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {m n : ℕᵒᵖ} (f : m ⟶ n) (hm : ¬ P m.unop) :
    (intervalObj P hP).map f = 0 := by
  change (if hm' : P m.unop then if hn' : P n.unop then
    eqToHom (if_pos hm') ≫ eqToHom (if_pos hn').symm else 0 else 0) = 0
  simp only [dif_neg hm]
  rfl

private lemma intervalObj_map_neg_right {P : ℕ → Prop} [DecidablePred P]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {m n : ℕᵒᵖ} (f : m ⟶ n) (hn : ¬ P n.unop) :
    (intervalObj P hP).map f = 0 := by
  change (if hm' : P m.unop then if hn' : P n.unop then
    eqToHom (if_pos hm') ≫ eqToHom (if_pos hn').symm else 0 else 0) = 0
  by_cases hm : P m.unop
  · simp only [dif_pos hm, dif_neg hn]
    rfl
  · simp only [dif_neg hm]
    rfl

private noncomputable def intervalHom {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b)
    (hQ : ∀ a b c, a ≤ b → b ≤ c → Q a → Q c → Q b)
    (hclosed : ∀ m n : ℕ, n ≤ m → P m → Q n → (Q m ↔ P n)) :
    intervalObj P hP ⟶ intervalObj Q hQ where
  app n :=
    if hPn : P n.unop then
      if hQn : Q n.unop then
        eqToHom (if_pos hPn) ≫ eqToHom (if_pos hQn).symm
      else 0
    else 0
  naturality m n f := by
    have hnm : n.unop ≤ m.unop := leOfHom f.unop
    by_cases hPm : P m.unop
    · by_cases hQn : Q n.unop
      · have hiff := hclosed m.unop n.unop hnm hPm hQn
        by_cases hPn : P n.unop
        · have hQm : Q m.unop := hiff.2 hPn
          rw [intervalObj_map_pos f hPm hPn, intervalObj_map_pos f hQm hQn]
          change (eqToHom (if_pos hPm) ≫ eqToHom (if_pos hPn).symm) ≫
              (if h1 : P n.unop then if h2 : Q n.unop then
                eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) =
            (if h1 : P m.unop then if h2 : Q m.unop then
              eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) ≫
              (eqToHom (if_pos hQm) ≫ eqToHom (if_pos hQn).symm)
          rw [dif_pos hPn, dif_pos hQn, dif_pos hPm, dif_pos hQm]
          simp
        · have hQm : ¬ Q m.unop := fun h => hPn (hiff.1 h)
          rw [intervalObj_map_neg_right f hPn, intervalObj_map_neg_left f hQm, zero_comp, comp_zero]
      · rw [intervalObj_map_neg_right f hQn, comp_zero]
        have happ0 : ((if h1 : P n.unop then if h2 : Q n.unop then
            eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) :
            (intervalObj P hP).obj n ⟶ (intervalObj Q hQ).obj n) = 0 := by
          by_cases h1 : P n.unop
          · simp only [dif_pos h1, dif_neg hQn]
          · simp only [dif_neg h1]
        change (intervalObj P hP).map f ≫ _ = 0
        rw [happ0, comp_zero]
    · rw [intervalObj_map_neg_left f hPm, zero_comp]
      have happ0 : ((if h1 : P m.unop then if h2 : Q m.unop then
          eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) :
          (intervalObj P hP).obj m ⟶ (intervalObj Q hQ).obj m) = 0 := by
        simp only [dif_neg hPm]
      change 0 = _ ≫ (intervalObj Q hQ).map f
      rw [happ0, zero_comp]

private lemma intervalHom_app_pos {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {hQ : ∀ a b c, a ≤ b → b ≤ c → Q a → Q c → Q b}
    {hclosed : ∀ m n : ℕ, n ≤ m → P m → Q n → (Q m ↔ P n)}
    {n : ℕᵒᵖ} (hPn : P n.unop) (hQn : Q n.unop) :
    (intervalHom hP hQ hclosed).app n = eqToHom (if_pos hPn) ≫ eqToHom (if_pos hQn).symm := by
  change (if h1 : P n.unop then if h2 : Q n.unop then
    eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) = _
  rw [dif_pos hPn, dif_pos hQn]

private lemma intervalHom_app_neg_left {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {hQ : ∀ a b c, a ≤ b → b ≤ c → Q a → Q c → Q b}
    {hclosed : ∀ m n : ℕ, n ≤ m → P m → Q n → (Q m ↔ P n)}
    {n : ℕᵒᵖ} (hPn : ¬ P n.unop) :
    (intervalHom hP hQ hclosed).app n = 0 := by
  change (if h1 : P n.unop then if h2 : Q n.unop then
    eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) = 0
  simp only [dif_neg hPn]
  rfl

private lemma intervalHom_app_neg_right {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b}
    {hQ : ∀ a b c, a ≤ b → b ≤ c → Q a → Q c → Q b}
    {hclosed : ∀ m n : ℕ, n ≤ m → P m → Q n → (Q m ↔ P n)}
    {n : ℕᵒᵖ} (hQn : ¬ Q n.unop) :
    (intervalHom hP hQ hclosed).app n = 0 := by
  change (if h1 : P n.unop then if h2 : Q n.unop then
    eqToHom (if_pos h1) ≫ eqToHom (if_pos h2).symm else 0 else 0) = 0
  by_cases h1 : P n.unop
  · simp only [dif_pos h1, dif_neg hQn]
    rfl
  · simp only [dif_neg h1]
    rfl

private noncomputable def objMge (a : ℕ) : StabCat :=
  ⟨intervalObj (fun n => a ≤ n) (fun _ _ _ hab _ ha _ => le_trans ha hab),
    ⟨a, fun n hn => by
      dsimp only [intervalObj, stepHom]
      have h1 : a ≤ n + 1 := Nat.le_succ_of_le hn
      simp only [dif_pos h1, dif_pos hn]
      infer_instance⟩⟩

private noncomputable def objMle (k : ℕ) : StabCat :=
  ⟨intervalObj (fun n => n ≤ k) (fun _ _ _ _ hbc _ hc => le_trans hbc hc),
    ⟨k + 1, fun n hn => by
      dsimp only [intervalObj, stepHom]
      have h1 : ¬ n + 1 ≤ k := by omega
      have h2 : ¬ n ≤ k := by omega
      simp only [dif_neg h1]
      exact ⟨⟨0, (isZero_ite_fgZ h1).eq_of_src _ _, (isZero_ite_fgZ h2).eq_of_src _ _⟩⟩⟩⟩

private noncomputable def objS (k : ℕ) : StabCat :=
  ⟨intervalObj (fun n => n = k) (fun _ _ _ hab hbc ha hc => by omega),
    ⟨k + 1, fun n hn => by
      dsimp only [intervalObj, stepHom]
      have h1 : ¬ n + 1 = k := by omega
      have h2 : ¬ n = k := by omega
      simp only [dif_neg h1]
      exact ⟨⟨0, (isZero_ite_fgZ h1).eq_of_src _ _, (isZero_ite_fgZ h2).eq_of_src _ _⟩⟩⟩⟩

/-- A short complex in `StabCat` is short exact if its image at every index `n`
is short exact in `FGModuleCat ℂ`. -/
private lemma shortExact_stabCat_of_pointwise (T : ShortComplex StabCat)
    (hpt : ∀ n : ℕ, ((T.map isStabilizing.ι).map
      ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n))).ShortExact) :
    T.ShortExact := by
  have hmono_app : ∀ X : ℕᵒᵖ, Mono ((T.map isStabilizing.ι).f.app X) :=
    fun ⟨n⟩ => (hpt n).mono_f
  have hepi_app : ∀ X : ℕᵒᵖ, Epi ((T.map isStabilizing.ι).g.app X) :=
    fun ⟨n⟩ => (hpt n).epi_g
  have hmono_base : Mono (T.map isStabilizing.ι).f := NatTrans.mono_of_mono_app _
  have hepi_base : Epi (T.map isStabilizing.ι).g := NatTrans.epi_of_epi_app _
  let kfBase := KernelFork.ofι (T.map isStabilizing.ι).f (T.map isStabilizing.ι).zero
  have hker_base : IsLimit kfBase := by
    apply evaluationJointlyReflectsLimits
    intro ⟨n⟩
    have hK := (hpt n).fIsKernel
    exact (KernelFork.isLimitMapConeEquiv kfBase
      ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n))).2 hK
  have hmono_T : Mono T.f := Functor.mono_of_mono_map isStabilizing.ι hmono_base
  have hepi_T : Epi T.g := Functor.epi_of_epi_map isStabilizing.ι hepi_base
  let kfT := KernelFork.ofι T.f T.zero
  have hker_T : IsLimit kfT := by
    apply isLimitOfReflects isStabilizing.ι
    exact (KernelFork.isLimitMapConeEquiv kfT isStabilizing.ι).2 hker_base
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel T hker_T) hmono_T hepi_T

private lemma shortExact_fg_id_zero :
    (ShortComplex.mk (𝟙 fgC) (0 : fgC ⟶ fgZ) (by simp)).ShortExact where
  exact := by
    have hK : IsLimit (KernelFork.ofι (𝟙 fgC) (by simp : 𝟙 fgC ≫ (0 : fgC ⟶ fgZ) = 0)) :=
      KernelFork.IsLimit.ofι _ _ (fun s _ => s) (fun _ _ => by simp)
        (fun _ _ _ hm => by simpa using hm)
    exact ShortComplex.exact_of_f_is_kernel _ hK
  mono_f := inferInstance
  epi_g := ⟨fun _ _ _ => isZero_fgZ.eq_of_src _ _⟩

private lemma shortExact_fg_zero_id :
    (ShortComplex.mk (0 : fgZ ⟶ fgC) (𝟙 fgC) (by simp)).ShortExact where
  exact := by
    have hC : IsColimit (CokernelCofork.ofπ (𝟙 fgC) (by simp : (0 : fgZ ⟶ fgC) ≫ 𝟙 fgC = 0)) :=
      CokernelCofork.IsColimit.ofπ _ _ (fun s _ => s) (fun _ _ => by simp)
        (fun _ _ _ hm => by simpa using hm)
    exact ShortComplex.exact_of_g_is_cokernel _ hC
  mono_f := ⟨fun _ _ _ => isZero_fgZ.eq_of_tgt _ _⟩
  epi_g := inferInstance

private lemma shortExact_fg_zero_zero :
    (ShortComplex.mk (0 : fgZ ⟶ fgZ) (0 : fgZ ⟶ fgZ) (by simp)).ShortExact where
  exact := by
    have hK : IsLimit (KernelFork.ofι (0 : fgZ ⟶ fgZ)
        (by simp : (0 : fgZ ⟶ fgZ) ≫ (0 : fgZ ⟶ fgZ) = 0)) :=
      KernelFork.IsLimit.ofι _ _ (fun _ _ => 0)
        (fun _ _ => isZero_fgZ.eq_of_tgt _ _)
        (fun _ _ _ _ => isZero_fgZ.eq_of_tgt _ _)
    exact ShortComplex.exact_of_f_is_kernel _ hK
  mono_f := ⟨fun _ _ _ => isZero_fgZ.eq_of_tgt _ _⟩
  epi_g := ⟨fun _ _ _ => isZero_fgZ.eq_of_src _ _⟩

private lemma shortExact_interval_split
    (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b)
    (hQ : ∀ a b c, a ≤ b → b ≤ c → Q a → Q c → Q b)
    (hR : ∀ a b c, a ≤ b → b ≤ c → R a → R c → R b)
    (hPQ : ∀ m n, n ≤ m → P m → Q n → (Q m ↔ P n))
    (hQR : ∀ m n, n ≤ m → Q m → R n → (R m ↔ Q n))
    (hdisj : ∀ n, ¬ (P n ∧ R n))
    (hpart : ∀ n, Q n ↔ P n ∨ R n)
    (XP : isStabilizing (intervalObj P hP))
    (XQ : isStabilizing (intervalObj Q hQ))
    (XR : isStabilizing (intervalObj R hR)) :
    let i : (⟨intervalObj P hP, XP⟩ : StabCat) ⟶ ⟨intervalObj Q hQ, XQ⟩ :=
      ObjectProperty.homMk (intervalHom hP hQ hPQ)
    let p : (⟨intervalObj Q hQ, XQ⟩ : StabCat) ⟶ ⟨intervalObj R hR, XR⟩ :=
      ObjectProperty.homMk (intervalHom hQ hR hQR)
    ∃ hzero : i ≫ p = 0, (ShortComplex.mk i p hzero).ShortExact := by
  intro i p
  have hzero : i ≫ p = 0 := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨n⟩
    dsimp [i, p, intervalHom]
    by_cases hPn : P n
    · have hRn : ¬ R n := fun h => hdisj n ⟨hPn, h⟩
      by_cases hQn : Q n <;> simp [hPn, hQn, hRn]
    · simp [hPn]
  refine ⟨hzero, shortExact_stabCat_of_pointwise (ShortComplex.mk i p hzero) (fun n => ?_)⟩
  by_cases hPn : P n
  · have hQn : Q n := (hpart n).2 (Or.inl hPn)
    have hRn : ¬ R n := fun h => hdisj n ⟨hPn, h⟩
    have e : ShortComplex.mk (𝟙 fgC) (0 : fgC ⟶ fgZ) (by simp) ≅
        ((ShortComplex.mk i p hzero).map isStabilizing.ι).map
          ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)) :=
      ShortComplex.isoMk
        (eqToIso (if_pos hPn).symm)
        (eqToIso (if_pos hQn).symm)
        (eqToIso (if_neg hRn).symm)
        (by
          change (eqToIso (if_pos hPn).symm).hom ≫ (intervalHom hP hQ hPQ).app (op n) =
            𝟙 fgC ≫ (eqToIso (if_pos hQn).symm).hom
          rw [intervalHom_app_pos hPn hQn]
          change eqToHom (if_pos hPn).symm ≫ eqToHom (if_pos hPn) ≫ eqToHom (if_pos hQn).symm =
            𝟙 fgC ≫ eqToHom (if_pos hQn).symm
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl])
        (by
          change (eqToIso (if_pos hQn).symm).hom ≫ (intervalHom hQ hR hQR).app (op n) =
            (0 : fgC ⟶ fgZ) ≫ (eqToIso (if_neg hRn).symm).hom
          rw [intervalHom_app_neg_right hRn]
          change eqToHom (if_pos hQn).symm ≫ (0 : _ ⟶ _) = (0 : fgC ⟶ fgZ) ≫ eqToHom (if_neg hRn).symm
          rw [comp_zero, zero_comp])
    exact ShortComplex.shortExact_of_iso e shortExact_fg_id_zero
  · by_cases hRn : R n
    · have hQn : Q n := (hpart n).2 (Or.inr hRn)
      have e : ShortComplex.mk (0 : fgZ ⟶ fgC) (𝟙 fgC) (by simp) ≅
          ((ShortComplex.mk i p hzero).map isStabilizing.ι).map
            ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)) :=
        ShortComplex.isoMk
          (eqToIso (if_neg hPn).symm)
          (eqToIso (if_pos hQn).symm)
          (eqToIso (if_pos hRn).symm)
          (by
            change (eqToIso (if_neg hPn).symm).hom ≫ (intervalHom hP hQ hPQ).app (op n) =
              (0 : fgZ ⟶ fgC) ≫ (eqToIso (if_pos hQn).symm).hom
            rw [intervalHom_app_neg_left hPn]
            change eqToHom (if_neg hPn).symm ≫ (0 : _ ⟶ _) = (0 : fgZ ⟶ fgC) ≫ eqToHom (if_pos hQn).symm
            rw [comp_zero, zero_comp])
          (by
            change (eqToIso (if_pos hQn).symm).hom ≫ (intervalHom hQ hR hQR).app (op n) =
              𝟙 fgC ≫ (eqToIso (if_pos hRn).symm).hom
            rw [intervalHom_app_pos hQn hRn]
            change eqToHom (if_pos hQn).symm ≫ eqToHom (if_pos hQn) ≫ eqToHom (if_pos hRn).symm =
              𝟙 fgC ≫ eqToHom (if_pos hRn).symm
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl])
      exact ShortComplex.shortExact_of_iso e shortExact_fg_zero_id
    · have hQn : ¬ Q n := fun h => by
        rcases (hpart n).1 h with h1 | h2
        · exact hPn h1
        · exact hRn h2
      have e : ShortComplex.mk (0 : fgZ ⟶ fgZ) (0 : fgZ ⟶ fgZ) (by simp) ≅
          ((ShortComplex.mk i p hzero).map isStabilizing.ι).map
            ((evaluation ℕᵒᵖ (FGModuleCat.{0} ℂ)).obj (op n)) :=
        ShortComplex.isoMk
          (eqToIso (if_neg hPn).symm)
          (eqToIso (if_neg hQn).symm)
          (eqToIso (if_neg hRn).symm)
          (by
            change (eqToIso (if_neg hPn).symm).hom ≫ (intervalHom hP hQ hPQ).app (op n) =
              (0 : fgZ ⟶ fgZ) ≫ (eqToIso (if_neg hQn).symm).hom
            rw [intervalHom_app_neg_left hPn]
            change eqToHom (if_neg hPn).symm ≫ (0 : _ ⟶ _) = (0 : fgZ ⟶ fgZ) ≫ eqToHom (if_neg hQn).symm
            rw [comp_zero, zero_comp])
          (by
            change (eqToIso (if_neg hQn).symm).hom ≫ (intervalHom hQ hR hQR).app (op n) =
              (0 : fgZ ⟶ fgZ) ≫ (eqToIso (if_neg hRn).symm).hom
            rw [intervalHom_app_neg_left hQn]
            change eqToHom (if_neg hQn).symm ≫ (0 : _ ⟶ _) = (0 : fgZ ⟶ fgZ) ≫ eqToHom (if_neg hRn).symm
            rw [comp_zero, zero_comp])
      exact ShortComplex.shortExact_of_iso e shortExact_fg_zero_zero

private lemma finrank_shortExact_fg (T : ShortComplex (FGModuleCat.{0} ℂ)) (hT : T.ShortExact) :
    Module.finrank ℂ T.X₂ = Module.finrank ℂ T.X₁ + Module.finrank ℂ T.X₃ := by
  let U : ShortComplex (ModuleCat.{0} ℂ) :=
    T.map (forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))
  have hU : U.ShortExact := hT.map_of_exact _
  have hinj : Function.Injective T.f.hom.hom := hU.moduleCat_injective_f
  have hsurj : Function.Surjective T.g.hom.hom := hU.moduleCat_surjective_g
  have hker : LinearMap.range T.f.hom.hom = LinearMap.ker T.g.hom.hom :=
    hU.exact.moduleCat_range_eq_ker
  have hrk : Module.finrank ℂ (LinearMap.range T.g.hom.hom) +
      Module.finrank ℂ (LinearMap.ker T.g.hom.hom) = Module.finrank ℂ T.X₂ :=
    LinearMap.finrank_range_add_finrank_ker T.g.hom.hom
  have hrng_g : LinearMap.range T.g.hom.hom = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hdim_g : Module.finrank ℂ (LinearMap.range T.g.hom.hom) = Module.finrank ℂ T.X₃ := by
    rw [hrng_g, finrank_top]
  have hdim_f : Module.finrank ℂ (LinearMap.range T.f.hom.hom) = Module.finrank ℂ T.X₁ :=
    LinearMap.finrank_range_of_inj hinj
  have hdim_ker : Module.finrank ℂ (LinearMap.ker T.g.hom.hom) = Module.finrank ℂ T.X₁ := by
    rw [← hker]
    exact hdim_f
  rw [hdim_g, hdim_ker] at hrk
  omega

private lemma objS_id_ne_zero (k : ℕ) : (𝟙 (objS k) : objS k ⟶ objS k) ≠ 0 := by
  intro h
  have hcomp : ((𝟙 (objS k) : objS k ⟶ objS k).hom.app (op k)) =
      (0 : (objS k).obj.obj (op k) ⟶ (objS k).obj.obj (op k)) :=
    congrArg (fun t : objS k ⟶ objS k => t.hom.app (op k)) h
  have heq : (objS k).obj.obj (op k) = fgC := if_pos rfl
  have hid : (𝟙 fgC : fgC ⟶ fgC) = 0 := by
    calc 𝟙 fgC = eqToHom heq.symm ≫ 𝟙 ((objS k).obj.obj (op k)) ≫ eqToHom heq := by simp
      _ = eqToHom heq.symm ≫
          (0 : (objS k).obj.obj (op k) ⟶ (objS k).obj.obj (op k)) ≫ eqToHom heq := by
        rw [← hcomp]; rfl
      _ = 0 := by simp
  have h10 : (1 : ℂ) = 0 := congrArg (fun t : fgC ⟶ fgC => t.hom.hom (1 : ℂ)) hid
  exact one_ne_zero h10

private lemma finrank_pos_of_faithful (F : StabCat ⥤ FGModuleCat.{0} ℂ)
    [F.PreservesZeroMorphisms] [F.Faithful] (k : ℕ) :
    1 ≤ Module.finrank ℂ (F.obj (objS k)) := by
  have hne : F.map (𝟙 (objS k)) ≠ 0 := by
    intro h
    have h0 : F.map (𝟙 (objS k)) = F.map (0 : objS k ⟶ objS k) := by
      rw [h, F.map_zero]
    exact objS_id_ne_zero k (F.map_injective h0)
  have hnt : Nontrivial (F.obj (objS k)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hne
    ext x
    exact Subsingleton.elim _ _
  exact Module.finrank_pos

private noncomputable def objMle_zero_iso_objS_zero : objMle 0 ≅ objS 0 := by
  refine ObjectProperty.isoMk (P := isStabilizing) ?_
  exact NatIso.ofComponents
    (fun ⟨n⟩ => eqToIso (by
      dsimp [objMle, objS, intervalObj]
      by_cases h : n = 0
      · subst h; simp
      · have h' : ¬ n ≤ 0 := by omega
        simp [h, h']))
    (fun {m n} f => by
      have hnm : n.unop ≤ m.unop := leOfHom f.unop
      by_cases hm : m.unop = 0
      · have hn : n.unop = 0 := by omega
        have hm' : m.unop ≤ 0 := by omega
        have hn' : n.unop ≤ 0 := by omega
        dsimp only [objMle, objS]
        rw [intervalObj_map_pos f hm' hn', intervalObj_map_pos f hm hn]
        change (eqToHom (if_pos hm') ≫ eqToHom (if_pos hn').symm) ≫
            eqToHom ((if_pos hn').trans (if_pos hn).symm) =
          eqToHom ((if_pos hm').trans (if_pos hm).symm) ≫
            (eqToHom (if_pos hm) ≫ eqToHom (if_pos hn).symm)
        simp only [eqToHom_trans]
      · have hm' : ¬ m.unop ≤ 0 := by omega
        dsimp only [objMle, objS]
        rw [intervalObj_map_neg_left f hm', intervalObj_map_neg_left f hm, zero_comp, comp_zero])

private lemma no_exact_faithful_functor :
    ¬ ∃ (F : StabCat ⥤ FGModuleCat.{0} ℂ) (_ : F.PreservesZeroMorphisms),
        F.Faithful ∧
        ∀ S ∈ (abelianExactStructure StabCat).conflations, (S.map F).ShortExact := by
  rintro ⟨F, hzero, hfaith, hexact⟩
  have hstep : ∀ k : ℕ,
      Module.finrank ℂ (F.obj (objMle (k + 1))) =
      Module.finrank ℂ (F.obj (objMle k)) + Module.finrank ℂ (F.obj (objS (k + 1))) := by
    intro k
    obtain ⟨hz, hse⟩ := shortExact_interval_split
      (fun n => n ≤ k) (fun n => n ≤ k + 1) (fun n => n = k + 1)
      (fun _ _ _ _ hbc _ hc => le_trans hbc hc)
      (fun _ _ _ _ hbc _ hc => le_trans hbc hc)
      (fun _ _ _ hab hbc ha hc => by omega)
      (fun m n hnm hm _ => by constructor <;> intro _ <;> omega)
      (fun m n hnm hm hn => by constructor <;> intro _ <;> omega)
      (fun n ⟨h1, h2⟩ => by omega)
      (fun n => by constructor <;> intro h <;> omega)
      (objMle k).property (objMle (k + 1)).property (objS (k + 1)).property
    exact finrank_shortExact_fg _ (hexact _ hse)
  have hge_le : ∀ k : ℕ, k + 1 ≤ Module.finrank ℂ (F.obj (objMle k)) := by
    intro k
    induction k with
    | zero =>
      have e : F.obj (objMle 0) ≅ F.obj (objS 0) := F.mapIso objMle_zero_iso_objS_zero
      have hdim : Module.finrank ℂ (F.obj (objMle 0)) = Module.finrank ℂ (F.obj (objS 0)) :=
        LinearEquiv.finrank_eq
          ((forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)).mapIso e).toLinearEquiv
      rw [hdim]
      exact finrank_pos_of_faithful F 0
    | succ k ih =>
      rw [hstep k]
      have hs := finrank_pos_of_faithful F (k + 1)
      omega
  have hbound : ∀ k : ℕ, k + 1 ≤ Module.finrank ℂ (F.obj (objMge 0)) := by
    intro k
    obtain ⟨hz, hse⟩ := shortExact_interval_split
      (fun n => n ≤ k) (fun n => 0 ≤ n) (fun n => k + 1 ≤ n)
      (fun _ _ _ _ hbc _ hc => le_trans hbc hc)
      (fun _ _ _ hab _ ha _ => le_trans ha hab)
      (fun _ _ _ hab _ ha _ => le_trans ha hab)
      (fun m n hnm hm _ => by constructor <;> intro _ <;> omega)
      (fun m n hnm _ hn => by constructor <;> intro _ <;> omega)
      (fun n ⟨h1, h2⟩ => by omega)
      (fun n => by constructor <;> intro h <;> omega)
      (objMle k).property (objMge 0).property (objMge (k + 1)).property
    have heq : Module.finrank ℂ (F.obj (objMge 0)) =
        Module.finrank ℂ (F.obj (objMle k)) + Module.finrank ℂ (F.obj (objMge (k + 1))) :=
      finrank_shortExact_fg _ (hexact _ hse)
    have hle := hge_le k
    omega
  have hcontra := hbound (Module.finrank ℂ (F.obj (objMge 0)))
  omega

end OMA.S_mo_479793_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479793.main) := by
  intro hmain
  exact OMA.S_mo_479793_Proof.no_exact_faithful_functor
    (hmain OMA.S_mo_479793_Proof.StabCat
      (OMA.S_mo_479793_Proof.abelianExactStructure OMA.S_mo_479793_Proof.StabCat)
      OMA.S_mo_479793_Proof.stabCat_isArtinianObject
      OMA.S_mo_479793_Proof.stabCat_hom_finite)
