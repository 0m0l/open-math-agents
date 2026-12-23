import OMAStatements.S_mo_260457

-- The derived product and quotient witness below are adapted from the local Math Hub triage
-- proof in mo-triage/slice1601/MO260457.lean.

open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section

universe u
variable {C : Type (u+1)} [Category.{u} C] [Abelian C] [HasDerivedCategory C]

private abbrev ccQuot : CochainComplex C ℤ ⥤ HomotopyCategory C (.up ℤ) :=
  HomotopyCategory.quotient C (.up ℤ)

private def map_equiv (K L : CochainComplex C ℤ) [L.IsKInjective] :
    (ccQuot.obj K ⟶ ccQuot.obj L) ≃ (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :=
  (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective (ccQuot.obj K) L)).trans
    (Iso.homCongr ((DerivedCategory.quotientCompQhIso C).app K)
      ((DerivedCategory.quotientCompQhIso C).app L))

private theorem map_equiv_apply {K L : CochainComplex C ℤ} [L.IsKInjective] (f : K ⟶ L) :
    map_equiv K L (ccQuot.map f) = DerivedCategory.Q.map f := by
  change (DerivedCategory.quotientCompQhIso C).inv.app K ≫
    DerivedCategory.Qh.map (ccQuot.map f) ≫ (DerivedCategory.quotientCompQhIso C).hom.app L = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]
  simp

private def rep {K L : CochainComplex C ℤ} [L.IsKInjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) : K ⟶ L :=
  ((map_equiv K L).symm f).out

private theorem rep_spec {K L : CochainComplex C ℤ} [L.IsKInjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) : DerivedCategory.Q.map (rep f) = f := by
  rw [← map_equiv_apply]
  have h := HomotopyCategory.quotient_map_out ((map_equiv K L).symm f)
  exact (congrArg (map_equiv K L) h).trans (Equiv.apply_symm_apply _ _)

private def homotopy_of_q_eq {K L : CochainComplex C ℤ} [L.IsKInjective] (f g : K ⟶ L)
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) : Homotopy f g := by
  apply HomotopyCategory.homotopyOfEq
  exact (map_equiv K L).injective (by simpa only [map_equiv_apply] using h)

private def liftHomotopy {K P : CochainComplex C ℤ} {X : ℕ → CochainComplex C ℤ}
    {p : ∀ n, P ⟶ X n}
    (hp : ∀ i, IsLimit (Fan.mk (P.X i) (fun n => (p n).f i)))
    {f g : K ⟶ P} (h : ∀ n, Homotopy (f ≫ p n) (g ≫ p n)) : Homotopy f g where
  hom i j := (hp j).lift (Fan.mk (K.X i) (fun n => (h n).hom i j))
  zero i j hij := (hp j).hom_ext (fun ⟨n⟩ => by
    change (hp j).lift (Fan.mk (K.X i) (fun n => (h n).hom i j)) ≫ (p n).f j = 0 ≫ (p n).f j
    have fac := (hp j).fac (Fan.mk (K.X i) (fun n => (h n).hom i j)) ⟨n⟩
    change _ ≫ (p n).f j = (h n).hom i j at fac
    rw [fac, (h n).zero i j hij, Limits.zero_comp])
  comm i := (hp i).hom_ext (fun ⟨n⟩ => by
    let part (a b : ℤ) : K.X a ⟶ P.X b :=
      (hp b).lift (Fan.mk (K.X a) (fun n => (h n).hom a b))
    have comp (a b : ℤ) : part a b ≫ (p n).f b = (h n).hom a b :=
      (hp b).fac _ ⟨n⟩
    let j := (ComplexShape.up ℤ).prev i
    let k := (ComplexShape.up ℤ).next i
    have step : part i j ≫ P.d j i ≫ (p n).f i = (h n).hom i j ≫ (X n).d j i := by
      rw [← (p n).comm j i, ← Category.assoc, comp]
    change f.f i ≫ (p n).f i =
      ((K.d i k ≫ part k i) + (part i j ≫ P.d j i) + g.f i) ≫ (p n).f i
    simp only [Preadditive.add_comp, Category.assoc, comp, step]
    exact (h n).comm i)


private def qFanLimit {P : CochainComplex C ℤ} {X : ℕ → CochainComplex C ℤ}
    {p : ∀ n, P ⟶ X n}
    [P.IsKInjective] [factorInjective : ∀ n, (X n).IsKInjective]
    (h : IsLimit (Fan.mk P p))
    (hp : ∀ i, IsLimit (Fan.mk (P.X i) (fun n => (p n).f i))) :
    IsLimit (Fan.mk (DerivedCategory.Q.obj P) (fun n => DerivedCategory.Q.map (p n))) := by
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let lift (s : Fan fun n => Q.obj (X n)) : s.pt ⟶ Q.obj P :=
    (Q.objObjPreimageIso s.pt).inv ≫ Q.map
      (h.lift (Fan.mk (Q.objPreimage s.pt) (fun n => rep ((Q.objObjPreimageIso s.pt).hom ≫ s.proj n))))
  have fac (s : Fan fun n => Q.obj (X n)) (n : ℕ) :
      lift s ≫ Q.map (p n) = s.proj n := by
    dsimp [lift]
    rw [Category.assoc, ← Q.map_comp]
    have hl := h.fac (Fan.mk (Q.objPreimage s.pt)
      (fun n => rep ((Q.objObjPreimageIso s.pt).hom ≫ s.proj n))) ⟨n⟩
    change _ ≫ p n = rep ((Q.objObjPreimageIso s.pt).hom ≫ s.proj n) at hl
    rw [hl, rep_spec]
    simp
  refine Fan.IsLimit.mk _ lift fac ?_
  intro s m hm
  let a := (Q.objObjPreimageIso s.pt).hom
  have hh : ∀ n, Homotopy (rep (a ≫ m) ≫ p n) (rep (a ≫ lift s) ≫ p n) := by
    intro n
    apply homotopy_of_q_eq
    simp only [Functor.map_comp, rep_spec, Category.assoc]
    have hn : m ≫ Q.map (p n) = s.proj n := hm n
    rw [hn, fac]
  have hq := DerivedCategory.Q_map_eq_of_homotopy (C := C) (liftHomotopy hp hh)
  rw [rep_spec, rep_spec] at hq
  exact (cancel_epi a).mp hq

private abbrev V := ModuleCat.{0} ℚ
local instance : HasDerivedCategory V := HasDerivedCategory.standard V
private abbrev ccSingle := CochainComplex.singleFunctor V 0
private abbrev single := DerivedCategory.singleFunctor V 0
private abbrev scalar : V := ModuleCat.of ℚ ℚ
private abbrev sequences : V := ModuleCat.of ℚ (ℕ → ℚ)
private def proj (n : ℕ) : sequences ⟶ scalar := ModuleCat.ofHom (LinearMap.proj n)

private noncomputable def complexProduct :
    IsLimit (Fan.mk (ccSingle.obj sequences) (fun n => ccSingle.map (proj n))) := by
  letI : PreservesLimitsOfShape (Discrete ℕ) ccSingle := inferInstanceAs
    (PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.single V (.up ℤ) 0))
  exact (Fan.isLimitMapConeEquiv ccSingle _ (ModuleCat.productCone fun _ : ℕ => scalar)).toFun
    (isLimitOfPreserves ccSingle (ModuleCat.productConeIsLimit fun _ : ℕ => scalar))

private theorem vector_injective (M : V) : CategoryTheory.Injective M where
  factors g f h := by
    have inj := (ModuleCat.mono_iff_injective f).mp h
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp r).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

private theorem single_injective (M : V) : (ccSingle.obj M).IsKInjective := by
  let (n : ℤ) : CategoryTheory.Injective ((ccSingle.obj M).X n) := vector_injective _
  exact CochainComplex.isKInjective_of_injective _ 0

private noncomputable def derivedProduct :
    IsLimit (Fan.mk (single.obj sequences) (fun n => single.map (proj n))) := by
  letI : (ccSingle.obj sequences).IsKInjective := single_injective _
  exact qFanLimit (P := ccSingle.obj sequences) (X := fun _ => ccSingle.obj scalar)
    (p := fun n => ccSingle.map (proj n)) (factorInjective := fun _ => single_injective _)
    complexProduct (fun i =>
    (Fan.isLimitMapConeEquiv (HomologicalComplex.eval V (.up ℤ) i) _ _).toFun
      (isLimitOfPreserves (HomologicalComplex.eval V (.up ℤ) i) complexProduct))

private abbrev finiteSupport : Submodule ℚ (ℕ → ℚ) :=
  LinearMap.range (Finsupp.lcoeFun (α := ℕ) (M := ℚ) (R := ℚ))
private abbrev target : V := ModuleCat.of ℚ ((ℕ → ℚ) ⧸ finiteSupport)
private def witness : sequences ⟶ target := ModuleCat.ofHom finiteSupport.mkQ

private theorem witness_not_finite (s : Finset ℕ) (g : ℕ → (scalar ⟶ target)) :
    single.map witness ≠ ∑ n ∈ s, single.map (proj n) ≫ single.map (g n) := by
  classical
  intro h
  simp_rw [← Functor.map_comp, ← Functor.map_sum] at h
  have h' := single.map_injective h
  let x : ℕ → ℚ := fun n => if n ∈ s then 0 else 1
  have xout : x ∉ finiteSupport := by
    rintro ⟨y, hy⟩
    let n := (s ∪ y.support).sup id + 1
    have hn : n ∉ s ∪ y.support := by
      intro h
      have hle : n ≤ (s ∪ y.support).sup id := Finset.le_sup (f := id) h
      exact (Nat.not_succ_le_self _) hle
    have hns : n ∉ s := by
      intro ha
      exact hn (Finset.mem_union_left _ ha)
    have hny : y n = 0 := Finsupp.notMem_support_iff.mp (fun ha => hn (Finset.mem_union_right _ ha))
    have hh : y n = x n := congrFun hy n
    simp [x, hns, hny] at hh
  have h'' := congrArg (fun f : sequences ⟶ target => f.hom x) h'
  have hzero : ∑ n ∈ s, ((proj n ≫ g n).hom x) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    change (g n).hom (x n) = 0
    simp [x, hn]
  have wzero : witness.hom x = 0 :=
    (by simpa only [ModuleCat.hom_sum, LinearMap.sum_apply] using h'' :
      witness.hom x = ∑ n ∈ s, ((proj n ≫ g n).hom x)).trans hzero
  exact xout ((Submodule.Quotient.mk_eq_zero _).mp wzero)

open OMA.S_mo_260457
open scoped DirectSum

private theorem target_finiteInjectiveDimension :
    FiniteInjectiveDimension (single.obj target) := by
  refine ⟨ccSingle.obj target, 0, 0, inferInstance, inferInstance, fun _ => vector_injective _, ?_⟩
  exact ⟨((DerivedCategory.singleFunctorIsoCompQ V 0).app target).symm⟩

open Classical in
private theorem homComparison_eq_finite_sum {ι : Type*} {A : ι → DerivedCategory V}
    (c : Fan A) (M : DerivedCategory V) (g : ⨁ n, A n ⟶ M) :
    ∃ s : Finset ι, homComparison c M g = ∑ n ∈ s, c.proj n ≫ g n := by
  refine ⟨g.support, ?_⟩
  change DFinsupp.sumAddHom (fun n => Preadditive.leftComp M (c.proj n)) g = _
  exact DFinsupp.sumAddHom_apply (fun n => Preadditive.leftComp M (c.proj n)) g

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260457.main) := by
  classical
  intro h
  let A : ℕ → DerivedCategory V := fun _ => single.obj scalar
  let p (n : ℕ) : single.obj sequences ⟶ A n := single.map (proj n)
  let c : Fan A := Fan.mk (single.obj sequences) p
  let M := single.obj target
  let z := (shiftFunctorZero (DerivedCategory V) ℤ).app M
  have comparison := h ℚ M target_finiteInjectiveDimension ℕ A c ⟨derivedProduct⟩ 0
  obtain ⟨g, hg⟩ := comparison.surjective (single.map witness ≫ z.inv)
  obtain ⟨s, hs⟩ := homComparison_eq_finite_sum c (M⟦(0 : ℤ)⟧) g
  rw [hs] at hg
  have hg' := congrArg (fun f => f ≫ z.hom) hg
  apply witness_not_finite s (fun n => single.preimage (g n ≫ z.hom))
  simpa only [Preadditive.sum_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.map_preimage, c, fan_mk_proj, Fan.mk_pt, p, Functor.id_obj, M] using hg'.symm
