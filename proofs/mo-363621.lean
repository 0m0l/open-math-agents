import OMAStatements.S_mo_363621

open AlgebraicGeometry CategoryTheory
namespace OMA.MO363621

universe u v

section Countable

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {ι : Type*}

/-- On a finite-dimensional space, finitely many linear tests suffice. -/
theorem finite_tests (L : ι → Submodule k A) (V : Submodule k A) [FiniteDimensional k V] :
    ∃ s : Finset ι, ∀ x ∈ V, (∀ i ∈ s, x ∈ L i) → ∀ i, x ∈ L i := by
  classical
  let F (s : Finset ι) := V ⊓ ⨅ i ∈ s, L i
  let d (s : Finset ι) := Module.finrank k (F s)
  obtain ⟨s, hs⟩ := ciInf_mem d
  refine ⟨s, fun x hx h i => ?_⟩
  have hle : F (insert i s) ≤ F s := by
    exact inf_le_inf_left _ (le_iInf fun j => le_iInf fun hj =>
      iInf₂_le j (Finset.mem_insert_of_mem hj))
  have : FiniteDimensional k (F s) :=
    Submodule.finiteDimensional_of_le (show F s ≤ V from inf_le_left)
  have heq := Submodule.eq_of_le_of_finrank_le hle (hs.trans_le (ciInf_le' d _))
  have hmem : x ∈ F s := by
    simpa only [F, Submodule.mem_inf, Submodule.mem_iInf] using And.intro hx h
  rw [← heq] at hmem
  exact (show F (insert i s) ≤ L i from
    inf_le_right.trans (iInf₂_le i (Finset.mem_insert_self _ _))) hmem

/-- A finite type algebra over any field has a countable spanning set. -/
theorem countable_span (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A]
    [h : Algebra.FiniteType k A] :
    ∃ S : Set A, S.Countable ∧ Submodule.span k S = ⊤ := by
  obtain ⟨s, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  let b := MvPolynomial.basisMonomials (↥s) k
  refine ⟨f.toLinearMap '' Set.range b, (Set.countable_range b).image _, ?_⟩
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
  exact hf

/-- Countably many of any family of linear tests on a finite type algebra suffice. -/
theorem countable_tests [Algebra.FiniteType k A] (L : ι → Submodule k A) :
    ∃ J : Set ι, J.Countable ∧ ∀ x : A, (∀ i ∈ J, x ∈ L i) ↔ ∀ i, x ∈ L i := by
  obtain ⟨S, hS, htop⟩ := countable_span k A
  let D := { T : Set A | T.Finite ∧ T ⊆ S }
  have : Countable D := (Set.countable_ofPred_finite_subset hS).to_subtype
  have h (T : D) := @finite_tests k _ A _ _ ι L (Submodule.span k T.val)
    (FiniteDimensional.span_of_finite k T.property.1)
  choose s hs using h
  refine ⟨⋃ T, (s T : Set ι), Set.countable_iUnion (fun T => (s T).finite_toSet.countable),
    fun x => ⟨fun hx => ?_, fun hx i _ => hx i⟩⟩
  have hxS : x ∈ Submodule.span k S := by rw [htop]; exact Submodule.mem_top
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hxS
  exact hs ⟨T, T.finite_toSet, hT⟩ x hxT fun i hi => hx i (Set.mem_iUnion_of_mem _ hi)

end Countable

end OMA.MO363621

namespace OMA.MO363621

universe u
open TopologicalSpace
open OMA.S_mo_363621

section Integral
variable {X : Scheme.{u}} [IsIntegral X]
local instance top_ne : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

/-- The generic germ detects global regularity by testing any cover by nonempty opens. -/
theorem global_iff_of_cover {ι : Type u} (U : ι → X.Opens) [∀ i, Nonempty (U i)]
    (hU : ⊤ ≤ iSup U) (a : X.functionField) :
    (∃ x, X.germToFunctionField ⊤ x = a) ↔
    ∀ i, ∃ x, X.germToFunctionField (U i) x = a := by
  constructor
  · rintro ⟨x, rfl⟩ i
    refine ⟨X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op x, ?_⟩
    exact X.presheaf.germ_res_apply _ _ _ _
  · intro h
    choose s hs using h
    have hcomp : TopCat.Presheaf.IsCompatible X.presheaf U s := by
      intro i j
      have hi : genericPoint X ∈ U i :=
        ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr (by
          simpa using (inferInstance : Nonempty (U i)))
      have hj : genericPoint X ∈ U j :=
        ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr (by
          simpa using (inferInstance : Nonempty (U j)))
      apply germ_injective_of_isIntegral X (genericPoint X)
        (show genericPoint X ∈ U i ⊓ U j from ⟨hi, hj⟩)
      exact (X.presheaf.germ_res_apply _ _ _ _).trans
        (((hs i).trans (hs j).symm).trans (X.presheaf.germ_res_apply _ _ _ _).symm)
    obtain ⟨x, hx, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU s hcomp
    obtain ⟨i, -⟩ := Opens.mem_iSup.mp (hU (show genericPoint X ∈ (⊤ : X.Opens) from trivial))
    refine ⟨x, ?_⟩
    rw [← hs i, ← hx i]
    exact (X.presheaf.germ_res_apply _ _ _ _).symm

variable {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))

noncomputable def scalar (V : X.Opens) : k →+* Γ(X, V) :=
  (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

omit [IsIntegral X] in
theorem scalar_finite [LocallyOfFiniteType f] {V : X.Opens} (hV : IsAffineOpen V) :
    (scalar f V).FiniteType := by
  apply (f.finiteType_appLE (isAffineOpen_top _) hV le_top).comp
  apply RingHom.FiniteType.of_surjective
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2

theorem scalar_germ (V : X.Opens) [Nonempty V] (c : k) :
    X.germToFunctionField V (scalar f V c) =
      X.germToFunctionField ⊤ (globalSectionsRingHom f c) := by
  exact X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) _ _ _

/-- An element of the coordinate ring of U passes the V-test when its generic germ
is the generic germ of a regular function on V. -/
noncomputable def test (U V : X.Opens) [Nonempty U] [Nonempty V] :
    letI := (scalar f U).toAlgebra
    Submodule k Γ(X, U) := by
  letI := (scalar f U).toAlgebra
  refine {
    carrier := { a | ∃ b, X.germToFunctionField V b = X.germToFunctionField U a }
    zero_mem' := ⟨0, by simp⟩
    add_mem' := ?_
    smul_mem' := ?_ }
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c+d, by simp [hc, hd]⟩
  · rintro r a ⟨b, hb⟩
    refine ⟨scalar f V r * b, ?_⟩
    change _ = X.germToFunctionField U (scalar f U r * a)
    rw [map_mul, map_mul, hb, scalar_germ, scalar_germ]

/-- The coordinate ring of a smooth integral scheme is cut out inside any nonempty
affine open by testing just countably many other affine opens. -/
theorem countable_affine_tests [LocallyOfFiniteType f] (U : X.Opens) [Nonempty U]
    (hU : IsAffineOpen U) :
    ∃ (J : Set X) (_ : J.Countable) (V : J → X.Opens) (_ : ∀ i, IsAffineOpen (V i))
      (_ : ∀ i, Nonempty (V i)), ∀ a : Γ(X, U),
        (∃ x, X.germToFunctionField ⊤ x = X.germToFunctionField U a) ↔
        ∀ i, ∃ b, X.germToFunctionField (V i) b = X.germToFunctionField U a := by
  choose V hV hmem _ using fun i : X =>
    exists_isAffineOpen_mem_and_subset (show i ∈ (⊤ : X.Opens) from trivial)
  have ne : ∀ i, Nonempty (V i) := fun i => ⟨⟨i, hmem i⟩⟩
  have hcov : ⊤ ≤ iSup V := fun i _ => Opens.mem_iSup.mpr ⟨i, hmem i⟩
  let := (scalar f U).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := scalar_finite f hU
  obtain ⟨J, hJ, e⟩ := countable_tests (fun i => test f U (V i))
  refine ⟨J, hJ, fun i => V i.val, fun i => hV i.val, fun i => ne i.val, fun a => ?_⟩
  rw [global_iff_of_cover V hcov]
  exact (e a).symm.trans ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩

/-- Every integral scheme locally of finite type over a field has an open with
a countable affine cover and exactly the same regular functions. -/
theorem countable_model [LocallyOfFiniteType f] :
    ∃ W : X.Opens, Nonempty W ∧ Function.Bijective W.ι.appTop ∧
      ∃ (ι : Type u) (_ : Countable ι) (F : ι → W.toScheme.Opens),
        (∀ i, IsAffineOpen (F i)) ∧ ⊤ ≤ iSup F := by
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  obtain ⟨J, hJ, V, hV, ne, e⟩ := countable_affine_tests f U hU
  have : Countable J := hJ.to_subtype
  let B : Option J → X.Opens := fun i => i.elim U V
  have hB (i) : IsAffineOpen (B i) := by cases i with
    | none => exact hU
    | some j => exact hV j
  let W := iSup B
  have hUW : U ≤ W := le_iSup B none
  have hVW (i) : V i ≤ W := le_iSup B (some i)
  refine ⟨W, ⟨⟨_, hUW hu⟩⟩, ?_, Option J, inferInstance, fun i => W.ι ⁻¹ᵁ B i, ?_, ?_⟩
  · let Z := W.ι ''ᵁ ⊤
    have hz : Z = W := W.ι_image_top
    have hUZ : U ≤ Z := hz.symm ▸ hUW
    have hVZ (i) : V i ≤ Z := (hVW i).trans hz.ge
    have : Nonempty Z := ⟨⟨_, hUZ hu⟩⟩
    change Function.Bijective (X.presheaf.map (homOfLE (le_top : Z ≤ ⊤)).op)
    refine ⟨map_injective_of_isIntegral X _, fun y => ?_⟩
    let a := X.presheaf.map (homOfLE hUZ).op y
    have ha : X.germToFunctionField U a = X.germToFunctionField Z y :=
      X.presheaf.germ_res_apply _ _ _ _
    have h (i) : ∃ b, X.germToFunctionField (V i) b = X.germToFunctionField U a :=
      ⟨X.presheaf.map (homOfLE (hVZ i)).op y,
        (X.presheaf.germ_res_apply _ _ _ _).trans ha.symm⟩
    obtain ⟨x, hx⟩ := (e a).mpr h
    refine ⟨x, X.germToFunctionField_injective Z ?_⟩
    exact (X.presheaf.germ_res_apply _ _ _ _).trans (hx.trans ha)
  · intro i
    exact (hB i).preimage_of_isOpenImmersion W.ι
      ((le_iSup B i).trans W.opensRange_ι.ge)
  · intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x.val ∈ iSup B from x.property)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩

end Integral

/-- Pullback along a morphism over the field with bijective global pullback
gives the algebra equivalence with precisely the specified scalar actions. -/
theorem algebra_equiv {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (p : Y ⟶ X) (hp : Function.Bijective p.appTop) :
    letI := (globalSectionsRingHom f).toAlgebra
    letI := (globalSectionsRingHom (p ≫ f)).toAlgebra
    Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(Y, ⊤)) := by
  let := (globalSectionsRingHom f).toAlgebra
  let := (globalSectionsRingHom (p ≫ f)).toAlgebra
  let g : Γ(X, ⊤) →ₐ[k] Γ(Y, ⊤) :=
    { p.appTop.hom with
      commutes' := by
        intro r
        change p.appTop.hom (globalSectionsRingHom f r) = globalSectionsRingHom (p ≫ f) r
        rw [globalSectionsRingHom, globalSectionsRingHom, Scheme.Hom.comp_appTop]
        rfl }
  exact ⟨AlgEquiv.ofBijective g hp⟩

end OMA.MO363621
open CategoryTheory.Limits
namespace OMA.MO363621

universe u
section Sum
variable {ι : Type u} {X : ι → Scheme.{u}} {S : Scheme.{u}}

theorem separated_sum (g : ∀ i, X i ⟶ S) [hg : ∀ i, IsSeparated (g i)] [IsAffine S] :
    IsSeparated (Sigma.desc g) := by
  let T : ι → Scheme.{u} := fun _ => S
  let p : ∐ X ⟶ ∐ T := Sigma.desc fun i => g i ≫ Sigma.ι T i
  have hp : IsSeparated p := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsSeparated) (sigmaOpenCover T)
    intro i
    have h : IsPullback (g i) (Sigma.ι X i) (Sigma.ι T i) p := by
      apply IsOpenImmersion.isPullback _ _ _ _ (Sigma.ι_desc ..)
      ext x
      obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk X).surjective x
      rw [sigmaMk_mk]
      change p (Sigma.ι X j y) ∈ Set.range (Sigma.ι T i) ↔
        Sigma.ι X j y ∈ Set.range (Sigma.ι X i)
      rw [← Scheme.Hom.comp_apply, show Sigma.ι X j ≫ p = _ from Sigma.ι_desc ..,
        Scheme.Hom.comp_apply]
      constructor
      · rintro ⟨z, h⟩
        obtain rfl : i = j := congrArg Sigma.fst ((sigmaι_eq_iff T i j _ _).mp h)
        exact Set.mem_range_self _
      · rintro ⟨z, h⟩
        obtain rfl : i = j := congrArg Sigma.fst ((sigmaι_eq_iff X i j _ _).mp h)
        exact Set.mem_range_self _
    change IsSeparated (pullback.snd p (Sigma.ι T i))
    rw [← h.flip.isoPullback_inv_snd]
    rw [MorphismProperty.cancel_left_of_respectsIso @IsSeparated]
    exact hg i
  have hT : Scheme.IsSeparated (∐ T) := by
    let j : ∐ T ⟶ ∐ (fun _ : ι => Spec Γ(S, ⊤)) := Limits.Sigma.map (f := T) (g := fun _ : ι => Spec Γ(S, ⊤)) (fun _ => S.isoSpec.hom)
    have : IsIso j := by unfold j; infer_instance
    constructor
    rw [← terminal.comp_from (j ≫ sigmaSpec (fun _ => Γ(S, ⊤)))]
    infer_instance
  have e : Sigma.desc g = p ≫ Sigma.desc (fun _ : ι => 𝟙 S) := by
    apply Sigma.hom_ext
    intro i
    simp [p]
  rw [e]
  infer_instance

theorem cofan_iso {C : Type*} [Category* C] {A B : ι → C} {P Q : C}
    (a : ∀ i, A i ⟶ P) (b : ∀ i, B i ⟶ Q)
    (ha : IsColimit (Cofan.mk P a)) (hb : IsColimit (Cofan.mk Q b))
    (p : P ⟶ Q) (q : ∀ i, A i ⟶ B i) [∀ i, IsIso (q i)]
    (eq : ∀ i, a i ≫ p = q i ≫ b i) : IsIso p := by
  let r := Cofan.IsColimit.desc hb fun i => inv (q i) ≫ a i
  have hr (i) : b i ≫ r = inv (q i) ≫ a i :=
    Cofan.IsColimit.fac hb _ i
  refine ⟨r, Cofan.IsColimit.hom_ext ha _ _ ?_, Cofan.IsColimit.hom_ext hb _ _ ?_⟩
  · intro i
    change a i ≫ p ≫ r = a i ≫ 𝟙 P
    rw [← Category.assoc, eq, Category.assoc, hr]
    simp
  · intro i
    change b i ≫ r ≫ p = b i ≫ 𝟙 Q
    rw [← Category.assoc, hr, Category.assoc, eq]
    simp

theorem sum_bijective {A : ι → Scheme.{u}} (a : ∀ i, A i ⟶ S)
    (ha : IsColimit (Cofan.mk S a)) (p : ∀ i, X i ⟶ A i)
    (hp : ∀ i, Function.Bijective (p i).appTop) :
    Function.Bijective (Sigma.desc (fun i => p i ≫ a i)).appTop := by
  let F := Scheme.Γ.rightOp
  let g := Sigma.desc (fun i => p i ≫ a i)
  have hi (i) : IsIso (F.map (p i)) := by
    have : IsIso (p i).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr (hp i)
    exact inferInstanceAs (IsIso (p i).appTop.op)
  have : IsIso (F.map g) := by
    apply cofan_iso _ _ (isColimitOfHasCoproductOfPreservesColimit F X)
      (isColimitCofanMkObjOfIsColimit F A a ha) _ (fun i => F.map (p i))
    intro i
    rw [← F.map_comp, ← F.map_comp, Sigma.ι_desc]
  have : IsIso g.appTop.op := this
  exact (ConcreteCategory.isIso_iff_bijective _).mp (isIso_of_op g.appTop)

end Sum
end OMA.MO363621

namespace OMA.MO363621
open OMA.S_mo_363621
universe u

/-- The component decomposition needed from smoothness. -/
def IntegralDecomposition : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), Smooth f →
    ∃ (ι : Type u) (A : ι → Scheme.{u}) (a : ∀ i, A i ⟶ X),
      (∀ i, IsOpenImmersion (a i)) ∧ (∀ i, IsIntegral (A i)) ∧
      Nonempty (IsColimit (Cofan.mk X a))

/-- The remaining construction for one integral scheme with a countable affine cover. -/
def CountableConstruction : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k)),
    Smooth f → ∀ (ι : Type u) [Countable ι] (V : ι → X.Opens),
      (∀ i, IsAffineOpen (V i)) → ⊤ ≤ iSup V →
      ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
        Smooth (p ≫ f) ∧ IsSeparated (p ≫ f) ∧ Function.Bijective p.appTop

theorem integral_case (hc : CountableConstruction.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [Smooth f] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
      Smooth (p ≫ f) ∧ IsSeparated (p ≫ f) ∧ Function.Bijective p.appTop := by
  obtain ⟨W, ne, he, ι, hι, V, hV, hcov⟩ := countable_model f
  obtain ⟨Y, p, hs, hd, hp⟩ := hc k W (W.ι ≫ f) inferInstance ι V hV hcov
  refine ⟨Y, p ≫ W.ι, by rwa [Category.assoc], by rwa [Category.assoc], ?_⟩
  rw [Scheme.Hom.comp_appTop]
  exact hp.comp he

theorem reduction (hd : IntegralDecomposition.{u}) (hc : CountableConstruction.{u}) :
    type_of% @OMA.S_mo_363621.main.{u} := by
  intro k _ X f hf
  obtain ⟨ι, A, a, ha, hA, ⟨hcol⟩⟩ := hd k X f hf
  choose Y p hs hsep hp using fun i => integral_case hc (a i ≫ f)
  let q : ∐ Y ⟶ X := Sigma.desc fun i => p i ≫ a i
  refine ⟨∐ Y, q ≫ f, ?_, ?_, algebra_equiv f q (sum_bijective a hcol p hp)⟩
  · have e : q ≫ f = Sigma.desc (fun i => p i ≫ a i ≫ f) := by
      apply Sigma.hom_ext
      intro i
      simp [q]
    rw [e]
    let : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u}) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u}) RingHom.Smooth inferInstance
    exact IsZariskiLocalAtSource.sigmaDesc (P := @AlgebraicGeometry.Smooth.{u}) (f := fun i => p i ≫ a i ≫ f) hs
  · have e : q ≫ f = Sigma.desc (fun i => p i ≫ a i ≫ f) := by
      apply Sigma.hom_ext
      intro i
      simp [q]
    rw [e]
    exact separated_sum (fun i => p i ≫ a i ≫ f)

end OMA.MO363621
open TopologicalSpace
namespace OMA.MO363621

universe u
variable {X : Scheme.{u}}

theorem component_eq [∀ x : X, IsDomain (X.presheaf.stalk x)]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) {x : X} (hx : x ∈ Z) :
    Z = closure (Set.range (X.fromSpecStalk x)) := by
  have h : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  have hg := genericPoints.isGenericPoint_ofComponent (⟨Z, hZ⟩ : irreducibleComponents X)
  have hle : Z ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    change IsGenericPoint _ Z at hg
    rw [← hg.def, Scheme.range_fromSpecStalk]
    exact closure_mono (Set.singleton_subset_iff.mpr (hg.specializes hx))
  exact Set.Subset.antisymm hle (hZ.2 h.closure hle)

theorem component_open_finite [∀ x : X, IsDomain (X.presheaf.stalk x)]
    (hfin : (irreducibleComponents X).Finite)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  have he : Z = (⋃₀ (irreducibleComponents X \ {Z}))ᶜ := by
    ext x
    constructor
    · rintro hx ⟨Y, ⟨hY, hn⟩, hy⟩
      exact hn ((component_eq hY hy).trans (component_eq hZ hx).symm)
    · intro hx
      have h : irreducibleComponent x = Z := by
        by_contra hn
        exact hx ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents x, hn⟩,
          mem_irreducibleComponent⟩
      rw [← h]
      exact mem_irreducibleComponent
  rw [he, Set.sUnion_eq_biUnion]
  exact (hfin.sdiff.isClosed_biUnion fun Y hY => isClosed_of_mem_irreducibleComponents Y hY.1).isOpen_compl

theorem component_open [∀ x : X, IsDomain (X.presheaf.stalk x)] [IsLocallyNoetherian X]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  have : IsAffine U := hU
  have : AlgebraicGeometry.IsNoetherian U := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian U.ι, inferInstance⟩
  have dom (y : U.toScheme) : IsDomain (U.toScheme.presheaf.stalk y) :=
    MulEquiv.isDomain (X.presheaf.stalk (U.ι y))
      (asIso (U.ι.stalkMap y)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  have h : U.ι ⁻¹' Z ∈ irreducibleComponents U.toScheme :=
    preimage_mem_irreducibleComponents hZ U.ι.isOpenEmbedding ⟨x, hx, ⟨x, hxU⟩, rfl⟩
  have ho := component_open_finite (X := U.toScheme)
    finite_irreducibleComponents_of_isNoetherian h
  exact ⟨_, Set.image_preimage_subset U.ι Z, U.ι.isOpenEmbedding.isOpenMap _ ho,
    ⟨⟨x, hxU⟩, hx, rfl⟩⟩

def SmoothStalkDomains : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), Smooth f →
    ∀ x : X, IsDomain (X.presheaf.stalk x)

theorem decomposition (hs : SmoothStalkDomains.{u}) : IntegralDecomposition.{u} := by
  intro k _ X f hf
  have dom := hs k X f hf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  let U (Z : irreducibleComponents X) : X.Opens := ⟨Z.val, component_open Z.property⟩
  refine ⟨irreducibleComponents X, fun Z => (U Z).toScheme, fun Z => (U Z).ι,
    fun _ => inferInstance, ?_, ?_⟩
  · intro Z
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨isIrreducible_iff_irreducibleSpace.mp Z.property.1, isReduced_of_isOpenImmersion (U Z).ι⟩
  · apply nonempty_isColimit_cofanMk_of
    · simp only [Scheme.Opens.opensRange_ι]
      exact top_le_iff.mp fun x _ => Opens.mem_iSup.mpr
        ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
    · intro Z W h
      change Disjoint (U Z).ι.opensRange (U W).ι.opensRange
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      intro V hZ hW x hx
      exact (h (Subtype.ext ((component_eq Z.property (hZ hx)).trans
        (component_eq W.property (hW hx)).symm))).elim

theorem reduction_stalk (hs : SmoothStalkDomains.{u}) (hc : CountableConstruction.{u}) :
    type_of% @OMA.S_mo_363621.main.{u} :=
  reduction (decomposition hs) hc

end OMA.MO363621

open Polynomial
namespace OMA.MO363621

section Fractions
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

structure Fractions (g : A →+* B) : Prop where
  surj : ∀ b : B, ∃ a d : A, IsUnit (g d) ∧ b * g d = g a
  ker : ∀ a : A, g a = 0 → ∃ d : A, IsUnit (g d) ∧ d * a = 0

theorem fractions_loc (M : Submonoid A) [Algebra A B] [IsLocalization M B] :
    Fractions (algebraMap A B) where
  surj b := by
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj M b
    exact ⟨a, d, IsLocalization.map_units B d, ha⟩
  ker a ha := by
    obtain ⟨d, hd⟩ := (IsLocalization.map_eq_zero_iff M B a).mp ha
    exact ⟨d, IsLocalization.map_units B d, hd⟩

theorem Fractions.of_bijective {g : A →+* B} (hg : Function.Bijective g) :
    Fractions g where
  surj b := by
    obtain ⟨a, rfl⟩ := hg.2 b
    exact ⟨a, 1, by simp, by simp⟩
  ker a ha := ⟨1, by simp, by simp [hg.1 (ha.trans (map_zero g).symm)]⟩

theorem Fractions.comp {g : A →+* B} {h : B →+* C}
    (hh : Fractions h) (hg : Fractions g) : Fractions (h.comp g) where
  surj c := by
    obtain ⟨b, d, hd, hc⟩ := hh.surj c
    obtain ⟨a, t, ht, hb⟩ := hg.surj b
    obtain ⟨e, s, hs, he⟩ := hg.surj d
    refine ⟨a*s, e*t, ?_, ?_⟩
    · simp only [RingHom.comp_apply, map_mul, ← he]
      exact ((hd.mul (hs.map h)).mul (ht.map h))
    · simp only [RingHom.comp_apply, map_mul, ← he, ← hb]
      rw [mul_right_comm (h d), ← mul_assoc, ← mul_assoc, hc]
  ker a ha := by
    obtain ⟨b, hb, he⟩ := hh.ker (g a) ha
    obtain ⟨d, s, hs, hd⟩ := hg.surj b
    obtain ⟨t, ht, ht'⟩ := hg.ker (d*a) (by rw [map_mul, ← hd, mul_right_comm, he, zero_mul])
    refine ⟨t*d, ?_, by rw [mul_assoc, ht']⟩
    simp only [RingHom.comp_apply, map_mul, ← hd]
    exact (ht.map h).mul (hb.mul (hs.map h))

theorem Fractions.cancel {g : A →+* B} {h : B →+* C}
    (hp : Fractions (h.comp g)) (hg : Fractions g) : Fractions h where
  surj c := by
    obtain ⟨a, d, hd, hc⟩ := hp.surj c
    exact ⟨g a, g d, hd, hc⟩
  ker b hb := by
    obtain ⟨a, d, hd, he⟩ := hg.surj b
    obtain ⟨t, ht, ht'⟩ := hp.ker a (by rw [RingHom.comp_apply, ← he, map_mul, hb, zero_mul])
    refine ⟨g t, ht, hd.mul_left_eq_zero.mp ?_⟩
    rw [mul_assoc, he, ← map_mul, ht', map_zero]

variable [UniqueFactorizationMonoid A] [IsLocalRing C]

theorem prime_factor (φ : A[X] →+* C) (f : A[X]) (hf : φ f = 0)
    (hu : IsUnit (φ (derivative f))) :
    ∃ p : A[X], Prime p ∧ p ∣ f ∧ φ p = 0 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hu
  | h₂ x hx => exact ((hx.map φ).ne_zero hf).elim
  | h₃ a p _ hp ih =>
    rw [map_mul] at hf
    rw [derivative_mul, map_add, map_mul, map_mul] at hu
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, (isUnit_of_mul_isUnit_right h).mul_left_eq_zero.mp hf⟩
    · have hpa := isUnit_of_mul_isUnit_left h
      have ha := hpa.mul_right_eq_zero.mp hf
      rw [ha, mul_zero, zero_add] at hu
      obtain ⟨r, hr, hd, he⟩ := ih ha (isUnit_of_mul_isUnit_right hu)
      exact ⟨r, hr, dvd_mul_of_dvd_right hd _, he⟩

theorem domain_of_root (f : A[X]) (g : AdjoinRoot f →+* C) (hg : Fractions g)
    (hu : IsUnit (g (AdjoinRoot.mk f (derivative f)))) : IsDomain C := by
  let φ := g.comp (AdjoinRoot.mk f)
  obtain ⟨p, hp, hd, hzero⟩ := prime_factor φ f (by simp [φ, AdjoinRoot.mk_self]) hu
  have hvan (x : A[X]) : φ x = 0 ↔ p ∣ x := by
    constructor
    · intro hx
      obtain ⟨d, hunit, he⟩ := hg.ker _ hx
      obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective d
      rw [← map_mul, AdjoinRoot.mk_eq_zero] at he
      exact (hp.dvd_or_dvd (hd.trans he)).resolve_left fun hb =>
        hunit.ne_zero (show φ b = 0 from by
          obtain ⟨c, rfl⟩ := hb
          rw [map_mul, hzero, zero_mul])
    · rintro ⟨b, rfl⟩
      rw [map_mul, hzero, zero_mul]
  have : NoZeroDivisors C := by
    constructor
    intro x y hxy
    obtain ⟨a, d, hdx, hx⟩ := hg.surj x
    obtain ⟨b, e, hey, hy⟩ := hg.surj y
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective b
    change x * _ = φ a at hx
    change y * _ = φ b at hy
    have hm : φ (a * b) = 0 := by
      rw [map_mul, ← hx, ← hy, mul_mul_mul_comm, hxy, zero_mul]
    rcases hp.dvd_or_dvd ((hvan _).mp hm) with h | h
    · exact Or.inl (hdx.mul_left_eq_zero.mp (hx.trans ((hvan _).mpr h)))
    · exact Or.inr (hey.mul_left_eq_zero.mp (hy.trans ((hvan _).mpr h)))
  exact NoZeroDivisors.to_isDomain C

theorem domain_standard (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra A B] [Algebra.IsStandardEtale A B] (g : B →+* C) (hg : Fractions g) :
    IsDomain C := by
  let P : StandardEtalePresentation A B :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let R := AdjoinRoot P.f
  let t := AdjoinRoot.mk P.f P.g
  let e : Localization.Away t ≃ₐ[A] B := (P.equivRing.trans P.P.equivAwayAdjoinRoot).symm
  let h := (g.comp e.toRingEquiv.toRingHom).comp (algebraMap R (Localization.Away t))
  have hh : Fractions h :=
    (hg.comp (Fractions.of_bijective e.bijective)).comp (fractions_loc (Submonoid.powers t))
  apply domain_of_root P.f h hh
  have ht : IsUnit (h t) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).map
      (g.comp e.toRingEquiv.toRingHom)
  obtain ⟨a, b, n, he⟩ := P.cond
  have hpow := ht.pow n
  unfold t at hpow
  rw [← map_pow, ← map_pow, ← he, map_add, map_mul, map_mul, AdjoinRoot.mk_self,
    zero_mul, add_zero, map_mul] at hpow
  exact isUnit_of_mul_isUnit_left hpow

end Fractions

theorem smooth_local_domain (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime] (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B p] [IsLocalRing B] : IsDomain B := by
  obtain ⟨t, ht, n, alg, _, h⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have hu : IsUnit (algebraMap A B t) :=
    IsLocalization.map_units B (⟨t, ht⟩ : p.primeCompl)
  let g : Localization.Away t →+* B := IsLocalization.Away.lift t hu
  apply domain_standard (MvPolynomial (Fin n) k) g
  apply Fractions.cancel (g := algebraMap A (Localization.Away t)) _ (fractions_loc (Submonoid.powers t))
  have e : g.comp (algebraMap A (Localization.Away t)) = algebraMap A B := by
    ext a
    exact IsLocalization.Away.lift_eq t hu a
  rw [e]
  exact fractions_loc p.primeCompl

universe u

theorem smooth_stalk_domains : SmoothStalkDomains.{u} := by
  intro k _ X f hf x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  let y : U := ⟨x, hxU⟩
  let := (scalar f U).toAlgebra
  have hs : (scalar f U).Smooth :=
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (f.smooth_appLE (isAffineOpen_top _) hU le_top)
  have : Algebra.Smooth k Γ(X, U) := hs
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  exact smooth_local_domain k Γ(X, U) (hU.primeIdealOf y).asIdeal (X.presheaf.stalk y)

theorem reduction_countable (hc : CountableConstruction.{u}) :
    type_of% @OMA.S_mo_363621.main.{u} :=
  reduction_stalk smooth_stalk_domains hc

end OMA.MO363621

namespace OMA.MO363621.Atlas

open AddMonoidAlgebra
universe u
variable {K : Type u} [Field K]

abbrev E := ℤ × ℤ
abbrev L (K : Type u) [Field K] := AddMonoidAlgebra K E

noncomputable def c : K →+* L K := singleZeroRingHom
noncomputable def m (d : E) : L K := single d 1

/-- The central chart with coordinates t and q⁻¹, or the opposite chart. -/
noncomputable def central (A : Subring K) (s : ℤ) : Subring (L K) :=
  A.map c ⊔ Subring.closure {m (s, 0), m (0, -s)}

/-- The i-th extra chart with coordinates z = t/h and w = q/t^i, both invertible. -/
noncomputable def arm (B : Subring K) (h : K) (i : ℕ) : Subring (L K) :=
  B.map c ⊔ Subring.closure
    {single (1, 0) h⁻¹, single (-1, 0) h, m (-(i : ℤ), 1), m (i, -1)}

noncomputable def quadrant (A : Subring K) (s : ℤ) : Subring (L K) where
  carrier := {x | ∀ d, x.coeff d ∈ A ∧ (x.coeff d ≠ 0 → 0 ≤ s*d.1 ∧ s*d.2 ≤ 0)}
  zero_mem' := by simp
  one_mem' := by
    intro d
    change (single (0 : E) (1 : K)).coeff d ∈ A ∧ _
    change _ ∧ ((single (0 : E) (1 : K)).coeff d ≠ 0 → _)
    by_cases hd : 0 = d
    · subst d; simp
    · simp [hd]
  neg_mem' := by
    intro x hx d
    simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero]
    exact ⟨A.neg_mem (hx d).1, (hx d).2⟩
  add_mem' := by
    intro x y hx hy d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine ⟨A.add_mem (hx d).1 (hy d).1, fun h => ?_⟩
    by_cases e : x.coeff d = 0
    · exact (hy d).2 (by simpa [e] using h)
    exact (hx d).2 e
  mul_mem' := by
    intro x y hx hy d
    rw [coeff_mul_apply_left, Finsupp.sum]
    constructor
    · exact A.sum_mem fun a _ => A.mul_mem (hx a).1 (hy _).1
    · intro hn
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      have h₁ := (hx a).2 (left_ne_zero_of_mul ha)
      have h₂ := (hy (-a+d)).2 (right_ne_zero_of_mul ha)
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, mul_add, mul_neg] at h₂
      constructor <;> linarith

theorem central_le (A : Subring K) (s : ℤ) : central A s ≤ quadrant A s := by
  refine sup_le ?_ (Subring.closure_le.mpr ?_)
  · rintro _ ⟨a, ha, rfl⟩ d
    change (single (0 : E) a).coeff d ∈ A ∧ ((single (0 : E) a).coeff d ≠ 0 → _)
    by_cases hd : 0 = d
    · subst d; simp; exact ha
    · simp [hd]
  · rintro _ (rfl | h) d
    · by_cases hd : (s, (0 : ℤ)) = d
      · subst d; simp [m, mul_self_nonneg]
      · simp [m, hd]
    · obtain rfl : _ = m (K := K) (0, -s) := h
      by_cases hd : ((0 : ℤ), -s) = d
      · subst d; simp [m, mul_self_nonneg]
      · simp [m, hd]

theorem central_inter (A : Subring K) : central A 1 ⊓ central A (-1) = A.map c := by
  apply le_antisymm _ (le_inf le_sup_left le_sup_left)
  intro x hx
  have h := central_le A 1 hx.1
  have h' := central_le A (-1) hx.2
  refine ⟨x.coeff 0, (h 0).1, ?_⟩
  apply AddMonoidAlgebra.ext
  ext d
  change (single 0 (x.coeff 0)).coeff d = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · subst d; rfl
  · rename_i hd
    by_contra hn
    have hp := (h d).2 (Ne.symm hn)
    have hm := (h' d).2 (Ne.symm hn)
    simp only [one_mul, neg_one_mul] at hp hm
    exact hd (Prod.ext (by change (0 : ℤ) = d.1; omega) (by change (0 : ℤ) = d.2; omega))

def weight (i : ℕ) (d : E) : ℤ := d.1 + i * d.2

noncomputable def weighted (B : Subring K) (h : K) (hn : h ≠ 0) (i : ℕ) :
    Subring (L K) where
  carrier := {x | ∀ d, x.coeff d * h ^ weight i d ∈ B}
  zero_mem' := by simp
  one_mem' := by
    intro d
    change (single (0 : E) (1 : K)).coeff d * _ ∈ B
    by_cases hd : 0 = d
    · subst d; simp [weight]
    · simp [hd]
  neg_mem' := by
    intro x hx d
    simpa using B.neg_mem (hx d)
  add_mem' := by
    intro x y hx hy d
    simpa [add_mul] using B.add_mem (hx d) (hy d)
  mul_mem' := by
    intro x y hx hy d
    rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_mul]
    apply B.sum_mem
    intro a _
    have e : weight i d = weight i a + weight i (-a + d) := by
      simp only [weight, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [e, zpow_add₀ hn, mul_mul_mul_comm]
    exact B.mul_mem (hx a) (hy _)

theorem arm_le (B : Subring K) (h : K) (hn : h ≠ 0) (i : ℕ) :
    arm B h i ≤ weighted B h hn i := by
  have aux (d : E) (x : K) (hx : x * h ^ weight i d ∈ B) :
      single d x ∈ weighted B h hn i := by
    intro e
    by_cases he : d = e
    · subst e; simpa using hx
    · simp [he]
  refine sup_le ?_ (Subring.closure_le.mpr ?_)
  · rintro _ ⟨a, ha, rfl⟩
    apply aux 0 a
    simpa [weight] using (show a ∈ B from ha)
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · apply aux; simp [weight, hn]
    · apply aux; simp [weight, hn]
    · apply aux; simp [weight]
    · apply aux; simp [weight]

theorem mem_arm (B : Subring K) (h : K) (hn : h ≠ 0) (i : ℕ) (x : K) :
    c x ∈ arm B h i ↔ x ∈ B := by
  constructor
  · intro hx
    have he := arm_le B h hn i hx 0
    change (single (0 : E) x).coeff 0 * h ^ weight i 0 ∈ B at he
    simpa [weight] using he
  · intro hx
    exact (show B.map c ≤ arm B h i from le_sup_left) ⟨x, hx, rfl⟩

theorem intersection {ι : Type*} (A : Subring K) (B : ι → Subring K) (h : ι → K)
    (hn : ∀ i, h i ≠ 0) (n : ι → ℕ) :
    (central A 1 ⊓ central A (-1)) ⊓ (⨅ i, arm (B i) (h i) (n i)) =
      (A ⊓ ⨅ i, B i).map c := by
  rw [central_inter]
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ⟨ha, Subring.mem_iInf.mpr fun i =>
      (mem_arm _ _ (hn i) _ _).mp (Subring.mem_iInf.mp hx i)⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, Subring.mem_iInf.mpr fun i =>
      (mem_arm _ _ (hn i) _ _).mpr (Subring.mem_iInf.mp hb i)⟩

theorem m_mul (a b : E) : (m a : L K) * m b = m (a+b) := by
  simp [m, single_mul_single]

theorem m_pow (a : E) (n : ℕ) : (m a : L K) ^ n = m (n • a) := by
  simp [m, single_pow]

theorem arm_coords (B : Subring K) (h : K) (hm : h ∈ B) (hn : h ≠ 0) (i : ℕ) :
    m (1, 0) ∈ arm B h i ∧ single (1, 0) h⁻¹ ∈ arm B h i ∧
    m (-(i : ℤ), 1) ∈ arm B h i ∧ m (i, -1) ∈ arm B h i := by
  have hgen : ∀ x ∈ ({single (1, 0) h⁻¹, single (-1, 0) h, m (-(i : ℤ), 1),
        m (i, -1)} : Set (L K)), x ∈ arm B h i :=
    fun _ hx => (show Subring.closure _ ≤ arm B h i from le_sup_right)
      (Subring.subset_closure hx)
  have hz := hgen (single (1, 0) h⁻¹) (by simp)
  have ht := (arm B h i).mul_mem ((mem_arm _ _ hn i _).mpr hm) hz
  change single (0 : E) h * _ ∈ _ at ht
  rw [single_mul_single, zero_add, mul_inv_cancel₀ hn] at ht
  exact ⟨ht, hz, hgen _ (by simp), hgen _ (by simp)⟩

theorem inv_t_of_arms (B D : Subring K) (h l : K) (hm : h ∈ B) (hn : h ≠ 0)
    (lm : l ∈ D) (ln : l ≠ 0) (i j : ℕ) (hij : i < j) :
    m (-1, 0) ∈ arm B h i ⊔ arm D l j := by
  let S := arm B h i ⊔ arm D l j
  have hB : arm B h i ≤ S := le_sup_left
  have hD : arm D l j ≤ S := le_sup_right
  obtain ⟨ht, _, _, hwi⟩ := arm_coords B h hm hn i
  have hwj := (arm_coords D l lm ln j).2.2.1
  have he := S.mul_mem (S.pow_mem (hB ht) (j-i-1)) (S.mul_mem (hD hwj) (hB hwi))
  rw [m_pow, m_mul, m_mul] at he
  convert he using 2
  ext <;> simp; omega

theorem inv_t_of_central (A B : Subring K) (h : K) (hm : h ∈ B) (hn : h ≠ 0)
    (i : ℕ) (hi : 0 < i) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    m (-1, 0) ∈ central A s ⊔ arm B h i := by
  let S := central A s ⊔ arm B h i
  have ha : arm B h i ≤ S := le_sup_right
  have hc : ∀ x ∈ ({m (s, 0), m (0, -s)} : Set (L K)), x ∈ S :=
    fun _ hx => (show central A s ≤ S from le_sup_left)
      ((show Subring.closure _ ≤ central A s from le_sup_right) (Subring.subset_closure hx))
  rcases hs with rfl | rfl
  · obtain ⟨ht, _, hw, _⟩ := arm_coords B h hm hn i
    have he := S.mul_mem (S.pow_mem (ha ht) (i-1)) (S.mul_mem (ha hw) (hc (m (0, -1)) (by simp)))
    rw [m_pow, m_mul, m_mul] at he
    convert he using 2
    ext <;> simp; omega
  · exact hc _ (by simp)

/-- Once t is inverted, every torus coordinate and the inverse of h are available. -/
theorem torus_of_arm (S : Subring (L K)) (B : Subring K) (h : K) (hm : h ∈ B)
    (hn : h ≠ 0) (i : ℕ) (ha : arm B h i ≤ S) (ht : m (-1, 0) ∈ S) :
    c h⁻¹ ∈ S ∧ m (1, 0) ∈ S ∧ m (0, 1) ∈ S ∧ m (0, -1) ∈ S := by
  obtain ⟨ht', hz, hw, hw'⟩ := arm_coords B h hm hn i
  refine ⟨?_, ha ht', ?_, ?_⟩
  · have e := S.mul_mem ht (ha hz)
    change single (0 : E) h⁻¹ ∈ S
    simpa [m, single_mul_single, Prod.mk_add_mk, Prod.mk_zero_zero] using e
  · have e := S.mul_mem (S.pow_mem (ha ht') i) (ha hw)
    rw [m_pow, m_mul] at e
    convert e using 2
    ext <;> simp
  · have e := S.mul_mem (S.pow_mem ht i) (ha hw')
    rw [m_pow, m_mul] at e
    convert e using 2
    ext <;> simp

end OMA.MO363621.Atlas

namespace OMA.MO363621
open TopologicalSpace Atlas

universe u
variable {X : Scheme.{u}} [IsIntegral X]
local instance top_ne' : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

noncomputable def regular (V : X.Opens) [Nonempty V] : Subring X.functionField :=
  (X.germToFunctionField V).hom.range

theorem regular_cover {ι : Type u} (V : ι → X.Opens) [∀ i, Nonempty (V i)]
    (hV : ⊤ ≤ iSup V) : regular (⊤ : X.Opens) = ⨅ i, regular (V i) := by
  ext a
  rw [Subring.mem_iInf]
  exact global_iff_of_cover V hV a

/-- The selected charts in one component. -/
structure Charts (X : Scheme.{u}) [IsIntegral X] where
  U : X.Opens
  affineU : IsAffineOpen U
  neU : Nonempty U
  J : Type u
  V : J → X.Opens
  affineV : ∀ i, IsAffineOpen (V i)
  neV : ∀ i, Nonempty (V i)
  n : J → ℕ
  inj : Function.Injective n
  pos : ∀ i, 0 < n i
  h : ∀ i, Γ(X, V i)
  hne : ∀ i, h i ≠ 0
  common : ∀ i, ∃ a : Γ(X, U), X.basicOpen a = X.basicOpen (h i)

instance (D : Charts X) : Nonempty D.U := D.neU
instance (D : Charts X) (i : D.J) : Nonempty (D.V i) := D.neV i

theorem charts_exist {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ D : Charts X, regular (⊤ : X.Opens) = regular D.U ⊓ ⨅ i, regular (D.V i) := by
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have hne : Nonempty U := ⟨⟨_, hu⟩⟩
  obtain ⟨J, hJ, V, hV, ne, e⟩ := countable_affine_tests f U hU
  have : Countable J := hJ.to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat J
  have hv (i) : genericPoint X ∈ V i :=
    ((genericPoint_spec X).mem_open_set_iff (V i).isOpen).mpr (by simpa using ne i)
  choose a h he hx using fun i => exists_basicOpen_le_affine_inter hU (hV i)
    (genericPoint X) ⟨hu, hv i⟩
  have hne' (i) : h i ≠ 0 := by
    intro hi
    have hxi := hx i
    rw [he, hi, Scheme.basicOpen_zero] at hxi
    exact hxi
  refine ⟨⟨U, hU, hne, J, V, hV, ne, fun j => (n j).succ, Nat.succ_injective.comp hn,
    fun _ => Nat.succ_pos _, h, hne', fun i => ⟨a i, he i⟩⟩, ?_⟩
  change regular (⊤ : X.Opens) = regular U ⊓ ⨅ i, regular (V i)
  ext x
  rw [Subring.mem_inf, Subring.mem_iInf]
  constructor
  · rintro ⟨b, rfl⟩
    have hb : ∀ W : X.Opens, ∀ [Nonempty W], (X.germToFunctionField ⊤).hom b ∈ regular W :=
      fun W _ => ⟨X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op b,
        X.presheaf.germ_res_apply _ _ _ _⟩
    exact ⟨hb U, fun i => hb (V i)⟩
  · rintro ⟨⟨b, rfl⟩, hx⟩
    exact (e b).mpr hx

namespace Charts
variable (D : Charts X)

noncomputable def parameter (i : D.J) : X.functionField :=
  X.germToFunctionField (D.V i) (D.h i)

theorem parameter_ne (i : D.J) : D.parameter i ≠ 0 :=
  fun h => D.hne i (X.germToFunctionField_injective _ (h.trans (map_zero _).symm))

theorem parameter_mem (i : D.J) : D.parameter i ∈ regular (D.V i) := ⟨D.h i, rfl⟩

noncomputable def ring : Option (Option D.J) → Subring (L X.functionField)
  | none => central (regular D.U) 1
  | some none => central (regular D.U) (-1)
  | some (some i) => arm (regular (D.V i)) (D.parameter i) (D.n i)

theorem ring_intersection
    (he : regular (⊤ : X.Opens) = regular D.U ⊓ ⨅ i, regular (D.V i)) :
    (⨅ i, D.ring i) = (regular (⊤ : X.Opens)).map c := by
  rw [he, ← intersection (regular D.U) (fun i => regular (D.V i)) D.parameter D.parameter_ne D.n]
  ext x
  simp only [Subring.mem_iInf, Subring.mem_inf, Option.forall, ring]
  tauto

end Charts
end OMA.MO363621

namespace OMA.MO363621
open Atlas
universe u
variable {X : Scheme.{u}} [IsIntegral X]
local instance top_ne'' : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

/-- Geometric realization of the explicit Laurent subrings as affine charts.
The compatibility records the chart projections over X on generic germs. -/
def RealizeCharts : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k)),
    Smooth f → ∀ D : Charts X,
      ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (p : Y ⟶ X)
        (j : L X.functionField →+* Y.functionField)
        (W : Option (Option D.J) → Y.Opens) (_ : ∀ i, Nonempty (W i)),
        Smooth (p ≫ f) ∧ IsSeparated (p ≫ f) ∧ Function.Injective j ∧ ⊤ ≤ iSup W ∧
        (∀ i, regular (W i) = (D.ring i).map j) ∧
        ∀ a, Y.germToFunctionField ⊤ (p.appTop a) = j (c (X.germToFunctionField ⊤ a))

theorem bijective_from_charts (D : Charts X)
    (he : regular (⊤ : X.Opens) = regular D.U ⊓ ⨅ i, regular (D.V i))
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ X) (j : L X.functionField →+* Y.functionField)
    (W : Option (Option D.J) → Y.Opens) [∀ i, Nonempty (W i)]
    (hj : Function.Injective j) (hw : ⊤ ≤ iSup W)
    (hR : ∀ i, regular (W i) = (D.ring i).map j)
    (hp : ∀ a, Y.germToFunctionField ⊤ (p.appTop a) = j (c (X.germToFunctionField ⊤ a))) :
    Function.Bijective p.appTop := by
  constructor
  · intro a b h
    apply X.germToFunctionField_injective ⊤
    apply RingHom.injective c
    apply hj
    rw [← hp, ← hp, h]
  · intro b
    have hb : Y.germToFunctionField ⊤ b ∈ regular (⊤ : Y.Opens) := ⟨b, rfl⟩
    rw [regular_cover W hw, Subring.mem_iInf] at hb
    have hm (i) := (hR i) ▸ hb i
    obtain ⟨x, _, hx⟩ := Subring.mem_map.mp (hm none)
    have hx' : x ∈ ⨅ i, D.ring i := by
      rw [Subring.mem_iInf]
      intro i
      obtain ⟨y, hy, hy'⟩ := Subring.mem_map.mp (hm i)
      rwa [← hj (hy'.trans hx.symm)]
    rw [D.ring_intersection he] at hx'
    obtain ⟨a, ⟨s, rfl⟩, rfl⟩ := Subring.mem_map.mp hx'
    exact ⟨s, Y.germToFunctionField_injective ⊤ ((hp s).trans hx)⟩

theorem reduction_atlas (hr : RealizeCharts.{u}) :
    type_of% @OMA.S_mo_363621.main.{u} := by
  apply reduction_countable
  intro k _ X _ f hf _ _ _ _ _
  obtain ⟨D, he⟩ := charts_exist f
  obtain ⟨Y, hY, p, j, W, ne, hs, hd, hj, hw, hR, hp⟩ := hr k X f hf D
  exact ⟨Y, p, hs, hd, bijective_from_charts D he p j W hj hw hR hp⟩

end OMA.MO363621


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace OMA.MO363621
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- A principal localization inside a fixed ambient ring. -/
def Loc (A B : Subring R) : Prop :=
  A ≤ B ∧ ∃ d ∈ A, ∃ e ∈ B, d * e = 1 ∧
    ∀ C : Subring R, A ≤ C → e ∈ C → B ≤ C

namespace Loc
variable {A B C : Subring R}

theorem refl (A : Subring R) : Loc A A :=
  ⟨le_rfl, 1, A.one_mem, 1, A.one_mem, one_mul _, fun _ h _ => h⟩

theorem sup (h : Loc A B) (C : Subring R) : Loc (C ⊔ A) (C ⊔ B) := by
  obtain ⟨hle, d, hd, e, he, hde, hgen⟩ := h
  exact ⟨sup_le_sup_left hle _, d, (show A ≤ C ⊔ A from le_sup_right) hd,
    e, (show B ≤ C ⊔ B from le_sup_right) he, hde, fun S hs h' =>
      sup_le (le_sup_left.trans hs) (hgen S (le_sup_right.trans hs) h')⟩

def clear (A : Subring R) (d : R) (hd : d ∈ A) : Subring R where
  carrier := {x | ∃ n : ℕ, x * d ^ n ∈ A}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [neg_mul]; exact A.neg_mem hn⟩
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n+m, by rw [pow_add, mul_mul_mul_comm]; exact A.mul_mem hn hm⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n+m, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (d^n), ← mul_assoc]
    exact A.add_mem (A.mul_mem hn (A.pow_mem hd m)) (A.mul_mem hm (A.pow_mem hd n))

theorem clearing {d e : R} (hd : d ∈ A) (hde : d * e = 1)
    (hg : ∀ C : Subring R, A ≤ C → e ∈ C → B ≤ C) :
    ∀ x ∈ B, ∃ n : ℕ, x * d ^ n ∈ A :=
  hg (clear A d hd) (fun x hx => ⟨0, by simpa using hx⟩)
    ⟨1, by rw [pow_one, mul_comm, hde]; exact A.one_mem⟩

theorem trans (h : Loc A B) (g : Loc B C) : Loc A C := by
  obtain ⟨hab, d, hd, e, he, de, hgen⟩ := h
  obtain ⟨hbc, x, hx, y, hy, xy, ggen⟩ := g
  obtain ⟨n, hn⟩ := clearing hd de hgen x hx
  have hpow : d^n * e^n = 1 := by rw [← mul_pow, de, one_pow]
  refine ⟨hab.trans hbc, d * (x * d^n), A.mul_mem hd hn, e * (y * e^n),
    C.mul_mem (hbc he) (C.mul_mem hy (C.pow_mem (hbc he) n)), ?_, ?_⟩
  · rw [mul_mul_mul_comm, de, one_mul, mul_mul_mul_comm, xy, hpow, one_mul]
  intro S ha hv
  have es := S.mul_mem (ha hn) hv
  rw [← mul_assoc, mul_right_comm, mul_mul_mul_comm, xy, hpow, one_mul, one_mul] at es
  apply ggen S (hgen S ha es)
  have ys := S.mul_mem (S.mul_mem (ha hd) (S.pow_mem (ha hd) n)) hv
  rw [mul_mul_mul_comm, de, one_mul, mul_left_comm, hpow, mul_one] at ys
  exact ys

abbrev inc (h : A ≤ B) : A →+* B := Subring.inclusion h

theorem away (hab : A ≤ B) {d e : R} (hd : d ∈ A) (he : e ∈ B) (hde : d * e = 1)
    (hg : ∀ C : Subring R, A ≤ C → e ∈ C → B ≤ C) :
    let := (inc hab).toAlgebra
    IsLocalization.Away (⟨d, hd⟩ : A) B := by
  let := (inc hab).toAlgebra
  apply IsLocalization.Away.mk
  · exact isUnit_iff_exists_inv.mpr ⟨⟨e, he⟩, Subtype.ext hde⟩
  · intro s
    obtain ⟨n, hn⟩ := clearing hd hde hg s s.property
    exact ⟨n, ⟨_, hn⟩, Subtype.ext rfl⟩
  · intro a b h
    exact ⟨0, by rw [show a = b from Subtype.ext (congrArg (fun x : B => x.val) h)]⟩

abbrev sp (A : Subring R) := Spec (CommRingCat.of A)
def res (h : A ≤ B) : sp B ⟶ sp A := Spec.map (CommRingCat.ofHom (inc h))

theorem res_comp (h : A ≤ B) (g : B ≤ C) : res g ≫ res h = res (h.trans g) := by
  unfold res
  rw [← Spec.map_comp]
  rfl

theorem res_id (h : A ≤ A) : res h = 𝟙 _ := Spec.map_id _

theorem immersion (h : Loc A B) : IsOpenImmersion (res h.1) := by
  obtain ⟨hab, d, hd, e, he, de, hg⟩ := h
  let := (inc hab).toAlgebra
  have := away hab hd he de hg
  exact IsOpenImmersion.of_isLocalization (S := B) (⟨d, hd⟩ : A)

theorem square (h : Loc A B) (g : A ≤ C) {D : Subring R} (hb : B ≤ D) (hc : C ≤ D)
    (hd : D ≤ C ⊔ B) :
    IsPullback (res hc) (res hb) (res g) (res h.1) := by
  obtain ⟨hab, d, hd', e, he, de, hg⟩ := h
  let := (inc hab).toAlgebra
  let := (inc hc).toAlgebra
  have := away hab hd' he de hg
  have hh := away hc (g hd') (hb he) de
    (fun S cs es => hd.trans (sup_le cs (hg S (g.trans cs) es)))
  have : IsLocalization ((Submonoid.powers (⟨d, hd'⟩ : A)).map (inc g)) D := by
    rw [Submonoid.map_powers]
    exact hh
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (inc g) (inc hb) rfl
      (Submonoid.powers (⟨d, hd'⟩ : A)) (Rₘ := B) (Sₘ := D))
end Loc

namespace Loc
variable {I : Type u} (F : I → Subring R) (H : ∀ i j, Loc (F i) (F i ⊔ F j))

def left (i j : I) : sp (F i ⊔ F j) ⟶ sp (F i) := res le_sup_left
def swap (i j : I) : sp (F i ⊔ F j) ⟶ sp (F j ⊔ F i) := res (sup_comm _ _).le
def tri (i j k : I) := (F i ⊔ F j) ⊔ F k

include H in
theorem triple (i j k : I) :
    IsPullback (res (show F i ⊔ F j ≤ tri F i j k from le_sup_left))
      (res (show F i ⊔ F k ≤ tri F i j k from sup_le_sup_right le_sup_left _))
      (left F i j) (left F i k) :=
  (H i k).square le_sup_left _ _ (sup_le_sup_left le_sup_right _)

def turn (i j k : I) : sp (tri F i j k) ⟶ sp (tri F j k i) :=
  res (by unfold tri; exact le_of_eq (by ac_rfl))

def glue (H : ∀ i j, Loc (F i) (F i ⊔ F j)) : Scheme.GlueData.{u} where
  J := I
  U i := sp (F i)
  V ij := sp (F ij.1 ⊔ F ij.2)
  f := left F
  f_open i j := (H i j).immersion
  f_mono i j := by
    have : IsOpenImmersion (left F i j) := (H i j).immersion
    infer_instance
  f_id i := by
    have aux {A B : Subring R} (e : A = B) (h : A ≤ B) : IsIso (res h) := by
      subst B; rw [res_id]; infer_instance
    exact aux (sup_idem _).symm _
  t := swap F
  t_id i := res_id _
  t' i j k := (triple F H i j k).isoPullback.inv ≫ turn F i j k ≫
    (triple F H j k i).isoPullback.hom
  t_fac i j k := by
    rw [← cancel_epi (triple F H i j k).isoPullback.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, turn, swap, res_comp]
  cocycle i j k := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (triple F H i j k).isoPullback.hom]
    simp only [Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, turn, turn, turn, res_comp, res_comp, res_id,
      Category.id_comp]

abbrev Y := (glue F H).glued
abbrev incl (i : I) : sp (F i) ⟶ Y F H := (glue F H).ι i
instance incl_open (i : I) : IsOpenImmersion (incl F H i) :=
  (glue F H).ι_isOpenImmersion i

theorem compat (i j : I) : res (show F i ≤ F i ⊔ F j from le_sup_left) ≫ incl F H i =
    res le_sup_right ≫ incl F H j := by
  have e := (glue F H).glue_condition i j
  change swap F i j ≫ left F j i ≫ incl F H j = left F i j ≫ incl F H i at e
  rw [← Category.assoc, swap, left, res_comp] at e
  exact e.symm

theorem pair (i j : I) : IsPullback (res le_sup_left : sp (F i ⊔ F j) ⟶ sp (F i))
    (res le_sup_right) (incl F H i) (incl F H j) := by
  have e : IsPullback (left F i j) (swap F i j ≫ left F j i) (incl F H i) (incl F H j) :=
    ⟨⟨((glue F H).glue_condition i j).symm.trans (Category.assoc _ _ _).symm⟩,
      ⟨(glue F H).vPullbackConeIsLimit i j⟩⟩
  rw [swap, left, left, res_comp] at e
  exact e

def descend {X : Scheme.{u}} (p : ∀ i, sp (F i) ⟶ X)
    (hp : ∀ i j, (res le_sup_left : sp (F i ⊔ F j) ⟶ _) ≫ p i = res le_sup_right ≫ p j) :
    Y F H ⟶ X := by
  fapply Multicoequalizer.desc
  · exact p
  rintro ⟨i,j⟩
  change left F i j ≫ p i = (swap F i j ≫ left F j i) ≫ p j
  exact (hp i j).trans (congrArg (fun f => f ≫ p j) (res_comp _ _).symm)

theorem incl_descend {X : Scheme.{u}} (p : ∀ i, sp (F i) ⟶ X) (hp) (i : I) :
    incl F H i ≫ descend F H p hp = p i :=
  Multicoequalizer.π_desc _ _ _ _ _

theorem generated {A B : Subring R} {Z : Scheme.{u}} [IsAffine Z]
    (m : sp (A ⊔ B) ⟶ Z) (a : Z ⟶ sp A) (b : Z ⟶ sp B)
    (ha : m ≫ a = res le_sup_left) (hb : m ≫ b = res le_sup_right) :
    IsClosedImmersion m := by
  let E := Scheme.ΓSpecIso (CommRingCat.of ↥(A ⊔ B))
  let r := (m.appTop ≫ E.hom).hom
  have aux {C : Subring R} (h : C ≤ A ⊔ B) (p : Z ⟶ sp C)
      (hp : m ≫ p = res h) :
      C ≤ r.range.map (A ⊔ B).subtype := by
    intro x hx
    refine ⟨inc h ⟨x, hx⟩, ⟨p.appTop ((Scheme.ΓSpecIso (.of C)).inv ⟨x,hx⟩), ?_⟩, rfl⟩
    have e : (Scheme.ΓSpecIso (.of C)).inv ≫ p.appTop ≫ m.appTop ≫ E.hom =
        CommRingCat.ofHom (inc h) := by
      rw [← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hp]
      unfold res E
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom e ⟨x,hx⟩
  have h := sup_le (aux le_sup_left a ha) (aux le_sup_right b hb)
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro y
  obtain ⟨z, ⟨s, hs⟩, hz⟩ := h (E.hom y).property
  refine ⟨s, (ConcreteCategory.bijective_of_isIso E.hom).1 ?_⟩
  exact hs.trans (Subtype.ext hz)

theorem separated {S : Scheme.{u}} [IsAffine S] (p : Y F H ⟶ S) : IsSeparated p := by
  let D := glue F H
  have : ∀ i, IsAffine (D.openCover.X i) := fun i => inferInstanceAs (IsAffine (sp (F i)))
  let := IsClosedImmersion.hasAffineProperty.{u}
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion,
    ← @HasAffineProperty.diagonal_iff @IsClosedImmersion.{u} _ IsClosedImmersion.hasAffineProperty.{u}]
  let := @HasAffineProperty.isLocal_affineProperty @IsClosedImmersion.{u} _ IsClosedImmersion.hasAffineProperty.{u}
  refine AffineTargetMorphismProperty.diagonal_of_openCover_source p D.openCover fun i j => ?_
  refine (@HasAffineProperty.iff_of_isAffine @IsClosedImmersion.{u} _ IsClosedImmersion.hasAffineProperty.{u}
    _ _ (pullback.mapDesc (D.openCover.f i) (D.openCover.f j) p) _).mp ?_
  let a : I := i
  let b : I := j
  change IsClosedImmersion (pullback.mapDesc (incl F H a) (incl F H b) p)
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (pair F H a b).isoPullback.hom]
  apply generated _ (pullback.fst _ _) (pullback.snd _ _)
  · simp only [pullback.mapDesc, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
    exact (pair F H a b).isoPullback_hom_fst
  · simp only [pullback.mapDesc, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
    exact (pair F H a b).isoPullback_hom_snd

open TopologicalSpace
variable [IsDomain R]
theorem integral (i : I) : IsIntegral (Y F H) := by
  have hr : ∀ j, AlgebraicGeometry.IsReduced ((glue F H).openCover.X j) :=
    fun j => inferInstanceAs (AlgebraicGeometry.IsReduced (sp (F j)))
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, AlgebraicGeometry.IsReduced.of_openCover _ (glue F H).openCover⟩
  have he (j : I) : incl F H i (genericPoint (sp (F i))) =
      incl F H j (genericPoint (sp (F j))) := by
    let a : sp (F i ⊔ F j) ⟶ sp (F i) := res le_sup_left
    let b : sp (F i ⊔ F j) ⟶ sp (F j) := res le_sup_right
    have : IsOpenImmersion a := (H i j).immersion
    have : Loc (F j) (F i ⊔ F j) := by rw [sup_comm]; exact H j i
    have : IsOpenImmersion b := this.immersion
    rw [← genericPoint_eq_of_isOpenImmersion a, ← genericPoint_eq_of_isOpenImmersion b,
      ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, show a ≫ incl F H i =
        b ≫ incl F H j from compat F H i j]
  apply (irreducibleSpace_def _).mpr
  apply IsGenericPoint.isIrreducible (x := incl F H i (genericPoint (sp (F i))))
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j,y,rfl⟩ := (glue F H).ι_jointly_surjective x
  rw [he j]
  apply specializes_iff_mem_closure.mp
  exact ((genericPoint_spec (sp (F j))).specializes (Set.mem_univ y)).map
    (incl F H j).continuous

end Loc

open Atlas AddMonoidAlgebra

theorem Loc.map {T : Type*} [CommRing T] {A B : Subring R} (h : Loc A B)
    (f : R →+* T) : Loc (A.map f) (B.map f) := by
  obtain ⟨hab, d, hd, e, he, de, hg⟩ := h
  exact ⟨(fun _ ⟨x,hx,e⟩ => ⟨x,hab hx,e⟩), f d, ⟨d, hd, rfl⟩, f e, ⟨e, he, rfl⟩,
    by rw [← map_mul, de, map_one], fun S ha he' =>
      Subring.map_le_iff_le_comap.mpr (hg _ (Subring.map_le_iff_le_comap.mp ha) he')⟩

theorem Loc.two {A B : Subring R} (h : A ≤ B) {x y z w : R}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) (hw : w ∈ B)
    (ex : x * z = 1) (ey : y * w = 1)
    (hg : ∀ S : Subring R, A ≤ S → z ∈ S → w ∈ S → B ≤ S) : Loc A B := by
  refine ⟨h, x*y, A.mul_mem hx hy, z*w, B.mul_mem hz hw,
    by rw [mul_mul_mul_comm, ex, ey, one_mul], fun S ha he => hg S ha ?_ ?_⟩
  · have := S.mul_mem (ha hy) he
    rwa [mul_left_comm, ey, mul_one] at this
  · have := S.mul_mem (ha hx) he
    rwa [← mul_assoc, ex, one_mul] at this

namespace Atlas
variable {K : Type u} [Field K]

def tor (A : Subring K) := central A 1 ⊔ central A (-1)

theorem cen_le {A : Subring K} {s : ℤ} {S : Subring (L K)}
    (ha : A.map c ≤ S) (hx : m (s,0) ∈ S) (hy : m (0,-s) ∈ S) :
    central A s ≤ S := by
  refine sup_le ha (Subring.closure_le.mpr ?_)
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  exact ⟨hx,hy⟩

theorem cen_mem (A : Subring K) (s : ℤ) :
    m (s,0) ∈ central A s ∧ m (0,-s) ∈ central A s := by
  have h : Subring.closure {m (s,0), m (0,-s)} ≤ central A s := le_sup_right
  exact ⟨h (Subring.subset_closure (by simp)), h (Subring.subset_closure (by simp))⟩

theorem cen_loc (A : Subring K) (s : ℤ) :
    Loc (central A s) (central A s ⊔ central A (-s)) := by
  have h : central A (-s) ≤ central A s ⊔ central A (-s) := le_sup_right
  refine Loc.two le_sup_left (cen_mem A s).1 (cen_mem A s).2
    (h (cen_mem A (-s)).1) (h (cen_mem A (-s)).2) ?_ ?_ ?_
  · rw [m_mul]; simp [m, Prod.mk_add_mk, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
  · rw [m_mul]; simp [m, Prod.mk_add_mk, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
  · intro S ha hx hy
    exact sup_le ha (cen_le (le_sup_left.trans ha) hx hy)

theorem tor_le {A : Subring K} {S : Subring (L K)} (ha : A.map c ≤ S)
    (ht : m (1,0) ∈ S) (hi : m (-1,0) ∈ S)
    (hq : m (0,1) ∈ S) (hr : m (0,-1) ∈ S) : tor A ≤ S :=
  sup_le (cen_le ha ht hr) (cen_le ha hi (by simpa using hq))

theorem tor_loc {A B : Subring K} (h : Loc A B) : Loc (tor A) (tor B) := by
  let P : Subring (L K) := Subring.closure {m (1,0), m (0,-1)} ⊔
    Subring.closure {m (-1,0), m (0,-(-1 : ℤ))}
  have e (T : Subring K) : tor T = P ⊔ T.map c := by
    unfold tor central P
    rw [sup_sup_sup_comm, sup_idem, sup_comm]
  rw [e,e]
  exact (h.map c).sup P

theorem arm_loc {B W : Subring K} {h : K} (hm : h ∈ B) (hn : h ≠ 0)
    (hw : h⁻¹ ∈ W) (hb : B ≤ W)
    (hg : ∀ S : Subring K, B ≤ S → h⁻¹ ∈ S → W ≤ S) (i : ℕ) :
    Loc (arm B h i) (tor W) := by
  have hc : W.map c ≤ tor W := le_sup_left.trans le_sup_left
  have h1 : central W 1 ≤ tor W := le_sup_left
  have h2 : central W (-1) ≤ tor W := le_sup_right
  have ht := h1 (cen_mem W 1).1
  have ht' := h2 (cen_mem W (-1)).1
  have hq := h2 (cen_mem W (-1)).2
  have hq' := h1 (cen_mem W 1).2
  have hi := hc (show c h⁻¹ ∈ W.map c from ⟨_,hw,rfl⟩)
  refine ⟨sup_le (fun _ ⟨x,hx,e⟩ => hc ⟨x,hb hx,e⟩) (Subring.closure_le.mpr ?_),
    c h, (mem_arm _ _ hn _ _).mpr hm, c h⁻¹, hi, by rw [← map_mul, mul_inv_cancel₀ hn,
      map_one], ?_⟩
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · have hs := (tor W).mul_mem ht hi
      change single _ _ * single (0 : E) _ ∈ _ at hs
      rwa [single_mul_single, add_zero, one_mul] at hs
    · have hs := (tor W).mul_mem ht' (hc ⟨h,hb hm,rfl⟩)
      change single _ _ * single (0 : E) _ ∈ _ at hs
      rwa [single_mul_single, add_zero, one_mul] at hs
    · have hs := (tor W).mul_mem ((tor W).pow_mem ht' i) hq
      rw [m_pow, m_mul] at hs
      simpa [Prod.smul_mk, nsmul_eq_mul, Prod.mk_add_mk] using hs
    · have hs := (tor W).mul_mem ((tor W).pow_mem ht i) hq'
      rw [m_pow, m_mul] at hs
      simpa [Prod.smul_mk, nsmul_eq_mul, Prod.mk_add_mk] using hs
  · intro S ha he
    have hz : single (-1,0) h ∈ S :=
      ha ((show Subring.closure _ ≤ arm B h i from le_sup_right)
        (Subring.subset_closure (by simp)))
    have htinv := S.mul_mem hz he
    change single _ _ * single (0 : E) _ ∈ _ at htinv
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hn] at htinv
    obtain ⟨_, a, b, d⟩ := torus_of_arm S B h hm hn i ha htinv
    exact tor_le (Subring.map_le_iff_le_comap.mpr (hg _
      (Subring.map_le_iff_le_comap.mp (le_sup_left.trans ha)) he)) a htinv b d

end Atlas

open TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X]

theorem reg_le {U W : X.Opens} [Nonempty U] [Nonempty W] (h : W ≤ U) :
    regular U ≤ regular W := by
  rintro _ ⟨a,rfl⟩
  exact ⟨X.presheaf.map (homOfLE h).op a, X.presheaf.germ_res_apply _ _ _ _⟩

theorem basic_loc {U W : X.Opens} [Nonempty U] [Nonempty W] (hu : IsAffineOpen U)
    (x : Γ(X,U)) (hx : W = X.basicOpen x) :
    let t := X.germToFunctionField U x
    t⁻¹ ∈ regular W ∧ regular U ≤ regular W ∧
      ∀ S : Subring X.functionField, regular U ≤ S → t⁻¹ ∈ S → regular W ≤ S := by
  let t := X.germToFunctionField U x
  have h : W ≤ U := hx.trans_le (X.basicOpen_le x)
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have := hu.isLocalization_of_eq_basicOpen x (homOfLE h) hx
  have hr (y : Γ(X,U)) :
      X.germToFunctionField W (algebraMap Γ(X,U) Γ(X,W) y) = X.germToFunctionField U y :=
    X.presheaf.germ_res_apply _ _ _ _
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp
    (IsLocalization.Away.algebraMap_isUnit (S := Γ(X,W)) x)
  have he' : t * X.germToFunctionField W e = 1 := by
    unfold t
    rw [← hr, ← map_mul, he, map_one]
  have hn := left_ne_zero_of_mul (he'.trans_ne one_ne_zero)
  refine ⟨⟨e, (inv_eq_of_mul_eq_one_right he').symm⟩, reg_le h, ?_⟩
  rintro S hs ht _ ⟨y,rfl⟩
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x y
  have eq := congrArg (X.germToFunctionField W) ha
  rw [map_mul, map_pow, hr, hr] at eq
  have hmem := S.mul_mem (hs ⟨a,rfl⟩) (S.pow_mem ht n)
  change X.germToFunctionField U a * t⁻¹ ^ n ∈ S at hmem
  rw [← eq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, mul_one] at hmem
  exact hmem

namespace Charts
variable (D : Charts X)
abbrev Idx := Option (Option D.J)
def base : D.Idx → X.Opens
  | none | some none => D.U
  | some (some i) => D.V i

def meet : D.Idx → X.Opens
  | none | some none => D.U
  | some (some i) => X.basicOpen (D.h i)

theorem by_cases_idx {P : D.Idx → Prop} (a : P none) (b : P (some none))
    (d : ∀ i, P (some (some i))) : ∀ i, P i
  | none => a
  | some none => b
  | some (some i) => d i

instance (i : D.Idx) : Nonempty (D.base i) :=
  D.by_cases_idx (P := fun i => Nonempty (D.base i)) D.neU D.neU D.neV i

instance (i : D.Idx) : Nonempty (D.meet i) := by
  refine D.by_cases_idx (P := fun i => Nonempty (D.meet i)) D.neU D.neU ?_ i
  intro a
  have hp : genericPoint X ∈ D.V a :=
    ((genericPoint_spec X).mem_open_set_iff (D.V a).isOpen).mpr (by simpa using D.neV a)
  exact ⟨⟨_, (X.mem_basicOpen _ _ hp).mpr (isUnit_iff_ne_zero.mpr (D.parameter_ne a))⟩⟩

theorem affine_base : ∀ i, IsAffineOpen (D.base i) :=
  D.by_cases_idx D.affineU D.affineU D.affineV
theorem affine_meet : ∀ i, IsAffineOpen (D.meet i) :=
  D.by_cases_idx D.affineU D.affineU fun i => (D.affineV i).basicOpen _
theorem meet_base : ∀ i, D.meet i ≤ D.base i :=
  D.by_cases_idx le_rfl le_rfl fun i => X.basicOpen_le (D.h i)
theorem meet_U : ∀ i, D.meet i ≤ D.U :=
  D.by_cases_idx le_rfl le_rfl fun i => (D.common i).choose_spec.symm.trans_le (X.basicOpen_le _)
theorem base_le : ∀ i, (regular (D.base i)).map c ≤ D.ring i :=
  D.by_cases_idx le_sup_left le_sup_left fun _ => le_sup_left

def big (i : D.Idx) := tor (regular (D.meet i))
theorem big_loc : ∀ i, Loc (tor (regular D.U)) (D.big i) := by
  refine D.by_cases_idx (Loc.refl _) (Loc.refl _) ?_
  intro i
  obtain ⟨a,ha⟩ := D.common i
  obtain ⟨he, hl, hg⟩ := basic_loc (W := D.meet (some (some i))) D.affineU a ha.symm
  refine tor_loc ⟨hl, X.germToFunctionField D.U a, ⟨_,rfl⟩, _, he, ?_, hg⟩
  apply mul_inv_cancel₀
  intro hz
  have hzero := X.germToFunctionField_injective D.U (hz.trans (map_zero _).symm)
  rw [hzero, Scheme.basicOpen_zero] at ha
  obtain ⟨x,hx⟩ := Classical.choice (inferInstance : Nonempty (D.meet (some (some i))))
  exact (show x ∈ (⊥ : X.Opens) from ha.ge hx).elim

theorem to_big : ∀ i, Loc (D.ring i) (D.big i) := by
  refine D.by_cases_idx (cen_loc _ 1) ?_ ?_
  · change Loc (central _ (-1)) (tor (regular D.U))
    rw [tor, sup_comm]
    simpa only [neg_neg] using cen_loc (regular D.U) (-1)
  · intro i
    obtain ⟨he, hl, hg⟩ := basic_loc (W := D.meet (some (some i))) (D.affineV i) (D.h i) rfl
    exact arm_loc (D.parameter_mem i) (D.parameter_ne i) he hl hg _

set_option maxHeartbeats 800000 in
theorem arm_big_le (i : D.J) {S : Subring (L X.functionField)}
    (h : D.ring (some (some i)) ≤ S) (ht : m (-1,0) ∈ S) :
    D.big (some (some i)) ≤ S := by
  obtain ⟨hi, h1, h2, h3⟩ := torus_of_arm _ _ _ (D.parameter_mem i)
    (D.parameter_ne i) (D.n i) h ht
  have hg := (basic_loc (W := D.meet (some (some i))) (D.affineV i) (D.h i) rfl).2.2
  exact tor_le (Subring.map_le_iff_le_comap.mpr (hg _
    (Subring.map_le_iff_le_comap.mp ((D.base_le (some (some i))).trans h)) hi)) h1 ht h2 h3

theorem big_pair (i j : D.Idx) (h : i ≠ j) :
    D.big i ⊔ D.big j ≤ D.ring i ⊔ D.ring j := by
  have aux (a : D.Idx) (ha : D.big a = tor (regular D.U))
      (b : D.J) (ht : m (-1,0) ∈ D.ring a ⊔ D.ring (some (some b))) :
      D.big a ⊔ D.big (some (some b)) ≤ D.ring a ⊔ D.ring (some (some b)) := by
    rw [ha, sup_eq_right.mpr (D.big_loc _).1]
    exact D.arm_big_le b le_sup_right ht
  have h₁ (b : D.J) := aux none rfl b (inv_t_of_central _ _ _ (D.parameter_mem b)
    (D.parameter_ne b) _ (D.pos b) 1 (.inl rfl))
  have h₂ (b : D.J) := aux (some none) rfl b (inv_t_of_central _ _ _ (D.parameter_mem b)
    (D.parameter_ne b) _ (D.pos b) (-1) (.inr rfl))
  revert h
  revert j i
  refine D.by_cases_idx ?_ ?_ ?_
  · refine D.by_cases_idx (fun h => (h rfl).elim) ?_ (fun b _ => h₁ b)
    intro _
    rw [show D.big none = D.big (some none) from rfl, sup_idem]
    exact le_rfl
  · refine D.by_cases_idx ?_ (fun h => (h rfl).elim) ?_
    · intro _
      rw [show D.big none = D.big (some none) from rfl, sup_idem, sup_comm]
      exact le_rfl
    · exact fun b _ => h₂ b
  · intro a
    refine D.by_cases_idx ?_ ?_ ?_
    · intro _; rw [sup_comm, sup_comm (D.ring _)]; exact h₁ a
    · intro _; rw [sup_comm, sup_comm (D.ring _)]; exact h₂ a
    intro b hab
    have ht : m (-1,0) ∈ D.ring (some (some a)) ⊔ D.ring (some (some b)) := by
      rcases lt_or_gt_of_ne (show D.n a ≠ D.n b from fun e =>
        hab (by rw [D.inj e])) with hlt | hlt
      · exact inv_t_of_arms _ _ _ _ (D.parameter_mem a) (D.parameter_ne a)
          (D.parameter_mem b) (D.parameter_ne b) _ _ hlt
      · rw [sup_comm]
        exact inv_t_of_arms _ _ _ _ (D.parameter_mem b) (D.parameter_ne b)
          (D.parameter_mem a) (D.parameter_ne a) _ _ hlt
    exact sup_le (D.arm_big_le a le_sup_left ht) (D.arm_big_le b le_sup_right ht)

theorem overlap (i j : D.Idx) : Loc (D.ring i) (D.ring i ⊔ D.ring j) := by
  by_cases h : i = j
  · rw [h,sup_idem]; exact Loc.refl _
  rw [← le_antisymm (D.big_pair i j h) (sup_le_sup (D.to_big i).1 (D.to_big j).1)]
  apply (D.to_big i).trans
  have hloc := (D.big_loc j).sup (D.big i)
  rwa [sup_eq_left.mpr (D.big_loc i).1] at hloc
end Charts

namespace Atlas
variable {K A : Type u} [Field K] [CommRing A]

def eval (g : A →+* K) (x y : L K) := MvPolynomial.eval₂Hom (c.comp g) (fun b : Bool =>
  if b then x else y)

theorem eval_inj (g : A →+* K) (hg : Function.Injective g) (p q : E) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : Function.Injective (fun d : Bool →₀ ℕ => d true • p + d false • q)) :
    Function.Injective (eval g (single p a) (single q b)) := by
  classical
  let e := eval g (single p a) (single q b)
  suffices ∀ f, e f = 0 → f = 0 from fun x y h => sub_eq_zero.mp
    (this (x-y) (by rw [map_sub, h, sub_self]))
  intro f hf
  ext d
  by_cases hd : d ∈ f.support
  · let v := fun d : Bool →₀ ℕ => d true • p + d false • q
    have eq : e f = ∑ r ∈ f.support,
        single (v r) (g (f.coeff r) * (a ^ r true * b ^ r false)) := by
      change MvPolynomial.eval₂ _ _ _ = _
      rw [MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.prod_bool]
      change single (0 : E) (g _) * (single p a ^ _ * single q b ^ _) = _
      rw [single_pow, single_pow, single_mul_single, single_mul_single, zero_add]
    have h := congrArg (fun x : L K => x.coeff (v d)) (eq.symm.trans hf)
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem d hd] at h
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
      have h' := (mul_eq_zero.mp h).resolve_right
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
      rw [MvPolynomial.coeff_zero]
      exact hg (h'.trans (map_zero g).symm)
    · intro r _ hr
      simp [show v r ≠ v d from fun h => hr (hi h)]
  · simpa using (MvPolynomial.notMem_support_iff.mp hd)

def plane (B : Subring K) (x y : L K) := B.map c ⊔ Subring.closure {x,y}
theorem plane_coord (B : Subring K) (x y : L K) :
    x ∈ plane B x y ∧ y ∈ plane B x y := by
  have h : Subring.closure {x,y} ≤ plane B x y := le_sup_right
  exact ⟨h (Subring.subset_closure (by simp)), h (Subring.subset_closure (by simp))⟩

theorem eval_range (g : A →+* K) (x y : L K) :
    (eval g x y).range = plane g.range x y := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h : g.range.map c ≤ plane g.range x y := le_sup_left
      exact h ⟨g a, ⟨a,rfl⟩, by simp [eval]⟩
    | add f g' hf hg => rw [map_add]; exact Subring.add_mem _ hf hg
    | mul_X f n hf =>
      rw [map_mul]
      apply Subring.mul_mem _ hf
      cases n
      · simpa [eval] using (plane_coord g.range x y).2
      · simpa [eval] using (plane_coord g.range x y).1
  · refine sup_le ?_ (Subring.closure_le.mpr ?_)
    · rintro _ ⟨_, ⟨a,rfl⟩,rfl⟩
      exact ⟨MvPolynomial.C a, by simp [eval]⟩
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
      exact ⟨⟨MvPolynomial.X true, by simp [eval]⟩, ⟨MvPolynomial.X false, by simp [eval]⟩⟩

theorem plane_smooth (g : A →+* K) (x y : L K) (hi : Function.Injective (eval g x y))
    (f : A →+* plane g.range x y) (hf : ∀ a, (f a).val = c (g a)) :
    Smooth (Spec.map (CommRingCat.ofHom f)) := by
  let E := eval g x y
  let P := plane g.range x y
  let u : MvPolynomial Bool A →+* P := E.codRestrict P fun a =>
    (eval_range g x y).le ⟨a,rfl⟩
  have hu : Function.Bijective u := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), fun a => ?_⟩
    obtain ⟨b,hb⟩ := (eval_range g x y).ge a.property
    exact ⟨b, Subtype.ext hb⟩
  have he : f = u.comp (algebraMap A (MvPolynomial Bool A)) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change (f a).val = eval g x y (MvPolynomial.C a)
    simp [hf, eval]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change f.Smooth
  rw [he]
  apply RingHom.Smooth.comp _ (RingHom.Smooth.of_bijective hu)
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

theorem arm_plane (B : Subring K) (h : K) (hn : h ≠ 0) (i : ℕ) :
    Loc (plane B (single (1,0) h⁻¹) (m (-(i : ℤ),1))) (arm B h i) := by
  let x := single ((1,0) : E) h⁻¹
  let y := m (K := K) (-(i : ℤ),1)
  have hgen : Subring.closure {x, single (-1,0) h, y, m (i,-1)} ≤ arm B h i := le_sup_right
  have hle : plane B x y ≤ arm B h i := by
    refine sup_le le_sup_left (le_trans (Subring.closure_mono ?_) hgen)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    exact hz.imp_right fun h => Or.inr (Or.inl h)
  refine Loc.two hle (plane_coord B x y).1 (plane_coord B x y).2
    (hgen (show single (-1,0) h ∈ _ from Subring.subset_closure (by simp)))
    (hgen (show m (i,-1) ∈ _ from Subring.subset_closure (by simp))) ?_ ?_ ?_
  · change single _ _ * _ = _
    rw [single_mul_single, inv_mul_cancel₀ hn]
    exact congrArg (fun v : E => single v (1 : K)) (by ext <;> simp)
  · unfold y
    rw [m_mul]
    exact congrArg (m (K := K)) (show ((-(i : ℤ),1) : E) + ((i : ℤ),(-1 : ℤ)) = 0 by ext <;> simp)
  · intro S ha hz hw
    refine sup_le (le_sup_left.trans ha) (Subring.closure_le.mpr ?_)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨ha (plane_coord B x y).1, hz, ha (plane_coord B x y).2, hw⟩

end Atlas

open Loc

section Projection
variable {V W : X.Opens} [Nonempty V] [Nonempty W] {A B : Subring (L X.functionField)}

def constants (h : (regular V).map c ≤ A) : Γ(X,V) →+* A :=
  (c.comp (X.germToFunctionField V).hom).codRestrict _ fun a => h ⟨_,⟨a,rfl⟩,rfl⟩

def proj (hv : IsAffineOpen V) (h : (regular V).map c ≤ A) : sp A ⟶ X :=
  Spec.map (CommRingCat.ofHom (constants h)) ≫ hv.fromSpec

theorem proj_res (hv : IsAffineOpen V) (h : (regular V).map c ≤ A) (g : A ≤ B) :
    res g ≫ proj hv h = proj hv (h.trans g) := by
  unfold proj res
  rw [← Spec.map_comp_assoc]
  rfl

theorem proj_change (hv : IsAffineOpen V) (hw : IsAffineOpen W) (g : W ≤ V)
    (h : (regular V).map c ≤ A) (h' : (regular W).map c ≤ A) :
    proj hv h = proj hw h' := by
  unfold proj
  rw [← hv.map_fromSpec hw (homOfLE g).op, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact congrArg c (X.presheaf.germ_res_apply (homOfLE g) _ _ a).symm

theorem proj_smooth (hv : IsAffineOpen V) (h : (regular V).map c ≤ A)
    (x y : L X.functionField) (hi : Function.Injective (eval (X.germToFunctionField V).hom x y))
    (hl : Loc (plane (regular V) x y) A) : Smooth (proj hv h) := by
  have h0 : (regular V).map c ≤ plane (regular V) x y := le_sup_left
  rw [← proj_res hv h0 hl.1]
  have := hl.immersion
  have : Smooth (Spec.map (CommRingCat.ofHom (constants h0))) :=
    plane_smooth _ x y hi _ (fun _ => rfl)
  unfold proj
  infer_instance

theorem smooth_center (hv : IsAffineOpen V) (s : ℤ) (hs : s ≠ 0)
    (h : (regular V).map c ≤ central (regular V) s) :
    Smooth (proj hv h) := by
  refine proj_smooth hv h (m (s,0)) (m (0,-s))
    (eval_inj _ (X.germToFunctionField_injective _) _ _ _ _ one_ne_zero one_ne_zero ?_)
    (Loc.refl _)
  intro a b hab
  have h₁ := congrArg Prod.fst hab
  have h₂ := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, Int.nsmul_eq_mul,
    mul_zero, add_zero, zero_add] at h₁ h₂
  ext i
  cases i
  · exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hs) h₂
  · exact_mod_cast mul_right_cancel₀ hs h₁

end Projection
namespace Charts
variable (D : Charts X)

def piece (i : D.Idx) : sp (D.ring i) ⟶ X := proj (D.affine_base i) (D.base_le i)

theorem piece_smooth : ∀ i, Smooth (D.piece i) := by
  refine D.by_cases_idx (smooth_center D.affineU 1 one_ne_zero _)
    (smooth_center D.affineU (-1) (by decide) _) ?_
  intro i
  refine proj_smooth (D.affineV i) _ (single (1,0) (D.parameter i)⁻¹) (m (-(D.n i : ℤ),1))
    (eval_inj _ (X.germToFunctionField_injective _) _ _ _ _ (inv_ne_zero (D.parameter_ne i))
      one_ne_zero ?_) (arm_plane _ _ (D.parameter_ne i) _)
  intro a b hab
  have h₁ := congrArg Prod.fst hab
  have h₂ := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, Int.nsmul_eq_mul,
    mul_zero, mul_one, zero_add] at h₁ h₂
  rw [h₂] at h₁
  ext t
  cases t
  · exact_mod_cast h₂
  · exact_mod_cast add_right_cancel h₁

theorem piece_comp (i : D.Idx) {A : Subring (L X.functionField)}
    (h : D.ring i ≤ A) (g : D.big i ≤ A) :
    res h ≫ D.piece i = proj D.affineU
      ((show (regular D.U).map c ≤ tor (regular D.U) from le_sup_left.trans le_sup_left).trans
        ((D.big_loc i).1.trans g)) := by
  have hw : (regular (D.meet i)).map c ≤ A :=
    (show _ ≤ D.big i from le_sup_left.trans le_sup_left).trans g
  rw [piece, proj_res]
  exact (proj_change _ (D.affine_meet i) (D.meet_base i) _ hw).trans
    (proj_change _ (D.affine_meet i) (D.meet_U i) _ hw).symm

theorem piece_eq (i j : D.Idx) :
    (res le_sup_left : sp (D.ring i ⊔ D.ring j) ⟶ _) ≫ D.piece i =
      res le_sup_right ≫ D.piece j := by
  by_cases h : i = j
  · subst j; rfl
  have hle := D.big_pair i j h
  exact (D.piece_comp i le_sup_left (le_sup_left.trans hle)).trans
    (D.piece_comp j le_sup_right (le_sup_right.trans hle)).symm

def projection := descend D.ring D.overlap D.piece D.piece_eq

theorem projection_smooth : Smooth D.projection := by
  let : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u}) RingHom.Smooth inferInstance
  refine IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth.{u})
    (glue D.ring D.overlap).openCover fun i => ?_
  let j : Option (Option D.J) := i
  exact (incl_descend D.ring D.overlap D.piece D.piece_eq j).symm ▸ D.piece_smooth j
end Charts

namespace Loc
def sat (A : Subring R) : Subring R where
  carrier := {x | ∃ d ∈ A, IsUnit d ∧ x * d ∈ A}
  zero_mem' := ⟨1, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by
    rintro x ⟨d, hd, hu, hx⟩
    exact ⟨d, hd, hu, by rw [neg_mul]; exact A.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨d, hd, hu, hx⟩ ⟨e, he, hv, hy⟩
    refine ⟨d*e, A.mul_mem hd he, hu.mul hv, ?_⟩
    rw [add_mul, ← mul_assoc, mul_comm d, ← mul_assoc]
    exact A.add_mem (A.mul_mem hx he) (A.mul_mem hy hd)
  mul_mem' := by
    rintro x y ⟨d, hd, hu, hx⟩ ⟨e, he, hv, hy⟩
    exact ⟨d*e, A.mul_mem hd he, hu.mul hv,
      by rw [mul_mul_mul_comm]; exact A.mul_mem hx hy⟩

theorem le_sat (A : Subring R) : A ≤ sat A :=
  fun _ hx => ⟨1, A.one_mem, isUnit_one, by rwa [mul_one]⟩

theorem sat_loc (A B : Subring R) (h : Loc A B) : B ≤ sat A := by
  obtain ⟨_,d,hd,e,_,de,hg⟩ := h
  exact hg _ (le_sat _) ⟨d, hd, isUnit_iff_exists_inv.mpr ⟨e,de⟩,
    by rw [mul_comm,de]; exact A.one_mem⟩

theorem sat_central (U : X.Opens) [Nonempty U] (hu : IsAffineOpen U) :
    sat (central (regular U) 1) = ⊤ := by
  let A := central (regular U) 1
  have : IsFractionRing Γ(X,U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hu
  have hc (a : X.functionField) : c a ∈ sat A := by
    obtain ⟨b,d,hd,rfl⟩ := IsFractionRing.div_surjective Γ(X,U) a
    have hne : algebraMap Γ(X,U) X.functionField d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Γ(X,U) X.functionField)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    have hbase (x : Γ(X,U)) : c (algebraMap Γ(X,U) X.functionField x) ∈ A :=
      (show (regular U).map c ≤ A from le_sup_left) ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, hbase d, (isUnit_iff_ne_zero.mpr hne).map c,
      by rw [← map_mul, div_mul_cancel₀ _ hne]; exact hbase b⟩
  have he : tor (regular U) ≤ sat A := sat_loc _ _ (cen_loc _ 1)
  have h1 : central (regular U) 1 ≤ sat A := le_sup_left.trans he
  have h2 : central (regular U) (-1) ≤ sat A := le_sup_right.trans he
  have hx (z : ℤ) : m (z,0) ∈ sat A := by
    have aux (s : ℤ) (h : m (s,0) ∈ sat A) (n : ℕ) : m (n*s,0) ∈ sat A := by
      simpa [m_pow, Prod.smul_mk, nsmul_eq_mul] using (sat A).pow_mem h n
    rcases z with n | n
    · simpa using aux 1 (h1 (cen_mem _ _).1) n
    · simpa [Int.negSucc_eq] using aux (-1) (h2 (cen_mem _ _).1) (n+1)
  have hy (z : ℤ) : m (0,z) ∈ sat A := by
    have aux (s : ℤ) (h : m (0,-s) ∈ sat A) (n : ℕ) : m (0,n * (-s)) ∈ sat A := by
      simpa [m_pow, Prod.smul_mk, nsmul_eq_mul] using (sat A).pow_mem h n
    rcases z with n | n
    · simpa using aux (-1) (h2 (cen_mem _ _).2) n
    · simpa [Int.negSucc_eq] using aux 1 (h1 (cen_mem _ _).2) (n+1)
  apply top_unique
  intro x hx
  clear hx
  change x ∈ sat A
  induction x using AddMonoidAlgebra.induction_on with
  | of d =>
    change m d ∈ sat A
    simpa [m_mul, Prod.mk_add_mk] using (sat A).mul_mem (hx d.1) (hy d.2)
  | add x y hx hy => exact (sat A).add_mem hx hy
  | smul r x h =>
    rw [Algebra.smul_def]
    exact (sat A).mul_mem (hc r) h

theorem extend [IsDomain R] {K : Type u} [Field K] (A : Subring R) (h : sat A = ⊤)
    (g : A →+* K) (hg : Function.Injective g) :
    ∃ j : R →+* K, Function.Injective j ∧ ∀ a : A, j a = g a := by
  let M := (IsUnit.submonoid R).comap A.subtype
  have : IsLocalization M R := by
    constructor
    constructor
    · exact fun x => x.property
    · intro x
      obtain ⟨d,hd,hu,hx⟩ := (show x ∈ sat A by rw [h]; trivial)
      exact ⟨(⟨_, hx⟩, ⟨⟨d, hd⟩, hu⟩), rfl⟩
    · intro a b hab
      exact ⟨1, by rw [show a = b from Subtype.ext hab]⟩
  have hu (x : M) : IsUnit (g x) := by
    have hx : IsUnit (x.val.val) := x.property
    exact isUnit_iff_ne_zero.mpr fun h => hx.ne_zero (congrArg Subtype.val
      (hg (h.trans (map_zero g).symm)))
  refine ⟨IsLocalization.lift hu, ?_, IsLocalization.lift_eq hu⟩
  rw [IsLocalization.lift_injective_iff]
  exact fun a b => ⟨fun e => congrArg g (Subtype.ext e), fun e => congrArg _ (hg e)⟩
end Loc

section Germs
variable {Z T : Scheme.{u}} [IsIntegral Z] [IsIntegral T]

abbrev chartOpen (f : Z ⟶ X) [IsOpenImmersion f] : X.Opens := f ''ᵁ ⊤

instance chartOpen_ne (f : Z ⟶ X) [IsOpenImmersion f] : Nonempty (chartOpen f) :=
  ⟨⟨_, genericPoint Z, trivial, rfl⟩⟩

def germ (f : Z ⟶ X) [IsOpenImmersion f] : Γ(Z,⊤) ⟶ X.functionField :=
  (f.appIso ⊤).inv ≫ X.germToFunctionField (chartOpen f)

theorem germ_app (f : Z ⟶ X) [IsOpenImmersion f] {U : X.Opens} [Nonempty U]
    (h : ⊤ ≤ f ⁻¹ᵁ U) : f.appLE U ⊤ h ≫ germ f = X.germToFunctionField U := by
  rw [germ, ← Category.assoc, Scheme.Hom.appLE_appIso_inv]
  exact X.presheaf.germ_res _ _ _

theorem germ_comp (f : Z ⟶ X) [IsOpenImmersion f] (g : T ⟶ Z) [IsOpenImmersion g] :
    g.appTop ≫ germ (g ≫ f) = germ f := by
  rw [← cancel_epi (f.appIso ⊤).hom]
  conv_rhs => rw [germ, Iso.hom_inv_id_assoc]
  have h : (⊤ : T.Opens) ≤ g ⁻¹ᵁ ⊤ := le_top
  have hg : g.appTop = g.appLE ⊤ ⊤ h := g.app_eq_appLE
  rw [Scheme.Hom.appIso_hom', ← Category.assoc, hg, Scheme.Hom.appLE_comp_appLE]
  exact germ_app (g ≫ f) (U := chartOpen f) _

variable {A B : Subring R} [IsDomain R]

def chart (f : sp A ⟶ X) [IsOpenImmersion f] : A →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ germ f).hom

theorem chart_inj (f : sp A ⟶ X) [IsOpenImmersion f] : Function.Injective (chart f) :=
  (X.germToFunctionField_injective (chartOpen f)).comp
    ((ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv).1.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1)

theorem chart_range (f : sp A ⟶ X) [IsOpenImmersion f] :
    regular (chartOpen f) = (chart f).range := by
  have hs := (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv).2.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := hs a
    exact ⟨b,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(f.appIso ⊤).inv ((Scheme.ΓSpecIso (.of A)).inv a),rfl⟩

theorem chart_comp (f : sp A ⟶ X) [IsOpenImmersion f] (h : A ≤ B)
    [IsOpenImmersion (res h)] (a : A) : chart (res h ≫ f) (inc h a) = chart f a := by
  have e : CommRingCat.ofHom (inc h) ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ germ (res h ≫ f) =
      (Scheme.ΓSpecIso (.of A)).inv ≫ germ f := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
    exact congrArg (fun z => (Scheme.ΓSpecIso (.of A)).inv ≫ z) (germ_comp f (res h))
  exact ConcreteCategory.congr_hom e a

theorem chart_extend (f : sp A ⟶ X) [IsOpenImmersion f] (h : Loc A B)
    (j : R →+* X.functionField) (hj : ∀ a : A, j a = chart f a) :
    let := h.immersion
    ∀ b : B, j b = chart (res h.1 ≫ f) b := by
  intro hi
  have eq (a : A) : j (inc h.1 a).val = chart (res h.1 ≫ f) (inc h.1 a) :=
    (hj a).trans (chart_comp f h.1 a).symm
  obtain ⟨d,hd,e,_,de,hg⟩ := h.2
  intro b
  obtain ⟨n,hn⟩ := Loc.clearing hd de hg b b.property
  let t := inc h.1 ⟨d,hd⟩
  have ht : j t.val ≠ 0 := (isUnit_iff_exists_inv.mpr
    (show ∃ x, t.val * x = 1 from ⟨e,de⟩) |>.map j).ne_zero
  apply mul_right_cancel₀ (pow_ne_zero n ht)
  have he := eq ⟨_,hn⟩
  change j (b.val * t.val ^ n) = chart _ (b * t ^ n) at he
  rw [map_mul, map_pow, map_mul, map_pow, ← eq] at he
  exact he

end Germs

namespace Loc
variable [IsDomain R] {I : Type u} (F : I → Subring R)
  (H : ∀ i j, Loc (F i) (F i ⊔ F j)) [IsIntegral (Y F H)]

theorem agree (i j : I) (u : R →+* (Y F H).functionField)
    (hu : ∀ a : F i, u a = chart (incl F H i) a) :
    ∀ a : F j, u a = chart (incl F H j) a := by
  have hl : Loc (F j) (F i ⊔ F j) := by rw [sup_comm]; exact H j i
  have := hl.immersion
  have := (H i j).immersion
  intro a
  have he := chart_extend (incl F H i) (H i j) u hu (inc hl.1 a)
  have eq : res (H i j).1 ≫ incl F H i = res hl.1 ≫ incl F H j := compat F H i j
  have aux {f g : sp (F i ⊔ F j) ⟶ Y F H} [IsOpenImmersion f] [IsOpenImmersion g]
      (e : f = g) : chart f = chart g := by subst g; rfl
  rw [aux eq] at he
  exact he.trans (chart_comp _ hl.1 a)

theorem realized (i : I) (u : R →+* (Y F H).functionField)
    (hu : ∀ a : F i, u a = chart (incl F H i) a) (j : I) :
    regular (chartOpen (incl F H j)) = (F j).map u := by
  rw [chart_range]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_, a.property, agree F H i j u hu a⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩, (agree F H i j u hu ⟨a,ha⟩).symm⟩

omit [IsDomain R] [IsIntegral (Y F H)] in
theorem covering : ⊤ ≤ ⨆ i, chartOpen (incl F H i) := by
  intro x _
  obtain ⟨i,y,rfl⟩ := (glue F H).ι_jointly_surjective x
  exact Opens.mem_iSup.mpr ⟨i, y, trivial, rfl⟩
end Loc

local instance all_nonempty (Z : Scheme.{u}) [IsIntegral Z] :
    Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z,trivial⟩⟩

theorem proj_sections {V : X.Opens} [Nonempty V] (hv : IsAffineOpen V)
    {A : Subring (L X.functionField)} (h : (regular V).map c ≤ A) :
    (proj hv h).appTop = X.presheaf.map (homOfLE le_top).op ≫
      CommRingCat.ofHom (constants h) ≫ (Scheme.ΓSpecIso (.of A)).inv := by
  have e := congrArg Scheme.Hom.appTop (IsAffineOpen.fromSpec_toSpecΓ hv)
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Iso.eq_inv_comp,
    ← Scheme.ΓSpecIso_inv_naturality] at e
  rw [proj, Scheme.Hom.comp_appTop, e, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]

theorem proj_germ {V : X.Opens} [Nonempty V] (hv : IsAffineOpen V)
    {A : Subring (L X.functionField)} (h : (regular V).map c ≤ A)
    {Z : Scheme.{u}} [IsIntegral Z] (f : sp A ⟶ Z) [IsOpenImmersion f] (p : Z ⟶ X)
    (hp : f ≫ p = proj hv h) (j : L X.functionField →+* Z.functionField)
    (hj : ∀ a : A, j a = chart f a) (a : Γ(X,⊤)) :
    Z.germToFunctionField ⊤ (p.appTop a) = j (c (X.germToFunctionField ⊤ a)) := by
  have e : f.appTop ≫ germ f = Z.germToFunctionField ⊤ := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact germ_app f _
  have eq : p.appTop ≫ Z.germToFunctionField ⊤ = (proj hv h).appTop ≫ germ f := by
    rw [← e, ← Category.assoc, ← Scheme.Hom.comp_appTop, hp]
  rw [proj_sections] at eq
  let b := X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a
  have he : X.germToFunctionField V b = X.germToFunctionField ⊤ a :=
    X.presheaf.germ_res_apply _ _ _ _
  rw [← he]
  exact (ConcreteCategory.congr_hom eq a).trans (hj (constants h b)).symm

theorem realizeCharts : RealizeCharts.{u} := by
  intro k _ X _ f hf D
  let F := D.ring
  let H := D.overlap
  have hi : IsIntegral (Y F H) := integral F H none
  obtain ⟨j,hj,he⟩ := extend (F none) (sat_central D.U D.affineU)
    (chart (incl F H none)) (chart_inj _)
  have hs := D.projection_smooth
  exact ⟨Y F H, hi, D.projection, j, fun i => chartOpen (incl F H i),
    fun _ => inferInstance, inferInstance, separated F H _, hj, covering F H,
    realized F H none j he, proj_germ (D.affine_base none) (D.base_le none) (incl F H none)
      D.projection (incl_descend _ _ D.piece D.piece_eq none) j he⟩

end
end OMA.MO363621

theorem OMA.solution : type_of% @OMA.S_mo_363621.main :=
  OMA.MO363621.reduction_atlas OMA.MO363621.realizeCharts
