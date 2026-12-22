import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Corestriction–Restriction Identity on Continuous Galois Cohomology of Elliptic Curves

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1.H2`:
for every number field `K`, elliptic curve `E / ℚ`, bijective intertwining map
`F : res φ E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`
along `φ = Field.absoluteGaloisGroup.map (algebraMap ℚ K)`, and class
`x ∈ H¹_cont(G_ℚ, E(ℚ̄))` vanishing under `ContinuousCohomology.map φ F 1`,
we have `Module.finrank ℚ K • x = 0`.

The proof works directly on homogeneous continuous cochains `TopRep.homogeneousCochains`,
averaging a shifted 1-cocycle over the `[K : ℚ]` left cosets of `φ.range` in `G_ℚ`.
-/

namespace CorestrictionRestriction

open CategoryTheory ContinuousCohomology TopRep ContRepresentation WeierstrassCurve

/- ### Part 1: Algebraic-closure surjectivity and index `[G_ℚ : φ.range] = [K : ℚ]` -/

/-- Any `ℚ`-algebra homomorphism from `AlgebraicClosure ℚ` into an algebraic extension of `ℚ`
is surjective. -/
private lemma algHom_surjective_of_isAlgebraic {L : Type*} [Field L] [Algebra ℚ L]
    [Algebra.IsAlgebraic ℚ L] (g : AlgebraicClosure ℚ →ₐ[ℚ] L) :
    Function.Surjective g := by
  intro y
  have hint : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  let p : Polynomial ℚ := minpoly ℚ y
  have hmon : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Monic :=
    (minpoly.monic hint).map _
  have hsplits : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  have hfac := hsplits.eq_prod_roots_of_monic hmon
  have hmap : p.map (algebraMap ℚ L) =
      (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map g.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact (g.commutes q).symm
  have heval0 : Polynomial.eval y (p.map (algebraMap ℚ L)) = 0 := by
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ y
  rw [hmap, hfac, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map] at heval0
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval0)
  have hr' : y - g r = 0 := by
    simpa [Function.comp_def] using hr
  exact ⟨r, (sub_eq_zero.mp hr').symm⟩

/-- General version of the index computation for `Field.absoluteGaloisGroup.mapOfAlgebra ℚ K`. -/
private lemma index_range_mapOfAlgebra (K : Type) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K)] :
    let φ := Field.absoluteGaloisGroup.mapOfAlgebra ℚ K
    ∃ (_ : Fintype (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range)),
      Fintype.card (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) = Module.finrank ℚ K := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun _ ↦ IsAlgClosed.splits _ }
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K)
  have hg_surj : Function.Surjective g := algHom_surjective_of_isAlgebraic g
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective g ⟨g.toRingHom.injective, hg_surj⟩
  let ι₀ : K →ₐ[ℚ] AlgebraicClosure ℚ :=
    e.symm.toAlgHom.comp ((Algebra.ofId K (AlgebraicClosure K)).restrictScalars ℚ)
  have hι₀_eq : ∀ a : K, e (ι₀ a) = algebraMap K (AlgebraicClosure K) a := fun a ↦ by
    simp [ι₀]
  let φ := Field.absoluteGaloisGroup.mapOfAlgebra ℚ K
  have hφ_apply : ∀ (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ),
      e ((φ σ).toAlgHom x) = σ.toAlgHom (e x) := fun σ x ↦ by
    change g (((σ.restrictScalarsHom ℚ).restrictNormal (AlgebraicClosure ℚ)) x) = σ.toAlgHom (g x)
    exact (σ.restrictScalarsHom ℚ).restrictNormal_commutes (AlgebraicClosure ℚ) x
  -- Left action of `Field.absoluteGaloisGroup ℚ` on `K →ₐ[ℚ] AlgebraicClosure ℚ`.
  let instAct : MulAction (Field.absoluteGaloisGroup ℚ) (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    { smul := fun τ ι ↦ τ.toAlgHom.comp ι
      one_smul := fun ι ↦ by ext a; rfl
      mul_smul := fun τ₁ τ₂ ι ↦ by ext a; rfl }
  -- Step 1: The stabilizer of `ι₀` is `φ.toMonoidHom.range`.
  have hstab : MulAction.stabilizer (Field.absoluteGaloisGroup ℚ) ι₀ = φ.toMonoidHom.range := by
    ext τ
    simp only [MulAction.mem_stabilizer_iff, MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom]
    constructor
    · intro hfix
      let τE : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := τ
      let σ₀ : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K := (e.symm.trans τE).trans e
      have hσ₀_comm : ∀ a : K, σ₀ (algebraMap K (AlgebraicClosure K) a) =
          algebraMap K (AlgebraicClosure K) a := fun a ↦ by
        have h1 : τE (ι₀ a) = ι₀ a := DFunLike.congr_fun hfix a
        change e (τE (e.symm (algebraMap K (AlgebraicClosure K) a))) =
          algebraMap K (AlgebraicClosure K) a
        have h2 : e.symm (algebraMap K (AlgebraicClosure K) a) = ι₀ a := rfl
        rw [h2, h1, hι₀_eq]
      let σ : Field.absoluteGaloisGroup K :=
        { toRingEquiv := σ₀.toRingEquiv
          commutes' := hσ₀_comm }
      refine ⟨σ, ?_⟩
      apply AlgEquiv.ext
      intro x
      apply e.injective
      change e ((φ σ).toAlgHom x) = e (τE x)
      rw [hφ_apply σ x]
      change e (τE (e.symm (e x))) = e (τE x)
      simp
    · rintro ⟨σ, rfl⟩
      ext a
      apply e.injective
      change e ((φ σ).toAlgHom (ι₀ a)) = e (ι₀ a)
      rw [hφ_apply σ (ι₀ a), hι₀_eq]
      exact σ.commutes a
  -- Step 2: `Field.absoluteGaloisGroup ℚ` acts transitively on `K →ₐ[ℚ] AlgebraicClosure ℚ`.
  have htrans : ∀ ι : K →ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ τ : Field.absoluteGaloisGroup ℚ, τ • ι₀ = ι := by
    intro ι
    let χ : ι₀.fieldRange ≃ₐ[ℚ] ι.fieldRange :=
      ι₀.equivFieldRange.symm.trans ι.equivFieldRange
    let τ : Field.absoluteGaloisGroup ℚ := χ.liftNormal (AlgebraicClosure ℚ)
    refine ⟨τ, ?_⟩
    ext a
    change χ.liftNormal (AlgebraicClosure ℚ) (algebraMap ι₀.fieldRange (AlgebraicClosure ℚ)
      (ι₀.equivFieldRange a)) = ι a
    rw [χ.liftNormal_commutes]
    change ((ι₀.equivFieldRange.symm.trans ι.equivFieldRange) (ι₀.equivFieldRange a) :
      AlgebraicClosure ℚ) = ι a
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  -- Step 3: Orbit-stabilizer gives `(G ⧸ φ.range) ≃ (K →ₐ[ℚ] AlgebraicClosure ℚ)`.
  let e_orb : (K →ₐ[ℚ] AlgebraicClosure ℚ) ≃ MulAction.orbit (Field.absoluteGaloisGroup ℚ) ι₀ :=
    { toFun := fun ι ↦ ⟨ι, htrans ι⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_cast : (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) ≃
      (Field.absoluteGaloisGroup ℚ ⧸ MulAction.stabilizer (Field.absoluteGaloisGroup ℚ) ι₀) :=
    Equiv.cast (congrArg (fun H : Subgroup (Field.absoluteGaloisGroup ℚ) ↦
      Field.absoluteGaloisGroup ℚ ⧸ H) hstab.symm)
  let e_quot : (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) ≃
      (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    e_cast.trans ((MulAction.orbitEquivQuotientStabilizer
      (Field.absoluteGaloisGroup ℚ) ι₀).symm.trans e_orb.symm)
  let hfinHom : Fintype (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    minpoly.AlgHom.fintype ℚ K (AlgebraicClosure ℚ)
  let instFin : Fintype (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) :=
    Fintype.ofEquiv _ e_quot.symm
  refine ⟨instFin, ?_⟩
  rw [Fintype.card_congr e_quot]
  exact AlgHom.card ℚ K (AlgebraicClosure ℚ)

/-- For a number field `K`, the range of `φ = Field.absoluteGaloisGroup.map (algebraMap ℚ K)`
has finite index in `Field.absoluteGaloisGroup ℚ` equal to `Module.finrank ℚ K`. -/
private lemma index_range_absoluteGaloisGroup_map (K : Type) [Field K] [NumberField K] :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ (_ : Fintype (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range)),
      Fintype.card (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) = Module.finrank ℚ K := by
  have halg_eq : (algebraMap ℚ K).toAlgebra = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hfin : @FiniteDimensional ℚ K _ _ (algebraMap ℚ K).toAlgebra.toModule := by
    rw [halg_eq]; infer_instance
  dsimp only [Field.absoluteGaloisGroup.map]
  let _ : Algebra ℚ K := (algebraMap ℚ K).toAlgebra
  have _ : FiniteDimensional ℚ K := hfin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := g.toAlgebra
  have _ : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  obtain ⟨hFT, hcard⟩ := index_range_mapOfAlgebra K
  refine ⟨hFT, hcard.trans ?_⟩
  exact congrArg (fun (A : Algebra ℚ K) ↦ @Module.finrank ℚ K _ _ A.toModule) halg_eq

/- ### Part 2: Continuity of the Galois orbit map `g ↦ g • m₀` on `E(ℚ̄)` -/

/-- For any point `m₀` on `E(ℚ̄)`, the orbit map `g ↦ g • m₀` from `G_ℚ` to the discrete
space `E(ℚ̄)` is continuous. -/
private lemma continuous_galoisRepresentation_orbit (E : WeierstrassCurve.Affine ℚ)
    (m₀ : E.galoisRepresentation) :
    Continuous (fun g : Field.absoluteGaloisGroup ℚ ↦ E.galoisRepresentation.ρ g m₀) := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  cases hm₀ : m₀ with
  | zero =>
    have hconst : (fun g : Field.absoluteGaloisGroup ℚ ↦
        E.galoisRepresentation.ρ g Affine.Point.zero) = fun _ ↦ Affine.Point.zero := by
      funext g; rfl
    rw [hconst]
    exact continuous_const
  | some x y hxy =>
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
    have : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
    have hopen : IsOpen (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
      IntermediateField.fixingSubgroup_isOpen L
    rw [continuous_iff_continuousAt]
    intro g₀
    have hmem : g₀ ∈ (fun g ↦ g₀ * g) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
      ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
    have hU_open : IsOpen
        ((fun g ↦ g₀ * g) ''
          (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :=
      (Homeomorph.mulLeft g₀).isOpenMap _ hopen
    have hnhds : ((fun g ↦ g₀ * g) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) ∈
        nhds g₀ := hU_open.mem_nhds hmem
    rw [ContinuousAt]
    refine Filter.Tendsto.mono_left ?_ (Filter.le_principal_iff.mpr hnhds)
    have hval : ∀ g ∈ (fun h ↦ g₀ * h) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)),
        E.galoisRepresentation.ρ g (Affine.Point.some x y hxy) =
          E.galoisRepresentation.ρ g₀ (Affine.Point.some x y hxy) := by
      rintro g ⟨h, hh, rfl⟩
      let hE : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := h
      have hx_mem : x ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
      have hy_mem : y ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
      have hhx : hE.toAlgHom x = x := hh ⟨x, hx_mem⟩
      have hhy : hE.toAlgHom y = y := hh ⟨y, hy_mem⟩
      have hmul : E.galoisRepresentation.ρ (g₀ * h) (Affine.Point.some x y hxy) =
          E.galoisRepresentation.ρ g₀ (E.galoisRepresentation.ρ h (Affine.Point.some x y hxy)) := by
        rw [map_mul]; rfl
      rw [hmul]
      congr 1
      change Affine.Point.some (hE.toAlgHom x) (hE.toAlgHom y) _ = Affine.Point.some x y hxy
      exact (Affine.Point.some.injEq ..).mpr ⟨hhx, hhy⟩
    exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Filter.mem_principal_self _)
      fun g hg ↦ (hval g hg).symm)

/- ### Part 3: Explicit `TopModuleCat` homology unpacking for short complexes -/

/-- Canonical left homology data for a short complex in `TopModuleCat ℤ`. -/
private noncomputable def topLeftHomologyData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

/-- Unpack a class `x : S₁.homology` whose image under `ShortComplex.homologyMap Φ` vanishes:
there exists a cycle `σ : S₁.X₂` (`S₁.g σ = 0`) representing `x`, whose image `Φ.τ₂ σ` is a
boundary `S₂.f β` in `S₂`, AND any `n : ℕ` for which `n • σ` is a boundary `S₁.f α` satisfies
`n • x = 0`. -/
private lemma homology_unpack {S₁ S₂ : ShortComplex (TopModuleCat ℤ)} (Φ : S₁ ⟶ S₂)
    (x : S₁.homology) (hx : (ShortComplex.homologyMap Φ).hom x = 0) :
    ∃ (σ : S₁.X₂) (_ : S₁.g σ = 0) (β : S₂.X₁),
      S₂.f β = Φ.τ₂ σ ∧ ∀ (n : ℕ), (∃ α : S₁.X₁, S₁.f α = n • σ) → n • x = 0 := by
  let D₁ := topLeftHomologyData S₁
  let D₂ := topLeftHomologyData S₂
  let iso₁ : S₁.homology ≅ D₁.H := S₁.leftHomologyIso.symm ≪≫ D₁.leftHomologyIso
  let iso₂ : S₂.homology ≅ D₂.H := S₂.leftHomologyIso.symm ≪≫ D₂.leftHomologyIso
  let φK : D₁.K ⟶ D₂.K := D₂.liftK (CategoryStruct.comp D₁.i Φ.τ₂) (by
    rw [Category.assoc, Φ.comm₂₃, ← Category.assoc, D₁.wi, Limits.zero_comp])
  have hφK_comm : CategoryStruct.comp φK D₂.i = CategoryStruct.comp D₁.i Φ.τ₂ := D₂.liftK_i _ _
  have hφK_f' : CategoryStruct.comp D₁.f' φK = CategoryStruct.comp Φ.τ₁ D₂.f' := by
    rw [← cancel_mono D₂.i, Category.assoc, Category.assoc, hφK_comm,
      ← Category.assoc, D₁.f'_i, D₂.f'_i, Φ.comm₁₂]
  let φH : D₁.H ⟶ D₂.H := D₁.descH (CategoryStruct.comp φK D₂.π) (by
    rw [← Category.assoc, hφK_f', Category.assoc, D₂.f'_π, Limits.comp_zero])
  have hφH_comm : CategoryStruct.comp D₁.π φH = CategoryStruct.comp φK D₂.π := D₁.π_descH _ _
  let γ : ShortComplex.LeftHomologyMapData Φ D₁ D₂ :=
    { φK := φK
      φH := φH
      commi := hφK_comm
      commf' := hφK_f'
      commπ := hφH_comm }
  have hnat : CategoryStruct.comp iso₁.inv (CategoryStruct.comp (ShortComplex.homologyMap Φ) iso₂.hom) = φH := by
    change CategoryStruct.comp D₁.leftHomologyIso.inv
      (CategoryStruct.comp S₁.leftHomologyIso.hom
        (CategoryStruct.comp (ShortComplex.homologyMap Φ)
          (CategoryStruct.comp S₂.leftHomologyIso.inv D₂.leftHomologyIso.hom))) = γ.φH
    rw [← Category.assoc S₁.leftHomologyIso.hom, ShortComplex.leftHomologyIso_hom_naturality Φ,
      Category.assoc (ShortComplex.leftHomologyMap Φ), ← Category.assoc S₂.leftHomologyIso.hom,
      Iso.hom_inv_id, Category.id_comp, γ.leftHomologyMap_eq]
    simp
  have hπ_surj : Function.Surjective D₁.π.hom := TopModuleCat.cokerπ_surjective _
  obtain ⟨⟨σ, hσ⟩, hσ_eq⟩ := hπ_surj (iso₁.hom x)
  have hσ_ker : S₁.g σ = 0 := hσ
  have hφH0 : φH (iso₁.hom x) = 0 := by
    have h1 : (CategoryStruct.comp iso₁.inv
        (CategoryStruct.comp (ShortComplex.homologyMap Φ) iso₂.hom)) (iso₁.hom x) =
        φH (iso₁.hom x) := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hnat) (iso₁.hom x)
    rw [← h1]
    simp [hx]
  have hD₂π0 : D₂.π (φK ⟨σ, hσ⟩) = 0 := by
    have h1 : (CategoryStruct.comp D₁.π φH) ⟨σ, hσ⟩ = (CategoryStruct.comp φK D₂.π) ⟨σ, hσ⟩ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφH_comm) ⟨σ, hσ⟩
    have h2 : φH (D₁.π ⟨σ, hσ⟩) = D₂.π (φK ⟨σ, hσ⟩) := h1
    rw [← h2, hσ_eq, hφH0]
  have hmem_range : φK ⟨σ, hσ⟩ ∈ D₂.f'.hom.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hD₂π0
  obtain ⟨β, hβ⟩ := hmem_range
  have hβ_eq : S₂.f β = Φ.τ₂ σ := by
    have h1 : D₂.i (D₂.f' β) = D₂.i (φK ⟨σ, hσ⟩) := congrArg (fun z ↦ D₂.i z) hβ
    have h2 : D₂.i (D₂.f' β) = S₂.f β :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₂.f'_i) β
    have h3 : D₂.i (φK ⟨σ, hσ⟩) = Φ.τ₂ (D₁.i ⟨σ, hσ⟩) :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφK_comm) ⟨σ, hσ⟩
    exact h2.symm.trans (h1.trans h3)
  refine ⟨σ, hσ_ker, β, hβ_eq, fun n ⟨α, hα⟩ ↦ ?_⟩
  have hnx_iso : iso₁.hom (n • x) = 0 := by
    let z : D₁.K := ⟨σ, hσ⟩
    have hz_eq : D₁.π z = iso₁.hom x := hσ_eq
    rw [map_nsmul, ← hz_eq, ← map_nsmul]
    have hmem : n • z = D₁.f' α := by
      apply Subtype.ext
      change n • σ = (CategoryStruct.comp D₁.f' D₁.i) α
      rw [D₁.f'_i, hα]
    rw [hmem]
    exact congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₁.f'_π) α
  have hinv := congrArg (fun z ↦ iso₁.inv z) hnx_iso
  simpa using hinv

/- ### Part 4: Explicit homogeneous differential formulas in degrees 0 and 1 -/

private lemma homogeneous_d0_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (α : (homogeneousCochains X).X 0) (g₀ g₁ : G) :
    (((homogeneousCochains X).d 0 1).hom α).1 g₀ g₁ = α.1 g₁ - α.1 g₀ := by
  rw [homogeneousCochains.d_apply, TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply]
  rfl

private lemma homogeneous_d1_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (σ : (homogeneousCochains X).X 1) (g₀ g₁ g₂ : G) :
    (((homogeneousCochains X).d 1 2).hom σ).1 g₀ g₁ g₂ =
      σ.1 g₁ g₂ - (σ.1 g₀ g₂ - σ.1 g₀ g₁) := by
  rw [homogeneousCochains.d_apply, TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply]
  change σ.1 g₁ g₂ - ((TopRep.d X 1).hom (σ.1 g₀)) g₁ g₂ = _
  rw [TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply]
  rfl

private lemma cochainsMap_1_apply {k : Type*} {G H : Type} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G) (F : res φ.toMonoidHom X ⟶ Y)
    (σ : (homogeneousCochains X).X 1) (h₀ h₁ : H) :
    (((cochainsMap φ F).f 1).hom σ).1 h₀ h₁ = F.hom (σ.1 (φ h₀) (φ h₁)) := rfl

/- ### Part 5: Main Theorem (`H2`) -/

/-- Main theorem proving `H2`: corestriction–restriction kills `Module.finrank ℚ K • x`. -/
theorem corestriction_restriction :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1.H2 := by
  intro K _ _ E φ F hF x hx
  let X : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := E.galoisRepresentation
  let Y : TopRep ℤ (Field.absoluteGaloisGroup K) := (E.baseChange K).toAffine.galoisRepresentation
  -- Step 1: Unpack `x` into a homogeneous 1-cocycle `σ` whose restriction is `d β`.
  have h01 : (ComplexShape.up ℕ).prev 1 = 0 :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have h12 : (ComplexShape.up ℕ).next 1 = 2 :=
    ComplexShape.next_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let eX : continuousCohomology 1 X ≅ ((homogeneousCochains X).sc' 0 1 2).homology :=
    (homogeneousCochains X).homologyIsoSc' 0 1 2 h01 h12
  let eY : continuousCohomology 1 Y ≅ ((homogeneousCochains Y).sc' 0 1 2).homology :=
    (homogeneousCochains Y).homologyIsoSc' 0 1 2 h01 h12
  let Φ : (homogeneousCochains X).sc' 0 1 2 ⟶ (homogeneousCochains Y).sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (cochainsMap φ F)
  have hsc_nat : CategoryStruct.comp ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom Φ =
      CategoryStruct.comp
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap φ F))
        ((homogeneousCochains Y).isoSc' 0 1 2 h01 h12).hom :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2 h01 h12).hom.naturality
      (cochainsMap φ F)).symm
  have hhom_nat : CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ) =
      CategoryStruct.comp (ContinuousCohomology.map φ F 1) eY.hom := by
    change CategoryStruct.comp
      (ShortComplex.homologyMap ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom)
      (ShortComplex.homologyMap Φ) =
      CategoryStruct.comp
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap φ F)))
      (ShortComplex.homologyMap ((homogeneousCochains Y).isoSc' 0 1 2 h01 h12).hom)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc_nat]
  let x' : ((homogeneousCochains X).sc' 0 1 2).homology := eX.hom x
  have hx' : (ShortComplex.homologyMap Φ).hom x' = 0 := by
    have h1 : (CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ)) x =
        (CategoryStruct.comp (ContinuousCohomology.map φ F 1) eY.hom) x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hhom_nat) x
    have h2 : (ShortComplex.homologyMap Φ).hom (eX.hom x) =
        eY.hom ((ContinuousCohomology.map φ F 1).hom x) := h1
    rw [show x' = eX.hom x from rfl, h2, hx, map_zero]
  obtain ⟨σ₀, hσ_cyc, β₀, hβ, hkill'⟩ := homology_unpack Φ x' hx'
  let σ : (homogeneousCochains X).X 1 := σ₀
  let β : (homogeneousCochains Y).X 0 := β₀
  have hkill : ∀ (n : ℕ),
      (∃ α : (homogeneousCochains X).X 0, ((homogeneousCochains X).d 0 1).hom α = n • σ) →
      n • x = 0 := fun n hα ↦ by
    have hnx' : n • x' = 0 := hkill' n hα
    have hinv := congrArg (fun z ↦ eX.inv z) hnx'
    rw [map_nsmul, map_zero] at hinv
    have hinv_x : eX.inv x' = x := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) eX.hom_inv_id) x
    rwa [hinv_x] at hinv
  have hσ_cocycle : ∀ g₀ g₁ g₂ : Field.absoluteGaloisGroup ℚ,
      σ.1 g₀ g₁ + σ.1 g₁ g₂ = σ.1 g₀ g₂ := by
    intro g₀ g₁ g₂
    have h0 : (((homogeneousCochains X).d 1 2).hom σ).1 g₀ g₁ g₂ = 0 := by
      have hcyc' : ((homogeneousCochains X).d 1 2).hom σ = 0 := hσ_cyc
      rw [hcyc']; rfl
    rw [homogeneous_d1_apply] at h0
    have h1 : σ.1 g₁ g₂ = σ.1 g₀ g₂ - σ.1 g₀ g₁ := sub_eq_zero.mp h0
    rw [h1]; abel
  have hσ_equiv : ∀ g g₀ g₁ : Field.absoluteGaloisGroup ℚ,
      X.ρ g (σ.1 g₀ g₁) = σ.1 (g * g₀) (g * g₁) := by
    intro g g₀ g₁
    have hinv := σ.2 g
    have hpt := congrArg (fun f : C(_, C(_, X)) ↦ f (g * g₀) (g * g₁)) hinv
    simpa [ContRepresentation.coind₁_apply_apply] using hpt
  -- Step 2: Pull back `β 1` along bijective `F.hom` to shift `σ` to `σ' := σ - d α₀`.
  obtain ⟨m₀, hm₀⟩ := hF.2 (β.1 1)
  have hβ_eq : ∀ h : Field.absoluteGaloisGroup K, β.1 h = F.hom (X.ρ (φ h) m₀) := by
    intro h
    have hinv := β.2 h
    have hpt := congrArg (fun f : C(_, Y) ↦ f h) hinv
    have h1 : Y.ρ h (β.1 1) = β.1 h := by
      simpa [ContRepresentation.coind₁_apply_apply] using hpt
    rw [← h1, ← hm₀]
    exact (F.hom.isIntertwining h m₀).symm
  let α₀_fun : C(Field.absoluteGaloisGroup ℚ, X) :=
    ⟨fun g ↦ X.ρ g m₀, continuous_galoisRepresentation_orbit E m₀⟩
  have hα₀_inv : α₀_fun ∈ ((resolution' X).X 0).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext g'
    change (X.ρ g * X.ρ (g⁻¹ * g')) m₀ = X.ρ g' m₀
    rw [← map_mul, mul_inv_cancel_left]
  let α₀ : (homogeneousCochains X).X 0 := ⟨α₀_fun, hα₀_inv⟩
  let σ' : (homogeneousCochains X).X 1 := σ - ((homogeneousCochains X).d 0 1).hom α₀
  have hσ'_apply : ∀ g₀ g₁ : Field.absoluteGaloisGroup ℚ,
      σ'.1 g₀ g₁ = σ.1 g₀ g₁ - (X.ρ g₁ m₀ - X.ρ g₀ m₀) := fun g₀ g₁ ↦ by
    change σ.1 g₀ g₁ - (((homogeneousCochains X).d 0 1).hom α₀).1 g₀ g₁ = _
    rw [homogeneous_d0_apply]
    rfl
  have hσ'_cocycle : ∀ g₀ g₁ g₂ : Field.absoluteGaloisGroup ℚ,
      σ'.1 g₀ g₁ + σ'.1 g₁ g₂ = σ'.1 g₀ g₂ := by
    intro g₀ g₁ g₂
    rw [hσ'_apply, hσ'_apply, hσ'_apply, ← hσ_cocycle g₀ g₁ g₂]
    abel
  have hσ'_equiv : ∀ g g₀ g₁ : Field.absoluteGaloisGroup ℚ,
      X.ρ g (σ'.1 g₀ g₁) = σ'.1 (g * g₀) (g * g₁) := by
    intro g g₀ g₁
    have hinv := σ'.2 g
    have hpt := congrArg (fun f : C(_, C(_, X)) ↦ f (g * g₀) (g * g₁)) hinv
    simpa [ContRepresentation.coind₁_apply_apply] using hpt
  -- Step 3: `σ'` vanishes on `φ.range × φ.range`, hence is right-`φ.range`-invariant.
  have hσ'_vanish : ∀ h₀ h₁ : Field.absoluteGaloisGroup K, σ'.1 (φ h₀) (φ h₁) = 0 := by
    intro h₀ h₁
    rw [hσ'_apply, sub_eq_zero]
    apply hF.1
    have hβ_pt := congrArg (fun z : (homogeneousCochains Y).X 1 ↦ z.1 h₀ h₁) hβ
    change (((homogeneousCochains Y).d 0 1).hom β).1 h₀ h₁ =
      (((cochainsMap φ F).f 1).hom σ).1 h₀ h₁ at hβ_pt
    rw [homogeneous_d0_apply, cochainsMap_1_apply, hβ_eq h₁, hβ_eq h₀] at hβ_pt
    rw [map_sub, ← hβ_pt]
  have hσ'_right_inv : ∀ (g₀ g₁ : Field.absoluteGaloisGroup ℚ) (h : Field.absoluteGaloisGroup K),
      σ'.1 (g₀ * φ h) g₁ = σ'.1 g₀ g₁ := by
    intro g₀ g₁ h
    have h0 : σ'.1 g₀ (g₀ * φ h) = 0 := by
      have := hσ'_equiv g₀ 1 (φ h)
      rw [mul_one] at this
      rw [← this, show (1 : Field.absoluteGaloisGroup ℚ) = φ 1 from (map_one φ).symm,
        hσ'_vanish 1 h, map_zero]
    have hc := hσ'_cocycle g₀ (g₀ * φ h) g₁
    rw [h0, zero_add] at hc
    exact hc
  -- Step 4: Average `σ'` over left cosets `G_ℚ ⧸ φ.range` to build `α`.
  obtain ⟨instFin, hcard⟩ := index_range_absoluteGaloisGroup_map K
  let α_fun : C(Field.absoluteGaloisGroup ℚ, X) :=
    ∑ q : Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range, σ'.1 q.out
  have hα_apply : ∀ g : Field.absoluteGaloisGroup ℚ,
      α_fun g = ∑ q : Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range, σ'.1 q.out g := by
    intro g
    simp [α_fun]
  have hα_inv : α_fun ∈ ((resolution' X).X 0).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext g'
    simp only [ContRepresentation.coind₁_apply_apply, hα_apply, map_sum]
    have hterm : ∀ q : Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range,
        X.ρ g (σ'.1 q.out (g⁻¹ * g')) = σ'.1 (g • q).out g' := by
      intro q
      rw [hσ'_equiv, mul_inv_cancel_left]
      have hcoset : (g • q).out⁻¹ * (g * q.out) ∈ φ.toMonoidHom.range := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      obtain ⟨h, hh⟩ := hcoset
      have hmul : g * q.out = (g • q).out * φ h := by
        have hh' : φ h = (g • q).out⁻¹ * (g * q.out) := hh
        rw [hh']; group
      rw [hmul, hσ'_right_inv]
    simp_rw [hterm]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
  let α : (homogeneousCochains X).X 0 := ⟨α_fun, hα_inv⟩
  -- Step 5: Show `d 0 1 (α + Module.finrank ℚ K • α₀) = Module.finrank ℚ K • σ`.
  apply hkill (Module.finrank ℚ K)
  refine ⟨α + Module.finrank ℚ K • α₀, ?_⟩
  apply Subtype.ext
  ext g₀ g₁
  change (((homogeneousCochains X).d 0 1).hom (α + Module.finrank ℚ K • α₀)).1 g₀ g₁ =
    (Module.finrank ℚ K • σ).1 g₀ g₁
  rw [map_add, map_nsmul]
  change (((homogeneousCochains X).d 0 1).hom α).1 g₀ g₁ +
      Module.finrank ℚ K • (((homogeneousCochains X).d 0 1).hom α₀).1 g₀ g₁ =
    Module.finrank ℚ K • σ.1 g₀ g₁
  rw [homogeneous_d0_apply, hα_apply, hα_apply, ← Finset.sum_sub_distrib]
  have hdiff : ∀ q : Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range,
      σ'.1 q.out g₁ - σ'.1 q.out g₀ = σ'.1 g₀ g₁ := by
    intro q
    rw [← hσ'_cocycle q.out g₀ g₁]
    abel
  rw [Finset.sum_congr rfl fun q _ ↦ hdiff q, Finset.sum_const, Finset.card_univ, hcard]
  have hσ'_add : σ'.1 g₀ g₁ + (((homogeneousCochains X).d 0 1).hom α₀).1 g₀ g₁ = σ.1 g₀ g₁ := by
    change (σ.1 g₀ g₁ - (((homogeneousCochains X).d 0 1).hom α₀).1 g₀ g₁) +
      (((homogeneousCochains X).d 0 1).hom α₀).1 g₀ g₁ = σ.1 g₀ g₁
    abel
  rw [← nsmul_add, hσ'_add]

end CorestrictionRestriction

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H1.R1.H2`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1.H2 :=
  CorestrictionRestriction.corestriction_restriction
