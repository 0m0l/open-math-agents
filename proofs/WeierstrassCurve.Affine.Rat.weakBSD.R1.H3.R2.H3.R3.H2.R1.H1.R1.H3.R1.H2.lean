import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Restriction–Corestriction on Tate–Shafarevich Groups for Quadratic Extensions

This file proves `H2` of
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H3.R1`:
for any rational elliptic curve `E` and quadratic number field `K / ℚ`, there exists an
additive group homomorphism
`res : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich`
whose kernel is killed by `2` (`∀ x, res x = 0 → (2 : ℕ) • x = 0`).

We combine functoriality of restriction on `tateShafarevich` (via place-by-place completion
embeddings and Galois conjugation invariance) with the homogeneous cochain
corestriction–restriction identity `[K : ℚ] • x = 0` on `H¹_cont(G_ℚ, E(ℚ̄))`.
-/

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
  WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain

namespace QuadResCor


open CategoryTheory ContinuousCohomology TopRep ContRepresentation WeierstrassCurve
open NumberField IsDedekindDomain

/- ### Part 1: Algebraic-closure range lemma & conjugation of `absoluteGaloisGroup.map` -/

/-- Any element `y` in a field `L` over `ℚ` that is integral over `ℚ` lies in the image of any
`ℚ`-algebra homomorphism `g : AlgebraicClosure ℚ →ₐ[ℚ] L`. -/
private lemma mem_range_of_isIntegral {L : Type*} [Field L] [Algebra ℚ L]
    (g : AlgebraicClosure ℚ →ₐ[ℚ] L) {y : L} (hint : IsIntegral ℚ y) :
    ∃ r : AlgebraicClosure ℚ, g r = y := by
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

/-- Every ring homomorphism `f : F →+* L` admits an embedding `g : AlgebraicClosure F →+* AlgebraicClosure L`
intertwining `Field.absoluteGaloisGroup.map f`. -/
private lemma exists_embedding_absoluteGaloisGroup_map {F L : Type*} [Field F] [Field L]
    (f : F →+* L) :
    ∃ g : AlgebraicClosure F →+* AlgebraicClosure L,
      (∀ a : F, g (algebraMap F (AlgebraicClosure F) a) =
        algebraMap L (AlgebraicClosure L) (f a)) ∧
      (∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure F),
        g ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (g x)) := by
  let _ : Algebra F L := f.toAlgebra
  have : Algebra.IsAlgebraic F (AlgebraicClosure F) := AlgebraicClosure.isAlgebraic F
  let g : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, fun a ↦ g.commutes a, fun σ x ↦ ?_⟩
  change g (((σ.restrictScalarsHom F).restrictNormal (AlgebraicClosure F)) x) = σ.toAlgHom (g x)
  exact (σ.restrictScalarsHom F).restrictNormal_commutes (AlgebraicClosure F) x

/-- Given a commutative square of fields `ℚ → K → L_w` and `ℚ → L_v → L_w`, the two induced
homomorphisms `G_{L_w} → G_ℚ` are conjugate by an element `g₀ : G_ℚ`. -/
private lemma absoluteGaloisGroup_map_comp_conjugate
    {K L_v L_w : Type*} [Field K] [Field L_v] [Field L_w] [Algebra ℚ L_w]
    (f_K : ℚ →+* K) (f_w : K →+* L_w) (f_v : ℚ →+* L_v) (j : L_v →+* L_w) :
    ∃ g₀ : Field.absoluteGaloisGroup ℚ,
      ∀ σ : Field.absoluteGaloisGroup L_w,
        Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ) =
          g₀ * Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ) * g₀⁻¹ := by
  obtain ⟨g₁, -, hg₁⟩ := exists_embedding_absoluteGaloisGroup_map f_K
  obtain ⟨g₂, -, hg₂⟩ := exists_embedding_absoluteGaloisGroup_map f_w
  obtain ⟨g₃, -, hg₃⟩ := exists_embedding_absoluteGaloisGroup_map f_v
  obtain ⟨g₄, -, hg₄⟩ := exists_embedding_absoluteGaloisGroup_map j
  let _ : Algebra ℚ (AlgebraicClosure L_w) :=
    ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w)).toAlgebra
  let h₁ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L_w :=
    { toRingHom := g₂.comp g₁
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim ((g₂.comp g₁).comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w))) q }
  let h₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L_w :=
    { toRingHom := g₄.comp g₃
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim ((g₄.comp g₃).comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w))) q }
  have halg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have hex : ∀ a : AlgebraicClosure ℚ, ∃ b : AlgebraicClosure ℚ, h₁ b = h₂ a := fun a ↦
    mem_range_of_isIntegral h₁ ((Algebra.IsIntegral.isIntegral a).map h₂)
  let g₀Fun : AlgebraicClosure ℚ → AlgebraicClosure ℚ := fun a ↦ (hex a).choose
  have hg₀_eq : ∀ a : AlgebraicClosure ℚ, h₁ (g₀Fun a) = h₂ a := fun a ↦ (hex a).choose_spec
  have h₁_inj : Function.Injective h₁ := h₁.toRingHom.injective
  let g₀Hom : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := g₀Fun
      map_one' := h₁_inj (by rw [hg₀_eq, map_one, map_one])
      map_mul' := fun x y ↦ h₁_inj (by rw [hg₀_eq, map_mul, map_mul, hg₀_eq, hg₀_eq])
      map_zero' := h₁_inj (by rw [hg₀_eq, map_zero, map_zero])
      map_add' := fun x y ↦ h₁_inj (by rw [hg₀_eq, map_add, map_add, hg₀_eq, hg₀_eq])
      commutes' := fun q ↦ h₁_inj (by rw [hg₀_eq, h₁.commutes, h₂.commutes]) }
  have hg₀_surj : Function.Surjective g₀Hom := fun b ↦ by
    obtain ⟨a, ha⟩ := mem_range_of_isIntegral h₂ ((Algebra.IsIntegral.isIntegral b).map h₁)
    exact ⟨a, h₁_inj ((hg₀_eq a).trans ha)⟩
  let g₀E : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    AlgEquiv.ofBijective g₀Hom ⟨g₀Hom.toRingHom.injective, hg₀_surj⟩
  have hg₀E_eq : ∀ a : AlgebraicClosure ℚ, h₁ (g₀E a) = h₂ a := hg₀_eq
  let g₀ : Field.absoluteGaloisGroup ℚ := g₀E
  refine ⟨g₀, fun σ ↦ ?_⟩
  apply AlgEquiv.ext
  intro a
  apply h₁.toRingHom.injective
  have hlhs : h₁ ((Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ)).toAlgHom a) =
      σ.toAlgHom (h₁ a) := by
    change g₂ (g₁ ((Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ)).toAlgHom a)) =
      σ.toAlgHom (g₂ (g₁ a))
    rw [hg₁, hg₂]
  have hrhs : h₁ ((g₀ * Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ) * g₀⁻¹).toAlgHom a) =
      σ.toAlgHom (h₁ a) := by
    change h₁ (g₀E ((Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ)).toAlgHom (g₀E.symm a))) = _
    rw [hg₀E_eq]
    change g₄ (g₃ ((Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ)).toAlgHom (g₀E.symm a))) = _
    rw [hg₃, hg₄]
    change σ.toAlgHom (h₂ (g₀E.symm a)) = σ.toAlgHom (h₁ a)
    rw [← hg₀E_eq, AlgEquiv.apply_symm_apply]
  exact hlhs.trans hrhs.symm

/- ### Part 2: Continuity of orbit maps & `TopModuleCat` homology unpacking -/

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

/-- Canonical left homology data for a short complex in `TopModuleCat ℤ`. -/
private noncomputable def topLeftHomologyData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

/-- Unpack homology map vanishing for two morphisms `Φ₁ : S ⟶ S₁` and `Φ₂ : S ⟶ S₂` out of `S`. -/
private lemma homology_unpack_two {S S₁ S₂ : ShortComplex (TopModuleCat ℤ)}
    (Φ₁ : S ⟶ S₁) (Φ₂ : S ⟶ S₂) (x : S.homology)
    (hx : (ShortComplex.homologyMap Φ₁).hom x = 0) :
    ∃ (σ : S.X₂) (_ : S.g σ = 0) (β₁ : S₁.X₁),
      S₁.f β₁ = Φ₁.τ₂ σ ∧
      ((∃ β₂ : S₂.X₁, S₂.f β₂ = Φ₂.τ₂ σ) → (ShortComplex.homologyMap Φ₂).hom x = 0) := by
  let D := topLeftHomologyData S
  let D₁ := topLeftHomologyData S₁
  let D₂ := topLeftHomologyData S₂
  let iso : S.homology ≅ D.H := S.leftHomologyIso.symm ≪≫ D.leftHomologyIso
  let iso₁ : S₁.homology ≅ D₁.H := S₁.leftHomologyIso.symm ≪≫ D₁.leftHomologyIso
  let iso₂ : S₂.homology ≅ D₂.H := S₂.leftHomologyIso.symm ≪≫ D₂.leftHomologyIso
  -- Map data for `Φ₁`
  let φK₁ : D.K ⟶ D₁.K := D₁.liftK (CategoryStruct.comp D.i Φ₁.τ₂) (by
    rw [Category.assoc, Φ₁.comm₂₃, ← Category.assoc, D.wi, Limits.zero_comp])
  have hφK₁_comm : CategoryStruct.comp φK₁ D₁.i = CategoryStruct.comp D.i Φ₁.τ₂ := D₁.liftK_i _ _
  have hφK₁_f' : CategoryStruct.comp D.f' φK₁ = CategoryStruct.comp Φ₁.τ₁ D₁.f' := by
    rw [← cancel_mono D₁.i, Category.assoc, Category.assoc, hφK₁_comm,
      ← Category.assoc, D.f'_i, D₁.f'_i, Φ₁.comm₁₂]
  let φH₁ : D.H ⟶ D₁.H := D.descH (CategoryStruct.comp φK₁ D₁.π) (by
    rw [← Category.assoc, hφK₁_f', Category.assoc, D₁.f'_π, Limits.comp_zero])
  have hφH₁_comm : CategoryStruct.comp D.π φH₁ = CategoryStruct.comp φK₁ D₁.π := D.π_descH _ _
  let γ₁ : ShortComplex.LeftHomologyMapData Φ₁ D D₁ :=
    { φK := φK₁, φH := φH₁, commi := hφK₁_comm, commf' := hφK₁_f', commπ := hφH₁_comm }
  have hnat₁ : CategoryStruct.comp iso.inv
      (CategoryStruct.comp (ShortComplex.homologyMap Φ₁) iso₁.hom) = φH₁ := by
    change CategoryStruct.comp D.leftHomologyIso.inv
      (CategoryStruct.comp S.leftHomologyIso.hom
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₁)
          (CategoryStruct.comp S₁.leftHomologyIso.inv D₁.leftHomologyIso.hom))) = γ₁.φH
    rw [← Category.assoc S.leftHomologyIso.hom, ShortComplex.leftHomologyIso_hom_naturality Φ₁,
      Category.assoc (ShortComplex.leftHomologyMap Φ₁), ← Category.assoc S₁.leftHomologyIso.hom,
      Iso.hom_inv_id, Category.id_comp, γ₁.leftHomologyMap_eq]
    simp
  -- Map data for `Φ₂`
  let φK₂ : D.K ⟶ D₂.K := D₂.liftK (CategoryStruct.comp D.i Φ₂.τ₂) (by
    rw [Category.assoc, Φ₂.comm₂₃, ← Category.assoc, D.wi, Limits.zero_comp])
  have hφK₂_comm : CategoryStruct.comp φK₂ D₂.i = CategoryStruct.comp D.i Φ₂.τ₂ := D₂.liftK_i _ _
  have hφK₂_f' : CategoryStruct.comp D.f' φK₂ = CategoryStruct.comp Φ₂.τ₁ D₂.f' := by
    rw [← cancel_mono D₂.i, Category.assoc, Category.assoc, hφK₂_comm,
      ← Category.assoc, D.f'_i, D₂.f'_i, Φ₂.comm₁₂]
  let φH₂ : D.H ⟶ D₂.H := D.descH (CategoryStruct.comp φK₂ D₂.π) (by
    rw [← Category.assoc, hφK₂_f', Category.assoc, D₂.f'_π, Limits.comp_zero])
  have hφH₂_comm : CategoryStruct.comp D.π φH₂ = CategoryStruct.comp φK₂ D₂.π := D.π_descH _ _
  let γ₂ : ShortComplex.LeftHomologyMapData Φ₂ D D₂ :=
    { φK := φK₂, φH := φH₂, commi := hφK₂_comm, commf' := hφK₂_f', commπ := hφH₂_comm }
  have hnat₂ : CategoryStruct.comp iso.inv
      (CategoryStruct.comp (ShortComplex.homologyMap Φ₂) iso₂.hom) = φH₂ := by
    change CategoryStruct.comp D.leftHomologyIso.inv
      (CategoryStruct.comp S.leftHomologyIso.hom
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₂)
          (CategoryStruct.comp S₂.leftHomologyIso.inv D₂.leftHomologyIso.hom))) = γ₂.φH
    rw [← Category.assoc S.leftHomologyIso.hom, ShortComplex.leftHomologyIso_hom_naturality Φ₂,
      Category.assoc (ShortComplex.leftHomologyMap Φ₂), ← Category.assoc S₂.leftHomologyIso.hom,
      Iso.hom_inv_id, Category.id_comp, γ₂.leftHomologyMap_eq]
    simp
  -- Lift `iso.hom x` to a cycle `⟨σ, hσ⟩ : D.K`.
  have hπ_surj : Function.Surjective D.π.hom := TopModuleCat.cokerπ_surjective _
  obtain ⟨⟨σ, hσ⟩, hσ_eq⟩ := hπ_surj (iso.hom x)
  have hσ_ker : S.g σ = 0 := hσ
  have hφH₁0 : φH₁ (iso.hom x) = 0 := by
    have h1 : (CategoryStruct.comp iso.inv
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₁) iso₁.hom)) (iso.hom x) =
        φH₁ (iso.hom x) := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hnat₁) (iso.hom x)
    rw [← h1]
    simp [hx]
  have hD₁π0 : D₁.π (φK₁ ⟨σ, hσ⟩) = 0 := by
    have h1 : (CategoryStruct.comp D.π φH₁) ⟨σ, hσ⟩ = (CategoryStruct.comp φK₁ D₁.π) ⟨σ, hσ⟩ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφH₁_comm) ⟨σ, hσ⟩
    have h2 : φH₁ (D.π ⟨σ, hσ⟩) = D₁.π (φK₁ ⟨σ, hσ⟩) := h1
    rw [← h2, hσ_eq, hφH₁0]
  have hmem_range : φK₁ ⟨σ, hσ⟩ ∈ D₁.f'.hom.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hD₁π0
  obtain ⟨β₁, hβ₁⟩ := hmem_range
  have hβ₁_eq : S₁.f β₁ = Φ₁.τ₂ σ := by
    have h1 : D₁.i (D₁.f' β₁) = D₁.i (φK₁ ⟨σ, hσ⟩) := congrArg (fun z ↦ D₁.i z) hβ₁
    have h2 : D₁.i (D₁.f' β₁) = S₁.f β₁ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₁.f'_i) β₁
    have h3 : D₁.i (φK₁ ⟨σ, hσ⟩) = Φ₁.τ₂ (D.i ⟨σ, hσ⟩) :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφK₁_comm) ⟨σ, hσ⟩
    exact h2.symm.trans (h1.trans h3)
  refine ⟨σ, hσ_ker, β₁, hβ₁_eq, fun ⟨β₂, hβ₂⟩ ↦ ?_⟩
  have hφK₂_eq : φK₂ ⟨σ, hσ⟩ = D₂.f' β₂ := by
    apply Subtype.ext
    have h1 : D₂.i (φK₂ ⟨σ, hσ⟩) = Φ₂.τ₂ σ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφK₂_comm) ⟨σ, hσ⟩
    have h2 : D₂.i (D₂.f' β₂) = S₂.f β₂ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₂.f'_i) β₂
    exact h1.trans (hβ₂.symm.trans h2.symm)
  have hφH₂0 : φH₂ (iso.hom x) = 0 := by
    have h1 : (CategoryStruct.comp D.π φH₂) ⟨σ, hσ⟩ = (CategoryStruct.comp φK₂ D₂.π) ⟨σ, hσ⟩ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφH₂_comm) ⟨σ, hσ⟩
    have h2 : φH₂ (D.π ⟨σ, hσ⟩) = D₂.π (φK₂ ⟨σ, hσ⟩) := h1
    rw [← hσ_eq, h2, hφK₂_eq]
    exact congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₂.f'_π) β₂
  have hiso₂0 : iso₂.hom ((ShortComplex.homologyMap Φ₂).hom x) = 0 := by
    have h1 : (CategoryStruct.comp iso.inv
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₂) iso₂.hom)) (iso.hom x) =
        φH₂ (iso.hom x) := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hnat₂) (iso.hom x)
    have h2 : iso₂.hom ((ShortComplex.homologyMap Φ₂).hom (iso.inv (iso.hom x))) =
        φH₂ (iso.hom x) := h1
    have hinv_x : iso.inv (iso.hom x) = x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) iso.hom_inv_id) x
    rw [hinv_x, hφH₂0] at h2
    exact h2
  have hinv := congrArg (fun z ↦ iso₂.inv z) hiso₂0
  simpa using hinv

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

/- ### Part 3: Inner-automorphism conjugation invariance on `H¹_cont(G_ℚ, E(ℚ̄))` -/

/-- If `ψ₁, ψ₂ : H →ₜ* G_ℚ` are conjugate by `g₀ : G_ℚ`, then vanishing of a class
`x ∈ H¹_cont(G_ℚ, E(ℚ̄))` under `ψ₁` implies vanishing under `ψ₂`. -/
private lemma continuousCohomology_map_eq_zero_of_conjugate
    (E : WeierstrassCurve.Affine ℚ) {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H]
    (ψ₁ ψ₂ : H →ₜ* Field.absoluteGaloisGroup ℚ)
    (g₀ : Field.absoluteGaloisGroup ℚ) (hconj : ∀ h : H, ψ₂ h = g₀ * ψ₁ h * g₀⁻¹)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : (ContinuousCohomology.map ψ₁ (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map ψ₂ (𝟙 _) 1).hom x = 0 := by
  let X : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := E.galoisRepresentation
  let Y₁ : TopRep ℤ H := res ψ₁.toMonoidHom X
  let Y₂ : TopRep ℤ H := res ψ₂.toMonoidHom X
  have h01 : (ComplexShape.up ℕ).prev 1 = 0 :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have h12 : (ComplexShape.up ℕ).next 1 = 2 :=
    ComplexShape.next_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let eX := (homogeneousCochains X).homologyIsoSc' 0 1 2 h01 h12
  let eY₁ := (homogeneousCochains Y₁).homologyIsoSc' 0 1 2 h01 h12
  let eY₂ := (homogeneousCochains Y₂).homologyIsoSc' 0 1 2 h01 h12
  let Φ₁ : (homogeneousCochains X).sc' 0 1 2 ⟶ (homogeneousCochains Y₁).sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (cochainsMap ψ₁ (𝟙 Y₁))
  let Φ₂ : (homogeneousCochains X).sc' 0 1 2 ⟶ (homogeneousCochains Y₂).sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (cochainsMap ψ₂ (𝟙 Y₂))
  have hsc₁ : CategoryStruct.comp ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom Φ₁ =
      CategoryStruct.comp
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₁ (𝟙 Y₁)))
        ((homogeneousCochains Y₁).isoSc' 0 1 2 h01 h12).hom :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2 h01 h12).hom.naturality
      (cochainsMap ψ₁ (𝟙 Y₁))).symm
  have hsc₂ : CategoryStruct.comp ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom Φ₂ =
      CategoryStruct.comp
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₂ (𝟙 Y₂)))
        ((homogeneousCochains Y₂).isoSc' 0 1 2 h01 h12).hom :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2 h01 h12).hom.naturality
      (cochainsMap ψ₂ (𝟙 Y₂))).symm
  have hhom₁ : CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₁) =
      CategoryStruct.comp (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1) eY₁.hom := by
    change CategoryStruct.comp
      (ShortComplex.homologyMap ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom)
      (ShortComplex.homologyMap Φ₁) =
      CategoryStruct.comp
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₁ (𝟙 Y₁))))
      (ShortComplex.homologyMap ((homogeneousCochains Y₁).isoSc' 0 1 2 h01 h12).hom)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc₁]
  have hhom₂ : CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₂) =
      CategoryStruct.comp (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1) eY₂.hom := by
    change CategoryStruct.comp
      (ShortComplex.homologyMap ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom)
      (ShortComplex.homologyMap Φ₂) =
      CategoryStruct.comp
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₂ (𝟙 Y₂))))
      (ShortComplex.homologyMap ((homogeneousCochains Y₂).isoSc' 0 1 2 h01 h12).hom)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc₂]
  let x' := eX.hom x
  have hx' : (ShortComplex.homologyMap Φ₁).hom x' = 0 := by
    have h1 : (CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₁)) x =
        (CategoryStruct.comp (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1) eY₁.hom) x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hhom₁) x
    have h2 : (ShortComplex.homologyMap Φ₁).hom (eX.hom x) =
        eY₁.hom ((ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1).hom x) := h1
    have hx_eq : (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1).hom x = 0 := hx
    rw [show x' = eX.hom x from rfl, h2, hx_eq, map_zero]
  obtain ⟨σ₀, hσ_cyc, β₁₀, hβ₁, hkill₂⟩ := homology_unpack_two Φ₁ Φ₂ x' hx'
  let σ : (homogeneousCochains X).X 1 := σ₀
  let β₁ : (homogeneousCochains Y₁).X 0 := β₁₀
  have hσ_cocycle : ∀ a b c : Field.absoluteGaloisGroup ℚ,
      σ.1 a b + σ.1 b c = σ.1 a c := by
    intro a b c
    have h0 : (((homogeneousCochains X).d 1 2).hom σ).1 a b c = 0 := by
      have hcyc' : ((homogeneousCochains X).d 1 2).hom σ = 0 := hσ_cyc
      rw [hcyc']; rfl
    rw [homogeneous_d1_apply] at h0
    have h1 : σ.1 b c = σ.1 a c - σ.1 a b := sub_eq_zero.mp h0
    rw [h1]; abel
  have hσ_equiv : ∀ g a b : Field.absoluteGaloisGroup ℚ,
      X.ρ g (σ.1 a b) = σ.1 (g * a) (g * b) := by
    intro g a b
    have hinv := σ.2 g
    have hpt := congrArg (fun f : C(_, C(_, X)) ↦ f (g * a) (g * b)) hinv
    simpa [ContRepresentation.coind₁_apply_apply] using hpt
  have hβ₁_equiv : ∀ h k : H, X.ρ (ψ₁ h) (β₁.1 (h⁻¹ * k)) = β₁.1 k := by
    intro h k
    have hinv := β₁.2 h
    have hpt := congrArg (fun f : C(H, Y₁) ↦ f k) hinv
    exact hpt
  -- Construct `β₂ : (homogeneousCochains Y₂).X 0` by `h ↦ X.ρ g₀ (β₁ h + X.ρ (ψ₁ h) (σ 1 g₀⁻¹))`.
  let m : X := σ.1 1 g₀⁻¹
  have hcont_orb : Continuous (fun h : H ↦ X.ρ (ψ₁ h) m) :=
    (continuous_galoisRepresentation_orbit E m).comp ψ₁.continuous
  let β₂_fun : C(H, Y₂) :=
    ⟨fun h ↦ X.ρ g₀ (β₁.1 h + X.ρ (ψ₁ h) m),
      (X.ρ g₀).continuous.comp (β₁.1.continuous.add hcont_orb)⟩
  have hβ₂_inv : β₂_fun ∈ ((resolution' Y₂).X 0).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro h
    ext k
    change X.ρ (ψ₂ h) (X.ρ g₀ (β₁.1 (h⁻¹ * k) + X.ρ (ψ₁ (h⁻¹ * k)) m)) =
      X.ρ g₀ (β₁.1 k + X.ρ (ψ₁ k) m)
    rw [hconj h]
    have hmul1 : ∀ z : X, X.ρ (g₀ * ψ₁ h * g₀⁻¹) (X.ρ g₀ z) = X.ρ g₀ (X.ρ (ψ₁ h) z) := fun z ↦ by
      have : g₀ * ψ₁ h * g₀⁻¹ * g₀ = g₀ * ψ₁ h := by group
      change (X.ρ (g₀ * ψ₁ h * g₀⁻¹) * X.ρ g₀) z = (X.ρ g₀ * X.ρ (ψ₁ h)) z
      rw [← map_mul, ← map_mul, this]
    rw [hmul1, map_add, hβ₁_equiv h k]
    congr 2
    change (X.ρ (ψ₁ h) * X.ρ (ψ₁ (h⁻¹ * k))) m = X.ρ (ψ₁ k) m
    rw [← map_mul, ← map_mul, mul_inv_cancel_left]
  let β₂ : (homogeneousCochains Y₂).X 0 := ⟨β₂_fun, hβ₂_inv⟩
  have hΦ₂_zero : (ShortComplex.homologyMap Φ₂).hom x' = 0 := by
    apply hkill₂
    refine ⟨β₂, ?_⟩
    apply Subtype.ext
    ext h₀ h₁
    change (((homogeneousCochains Y₂).d 0 1).hom β₂).1 h₀ h₁ =
      (((cochainsMap ψ₂ (𝟙 Y₂)).f 1).hom σ).1 h₀ h₁
    rw [homogeneous_d0_apply, cochainsMap_1_apply]
    change X.ρ g₀ (β₁.1 h₁ + X.ρ (ψ₁ h₁) m) - X.ρ g₀ (β₁.1 h₀ + X.ρ (ψ₁ h₀) m) =
      σ.1 (ψ₂ h₀) (ψ₂ h₁)
    rw [hconj h₀, hconj h₁]
    have hβ₁_pt : β₁.1 h₁ - β₁.1 h₀ = σ.1 (ψ₁ h₀) (ψ₁ h₁) := by
      have h1 := congrArg (fun z : (homogeneousCochains Y₁).X 1 ↦ z.1 h₀ h₁) hβ₁
      change (((homogeneousCochains Y₁).d 0 1).hom β₁).1 h₀ h₁ =
        (((cochainsMap ψ₁ (𝟙 Y₁)).f 1).hom σ).1 h₀ h₁ at h1
      rw [homogeneous_d0_apply, cochainsMap_1_apply] at h1
      exact h1
    have h1 : X.ρ (ψ₁ h₁) m = σ.1 (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹) := by
      rw [hσ_equiv, mul_one]
    have h0 : X.ρ (ψ₁ h₀) m = σ.1 (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) := by
      rw [hσ_equiv, mul_one]
    have hcoc : σ.1 (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹) =
        (β₁.1 h₁ - β₁.1 h₀) + X.ρ (ψ₁ h₁) m - X.ρ (ψ₁ h₀) m := by
      rw [hβ₁_pt, h1, h0]
      have c1 := hσ_cocycle (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹)
      have c2 := hσ_cocycle (ψ₁ h₀) (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹)
      have c3 : σ.1 (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) + σ.1 (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹) =
          σ.1 (ψ₁ h₀) (ψ₁ h₁) + σ.1 (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹) := c1.trans c2.symm
      rw [eq_sub_iff_add_eq, add_comm]
      exact c3
    have hlhs : X.ρ g₀ (β₁.1 h₁ + X.ρ (ψ₁ h₁) m) - X.ρ g₀ (β₁.1 h₀ + X.ρ (ψ₁ h₀) m) =
        X.ρ g₀ ((β₁.1 h₁ - β₁.1 h₀) + X.ρ (ψ₁ h₁) m - X.ρ (ψ₁ h₀) m) := by
      rw [← map_sub]; congr 1; abel
    rw [hlhs, ← hcoc, hσ_equiv, mul_assoc, mul_assoc]
  have heY₂0 : eY₂.hom ((ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x) = 0 := by
    have h1 : (CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₂)) x =
        (CategoryStruct.comp (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1) eY₂.hom) x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hhom₂) x
    have h2 : (ShortComplex.homologyMap Φ₂).hom x' =
        eY₂.hom ((ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x) := h1
    rw [← h2, hΦ₂_zero]
  have hinv := congrArg (fun z ↦ eY₂.inv z) heY₂0
  have hres : (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x = 0 := by
    simpa using hinv
  exact hres

/- ### Part 4: Constructing the bijective intertwining map `F` -/

/-- The canonical bijective intertwining map
`F : res φ E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`. -/
private lemma exists_bijective_galoisRep_map (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ F : res φ.toMonoidHom E.galoisRepresentation ⟶
        (E.baseChange K).toAffine.galoisRepresentation,
      Function.Bijective F.hom := by
  classical
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨g, -, hg⟩ := exists_embedding_absoluteGaloisGroup_map (algebraMap ℚ K)
  let gA : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := g
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim (g.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            (algebraMap ℚ (AlgebraicClosure K))) q }
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hg_surj : Function.Surjective gA := fun y ↦
    mem_range_of_isIntegral gA (Algebra.IsIntegral.isIntegral y)
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective gA ⟨gA.toRingHom.injective, hg_surj⟩
  have he_intertwine : ∀ (σ : Field.absoluteGaloisGroup K) (a : AlgebraicClosure ℚ),
      e ((φ σ).toAlgHom a) = σ.toAlgHom (e a) := fun σ a ↦ hg σ a
  have hcurve : E.baseChange (AlgebraicClosure K) =
      (E.baseChange K).toAffine.baseChange (AlgebraicClosure K) := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]
  let mapFwd : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      (E.baseChange (AlgebraicClosure K)).Point :=
    Affine.Point.map (W' := E) e.toAlgHom
  let mapBwd : (E.baseChange (AlgebraicClosure K)).Point →+
      (E.baseChange (AlgebraicClosure ℚ)).Point :=
    Affine.Point.map (W' := E) e.symm.toAlgHom
  have hfb : ∀ P, mapFwd (mapBwd P) = P := fun P ↦ by
    dsimp only [mapFwd, mapBwd]
    rw [Affine.Point.map_map]
    have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, Affine.Point.map_id']
  have hbf : ∀ P, mapBwd (mapFwd P) = P := fun P ↦ by
    dsimp only [mapFwd, mapBwd]
    rw [Affine.Point.map_map]
    have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, Affine.Point.map_id']
  let eqCast : (E.baseChange (AlgebraicClosure K)).Point ≃+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toEquiv := Equiv.cast (congrArg Affine.Point hcurve)
      map_add' := by cases hcurve; intro _ _; rfl }
  let F_add : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    eqCast.toAddMonoidHom.comp mapFwd
  have hF_bij : Function.Bijective F_add :=
    eqCast.bijective.comp (Function.bijective_iff_has_inverse.mpr ⟨mapBwd, hbf, hfb⟩)
  have hF_intertwine : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      F_add (E.galoisRepresentation.ρ (φ σ) P) =
        (E.baseChange K).toAffine.galoisRepresentation.ρ σ (F_add P) := by
    intro σ P
    cases hcurve
    dsimp only [F_add, eqCast, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.comp_apply,
      AddEquiv.coe_mk, Equiv.cast_refl, Equiv.refl_apply, mapFwd]
    change Affine.Point.map (W' := E) e.toAlgHom
        (Affine.Point.map (W' := E) (φ σ).toAlgHom P) =
      Affine.Point.map (W' := E.baseChange K) σ.toAlgHom
        (Affine.Point.map (W' := E) e.toAlgHom P)
    cases P with
    | zero => rfl
    | some x y hxy =>
      change Affine.Point.some (e ((φ σ).toAlgHom x)) (e ((φ σ).toAlgHom y)) _ =
        Affine.Point.some (σ.toAlgHom (e x)) (σ.toAlgHom (e y)) _
      exact (Affine.Point.some.injEq ..).mpr ⟨he_intertwine σ x, he_intertwine σ y⟩
  have : DiscreteTopology (res φ.toMonoidHom E.galoisRepresentation) := ⟨rfl⟩
  let F_clm : res φ.toMonoidHom E.galoisRepresentation →L[ℤ]
      (E.baseChange K).toAffine.galoisRepresentation :=
    { toLinearMap := F_add.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let F_int : (res φ.toMonoidHom E.galoisRepresentation).ρ →ⁱL
      (E.baseChange K).toAffine.galoisRepresentation.ρ :=
    { toContinuousLinearMap := F_clm
      isIntertwining' := fun σ ↦ by
        ext P
        exact hF_intertwine σ P }
  let F_hom : res φ.toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
      (X := res φ.toMonoidHom E.galoisRepresentation)
      (Y := (E.baseChange K).toAffine.galoisRepresentation) F_int
  exact ⟨F_hom, hF_bij⟩

/- ### Part 5: Completion embeddings at infinite and finite places & Main Theorem (`H1`) -/

/-- Main theorem proving `H1`: functoriality of restriction on `tateShafarevich`. -/
private lemma sha_functoriality :
    ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
      let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
      ∃ F : TopRep.res φ.toMonoidHom E.galoisRepresentation ⟶
          (E.baseChange K).toAffine.galoisRepresentation,
        Function.Bijective F.hom ∧
        ∀ x : E.tateShafarevich,
          (ContinuousCohomology.map φ F 1).hom x.val ∈ (E.baseChange K).toAffine.tateShafarevich := by
  intro K _ _ E
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨F, hF_bij⟩ := exists_bijective_galoisRep_map K E
  refine ⟨F, hF_bij, fun x ↦ ?_⟩
  -- Helper: if `map (φ.comp ψ_w) (𝟙 _) 1 x = 0`, then `map ψ_w (𝟙 _) 1 (map φ F 1 x) = 0`.
  have hstep : ∀ {L : Type} [Field L] (ψ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K),
      (ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1).hom x.val = 0 →
      (ContinuousCohomology.map ψ (𝟙 _) 1).hom ((ContinuousCohomology.map φ F 1).hom x.val) = 0 := by
    intro L _ ψ h0
    have hcomp1 : CategoryStruct.comp (ContinuousCohomology.map φ F 1)
        (ContinuousCohomology.map ψ (𝟙 _) 1) =
        ContinuousCohomology.map (φ.comp ψ) ((resFunctor ψ.toMonoidHom).map F) 1 := by
      have h := ContinuousCohomology.map_comp φ ψ F (𝟙 _) 1
      refine Eq.trans h.symm ?_
      congr 1
    have hcomp2 : CategoryStruct.comp (ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) ((resFunctor ψ.toMonoidHom).map F) 1) =
        ContinuousCohomology.map (φ.comp ψ) ((resFunctor ψ.toMonoidHom).map F) 1 := by
      have h := ContinuousCohomology.map_comp (φ.comp ψ) (ContinuousMonoidHom.id _)
        (𝟙 (res (φ.comp ψ).toMonoidHom E.galoisRepresentation))
        ((resFunctor ψ.toMonoidHom).map F) 1
      refine Eq.trans h.symm ?_
      congr 1
    have heq := hcomp1.trans hcomp2.symm
    have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) heq) x.val
    have happ' : (ContinuousCohomology.map ψ (𝟙 _) 1).hom ((ContinuousCohomology.map φ F 1).hom x.val) =
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) ((resFunctor ψ.toMonoidHom).map F) 1).hom
          ((ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1).hom x.val) := happ
    rw [happ', h0]
    exact map_zero _
  -- Helper: given a place completion `L_v` of `ℚ` where `x` vanishes and a ring hom `j : L_v →+* L_w`,
  -- `x` vanishes under `φ.comp (map (algebraMap K L_w))`.
  have hplace : ∀ {L_v L_w : Type} [Field L_v] [Field L_w] [Algebra ℚ L_v] [Algebra K L_w]
      [Algebra ℚ L_w] (j : L_v →+* L_w),
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)) (𝟙 _) 1).hom
        x.val = 0 →
      (ContinuousCohomology.map (φ.comp (Field.absoluteGaloisGroup.map (algebraMap K L_w)))
        (𝟙 _) 1).hom x.val = 0 := by
    intro L_v L_w _ _ _ _ _ j hv0
    let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)
    let θ := Field.absoluteGaloisGroup.map j
    let ψ_w := Field.absoluteGaloisGroup.map (algebraMap K L_w)
    obtain ⟨g₀, hconj⟩ := absoluteGaloisGroup_map_comp_conjugate
      (algebraMap ℚ K) (algebraMap K L_w) (algebraMap ℚ L_v) j
    have hcomp_v : (ContinuousCohomology.map (φ_v.comp θ) (𝟙 _) 1).hom x.val = 0 := by
      have h := ContinuousCohomology.map_comp φ_v θ
        (𝟙 (res φ_v.toMonoidHom E.galoisRepresentation))
        (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1
      have h' : CategoryStruct.comp
          (ContinuousCohomology.map φ_v (𝟙 (res φ_v.toMonoidHom E.galoisRepresentation)) 1)
          (ContinuousCohomology.map θ (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1) =
          ContinuousCohomology.map (φ_v.comp θ)
            (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1 := by
        refine Eq.trans h.symm ?_
        congr 1
      have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) h') x.val
      have happ' : (ContinuousCohomology.map θ (𝟙 _) 1).hom
          ((ContinuousCohomology.map φ_v (𝟙 _) 1).hom x.val) =
          (ContinuousCohomology.map (φ_v.comp θ) (𝟙 _) 1).hom x.val := happ
      rw [← happ', hv0]
      exact map_zero _
    exact continuousCohomology_map_eq_zero_of_conjugate E (φ_v.comp θ) (φ.comp ψ_w) g₀
      (fun σ ↦ hconj σ) x.val hcomp_v
  -- Split `tateShafarevich` into infinite places and finite places.
  have hx_inf : x.val ∈ ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace ℚ ↦ v.Completion) E.galoisRepresentation 1 := x.property.1
  have hx_fin : x.val ∈ ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.adicCompletion ℚ) E.galoisRepresentation 1 := x.property.2
  rw [ContinuousCohomology.mem_tateShafarevich] at hx_inf hx_fin
  exact AddSubgroup.mem_inf.mpr ⟨
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ by
      apply hstep
      let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
      have : w.LiesOver v := ⟨rfl⟩
      let j : v.Completion →+* w.Completion :=
        (InfinitePlace.Completion.equiv w).symm.toRingHom.comp
          ((UniformSpace.Completion.mapRingHom (algebraMap (WithAbs v.1) (WithAbs w.1))
            (InfinitePlace.LiesOver.isometry_algebraMap w v).continuous).comp
          (InfinitePlace.Completion.equiv v).toRingHom)
      exact hplace j (hx_inf v),
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ by
      apply hstep
      let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
      have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.mk rfl
      let j : v.adicCompletion ℚ →+* w.adicCompletion K :=
        (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
          ((UniformSpace.Completion.mapRingHom
            (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K)))
            (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K v w).continuous).comp
          (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
      exact hplace j (hx_fin v)⟩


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

/-- Unpacking a homology class `x : S₁.homology` killed by `ShortComplex.homologyMap Φ`:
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


private lemma corestriction_restriction :
    ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
      let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
      ∀ (F : TopRep.res φ.toMonoidHom E.galoisRepresentation ⟶
        (E.baseChange K).toAffine.galoisRepresentation),
      Function.Bijective F.hom →
      ∀ x : continuousCohomology 1 E.galoisRepresentation,
        (ContinuousCohomology.map φ F 1).hom x = 0 →
        Module.finrank ℚ K • x = 0 := by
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


/-- Main theorem proving `H2`: restriction on `tateShafarevich` for a quadratic extension
has kernel killed by `2`. -/
theorem quad_res_cor :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1.H2 := by
  intro E _ K _ _ hK
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨F, hF_bij, hF_mem⟩ := sha_functoriality K E
  let res : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich :=
    ((ContinuousCohomology.map φ F 1).hom.toAddMonoidHom.comp
      E.tateShafarevich.subtype).codRestrict _ (fun x ↦ hF_mem x)
  refine ⟨res, fun x hx ↦ ?_⟩
  have hx0 : (ContinuousCohomology.map φ F 1).hom x.val = 0 := congrArg Subtype.val hx
  have hkill : Module.finrank ℚ K • x.val = 0 :=
    corestriction_restriction K E F hF_bij x.val hx0
  rw [hK] at hkill
  exact Subtype.ext hkill

end QuadResCor

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H3.R1.H2`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1.H2 :=
  QuadResCor.quad_res_cor
