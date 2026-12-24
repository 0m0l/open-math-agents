import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_297115

/-- The base scheme `Spec k` associated with a field `k`. -/
noncomputable abbrev baseSpec (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- An affine `k`-scheme `Spec R` viewed as an object of `Over (Spec k)`. -/
noncomputable def specOver (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (baseSpec k) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The morphism `Spec B ⟶ Spec A` over `Spec k` induced by a `k`-algebra map `A →ₐ[k] B`. -/
noncomputable def specOverMap (k : Type u) [Field k] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom))
    ((Spec.map_comp (CommRingCat.ofHom (algebraMap k A))
      (CommRingCat.ofHom φ.toRingHom)).symm.trans
      (congr_arg Spec.map (CommRingCat.hom_ext φ.comp_algebraMap)))

/-- An algebraic space over a field `k` (Stacks Project Tag 025Y): an fppf sheaf
`F : (Over (Spec k))ᵒᵖ ⥤ Type u` whose diagonal `F ⟶ F ⨯ F` is representable by schemes
and which admits a schematic, étale, surjective morphism `h_U ⟶ F` from a `k`-scheme `U`. -/
structure AlgebraicSpace (k : Type u) [Field k] where
  presheaf : (Over (baseSpec k))ᵒᵖ ⥤ Type u
  isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over (baseSpec k)) presheaf
  diag_representable :
    ∀ (T : Over (baseSpec k)) (x y : yoneda.obj T ⟶ presheaf),
      ∃ (W : Over (baseSpec k)) (p : W ⟶ T),
        IsPullback (yoneda.map p) (yoneda.map p ≫ x)
          (prod.lift x y) (diag presheaf)
  exists_etale_atlas :
    ∃ (U : Over (baseSpec k)) (p : yoneda.obj U ⟶ presheaf),
      ∀ (T : Over (baseSpec k)) (x : yoneda.obj T ⟶ presheaf),
        ∃ (V : Over (baseSpec k)) (f : V ⟶ T) (g : V ⟶ U),
          Etale f.left ∧ Surjective f.left ∧
            IsPullback (yoneda.map f) (yoneda.map g) x p

/-- Two field-valued morphisms `Spec L₁ → X` and `Spec L₂ → X` over `k` define the same
point of `|X|` (Stacks Project Tag 03I8) if they agree after passing to a common field
extension `Ω` over `k`. -/
def SamePoint {k : Type u} [Field k] (X : AlgebraicSpace k)
    {L₁ L₂ : Type u} [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (x₁ : yoneda.obj (specOver k L₁) ⟶ X.presheaf)
    (x₂ : yoneda.obj (specOver k L₂) ⟶ X.presheaf) : Prop :=
  ∃ (Ω : Type u) (hΩ : Field Ω) (halg : @Algebra k Ω _ hΩ.toSemiring)
    (i₁ : @AlgHom k L₁ Ω _ _ hΩ.toSemiring _ halg)
    (i₂ : @AlgHom k L₂ Ω _ _ hΩ.toSemiring _ halg),
    yoneda.map (@specOverMap k _ L₁ Ω _ hΩ.toCommRing _ halg i₁) ≫ x₁ =
      yoneda.map (@specOverMap k _ L₂ Ω _ hΩ.toCommRing _ halg i₂) ≫ x₂

/-- The canonical `k`-algebra map from a local `k`-algebra `R` to its residue field. -/
noncomputable def residueAlgHom (k : Type u) [Field k] (R : Type u)
    [CommRing R] [Algebra k R] [IsLocalRing R] :
    R →ₐ[k] IsLocalRing.ResidueField R :=
  { toRingHom := IsLocalRing.residue R
    commutes' := fun _ => rfl }

/-- For local subrings `A ≤ B` of `K`, `Dominates` asserts `𝔪_B ∩ A = 𝔪_A`. -/
def Dominates {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A B : Subalgebra k K} [IsLocalRing A] [IsLocalRing B] (h : A ≤ B) : Prop :=
  ∀ a : A,
    Subalgebra.inclusion h a ∈ IsLocalRing.maximalIdeal B ↔
      a ∈ IsLocalRing.maximalIdeal A

/-- Let `k` be a field, `K` a finitely generated field extension of `k`, `A ⊆ K` a normal
local subring containing `k` with maximal ideal `𝔪`, and `{A_s}` a nonempty family of normal
local subrings `A ⊆ A_s ⊆ K` with `𝔪_s ∩ A = 𝔪` and `⋂_s A_s = A`. For every algebraic space
`X` over `k` and every morphism `Spec K → X` admitting extensions `Spec A_s → X` whose closed
points `𝔪_s` all map to a single point `x` of `X`, does `Spec K → X` extend to `Spec A → X`? -/
theorem main :
    ∀ (k K : Type u) [Field k] [Field K] [Algebra k K],
      IntermediateField.FG (⊤ : IntermediateField k K) →
      ∀ (A : Subalgebra k K) [IsLocalRing A],
        IsIntegrallyClosed A →
        ∀ (ι : Type u) [Nonempty ι] (As : ι → Subalgebra k K)
          (hloc : ∀ s, IsLocalRing (As s)),
          (∀ s, IsIntegrallyClosed (As s)) →
          ∀ (hle : ∀ s, A ≤ As s),
            (∀ s, letI := hloc s; Dominates (hle s)) →
            (⨅ s, As s) = A →
            ∀ (X : AlgebraicSpace k)
              (f : yoneda.obj (specOver k K) ⟶ X.presheaf)
              (fs : ∀ s, yoneda.obj (specOver k (As s)) ⟶ X.presheaf),
              (∀ s, yoneda.map (specOverMap k (As s).val) ≫ fs s = f) →
              (∃ (L : Type u) (hL : Field L) (haL : @Algebra k L _ hL.toSemiring)
                (x : yoneda.obj (@specOver k _ L hL.toCommRing haL) ⟶ X.presheaf),
                ∀ s,
                  letI := hloc s
                  @SamePoint k _ X L (IsLocalRing.ResidueField (As s))
                    hL inferInstance haL inferInstance x
                    (yoneda.map (specOverMap k (residueAlgHom k (As s))) ≫ fs s)) →
              ∃ g : yoneda.obj (specOver k A) ⟶ X.presheaf,
                yoneda.map (specOverMap k A.val) ≫ g = f := by
  sorry

end OMA.S_mo_297115
