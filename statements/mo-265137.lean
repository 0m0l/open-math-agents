import Mathlib

/-!
# Do the "Nielsen" IA-automorphisms of a profinite free group $\widehat{F}$ of rank 2 form a normal subgroup of $\mathrm{Aut}(\widehat{F})$?

Source: https://mathoverflow.net/questions/265137
Credit: @nlhoahiep

Question, as the source states it: "Let $F$ be the discrete free group of rank 2, and let
$\widehat{F}$ be its profinite completion, equipped with an embedding $i : F \hookrightarrow
\widehat{F}$. By a result of Asada, this embedding induces a continuous injection
$\widehat{\mathrm{Aut}(F)} \hookrightarrow \mathrm{Aut}(\widehat{F})$, whose image is definitely
not a normal subgroup. (One might call elements of the image "Nielsen" automorphisms of
$\widehat{F}$.) Define
$\mathrm{IAut}(\widehat{F}) := \ker(\mathrm{Aut}(\widehat{F}) \to \mathrm{Aut}(\widehat{\mathbb{Z}}^2))$.
Is $\mathrm{IAut}(\widehat{F}) \cap \widehat{\mathrm{Aut}(F)}$ normal inside
$\mathrm{Aut}(\widehat{F})$?"

Conventions:
* The discrete free group of rank 2 is `F2 := FreeGroup (Fin 2)` (in `Type 0`), and its profinite
  completion is Mathlib's `F2Hat := ProfiniteGrp.profiniteCompletion.obj (GrpCat.of F2)`
  (definitionally `ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F2)`).
* $\mathrm{Aut}(\widehat{F})$ is encoded as `AutF2Hat := continuousAut F2Hat`, the subgroup of
  `MulAut F2Hat` consisting of bicontinuous automorphisms (i.e., automorphisms in `ProfiniteGrp`;
  for compact Hausdorff `F2Hat`, continuity of a bijective homomorphism implies continuity of its
  inverse, and by Nikolov–Segal every abstract automorphism of `F2Hat` is continuous).
* The canonical extension `extend : MulAut F2 →* AutF2Hat` is induced by functoriality of
  `ProfiniteGrp.profiniteCompletion`.
* The image of $\widehat{\mathrm{Aut}(F)} \hookrightarrow \mathrm{Aut}(\widehat{F})$ is encoded as
  `nielsenSubgroup`, the closure of the range of `extend` in the congruence topology on `AutF2Hat`
  (elements `ψ` that agree with some `extend α` modulo every `OpenNormalSubgroup` of `F2Hat`).
  Because $\widehat{\mathrm{Aut}(F)}$ is compact, $\mathrm{Aut}(\widehat{F})$ is Hausdorff in the
  congruence topology, and $\mathrm{Aut}(F)$ is dense in $\widehat{\mathrm{Aut}(F)}$, this closure
  unconditionally equals the image of the canonical continuous homomorphism
  $\widehat{\mathrm{Aut}(F)} \to \mathrm{Aut}(\widehat{F})$.
* $\mathrm{IAut}(\widehat{F}) := \ker(\mathrm{Aut}(\widehat{F}) \to \mathrm{Aut}(\widehat{\mathbb{Z}}^2))$
  is encoded as `IAut`, the subgroup of continuous automorphisms `ψ` satisfying
  `ψ.1 x * x⁻¹ ∈ (commutator F2Hat).topologicalClosure` for all `x : F2Hat`, since the profinite
  abelianization $\widehat{F} / \overline{[\widehat{F}, \widehat{F}]}$ is canonically isomorphic
  to $\widehat{\mathbb{Z}}^2$ and every continuous automorphism of $\widehat{F}$ preserves
  $\overline{[\widehat{F}, \widehat{F}]}$.

`main` states the positive answer.
-/

namespace OMA.S_mo_265137

open CategoryTheory

/-- The discrete free group of rank 2. -/
abbrev F2 : Type := FreeGroup (Fin 2)

/-- The profinite completion of `F2`. -/
noncomputable abbrev F2Hat : ProfiniteGrp.{0} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of F2)

/-- The subgroup of bicontinuous automorphisms of a topological group `G`. -/
def continuousAut (G : Type*) [Group G] [TopologicalSpace G] : Subgroup (MulAut G) where
  carrier := {φ | Continuous φ ∧ Continuous φ.symm}
  one_mem' := ⟨continuous_id, continuous_id⟩
  mul_mem' hφ hψ := ⟨hφ.1.comp hψ.1, hψ.2.comp hφ.2⟩
  inv_mem' hφ := ⟨hφ.2, hφ.1⟩

/-- The group of continuous automorphisms of `F2Hat`. -/
abbrev AutF2Hat : Type := continuousAut F2Hat

/-- The canonical extension homomorphism `Aut(F₂) →* Aut(F̂₂)` induced by functoriality of
profinite completion. -/
noncomputable def extend : MulAut F2 →* AutF2Hat where
  toFun φ :=
    let f : F2Hat ⟶ F2Hat :=
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.toMonoidHom)
    let g : F2Hat ⟶ F2Hat :=
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.symm.toMonoidHom)
    have hfg : f ≫ g = 𝟙 F2Hat := by
      change ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.toMonoidHom) ≫
          ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.symm.toMonoidHom) = 𝟙 F2Hat
      rw [← CategoryTheory.Functor.map_comp, ← GrpCat.ofHom_comp]
      have h : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id F2 :=
        MonoidHom.ext fun x => φ.symm_apply_apply x
      rw [h, GrpCat.ofHom_id, CategoryTheory.Functor.map_id]
    have hgf : g ≫ f = 𝟙 F2Hat := by
      change ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.symm.toMonoidHom) ≫
          ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.toMonoidHom) = 𝟙 F2Hat
      rw [← CategoryTheory.Functor.map_comp, ← GrpCat.ofHom_comp]
      have h : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id F2 :=
        MonoidHom.ext fun x => φ.apply_symm_apply x
      rw [h, GrpCat.ofHom_id, CategoryTheory.Functor.map_id]
    ⟨{ toFun := f
       invFun := g
       left_inv := fun x => by
         have := congrArg (fun k : F2Hat ⟶ F2Hat => k x) hfg
         simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
       right_inv := fun x => by
         have := congrArg (fun k : F2Hat ⟶ F2Hat => k x) hgf
         simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
       map_mul' := map_mul f.hom },
     ⟨f.hom.continuous_toFun, g.hom.continuous_toFun⟩⟩
  map_one' := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have hmap :
        (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (1 : MulAut F2).toMonoidHom) :
          F2Hat ⟶ F2Hat) = 𝟙 F2Hat := by
      have h : (1 : MulAut F2).toMonoidHom = MonoidHom.id F2 := MonoidHom.ext fun _ => rfl
      rw [h, GrpCat.ofHom_id, CategoryTheory.Functor.map_id]
    exact congrArg (fun k : F2Hat ⟶ F2Hat => k x) hmap
  map_mul' φ ψ := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have hmap :
        (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (φ * ψ).toMonoidHom) :
          F2Hat ⟶ F2Hat) =
        (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ψ.toMonoidHom) : F2Hat ⟶ F2Hat) ≫
        (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ.toMonoidHom) : F2Hat ⟶ F2Hat) := by
      have h : (φ * ψ).toMonoidHom = φ.toMonoidHom.comp ψ.toMonoidHom := MonoidHom.ext fun _ => rfl
      rw [h, GrpCat.ofHom_comp, CategoryTheory.Functor.map_comp]
    exact (congrArg (fun k : F2Hat ⟶ F2Hat => k x) hmap).trans (ProfiniteGrp.comp_apply _ _ x)

/-- The "Nielsen" subgroup of `AutF2Hat`, i.e., the congruence closure of `extend (Aut(F₂))`,
which equals the image of the canonical continuous map `widehat{Aut(F₂)} → Aut(F̂₂)`. -/
def nielsenSubgroup : Subgroup AutF2Hat where
  carrier := {ψ | ∀ U : OpenNormalSubgroup F2Hat,
    ∃ α : MulAut F2, ∀ x : F2Hat, ψ.1 x * ((extend α).1 x)⁻¹ ∈ U}
  one_mem' U := ⟨1, fun x => by
    change x * ((extend 1).1 x)⁻¹ ∈ U
    rw [map_one]
    change x * x⁻¹ ∈ U
    rw [mul_inv_cancel]
    exact one_mem U⟩
  mul_mem' {ψ₁ ψ₂} hψ₁ hψ₂ U := by
    let V : OpenNormalSubgroup F2Hat :=
      { toOpenSubgroup := U.toOpenSubgroup.comap ψ₁.1.toMonoidHom ψ₁.2.1
        isNormal' := ⟨fun n hn g => by
          change ψ₁.1 (g * n * g⁻¹) ∈ U
          rw [map_mul, map_mul, map_inv]
          exact U.isNormal'.conj_mem (ψ₁.1 n) hn (ψ₁.1 g)⟩ }
    obtain ⟨α₂, hα₂⟩ := hψ₂ V
    obtain ⟨α₁, hα₁⟩ := hψ₁ U
    refine ⟨α₁ * α₂, fun x => ?_⟩
    have h1 : ψ₁.1 (ψ₂.1 x) * (ψ₁.1 ((extend α₂).1 x))⁻¹ ∈ U := by
      have hx : ψ₁.1 (ψ₂.1 x * ((extend α₂).1 x)⁻¹) ∈ U := hα₂ x
      simpa [map_mul, map_inv] using hx
    have h2 : ψ₁.1 ((extend α₂).1 x) * ((extend α₁).1 ((extend α₂).1 x))⁻¹ ∈ U :=
      hα₁ ((extend α₂).1 x)
    have h12 := mul_mem h1 h2
    have hmul : (extend (α₁ * α₂)).1 x = (extend α₁).1 ((extend α₂).1 x) := by
      rw [map_mul]; rfl
    rw [hmul]
    change ψ₁.1 (ψ₂.1 x) * ((extend α₁).1 ((extend α₂).1 x))⁻¹ ∈ U
    simpa [mul_assoc] using h12
  inv_mem' {ψ} hψ U := by
    let V : OpenNormalSubgroup F2Hat :=
      { toOpenSubgroup := U.toOpenSubgroup.comap ψ.1.symm.toMonoidHom ψ.2.2
        isNormal' := ⟨fun n hn g => by
          change ψ.1.symm (g * n * g⁻¹) ∈ U
          rw [map_mul, map_mul, map_inv]
          exact U.isNormal'.conj_mem (ψ.1.symm n) hn (ψ.1.symm g)⟩ }
    obtain ⟨β, hβ⟩ := hψ V
    refine ⟨β⁻¹, fun x => ?_⟩
    have h1 : ψ.1.symm (ψ.1 ((extend β⁻¹).1 x) * ((extend β).1 ((extend β⁻¹).1 x))⁻¹) ∈ U :=
      hβ ((extend β⁻¹).1 x)
    have hβx : (extend β).1 ((extend β⁻¹).1 x) = x := by
      change ((extend β * extend β⁻¹).1 x) = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hβx, map_mul, map_inv, ψ.1.symm_apply_apply] at h1
    have h2 := inv_mem h1
    change ψ.1.symm x * ((extend β⁻¹).1 x)⁻¹ ∈ U
    simpa [mul_inv_rev] using h2

/-- The IA-automorphisms of `F2Hat`: continuous automorphisms acting trivially on the profinite
abelianization `F̂₂ / closure [F̂₂, F̂₂] ≅ ℤ̂²`. -/
def IAut : Subgroup AutF2Hat where
  carrier := {ψ | ∀ x : F2Hat, ψ.1 x * x⁻¹ ∈ (commutator F2Hat).topologicalClosure}
  one_mem' x := by
    change x * x⁻¹ ∈ (commutator F2Hat).topologicalClosure
    rw [mul_inv_cancel]
    exact one_mem _
  mul_mem' {ψ₁ ψ₂} hψ₁ hψ₂ x := by
    have h := mul_mem (hψ₁ (ψ₂.1 x)) (hψ₂ x)
    change ψ₁.1 (ψ₂.1 x) * x⁻¹ ∈ (commutator F2Hat).topologicalClosure
    simpa [mul_assoc] using h
  inv_mem' {ψ} hψ x := by
    have h := inv_mem (hψ (ψ.1.symm x))
    change ψ.1.symm x * x⁻¹ ∈ (commutator F2Hat).topologicalClosure
    simpa [mul_inv_rev] using h

theorem main : (IAut ⊓ nielsenSubgroup).Normal := by
  sorry

end OMA.S_mo_265137
