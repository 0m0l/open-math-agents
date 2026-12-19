import OMAStatements.S_mo_401766

/- Crux. For every finite field F of odd cardinality q, every finite field E
   equipped with an F-algebra structure of finrank 2, and every multiplicative
   character σ : E → ℂ satisfying σ ^ q ≠ σ, for every nontrivial additive
   character ψ : F → ℂˣ, put G = GL₂ F, let ZU be the subgroup of matrices
   a • !![1,b;0,1] for a : Fˣ and b : F, and let T be Eˣ acting on E by
   multiplication in any F-basis. Then for every g : G,
   cuspidalCharacter σ g =
      (Ind_ZU^G ((a,b) ↦ σ (algebraMap F E a) * ψ b)).character g
        - (Ind_T^G σ).character g,
   and ∑ g : G, cuspidalCharacter σ g * cuspidalCharacter σ g⁻¹ = Nat.card G.
   Thus the cuspidal row is a virtual character of norm one.
-/

open OMA.S_mo_401766 CategoryTheory CategoryTheory.Limits Polynomial
open scoped MonoidalCategory Classical Matrix

noncomputable section
namespace OMA.Mo401766

universe u v

section Induction
variable {G H : Type*} [Group G] [Group H]

private def leftTranslate (g : G) : Module.End ℂ (G → ℂ) where
  toFun f x := f (g⁻¹ * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rightTwist (ι : H →* G) (θ : H →* ℂˣ) :
    Representation ℂ H (G → ℂ) where
  toFun h :=
    { toFun := fun f x => (θ h : ℂ) * f (x * ι h)
      map_add' := fun f g => funext fun x => mul_add _ _ _
      map_smul' := fun c f => funext fun x => mul_left_comm _ _ _ }
  map_one' := by ext f x; change (θ 1 : ℂ) * f (x * ι 1) = f x; simp
  map_mul' a b := by
    ext f x
    change (θ (a * b) : ℂ) * f (x * ι (a * b)) =
      (θ a : ℂ) * ((θ b : ℂ) * f (x * ι a * ι b))
    rw [map_mul θ, map_mul ι, Units.val_mul, mul_assoc, mul_assoc x]

private def inducedLine (ι : H →* G) (θ : H →* ℂˣ) :
    Representation ℂ G (rightTwist ι θ).invariants where
  toFun g := (leftTranslate g).restrict (by
    intro f hf h
    ext x
    change (θ h : ℂ) * f (g⁻¹ * (x * (ι h))) = f (g⁻¹ * x)
    rw [← mul_assoc]
    exact congrFun (hf h) _)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((1 : G)⁻¹ * x) = f.val x
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((a * b)⁻¹ * x) = f.val (b⁻¹ * (a⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

private theorem inducedLine_character [Fintype G] [Fintype H] (ι : H →* G)
    (θ : H →* ℂˣ) (g : G) :
    (inducedLine ι θ).character g =
      (Fintype.card H : ℂ)⁻¹ *
        ∑ x : G, ∑ h : H, if g⁻¹ * x * (ι h) = x then (θ h : ℂ) else 0 := by
  classical
  letI : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let ρ := rightTwist ι θ
  let S := ρ.invariants
  let P := ρ.isProj_averageMap
  let A := inducedLine ι θ g
  have htrace : LinearMap.trace ℂ S A =
      LinearMap.trace ℂ (G → ℂ) ((leftTranslate g).comp ρ.averageMap) := by
    calc
      _ = LinearMap.trace ℂ S ((A.comp P.codRestrict).comp S.subtype) := by
        congr 1
        apply LinearMap.ext
        intro f
        exact congrArg A (P.codRestrict_apply_cod f).symm
      _ = LinearMap.trace ℂ (G → ℂ) (S.subtype.comp (A.comp P.codRestrict)) :=
        LinearMap.trace_comp_comm' _ _
      _ = _ := rfl
  change LinearMap.trace ℂ S A = _
  rw [htrace, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearMap.comp_apply]
  simp only [leftTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  have havg (f : G → ℂ) (x : G) :
      ρ.averageMap f x = (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (θ h : ℂ) * f (x * (ι h)) := by
    simp [Representation.averageMap, GroupAlgebra.average, ρ, rightTwist,
      LinearMap.sum_apply, Finset.sum_apply, smul_eq_mul]
  simp only [havg, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro h _
  rw [Pi.basisFun_apply]
  by_cases he : g⁻¹ * x * (ι h) = x <;> simp [he, eq_comm]

private def conjugatorsEquiv {g h : G} (x₀ : G) (hx₀ : g * x₀ = x₀ * h) :
    Subgroup.centralizer ({g} : Set G) ≃ {x : G // g * x = x * h} where
  toFun c := ⟨(c : G) * x₀, by
    rw [← mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.mp c.property, mul_assoc, hx₀, mul_assoc]⟩
  invFun x := ⟨x.val * x₀⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr (by
    have hh : h * x₀⁻¹ = x₀⁻¹ * g := by
      calc
        _ = x₀⁻¹ * (x₀ * h) * x₀⁻¹ := by simp
        _ = x₀⁻¹ * (g * x₀) * x₀⁻¹ := by rw [hx₀]
        _ = _ := by group
    rw [← mul_assoc, x.property, mul_assoc, ← hh, mul_assoc])⟩
  left_inv c := by ext; simp
  right_inv x := by ext; simp

private theorem sum_conjugators [Fintype G] (g h : G) (z : ℂ) :
    (∑ x : G, if g⁻¹ * x * h = x then z else 0) =
      if ∃ x : G, g * x = x * h then
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) * z else 0 := by
  have he (x : G) : g⁻¹ * x * h = x ↔ g * x = x * h := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  simp only [he]
  split
  next hx =>
    obtain ⟨x, hx⟩ := hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← Fintype.card_subtype (fun x : G => g * x = x * h),
      ← Nat.card_eq_fintype_card, ← Nat.card_congr (conjugatorsEquiv x hx)]
  next hx =>
    push Not at hx
    simp [hx]

private theorem inducedLine_character_conjugacy [Fintype G] [Fintype H] (ι : H →* G)
    (θ : H →* ℂˣ) (g : G) :
    (inducedLine ι θ).character g =
      ((Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) / Fintype.card H) *
        ∑ h : H, if ∃ x : G, g * x = x * (ι h) then (θ h : ℂ) else 0 := by
  rw [inducedLine_character, Finset.sum_comm]
  simp_rw [sum_conjugators]
  have hsum :
      (∑ h : H, if ∃ x : G, g * x = x * ι h then
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) * (θ h : ℂ) else 0) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) *
        ∑ h : H, if ∃ x : G, g * x = x * ι h then (θ h : ℂ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    split_ifs <;> simp
  rw [hsum]
  ring


private def ind [Fintype G] [Fintype H] (ι : H →* G) (θ : H →* ℂˣ) :
    FDRep ℂ G :=
  let e := (Module.finBasis ℂ (rightTwist ι θ).invariants).equivFun
  FDRep.of (((LinearEquiv.conjAlgEquiv ℂ e).toAlgHom.toMonoidHom).comp (inducedLine ι θ))

private theorem ind_character [Fintype G] [Fintype H] (ι : H →* G) (θ : H →* ℂˣ) (g : G) :
    (ind ι θ).character g = (inducedLine ι θ).character g := by
  exact LinearMap.trace_conj' (inducedLine ι θ g)
    (Module.finBasis ℂ (rightTwist ι θ).invariants).equivFun

private def charPair [Fintype G] (f k : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g⁻¹ * k g

private theorem charPair_ind [Fintype G] [Fintype H]
    (ι : H →* G) (θ : H →* ℂˣ) (f : G → ℂ)
    (hf : ∀ x g : G, f (x * g * x⁻¹) = f g) :
    charPair f (ind ι θ).character =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, f ((ι h)⁻¹) * (θ h : ℂ) := by
  have hconj (g x : G) (h : H) : g⁻¹ * x * ι h = x ↔ g = x * ι h * x⁻¹ := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm, ← eq_mul_inv_iff_mul_eq]
  unfold charPair
  simp_rw [ind_character, inducedLine_character, hconj]
  have hs (g : G) : f g⁻¹ * ((Fintype.card H : ℂ)⁻¹ *
      ∑ x : G, ∑ h : H, if g = x * ι h * x⁻¹ then (θ h : ℂ) else 0) =
      (Fintype.card H : ℂ)⁻¹ *
      ∑ x : G, ∑ h : H, if g = x * ι h * x⁻¹ then f g⁻¹ * (θ h : ℂ) else 0 := by
    rw [mul_left_comm]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  simp_rw [hs]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ (α := H)),
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hi (x : G) (h : H) : (x * ι h * x⁻¹)⁻¹ = x * (ι h)⁻¹ * x⁻¹ := by group
  simp_rw [hi, hf]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_eq_nat_card]
  have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  field_simp

private theorem charPair_comm [Fintype G] (f k : G → ℂ) :
    charPair f k = charPair k f := by
  unfold charPair
  congr 1
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g
  simp [mul_comm]

private theorem charPair_sub_right [Fintype G] (f k l : G → ℂ) :
    charPair f (k - l) = charPair f k - charPair f l := by
  simp [charPair, mul_sub, Finset.sum_sub_distrib]

private theorem charPair_add_right [Fintype G] (f k l : G → ℂ) :
    charPair f (k + l) = charPair f k + charPair f l := by
  simp [charPair, mul_add, Finset.sum_add_distrib]

private theorem charPair_smul_right [Fintype G] (f k : G → ℂ) (c : ℂ) :
    charPair f (c • k) = c * charPair f k := by
  simp only [charPair, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _), ← Finset.mul_sum]
  ring

private theorem charPair_sum_right {I : Type*} [Fintype G] (s : Finset I)
    (f : G → ℂ) (k : I → G → ℂ) :
    charPair f (∑ i ∈ s, k i) = ∑ i ∈ s, charPair f (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charPair]
  | insert i s hi ih => simp [hi, charPair_add_right, ih]

private theorem charPair_sub_left [Fintype G] (f k l : G → ℂ) :
    charPair (f - k) l = charPair f l - charPair k l := by
  rw [charPair_comm, charPair_sub_right, charPair_comm l f, charPair_comm l k]

private theorem charPair_add_left [Fintype G] (f k l : G → ℂ) :
    charPair (f + k) l = charPair f l + charPair k l := by
  rw [charPair_comm, charPair_add_right, charPair_comm l f, charPair_comm l k]

private theorem charPair_reps [Fintype G] (V W : FDRep ℂ G) :
    charPair V.character W.character = (Module.finrank ℂ (V ⟶ W) : ℂ) := by
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simpa only [charPair, mul_comm (V.character _)] using
    V.scalar_product_char_eq_finrank_equivariant W

private theorem charPair_simple [Fintype G] (V W : FDRep ℂ G) [Simple V] [Simple W] :
    charPair V.character W.character = if V.character = W.character then 1 else 0 := by
  classical
  rw [charPair_reps, FDRep.finrank_hom_simple_simple]
  have h : Nonempty (V ≅ W) ↔ V.character = W.character := by
    constructor
    · rintro ⟨i⟩
      exact FDRep.char_iso i
    · intro he
      have hV := charPair_reps V V
      rw [FDRep.finrank_hom_simple_simple, if_pos ⟨Iso.refl _⟩, Nat.cast_one] at hV
      have hVW := charPair_reps V W
      rw [← he, hV, FDRep.finrank_hom_simple_simple] at hVW
      by_contra hn
      simp [hn] at hVW
  rw [h]
  split_ifs <;> norm_num

local instance : HasFiniteBiproducts (FDRep ℂ G) :=
  HasFiniteBiproducts.of_hasFiniteProducts

open scoped MonoidAlgebra in
private abbrev toGroupModule (G : Type*) [Group G] :
    FDRep ℂ G ⥤ ModuleCat.{0} ℂ[G] :=
  forget₂ (FDRep ℂ G) (Rep ℂ G) ⋙ Rep.toModuleMonoidAlgebra

open scoped MonoidAlgebra in
private def repOfModule {G : Type*} [Group G] (M : Type) [AddCommGroup M] [Module ℂ[G] M]
    [Module.Finite ℂ (RestrictScalars ℂ ℂ[G] M)] : FDRep ℂ G :=
  @FDRep.of ℂ G _ _ (RestrictScalars ℂ ℂ[G] M) _ (RestrictScalars.module ℂ ℂ[G] M)
    ‹Module.Finite ℂ (RestrictScalars ℂ ℂ[G] M)› (Representation.ofModule (k := ℂ) (G := G) M)

open scoped MonoidAlgebra in
private def repOfModuleIso {G : Type*} [Group G] (M : Type) [AddCommGroup M] [Module ℂ[G] M]
    [Module.Finite ℂ (RestrictScalars ℂ ℂ[G] M)] :
    (toGroupModule G).obj (repOfModule M) ≅ ModuleCat.of ℂ[G] M := by
  change (Rep.ofModuleMonoidAlgebra ⋙ Rep.toModuleMonoidAlgebra).obj (ModuleCat.of ℂ[G] M) ≅ _
  exact Rep.counitIso _

open scoped MonoidAlgebra in
private theorem rep_decomp [Finite G] (V : FDRep ℂ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℂ G), (∀ i, Simple (S i)) ∧ Nonempty (V ≅ ⨁ S) := by
  classical
  let A := ℂ[G]
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let M := (toGroupModule G).obj V
  letI : Module ℂ M := (inferInstance : Module ℂ (Representation.asModule V.ρ))
  letI : Module.Finite ℂ M := (inferInstance : Module.Finite ℂ (Representation.asModule V.ρ))
  letI : IsScalarTower ℂ A M := (inferInstance : IsScalarTower ℂ ℂ[G] (Representation.asModule V.ρ))
  letI : Module.Finite A M := Module.Finite.of_restrictScalars_finite ℂ A M
  obtain ⟨n, T, e, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  have hfin (i : Fin n) : Module.Finite ℂ (RestrictScalars ℂ A (T i)) := by
    let e' : RestrictScalars ℂ A (T i) ≃ₗ[ℂ] (T i).restrictScalars ℂ :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          exact IsScalarTower.algebraMap_smul A c x.val }
    exact Module.Finite.equiv e'.symm
  let S (i : Fin n) : FDRep ℂ G := @repOfModule G _ (T i) _ _ (hfin i)
  let iS (i : Fin n) : (toGroupModule G).obj (S i) ≅ ModuleCat.of A (T i) := repOfModuleIso _
  refine ⟨n, S, fun i => ?_, ⟨?_⟩⟩
  · haveI : IsSimpleModule A (T i) := hT i
    haveI : Simple ((toGroupModule G).obj (S i)) := Simple.of_iso (iS i)
    exact (toGroupModule G).simple_of_simple_obj (S i)
  · let e' : M ≃ₗ[A] (∀ i : Fin n, T i) := e.trans DFinsupp.linearEquivFunOnFintype
    letI : PreservesBiproduct S (toGroupModule G) := preservesBiproduct_of_preservesCoproduct _
    apply (toGroupModule G).preimageIso
    exact e'.toModuleIso ≪≫ (ModuleCat.biproductIsoPi (fun i => ModuleCat.of A (T i))).symm ≪≫
      (biproduct.mapIso iS).symm ≪≫ ((toGroupModule G).mapBiproduct S).symm

private abbrev fdLinear {V W : FDRep ℂ G} (f : V ⟶ W) : V →ₗ[ℂ] W :=
  f.hom.hom.hom

private theorem fdLinear_comm {V W : FDRep ℂ G} (f : V ⟶ W) (g : G) :
    (fdLinear f).comp (V.ρ g) = (W.ρ g).comp (fdLinear f) := by
  exact congrArg (fun h : V.V ⟶ W.V => h.hom.hom) (f.comm g)

private theorem char_biproduct {I : Type} [Fintype I] (W : I → FDRep ℂ G) :
    (⨁ W).character = ∑ i, (W i).character := by
  classical
  funext g
  change LinearMap.trace ℂ (↑(⨁ W)) ((⨁ W).ρ g) = _
  have he : (⨁ W).ρ g = ∑ i, (fdLinear (biproduct.ι W i)).comp
      ((W i).ρ g |>.comp (fdLinear (biproduct.π W i))) := by
    let L : ((⨁ W) ⟶ (⨁ W)) →ₗ[ℂ] (↑(⨁ W) →ₗ[ℂ] ↑(⨁ W)) :=
      { toFun := fdLinear
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have ht' : (∑ i, (fdLinear (biproduct.ι W i)).comp (fdLinear (biproduct.π W i))) =
      LinearMap.id := by
      have ht := congrArg L (biproduct.total (f := W))
      rw [map_sum] at ht
      exact ht
    calc
      _ = ((⨁ W).ρ g).comp LinearMap.id := by simp
      _ = _ := by
        rw [← ht']
        change LinearMap.compRight ℂ ((⨁ W).ρ g) (∑ i, _) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [LinearMap.compRight_apply, ← LinearMap.comp_assoc, ← fdLinear_comm (biproduct.ι W i), LinearMap.comp_assoc]
  rw [he, map_sum, Fintype.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hi : (fdLinear (biproduct.π W i)).comp (fdLinear (biproduct.ι W i)) = LinearMap.id :=
    congrArg (fun f : W i ⟶ W i => fdLinear f) (biproduct.ι_π_self W i)
  rw [hi, LinearMap.comp_id]
  rfl

private theorem char_coproduct {I : Type*} [Fintype I] (W : I → FDRep ℂ G) :
    (∐ W).character = ∑ i, (W i).character := by
  classical
  let e := (Fintype.equivFin I).symm
  rw [← FDRep.char_iso (Sigma.reindex e W),
    ← FDRep.char_iso (biproduct.isoCoproduct (W ∘ e)), char_biproduct]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem exists_rep_sum [Finite G] (V : FDRep ℂ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℂ G),
      (∀ i, Simple (S i)) ∧ V.character = ∑ i, (S i).character := by
  obtain ⟨n,S,hS,⟨e⟩⟩ := rep_decomp V
  exact ⟨n,S,hS,(FDRep.char_iso e).trans (char_biproduct S)⟩

private theorem charPair_sum_smul [Fintype G] {I : Type*} (s : Finset I) (f : G → ℂ)
    (k : I → G → ℂ) (d : I → ℂ) :
    charPair f (∑ i ∈ s, d i • k i) = ∑ i ∈ s, d i * charPair f (k i) := by
  rw [charPair_sum_right]
  simp_rw [charPair_smul_right]

private theorem charPair_weighted_row [Fintype G]
    (K : Finset (G → ℂ))
    (hK : ∀ χ ∈ K, ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ)
    (d : (G → ℂ) → ℂ) {χ : G → ℂ} (hχ : χ ∈ K) :
    charPair χ (∑ k ∈ K, d k • k) = d χ := by
  classical
  rw [charPair_sum_smul, Finset.sum_eq_single_of_mem χ hχ]
  · obtain ⟨V,_,rfl⟩ := hK χ hχ
    rw [charPair_simple, if_pos rfl, mul_one]
  · intro k hk hne
    obtain ⟨V,_,hV⟩ := hK χ hχ
    obtain ⟨W,_,hW⟩ := hK k hk
    rw [← hV, ← hW, charPair_simple, hV, hW, if_neg (Ne.symm hne), mul_zero]

private theorem sum_group_chars [Fintype G] {I : Type*} [Fintype I]
    (S : I → FDRep ℂ G) (K : Finset (G → ℂ))
    (hK : ∀ i, (S i).character ∈ K) :
    (∑ i, (S i).character) =
      ∑ χ ∈ K, ((Finset.univ.filter (fun i => (S i).character = χ)).card : ℂ) • χ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => hK i)]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Finset.mem_filter.mp hi).2

private theorem realize_virtual [Fintype G] (A B : FDRep ℂ G) (f : G → ℂ)
    (hf : f = A.character - B.character) (hn : charPair f f = 1) (hp : 0 < (f 1).re) :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = f := by
  classical
  obtain ⟨n,S,hS,hA⟩ := exists_rep_sum A
  obtain ⟨m,T,hT,hB⟩ := exists_rep_sum B
  let K : Finset (G → ℂ) := Finset.univ.image (fun i => (S i).character) ∪
    Finset.univ.image (fun i => (T i).character)
  have hK (χ : G → ℂ) (hχ : χ ∈ K) : ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ := by
    rcases Finset.mem_union.mp hχ with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨S i,hS i,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨T i,hT i,rfl⟩
  let d (χ : G → ℂ) : ℤ :=
    ((Finset.univ.filter (fun i => (S i).character = χ)).card : ℤ) -
      ((Finset.univ.filter (fun i => (T i).character = χ)).card : ℤ)
  have he : f = ∑ χ ∈ K, (d χ : ℂ) • χ := by
    rw [hf, hA, hB, sum_group_chars S K (fun i => by simp [K]),
      sum_group_chars T K (fun i => by simp [K]), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    simp [d, sub_smul]
  have hr (χ : G → ℂ) (hχ : χ ∈ K) : charPair χ f = (d χ : ℂ) := by
    rw [he, charPair_weighted_row K hK _ hχ]
  have hn' : (∑ χ ∈ K, (d χ)^2) = (1 : ℤ) := by
    have hc : (∑ χ ∈ K, (d χ : ℂ)^2) = (1 : ℂ) := by
      rw [← hn]
      conv_rhs => rw [charPair_comm]; arg 2; rw [he]
      rw [charPair_sum_smul]
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [charPair_comm f χ, hr χ hχ, pow_two]
    exact_mod_cast hc
  obtain ⟨χ,hχ,hd⟩ : ∃ χ ∈ K, d χ ≠ 0 := by
    by_contra! hz
    simp [Finset.sum_congr rfl (fun i hi => show d i ^ 2 = 0 by rw [hz i hi]; norm_num)] at hn'
  have he' : (∑ k ∈ K.erase χ, (d k)^2) + (d χ)^2 = 1 :=
    (Finset.sum_erase_add _ _ hχ).trans hn'
  have hpos : 0 < (d χ)^2 := by positivity
  have hnon : 0 ≤ ∑ k ∈ K.erase χ, (d k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hone : (d χ)^2 = 1 := by omega
  have hk (k : G → ℂ) (hmem : k ∈ K) (hne : k ≠ χ) : d k = 0 := by
    have hz : (∑ k ∈ K.erase χ, (d k)^2) = 0 := by omega
    have hk' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d k))).mp hz k
      (Finset.mem_erase.mpr ⟨hne,hmem⟩)
    exact eq_zero_of_pow_eq_zero hk'
  have hsingle : f = (d χ : ℂ) • χ := by
    rw [he, Finset.sum_eq_single_of_mem χ hχ]
    intro k hmem hne
    simp [hk k hmem hne]
  obtain ⟨V,hV,rfl⟩ := hK χ hχ
  have hcast : d V.character = 1 := by
    have hi : d V.character = 1 ∨ d V.character = -1 := by
      rw [pow_two, mul_self_eq_one_iff] at hone
      exact hone
    rcases hi with hi | hi
    · exact hi
    · rw [hsingle, hi] at hp
      simp only [Pi.smul_apply, smul_eq_mul, FDRep.char_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, Complex.neg_re, Complex.natCast_re] at hp
      exfalso
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ V)]
  refine ⟨V,hV,?_⟩
  rw [hsingle, hcast, Int.cast_one, one_smul]

private theorem charPair_count [Fintype G] {I : Type*} [Fintype I]
    (S : I → FDRep ℂ G) (hS : ∀ i, Simple (S i))
    (V : FDRep ℂ G) [Simple V] :
    charPair V.character (∑ i, (S i).character) =
      (Fintype.card {i // (S i).character = V.character} : ℂ) := by
  classical
  rw [charPair_sum_right, Fintype.card_subtype]
  simp_rw [charPair_simple, eq_comm (a := V.character)]
  rw [← Finset.sum_filter]
  simp

private theorem iso_of_equal_chars [Fintype G] (V W : FDRep ℂ G)
    (h : V.character = W.character) : Nonempty (V ≅ W) := by
  classical
  obtain ⟨n,S,hS,⟨eS⟩⟩ := rep_decomp V
  obtain ⟨m,T,hT,⟨eT⟩⟩ := rep_decomp W
  let f : Fin n → (G → ℂ) := fun i => (S i).character
  let k : Fin m → (G → ℂ) := fun i => (T i).character
  have hcard (χ : G → ℂ) : Fintype.card {i // f i = χ} = Fintype.card {i // k i = χ} := by
    by_cases he : Nonempty {i // f i = χ} ∨ Nonempty {i // k i = χ}
    · obtain ⟨X,hX,hχ⟩ : ∃ X : FDRep ℂ G, Simple X ∧ X.character = χ := by
        rcases he with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
        · exact ⟨S i,hS i,i.property⟩
        · exact ⟨T i,hT i,i.property⟩
      have hs := charPair_count S hS X
      have ht := charPair_count T hT X
      rw [← char_biproduct, ← FDRep.char_iso eS, h, FDRep.char_iso eT, char_biproduct, ht] at hs
      rw [hχ] at hs
      exact_mod_cast hs.symm
    · push_neg at he
      letI := he.1
      letI := he.2
      simp
  let e₀ (χ : G → ℂ) : {i // f i = χ} ≃ {i // k i = χ} := Fintype.equivOfCardEq (hcard χ)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e₀).trans (Equiv.sigmaFiberEquiv k))
  have he (i : Fin n) : f i = k (e i) := ((e₀ (f i)) ⟨i,rfl⟩).property.symm
  have hi (i : Fin n) : Nonempty (S i ≅ (T ∘ e) i) := by
    letI := hS i
    letI := hT (e i)
    change Nonempty (S i ≅ T (e i))
    have hp : (S i).character = (T (e i)).character := he i
    have hpair := charPair_simple (S i) (T (e i))
    rw [if_pos hp, charPair_reps, FDRep.finrank_hom_simple_simple] at hpair
    by_contra hz
    simp [hz] at hpair
  exact ⟨eS ≪≫ biproduct.mapIso (fun i => (hi i).some) ≪≫ biproduct.reindex e T ≪≫ eT.symm⟩

private theorem fourier_separates {A : Type*} [CommGroup A] [Fintype A]
    (f : A → ℂ) (hf : ∀ θ : A →* ℂˣ, (∑ a : A, f a * (θ a : ℂ)) = 0) : f = 0 := by
  classical
  let L : (Additive A → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun k => ∑ a : A, f a * k (Additive.ofMul a)
      map_add' := fun k l => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c k => by simp [mul_left_comm (f _), Finset.mul_sum] }
  have hl : L = 0 := by
    apply (AddChar.complexBasis (Additive A)).ext
    intro ψ
    rw [AddChar.complexBasis_apply]
    exact hf ψ.toMonoidHom.toHomUnits
  funext a
  have ha := congrArg (fun M : (Additive A → ℂ) →ₗ[ℂ] ℂ =>
    M (fun x => if x = Additive.ofMul a then 1 else 0)) hl
  change (∑ b : A, f b * (if Additive.ofMul b = Additive.ofMul a then 1 else 0)) = 0 at ha
  simpa [mul_ite, Additive.ofMul.injective.eq_iff] using ha

private theorem fourier_center {A C : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    [Group C] [Fintype C] (j : C →* A) (f : A → ℂ) (z : C → ℂ)
    (hf : ∀ θ : A →* ℂˣ, (∑ a : A, f a * (θ a : ℂ)) =
      ∑ c : C, z c * (θ (j c) : ℂ)) (a : A) :
    f a = ∑ c : C, if j c = a then z c else 0 := by
  classical
  let e (a : A) := ∑ c : C, if j c = a then z c else 0
  have he := fourier_separates (f - e) (fun θ => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hf, e, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, Finset.sum_ite_eq])
  exact sub_eq_zero.mp (congrFun he a)

end Induction

variable {F : Type u} [Field F] [Finite F]
  {E : Type v} [Field E] [Finite E] [Algebra F E]

private theorem trace_quadratic (h : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Nat.card F := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, h]
  simp [Finset.sum_range_succ]

private theorem norm_quadratic (h : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Nat.card F := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, h]
  simp [Finset.prod_range_succ]

private theorem quadratic_frob_fixed (x : E) :
    x ^ Nat.card F = x ↔ x ∈ Set.range (algebraMap F E) := by
  letI := Fintype.ofFinite F
  constructor
  · intro hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := E) x).mpr
    intro σ
    obtain ⟨i, rfl⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).surjective σ
    have hfix : FiniteField.frobeniusAlgEquivOfAlgebraic F E x = x := by
      rwa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Fintype.card_eq_nat_card]
    have forall_pow (n : ℕ) : ((FiniteField.frobeniusAlgEquivOfAlgebraic F E) ^ n) x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix]
    exact forall_pow i
  · rintro ⟨y, rfl⟩
    rw [← map_pow, ← Fintype.card_eq_nat_card, FiniteField.pow_card]

private theorem quadratic_roots {K : Type*} [Field K] {t d a x : K}
    (ha : a * (t - a) = d) (hx : x * (t - x) = d) : x = a ∨ x = t - a := by
  have hp : (x - a) * (x - (t - a)) = 0 := by linear_combination ha - hx
  simpa [mul_eq_zero, sub_eq_zero] using hp

private theorem quadratic_split (h : Module.finrank F E = 2) (t d : F)
    (hn : ¬ ∃ a : F, a * (t - a) = d) :
    ∃ x : E, x * (algebraMap F E t - x) = algebraMap F E d := by
  let p : F[X] := C 1 * X ^ 2 + C (-t) * X + C d
  have hp : p.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hmonic : p.Monic := leadingCoeff_quadratic one_ne_zero
  have hroot : p.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have hpa : p.eval a = 0 := (mem_roots hmonic.ne_zero).mp ha
    apply hn
    use a
    simp [p] at hpa
    linear_combination -hpa
  have hirr : Irreducible p :=
    (hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three hp.ge (hp.le.trans (by decide))).mpr hroot
  have hdvd := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 2)).mp (by simp [hp])
  have hmap := Polynomial.map_dvd (algebraMap F E) hdvd
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hmap
  have hs := (Polynomial.splits_X_pow_nat_card_sub_X (K := E))
  rw [Module.natCard_eq_pow_finrank (K := F), h] at hs
  have hs := hs.of_dvd
    (FiniteField.X_pow_card_pow_sub_X_ne_zero E (n := 2) (by decide) Finite.one_lt_card) hmap
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hp]
    decide))
  refine ⟨x, ?_⟩
  simp [p] at hx
  linear_combination -hx

private theorem matrixClass_elliptic_spec (h : Module.finrank F E = 2)
    {g : GL₂ F} {x : E} (hc : matrixClass E g = .elliptic x) :
    g.val.trace = Algebra.trace F E x ∧ g.val.det = Algebra.norm F x ∧
      x ^ Nat.card F ≠ x := by
  unfold matrixClass at hc
  dsimp only at hc
  split at hc
  next hf =>
    split at hc
    · split at hc <;> contradiction
    · contradiction
  next hf =>
    injection hc with hx
    have hr := Classical.epsilon_spec (quadratic_split (E := E) h g.val.trace g.val.det hf)
    rw [hx] at hr
    have hnot : x ^ Nat.card F ≠ x := by
      intro hfix
      obtain ⟨a, rfl⟩ := (quadratic_frob_fixed x).mp hfix
      apply hf
      use a
      apply (algebraMap F E).injective
      simpa only [map_mul, map_sub] using hr
    letI := Fintype.ofFinite F
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    have hσ (y : E) : σ y = y ^ Nat.card F := by
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Fintype.card_eq_nat_card]
    have hfr := congrArg σ hr
    simp only [map_mul, map_sub, AlgEquiv.commutes, hσ x] at hfr
    have hother := (quadratic_roots hr hfr).resolve_left hnot
    refine ⟨?_, ?_, hnot⟩
    · apply (algebraMap F E).injective
      rw [trace_quadratic h]
      linear_combination -hother
    · apply (algebraMap F E).injective
      rw [norm_quadratic h, hother, hr]


private def frame (A : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) :
    Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if j = 0 then w i else (A *ᵥ w) i

private theorem exists_frame (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    ∃ w, (frame A w).det ≠ 0 := by
  by_cases ha : A 1 0 = 0
  · by_cases hb : A 0 1 = 0
    · have hc : A 1 1 ≠ A 0 0 := by
        intro h
        apply hA
        refine ⟨A 0 0, ?_⟩
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb, h]
      refine ⟨![1, 1], ?_⟩
      simpa [frame, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ha, hb, sub_ne_zero] using hc
    · refine ⟨![0, 1], ?_⟩
      simpa [frame, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb
  · refine ⟨![1, 0], ?_⟩
    simpa [frame, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ha

private def companion (t d : F) : Matrix (Fin 2) (Fin 2) F := !![0, -d; 1, t]

private theorem frame_mul (A : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) :
    A * frame A w = frame A w * companion A.trace A.det := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, companion, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private def conjugateRel (g h : GL₂ F) : Prop := ∃ x : GL₂ F, g * x = x * h

private theorem conjugateRel_same_parameters {g h : GL₂ F}
    (hg : g.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (hh : h.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (ht : g.val.trace = h.val.trace) (hd : g.val.det = h.val.det) :
    conjugateRel g h := by
  obtain ⟨w, hw⟩ := exists_frame g.val hg
  obtain ⟨z, hz⟩ := exists_frame h.val hh
  let P := Matrix.GeneralLinearGroup.mkOfDetNeZero (frame g.val w) hw
  let Q := Matrix.GeneralLinearGroup.mkOfDetNeZero (frame h.val z) hz
  let C := Matrix.GeneralLinearGroup.mkOfDetNeZero (companion g.val.trace g.val.det)
    (by simpa [companion, Matrix.det_fin_two] using g.det_ne_zero)
  have hP : g * P = P * C := Units.ext (frame_mul _ _)
  have hQ : h * Q = Q * C := Units.ext (by
    change h.val * frame h.val z = frame h.val z * companion g.val.trace g.val.det
    rw [ht, hd, frame_mul])
  refine ⟨P * Q⁻¹, ?_⟩
  calc
    g * (P * Q⁻¹) = P * C * Q⁻¹ := by rw [← mul_assoc, hP]
    _ = P * Q⁻¹ * h := by
      have he : C * Q⁻¹ = Q⁻¹ * h := by
        calc
          _ = Q⁻¹ * (Q * C) * Q⁻¹ := by group
          _ = Q⁻¹ * (h * Q) * Q⁻¹ := by rw [hQ]
          _ = _ := by group
      rw [mul_assoc, he, mul_assoc]


private abbrev scalarGL : Fˣ →* GL₂ F := Matrix.GeneralLinearGroup.scalar (Fin 2)

private def zu : Fˣ × Multiplicative F →* GL₂ F where
  toFun ab := scalarGL ab.1 * Matrix.GeneralLinearGroup.upperRightHom ab.2.toAdd
  map_one' := by simp
  map_mul' a b := by
    change scalarGL (a.1 * b.1) *
      Matrix.GeneralLinearGroup.upperRightHom (a.2.toAdd + b.2.toAdd) = _
    rw [map_mul, AddChar.map_add_eq_mul]
    have hh := Matrix.GeneralLinearGroup.scalar_commute b.1
      (Matrix.GeneralLinearGroup.upperRightHom a.2.toAdd)
    change scalarGL b.1 * Matrix.GeneralLinearGroup.upperRightHom a.2.toAdd =
      Matrix.GeneralLinearGroup.upperRightHom a.2.toAdd * scalarGL b.1 at hh
    simp only [mul_assoc]
    rw [← mul_assoc (scalarGL b.1), hh, mul_assoc]

private theorem zu_matrix (a : Fˣ) (b : Multiplicative F) :
    (zu (a, b)).val = !![(a : F), (a : F) * b.toAdd; 0, (a : F)] := by
  change Matrix.scalar _ (a : F) * !![1, b.toAdd; 0, 1] = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private def splitT : Fˣ × Fˣ →* GL₂ F where
  toFun ab := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(ab.1 : F), 0; 0, (ab.2 : F)]
    (by simp [Matrix.det_fin_two, Units.ne_zero])
  map_one' := by
    apply Units.ext
    change !![(1 : F), 0; 0, 1] = 1
    exact Matrix.one_fin_two.symm
  map_mul' a b := by
    apply Units.ext
    change !![(a.1 : F) * b.1, 0; 0, (a.2 : F) * b.2] =
      !![(a.1 : F), 0; 0, (a.2 : F)] * !![(b.1 : F), 0; 0, (b.2 : F)]
    simp

private def ellipticT (B : Module.Basis (Fin 2) F E) : Eˣ →* GL₂ F :=
  Units.map (Algebra.leftMulMatrix B).toMonoidHom

private theorem ellipticT_injective (B : Module.Basis (Fin 2) F E) :
    Function.Injective (ellipticT B) := by
  intro x y h
  exact Units.ext (Algebra.leftMulMatrix_injective B (congrArg Units.val h))

private theorem ellipticT_trace (B : Module.Basis (Fin 2) F E) (x : Eˣ) :
    (ellipticT B x).val.trace = Algebra.trace F E x :=
  (Algebra.trace_eq_matrix_trace B (x : E)).symm

private theorem ellipticT_det (B : Module.Basis (Fin 2) F E) (x : Eˣ) :
    (ellipticT B x).val.det = Algebra.norm F (x : E) :=
  (Algebra.norm_eq_matrix_det B (x : E)).symm

private theorem ellipticT_algebraMap (B : Module.Basis (Fin 2) F E) (a : Fˣ) :
    ellipticT B (Units.map (algebraMap F E) a) = scalarGL a := by
  apply Units.ext
  change Algebra.leftMulMatrix B (algebraMap F E (a : F)) = Matrix.scalar _ (a : F)
  exact (Algebra.leftMulMatrix B).commutes _

private theorem ellipticT_scalar_iff (B : Module.Basis (Fin 2) F E) (x : Eˣ) :
    (ellipticT B x).val ∈ Set.range (Matrix.scalar (Fin 2)) ↔
      (x : E) ∈ Set.range (algebraMap F E) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Algebra.leftMulMatrix_injective B ?_⟩
    exact ((Algebra.leftMulMatrix B).commutes a).trans ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change Matrix.scalar _ a = Algebra.leftMulMatrix B (x : E)
    rw [← ha, (Algebra.leftMulMatrix B).commutes]
    rfl

private theorem splitT_matrix (a b : Fˣ) :
    (splitT (a,b)).val = !![(a : F), 0; 0, (b : F)] := rfl

private theorem scalarGL_matrix (a : Fˣ) :
    (scalarGL a).val = !![(a : F), 0; 0, (a : F)] := by
  change Matrix.scalar _ (a : F) = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem conjRel_parameters {g h : GL₂ F} (he : conjugateRel g h) :
    g.val.trace = h.val.trace ∧ g.val.det = h.val.det ∧
      (g.val ∈ Set.range (Matrix.scalar (Fin 2)) ↔ h.val ∈ Set.range (Matrix.scalar (Fin 2))) := by
  obtain ⟨x, hx⟩ := he
  have heq : g = x * h * x⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hx
  have hm := congrArg Units.val heq
  change g.val = x.val * h.val * (↑x⁻¹ : Matrix (Fin 2) (Fin 2) F) at hm
  constructor
  · rw [hm, Matrix.trace_mul_comm, ← mul_assoc]
    simp
  · constructor
    · rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply]
      simp [heq]
    · have hs (a : Fˣ) : g = scalarGL a ↔ h = scalarGL a := by
        constructor
        · intro hg
          rw [hg, Matrix.GeneralLinearGroup.scalar_commute] at hx
          exact mul_left_cancel hx.symm
        · intro hh
          rw [hh, ← Matrix.GeneralLinearGroup.scalar_commute] at hx
          exact mul_right_cancel hx
      have hr (k : GL₂ F) : k.val ∈ Set.range (Matrix.scalar (Fin 2)) ↔
          ∃ a : Fˣ, k = scalarGL a := by
        constructor
        · rintro ⟨a, ha⟩
          have hne : a ≠ 0 := by
            intro hz
            apply k.det_ne_zero
            simp [← ha, hz]
          exact ⟨Units.mk0 a hne, Units.ext ha.symm⟩
        · rintro ⟨a, rfl⟩
          exact ⟨(a : F), rfl⟩
      simpa only [hr, hs]

private theorem matrixClass_scalar_spec {g : GL₂ F} {a : F} (ha : g.val = Matrix.scalar _ a) :
    matrixClass E g = .scalar a := by
  have ht : g.val.trace = a + a := by rw [ha]; simp [Matrix.trace_fin_two, two_mul]
  have hd : g.val.det = a * a := by rw [ha]; simp [Matrix.det_fin_two, pow_two]
  have ha' : a * (g.val.trace - a) = g.val.det := by rw [ht, hd, add_sub_cancel_left]
  unfold matrixClass
  dsimp only
  rw [if_pos ⟨a, ha'⟩]
  let r := Classical.epsilon fun r : F => r * (g.val.trace - r) = g.val.det
  have hr : r * (g.val.trace - r) = g.val.det := Classical.epsilon_spec (show ∃ y : F, y * (g.val.trace - y) = g.val.det from ⟨a, ha'⟩)
  have he : r = a := by
    rcases quadratic_roots ha' hr with he | he
    · exact he
    · rwa [ht, add_sub_cancel_left] at he
  change (if r = g.val.trace - r then
    if g.val = Matrix.scalar _ r then MatrixClass.scalar r else .jordan r
    else .split r (g.val.trace - r)) = _
  rw [he, ht, add_sub_cancel_left, if_pos rfl, if_pos ha]

private theorem matrixClass_jordan_spec {g : GL₂ F} {a : F}
    (ht : g.val.trace = a + a) (hd : g.val.det = a * a)
    (hg : g.val ∉ Set.range (Matrix.scalar (Fin 2))) :
    matrixClass E g = .jordan a := by
  have ha' : a * (g.val.trace - a) = g.val.det := by rw [ht, hd, add_sub_cancel_left]
  unfold matrixClass
  dsimp only
  rw [if_pos ⟨a, ha'⟩]
  let r := Classical.epsilon fun r : F => r * (g.val.trace - r) = g.val.det
  have hr : r * (g.val.trace - r) = g.val.det := Classical.epsilon_spec (show ∃ y : F, y * (g.val.trace - y) = g.val.det from ⟨a, ha'⟩)
  have he : r = a := by
    rcases quadratic_roots ha' hr with he | he
    · exact he
    · rwa [ht, add_sub_cancel_left] at he
  change (if r = g.val.trace - r then
    if g.val = Matrix.scalar _ r then MatrixClass.scalar r else .jordan r
    else .split r (g.val.trace - r)) = _
  rw [he, ht, add_sub_cancel_left, if_pos rfl, if_neg (fun h => hg ⟨a, h.symm⟩)]

private theorem matrixClass_split_spec {g : GL₂ F} {a b : F}
    (hab : a ≠ b) (ht : g.val.trace = a + b) (hd : g.val.det = a * b) :
    matrixClass E g = .split a b ∨ matrixClass E g = .split b a := by
  have ha' : a * (g.val.trace - a) = g.val.det := by rw [ht, hd, add_sub_cancel_left]
  unfold matrixClass
  dsimp only
  rw [if_pos ⟨a, ha'⟩]
  let r := Classical.epsilon fun r : F => r * (g.val.trace - r) = g.val.det
  have hr : r * (g.val.trace - r) = g.val.det := Classical.epsilon_spec (show ∃ y : F, y * (g.val.trace - y) = g.val.det from ⟨a, ha'⟩)
  have he : r = a ∨ r = b := by
    simpa [ht] using quadratic_roots ha' hr
  change (if r = g.val.trace - r then
    if g.val = Matrix.scalar _ r then MatrixClass.scalar r else .jordan r
    else .split r (g.val.trace - r)) = _ ∨
    (if r = g.val.trace - r then
      if g.val = Matrix.scalar _ r then MatrixClass.scalar r else .jordan r
      else .split r (g.val.trace - r)) = _
  rcases he with ha | hb
  · left
    rw [ha, ht, add_sub_cancel_left, if_neg hab]
  · right
    rw [hb, ht, add_sub_cancel_right, if_neg hab.symm]

private theorem frob_twice (h : Module.finrank F E = 2) (x : E) :
    (x ^ Nat.card F) ^ Nat.card F = x := by
  rw [← pow_mul, ← pow_two, ← h, ← Module.natCard_eq_pow_finrank (K := F)]
  letI := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem matrixClass_elliptic_of (h : Module.finrank F E = 2)
    {g : GL₂ F} {x : E} (ht : g.val.trace = Algebra.trace F E x)
    (hd : g.val.det = Algebra.norm F x) (hx : x ^ Nat.card F ≠ x) :
    matrixClass E g = .elliptic x ∨ matrixClass E g = .elliptic (x ^ Nat.card F) := by
  have ht' : algebraMap F E g.val.trace - x = x ^ Nat.card F := by
    rw [ht, trace_quadratic h, add_sub_cancel_left]
  have hr : x * (algebraMap F E g.val.trace - x) = algebraMap F E g.val.det := by
    rw [ht', hd, norm_quadratic h]
  have hn : ¬ ∃ a : F, a * (g.val.trace - a) = g.val.det := by
    rintro ⟨a, ha⟩
    have ha' := congrArg (algebraMap F E) ha
    simp only [map_mul, map_sub] at ha'
    have hfix := (quadratic_frob_fixed (F := F) (algebraMap F E a)).mpr ⟨a, rfl⟩
    rcases quadratic_roots hr ha' with he | he
    · exact hx (he ▸ hfix)
    · rw [ht'] at he
      rw [he, frob_twice h] at hfix
      exact hx hfix.symm
  unfold matrixClass
  dsimp only
  rw [if_neg hn]
  have he := quadratic_roots hr (Classical.epsilon_spec (show
    ∃ y : E, y * (algebraMap F E g.val.trace - y) = algebraMap F E g.val.det from ⟨x, hr⟩))
  rw [ht'] at he
  exact he.imp (congrArg MatrixClass.elliptic) (congrArg MatrixClass.elliptic)

private def centerSize (g : GL₂ F) : ℕ :=
  Nat.card (Subgroup.centralizer ({g} : Set (GL₂ F)))

private theorem centerSize_of_embedding {H : Type*} [Group H] {g : GL₂ F}
    (ι : H →* GL₂ F) (hi : Function.Injective ι)
    (hι : ∀ k : GL₂ F, k * g = g * k ↔ ∃ a, ι a = k) :
    centerSize g = Nat.card H := by
  let f : H → Subgroup.centralizer ({g} : Set (GL₂ F)) :=
    fun a => ⟨ι a, Subgroup.mem_centralizer_singleton_iff.mpr ((hι _).mpr ⟨a, rfl⟩)⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h => hi (congrArg Subtype.val h), fun k => by
      obtain ⟨a, ha⟩ := (hι k).mp (Subgroup.mem_centralizer_singleton_iff.mp k.prop)
      exact ⟨a, Subtype.ext ha⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private theorem centerSize_scalar (a : Fˣ) : centerSize (scalarGL a) = Nat.card (GL₂ F) :=
  centerSize_of_embedding (MonoidHom.id _) (fun _ _ h => h) (fun k => by
    exact iff_of_true (Matrix.GeneralLinearGroup.scalar_commute a k).symm ⟨k, rfl⟩)

private theorem zu_injective : Function.Injective (zu : Fˣ × Multiplicative F →* GL₂ F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have h0 := congrArg (fun z : GL₂ F => z.val 0 0) he
  have h1 := congrArg (fun z : GL₂ F => z.val 0 1) he
  simp only [zu_matrix, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have he' : a = c := Units.ext h0
  subst c
  refine Prod.ext ?_ ?_
  · rfl
  · exact Multiplicative.toAdd.injective (mul_left_cancel₀ (M₀ := F) a.ne_zero h1)

private theorem centerSize_zu (a : Fˣ) (b : Multiplicative F) (hb : b.toAdd ≠ 0) :
    centerSize (zu (a,b)) = Nat.card (Fˣ × Multiplicative F) := by
  refine centerSize_of_embedding zu zu_injective fun k => ⟨?_, ?_⟩
  · intro hk
    have he : k.val * (zu (a,b)).val = (zu (a,b)).val * k.val := congrArg Units.val hk
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) he
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) he
    simp [zu_matrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hn := mul_ne_zero a.ne_zero hb
    have hk10 : k.val 1 0 = 0 := (mul_eq_zero.mp (show
        ((a : F) * b.toAdd) * k.val 1 0 = 0 by linear_combination -h00)).resolve_left hn
    have hdiag : k.val 0 0 = k.val 1 1 := sub_eq_zero.mp <|
      (mul_eq_zero.mp (show ((a : F) * b.toAdd) * (k.val 0 0 - k.val 1 1) = 0 by
        linear_combination h01)).resolve_left hn
    have hk00 : k.val 0 0 ≠ 0 := by
      intro hz
      exact k.det_ne_zero (by simp [Matrix.det_fin_two, hk10, hz])
    refine ⟨(Units.mk0 _ hk00, Multiplicative.ofAdd (k.val 0 1 / k.val 0 0)), ?_⟩
    apply Units.ext
    rw [zu_matrix]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hk10, ← hdiag, hk00]
    field_simp
  · rintro ⟨c, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm c]

private theorem splitT_injective : Function.Injective (splitT : Fˣ × Fˣ →* GL₂ F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  exact Prod.ext (Units.ext (congrArg (fun z : GL₂ F => z.val 0 0) he))
    (Units.ext (congrArg (fun z : GL₂ F => z.val 1 1) he))

private theorem centerSize_splitT (a b : Fˣ) (hab : a ≠ b) :
    centerSize (splitT (a,b)) = Nat.card (Fˣ × Fˣ) := by
  refine centerSize_of_embedding splitT splitT_injective fun k => ⟨?_, ?_⟩
  · intro hk
    have he : k.val * (splitT (a,b)).val = (splitT (a,b)).val * k.val := congrArg Units.val hk
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) he
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) he
    simp [splitT_matrix, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have hn : (a : F) - (b : F) ≠ 0 := sub_ne_zero.mpr (fun h => hab (Units.ext h))
    have hk01 : k.val 0 1 = 0 := (mul_eq_zero.mp (show
        ((a : F) - (b : F)) * k.val 0 1 = 0 by linear_combination -h01)).resolve_left hn
    have hk10 : k.val 1 0 = 0 := (mul_eq_zero.mp (show
        ((a : F) - (b : F)) * k.val 1 0 = 0 by linear_combination h10)).resolve_left hn
    have hdet : k.val 0 0 * k.val 1 1 ≠ 0 := by
      simpa [Matrix.det_fin_two, hk10] using k.det_ne_zero
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul hdet), Units.mk0 _ (right_ne_zero_of_mul hdet)), ?_⟩
    apply Units.ext
    rw [splitT_matrix]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hk01, hk10]
  · rintro ⟨c, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm c]

private theorem centerSize_ellipticT (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (x : Eˣ) (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    centerSize (ellipticT B x) = Nat.card Eˣ := by
  refine centerSize_of_embedding (ellipticT B) (ellipticT_injective B) fun k => ⟨?_, ?_⟩
  · intro hk
    let j : GL₂ F ≃* (Module.End F E)ˣ :=
      Units.mapEquiv (LinearMap.toMatrixAlgEquiv B).symm.toMulEquiv
    have hj (y : Eˣ) : (j (ellipticT B y)).val = Algebra.lmul F E (y : E) := by
      change (LinearMap.toMatrixAlgEquiv B).symm (Algebra.leftMulMatrix B (y : E)) = _
      exact (LinearMap.toMatrixAlgEquiv B).symm_apply_apply _
    let f : Module.End F E := (j k).val
    have hc := congrArg (fun g : GL₂ F => (j g).val) hk
    change (j (k * ellipticT B x)).val = (j (ellipticT B x * k)).val at hc
    simp only [map_mul, Units.val_mul, hj] at hc
    have hfx : f (x : E) = (x : E) * f 1 := by
      simpa [f, Module.End.mul_apply, Algebra.coe_lmul_eq_mul] using LinearMap.congr_fun hc 1
    have hne : f 1 ≠ 0 := by
      intro he
      have h1 : f (1 : E) = f 0 := by simpa using he
      exact one_ne_zero ((LinearMap.GeneralLinearGroup.toLinearEquiv (j k)).injective h1)
    let y := Units.mk0 (f 1) hne
    have hind : LinearIndependent F (![x.val, 1] : Fin 2 → E) := by
      rw [linearIndependent_fin2]
      simpa [Algebra.smul_def] using hx
    let D := basisOfLinearIndependentOfCardEqFinrank hind (by simpa using h.symm)
    have hD : ⇑D = (![x.val, 1] : Fin 2 → E) := coe_basisOfLinearIndependentOfCardEqFinrank hind _
    refine ⟨y, j.injective (Units.ext ?_)⟩
    rw [hj]
    change Algebra.lmul F E (f 1) = f
    apply D.ext
    intro i
    rw [show D i = (![x.val, 1] : Fin 2 → E) i from congrFun hD i]
    fin_cases i <;> simp [Algebra.coe_lmul_eq_mul, hfx, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm c]

private theorem zu_scalar_iff (a : Fˣ) (b : Multiplicative F) :
    (zu (a,b)).val ∈ Set.range (Matrix.scalar (Fin 2)) ↔ b.toAdd = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hl := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) hc
    simp [zu_matrix, a.ne_zero] at hl
    exact hl
  · intro hb
    exact ⟨a, by rw [zu_matrix, hb, mul_zero, ← scalarGL_matrix]; rfl⟩

private theorem splitT_scalar_iff (a b : Fˣ) :
    (splitT (a,b)).val ∈ Set.range (Matrix.scalar (Fin 2)) ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    have hl := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hc
    have hr := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) hc
    simp [splitT_matrix] at hl hr
    exact Units.ext (hl.symm.trans hr)
  · rintro rfl
    exact ⟨a, by rw [splitT_matrix, ← scalarGL_matrix]; rfl⟩

private theorem conjugateRel_scalar (a : Fˣ) (g : GL₂ F) :
    conjugateRel (scalarGL a) g ↔ g = scalarGL a := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Matrix.GeneralLinearGroup.scalar_commute] at hx
    exact mul_left_cancel hx.symm
  · rintro rfl
    exact ⟨1, by simp⟩

private theorem conjugateRel_symm {g k : GL₂ F} (h : conjugateRel g k) :
    conjugateRel k g := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x⁻¹, ?_⟩
  calc
    _ = x⁻¹ * (x * k) * x⁻¹ := by group
    _ = x⁻¹ * (g * x) * x⁻¹ := by rw [hx]
    _ = _ := by group

private theorem character_conjugateRel (V : FDRep ℂ (GL₂ F)) {g k : GL₂ F}
    (h : conjugateRel g k) : V.character g = V.character k := by
  obtain ⟨x, hx⟩ := h
  rw [eq_mul_inv_iff_mul_eq.mpr hx, FDRep.char_conj]

private theorem card_GL₂ : (Nat.card (GL₂ F) : ℂ) =
    (Nat.card F : ℂ) * ((Nat.card F : ℂ) - 1) * ((Nat.card F : ℂ) ^ 2 - 1) := by
  have hn : 1 < Nat.card F := Finite.one_lt_card
  have hle₁ : 1 ≤ Nat.card F ^ 2 := by nlinarith
  have hle₂ : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  letI := Fintype.ofFinite F
  rw [Matrix.card_GL_field, Fin.prod_univ_two, Fintype.card_eq_nat_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.cast_mul,
    Nat.cast_sub hle₁, Nat.cast_sub hle₂, Nat.cast_pow, Nat.cast_one]
  ring

private theorem isScalar {g : GL₂ F} : g.val ∈ Set.range (Matrix.scalar (Fin 2)) ↔
    ∃ a : Fˣ, g = scalarGL a := by
  constructor
  · rintro ⟨a, ha⟩
    have hne : a ≠ 0 := by
      intro hz
      exact g.det_ne_zero (by simp [← ha, hz])
    exact ⟨Units.mk0 a hne, Units.ext ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a : F), rfl⟩

private theorem splitT_parameters (a b : Fˣ) :
    (splitT (a,b)).val.trace = (a : F) + b ∧ (splitT (a,b)).val.det = (a : F) * b := by
  rw [splitT_matrix]
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]

private theorem zu_parameters (a : Fˣ) (b : Multiplicative F) :
    (zu (a,b)).val.trace = (a : F) + a ∧ (zu (a,b)).val.det = (a : F) * a := by
  rw [zu_matrix]
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]

private theorem zu_zero (a : Fˣ) : zu (a, Multiplicative.ofAdd 0) = scalarGL a := by
  change scalarGL a * Matrix.GeneralLinearGroup.upperRightHom 0 = _
  simp

private theorem splitT_diag (a : Fˣ) : splitT (a,a) = scalarGL a :=
  Units.ext (scalarGL_matrix a).symm

private theorem fieldUnit_of_range {x : Eˣ} (h : (x : E) ∈ Set.range (algebraMap F E)) :
    ∃ a : Fˣ, Units.map (algebraMap F E) a = x := by
  obtain ⟨a, ha⟩ := h
  have hn : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (ha.symm.trans (map_zero _))
  exact ⟨Units.mk0 a hn, Units.ext ha⟩

private theorem scalarGL_injective : Function.Injective (scalarGL : Fˣ →* GL₂ F) := by
  intro a b h
  apply Units.ext
  have hh := congrArg (fun g : GL₂ F => g.val 0 0) h
  simpa [scalarGL_matrix] using hh

private theorem normalForms (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (g : GL₂ F) :
    (∃ a : Fˣ, g = scalarGL a) ∨
    (∃ a : Fˣ, conjugateRel g (zu (a, Multiplicative.ofAdd 1))) ∨
    (∃ a b : Fˣ, a ≠ b ∧ conjugateRel g (splitT (a,b))) ∨
    (∃ x : Eˣ, (x : E) ^ Nat.card F ≠ x ∧ conjugateRel g (ellipticT B x)) := by
  classical
  by_cases hg : g.val ∈ Set.range (Matrix.scalar (Fin 2))
  · exact Or.inl (isScalar.mp hg)
  right
  by_cases hf : ∃ a : F, a * (g.val.trace - a) = g.val.det
  · obtain ⟨a, ha⟩ := hf
    let b := g.val.trace - a
    change a * b = g.val.det at ha
    have ht : g.val.trace = a + b := by dsimp [b]; ring
    have hne : a * b ≠ 0 := ha ▸ g.det_ne_zero
    let ua := Units.mk0 a (left_ne_zero_of_mul hne)
    let ub := Units.mk0 b (right_ne_zero_of_mul hne)
    by_cases hab : a = b
    · left
      refine ⟨ua, conjugateRel_same_parameters hg ?_ ?_ ?_⟩
      · exact fun hs => one_ne_zero ((zu_scalar_iff _ _).mp hs)
      · rw [(zu_parameters _ _).1]
        exact ht.trans (congrArg (a + ·) hab.symm)
      · rw [(zu_parameters _ _).2]
        exact ha.symm.trans (congrArg (a * ·) hab.symm)
    · right; left
      refine ⟨ua, ub, fun he => hab (congrArg Units.val he),
        conjugateRel_same_parameters hg ?_ ?_ ?_⟩
      · exact fun hs => hab (congrArg Units.val ((splitT_scalar_iff _ _).mp hs))
      · rw [(splitT_parameters _ _).1]; exact ht
      · rw [(splitT_parameters _ _).2]; exact ha.symm
  · right; right
    let x := Classical.epsilon (fun x : E =>
      x * (algebraMap F E g.val.trace - x) = algebraMap F E g.val.det)
    have hcl : matrixClass E g = .elliptic x := by
      unfold matrixClass
      dsimp only
      rw [if_neg hf]
    obtain ⟨ht, hd, hx⟩ := matrixClass_elliptic_spec h hcl
    have hn : x ≠ 0 := by intro hz; rw [hz, zero_pow (Nat.card_pos (α := F)).ne'] at hx; exact hx rfl
    refine ⟨Units.mk0 x hn, hx, conjugateRel_same_parameters hg ?_ ?_ ?_⟩
    · intro hs
      exact hx ((quadratic_frob_fixed x).mpr ((ellipticT_scalar_iff B _).mp hs))
    · rw [ellipticT_trace]; exact ht
    · rw [ellipticT_det]; exact hd

private theorem matrixClass_conjugateRel {g k : GL₂ F} (h : conjugateRel g k) :
    matrixClass E g = matrixClass E k := by
  obtain ⟨ht, hd, _⟩ := conjRel_parameters h
  obtain ⟨x, hx⟩ := h
  have hs (a : F) : g.val = Matrix.scalar _ a ↔ k.val = Matrix.scalar _ a := by
    have hm : g.val * x.val = x.val * k.val := congrArg Units.val hx
    constructor
    · intro he
      rw [he, (Matrix.scalar_commute a (fun b => mul_comm a b) x.val).eq] at hm
      have he' := congrArg (fun M => (↑x⁻¹ : Matrix (Fin 2) (Fin 2) F) * M) hm
      have hinv : (↑x⁻¹ : Matrix (Fin 2) (Fin 2) F) * x.val = 1 := by
        exact congrArg Units.val (inv_mul_cancel x)
      simpa only [← mul_assoc, hinv, one_mul] using he'.symm
    · intro he
      rw [he, ← (Matrix.scalar_commute a (fun b => mul_comm a b) x.val).eq] at hm
      have he' := congrArg (fun M => M * (↑x⁻¹ : Matrix (Fin 2) (Fin 2) F)) hm
      have hinv : x.val * (↑x⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by
        exact congrArg Units.val (mul_inv_cancel x)
      simpa only [mul_assoc, hinv, mul_one] using he'
  unfold matrixClass
  dsimp only
  rw [ht, hd]
  simp only [hs]

private def ggRow (ρ : MulChar F ℂ) (g : GL₂ F) : ℂ :=
  match matrixClass E g with
  | .scalar a => ((Nat.card F : ℂ) ^ 2 - 1) * ρ a
  | .jordan a => -ρ a
  | .split _ _ => 0
  | .elliptic _ => 0

private def restrictChar (τ : MulChar E ℂ) : MulChar F ℂ :=
  { toMonoidHom := τ.toMonoidHom.comp (algebraMap F E).toMonoidHom
    map_nonunit' := fun a ha => by
      have hz : a = 0 := by
        by_contra hn
        exact ha (isUnit_iff_ne_zero.mpr hn)
      subst a
      change τ (algebraMap F E 0) = 0
      rw [map_zero, MulChar.map_zero] }

private theorem powChar_frob (τ : MulChar E ℂ) (x : E) :
    (τ ^ Nat.card F) x = τ (x ^ Nat.card F) := by
  rw [MulChar.pow_apply' _ (Nat.card_pos (α := F)).ne', map_pow]

private theorem cuspidal_mul (h : Module.finrank F E = 2) (τ₁ τ₂ : MulChar E ℂ) (g : GL₂ F) :
    cuspidalCharacter τ₁ g * cuspidalCharacter τ₂ g =
      ggRow (E := E) (restrictChar (τ₁ * τ₂)) g -
      cuspidalCharacter (τ₁ * τ₂) g - cuspidalCharacter (τ₁ * τ₂ ^ Nat.card F) g := by
  have hfix (a : F) : (algebraMap F E a) ^ Nat.card F = algebraMap F E a :=
    (quadratic_frob_fixed _).mpr ⟨a, rfl⟩
  unfold cuspidalCharacter ggRow
  cases matrixClass E g with
  | scalar a => simp [restrictChar, MulChar.mul_apply, powChar_frob, hfix]; ring
  | jordan a => simp [restrictChar, MulChar.mul_apply, powChar_frob, hfix]
  | split a b => simp
  | elliptic x => simp [MulChar.mul_apply, powChar_frob, frob_twice h]; ring
private theorem zu_class (a : Fˣ) (b : Multiplicative F) (hb : b ≠ 1) :
    matrixClass E (zu (a,b)) = .jordan (a : F) :=
  matrixClass_jordan_spec (zu_parameters a b).1 (zu_parameters a b).2
    (fun hh => hb (Multiplicative.toAdd.injective ((zu_scalar_iff _ _).mp hh)))

private theorem splitT_class (a b : Fˣ) (hab : a ≠ b) :
    matrixClass E (splitT (a,b)) = .split (a : F) (b : F) ∨
      matrixClass E (splitT (a,b)) = .split (b : F) (a : F) :=
  matrixClass_split_spec (fun h => hab (Units.ext h)) (splitT_parameters a b).1
    (splitT_parameters a b).2

private theorem ellipticT_class (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (x : Eˣ) (hx : (x : E) ^ Nat.card F ≠ x) :
    matrixClass E (ellipticT B x) = .elliptic (x : E) ∨
      matrixClass E (ellipticT B x) = .elliptic ((x : E) ^ Nat.card F) :=
  matrixClass_elliptic_of h (ellipticT_trace B x) (ellipticT_det B x) hx

private theorem scalar_from_zu (a : Fˣ) (z : Fˣ × Multiplicative F) :
    conjugateRel (scalarGL a) (zu z) ↔ z.1 = a ∧ z.2 = 1 := by
  rcases z with ⟨c,d⟩
  rw [conjugateRel_scalar]
  change zu (c,d) = scalarGL a ↔ c = a ∧ d = 1
  rw [← zu_zero a]
  rw [zu_injective.eq_iff, Prod.mk.injEq]
  rfl

private theorem scalar_from_elliptic (B : Module.Basis (Fin 2) F E) (a : Fˣ) (x : Eˣ) :
    conjugateRel (scalarGL a) (ellipticT B x) ↔ x = Units.map (algebraMap F E) a := by
  rw [conjugateRel_scalar, ← ellipticT_algebraMap B a]
  exact (ellipticT_injective B).eq_iff

private theorem jordan_from_zu (a : Fˣ) (b : Multiplicative F) (hb : b ≠ 1)
    (z : Fˣ × Multiplicative F) :
    conjugateRel (zu (a,b)) (zu z) ↔ z.1 = a ∧ z.2 ≠ 1 := by
  rcases z with ⟨c,d⟩
  change _ ↔ c = a ∧ d ≠ 1
  constructor
  · intro hc
    have hcl := matrixClass_conjugateRel (E := F) hc
    rw [zu_class a b hb] at hcl
    by_cases hd : d = 1
    · rw [hd, show (1 : Multiplicative F) = Multiplicative.ofAdd 0 from rfl,
        zu_zero, matrixClass_scalar_spec rfl] at hcl
      contradiction
    · rw [zu_class c d hd] at hcl
      injection hcl with he
      exact ⟨Units.ext he.symm, hd⟩
  · rintro ⟨rfl, hd⟩
    apply conjugateRel_same_parameters
    · exact fun hs => hb (Multiplicative.toAdd.injective ((zu_scalar_iff _ _).mp hs))
    · exact fun hs => hd (Multiplicative.toAdd.injective ((zu_scalar_iff _ _).mp hs))
    · rw [(zu_parameters _ _).1, (zu_parameters _ _).1]
    · rw [(zu_parameters _ _).2, (zu_parameters _ _).2]

private theorem zu_class_cases (z : Fˣ × Multiplicative F) :
    matrixClass E (zu z) = .scalar (z.1 : F) ∨ matrixClass E (zu z) = .jordan (z.1 : F) := by
  rcases z with ⟨a,b⟩
  by_cases hb : b = 1
  · left
    rw [hb, show (1 : Multiplicative F) = Multiplicative.ofAdd 0 from rfl, zu_zero]
    exact matrixClass_scalar_spec rfl
  · exact Or.inr (zu_class a b hb)

private theorem ellipticT_class_cases (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (x : Eˣ) :
    (∃ a : Fˣ, x = Units.map (algebraMap F E) a ∧
      matrixClass E (ellipticT B x) = .scalar (a : F)) ∨
    ((x : E) ^ Nat.card F ≠ x ∧
      (matrixClass E (ellipticT B x) = .elliptic (x : E) ∨
       matrixClass E (ellipticT B x) = .elliptic ((x : E) ^ Nat.card F))) := by
  by_cases hx : (x : E) ^ Nat.card F = x
  · obtain ⟨a, rfl⟩ := fieldUnit_of_range ((quadratic_frob_fixed _).mp hx)
    exact Or.inl ⟨a, rfl, (ellipticT_algebraMap B a).symm ▸ matrixClass_scalar_spec rfl⟩
  · exact Or.inr ⟨hx, ellipticT_class h B x hx⟩

private theorem elliptic_from_elliptic (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (x : Eˣ) (hx : (x : E) ^ Nat.card F ≠ x) (y : Eˣ) :
    conjugateRel (ellipticT B x) (ellipticT B y) ↔ y = x ∨ y = x ^ Nat.card F := by
  constructor
  · intro hc
    obtain ⟨ht, hd, _⟩ := conjRel_parameters hc
    simp only [ellipticT_trace, ellipticT_det] at ht hd
    have hx' : (x : E) * (algebraMap F E (Algebra.trace F E x) - x) =
        algebraMap F E (Algebra.norm F (x : E)) := by
      rw [trace_quadratic h, add_sub_cancel_left, norm_quadratic h]
    have hy' : (y : E) * (algebraMap F E (Algebra.trace F E x) - y) =
        algebraMap F E (Algebra.norm F (x : E)) := by
      rw [ht, hd, trace_quadratic h, add_sub_cancel_left, norm_quadratic h]
    have hh := quadratic_roots hx' hy'
    rw [trace_quadratic h, add_sub_cancel_left] at hh
    exact hh.imp Units.ext Units.ext
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · apply conjugateRel_same_parameters
      · exact fun hs => hx ((quadratic_frob_fixed _).mpr ((ellipticT_scalar_iff _ _).mp hs))
      · intro hs
        have hh := (quadratic_frob_fixed _).mpr ((ellipticT_scalar_iff _ _).mp hs)
        change ((x : E) ^ Nat.card F) ^ Nat.card F = (x : E) ^ Nat.card F at hh
        rw [frob_twice h] at hh
        exact hx hh.symm
      · rw [ellipticT_trace, ellipticT_trace]
        apply (algebraMap F E).injective
        rw [trace_quadratic h, trace_quadratic h]
        change (x : E) + (x : E) ^ Nat.card F = (x : E) ^ Nat.card F +
          ((x : E) ^ Nat.card F) ^ Nat.card F
        rw [frob_twice h, add_comm]
      · rw [ellipticT_det, ellipticT_det]
        apply (algebraMap F E).injective
        rw [norm_quadratic h, norm_quadratic h]
        change (x : E) * (x : E) ^ Nat.card F = (x : E) ^ Nat.card F *
          ((x : E) ^ Nat.card F) ^ Nat.card F
        rw [frob_twice h, mul_comm]

private theorem sum_two_points {H : Type*} [Fintype H] [DecidableEq H] {a b : H}
    (hab : a ≠ b) (f : H → ℂ) :
    (∑ x : H, if x = a ∨ x = b then f x else 0) = f a + f b := by
  have he (x : H) : (if x = a ∨ x = b then f x else 0) =
      (if x = a then f x else 0) + (if x = b then f x else 0) := by
    by_cases ha : x = a
    · subst x; simp [hab]
    · simp [ha]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

section Evaluate

variable [Fintype F] [Fintype E] [Fintype (GL₂ F)]

private def zuTheta (ρ : MulChar F ℂ) (ψ : AddChar F ℂ) : Fˣ × Multiplicative F →* ℂˣ :=
  ρ.toUnitHom.comp (MonoidHom.fst _ _) * ψ.toMonoidHom.toHomUnits.comp (MonoidHom.snd _ _)

private theorem zuTheta_apply (ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (z : Fˣ × Multiplicative F) :
    (zuTheta ρ ψ z : ℂ) = ρ (z.1 : F) * ψ z.2.toAdd := by
  change (ρ.toUnitHom z.1 : ℂ) * ψ z.2.toAdd = _
  rw [MulChar.coe_toUnitHom]

private theorem ind_formula {H : Type*} [Group H] [Fintype H]
    (ι : H →* GL₂ F) (θ : H →* ℂˣ) (g : GL₂ F) :
    (ind ι θ).character g = (centerSize g : ℂ) / (Nat.card H : ℂ) *
      ∑ z : H, if conjugateRel g (ι z) then (θ z : ℂ) else 0 := by
  classical
  rw [ind_character, inducedLine_character_conjugacy, Fintype.card_eq_nat_card]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : conjugateRel g (ι z)
  · exact (if_pos hz).trans (if_pos hz).symm
  · exact (if_neg hz).trans (if_neg hz).symm

private theorem card_zu : (Nat.card (Fˣ × Multiplicative F) : ℂ) =
    ((Nat.card F : ℂ) - 1) * (Nat.card F : ℂ) := by
  rw [Nat.card_prod, show Nat.card (Multiplicative F) = Nat.card F from rfl, Nat.card_units,
    Nat.cast_mul, Nat.cast_sub Nat.card_pos]
  norm_num

private theorem card_elliptic (h : Module.finrank F E = 2) : (Nat.card Eˣ : ℂ) =
    (Nat.card F : ℂ) ^ 2 - 1 := by
  rw [Nat.card_units, Nat.cast_sub Nat.card_pos, Module.natCard_eq_pow_finrank (K := F), h]
  norm_num

private theorem q_ne_one : (Nat.card F : ℂ) - 1 ≠ 0 := by
  exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (Finite.one_lt_card (α := F))))

private theorem q_sq_ne_one : (Nat.card F : ℂ) ^ 2 - 1 ≠ 0 := by
  have hn : 1 < Nat.card F := Finite.one_lt_card
  exact sub_ne_zero.mpr (by exact_mod_cast (show Nat.card F ^ 2 ≠ 1 by nlinarith))

private theorem gg_scalar (ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (a : Fˣ) :
    (ind zu (zuTheta ρ ψ)).character (scalarGL a) =
      ((Nat.card F : ℂ) ^ 2 - 1) * ρ (a : F) := by
  classical
  rw [ind_formula, centerSize_scalar, card_GL₂, card_zu]
  have he (z : Fˣ × Multiplicative F) : conjugateRel (scalarGL a) (zu z) ↔ z = (a,1) :=
    (scalar_from_zu a z).trans ((Prod.ext_iff (x := z) (y := (a, 1))).symm)
  simp_rw [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, zuTheta_apply]
  change _ * (ρ (a : F) * ψ 0) = _
  rw [AddChar.map_zero_eq_one, mul_one]
  have hn : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn' := q_ne_one (F := F)
  field_simp
  <;> ring

private theorem gg_jordan (ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (a : Fˣ) (b : Multiplicative F) (hb : b ≠ 1) :
    (ind zu (zuTheta ρ ψ)).character (zu (a,b)) = -ρ (a : F) := by
  classical
  rw [ind_formula, centerSize_zu a b (fun he => hb (Multiplicative.toAdd.injective he)),
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  simp_rw [jordan_from_zu a b hb, zuTheta_apply]
  rw [Fintype.sum_prod_type]
  have hs (c : Fˣ) : (∑ d : Multiplicative F,
      if c = a ∧ d ≠ 1 then ρ (c : F) * ψ d.toAdd else 0) =
      if c = a then ρ (a : F) * (∑ d : Multiplicative F, if d ≠ 1 then ψ d.toAdd else 0) else 0 := by
    by_cases hc : c = a
    · subst c
      simp_rw [true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero]
    · simp [hc]
  simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hz : (∑ d : Multiplicative F, ψ d.toAdd) = 0 := by
    rw [Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative F ≃ F) _ ψ (fun _ => rfl)]
    exact AddChar.sum_eq_zero_of_ne_one hψ
  have he (d : Multiplicative F) : (if d ≠ 1 then ψ d.toAdd else 0) =
      ψ d.toAdd - (if d = 1 then ψ d.toAdd else 0) := by split_ifs <;> simp_all
  simp_rw [he]
  simp [Finset.sum_sub_distrib, hz, show (1 : Multiplicative F).toAdd = 0 from rfl]

private theorem zu_jordan_ne_one : (Multiplicative.ofAdd (1 : F) : Multiplicative F) ≠ 1 :=
  fun he => one_ne_zero (congrArg Multiplicative.toAdd he)

private theorem gg_character (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL₂ F) :
    (ind zu (zuTheta ρ ψ)).character g = ggRow (E := E) ρ g := by
  classical
  rcases normalForms h B g with ⟨a,rfl⟩ | ⟨a,hg⟩ | ⟨a,b,hab,hg⟩ | ⟨x,hx,hg⟩
  · rw [ggRow, matrixClass_scalar_spec rfl, gg_scalar]
  · rw [character_conjugateRel _ hg, ggRow, matrixClass_conjugateRel hg,
      zu_class _ _ zu_jordan_ne_one, gg_jordan _ _ hψ _ _ zu_jordan_ne_one]
  · rw [character_conjugateRel _ hg, ind_formula, ggRow, matrixClass_conjugateRel hg]
    rcases splitT_class (E := E) a b hab with hc | hc <;> rw [hc] <;>
      have hn (z : Fˣ × Multiplicative F) : ¬ conjugateRel (splitT (a,b)) (zu z) := by
        intro he
        have hh := matrixClass_conjugateRel (E := E) he
        rcases zu_class_cases (E := E) z with hz | hz <;> rw [hc,hz] at hh <;> contradiction
    all_goals simp [hn]
  · rw [character_conjugateRel _ hg, ind_formula, ggRow, matrixClass_conjugateRel hg]
    rcases ellipticT_class h B x hx with hc | hc <;> rw [hc] <;>
      have hn (z : Fˣ × Multiplicative F) : ¬ conjugateRel (ellipticT B x) (zu z) := by
        intro he
        have hh := matrixClass_conjugateRel (E := E) he
        rcases zu_class_cases (E := E) z with hz | hz <;> rw [hc,hz] at hh <;> contradiction
    all_goals simp [hn]

private theorem cuspidal_virtual (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (τ : MulChar E ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL₂ F) :
    cuspidalCharacter τ g = (ind zu (zuTheta (restrictChar τ) ψ)).character g -
      (ind (ellipticT B) τ.toUnitHom).character g := by
  classical
  rw [gg_character h B _ _ hψ]
  rcases normalForms h B g with ⟨a,rfl⟩ | ⟨a,hg⟩ | ⟨a,b,hab,hg⟩ | ⟨x,hx,hg⟩
  · rw [cuspidalCharacter, ggRow, matrixClass_scalar_spec rfl, ind_formula, centerSize_scalar,
      card_GL₂, card_elliptic h]
    simp_rw [scalar_from_elliptic, Finset.sum_ite_eq', Finset.mem_univ, if_true, MulChar.coe_toUnitHom]
    change _ * τ (algebraMap F E (a : F)) = _ * τ (algebraMap F E (a : F)) -
      (_ / _) * τ (algebraMap F E (a : F))
    have hn := q_sq_ne_one (F := F)
    field_simp
    <;> ring
  · rw [character_conjugateRel _ hg, ind_formula, cuspidalCharacter, ggRow,
      matrixClass_conjugateRel hg, zu_class _ _ zu_jordan_ne_one]
    have hn (z : Eˣ) : ¬ conjugateRel (zu (a, Multiplicative.ofAdd 1)) (ellipticT B z) := by
      intro he
      have hh := matrixClass_conjugateRel (E := E) he
      rw [zu_class _ _ zu_jordan_ne_one] at hh
      rcases ellipticT_class_cases h B z with ⟨_, _, hz⟩ | ⟨_, hz | hz⟩ <;>
        rw [hz] at hh <;> contradiction
    simp [hn, restrictChar]
  · rw [character_conjugateRel _ hg, ind_formula, cuspidalCharacter, ggRow, matrixClass_conjugateRel hg]
    rcases splitT_class (E := E) a b hab with hc | hc <;> rw [hc] <;>
      have hn (z : Eˣ) : ¬ conjugateRel (splitT (a,b)) (ellipticT B z) := by
        intro he
        have hh := matrixClass_conjugateRel (E := E) he
        rcases ellipticT_class_cases h B z with ⟨_, _, hz⟩ | ⟨_, hz | hz⟩ <;>
          rw [hc,hz] at hh <;> contradiction
    all_goals simp [hn]
  · rw [character_conjugateRel _ hg, ind_formula,
      centerSize_ellipticT h B x (fun he => hx ((quadratic_frob_fixed _).mpr he)),
      div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    simp_rw [elliptic_from_elliptic h B x hx, MulChar.coe_toUnitHom]
    rw [sum_two_points (fun he => hx (congrArg Units.val he).symm)]
    rw [cuspidalCharacter, ggRow, matrixClass_conjugateRel hg]
    rcases ellipticT_class h B x hx with hc | hc <;> rw [hc] <;>
      simp only [zero_sub, Units.val_pow_eq_pow_val, frob_twice h, add_comm]

private theorem restrictChar_apply (τ : MulChar E ℂ) (a : F) :
    restrictChar τ a = τ (algebraMap F E a) := rfl

private theorem additive_sum (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑ d : Multiplicative F, ψ d.toAdd) = 0 := by
  rw [Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative F ≃ F) _ ψ (fun _ => rfl)]
  exact AddChar.sum_eq_zero_of_ne_one hψ

private theorem unit_sum_pair {K : Type*} [Field K] [Fintype K] (χ θ : MulChar K ℂ) :
    (∑ x : Kˣ, χ ((x : K)⁻¹) * θ (x : K)) =
      if χ = θ then (Nat.card Kˣ : ℂ) else 0 := by
  classical
  have he (x : Kˣ) : χ ((x : K)⁻¹) * θ (x : K) = (χ⁻¹ * θ) (x : K) := by
    rw [MulChar.mul_apply, MulChar.inv_apply']
  simp_rw [he]
  split_ifs with h
  · subst θ
    simp only [inv_mul_cancel, MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
  · have hn : χ⁻¹ * θ ≠ 1 := by
      intro hz
      apply h
      simpa [mul_assoc] using congrArg (χ * ·) hz |>.symm
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hn
    let S := ∑ x : Kˣ, (χ⁻¹ * θ) (x : K)
    have hs : S = (χ⁻¹ * θ) (a : K) * S := by
      unfold S
      rw [Finset.mul_sum]
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun x => by
        change (χ⁻¹ * θ) (a : K) * (χ⁻¹ * θ) (x : K) = (χ⁻¹ * θ) (((a * x : Kˣ) : K))
        rw [Units.val_mul, map_mul])
    change S = 0
    have hh : ((χ⁻¹ * θ) (a : K) - 1) * S = 0 := by linear_combination -hs
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ha)

private theorem card_units_cast {K : Type*} [Field K] [Finite K] :
    (Nat.card Kˣ : ℂ) = (Nat.card K : ℂ) - 1 := by
  rw [Nat.card_units, Nat.cast_sub Nat.card_pos, Nat.cast_one]

private theorem cuspidal_conj (τ : MulChar E ℂ) (x g : GL₂ F) :
    cuspidalCharacter τ (x * g * x⁻¹) = cuspidalCharacter τ g := by
  unfold cuspidalCharacter
  rw [matrixClass_conjugateRel (show conjugateRel (x * g * x⁻¹) g from ⟨x, by group⟩)]

private theorem cuspidal_on_zu (τ : MulChar E ℂ) (z : Fˣ × Multiplicative F) :
    cuspidalCharacter τ (zu z) =
      (if z.2 = 1 then (Nat.card F : ℂ) - 1 else -1) * restrictChar τ (z.1 : F) := by
  rcases z with ⟨a,b⟩
  by_cases hb : b = 1
  · subst b
    rw [show (1 : Multiplicative F) = Multiplicative.ofAdd 0 from rfl, zu_zero]
    simp [cuspidalCharacter, matrixClass_scalar_spec (g := scalarGL a) rfl, restrictChar_apply]
  · simp [cuspidalCharacter, zu_class a b hb, hb, restrictChar_apply]

private theorem charPair_cusp_gg (τ : MulChar E ℂ) (ρ : MulChar F ℂ)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (cuspidalCharacter τ) (ind zu (zuTheta ρ ψ)).character =
      if restrictChar τ = ρ then 1 else 0 := by
  classical
  rw [charPair_ind _ _ _ (cuspidal_conj τ), Fintype.card_eq_nat_card, card_zu]
  simp_rw [← map_inv (zu (F := F)), cuspidal_on_zu, zuTheta_apply]
  rw [Fintype.sum_prod_type]
  have hval (a : Fˣ) (b : Multiplicative F) :
      ((if (b⁻¹ : Multiplicative F) = 1 then (Nat.card F : ℂ) - 1 else -1) *
          restrictChar τ ((a : F)⁻¹)) * (ρ (a : F) * ψ b.toAdd) =
        (restrictChar τ ((a : F)⁻¹) * ρ (a : F)) *
          (((if b = 1 then (Nat.card F : ℂ) else 0) - 1) * ψ b.toAdd) := by
    simp only [inv_eq_one]
    split_ifs <;> ring
  have hfst (a : Fˣ) (b : Multiplicative F) : ((a,b)⁻¹).1 = a⁻¹ := rfl
  have hsnd (a : Fˣ) (b : Multiplicative F) : ((a,b)⁻¹).2 = b⁻¹ := rfl
  simp only [hfst, hsnd, Units.val_inv_eq_inv_val]
  simp_rw [hval, ← Finset.mul_sum]
  have hs : (∑ b : Multiplicative F,
      ((if b = 1 then (Nat.card F : ℂ) else 0) - 1) * ψ b.toAdd) = (Nat.card F : ℂ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
    have hz := additive_sum ψ hψ
    rw [hz, sub_zero]
    simp [ite_mul, show (1 : Multiplicative F).toAdd = 0 from rfl]
  rw [hs, ← Finset.sum_mul, unit_sum_pair, card_units_cast]
  have hn : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn' := q_ne_one (F := F)
  split_ifs <;> field_simp <;> simp

private def centralUnits : Fˣ →* Eˣ := Units.map (algebraMap F E)

private theorem centralUnits_injective : Function.Injective (centralUnits : Fˣ →* Eˣ) := by
  intro a b he
  exact Units.ext ((algebraMap F E).injective (congrArg Units.val he))

private theorem cuspidal_on_ellipticT (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (τ : MulChar E ℂ) (x : Eˣ) :
    cuspidalCharacter τ (ellipticT B x) =
      -(τ (x : E) + (τ ^ Nat.card F) (x : E)) +
        if (x : Eˣ) ∈ Set.range (centralUnits : Fˣ →* Eˣ) then
          ((Nat.card F : ℂ) + 1) * τ (x : E) else 0 := by
  classical
  rcases ellipticT_class_cases h B x with ⟨a,hxa,hc⟩ | ⟨hx,hc⟩
  · have hm : x ∈ Set.range (centralUnits : Fˣ →* Eˣ) := ⟨a, hxa.symm⟩
    have hfix : (x : E) ^ Nat.card F = x :=
      (quadratic_frob_fixed _).mpr ⟨(a : F), (congrArg Units.val hxa).symm⟩
    rw [cuspidalCharacter,hc,if_pos hm,powChar_frob,hfix]
    change _ * τ (algebraMap F E (a : F)) = _
    rw [show algebraMap F E (a : F) = (x : E) from (congrArg Units.val hxa).symm]
    ring
  · have hm : x ∉ Set.range (centralUnits : Fˣ →* Eˣ) := fun ⟨a, ha⟩ =>
      hx ((quadratic_frob_fixed _).mpr ⟨(a : F), congrArg Units.val ha⟩)
    rw [if_neg hm, add_zero, cuspidalCharacter, powChar_frob]
    rcases hc with hc | hc <;> rw [hc] <;> simp only [frob_twice h, add_comm]

private theorem centralUnits_inv (x : Eˣ) :
    x⁻¹ ∈ Set.range (centralUnits : Fˣ →* Eˣ) ↔ x ∈ Set.range (centralUnits : Fˣ →* Eˣ) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, (map_inv _ _).trans (by rw [ha, inv_inv])⟩
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, (map_inv _ _).trans (by rw [ha])⟩

set_option maxHeartbeats 400000 in
private theorem charPair_cusp_elliptic (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (τ σ : MulChar E ℂ) :
    charPair (cuspidalCharacter τ) (ind (ellipticT B) σ.toUnitHom).character =
      (if restrictChar (F := F) τ = restrictChar σ then 1 else 0) -
        (if τ = σ then 1 else 0) - (if τ ^ Nat.card F = σ then 1 else 0) := by
  classical
  rw [charPair_ind _ _ _ (cuspidal_conj τ), Fintype.card_eq_nat_card]
  simp_rw [← map_inv (ellipticT B), cuspidal_on_ellipticT h B, centralUnits_inv (F := F), MulChar.coe_toUnitHom]
  simp only [Units.val_inv_eq_inv_val]
  have hr : (∑ x : Eˣ, (-(τ ((x : E)⁻¹) + (τ ^ Nat.card F) ((x : E)⁻¹)) +
      if x ∈ Set.range (centralUnits : Fˣ →* Eˣ) then ((Nat.card F : ℂ) + 1) * τ ((x : E)⁻¹) else 0) *
      σ (x : E)) =
      -(∑ x : Eˣ, τ ((x : E)⁻¹) * σ (x : E)) -
        (∑ x : Eˣ, (τ ^ Nat.card F) ((x : E)⁻¹) * σ (x : E)) +
        (((Nat.card F : ℂ) + 1) * ∑ a : Fˣ, restrictChar τ ((a : F)⁻¹) * restrictChar σ (a : F)) := by
    let f : Eˣ → ℂ := fun x => ((Nat.card F : ℂ) + 1) * τ ((x : E)⁻¹) * σ (x : E)
    have he : (∑ x : Eˣ, if x ∈ Set.range (centralUnits : Fˣ →* Eˣ) then f x else 0) =
        ((Nat.card F : ℂ) + 1) * ∑ a : Fˣ, restrictChar τ ((a : F)⁻¹) * restrictChar σ (a : F) := by
      rw [← Finset.sum_filter]
      rw [show Finset.univ.filter (· ∈ Set.range (centralUnits : Fˣ →* Eˣ)) =
        Finset.univ.image (centralUnits : Fˣ → Eˣ) from by ext; simp [Set.mem_range]]
      rw [Finset.sum_image (fun a _ b _ h => centralUnits_injective h), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [f]
      rw [mul_assoc, restrictChar_apply, restrictChar_apply, map_inv₀ (algebraMap F E)]
      rfl
    have hp (x : Eˣ) : (-(τ ((x : E)⁻¹) + (τ ^ Nat.card F) ((x : E)⁻¹)) +
        if x ∈ Set.range (centralUnits : Fˣ →* Eˣ) then ((Nat.card F : ℂ) + 1) * τ ((x : E)⁻¹) else 0) *
        σ (x : E) = -(τ ((x : E)⁻¹) * σ (x : E)) - (τ ^ Nat.card F) ((x : E)⁻¹) * σ (x : E) +
        if x ∈ Set.range (centralUnits : Fˣ →* Eˣ) then f x else 0 := by
      dsimp only [f]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun x _ => hp x)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, he]
  rw [hr, unit_sum_pair, unit_sum_pair, unit_sum_pair, card_units_cast (K := F), card_elliptic h]
  have hn := q_sq_ne_one (F := F)
  split_ifs <;> field_simp <;> ring

private theorem cuspidal_pair (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (τ σ : MulChar E ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (cuspidalCharacter (F := F) τ) (cuspidalCharacter σ) =
      (if τ = σ then 1 else 0) + (if τ ^ Nat.card F = σ then 1 else 0) := by
  classical
  have he : charPair (cuspidalCharacter (F := F) τ) (cuspidalCharacter σ) =
      charPair (cuspidalCharacter τ) (ind zu (zuTheta (restrictChar σ) ψ)).character -
      charPair (cuspidalCharacter τ) (ind (ellipticT B) σ.toUnitHom).character := by
    unfold charPair
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (fun z : ℂ => (Nat.card (GL₂ F) : ℂ)⁻¹ * z)
    exact Finset.sum_congr rfl fun g _ => by rw [cuspidal_virtual h B σ ψ hψ g, mul_sub]
  rw [he, charPair_cusp_gg τ _ ψ hψ, charPair_cusp_elliptic h B]
  ring

private theorem cuspidal_norm_one (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (τ : MulChar E ℂ) (hτ : τ ^ Nat.card F ≠ τ)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (cuspidalCharacter (F := F) τ) (cuspidalCharacter τ) = 1 := by
  rw [cuspidal_pair h B τ τ ψ hψ, if_pos rfl, if_neg hτ, add_zero]

private def splitTheta (α β : MulChar F ℂ) : Fˣ × Fˣ →* ℂˣ :=
  α.toUnitHom.comp (MonoidHom.fst _ _) * β.toUnitHom.comp (MonoidHom.snd _ _)

private theorem splitTheta_apply (α β : MulChar F ℂ) (c : Fˣ × Fˣ) :
    (splitTheta α β c : ℂ) = α (c.1 : F) * β (c.2 : F) := by
  change (α.toUnitHom c.1 : ℂ) * (β.toUnitHom c.2 : ℂ) = _
  rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom]

private theorem splitT_class_cases (c : Fˣ × Fˣ) :
    matrixClass E (splitT c) = .scalar (c.1 : F) ∨
      matrixClass E (splitT c) = .split (c.1 : F) (c.2 : F) ∨
      matrixClass E (splitT c) = .split (c.2 : F) (c.1 : F) := by
  rcases c with ⟨a,b⟩
  by_cases hab : a = b
  · subst b
    exact Or.inl (by rw [splitT_diag]; exact matrixClass_scalar_spec rfl)
  · exact Or.inr (splitT_class a b hab)

private theorem split_from_split (a b : Fˣ) (hab : a ≠ b) (z : Fˣ × Fˣ) :
    conjugateRel (splitT (a,b)) (splitT z) ↔ z = (a,b) ∨ z = (b,a) := by
  constructor
  · intro he
    have hcl := matrixClass_conjugateRel (E := F) he
    rcases z with ⟨c,d⟩
    rcases splitT_class (E := F) a b hab with hc | hc <;>
      rcases splitT_class_cases (E := F) (c,d) with hz | hz | hz <;>
      rw [hc,hz] at hcl
    all_goals first | contradiction | injection hcl with h1 h2
    all_goals first
      | exact Or.inl (Prod.ext (Units.ext h1.symm) (Units.ext h2.symm))
      | exact Or.inl (Prod.ext (Units.ext h2.symm) (Units.ext h1.symm))
      | exact Or.inr (Prod.ext (Units.ext h1.symm) (Units.ext h2.symm))
      | exact Or.inr (Prod.ext (Units.ext h2.symm) (Units.ext h1.symm))
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · apply conjugateRel_same_parameters
      · exact fun hs => hab ((splitT_scalar_iff _ _).mp hs)
      · exact fun hs => hab ((splitT_scalar_iff _ _).mp hs).symm
      · rw [(splitT_parameters a b).1, (splitT_parameters b a).1, add_comm]
      · rw [(splitT_parameters a b).2, (splitT_parameters b a).2, mul_comm]

private theorem card_split : (Nat.card (Fˣ × Fˣ) : ℂ) = ((Nat.card F : ℂ) - 1) ^ 2 := by
  rw [Nat.card_prod, Nat.cast_mul, card_units_cast, pow_two]

private theorem principal_virtual (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (α β : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL₂ F) :
    principalCharacter E α β g = (ind splitT (splitTheta α β)).character g -
      (ind zu (zuTheta (α * β) ψ)).character g := by
  classical
  rw [gg_character h B _ _ hψ]
  rcases normalForms h B g with ⟨a,rfl⟩ | ⟨a,hg⟩ | ⟨a,b,hab,hg⟩ | ⟨x,hx,hg⟩
  · rw [principalCharacter, ggRow, matrixClass_scalar_spec rfl, ind_formula,
      centerSize_scalar, card_GL₂, card_split]
    have he (z : Fˣ × Fˣ) : conjugateRel (scalarGL a) (splitT z) ↔ z = (a,a) := by
      rw [conjugateRel_scalar, ← splitT_diag a, splitT_injective.eq_iff]
    simp_rw [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, splitTheta_apply, MulChar.mul_apply]
    have hn := q_ne_one (F := F)
    field_simp <;> ring
  · rw [character_conjugateRel _ hg, ind_formula, principalCharacter, ggRow,
      matrixClass_conjugateRel hg, zu_class _ _ zu_jordan_ne_one]
    have hn (z : Fˣ × Fˣ) : ¬ conjugateRel (zu (a, Multiplicative.ofAdd 1)) (splitT z) := by
      intro he
      have hh := matrixClass_conjugateRel (E := E) he
      rw [zu_class _ _ zu_jordan_ne_one] at hh
      rcases splitT_class_cases (E := E) z with hz | hz | hz <;> rw [hz] at hh <;> contradiction
    simp [hn, MulChar.mul_apply]
  · rw [character_conjugateRel _ hg, ind_formula, principalCharacter, ggRow,
      matrixClass_conjugateRel hg, centerSize_splitT a b hab,
      div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    simp_rw [split_from_split a b hab]
    rw [sum_two_points (fun he => hab (congrArg Prod.fst he)), splitTheta_apply, splitTheta_apply]
    rcases splitT_class (E := E) a b hab with hc | hc <;> rw [hc, sub_zero] <;> ring
  · rw [character_conjugateRel _ hg, ind_formula, principalCharacter, ggRow,
      matrixClass_conjugateRel hg]
    rcases ellipticT_class h B x hx with hc | hc <;> rw [hc] <;>
      have hn (z : Fˣ × Fˣ) : ¬ conjugateRel (ellipticT B x) (splitT z) := by
        intro he
        have hh := matrixClass_conjugateRel (E := E) he
        rcases splitT_class_cases (E := E) z with hz | hz | hz <;> rw [hc,hz] at hh <;> contradiction
    all_goals simp [hn]

private def normChar (α : MulChar F ℂ) : MulChar E ℂ :=
  MulChar.ofUnitHom (α.toUnitHom.comp (Units.map (Algebra.norm F (S := E))))

private theorem normChar_apply (α : MulChar F ℂ) (x : E) : normChar α x = α (Algebra.norm F x) := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, Algebra.norm_zero, MulChar.map_zero]
  · let a := Units.mk0 x hx
    change normChar α (a : E) = _
    rw [normChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
    rfl

private theorem normChar_frob (h : Module.finrank F E = 2) (α : MulChar F ℂ) :
    normChar (E := E) α ^ Nat.card F = normChar α := by
  ext x
  rw [powChar_frob, normChar_apply, normChar_apply]
  congr 1
  apply (algebraMap F E).injective
  rw [norm_quadratic h, norm_quadratic h, frob_twice h, mul_comm]

private theorem factors_norm (σ : MulChar E ℂ) (hσ : σ ^ Nat.card F = σ) :
    ∃ α : MulChar F ℂ, σ = normChar α := by
  let n : Eˣ →* Fˣ := Units.map (Algebra.norm F (S := E))
  have hn : Function.Surjective n := FiniteField.unitsMap_norm_surjective F E
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hgen (b : Fˣ) : b ∈ Subgroup.zpowers (n a) := by
    obtain ⟨x,rfl⟩ := hn b
    obtain ⟨i, hi⟩ := ha x
    exact ⟨i, (map_zpow n a i).symm.trans (congrArg n hi)⟩
  have hord : orderOf (n a) = Nat.card F - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hgen).trans (Nat.card_units F)
  have hpow : σ.toUnitHom a ^ (Nat.card F - 1) = 1 := by
    have he := congrArg (fun χ : MulChar E ℂ => χ (a : E)) hσ
    rw [MulChar.pow_apply_coe] at he
    apply Units.ext
    change (σ (a : E)) ^ (Nat.card F - 1) = 1
    have hne : σ (a : E) ≠ 0 := by
      rw [← MulChar.coe_toUnitHom σ]
      exact (σ.toUnitHom a).ne_zero
    apply mul_right_cancel₀ hne
    rwa [← pow_succ, Nat.sub_add_cancel Nat.card_pos, one_mul]
  have hk : n.ker ≤ σ.toUnitHom.ker := by
    intro x hx
    obtain ⟨i, rfl⟩ := ha x
    have hi : (orderOf (n a) : ℤ) ∣ i := by
      rw [orderOf_dvd_iff_zpow_eq_one, ← map_zpow]
      exact MonoidHom.mem_ker.mp hx
    rw [hord] at hi
    obtain ⟨j, rfl⟩ := hi
    apply MonoidHom.mem_ker.mpr
    rw [map_zpow, zpow_mul, zpow_natCast, hpow, one_zpow]
  let φ := n.liftOfSurjective hn ⟨σ.toUnitHom, hk⟩
  refine ⟨MulChar.ofUnitHom φ, ?_⟩
  ext x
  rw [normChar_apply, ← MulChar.coe_toUnitHom σ,
    show Algebra.norm F (x : E) = (n x : F) from rfl, MulChar.ofUnitHom_coe]
  congr 1
  unfold φ MonoidHom.liftOfSurjective
  symm
  apply MonoidHom.liftOfRightInverse_comp_apply

private theorem scalarGL_det (a : Fˣ) : (scalarGL a).val.det = (a : F) ^ 2 := by
  rw [scalarGL_matrix]
  simp [Matrix.det_fin_two, pow_two]

private theorem principal_repeated (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (α : MulChar F ℂ) (g : GL₂ F) :
    principalCharacter E α α g = detCharacter α g + steinbergCharacter E α g := by
  unfold principalCharacter steinbergCharacter detCharacter
  rcases normalForms h B g with ⟨a,rfl⟩ | ⟨a,hg⟩ | ⟨a,b,hab,hg⟩ | ⟨x,hx,hg⟩
  · rw [matrixClass_scalar_spec rfl, scalarGL_det, map_pow]
    ring
  · rw [matrixClass_conjugateRel hg, zu_class _ _ zu_jordan_ne_one,
      (conjRel_parameters hg).2.1, (zu_parameters _ _).2, map_mul]
    ring
  · rw [matrixClass_conjugateRel hg, (conjRel_parameters hg).2.1, (splitT_parameters _ _).2, map_mul]
    rcases splitT_class (E := E) a b hab with hc | hc <;> rw [hc] <;> ring
  · rw [matrixClass_conjugateRel hg]
    rcases ellipticT_class h B x hx with hc | hc <;> rw [hc] <;> ring

private theorem cuspidal_normChar (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (α : MulChar F ℂ) (g : GL₂ F) :
    cuspidalCharacter (normChar (E := E) α) g = steinbergCharacter E α g - detCharacter α g := by
  unfold cuspidalCharacter steinbergCharacter detCharacter
  rcases normalForms h B g with ⟨a,rfl⟩ | ⟨a,hg⟩ | ⟨a,b,hab,hg⟩ | ⟨x,hx,hg⟩
  · rw [matrixClass_scalar_spec rfl, scalarGL_det]
    dsimp only
    rw [normChar_apply, Algebra.norm_algebraMap, h]
    ring
  · rw [matrixClass_conjugateRel hg, zu_class _ _ zu_jordan_ne_one,
      (conjRel_parameters hg).2.1, (zu_parameters _ _).2]
    dsimp only
    rw [normChar_apply, Algebra.norm_algebraMap, h, pow_two]
    ring
  · rw [matrixClass_conjugateRel hg]
    rcases splitT_class (E := E) a b hab with hc | hc <;> rw [hc] <;> ring
  · rw [matrixClass_conjugateRel hg, (conjRel_parameters hg).2.1, ellipticT_det]
    have hf (y : E) : normChar α (y ^ Nat.card F) = normChar α y := by
      rw [← powChar_frob, normChar_frob h α]
    rcases ellipticT_class h B x hx with hc | hc <;> rw [hc] <;> dsimp only <;>
      simp only [hf]
    all_goals rw [normChar_apply] <;> ring

private theorem gg_pair_of_zu (f : GL₂ F → ℂ)
    (hf : ∀ x g : GL₂ F, f (x * g * x⁻¹) = f g)
    (χ ρ : MulChar F ℂ) (A C : ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hz : ∀ (a : Fˣ) (b : Multiplicative F),
      f (zu (a,b)) = (if b = 1 then A else C) * χ (a : F)) :
    charPair f (ind zu (zuTheta ρ ψ)).character =
      if χ = ρ then (A - C) / (Nat.card F : ℂ) else 0 := by
  classical
  rw [charPair_ind _ _ _ hf, Fintype.card_eq_nat_card, card_zu]
  rw [Fintype.sum_prod_type]
  simp only [← map_inv (zu (F := F)), Prod.inv_mk, hz, inv_eq_one, Units.val_inv_eq_inv_val,
    zuTheta_apply, Prod.fst, Prod.snd]
  have hv (a : Fˣ) (b : Multiplicative F) :
      ((if b = 1 then A else C) * χ ((a : F)⁻¹)) * (ρ (a : F) * ψ b.toAdd) =
      (χ ((a : F)⁻¹) * ρ (a : F)) * (((if b = 1 then A - C else 0) + C) * ψ b.toAdd) := by
    split_ifs <;> ring
  simp_rw [hv, ← Finset.mul_sum]
  have hs : (∑ b : Multiplicative F, ((if b = 1 then A - C else 0) + C) * ψ b.toAdd) = A - C := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, additive_sum ψ hψ, mul_zero,
      add_zero, ite_mul, zero_mul]
    simp [show (1 : Multiplicative F).toAdd = 0 from rfl]
  rw [hs, ← Finset.sum_mul, unit_sum_pair, card_units_cast]
  have hq : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn := q_ne_one (F := F)
  split_ifs <;> field_simp <;> ring

private theorem principal_conj (α β : MulChar F ℂ) (x g : GL₂ F) :
    principalCharacter E α β (x * g * x⁻¹) = principalCharacter E α β g := by
  unfold principalCharacter
  rw [matrixClass_conjugateRel (show conjugateRel (x * g * x⁻¹) g from ⟨x, by group⟩)]

private theorem principal_gg_pair (α β ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (principalCharacter E α β) (ind zu (zuTheta ρ ψ)).character =
      if α * β = ρ then 1 else 0 := by
  classical
  rw [gg_pair_of_zu _ (principal_conj (E := E) α β) (α * β) ρ
      ((Nat.card F : ℂ) + 1) 1 ψ hψ]
  · have hq : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp [div_self hq]
  · intro a b
    by_cases hb : b = 1
    · subst b
      rw [show (1 : Multiplicative F) = Multiplicative.ofAdd 0 from rfl, zu_zero]
      simp [principalCharacter, matrixClass_scalar_spec (g := scalarGL a) rfl,
        MulChar.mul_apply, mul_assoc]
    · simp [principalCharacter, zu_class a b hb, hb, MulChar.mul_apply]

private theorem principal_on_split (α β : MulChar F ℂ) (a b : Fˣ) :
    principalCharacter E α β (splitT (a,b)) =
      α (a : F) * β (b : F) + α (b : F) * β (a : F) +
        if a = b then ((Nat.card F : ℂ) - 1) * (α * β) (a : F) else 0 := by
  classical
  by_cases ha : a = b
  · subst b
    rw [splitT_diag, principalCharacter, matrixClass_scalar_spec rfl, if_pos rfl, MulChar.mul_apply]
    ring
  · rcases splitT_class (E := E) a b ha with hc | hc <;>
      rw [principalCharacter, hc, if_neg ha] <;> ring

private theorem principal_pair_split (α β γ δ : MulChar F ℂ) :
    charPair (principalCharacter E α β) (ind splitT (splitTheta γ δ)).character =
      (if α = γ ∧ β = δ then 1 else 0) +
      (if β = γ ∧ α = δ then 1 else 0) + (if α * β = γ * δ then 1 else 0) := by
  classical
  rw [charPair_ind _ _ _ (principal_conj (E := E) α β), Fintype.card_eq_nat_card, card_split]
  simp only [← map_inv (splitT (F := F)), splitTheta_apply]
  have hw (x : Fˣ × Fˣ) :
      principalCharacter E α β (splitT x⁻¹) =
        α ((x.1 : F)⁻¹) * β ((x.2 : F)⁻¹) + α ((x.2 : F)⁻¹) * β ((x.1 : F)⁻¹) +
          if x.1 = x.2 then ((Nat.card F : ℂ) - 1) * (α * β) ((x.1 : F)⁻¹) else 0 := by
    rcases x with ⟨a,b⟩
    simpa only [Prod.inv_mk, Prod.fst, Prod.snd, Units.val_inv_eq_inv_val, inv_inj]
      using principal_on_split (E := E) α β a⁻¹ b⁻¹
  simp_rw [hw, add_mul, Finset.sum_add_distrib]
  have hp (χ θ : MulChar F ℂ) :
      (∑ x : Fˣ × Fˣ, χ ((x.1 : F)⁻¹) * θ ((x.2 : F)⁻¹) * (γ (x.1 : F) * δ (x.2 : F))) =
      (if χ = γ then (Nat.card Fˣ : ℂ) else 0) *
        (if θ = δ then (Nat.card Fˣ : ℂ) else 0) := by
    rw [Fintype.sum_prod_type, ← unit_sum_pair, ← unit_sum_pair, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hc :
      (∑ x : Fˣ × Fˣ,
        (if x.1 = x.2 then ((Nat.card F : ℂ) - 1) * (α * β) ((x.1 : F)⁻¹) else 0) *
          (γ (x.1 : F) * δ (x.2 : F))) =
      ((Nat.card F : ℂ) - 1) * (if α * β = γ * δ then (Nat.card Fˣ : ℂ) else 0) := by
    rw [Fintype.sum_prod_type, ← unit_sum_pair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, MulChar.mul_apply]
    ring
  have hs (x : Fˣ × Fˣ) :
      α ((x.2 : F)⁻¹) * β ((x.1 : F)⁻¹) * (γ (x.1 : F) * δ (x.2 : F)) =
      β ((x.1 : F)⁻¹) * α ((x.2 : F)⁻¹) * (γ (x.1 : F) * δ (x.2 : F)) := by ring
  simp_rw [hs]
  rw [hp, hp, hc, card_units_cast]
  have he (a b : Prop) [Decidable a] [Decidable b] :
      ((if a then (Nat.card F : ℂ) - 1 else 0) *
        (if b then (Nat.card F : ℂ) - 1 else 0)) =
        (if a ∧ b then 1 else 0) * ((Nat.card F : ℂ) - 1) ^ 2 := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, pow_two]
  rw [he, he]
  have hc' : ((Nat.card F : ℂ) - 1) *
      (if α * β = γ * δ then (Nat.card F : ℂ) - 1 else 0) =
      (if α * β = γ * δ then 1 else 0) * ((Nat.card F : ℂ) - 1) ^ 2 := by
    split_ifs <;> simp [pow_two]
  rw [hc']
  have hn := q_ne_one (F := F)
  field_simp

private theorem principal_pair (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (α β γ δ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (principalCharacter E α β) (principalCharacter E γ δ) =
      (if α = γ ∧ β = δ then 1 else 0) + (if β = γ ∧ α = δ then 1 else 0) := by
  classical
  have he : principalCharacter E γ δ =
      (ind splitT (splitTheta γ δ)).character - (ind zu (zuTheta (γ * δ) ψ)).character :=
    funext (principal_virtual h B γ δ ψ hψ)
  rw [he, charPair_sub_right, principal_pair_split, principal_gg_pair _ _ _ ψ hψ]
  ring

private theorem principal_norm_one (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (α β : MulChar F ℂ) (hne : α ≠ β) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (principalCharacter E α β) (principalCharacter E α β) = 1 := by
  classical
  rw [principal_pair h B α β α β ψ hψ]
  simp [hne, Ne.symm hne]

private def detTheta (α : MulChar F ℂ) : GL₂ F →* ℂˣ :=
  α.toUnitHom.comp Matrix.GeneralLinearGroup.det

private def detRep (α : MulChar F ℂ) : FDRep ℂ (GL₂ F) :=
  FDRep.of ((Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    (Units.coeHom ℂ |>.comp (detTheta α)))

private theorem detRep_char (α : MulChar F ℂ) : (detRep α).character = detCharacter α := by
  funext g
  change LinearMap.trace ℂ ℂ (Algebra.lsmul ℂ ℂ ℂ ((detTheta α g : ℂ))) = α g.val.det
  rw [show Algebra.lsmul ℂ ℂ ℂ ((detTheta α g : ℂ)) = (detTheta α g : ℂ) • LinearMap.id from
    LinearMap.ext (fun _ => rfl), map_smul, LinearMap.trace_id]
  simp [detTheta, MulChar.coe_toUnitHom]

private theorem det_gg_pair (α ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (detCharacter α) (ind zu (zuTheta ρ ψ)).character = 0 := by
  classical
  have hf (x g : GL₂ F) : detCharacter α (x * g * x⁻¹) = detCharacter α g := by
    rw [← detRep_char, FDRep.char_conj]
  rw [gg_pair_of_zu _ hf (α ^ 2) ρ 1 1 ψ hψ]
  · simp
  · intro a b
    rw [detCharacter, (zu_parameters a b).2, ← pow_two, map_pow, MulChar.pow_apply_coe]
    split_ifs <;> ring

private theorem det_pair_elliptic (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (α : MulChar F ℂ) (σ : MulChar E ℂ) :
    charPair (detCharacter α) (ind (ellipticT B) σ.toUnitHom).character =
      if normChar α = σ then 1 else 0 := by
  classical
  have hf (x g : GL₂ F) : detCharacter α (x * g * x⁻¹) = detCharacter α g := by
    rw [← detRep_char, FDRep.char_conj]
  rw [charPair_ind _ _ _ hf, Fintype.card_eq_nat_card]
  simp_rw [← map_inv (ellipticT B), detCharacter, ellipticT_det, ← normChar_apply,
    Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom, unit_sum_pair]
  split_ifs <;> simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := Eˣ)).ne']

private theorem det_pair_cusp (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (α : MulChar F ℂ) (σ : MulChar E ℂ)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (detCharacter α) (cuspidalCharacter σ) =
      -(if normChar α = σ then 1 else 0) := by
  classical
  have he : cuspidalCharacter σ =
      (ind zu (zuTheta (restrictChar σ) ψ)).character - (ind (ellipticT B) σ.toUnitHom).character :=
    funext (cuspidal_virtual h B σ ψ hψ)
  rw [he, charPair_sub_right, det_gg_pair _ _ ψ hψ, det_pair_elliptic h B, zero_sub]

private theorem det_norm_one (α : MulChar F ℂ) :
    charPair (detCharacter α) (detCharacter α) = 1 := by
  unfold charPair
  rw [← detRep_char]
  have hv (g : GL₂ F) : (detRep α).character g⁻¹ * (detRep α).character g = 1 := by
    rw [detRep_char]
    change ((detTheta α g⁻¹ : ℂ) * (detTheta α g : ℂ)) = 1
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hn : (Nat.card (GL₂ F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card, inv_mul_cancel₀ hn]

private theorem steinberg_gg_pair (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (α ρ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (steinbergCharacter E α) (ind zu (zuTheta ρ ψ)).character =
      if α ^ 2 = ρ then 1 else 0 := by
  classical
  have he : steinbergCharacter E α = principalCharacter E α α - detCharacter α := by
    funext g
    change _ = principalCharacter E α α g - detCharacter α g
    rw [principal_repeated h B]
    ring
  rw [he, charPair_sub_left, principal_gg_pair _ _ _ ψ hψ, det_gg_pair _ _ ψ hψ, sub_zero, pow_two]

private theorem steinberg_norm_one (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (α : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    charPair (steinbergCharacter E α) (steinbergCharacter E α) = 1 := by
  classical
  have he : steinbergCharacter E α = cuspidalCharacter (normChar (E := E) α) + detCharacter α := by
    funext g
    change _ = cuspidalCharacter (normChar (E := E) α) g + detCharacter α g
    rw [cuspidal_normChar h B]
    ring
  rw [he, charPair_add_left, charPair_add_right, charPair_add_right,
    charPair_comm (cuspidalCharacter (normChar (E := E) α)) (detCharacter α),
    det_pair_cusp h B α _ ψ hψ, cuspidal_pair h B _ _ ψ hψ, normChar_frob h,
    det_norm_one]
  norm_num

private abbrev diagonalUnits : Fˣ →* Fˣ × Fˣ :=
  (MonoidHom.id Fˣ).prod (MonoidHom.id Fˣ)

private theorem splitTheta_all (θ : Fˣ × Fˣ →* ℂˣ) :
    ∃ α β : MulChar F ℂ, splitTheta α β = θ := by
  refine ⟨MulChar.ofUnitHom (θ.comp (MonoidHom.inl _ _)),
    MulChar.ofUnitHom (θ.comp (MonoidHom.inr _ _)), ?_⟩
  ext x
  obtain ⟨a,b⟩ := x
  rw [splitTheta_apply, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
  change (θ (a,1) : ℂ) * (θ (1,b) : ℂ) = (θ (a,b) : ℂ)
  rw [← Units.val_mul, ← map_mul]
  simp

private theorem conjugate_inv_value (f : GL₂ F → ℂ)
    (hf : ∀ x g : GL₂ F, f (x * g * x⁻¹) = f g)
    {g k : GL₂ F} (he : conjugateRel g k) : f g⁻¹ = f k⁻¹ := by
  obtain ⟨x, hx⟩ := he
  have hg : g = x * k * x⁻¹ := eq_mul_inv_iff_mul_eq.mpr hx
  rw [hg, show (x * k * x⁻¹)⁻¹ = x * k⁻¹ * x⁻¹ by group, hf]

set_option maxHeartbeats 1300000 in
private theorem rows_separate (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (f : GL₂ F → ℂ) (hf : ∀ x g : GL₂ F, f (x * g * x⁻¹) = f g)
    (hd : ∀ α : MulChar F ℂ, charPair f (detCharacter α) = 0)
    (hs : ∀ α : MulChar F ℂ, charPair f (steinbergCharacter E α) = 0)
    (hp : ∀ α β : MulChar F ℂ, α ≠ β → charPair f (principalCharacter E α β) = 0)
    (hc : ∀ σ : MulChar E ℂ, σ ^ Nat.card F ≠ σ → charPair f (cuspidalCharacter σ) = 0) :
    f = 0 := by
  classical
  have hP (α β : MulChar F ℂ) : charPair f (principalCharacter E α β) = 0 := by
    by_cases he : α = β
    · subst β
      have he : principalCharacter E α α = detCharacter α + steinbergCharacter E α :=
        funext (principal_repeated h B α)
      rw [he, charPair_add_right, hd, hs, add_zero]
    · exact hp α β he
  have hC (σ : MulChar E ℂ) : charPair f (cuspidalCharacter σ) = 0 := by
    by_cases he : σ ^ Nat.card F = σ
    · obtain ⟨α, hα⟩ := factors_norm σ he
      have he' : cuspidalCharacter (normChar (E := E) α) = steinbergCharacter E α - detCharacter α :=
        funext (cuspidal_normChar h B α)
      rw [hα, he', charPair_sub_right, hs, hd, sub_zero]
    · exact hc σ he
  let z (a : Fˣ) : ℂ := (Fintype.card (Fˣ × Multiplicative F) : ℂ)⁻¹ *
    ∑ b : Multiplicative F, f ((zu (a,b))⁻¹) * ψ b.toAdd
  have hg (ρ : MulChar F ℂ) : charPair f (ind zu (zuTheta ρ ψ)).character =
      ∑ a : Fˣ, z a * ρ (a : F) := by
    rw [charPair_ind _ _ _ hf, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [zuTheta_apply, z, Prod.fst, Prod.snd, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have ht (x : Fˣ × Fˣ) :
      (Nat.card (Fˣ × Fˣ) : ℂ)⁻¹ * f ((splitT x)⁻¹) =
        ∑ a : Fˣ, if diagonalUnits a = x then z a else 0 := by
    refine fourier_center (diagonalUnits (F := F))
      (fun x => (Nat.card (Fˣ × Fˣ) : ℂ)⁻¹ * f ((splitT x)⁻¹)) z ?_ x
    intro θ
    obtain ⟨α,β,rfl⟩ := splitTheta_all θ
    have he : principalCharacter E α β = (ind splitT (splitTheta α β)).character -
        (ind zu (zuTheta (α * β) ψ)).character :=
      funext (principal_virtual h B α β ψ hψ)
    have hh := hP α β
    rw [he, charPair_sub_right, sub_eq_zero] at hh
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Fintype.card_eq_nat_card, ← charPair_ind _ _ _ hf, hh, hg]
    simp only [splitTheta_apply, diagonalUnits, MonoidHom.prod_apply, MonoidHom.id_apply,
      Prod.fst, Prod.snd, MulChar.mul_apply]
  have hu (x : Eˣ) :
      (Nat.card Eˣ : ℂ)⁻¹ * f ((ellipticT B x)⁻¹) =
        ∑ a : Fˣ, if centralUnits a = x then z a else 0 := by
    refine fourier_center (centralUnits (F := F) (E := E))
      (fun x => (Nat.card Eˣ : ℂ)⁻¹ * f ((ellipticT B x)⁻¹)) z ?_ x
    intro θ
    let σ : MulChar E ℂ := MulChar.ofUnitHom θ
    have hθ : σ.toUnitHom = θ := by simp [σ]
    have he : cuspidalCharacter σ = (ind zu (zuTheta (restrictChar σ) ψ)).character -
        (ind (ellipticT B) θ).character := by
      rw [← hθ]
      exact funext (cuspidal_virtual h B σ ψ hψ)
    have hh := hC σ
    rw [he, charPair_sub_right, sub_eq_zero] at hh
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Fintype.card_eq_nat_card, ← charPair_ind _ _ _ hf, ← hh, hg]
    congr 1
    funext a
    rw [← hθ, MulChar.coe_toUnitHom]
    rfl
  have hq : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq' := q_ne_one (F := F)
  have hq'' := q_sq_ne_one (F := F)
  have hscalar (a : Fˣ) : f (scalarGL a)⁻¹ = 0 ∧ z a = 0 := by
    have ha := ht (a,a)
    have hb := hu (centralUnits a)
    rw [card_split, splitT_diag] at ha
    rw [card_elliptic h, show ellipticT B (centralUnits a) = scalarGL a from
      ellipticT_algebraMap B a] at hb
    have hj : Function.Injective (diagonalUnits : Fˣ →* Fˣ × Fˣ) :=
      fun _ _ he => congrArg Prod.fst he
    have hj' (b : Fˣ) : diagonalUnits b = (a,a) ↔ b = a := hj.eq_iff
    simp only [hj', centralUnits_injective.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at ha hb
    have hs : ((Nat.card F : ℂ) - 1)^2 ≠ 0 := pow_ne_zero _ hq'
    have h₁ := (inv_mul_eq_iff_eq_mul₀ hs).mp ha
    have h₂ := (inv_mul_eq_iff_eq_mul₀ hq'').mp hb
    have hz : z a = 0 := by
      have hm : (2 * ((Nat.card F : ℂ) - 1)) * z a = 0 := by
        linear_combination h₁ - h₂
      exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hq')
    exact ⟨by simp [h₁, hz], hz⟩
  have hsplit (x : Fˣ × Fˣ) : f ((splitT x)⁻¹) = 0 := by
    have hx := ht x
    simp only [fun a => (hscalar a).2, ite_self, Finset.sum_const_zero, card_split] at hx
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (pow_ne_zero _ hq'))
  have hell (x : Eˣ) : f ((ellipticT B x)⁻¹) = 0 := by
    have hx := hu x
    simp only [fun a => (hscalar a).2, ite_self, Finset.sum_const_zero, card_elliptic h] at hx
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hq'')
  have hj (a : Fˣ) : f ((zu (a, Multiplicative.ofAdd 1))⁻¹) = 0 := by
    let w := f ((zu (a, Multiplicative.ofAdd 1))⁻¹)
    have hval (b : Multiplicative F) : f ((zu (a,b))⁻¹) = (if b = 1 then 0 else w) := by
      by_cases hb : b = 1
      · subst b
        rw [if_pos rfl, show (1 : Multiplicative F) = Multiplicative.ofAdd 0 from rfl, zu_zero]
        exact (hscalar a).1
      · rw [if_neg hb]
        apply conjugate_inv_value f hf
        apply conjugateRel_same_parameters
        · exact fun he => hb (show b = Multiplicative.ofAdd 0 from (zu_scalar_iff a b).mp he)
        · exact fun he => one_ne_zero ((zu_scalar_iff _ _).mp he)
        · rw [(zu_parameters _ _).1, (zu_parameters _ _).1]
        · rw [(zu_parameters _ _).2, (zu_parameters _ _).2]
    have hz := (hscalar a).2
    dsimp only [z] at hz
    simp_rw [hval] at hz
    have hv (b : Multiplicative F) : (if b = 1 then 0 else w) * ψ b.toAdd =
        w * ψ b.toAdd - (if b = 1 then w else 0) := by
      split_ifs with hb
      · subst b
        simp [show (1 : Multiplicative F).toAdd = 0 from rfl]
      · simp
    simp_rw [hv] at hz
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, additive_sum ψ hψ, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_sub] at hz
    have hn : (Fintype.card (Fˣ × Multiplicative F) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hn))
  funext g
  change f g = 0
  have hzero (x : GL₂ F) : f x⁻¹ = 0 := by
    rcases normalForms h B x with ⟨a,rfl⟩ | ⟨a,hx⟩ | ⟨a,b,_,hx⟩ | ⟨y,_,hx⟩
    · exact (hscalar a).1
    · exact (conjugate_inv_value f hf hx).trans (hj a)
    · exact (conjugate_inv_value f hf hx).trans (hsplit _)
    · exact (conjugate_inv_value f hf hx).trans (hell _)
  simpa using hzero g⁻¹

private theorem class_one : matrixClass E (1 : GL₂ F) = .scalar 1 := by
  apply matrixClass_scalar_spec
  change (1 : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar _ 1
  exact (map_one (Matrix.scalar (Fin 2))).symm

private theorem det_degree (α : MulChar F ℂ) : detCharacter α (1 : GL₂ F) = 1 := by
  simp [detCharacter]

private theorem steinberg_degree (α : MulChar F ℂ) :
    steinbergCharacter E α 1 = (Nat.card F : ℂ) := by
  simp [steinbergCharacter, class_one, det_degree]

private theorem principal_degree (α β : MulChar F ℂ) :
    principalCharacter E α β 1 = (Nat.card F : ℂ) + 1 := by
  simp [principalCharacter, class_one]

private theorem cusp_degree (σ : MulChar E ℂ) :
    cuspidalCharacter σ (1 : GL₂ F) = (Nat.card F : ℂ) - 1 := by
  simp [cuspidalCharacter, class_one]

private theorem realize_det (α : MulChar F ℂ) :
    ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = detCharacter α := by
  let W : Fin 0 → FDRep ℂ (GL₂ F) := Fin.elim0
  apply realize_virtual (detRep α) (∐ W)
  · rw [detRep_char, char_coproduct, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  · exact det_norm_one α
  · rw [det_degree]
    norm_num

private theorem realize_principal (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (α β : MulChar F ℂ) (hne : α ≠ β) :
    ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = principalCharacter E α β := by
  apply realize_virtual (ind splitT (splitTheta α β)) (ind zu (zuTheta (α * β) ψ))
  · exact funext (principal_virtual h B α β ψ hψ)
  · exact principal_norm_one h B α β hne ψ hψ
  · rw [principal_degree, Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity

private theorem realize_cusp (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (σ : MulChar E ℂ) (hσ : σ ^ Nat.card F ≠ σ) :
    ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = cuspidalCharacter σ := by
  apply realize_virtual (ind zu (zuTheta (restrictChar σ) ψ)) (ind (ellipticT B) σ.toUnitHom)
  · exact funext (cuspidal_virtual h B σ ψ hψ)
  · exact cuspidal_norm_one h B σ hσ ψ hψ
  · rw [cusp_degree, Complex.sub_re, Complex.natCast_re, Complex.one_re, sub_pos]
    exact_mod_cast Finite.one_lt_card (α := F)

private theorem realize_steinberg (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : MulChar F ℂ) :
    ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = steinbergCharacter E α := by
  let W : Fin 2 → FDRep ℂ (GL₂ F) :=
    ![ind zu (zuTheta (restrictChar (normChar (E := E) α)) ψ), detRep α]
  apply realize_virtual (∐ W) (ind (ellipticT B) (normChar α).toUnitHom)
  · rw [char_coproduct, Fin.sum_univ_two]
    change _ = (ind zu (zuTheta (restrictChar (normChar (E := E) α)) ψ)).character +
      (detRep α).character - (ind (ellipticT B) (normChar α).toUnitHom).character
    funext g
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_sub_right_comm, ← cuspidal_virtual h B (normChar α) ψ hψ,
      detRep_char, cuspidal_normChar h B α, sub_add_cancel]
  · exact steinberg_norm_one h B α ψ hψ
  · rw [steinberg_degree, Complex.natCast_re]
    exact_mod_cast (Nat.card_pos (α := F))

private theorem charPair_rows {G : Type*} [Group G] [Fintype G]
    {f k : G → ℂ} (hf : ∃ V : FDRep ℂ G, Simple V ∧ V.character = f)
    (hk : ∃ V : FDRep ℂ G, Simple V ∧ V.character = k) :
    charPair f k = if f = k then 1 else 0 := by
  obtain ⟨V,_,rfl⟩ := hf
  obtain ⟨W,_,rfl⟩ := hk
  exact charPair_simple V W

private theorem frobChar_twice (h : Module.finrank F E = 2) (σ : MulChar E ℂ) :
    (σ ^ Nat.card F) ^ Nat.card F = σ := by
  ext x
  rw [powChar_frob, powChar_frob, frob_twice h]

private theorem restrict_frob (σ : MulChar E ℂ) :
    restrictChar (F := F) (σ ^ Nat.card F) = restrictChar σ := by
  ext a
  rw [restrictChar_apply, restrictChar_apply, powChar_frob,
    (quadratic_frob_fixed _).mpr ⟨(a : F),rfl⟩]

private theorem restrict_norm (h : Module.finrank F E = 2) (α : MulChar F ℂ) :
    restrictChar (normChar (E := E) α) = α ^ 2 := by
  ext a
  rw [restrictChar_apply, normChar_apply, Algebra.norm_algebraMap, h, map_pow,
    MulChar.pow_apply_coe]

private theorem det_injective : Function.Injective (detCharacter (F := F)) := by
  intro α β he
  ext a
  have ha := congrFun he (splitT (a,1))
  simpa [detCharacter, (splitT_parameters a 1).2] using ha

private theorem steinberg_injective : Function.Injective (steinbergCharacter (F := F) E) := by
  intro α β he
  ext a
  by_cases ha : a = 1
  · simp [ha]
  have hx := congrFun he (splitT (a,1))
  rcases splitT_class (E := E) a 1 ha with hc | hc <;>
    simpa [steinbergCharacter, hc, detCharacter, (splitT_parameters a 1).2] using hx

private theorem principal_center_of_eq {α β γ δ : MulChar F ℂ}
    (he : principalCharacter E α β = principalCharacter E γ δ) : α * β = γ * δ := by
  ext a
  have hx := congrFun he (scalarGL a)
  simp only [principalCharacter, matrixClass_scalar_spec (g := scalarGL a) rfl] at hx
  simp only [MulChar.mul_apply]
  have hn : (Nat.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (Nat.card F))
  apply mul_left_cancel₀ hn
  simpa [mul_assoc] using hx

private theorem cusp_orbit_of_eq (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {σ ω : MulChar E ℂ} (hσ : σ ^ Nat.card F ≠ σ)
    (he : cuspidalCharacter (F := F) σ = cuspidalCharacter ω) :
    σ = ω ∨ σ ^ Nat.card F = ω := by
  have hc := cuspidal_pair h B σ ω ψ hψ
  rw [← he, cuspidal_norm_one h B σ hσ ψ hψ] at hc
  by_contra! hn
  rw [if_neg hn.1, if_neg hn.2] at hc
  norm_num at hc

private theorem q_gt_two (hodd : Odd (Nat.card F)) : (2 : ℝ) < Nat.card F := by
  have hq := Finite.one_lt_card (α := F)
  obtain ⟨n,hn⟩ := hodd
  exact_mod_cast (show 2 < Nat.card F by omega)

private theorem different_row_degrees {r s : GL₂ F → ℂ} (h : (r 1).re ≠ (s 1).re) :
    r ≠ s :=
  fun he => h (congrArg (fun f => (f 1).re) he)

private theorem det_ne_st (α β : MulChar F ℂ) (hq : (2 : ℝ) < Nat.card F) :
    detCharacter α ≠ steinbergCharacter E β := by
  apply different_row_degrees
  rw [det_degree, steinberg_degree, Complex.one_re, Complex.natCast_re]
  linarith

private theorem det_ne_pr (α β γ : MulChar F ℂ) (hq : (2 : ℝ) < Nat.card F) :
    detCharacter α ≠ principalCharacter E β γ := by
  apply different_row_degrees
  rw [det_degree, principal_degree, Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith

private theorem det_ne_cu (α : MulChar F ℂ) (σ : MulChar E ℂ) (hq : (2 : ℝ) < Nat.card F) :
    detCharacter α ≠ cuspidalCharacter σ := by
  apply different_row_degrees
  rw [det_degree, cusp_degree, Complex.sub_re, Complex.one_re, Complex.natCast_re]
  linarith

private theorem st_ne_pr (α β γ : MulChar F ℂ) :
    steinbergCharacter E α ≠ principalCharacter E β γ := by
  apply different_row_degrees
  rw [steinberg_degree, principal_degree, Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith

private theorem st_ne_cu (α : MulChar F ℂ) (σ : MulChar E ℂ) :
    steinbergCharacter E α ≠ cuspidalCharacter σ := by
  apply different_row_degrees
  rw [steinberg_degree, cusp_degree, Complex.sub_re, Complex.one_re, Complex.natCast_re]
  linarith

private theorem pr_ne_cu (α β : MulChar F ℂ) (σ : MulChar E ℂ) :
    principalCharacter E α β ≠ cuspidalCharacter σ := by
  apply different_row_degrees
  rw [principal_degree, cusp_degree, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
  linarith

private theorem principal_pair_cusp (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (hq : (2 : ℝ) < Nat.card F)
    (α β : MulChar F ℂ) (hab : α ≠ β) (σ : MulChar E ℂ) :
    charPair (principalCharacter E α β) (cuspidalCharacter σ) = 0 := by
  have hr := realize_principal h B ψ hψ α β hab
  by_cases he : σ ^ Nat.card F = σ
  · obtain ⟨γ,rfl⟩ := factors_norm σ he
    have hh : cuspidalCharacter (normChar (E := E) γ) = steinbergCharacter E γ - detCharacter γ :=
      funext (cuspidal_normChar h B γ)
    rw [hh, charPair_sub_right, charPair_rows hr (realize_steinberg h B ψ hψ γ),
      charPair_rows hr (realize_det γ), if_neg (Ne.symm (st_ne_pr γ α β)),
      if_neg (Ne.symm (det_ne_pr (E := E) γ α β hq)), sub_zero]
  · rw [charPair_rows hr (realize_cusp h B ψ hψ σ he), if_neg (pr_ne_cu α β σ)]

private theorem steinberg_pair_cusp (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (hq : (2 : ℝ) < Nat.card F)
    (α : MulChar F ℂ) (σ : MulChar E ℂ) :
    charPair (steinbergCharacter E α) (cuspidalCharacter σ) =
      if normChar α = σ then 1 else 0 := by
  have hr := realize_steinberg h B ψ hψ α
  by_cases he : σ ^ Nat.card F = σ
  · obtain ⟨γ,rfl⟩ := factors_norm σ he
    have hh : cuspidalCharacter (normChar (E := E) γ) = steinbergCharacter E γ - detCharacter γ :=
      funext (cuspidal_normChar h B γ)
    rw [hh, charPair_sub_right, charPair_rows hr (realize_steinberg h B ψ hψ γ),
      charPair_rows hr (realize_det γ), if_neg (Ne.symm (det_ne_st (E := E) γ α hq)), sub_zero]
    have hn : Function.Injective (normChar (F := F) (E := E)) := by
      intro α β he
      ext a
      obtain ⟨x,hx⟩ := FiniteField.unitsMap_norm_surjective F E a
      have hx' := congrArg Units.val hx
      change Algebra.norm F (x : E) = (a : F) at hx'
      simpa [normChar_apply, hx'] using congrArg (fun f : MulChar E ℂ => f (x : E)) he
    by_cases hEq : α = γ <;> simp only [steinberg_injective.eq_iff, hn.eq_iff, hEq, if_true, if_false]
  · have hn : normChar (E := E) α ≠ σ := by
      rintro rfl
      exact he (normChar_frob h α)
    rw [charPair_rows hr (realize_cusp h B ψ hψ σ he), if_neg (st_ne_cu α σ), if_neg hn]

private theorem mem_constituents_iff (τ₁ τ₂ : MulChar E ℂ) (r : GL₂ F → ℂ) :
    r ∈ constituents τ₁ τ₂ ↔
      (((∃ α : MulChar F ℂ,
        ((τ₁ * τ₂ = normChar α) ∨ (τ₁ * τ₂ ^ Nat.card F = normChar α)) ∧ detCharacter α = r) ∨
      (∃ α : MulChar F ℂ,
        α ^ 2 = restrictChar (τ₁ * τ₂) ∧
        ¬ ((τ₁ * τ₂ = normChar α) ∨ (τ₁ * τ₂ ^ Nat.card F = normChar α)) ∧
        steinbergCharacter E α = r)) ∨
      (∃ α β : MulChar F ℂ, (α ≠ β ∧ α * β = restrictChar (τ₁ * τ₂)) ∧
        principalCharacter E α β = r)) ∨
      (∃ σ : MulChar E ℂ,
        (σ ^ Nat.card F ≠ σ ∧ restrictChar (F := F) σ = restrictChar (τ₁ * τ₂) ∧
        σ ≠ τ₁ * τ₂ ∧ σ ^ Nat.card F ≠ τ₁ * τ₂ ∧
        σ ≠ τ₁ * τ₂ ^ Nat.card F ∧ σ ^ Nat.card F ≠ τ₁ * τ₂ ^ Nat.card F) ∧
        cuspidalCharacter (F := F) σ = r) := by
  classical
  simp only [constituents, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, ← restrictChar_apply, ← normChar_apply, ← MulChar.ext_iff, Prod.exists, and_assoc]

private theorem realize_constituent (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (τ₁ τ₂ : MulChar E ℂ)
    (r : ↥(constituents (F := F) τ₁ τ₂)) :
    ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = r.val := by
  rcases (mem_constituents_iff τ₁ τ₂ r.val).mp r.property with
    ((⟨α,_,he⟩ | ⟨α,_,_,he⟩) | ⟨α,β,hh,he⟩) | ⟨σ,hh,he⟩
  · rw [← he]
    exact realize_det α
  · rw [← he]
    exact realize_steinberg h B ψ hψ α
  · rw [← he]
    exact realize_principal h B ψ hψ α β hh.1
  · rw [← he]
    exact realize_cusp h B ψ hψ σ hh.1

private theorem mem_det_iff (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ)
    (α : MulChar F ℂ) :
    detCharacter α ∈ constituents τ₁ τ₂ ↔
      (normChar α = τ₁ * τ₂ ∨ normChar α = τ₁ * τ₂ ^ Nat.card F) := by
  rw [mem_constituents_iff]
  constructor
  · rintro (((⟨β,hb,he⟩ | ⟨β,_,_,he⟩) | ⟨β,γ,_,he⟩) | ⟨σ,_,he⟩)
    · obtain rfl := det_injective he
      exact hb.imp Eq.symm Eq.symm
    · exact (det_ne_st α β hq he.symm).elim
    · exact (det_ne_pr α β γ hq he.symm).elim
    · exact (det_ne_cu α σ hq he.symm).elim
  · intro h
    exact Or.inl (Or.inl (Or.inl ⟨α,h.imp Eq.symm Eq.symm,rfl⟩))

private theorem mem_st_iff (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ)
    (α : MulChar F ℂ) :
    steinbergCharacter E α ∈ constituents τ₁ τ₂ ↔
      α ^ 2 = restrictChar (τ₁ * τ₂) ∧
        normChar α ≠ τ₁ * τ₂ ∧ normChar α ≠ τ₁ * τ₂ ^ Nat.card F := by
  rw [mem_constituents_iff]
  constructor
  · rintro (((⟨β,_,he⟩ | ⟨β,hb,hn,he⟩) | ⟨β,γ,_,he⟩) | ⟨σ,_,he⟩)
    · exact (det_ne_st β α hq he).elim
    · obtain rfl := steinberg_injective he
      exact ⟨hb, fun he => hn (Or.inl he.symm), fun he => hn (Or.inr he.symm)⟩
    · exact (st_ne_pr α β γ he.symm).elim
    · exact (st_ne_cu α σ he.symm).elim
  · rintro ⟨hc,h₁,h₂⟩
    exact Or.inl (Or.inl (Or.inr ⟨α,hc,fun he => (he.imp Eq.symm Eq.symm).elim h₁ h₂,rfl⟩))

private theorem mem_pr_iff (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ)
    (α β : MulChar F ℂ) (hab : α ≠ β) :
    principalCharacter E α β ∈ constituents τ₁ τ₂ ↔ α * β = restrictChar (τ₁ * τ₂) := by
  rw [mem_constituents_iff]
  constructor
  · rintro (((⟨γ,_,he⟩ | ⟨γ,_,_,he⟩) | ⟨γ,δ,hc,he⟩) | ⟨σ,_,he⟩)
    · exact (det_ne_pr γ α β hq he).elim
    · exact (st_ne_pr γ α β he).elim
    · exact (principal_center_of_eq he).symm.trans hc.2
    · exact (pr_ne_cu α β σ he.symm).elim
  · intro h
    exact Or.inl (Or.inr ⟨α,β,⟨hab,h⟩,rfl⟩)

private theorem mem_cu_iff (h : Module.finrank F E = 2) (B : Module.Basis (Fin 2) F E)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ σ : MulChar E ℂ)
    (hσ : σ ^ Nat.card F ≠ σ) :
    cuspidalCharacter σ ∈ constituents (F := F) τ₁ τ₂ ↔
      restrictChar (F := F) σ = restrictChar (τ₁ * τ₂) ∧
        σ ≠ τ₁ * τ₂ ∧ σ ^ Nat.card F ≠ τ₁ * τ₂ ∧
        σ ≠ τ₁ * τ₂ ^ Nat.card F ∧ σ ^ Nat.card F ≠ τ₁ * τ₂ ^ Nat.card F := by
  rw [mem_constituents_iff]
  constructor
  · rintro (((⟨α,_,he⟩ | ⟨α,_,_,he⟩) | ⟨α,β,_,he⟩) | ⟨ω,⟨hω,hc,h₁,h₂,h₃,h₄⟩,he⟩)
    · exact (det_ne_cu α σ hq he).elim
    · exact (st_ne_cu α σ he).elim
    · exact (pr_ne_cu α β σ he).elim
    · rcases cusp_orbit_of_eq h B ψ hψ hσ he.symm with hEq | hEq
      · subst ω
        exact ⟨hc,h₁,h₂,h₃,h₄⟩
      · subst ω
        rw [restrict_frob] at hc
        rw [frobChar_twice h] at h₂ h₄
        exact ⟨hc,h₂,h₁,h₄,h₃⟩
  · rintro ⟨hc,h₁,h₂,h₃,h₄⟩
    exact Or.inr ⟨σ,⟨hσ,hc,h₁,h₂,h₃,h₄⟩,rfl⟩

private theorem restrict_mul (σ ω : MulChar E ℂ) :
    restrictChar (F := F) (σ * ω) = restrictChar σ * restrictChar ω := by
  ext a
  simp only [restrictChar_apply, MulChar.mul_apply]

private theorem product_ne (τ₁ τ₂ : MulChar E ℂ) (h₂ : τ₂ ^ Nat.card F ≠ τ₂) :
    τ₁ * τ₂ ≠ τ₁ * τ₂ ^ Nat.card F :=
  fun he => h₂ (mul_left_cancel he).symm

private theorem product_frob_ne (τ₁ τ₂ : MulChar E ℂ) (h₁ : τ₁ ^ Nat.card F ≠ τ₁) :
    (τ₁ * τ₂) ^ Nat.card F ≠ τ₁ * τ₂ ^ Nat.card F := by
  rw [mul_pow]
  exact fun he => h₁ (mul_right_cancel he)

private theorem restrict_products (τ₁ τ₂ : MulChar E ℂ) :
    restrictChar (F := F) (τ₁ * τ₂ ^ Nat.card F) = restrictChar (τ₁ * τ₂) := by
  rw [restrict_mul, restrict_mul, restrict_frob]

private noncomputable def indicator (p : Prop) : ℂ := if p then 1 else 0

private theorem indicator_eq_ite (p : Prop) [Decidable p] :
    indicator p = if p then 1 else 0 := by
  by_cases hp : p <;> simp [indicator, hp]

private theorem indicator_or (p q : Prop) (h : ¬ (p ∧ q)) :
    indicator p + indicator q = indicator (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [indicator]

private theorem indicator_sub (p q : Prop) (h : q → p) :
    indicator p - indicator q = indicator (p ∧ ¬ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [indicator]

private theorem product_character (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (τ₁ τ₂ : MulChar E ℂ) :
    cuspidalCharacter (F := F) τ₁ * cuspidalCharacter τ₂ =
      (ind zu (zuTheta (restrictChar (τ₁ * τ₂)) ψ)).character -
        cuspidalCharacter (τ₁ * τ₂) - cuspidalCharacter (τ₁ * τ₂ ^ Nat.card F) := by
  funext g
  simp only [Pi.mul_apply, Pi.sub_apply, gg_character h B _ _ hψ]
  exact cuspidal_mul h τ₁ τ₂ g

private theorem pair_product_det (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ) (h₂ : τ₂ ^ Nat.card F ≠ τ₂)
    (α : MulChar F ℂ) :
    charPair (detCharacter α) (cuspidalCharacter τ₁ * cuspidalCharacter τ₂) =
      indicator (detCharacter α ∈ constituents τ₁ τ₂) := by
  rw [product_character h B ψ hψ, charPair_sub_right, charPair_sub_right,
    det_gg_pair _ _ ψ hψ, det_pair_cusp h B _ _ ψ hψ, det_pair_cusp h B _ _ ψ hψ,
    sub_neg_eq_add, sub_neg_eq_add, zero_add]
  have hn : ¬ (normChar (E := E) α = τ₁ * τ₂ ∧ normChar α = τ₁ * τ₂ ^ Nat.card F) :=
    fun hh => product_ne τ₁ τ₂ h₂ (hh.1.symm.trans hh.2)
  simp only [← indicator_eq_ite]
  rw [indicator_or _ _ hn, mem_det_iff hq]

private theorem pair_product_st (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ) (h₂ : τ₂ ^ Nat.card F ≠ τ₂)
    (α : MulChar F ℂ) :
    charPair (steinbergCharacter E α) (cuspidalCharacter τ₁ * cuspidalCharacter τ₂) =
      indicator (steinbergCharacter E α ∈ constituents τ₁ τ₂) := by
  rw [product_character h B ψ hψ, charPair_sub_right, charPair_sub_right,
    steinberg_gg_pair h B _ _ ψ hψ, steinberg_pair_cusp h B ψ hψ hq,
    steinberg_pair_cusp h B ψ hψ hq, sub_sub]
  let p : Prop := α ^ 2 = restrictChar (τ₁ * τ₂)
  let a := normChar (E := E) α = τ₁ * τ₂
  let b := normChar (E := E) α = τ₁ * τ₂ ^ Nat.card F
  have hn : ¬ (a ∧ b) := fun hh => product_ne τ₁ τ₂ h₂ (hh.1.symm.trans hh.2)
  have hh : a ∨ b → p := by
    dsimp only [p, a, b]
    rintro (ha | hb)
    · rw [← restrict_norm h α, ha]
    · rw [← restrict_norm h α, hb, restrict_products]
  simp only [← indicator_eq_ite]
  change indicator p - (indicator a + indicator b) = indicator _
  rw [indicator_or _ _ hn, indicator_sub _ _ hh, mem_st_iff hq]
  congr 1
  exact propext (by simp only [p, a, b, not_or])

private theorem pair_product_pr (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ)
    (α β : MulChar F ℂ) (hab : α ≠ β) :
    charPair (principalCharacter E α β) (cuspidalCharacter τ₁ * cuspidalCharacter τ₂) =
      indicator (principalCharacter E α β ∈ constituents τ₁ τ₂) := by
  rw [product_character h B ψ hψ, charPair_sub_right, charPair_sub_right,
    principal_gg_pair _ _ _ ψ hψ, principal_pair_cusp h B ψ hψ hq α β hab,
    principal_pair_cusp h B ψ hψ hq α β hab, sub_zero, sub_zero,
    mem_pr_iff hq _ _ α β hab]
  rw [indicator_eq_ite]

private theorem pair_product_cu (h : Module.finrank F E = 2)
    (B : Module.Basis (Fin 2) F E) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hq : (2 : ℝ) < Nat.card F) (τ₁ τ₂ : MulChar E ℂ)
    (h₁ : τ₁ ^ Nat.card F ≠ τ₁) (h₂ : τ₂ ^ Nat.card F ≠ τ₂)
    (σ : MulChar E ℂ) (hσ : σ ^ Nat.card F ≠ σ) :
    charPair (cuspidalCharacter (F := F) σ) (cuspidalCharacter τ₁ * cuspidalCharacter τ₂) =
      indicator (cuspidalCharacter (F := F) σ ∈ constituents τ₁ τ₂) := by
  rw [product_character h B ψ hψ, charPair_sub_right, charPair_sub_right,
    charPair_cusp_gg _ _ ψ hψ, cuspidal_pair h B _ _ ψ hψ, cuspidal_pair h B _ _ ψ hψ, sub_sub]
  let μ := τ₁ * τ₂
  let ν := τ₁ * τ₂ ^ Nat.card F
  let p := restrictChar (F := F) σ = restrictChar μ
  let a := σ = μ
  let b := σ ^ Nat.card F = μ
  let c := σ = ν
  let d := σ ^ Nat.card F = ν
  have hab : ¬ (a ∧ b) := fun hh => hσ (hh.2.trans hh.1.symm)
  have hcd : ¬ (c ∧ d) := fun hh => hσ (hh.2.trans hh.1.symm)
  have huv : ¬ ((a ∨ b) ∧ (c ∨ d)) := by
    rintro ⟨ha | hb, hc | hd⟩
    · exact product_ne τ₁ τ₂ h₂ (ha.symm.trans hc)
    · exact product_frob_ne τ₁ τ₂ h₁ ((congrArg (· ^ Nat.card F) ha).symm.trans hd)
    · have he := congrArg (· ^ Nat.card F) hb
      rw [frobChar_twice h] at he
      exact product_frob_ne τ₁ τ₂ h₁ (he.symm.trans hc)
    · exact product_ne τ₁ τ₂ h₂ (hb.symm.trans hd)
  have hh : (a ∨ b) ∨ (c ∨ d) → p := by
    dsimp only [p, a, b, c, d]
    rintro ((ha | hb) | (hc | hd))
    · exact congrArg (restrictChar (F := F)) ha
    · rw [← restrict_frob σ, hb]
    · rw [hc, restrict_products]
    · rw [← restrict_frob σ, hd, restrict_products]
  simp only [← indicator_eq_ite]
  change indicator p - ((indicator a + indicator b) + (indicator c + indicator d)) = indicator _
  rw [indicator_or _ _ hab, indicator_or _ _ hcd, indicator_or _ _ huv,
    indicator_sub _ _ hh, mem_cu_iff h B ψ hψ hq _ _ σ hσ]
  congr 1
  exact propext (by simp only [p, a, b, c, d, μ, ν, not_or, and_assoc])

private theorem pair_sum_constituents {G : Type*} [Group G] [Fintype G]
    (K : Finset (G → ℂ)) (W : K → FDRep ℂ G)
    (hW : ∀ i, Simple (W i) ∧ (W i).character = i.val)
    (r : G → ℂ) (hr : ∃ V : FDRep ℂ G, Simple V ∧ V.character = r) :
    charPair r (∐ W).character = indicator (r ∈ K) := by
  classical
  rw [char_coproduct, charPair_sum_right]
  have hi (i : K) : charPair r (W i).character = indicator (r = i.val) := by
    rw [charPair_rows hr ⟨W i, (hW i).1, rfl⟩, (hW i).2]
    rw [indicator_eq_ite]
  simp only [hi]
  by_cases hm : r ∈ K
  · rw [Finset.sum_eq_single_of_mem ⟨r,hm⟩ (Finset.mem_univ _)]
    · simp only [indicator, if_pos rfl, if_pos hm, if_true]
    · intro i _ hne
      exact (indicator_eq_ite _).trans (if_neg (fun he => hne (Subtype.ext he.symm)))
  · rw [show indicator (r ∈ K) = 0 from (indicator_eq_ite _).trans (if_neg hm)]
    apply Finset.sum_eq_zero
    intro i _
    have hne : r ≠ i.val := fun he => hm (he.symm ▸ i.property)
    exact (indicator_eq_ite _).trans (if_neg hne)

end Evaluate

end OMA.Mo401766

open OMA.Mo401766 in
theorem OMA.solution : type_of% @OMA.S_mo_401766.main := by
  intro F _ _ hodd E _ _ _ h τ₁ τ₂ h₁ h₂ V₁ V₂ _ _ hV₁ hV₂
  classical
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype E := Fintype.ofFinite _
  letI : Fintype (GL₂ F) := Fintype.ofFinite _
  let B : Module.Basis (Fin 2) F E := (Module.finBasis F E).reindex (finCongr h)
  obtain ⟨ψ,hψ₁⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  have hψ : ψ ≠ 1 := by
    intro he
    exact hψ₁ (by rw [he]; rfl)
  have hq := q_gt_two hodd
  choose W hW using realize_constituent h B ψ hψ τ₁ τ₂
  refine ⟨W,hW,?_⟩
  apply iso_of_equal_chars
  let f := (V₁ ⊗ V₂).character - (∐ W).character
  have hf (x g : GL₂ F) : f (x * g * x⁻¹) = f g := by
    simp only [f, Pi.sub_apply, FDRep.char_conj]
  have hp (r : GL₂ F → ℂ) (hr : ∃ V : FDRep ℂ (GL₂ F), Simple V ∧ V.character = r)
      (he : charPair r (cuspidalCharacter τ₁ * cuspidalCharacter τ₂) =
        indicator (r ∈ constituents τ₁ τ₂)) : charPair f r = 0 := by
    unfold f
    rw [charPair_comm, charPair_sub_right, FDRep.char_tensor, hV₁, hV₂,
      he, pair_sum_constituents _ W hW r hr, sub_self]
  apply sub_eq_zero.mp
  apply rows_separate h B ψ hψ f hf
  · intro α
    exact hp _ (realize_det α) (pair_product_det h B ψ hψ hq τ₁ τ₂ h₂ α)
  · intro α
    exact hp _ (realize_steinberg h B ψ hψ α) (pair_product_st h B ψ hψ hq τ₁ τ₂ h₂ α)
  · intro α β hab
    exact hp _ (realize_principal h B ψ hψ α β hab) (pair_product_pr h B ψ hψ hq τ₁ τ₂ α β hab)
  · intro σ hσ
    exact hp _ (realize_cusp h B ψ hψ σ hσ) (pair_product_cu h B ψ hψ hq τ₁ τ₂ h₁ h₂ σ hσ)
