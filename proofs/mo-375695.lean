import OMAStatements.S_mo_375695

/-!
Direct valuation-ring proof of MathOverflow 375695 without invoking the valuative criterion of
properness.

Given an integral closed subscheme `i : Z ⟶ X` with generic point `ζ = genericPoint Z`, and a
valuation subring `R ⊂ K(Z)` over `k`:
1. The stalk map `π : O_{X, i(ζ)} →+* K(Z)` is a surjective local homomorphism, so `S = π⁻¹(R)`
   is a local subring of `O_{X, i(ζ)}`. Embedding `O_{X, i(ζ)}` into `K(X)` via
   `stalkToFunctionField` and applying Chevalley's extension theorem
   (`LocalSubring.exists_le_valuationSubring`) yields a valuation subring `T ⊂ K(X)` over `k`
   dominating `S`.
2. Let `x ∈ X` be the unique center of `T` on `X`. Consider the composite valuation subring
   `W = T · O_{X, i(ζ)} ⊂ K(X)`. Since `m_ζ · W ⊆ m_T`, `W` dominates `O_{X, i(ζ)}`, so `i(ζ)` is
   the unique center of `W` on `X`.
3. Taking an affine open neighborhood `U` of `x` and pulling back `m_W` to `Γ(X, U)` yields a prime
   ideal `Q ≤ P_x` whose corresponding point `y ∈ U` satisfies `y ⤳ x` and is a center of `W`.
   By uniqueness of the center of `W`, `y = i(ζ)`, so `i(ζ) ⤳ x`. Because `i` is a closed
   immersion, `Set.range i.base` is closed, giving `z ∈ Z` with `i(z) = x`.
4. By commutativity of `stalkMap` and `stalkSpecializes`, `O_{X, x}` maps into `S = π⁻¹(R)` with
   `m_x` mapping into `m_S = π⁻¹(m_R)`. Since `i.stalkMap z : O_{X, x} →+* O_{Z, z}` is a
   surjective local homomorphism, `R` dominates `O_{Z, z}` (note: `O_{Z, z} ≅ O_{X, x}/(m_ζ ∩ O_{X, x})`
   is dominated by `R`, though equality need not hold when `dim Z ≥ 2`).
5. For uniqueness, any center `z' ∈ Z` of `R` has `O_{X, i(z')}` mapping into `S ⊆ T` locally,
   so `i(z')` is a center of `T` on `X`, forcing `i(z') = x = i(z)` and hence `z' = z` by
   injectivity of `i.base`.
-/

namespace OMA

open AlgebraicGeometry CategoryTheory

section Helpers

universe u

private lemma isLocalRing_comap_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ]
    (hsurj : Function.Surjective φ) (R : Subring B) [IsLocalRing R] :
    IsLocalRing (R.comap φ) := by
  have hunit : ∀ x : R.comap φ, IsUnit x ↔ IsUnit (⟨φ x.1, x.2⟩ : R) := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      let ψ : R.comap φ →+* R :=
        { toFun := fun q => ⟨φ q.1, q.2⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun p q => Subtype.ext (map_mul φ p.1 q.1)
          map_zero' := Subtype.ext (map_zero φ)
          map_add' := fun p q => Subtype.ext (map_add φ p.1 q.1) }
      exact (Units.isUnit u).map ψ
    · rintro ⟨u, hu⟩
      have hxb : φ x.1 * ((u⁻¹ : Rˣ) : R).1 = 1 := by
        have h1 : (⟨φ x.1, x.2⟩ : R) * (u⁻¹ : Rˣ) = 1 := by
          rw [← hu]
          exact u.mul_inv
        exact congrArg Subtype.val h1
      obtain ⟨y, hy⟩ := hsurj ((u⁻¹ : Rˣ) : R).1
      have hxy_unit_B : IsUnit (φ (x.1 * y)) := by
        rw [map_mul, hy, hxb]
        exact isUnit_one
      have hxy_unit_A : IsUnit (x.1 * y) := isUnit_of_map_unit φ (x.1 * y) hxy_unit_B
      obtain ⟨v, hv⟩ := hxy_unit_A
      have hv_map : φ ((v⁻¹ : Aˣ) : A) = 1 := by
        have h1 : φ (x.1 * y) * φ ((v⁻¹ : Aˣ) : A) = 1 := by
          rw [← map_mul, ← hv, v.mul_inv, map_one]
        rw [map_mul, hy, hxb, one_mul] at h1
        exact h1
      have hz_mem : y * ((v⁻¹ : Aˣ) : A) ∈ R.comap φ := by
        show φ (y * ((v⁻¹ : Aˣ) : A)) ∈ R
        rw [map_mul, hy, hv_map, mul_one]
        exact ((u⁻¹ : Rˣ) : R).2
      refine ⟨⟨x, ⟨y * ((v⁻¹ : Aˣ) : A), hz_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
      · calc x.1 * (y * ((v⁻¹ : Aˣ) : A)) = (x.1 * y) * ((v⁻¹ : Aˣ) : A) := by ring
          _ = (v : A) * ((v⁻¹ : Aˣ) : A) := by rw [← hv]
          _ = 1 := v.mul_inv
      · calc (y * ((v⁻¹ : Aˣ) : A)) * x.1 = (x.1 * y) * ((v⁻¹ : Aˣ) : A) := by ring
          _ = (v : A) * ((v⁻¹ : Aˣ) : A) := by rw [← hv]
          _ = 1 := v.mul_inv
  have : Nontrivial (R.comap φ) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h
    exact one_ne_zero (congrArg Subtype.val h)
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add ?_
  intro a b hab
  have habR : IsUnit (⟨φ (a + b).1, (a + b).2⟩ : R) := (hunit (a + b)).mp hab
  have habR' : IsUnit ((⟨φ a.1, a.2⟩ : R) + ⟨φ b.1, b.2⟩) := by
    convert habR using 1
    ext
    simp [map_add]
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add habR' with ha | hb
  · exact Or.inl ((hunit a).mpr ha)
  · exact Or.inr ((hunit b).mpr hb)

private lemma isLocalRing_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] (e : A ≃+* B) : IsLocalRing B := by
  have hnt : Nontrivial B := ⟨⟨e 1, e 0, fun h => one_ne_zero (e.injective h)⟩⟩
  refine @IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add B _ hnt ?_
  intro a b hab
  have h1 : IsUnit (e.symm a + e.symm b) := by
    rw [← map_add]
    exact hab.map e.symm.toRingHom
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h1 with ha | hb
  · exact Or.inl (by simpa using ha.map e.toRingHom)
  · exact Or.inr (by simpa using hb.map e.toRingHom)

private lemma stalk_surj_at {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (c : X.presheaf.stalk y.1) :
    ∃ (r : Γ(X, U)) (s : (hU.primeIdealOf y).asIdeal.primeCompl),
      c * (X.presheaf.germ U y.1 y.2).hom s.1 = (X.presheaf.germ U y.1 y.2).hom r := by
  have := hU.isLocalization_stalk y
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (hU.primeIdealOf y).asIdeal.primeCompl c
  exact ⟨r, s, hrs⟩

private lemma stalk_germ_mem_max_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (a : Γ(X, U)) :
    (X.presheaf.germ U y.1 y.2).hom a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) ↔
      a ∈ (hU.primeIdealOf y).asIdeal := by
  have := hU.isLocalization_stalk y
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk y.1)
    (hU.primeIdealOf y).asIdeal a

private lemma stalk_germ_map_unit {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (s : (hU.primeIdealOf y).asIdeal.primeCompl) :
    IsUnit ((X.presheaf.germ U y.1 y.2).hom s.1) := by
  have := hU.isLocalization_stalk y
  exact IsLocalization.map_units (X.presheaf.stalk y.1) s

private lemma stalk_germ_injective {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (hle : (hU.primeIdealOf y).asIdeal.primeCompl ≤ nonZeroDivisors Γ(X, U)) :
    Function.Injective (X.presheaf.germ U y.1 y.2).hom := by
  have := hU.isLocalization_stalk y
  exact IsLocalization.injective (M := (hU.primeIdealOf y).asIdeal.primeCompl)
    (X.presheaf.stalk y.1) hle

private lemma domain_primeCompl_le_nonZeroDivisors {A : Type u} [CommRing A] [IsDomain A]
    (Q : Ideal A) [Q.IsPrime] : Q.primeCompl ≤ nonZeroDivisors A :=
  fun _ hs => mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (by rw [h0]; exact Q.zero_mem))

private lemma stalkToFunctionField_injective (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Function.Injective (S_mo_375695.stalkToFunctionField X x) := by
  have hb := Scheme.isBasis_affineOpens X
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
  obtain ⟨U, hU, hxU, _⟩ := hb (U := ⊤) (x := x) trivial
  let xU : U := ⟨x, hxU⟩
  let gU : U := ⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hxU⟩
  have hdom : IsDomain Γ(X, U) := @IsIntegral.component_integral X _ U ⟨xU⟩
  let germ_x : Γ(X, U) →+* X.presheaf.stalk xU.1 := (X.presheaf.germ U xU.1 xU.2).hom
  let germ_g : Γ(X, U) →+* X.functionField := (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom
  have hcomm : (S_mo_375695.stalkToFunctionField X xU.1).comp germ_x = germ_g := by
    ext s
    exact congrArg (fun (f : Γ(X, U) ⟶ X.functionField) => f.hom s)
      (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := U) (y := xU.1) xU.2
        (genericPoint_specializes xU.1))
  have h_germ_g_inj : Function.Injective germ_g := by
    let Q := (hU.primeIdealOf gU).asIdeal
    have hle : Q.primeCompl ≤ nonZeroDivisors Γ(X, U) :=
      @domain_primeCompl_le_nonZeroDivisors Γ(X, U) _ hdom Q (hU.primeIdealOf gU).isPrime
    exact stalk_germ_injective hU gU hle
  intro a b hab
  rw [← sub_eq_zero] at hab ⊢
  rw [← map_sub] at hab
  set c := a - b
  obtain ⟨r, s, hrs⟩ := stalk_surj_at hU xU c
  have h0 : germ_g r = 0 := by
    have h1 := congrArg (S_mo_375695.stalkToFunctionField X xU.1) hrs
    rw [map_mul] at h1
    have hcomm_r : S_mo_375695.stalkToFunctionField X xU.1 (germ_x r) = germ_g r :=
      DFunLike.congr_fun hcomm r
    rw [hab, zero_mul, hcomm_r] at h1
    exact h1.symm
  have hr0 : r = 0 := h_germ_g_inj (h0.trans (map_zero germ_g).symm)
  rw [hr0, map_zero] at hrs
  exact (stalk_germ_map_unit hU xU s).mul_left_eq_zero.mp hrs

private lemma germ_overField_eq {k : Type u} [Field k] {X Z : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (i : Z ⟶ X) [IsIntegral X] [IsIntegral Z]
    (c : k) :
    let ζ := genericPoint Z
    let c₀ := (fX.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
    let g₀ := (X.presheaf.germ ⊤ (i.base ζ) trivial).hom c₀
    have : Nonempty (⊤ : X.Opens) := ⟨⟨i.base ζ, trivial⟩⟩
    have : Nonempty (⊤ : Z.Opens) := ⟨⟨ζ, trivial⟩⟩
    (S_mo_375695.stalkToFunctionField X (i.base ζ) g₀ =
      (X.germToFunctionField ⊤).hom c₀) ∧
    ((i.stalkMap ζ).hom g₀ =
      (Z.germToFunctionField ⊤).hom (((i ≫ fX).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) := by
  intro ζ c₀ g₀
  have : Nonempty (⊤ : X.Opens) := ⟨⟨i.base ζ, trivial⟩⟩
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨ζ, trivial⟩⟩
  constructor
  · exact congrArg (fun (f : Γ(X, ⊤) ⟶ X.functionField) => f.hom c₀)
      (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := ⊤) (y := i.base ζ) trivial
        (genericPoint_specializes (i.base ζ)))
  · have h1 := congrArg (fun (f : Γ(X, ⊤) ⟶ Z.functionField) => f.hom c₀)
      (Scheme.Hom.germ_stalkMap i ⊤ ζ trivial)
    exact h1.trans rfl

private lemma stalkToFunctionField_comp_stalkMap {X Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Z] (i : Z ⟶ X) (z : Z) :
    (S_mo_375695.stalkToFunctionField Z z).comp (i.stalkMap z).hom =
      (i.stalkMap (genericPoint Z)).hom.comp
        ((X.presheaf.stalkSpecializes ((genericPoint_specializes z).map i.continuous)).hom) := by
  ext a
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
  have hζV : genericPoint Z ∈ i ⁻¹ᵁ V := (genericPoint_specializes z).mem_open (i ⁻¹ᵁ V).isOpen hxV
  have h1 : (i.stalkMap z).hom ((X.presheaf.germ V (i.base z) hxV).hom s) =
      (Z.presheaf.germ (i ⁻¹ᵁ V) z hxV).hom ((i.app V).hom s) :=
    congrArg (fun (f : Γ(X, V) ⟶ Z.presheaf.stalk z) => f.hom s)
      (Scheme.Hom.germ_stalkMap i V z hxV)
  have h2 : S_mo_375695.stalkToFunctionField Z z ((Z.presheaf.germ (i ⁻¹ᵁ V) z hxV).hom ((i.app V).hom s)) =
      (Z.presheaf.germ (i ⁻¹ᵁ V) (genericPoint Z) hζV).hom ((i.app V).hom s) :=
    congrArg (fun (f : Γ(Z, i ⁻¹ᵁ V) ⟶ Z.functionField) => f.hom ((i.app V).hom s))
      (TopCat.Presheaf.germ_stalkSpecializes Z.presheaf (U := i ⁻¹ᵁ V) (y := z) hxV
        (genericPoint_specializes z))
  have h3 : (X.presheaf.stalkSpecializes ((genericPoint_specializes z).map i.continuous)).hom
      ((X.presheaf.germ V (i.base z) hxV).hom s) =
      (X.presheaf.germ V (i.base (genericPoint Z)) hζV).hom s :=
    congrArg (fun (f : Γ(X, V) ⟶ X.presheaf.stalk (i.base (genericPoint Z))) => f.hom s)
      (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := V) (y := i.base z) hxV
        ((genericPoint_specializes z).map i.continuous))
  have h4 : (i.stalkMap (genericPoint Z)).hom ((X.presheaf.germ V (i.base (genericPoint Z)) hζV).hom s) =
      (Z.presheaf.germ (i ⁻¹ᵁ V) (genericPoint Z) hζV).hom ((i.app V).hom s) :=
    congrArg (fun (f : Γ(X, V) ⟶ Z.functionField) => f.hom s)
      (Scheme.Hom.germ_stalkMap i V (genericPoint Z) hζV)
  change S_mo_375695.stalkToFunctionField Z z ((i.stalkMap z).hom ((X.presheaf.germ V (i.base z) hxV).hom s)) =
    (i.stalkMap (genericPoint Z)).hom
      ((X.presheaf.stalkSpecializes ((genericPoint_specializes z).map i.continuous)).hom
        ((X.presheaf.germ V (i.base z) hxV).hom s))
  rw [h1, h2, h3, h4]

private noncomputable def overringValuationSubring {K : Type u} [Field K]
    (T : ValuationSubring K) (O : Subring K) : ValuationSubring K :=
  let W_sub : Subring K :=
    { carrier := { x : K | ∃ (n : ℕ) (t : Fin n → T) (u : Fin n → O),
        x = ∑ j, (t j : K) * (u j : K) }
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n, t₁, u₁, rfl⟩ ⟨m, t₂, u₂, rfl⟩
        refine ⟨n + m, Fin.append t₁ t₂, Fin.append u₁ u₂, ?_⟩
        simp [Fin.sum_univ_add]
      neg_mem' := by
        rintro _ ⟨n, t, u, rfl⟩
        refine ⟨n, fun j => -(t j), u, ?_⟩
        simp [Finset.sum_neg_distrib]
      mul_mem' := by
        rintro _ _ ⟨n, t₁, u₁, rfl⟩ ⟨m, t₂, u₂, rfl⟩
        let e := finProdFinEquiv (m := n) (n := m)
        refine ⟨n * m, fun p => t₁ (e.symm p).1 * t₂ (e.symm p).2,
          fun p => u₁ (e.symm p).1 * u₂ (e.symm p).2, ?_⟩
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        push_cast
        ring }
  { toSubring := W_sub
    mem_or_inv_mem' := by
      intro x
      rcases T.mem_or_inv_mem x with hx | hx
      · exact Or.inl ⟨1, fun _ => ⟨x, hx⟩, fun _ => 1, by simp⟩
      · exact Or.inr ⟨1, fun _ => ⟨x⁻¹, hx⟩, fun _ => 1, by simp⟩ }

private lemma le_overringValuationSubring {K : Type u} [Field K]
    (T : ValuationSubring K) (O : Subring K) :
    T.toSubring ≤ (overringValuationSubring T O).toSubring := by
  intro x hx
  exact ⟨1, fun _ => ⟨x, hx⟩, fun _ => 1, by simp⟩

private lemma right_le_overringValuationSubring {K : Type u} [Field K]
    (T : ValuationSubring K) (O : Subring K) :
    O ≤ (overringValuationSubring T O).toSubring := by
  intro x hx
  exact ⟨1, fun _ => 1, fun _ => ⟨x, hx⟩, by simp⟩

private lemma mem_maximalIdeal_of_le_valuationSubring {K : Type u} [Field K]
    {T W : ValuationSubring K} (hTW : T.toSubring ≤ W.toSubring)
    {x : K} (hxT : x ∈ T) (hxW : (⟨x, hTW hxT⟩ : W) ∈ IsLocalRing.maximalIdeal W) :
    (⟨x, hxT⟩ : T) ∈ IsLocalRing.maximalIdeal T := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hxW ⊢
  intro hu
  apply hxW
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨⟨⟨(u : T).1, hTW (u : T).2⟩, ⟨((u⁻¹ : Tˣ) : T).1, hTW ((u⁻¹ : Tˣ) : T).2⟩,
    Subtype.ext (congrArg (fun z : T => (z : K)) (Units.mul_inv u)),
    Subtype.ext (congrArg (fun z : T => (z : K)) (Units.inv_mul u))⟩, ?_⟩
  exact Subtype.ext (congrArg (fun z : T => (z : K)) hu_eq)

private lemma isCenter_of_isAffineOpen_prime {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (W : ValuationSubring X.functionField)
    (hφ_mem : ∀ a : Γ(X, U), (@Scheme.germToFunctionField X _ U ⟨y⟩).hom a ∈ W)
    (hQ : (hU.primeIdealOf y).asIdeal =
      Ideal.comap ((@Scheme.germToFunctionField X _ U ⟨y⟩).hom.codRestrict W.toSubring hφ_mem)
        (IsLocalRing.maximalIdeal W)) :
    S_mo_375695.IsCenter X W y.1 := by
  let germ_y : Γ(X, U) →+* X.presheaf.stalk y.1 := (X.presheaf.germ U y.1 y.2).hom
  let germ_g : Γ(X, U) →+* X.functionField := (@Scheme.germToFunctionField X _ U ⟨y⟩).hom
  let φ_W : Γ(X, U) →+* W := germ_g.codRestrict W.toSubring hφ_mem
  have hcomm : (S_mo_375695.stalkToFunctionField X y.1).comp germ_y = germ_g := by
    ext s
    exact congrArg (fun (f : Γ(X, U) ⟶ X.functionField) => f.hom s)
      (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := U) (y := y.1) y.2
        (genericPoint_specializes y.1))
  let P := (hU.primeIdealOf y).asIdeal
  have hs_unit_W : ∀ s : P.primeCompl, IsUnit (φ_W s.1) := by
    intro s
    by_contra hnu
    have hmem : φ_W s.1 ∈ IsLocalRing.maximalIdeal W :=
      (IsLocalRing.mem_maximalIdeal (φ_W s.1)).mpr hnu
    have hs_in_P : s.1 ∈ P := by
      change s.1 ∈ (hU.primeIdealOf y).asIdeal
      rw [hQ]
      exact hmem
    exact s.2 hs_in_P
  have h_in : ∀ a : X.presheaf.stalk y.1, S_mo_375695.stalkToFunctionField X y.1 a ∈ W := by
    intro a
    obtain ⟨r, s, hrs⟩ := stalk_surj_at hU y a
    have h1 := congrArg (S_mo_375695.stalkToFunctionField X y.1) hrs
    rw [map_mul] at h1
    have hr_eq : S_mo_375695.stalkToFunctionField X y.1 (germ_y r) = germ_g r :=
      DFunLike.congr_fun hcomm r
    have hs_eq : S_mo_375695.stalkToFunctionField X y.1 (germ_y s.1) = germ_g s.1 :=
      DFunLike.congr_fun hcomm s.1
    rw [hr_eq, hs_eq] at h1
    obtain ⟨u, hu⟩ := hs_unit_W s
    have hprod : germ_g s.1 * ((u⁻¹ : Wˣ) : W).1 = 1 := by
      have h1' : φ_W s.1 * (u⁻¹ : Wˣ) = 1 := by rw [← hu]; exact u.mul_inv
      exact congrArg Subtype.val h1'
    have hs_ne : germ_g s.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact zero_ne_one hprod
    have h_inv_mem : (germ_g s.1)⁻¹ ∈ W := by
      rw [inv_eq_of_mul_eq_one_right hprod]
      exact ((u⁻¹ : Wˣ) : W).2
    have ha_eq : S_mo_375695.stalkToFunctionField X y.1 a = germ_g r * (germ_g s.1)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq hs_ne h1
    rw [ha_eq]
    exact W.toSubring.mul_mem (hφ_mem r) h_inv_mem
  refine ⟨h_in, ⟨fun a ha => ?_⟩⟩
  by_contra h_nonunit
  have h_nonunit_m : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) :=
    (IsLocalRing.mem_maximalIdeal a).mpr h_nonunit
  obtain ⟨r, s, hrs⟩ := stalk_surj_at hU y a
  have hr_mem : r ∈ P := by
    have h_germ_r_m : germ_y r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) := by
      rw [← hrs]
      exact Ideal.mul_mem_right (germ_y s.1) _ h_nonunit_m
    exact (stalk_germ_mem_max_iff hU y r).mp h_germ_r_m
  have hr_mW : φ_W r ∈ IsLocalRing.maximalIdeal W := by
    change r ∈ Ideal.comap φ_W (IsLocalRing.maximalIdeal W)
    rw [← hQ]
    exact hr_mem
  let map_y := (S_mo_375695.stalkToFunctionField X y.1).codRestrict W.toSubring h_in
  have hprod_W : map_y a * φ_W s.1 = φ_W r := by
    ext
    have h1 := congrArg (S_mo_375695.stalkToFunctionField X y.1) hrs
    rw [map_mul] at h1
    have hr_eq : S_mo_375695.stalkToFunctionField X y.1 (germ_y r) = germ_g r :=
      DFunLike.congr_fun hcomm r
    have hs_eq : S_mo_375695.stalkToFunctionField X y.1 (germ_y s.1) = germ_g s.1 :=
      DFunLike.congr_fun hcomm s.1
    change S_mo_375695.stalkToFunctionField X y.1 a * germ_g s.1 = germ_g r
    rw [← hr_eq, ← hs_eq]
    exact h1
  have h_in_mW : φ_W s.1 ∈ IsLocalRing.maximalIdeal W := by
    obtain ⟨u, hu⟩ := ha
    have h2 : φ_W r * (u⁻¹ : Wˣ) = φ_W s.1 := by
      calc φ_W r * (u⁻¹ : Wˣ) = (map_y a * φ_W s.1) * (u⁻¹ : Wˣ) := by rw [← hprod_W]
        _ = (map_y a * (u⁻¹ : Wˣ)) * φ_W s.1 := by ring
        _ = 1 * φ_W s.1 := by rw [← hu, u.mul_inv]
        _ = φ_W s.1 := one_mul _
    rw [← h2]
    exact Ideal.mul_mem_right ((u⁻¹ : Wˣ) : W) _ hr_mW
  have hs_in_P : s.1 ∈ (hU.primeIdealOf y).asIdeal := by
    have hs_comap : s.1 ∈ Ideal.comap ((@Scheme.germToFunctionField X _ U ⟨y⟩).hom.codRestrict W.toSubring hφ_mem)
        (IsLocalRing.maximalIdeal W) := h_in_mW
    exact Eq.mp (congrArg (fun (I : Ideal Γ(X, U)) => s.1 ∈ I) hQ.symm) hs_comap
  exact s.2 hs_in_P

end Helpers

private theorem solution_aux :
    ∀ {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
      [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX],
      (∀ T : ValuationSubring X.functionField, S_mo_375695.OverField X fX T →
        ∃! x : X, S_mo_375695.IsCenter X T x) →
      ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion i]
        (R : ValuationSubring Z.functionField), S_mo_375695.OverField Z (i ≫ fX) R →
        ∃! z : Z, S_mo_375695.IsCenter Z R z := by
  intro k _ X fX _ _ _ hX Z i _ _ R hR
  let ζ : Z := genericPoint Z
  let π : X.presheaf.stalk (i.base ζ) →+* Z.functionField := (i.stalkMap ζ).hom
  have hπ_surj : Function.Surjective π := i.stalkMap_surjective ζ
  have : IsLocalHom π := inferInstance
  let S_sub : Subring (X.presheaf.stalk (i.base ζ)) := R.toSubring.comap π
  have hR_loc : IsLocalRing R.toSubring := inferInstanceAs (IsLocalRing R)
  have hS_loc : IsLocalRing S_sub := @isLocalRing_comap_of_surjective _ _ _ _ _ _ π _ hπ_surj R.toSubring hR_loc
  let ι_ζ : X.presheaf.stalk (i.base ζ) →+* X.functionField :=
    S_mo_375695.stalkToFunctionField X (i.base ζ)
  have hι_ζ_inj : Function.Injective ι_ζ := stalkToFunctionField_injective X (i.base ζ)
  let S_map : Subring X.functionField := S_sub.map ι_ζ
  let e_S : S_sub ≃+* S_map := S_sub.equivMapOfInjective ι_ζ hι_ζ_inj
  have hSmap_loc : IsLocalRing S_map := @isLocalRing_of_ringEquiv S_sub S_map _ _ hS_loc e_S
  let S_local : LocalSubring X.functionField := @LocalSubring.mk X.functionField _ S_map hSmap_loc
  obtain ⟨T, hST⟩ := LocalSubring.exists_le_valuationSubring S_local
  have hST_sub : S_map ≤ T.toSubring := hST.1
  have hST_loc : IsLocalHom (Subring.inclusion hST_sub) := hST.2
  -- Transferring non-units from R along S_sub -> S_map -> T
  let π_res : S_sub →+* R :=
    { toFun := fun q => ⟨π q.1, q.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun p q => Subtype.ext (map_mul π p.1 q.1)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun p q => Subtype.ext (map_add π p.1 q.1) }
  have h_R_nonunit_to_T : ∀ {b : X.presheaf.stalk (i.base ζ)} (hb : π b ∈ R),
      ¬ IsUnit (⟨π b, hb⟩ : R) →
      ∃ hm : ι_ζ b ∈ T, (⟨ι_ζ b, hm⟩ : T) ∈ IsLocalRing.maximalIdeal T := by
    intro b hb hnu_R
    have hb_S : b ∈ S_sub := hb
    have hnu_S : ¬ IsUnit (⟨b, hb_S⟩ : S_sub) := fun hu => hnu_R (hu.map π_res)
    have hnu_map : ¬ IsUnit (⟨ι_ζ b, ⟨b, hb_S, rfl⟩⟩ : S_map) := by
      intro hu
      apply hnu_S
      have heq : (⟨b, hb_S⟩ : S_sub) = e_S.symm ⟨ι_ζ b, ⟨b, hb_S, rfl⟩⟩ :=
        (e_S.symm_apply_apply ⟨b, hb_S⟩).symm
      rw [heq]
      exact hu.map e_S.symm.toRingHom
    refine ⟨hST_sub ⟨b, hb_S, rfl⟩, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hnu_map (@isUnit_of_map_unit _ _ _ _ _ _ _ hST_loc ⟨ι_ζ b, ⟨b, hb_S, rfl⟩⟩ hu)
  have hT_over : S_mo_375695.OverField X fX T := by
    intro c
    have hc := germ_overField_eq fX i c
    let c₀ := (fX.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
    let g₀ := (X.presheaf.germ ⊤ (i.base ζ) trivial).hom c₀
    have hg₀_S : g₀ ∈ S_sub := by
      show π g₀ ∈ R
      rw [hc.2]
      exact hR c
    have : Nonempty (⊤ : X.Opens) := ⟨⟨i.base ζ, trivial⟩⟩
    change (X.germToFunctionField ⊤).hom c₀ ∈ T
    rw [← hc.1]
    exact hST_sub ⟨g₀, hg₀_S, rfl⟩
  obtain ⟨x, hxT, hxT_uniq⟩ := hX T hT_over
  -- Composite valuation subring W = T · O_{X, i(ζ)}
  let O_ζ : Subring X.functionField := ι_ζ.range
  let W := overringValuationSubring T O_ζ
  have hTW : T.toSubring ≤ W.toSubring := le_overringValuationSubring T O_ζ
  have hOW : O_ζ ≤ W.toSubring := right_le_overringValuationSubring T O_ζ
  have hW_over : S_mo_375695.OverField X fX W := fun c => hTW (hT_over c)
  have h_mζ_mT : ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i.base ζ)),
      ∃ hm : ι_ζ m ∈ T, (⟨ι_ζ m, hm⟩ : T) ∈ IsLocalRing.maximalIdeal T := by
    intro m hm
    have hπm0 : π m = 0 := by
      have h_in : ¬ IsUnit (π m) := by
        rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
        exact map_nonunit π m hm
      by_contra hne
      exact h_in (Ne.isUnit hne)
    have hm_R : π m ∈ R := by rw [hπm0]; exact R.zero_mem
    refine h_R_nonunit_to_T hm_R ?_
    intro ⟨u, hu⟩
    have h0 : (⟨π m, hm_R⟩ : R) = 0 := Subtype.ext hπm0
    rw [← hu] at h0
    have hu0 : (1 : R) = 0 := by
      calc (1 : R) = (u⁻¹ : Rˣ) * u := u.inv_mul.symm
        _ = (u⁻¹ : Rˣ) * 0 := by rw [h0]
        _ = 0 := mul_zero _
    exact one_ne_zero (congrArg Subtype.val hu0)
  have hW_center_ζ : S_mo_375695.IsCenter X W (i.base ζ) := by
    have h_in : ∀ a, ι_ζ a ∈ W := fun a => hOW ⟨a, rfl⟩
    refine ⟨h_in, ⟨fun a ha => ?_⟩⟩
    by_contra ha_nonunit
    have ha_m : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i.base ζ)) :=
      (IsLocalRing.mem_maximalIdeal a).mpr ha_nonunit
    obtain ⟨u, hu⟩ := ha
    have hu' : (u : W) = ⟨ι_ζ a, h_in a⟩ := hu
    have ha_inv : ι_ζ a * ((u⁻¹ : Wˣ) : W).1 = 1 := by
      have h1 : (⟨ι_ζ a, h_in a⟩ : W) * (u⁻¹ : Wˣ) = 1 := by
        rw [← hu']
        exact u.mul_inv
      exact congrArg Subtype.val h1
    rcases ((u⁻¹ : Wˣ) : W).2 with ⟨n, t, w, hw⟩
    choose a_seq ha_seq using fun j : Fin n => (w j).2
    let term : Fin n → T := fun j =>
      t j * ⟨ι_ζ (a * a_seq j), (h_mζ_mT (a * a_seq j) (Ideal.mul_mem_right (a_seq j) _ ha_m)).1⟩
    have h_term_mem : ∀ j : Fin n, term j ∈ IsLocalRing.maximalIdeal T := fun j => by
      change t j * ⟨ι_ζ (a * a_seq j), _⟩ ∈ IsLocalRing.maximalIdeal T
      exact (IsLocalRing.maximalIdeal T).mul_mem_left (t j)
        (h_mζ_mT (a * a_seq j) (Ideal.mul_mem_right (a_seq j) _ ha_m)).2
    have hsum_mem : (∑ j : Fin n, term j) ∈ IsLocalRing.maximalIdeal T :=
      Ideal.sum_mem _ (fun j _ => h_term_mem j)
    have hsum_eq_one : (∑ j : Fin n, term j) = 1 := by
      ext
      push_cast [term]
      have hsum_val : ∑ j : Fin n, (t j : X.functionField) * ι_ζ (a * a_seq j) =
          ι_ζ a * ∑ j : Fin n, (t j : X.functionField) * (w j : X.functionField) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, ha_seq j]
        ring
      rw [hsum_val, ← hw, ha_inv]
    rw [hsum_eq_one] at hsum_mem
    exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr hsum_mem)
  obtain ⟨y₀, _, hy₀_uniq⟩ := hX W hW_over
  -- Pull back m_W on an affine open neighborhood U of x
  have hb := Scheme.isBasis_affineOpens X
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
  obtain ⟨U, hU, hxU, _⟩ := hb (U := ⊤) (x := x) trivial
  let xU : U := ⟨x, hxU⟩
  obtain ⟨hxT_in, hxT_loc⟩ := hxT
  have hcomm_x : (S_mo_375695.stalkToFunctionField X xU.1).comp (X.presheaf.germ U xU.1 xU.2).hom =
      (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom := by
    ext s
    exact congrArg (fun (f : Γ(X, U) ⟶ X.functionField) => f.hom s)
      (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := U) (y := xU.1) xU.2
        (genericPoint_specializes xU.1))
  have hφ_T : ∀ a : Γ(X, U), (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom a ∈ T := by
    intro a
    rw [← DFunLike.congr_fun hcomm_x a]
    exact hxT_in _
  have hφ_W : ∀ a : Γ(X, U), (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom a ∈ W :=
    fun a => hTW (hφ_T a)
  let φ_T : Γ(X, U) →+* T := (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom.codRestrict T.toSubring hφ_T
  let φ_W : Γ(X, U) →+* W := (@Scheme.germToFunctionField X _ U ⟨xU⟩).hom.codRestrict W.toSubring hφ_W
  let Q : PrimeSpectrum Γ(X, U) := PrimeSpectrum.comap φ_W (IsLocalRing.closedPoint W)
  let P : PrimeSpectrum Γ(X, U) := hU.primeIdealOf xU
  have hQP : Q ≤ P := by
    intro a ha
    have ha_mW : φ_W a ∈ IsLocalRing.maximalIdeal W := ha
    have ha_mT : φ_T a ∈ IsLocalRing.maximalIdeal T :=
      mem_maximalIdeal_of_le_valuationSubring hTW (hφ_T a) ha_mW
    have ha_stalk : (X.presheaf.germ U xU.1 xU.2).hom a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk xU.1) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have huT : IsUnit (φ_T a) := by
        have heq : φ_T a = ((S_mo_375695.stalkToFunctionField X xU.1).codRestrict T.toSubring hxT_in)
            ((X.presheaf.germ U xU.1 xU.2).hom a) := by
          ext
          exact (DFunLike.congr_fun hcomm_x a).symm
        rw [heq]
        exact hu.map _
      exact (IsLocalRing.mem_maximalIdeal (φ_T a)).mp ha_mT huT
    exact (stalk_germ_mem_max_iff hU xU a).mp ha_stalk
  let y_U : U := hU.isoSpec.inv.base Q
  have hQ_prime : hU.primeIdealOf y_U = Q := by
    change hU.isoSpec.hom.base (hU.isoSpec.inv.base Q) = Q
    let idS : Spec Γ(X, U) ⟶ Spec Γ(X, U) := 𝟙 _
    have h1 : (hU.isoSpec.inv ≫ hU.isoSpec.hom).base Q = idS.base Q :=
      congrArg (fun (f : Spec Γ(X, U) ⟶ Spec Γ(X, U)) => f.base Q) hU.isoSpec.inv_hom_id
    rw [Scheme.Hom.comp_base] at h1
    have hid : idS.base Q = Q := congrArg (fun g => g Q) (Scheme.Hom.id_base (Spec Γ(X, U)))
    exact h1.trans hid
  have hx_prime : hU.isoSpec.inv.base P = xU := by
    change hU.isoSpec.inv.base (hU.isoSpec.hom.base xU) = xU
    let idU : (U : Scheme) ⟶ (U : Scheme) := 𝟙 _
    have h1 : (hU.isoSpec.hom ≫ hU.isoSpec.inv).base xU = idU.base xU :=
      congrArg (fun (f : (U : Scheme) ⟶ (U : Scheme)) => f.base xU) hU.isoSpec.hom_inv_id
    rw [Scheme.Hom.comp_base] at h1
    have hid : idU.base xU = xU := congrArg (fun g => g xU) (Scheme.Hom.id_base (U : Scheme))
    exact h1.trans hid
  have hy_spec_x : y_U.1 ⤳ x := by
    have h_spec_Q_P : Q ⤳ P := (PrimeSpectrum.le_iff_specializes Q P).mp hQP
    have h1 : y_U ⤳ xU := by
      rw [← hx_prime]
      exact h_spec_Q_P.map hU.isoSpec.inv.continuous
    exact h1.map continuous_subtype_val
  have hφ_mem_y : ∀ a : Γ(X, U), (@Scheme.germToFunctionField X _ U ⟨y_U⟩).hom a ∈ W :=
    fun a => hφ_W a
  have hW_center_y : S_mo_375695.IsCenter X W y_U.1 :=
    isCenter_of_isAffineOpen_prime hU y_U W hφ_mem_y (by rw [hQ_prime]; rfl)
  have hy_eq_ζ : y_U.1 = i.base ζ :=
    (hy₀_uniq y_U.1 hW_center_y).trans (hy₀_uniq (i.base ζ) hW_center_ζ).symm
  have hζ_spec_x : i.base ζ ⤳ x := hy_eq_ζ ▸ hy_spec_x
  have hx_range : x ∈ Set.range i.base :=
    hζ_spec_x.mem_closed i.isClosedEmbedding.isClosed_range ⟨ζ, rfl⟩
  obtain ⟨z, hzx⟩ := hx_range
  have h_spec_ι_compat : ∀ (z' : Z),
      ι_ζ.comp (X.presheaf.stalkSpecializes ((genericPoint_specializes z').map i.continuous)).hom =
        S_mo_375695.stalkToFunctionField X (i.base z') := by
    intro z'
    ext a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    have hζV : i.base ζ ∈ V := ((genericPoint_specializes z').map i.continuous).mem_open V.isOpen hxV
    have h1 : (X.presheaf.stalkSpecializes ((genericPoint_specializes z').map i.continuous)).hom
        ((X.presheaf.germ V (i.base z') hxV).hom s) =
        (X.presheaf.germ V (i.base ζ) hζV).hom s :=
      congrArg (fun (f : Γ(X, V) ⟶ X.presheaf.stalk (i.base ζ)) => f.hom s)
        (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := V) (y := i.base z') hxV
          ((genericPoint_specializes z').map i.continuous))
    have h2 : ι_ζ ((X.presheaf.germ V (i.base ζ) hζV).hom s) =
        (@Scheme.germToFunctionField X _ V ⟨⟨i.base z', hxV⟩⟩).hom s :=
      congrArg (fun (f : Γ(X, V) ⟶ X.functionField) => f.hom s)
        (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := V) (y := i.base ζ) hζV
          (genericPoint_specializes (i.base ζ)))
    have h3 : S_mo_375695.stalkToFunctionField X (i.base z') ((X.presheaf.germ V (i.base z') hxV).hom s) =
        (@Scheme.germToFunctionField X _ V ⟨⟨i.base z', hxV⟩⟩).hom s :=
      congrArg (fun (f : Γ(X, V) ⟶ X.functionField) => f.hom s)
        (TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := V) (y := i.base z') hxV
          (genericPoint_specializes (i.base z')))
    change ι_ζ ((X.presheaf.stalkSpecializes _).hom ((X.presheaf.germ V (i.base z') hxV).hom s)) =
      S_mo_375695.stalkToFunctionField X (i.base z') ((X.presheaf.germ V (i.base z') hxV).hom s)
    rw [h1, h2, h3]
  have hz_center : S_mo_375695.IsCenter Z R z := by
    have hxT_at_z : S_mo_375695.IsCenter X T (i.base z) := hzx ▸ ⟨hxT_in, hxT_loc⟩
    obtain ⟨hxz_in, hxz_loc⟩ := hxT_at_z
    let spec_xz : X.presheaf.stalk (i.base z) →+* X.presheaf.stalk (i.base ζ) :=
      (X.presheaf.stalkSpecializes ((genericPoint_specializes z).map i.continuous)).hom
    have h_into_S : ∀ a : X.presheaf.stalk (i.base z), π (spec_xz a) ∈ R := by
      intro a
      by_contra h_notin
      have h_inv_R : (π (spec_xz a))⁻¹ ∈ R := by
        rcases R.mem_or_inv_mem (π (spec_xz a)) with hm | hm
        · exact False.elim (h_notin hm)
        · exact hm
      have h_inv_nuR : ¬ IsUnit (⟨(π (spec_xz a))⁻¹, h_inv_R⟩ : R) := by
        intro ⟨u, hu⟩
        have h_eq_val : (u : R).1 = (π (spec_xz a))⁻¹ := congrArg Subtype.val hu
        have hmul : (u : R).1 * ((u⁻¹ : Rˣ) : R).1 = 1 := congrArg Subtype.val u.mul_inv
        rw [h_eq_val] at hmul
        have h_inv_eq : ((u⁻¹ : Rˣ) : R).1 = π (spec_xz a) := by
          have := inv_eq_of_mul_eq_one_right hmul
          rw [inv_inv] at this
          exact this.symm
        exact h_notin (by rw [← h_inv_eq]; exact ((u⁻¹ : Rˣ) : R).2)
      obtain ⟨b, hb⟩ := hπ_surj (π (spec_xz a))⁻¹
      have hb_R : π b ∈ R := by rw [hb]; exact h_inv_R
      have hb_nu : ¬ IsUnit (⟨π b, hb_R⟩ : R) := by
        intro ⟨u, hu⟩
        apply h_inv_nuR
        exact ⟨u, Subtype.ext ((congrArg Subtype.val hu).trans hb)⟩
      obtain ⟨hb_T, hb_mT⟩ := h_R_nonunit_to_T hb_R hb_nu
      have h_ab_1 : spec_xz a * b - 1 ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i.base ζ)) := by
        have hπ_zero : π (spec_xz a * b - 1) = 0 := by
          rw [map_sub, map_mul, map_one, hb]
          have hne : π (spec_xz a) ≠ 0 := by
            intro h0
            rw [h0] at h_notin
            exact h_notin R.zero_mem
          rw [mul_inv_cancel₀ hne, sub_self]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have huB : IsUnit (π (spec_xz a * b - 1)) := hu.map π
        rw [hπ_zero] at huB
        exact not_isUnit_zero huB
      obtain ⟨h_diff_T, h_diff_mT⟩ := h_mζ_mT _ h_ab_1
      have h_a_T : ι_ζ (spec_xz a) ∈ T := by
        have ha_eq := DFunLike.congr_fun (h_spec_ι_compat z) a
        change ι_ζ (spec_xz a) = S_mo_375695.stalkToFunctionField X (i.base z) a at ha_eq
        rw [ha_eq]
        exact hxz_in a
      have h1_in_mT : (1 : T) ∈ IsLocalRing.maximalIdeal T := by
        have hprod_mT : (⟨ι_ζ (spec_xz a), h_a_T⟩ : T) * ⟨ι_ζ b, hb_T⟩ ∈ IsLocalRing.maximalIdeal T :=
          Ideal.mul_mem_left _ _ hb_mT
        have hsub := Ideal.sub_mem (IsLocalRing.maximalIdeal T) hprod_mT h_diff_mT
        have heq1 : (⟨ι_ζ (spec_xz a), h_a_T⟩ : T) * ⟨ι_ζ b, hb_T⟩ - ⟨ι_ζ (spec_xz a * b - 1), h_diff_T⟩ = 1 := by
          apply Subtype.ext
          push_cast
          rw [← map_mul, ← map_sub]
          ring_nf
          exact map_one ι_ζ
        rwa [heq1] at hsub
      exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr h1_in_mT)
    have h_R_in : ∀ w : Z.presheaf.stalk z, S_mo_375695.stalkToFunctionField Z z w ∈ R := by
      intro w
      obtain ⟨a, rfl⟩ := i.stalkMap_surjective z w
      have hsq := DFunLike.congr_fun (stalkToFunctionField_comp_stalkMap i z) a
      change S_mo_375695.stalkToFunctionField Z z ((i.stalkMap z).hom a) = π (spec_xz a) at hsq
      rw [hsq]
      exact h_into_S a
    refine ⟨h_R_in, ⟨fun w hw => ?_⟩⟩
    obtain ⟨a, rfl⟩ := i.stalkMap_surjective z w
    have h_unit_a : IsUnit a := by
      by_contra ha_nu
      have ha_mT : (⟨S_mo_375695.stalkToFunctionField X (i.base z) a, hxz_in a⟩ : T) ∈
          IsLocalRing.maximalIdeal T := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ha_nu (@isUnit_of_map_unit _ _ _ _ _ _ _ hxz_loc a hu)
      have hw_eq : (⟨π (spec_xz a), h_into_S a⟩ : R) =
          ((S_mo_375695.stalkToFunctionField Z z).codRestrict R.toSubring h_R_in) ((i.stalkMap z).hom a) := by
        ext
        exact (DFunLike.congr_fun (stalkToFunctionField_comp_stalkMap i z) a).symm
      rw [← hw_eq] at hw
      obtain ⟨u, hu⟩ := hw
      have h_inv_R : (π (spec_xz a))⁻¹ ∈ R := by
        have hprod : (π (spec_xz a)) * ((u⁻¹ : Rˣ) : R).1 = 1 := by
          have h1 : (⟨π (spec_xz a), h_into_S a⟩ : R) * (u⁻¹ : Rˣ) = 1 := by
            rw [← hu]; exact u.mul_inv
          exact congrArg Subtype.val h1
        rw [inv_eq_of_mul_eq_one_right hprod]
        exact ((u⁻¹ : Rˣ) : R).2
      obtain ⟨b, hb⟩ := hπ_surj (π (spec_xz a))⁻¹
      have hb_S : b ∈ S_sub := by show π b ∈ R; rw [hb]; exact h_inv_R
      have hb_T : ι_ζ b ∈ T := hST_sub ⟨b, hb_S, rfl⟩
      have h_ab_1 : spec_xz a * b - 1 ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i.base ζ)) := by
        have hπ_zero : π (spec_xz a * b - 1) = 0 := by
          rw [map_sub, map_mul, map_one, hb]
          have hne : π (spec_xz a) ≠ 0 := by
            intro h0
            have hu0 : (u : R) = 0 := by rw [hu]; exact Subtype.ext h0
            have h10 : (1 : R) = 0 := by
              calc (1 : R) = (u⁻¹ : Rˣ) * u := u.inv_mul.symm
                _ = (u⁻¹ : Rˣ) * 0 := by rw [hu0]
                _ = 0 := mul_zero _
            exact one_ne_zero (congrArg Subtype.val h10)
          rw [mul_inv_cancel₀ hne, sub_self]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        have huB : IsUnit (π (spec_xz a * b - 1)) := hu'.map π
        rw [hπ_zero] at huB
        exact not_isUnit_zero huB
      obtain ⟨h_diff_T, h_diff_mT⟩ := h_mζ_mT _ h_ab_1
      have ha_T : ι_ζ (spec_xz a) ∈ T := by
        have ha_eq := DFunLike.congr_fun (h_spec_ι_compat z) a
        change ι_ζ (spec_xz a) = S_mo_375695.stalkToFunctionField X (i.base z) a at ha_eq
        rw [ha_eq]
        exact hxz_in a
      have ha_mT' : (⟨ι_ζ (spec_xz a), ha_T⟩ : T) ∈ IsLocalRing.maximalIdeal T := by
        have ha_eq := DFunLike.congr_fun (h_spec_ι_compat z) a
        change ι_ζ (spec_xz a) = S_mo_375695.stalkToFunctionField X (i.base z) a at ha_eq
        have heqT : (⟨ι_ζ (spec_xz a), ha_T⟩ : T) = ⟨S_mo_375695.stalkToFunctionField X (i.base z) a, hxz_in a⟩ :=
          Subtype.ext ha_eq
        rw [heqT]
        exact ha_mT
      have h1_in_mT : (1 : T) ∈ IsLocalRing.maximalIdeal T := by
        have hprod_mT : (⟨ι_ζ (spec_xz a), ha_T⟩ : T) * ⟨ι_ζ b, hb_T⟩ ∈ IsLocalRing.maximalIdeal T :=
          Ideal.mul_mem_right _ _ ha_mT'
        have hsub := Ideal.sub_mem (IsLocalRing.maximalIdeal T) hprod_mT h_diff_mT
        have heq1 : (⟨ι_ζ (spec_xz a), ha_T⟩ : T) * ⟨ι_ζ b, hb_T⟩ - ⟨ι_ζ (spec_xz a * b - 1), h_diff_T⟩ = 1 := by
          apply Subtype.ext
          push_cast
          rw [← map_mul, ← map_sub]
          ring_nf
          exact map_one ι_ζ
        rwa [heq1] at hsub
      exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr h1_in_mT)
    exact h_unit_a.map (i.stalkMap z).hom
  refine ⟨z, hz_center, fun z' hz' => ?_⟩
  obtain ⟨hz'_in, hz'_loc⟩ := hz'
  let spec_xz' : X.presheaf.stalk (i.base z') →+* X.presheaf.stalk (i.base ζ) :=
    (X.presheaf.stalkSpecializes ((genericPoint_specializes z').map i.continuous)).hom
  have hz'_S : ∀ a : X.presheaf.stalk (i.base z'), spec_xz' a ∈ S_sub := by
    intro a
    show π (spec_xz' a) ∈ R
    have hsq := DFunLike.congr_fun (stalkToFunctionField_comp_stalkMap i z') a
    change S_mo_375695.stalkToFunctionField Z z' ((i.stalkMap z').hom a) = π (spec_xz' a) at hsq
    rw [← hsq]
    exact hz'_in ((i.stalkMap z').hom a)
  have hz'_T_in : ∀ a : X.presheaf.stalk (i.base z'), S_mo_375695.stalkToFunctionField X (i.base z') a ∈ T := by
    intro a
    have ha_eq := DFunLike.congr_fun (h_spec_ι_compat z') a
    change ι_ζ (spec_xz' a) = S_mo_375695.stalkToFunctionField X (i.base z') a at ha_eq
    rw [← ha_eq]
    exact hST_sub ⟨spec_xz' a, hz'_S a, rfl⟩
  have hz'_T : S_mo_375695.IsCenter X T (i.base z') := by
    refine ⟨hz'_T_in, ⟨fun a ha => ?_⟩⟩
    by_contra ha_nu
    have hia_nu : ¬ IsUnit ((i.stalkMap z').hom a) := by
      intro hu
      exact ha_nu (isUnit_of_map_unit (i.stalkMap z').hom a hu)
    have hR_nu : ¬ IsUnit (⟨π (spec_xz' a), hz'_S a⟩ : R) := by
      intro hu
      apply hia_nu
      have h_eq : (⟨π (spec_xz' a), hz'_S a⟩ : R) =
          ((S_mo_375695.stalkToFunctionField Z z').codRestrict R.toSubring hz'_in)
            ((i.stalkMap z').hom a) := by
        ext
        exact (DFunLike.congr_fun (stalkToFunctionField_comp_stalkMap i z') a).symm
      rw [h_eq] at hu
      exact @isUnit_of_map_unit _ _ _ _ _ _ _ hz'_loc _ hu
    obtain ⟨h_bT, h_bmT⟩ := h_R_nonunit_to_T (hz'_S a) hR_nu
    have ha_eq := DFunLike.congr_fun (h_spec_ι_compat z') a
    change ι_ζ (spec_xz' a) = S_mo_375695.stalkToFunctionField X (i.base z') a at ha_eq
    have h_m_eq : (⟨S_mo_375695.stalkToFunctionField X (i.base z') a, hz'_T_in a⟩ : T) ∈
        IsLocalRing.maximalIdeal T := by
      have heqT : (⟨S_mo_375695.stalkToFunctionField X (i.base z') a, hz'_T_in a⟩ : T) =
          ⟨ι_ζ (spec_xz' a), h_bT⟩ := Subtype.ext ha_eq.symm
      rw [heqT]
      exact h_bmT
    have h_nu_T : ¬ IsUnit (⟨S_mo_375695.stalkToFunctionField X (i.base z') a, hz'_T_in a⟩ : T) :=
      (IsLocalRing.mem_maximalIdeal _).mp h_m_eq
    exact h_nu_T ha
  have hiz'_eq : i.base z' = x := hxT_uniq (i.base z') hz'_T
  exact i.isClosedEmbedding.injective (hiz'_eq.trans hzx.symm)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_375695.main := OMA.solution_aux
