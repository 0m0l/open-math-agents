import Mathlib

/-!
# Twist of ℙ¹_ℚ with no closed immersion into ℙ¹_ℚ

Source: https://mathoverflow.net/questions/275294 (comment `[2]` on the question).

The question asks whether, given a curve `X` over a number field `K`, an embedding
`φ : X ↪ ℙⁿ_K`, and a twist `X'` of `X` over `K`, there is an induced embedding of `X'`
into `ℙⁿ_K` over `K` (in the question as currently edited, a `K`-rational point hypothesis
on `X'` was added after comment `[2]`).

Comment `[2]` refutes the unamended question (without assuming `X'(K) ≠ ∅`): take `X = ℙ¹`
and `φ = id`; any nontrivial twist of `ℙ¹` is isomorphic to a plane conic, which admits no
embedding into `ℙ¹` over `K`.

Here we formalize this counterexample over `ℚ` using the smooth plane conic
`C : x² + y² + z² = 0`:
- `P1 R` is glued from two copies of `Spec R[X]` along `Spec R[X, X⁻¹]` via `X ↦ X⁻¹`.
- `Conic R` is glued from two copies of `Spec (R[u, v] / (1 + u² + v²))` (the affine charts
  `x ≠ 0` and `y ≠ 0` of `x² + y² + z² = 0`) along `Spec ((R[u, v] / (1 + u² + v²))[u⁻¹])`
  via the involution `(u, v) ↦ (u⁻¹, v u⁻¹)`.

We state that for `P1 := P1 ℚ` and `C := Conic ℚ` with structure morphisms `πP`, `πC` to
`Spec ℚ` and base change along `sL : Spec (AlgebraicClosure ℚ) ⟶ Spec ℚ`:
1. `C` is a twist of `P1`: `pullback πC sL ≅ pullback πP sL` over `Spec (AlgebraicClosure ℚ)`.
2. `C` is nontrivial: `C` has no `ℚ`-rational point (and hence is not isomorphic to `P1` over
   `Spec ℚ`).
3. `C` admits no closed immersion into `P1` over `Spec ℚ`.

This file formalizes the concrete `ℚ` counterexample `x² + y² + z² = 0` from comment `[2]`,
rather than classifying all twists of `ℙ¹` over arbitrary number fields or formalizing the
amended question (which assumes a `K`-rational point).

Credit: @yhay81
-/

namespace OMA.S_mo_275294

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Glue two schemes `U₀` and `U₁` along open immersions from a common scheme `V` via an
involutive transition map `t : V ⟶ V`, constructed directly over `Bool` with no `eqToHom`. -/
noncomputable def twoChartGlue (U₀ U₁ V : Scheme.{0})
    (f₀ : V ⟶ U₀) (f₁ : V ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (t : V ⟶ V) (ht : t ≫ t = 𝟙 V) : Scheme.GlueData.{0} where
  J := Bool
  U
    | false => U₀
    | true => U₁
  V
    | (false, false) => U₀
    | (true, true) => U₁
    | (false, true) => V
    | (true, false) => V
  f
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => f₀
    | true, false => f₁
  f_mono i j := by cases i <;> cases j <;> dsimp <;> infer_instance
  f_hasPullback _ _ _ := inferInstance
  f_id i := by cases i <;> dsimp <;> infer_instance
  t
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => t
    | true, false => t
  t_id i := by cases i <;> rfl
  t'
    | false, false, false => (pullbackSymmetry _ _).hom
    | true, true, true => (pullbackSymmetry _ _).hom
    | false, false, true => (pullbackSymmetry _ _).hom
    | true, true, false => (pullbackSymmetry _ _).hom
    | false, true, false =>
      pullback.lift (pullback.fst f₀ (𝟙 U₀) ≫ t) (pullback.fst f₀ (𝟙 U₀) ≫ t) rfl
    | true, false, true =>
      pullback.lift (pullback.fst f₁ (𝟙 U₁) ≫ t) (pullback.fst f₁ (𝟙 U₁) ≫ t) rfl
    | false, true, true =>
      pullback.lift (pullback.fst f₀ f₀ ≫ t ≫ f₁) (pullback.fst f₀ f₀ ≫ t) (by simp)
    | true, false, false =>
      pullback.lift (pullback.fst f₁ f₁ ≫ t ≫ f₀) (pullback.fst f₁ f₁ ≫ t) (by simp)
  t_fac i j k := by
    cases i <;> cases j <;> cases k <;> simp only [Category.comp_id,
      pullbackSymmetry_hom_comp_snd, pullback.lift_snd]
  cocycle i j k := by
    have hinv : ∀ {W : Scheme.{0}} (a : W ⟶ V), a ≫ t ≫ t = a := fun a => by
      rw [ht, Category.comp_id]
    have hinv' : ∀ {W X : Scheme.{0}} (a : W ⟶ V) (g : V ⟶ X), a ≫ t ≫ t ≫ g = a ≫ g := fun a g => by
      rw [← Category.assoc t t g, ht, Category.id_comp]
    cases i <;> cases j <;> cases k
    · apply pullback.hom_ext <;> simp
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_fst_assoc,
          pullbackSymmetry_hom_comp_fst_assoc, hinv']
        simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U₀) (g := f₀)).symm
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd, pullback.lift_fst_assoc,
          ht, Category.comp_id, pullbackSymmetry_hom_comp_fst]
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullbackSymmetry_hom_comp_fst, pullback.lift_snd, hinv]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc, pullback.lift_fst,
          pullbackSymmetry_hom_comp_snd, hinv']
        simpa only [Category.comp_id] using (pullback.condition (f := f₀) (g := 𝟙 U₀))
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst,
          pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc, hinv]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd,
          pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc, hinv]
        exact (cancel_mono f₀).mp (pullback.condition (f := f₀) (g := f₀))
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst,
          pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc, hinv]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd,
          pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc, hinv]
        exact (cancel_mono f₁).mp (pullback.condition (f := f₁) (g := f₁))
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc,
          pullbackSymmetry_hom_comp_fst, pullback.lift_snd, hinv]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc, pullback.lift_fst,
          pullbackSymmetry_hom_comp_snd, hinv']
        simpa only [Category.comp_id] using (pullback.condition (f := f₁) (g := 𝟙 U₁))
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_fst_assoc,
          pullbackSymmetry_hom_comp_fst_assoc, hinv']
        simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U₁) (g := f₁)).symm
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd, pullback.lift_fst_assoc,
          ht, Category.comp_id, pullbackSymmetry_hom_comp_fst]
    · apply pullback.hom_ext <;> simp
  f_open i j := by cases i <;> cases j <;> dsimp <;> infer_instance

/-- Structure morphism from a `twoChartGlue` scheme to a base scheme `S`. -/
noncomputable def twoChartGlueHom {U₀ U₁ V S : Scheme.{0}}
    (f₀ : V ⟶ U₀) (f₁ : V ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (t : V ⟶ V) (ht : t ≫ t = 𝟙 V)
    (g₀ : U₀ ⟶ S) (g₁ : U₁ ⟶ S) (hg : f₀ ≫ g₀ = t ≫ f₁ ≫ g₁) :
    (twoChartGlue U₀ U₁ V f₀ f₁ t ht).glued ⟶ S :=
  let D := twoChartGlue U₀ U₁ V f₀ f₁ t ht
  D.openCover.glueMorphisms
    (fun b => match b with | false => g₀ | true => g₁)
    (by
      intro i j
      let e := (D.vPullbackConeIsLimit i j).conePointUniqueUpToIso (limit.isLimit _)
      have h1 : e.hom ≫ pullback.fst (D.ι i) (D.ι j) = D.f i j :=
        (D.vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp _ .left
      have h2 : e.hom ≫ pullback.snd (D.ι i) (D.ι j) = D.t i j ≫ D.f j i :=
        (D.vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp _ .right
      refine (cancel_epi e.hom).mp ?_
      change e.hom ≫ pullback.fst (D.ι i) (D.ι j) ≫ (match i with | false => g₀ | true => g₁) =
        e.hom ≫ pullback.snd (D.ι i) (D.ι j) ≫ (match j with | false => g₀ | true => g₁)
      rw [← Category.assoc, h1, ← Category.assoc, h2]
      cases i <;> cases j
      · change 𝟙 U₀ ≫ g₀ = (𝟙 U₀ ≫ 𝟙 U₀) ≫ g₀
        simp only [Category.id_comp]
      · change f₀ ≫ g₀ = (t ≫ f₁) ≫ g₁
        rw [Category.assoc]; exact hg
      · change f₁ ≫ g₁ = (t ≫ f₀) ≫ g₀
        rw [Category.assoc, hg, ← Category.assoc, ht, Category.id_comp]
      · change 𝟙 U₁ ≫ g₁ = (𝟙 U₁ ≫ 𝟙 U₁) ≫ g₁
        simp only [Category.id_comp])

/-- The defining ideal `(1 + u² + v²)` of an affine chart of `x² + y² + z² = 0`. -/
noncomputable abbrev conicIdeal (R : Type 0) [CommRing R] : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2}

/-- The affine chart ring `R[u, v] / (1 + u² + v²)`. -/
noncomputable abbrev conicRing (R : Type 0) [CommRing R] : Type 0 :=
  MvPolynomial (Fin 2) R ⧸ conicIdeal R

/-- The distinguished coordinate `ū` in `conicRing R`. -/
noncomputable abbrev conicU (R : Type 0) [CommRing R] : conicRing R :=
  Ideal.Quotient.mk (conicIdeal R) (MvPolynomial.X 0)

/-- The overlap ring `(R[u, v] / (1 + u² + v²))[u⁻¹]`. -/
noncomputable abbrev conicLocRing (R : Type 0) [CommRing R] : Type 0 :=
  Localization.Away (conicU R)

/-- The overlap ring `R[X, X⁻¹]` of `ℙ¹_R`. -/
noncomputable abbrev p1LocRing (R : Type 0) [CommRing R] : Type 0 :=
  Localization.Away (Polynomial.X : Polynomial R)

/-- The `R`-algebra involution `X ↦ X⁻¹` on `R[X, X⁻¹]`. -/
noncomputable def p1TransitionHom (R : Type 0) [CommRing R] : p1LocRing R →ₐ[R] p1LocRing R :=
  let u : (p1LocRing R)ˣ :=
    (IsLocalization.map_units (p1LocRing R) (⟨Polynomial.X, Submonoid.mem_powers _⟩ :
      Submonoid.powers (Polynomial.X : Polynomial R))).unit
  let ui : p1LocRing R := ↑u⁻¹
  let g : Polynomial R →ₐ[R] p1LocRing R := Polynomial.aeval ui
  have hunit : IsUnit (g Polynomial.X) := by
    change IsUnit (Polynomial.aeval ui Polynomial.X)
    rw [Polynomial.aeval_X]
    exact (u⁻¹).isUnit
  { toRingHom := IsLocalization.Away.lift (S := p1LocRing R) (Polynomial.X : Polynomial R) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (S := p1LocRing R) Polynomial.X hunit
        (algebraMap (Polynomial R) (p1LocRing R) (algebraMap R (Polynomial R) r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact g.commutes r }

/-- The involution `X ↦ X⁻¹` on `Spec R[X, X⁻¹]` squares to the identity. -/
noncomputable def p1TransitionMap (R : Type 0) [CommRing R] :
    { t : Spec (CommRingCat.of (p1LocRing R)) ⟶ Spec (CommRingCat.of (p1LocRing R)) //
      t ≫ t = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) } :=
  ⟨Spec.map (CommRingCat.ofHom (p1TransitionHom R).toRingHom),
    by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hsq : (p1TransitionHom R).comp (p1TransitionHom R) = AlgHom.id R (p1LocRing R) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
        apply Polynomial.algHom_ext
        let u : (p1LocRing R)ˣ :=
          (IsLocalization.map_units (p1LocRing R) (⟨Polynomial.X, Submonoid.mem_powers _⟩ :
            Submonoid.powers (Polynomial.X : Polynomial R))).unit
        let ui : p1LocRing R := ↑u⁻¹
        have h1 : (p1TransitionHom R) (algebraMap (Polynomial R) (p1LocRing R) Polynomial.X) = ui := by
          unfold p1TransitionHom
          dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
          change IsLocalization.Away.lift (S := p1LocRing R) Polynomial.X _
            (algebraMap (Polynomial R) (p1LocRing R) Polynomial.X) = ui
          rw [IsLocalization.Away.lift_eq]
          exact Polynomial.aeval_X ui
        have h2 : (p1TransitionHom R) ui =
            algebraMap (Polynomial R) (p1LocRing R) Polynomial.X := by
          have hmul : (u : p1LocRing R) * ui = 1 := u.mul_inv
          have hmul' : ui * (p1TransitionHom R) ui = 1 := by
            have := congrArg (p1TransitionHom R) hmul
            rw [map_mul, map_one] at this
            rwa [show (u : p1LocRing R) = algebraMap (Polynomial R) (p1LocRing R) Polynomial.X from rfl,
              h1] at this
          exact (u⁻¹).isUnit.mul_left_cancel (hmul'.trans (by rw [mul_comm]; exact hmul.symm))
        change (p1TransitionHom R) ((p1TransitionHom R)
          (algebraMap (Polynomial R) (p1LocRing R) Polynomial.X)) =
          algebraMap (Polynomial R) (p1LocRing R) Polynomial.X
        rw [h1, h2]
      have h : (p1TransitionHom R).toRingHom.comp (p1TransitionHom R).toRingHom =
          RingHom.id (p1LocRing R) :=
        congrArg AlgHom.toRingHom hsq
      rw [h, CommRingCat.ofHom_id, Spec.map_id],
    by
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext; ext r
      change algebraMap (Polynomial R) (p1LocRing R) (algebraMap R (Polynomial R) r) =
        (p1TransitionHom R) (algebraMap (Polynomial R) (p1LocRing R) (algebraMap R (Polynomial R) r))
      rw [← IsScalarTower.algebraMap_apply R (Polynomial R) (p1LocRing R) r,
        (p1TransitionHom R).commutes r]⟩

/-- The `R`-algebra involution `(u, v) ↦ (u⁻¹, v u⁻¹)` on `conicLocRing R`. -/
noncomputable def conicTransitionHom (R : Type 0) [CommRing R] :
    conicLocRing R →ₐ[R] conicLocRing R :=
  let u : (conicLocRing R)ˣ :=
    (IsLocalization.map_units (conicLocRing R) (⟨conicU R, Submonoid.mem_powers _⟩ :
      Submonoid.powers (conicU R))).unit
  let ui : conicLocRing R := ↑u⁻¹
  let vR : conicLocRing R := algebraMap (conicRing R) (conicLocRing R)
    (Ideal.Quotient.mk (conicIdeal R) (MvPolynomial.X 1))
  let q : conicRing R →ₐ[R] conicLocRing R :=
    Ideal.Quotient.liftₐ (conicIdeal R)
      (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then ui else vR * ui)
      (by
        intro p hp
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun a _ _ hb => by simp [hb]) hp
        intro f hf
        rw [Set.mem_singleton_iff] at hf
        subst hf
        let uR : conicLocRing R := algebraMap (conicRing R) (conicLocRing R) (conicU R)
        have hrel : 1 + uR ^ 2 + vR ^ 2 = 0 := by
          have h0 : algebraMap (conicRing R) (conicLocRing R)
              (Ideal.Quotient.mk (conicIdeal R) (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
          simpa only [map_add, map_one, map_pow, uR, vR] using h0
        have hu_inv : uR * ui = 1 := u.mul_inv
        simp only [map_add, map_one, map_pow, MvPolynomial.aeval_X, ↓reduceIte,
          if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have : uR ^ 2 * (1 + ui ^ 2 + (vR * ui) ^ 2) = 0 := by
          calc uR ^ 2 * (1 + ui ^ 2 + (vR * ui) ^ 2)
              = uR ^ 2 + (uR * ui) ^ 2 + vR ^ 2 * (uR * ui) ^ 2 := by ring
            _ = 1 + uR ^ 2 + vR ^ 2 := by rw [hu_inv]; ring
            _ = 0 := hrel
        exact (u.isUnit.pow 2).mul_right_eq_zero.mp this)
  have hunit : IsUnit (q.toRingHom (conicU R)) := by
    change IsUnit (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then ui else vR * ui) (MvPolynomial.X 0))
    simp only [MvPolynomial.aeval_X, ↓reduceIte]
    exact (u⁻¹).isUnit
  { toRingHom := IsLocalization.Away.lift (S := conicLocRing R) (conicU R) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (S := conicLocRing R) (conicU R) hunit
        (algebraMap (conicRing R) (conicLocRing R) (algebraMap R (conicRing R) r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact q.commutes r }

/-- The involution `(u, v) ↦ (u⁻¹, v u⁻¹)` on `Spec (conicLocRing R)` squares to the identity. -/
noncomputable def conicTransitionMap (R : Type 0) [CommRing R] :
    { t : Spec (CommRingCat.of (conicLocRing R)) ⟶ Spec (CommRingCat.of (conicLocRing R)) //
      t ≫ t = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (conicRing R))) =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (conicRing R))) } :=
  ⟨Spec.map (CommRingCat.ofHom (conicTransitionHom R).toRingHom),
    by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hsq : (conicTransitionHom R).comp (conicTransitionHom R) = AlgHom.id R (conicLocRing R) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (conicU R))
        apply AlgHom.coe_ringHom_injective
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro r
          exact (conicTransitionHom R).commutes r |> fun h => by
            change (conicTransitionHom R) ((conicTransitionHom R)
              (algebraMap R (conicLocRing R) r)) = algebraMap R (conicLocRing R) r
            rw [h, h]
        · intro i
          let u : (conicLocRing R)ˣ :=
            (IsLocalization.map_units (conicLocRing R) (⟨conicU R, Submonoid.mem_powers _⟩ :
              Submonoid.powers (conicU R))).unit
          let ui : conicLocRing R := ↑u⁻¹
          let uR : conicLocRing R := algebraMap (conicRing R) (conicLocRing R) (conicU R)
          let vR : conicLocRing R := algebraMap (conicRing R) (conicLocRing R)
            (Ideal.Quotient.mk (conicIdeal R) (MvPolynomial.X 1))
          have hu : (conicTransitionHom R) uR = ui := by
            unfold conicTransitionHom
            dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
            change IsLocalization.Away.lift (S := conicLocRing R) (conicU R) _ uR = ui
            rw [IsLocalization.Away.lift_eq]
            change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then ui else vR * ui) (MvPolynomial.X 0) = ui
            simp only [MvPolynomial.aeval_X, ↓reduceIte]
          have hv : (conicTransitionHom R) vR = vR * ui := by
            unfold conicTransitionHom
            dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
            change IsLocalization.Away.lift (S := conicLocRing R) (conicU R) _ vR = vR * ui
            rw [IsLocalization.Away.lift_eq]
            change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then ui else vR * ui) (MvPolynomial.X 1) = vR * ui
            simp only [MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]
          have hu_inv : (conicTransitionHom R) ui = uR := by
            have hmul : uR * ui = 1 := u.mul_inv
            have hmul' : ui * (conicTransitionHom R) ui = 1 := by
              have := congrArg (conicTransitionHom R) hmul
              rw [map_mul, map_one, hu] at this
              exact this
            exact (u⁻¹).isUnit.mul_left_cancel (hmul'.trans (by rw [mul_comm]; exact hmul.symm))
          fin_cases i
          · change (conicTransitionHom R) ((conicTransitionHom R) uR) = uR
            rw [hu, hu_inv]
          · change (conicTransitionHom R) ((conicTransitionHom R) vR) = vR
            rw [hv, map_mul, hv, hu_inv, mul_assoc, show ui * uR = 1 from u.inv_mul,
              mul_one]
      have h : (conicTransitionHom R).toRingHom.comp (conicTransitionHom R).toRingHom =
          RingHom.id (conicLocRing R) :=
        congrArg AlgHom.toRingHom hsq
      rw [h, CommRingCat.ofHom_id, Spec.map_id],
    by
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext; ext r
      change algebraMap (conicRing R) (conicLocRing R) (algebraMap R (conicRing R) r) =
        (conicTransitionHom R) (algebraMap (conicRing R) (conicLocRing R) (algebraMap R (conicRing R) r))
      rw [← IsScalarTower.algebraMap_apply R (conicRing R) (conicLocRing R) r,
        (conicTransitionHom R).commutes r]⟩

/-- Gluing data for `ℙ¹_R`. -/
noncomputable def p1Glue (R : Type 0) [CommRing R] : Scheme.GlueData.{0} :=
  twoChartGlue
    (Spec (CommRingCat.of (Polynomial R)))
    (Spec (CommRingCat.of (Polynomial R)))
    (Spec (CommRingCat.of (p1LocRing R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))))
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))))
    (p1TransitionMap R).1
    (p1TransitionMap R).2.1

/-- Gluing data for the conic `x² + y² + z² = 0` over `R`. -/
noncomputable def conicGlue (R : Type 0) [CommRing R] : Scheme.GlueData.{0} :=
  twoChartGlue
    (Spec (CommRingCat.of (conicRing R)))
    (Spec (CommRingCat.of (conicRing R)))
    (Spec (CommRingCat.of (conicLocRing R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))))
    (Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))))
    (conicTransitionMap R).1
    (conicTransitionMap R).2.1

/-- The projective line `ℙ¹_R`. -/
noncomputable def P1 (R : Type 0) [CommRing R] : Scheme.{0} := (p1Glue R).glued

/-- The smooth plane conic `x² + y² + z² = 0` over `R`. -/
noncomputable def Conic (R : Type 0) [CommRing R] : Scheme.{0} := (conicGlue R).glued

/-- Structure morphism `ℙ¹_R ⟶ Spec R`. -/
noncomputable def p1Str (R : Type 0) [CommRing R] : P1 R ⟶ Spec (CommRingCat.of R) :=
  twoChartGlueHom
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))))
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (p1LocRing R))))
    (p1TransitionMap R).1
    (p1TransitionMap R).2.1
    (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
    (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))
    (p1TransitionMap R).2.2

/-- Structure morphism `Conic R ⟶ Spec R`. -/
noncomputable def conicStr (R : Type 0) [CommRing R] : Conic R ⟶ Spec (CommRingCat.of R) :=
  twoChartGlueHom
    (Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))))
    (Spec.map (CommRingCat.ofHom (algebraMap (conicRing R) (conicLocRing R))))
    (conicTransitionMap R).1
    (conicTransitionMap R).2.1
    (Spec.map (CommRingCat.ofHom (algebraMap R (conicRing R))))
    (Spec.map (CommRingCat.ofHom (algebraMap R (conicRing R))))
    (conicTransitionMap R).2.2

theorem main :
    let sL : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))
    (∃ e : pullback (conicStr ℚ) sL ≅ pullback (p1Str ℚ) sL,
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _) ∧
    (¬ ∃ s : Spec (CommRingCat.of ℚ) ⟶ Conic ℚ, s ≫ conicStr ℚ = 𝟙 _) ∧
    (¬ ∃ e : Conic ℚ ≅ P1 ℚ, e.hom ≫ p1Str ℚ = conicStr ℚ) ∧
    (¬ ∃ f : Conic ℚ ⟶ P1 ℚ, IsClosedImmersion f ∧ f ≫ p1Str ℚ = conicStr ℚ) := by
  sorry

end OMA.S_mo_275294
