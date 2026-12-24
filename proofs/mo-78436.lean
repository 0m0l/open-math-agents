import OMAStatements.S_mo_78436
import Mathlib

/-!
Remove the two rational points of the affine line over the field of two elements.
Properness extends the generic lift over the valuation ring at zero, yielding
a rational point on the proposed common resolution.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace OMA.S_mo_78436 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78436.main) := by
  intro H
  have resolves {S X : Scheme.{0}} (s : X ⟶ S) (hs : IsVariety s) (h : Smooth s) :
      HasResolution s := by
    have := hs.1
    refine ⟨X, s, 𝟙 X, hs, h, Category.id_comp _, inferInstance,
      genericPoint X, genericPoint_spec X, ?_, ?_⟩
    · simpa using genericPoint_spec X
    · infer_instance
  have liftGeneric {X V : Scheme.{0}} (f : V ⟶ X) (hf : ProperBirational f)
      {L : Type} [Field L] (g : Spec (.of L) ⟶ X)
      (hg : IsGenericPoint (g (IsLocalRing.closedPoint L)) Set.univ) :
      ∃ i : Spec (.of L) ⟶ V, i ≫ f = g := by
    obtain ⟨_, v, _, hv, hi⟩ := hf
    have e := hg.eq hv
    obtain ⟨a, ha⟩ : ∃ a : X.presheaf.stalk (f v) ⟶ CommRingCat.of L,
        Spec.map a ≫ X.fromSpecStalk (f v) = g := by
      rw [← e]
      exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
    refine ⟨Spec.map (inv (f.stalkMap v) ≫ a) ≫ V.fromSpecStalk v, ?_⟩
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id_assoc, ha]
  have specialize {R D : Type} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D]
      [ValuationRing D] (u : R →+* D) (hu : Function.Injective u)
      {V : Scheme.{0}} (f : V ⟶ Spec (.of R)) (hf : ProperBirational f) :
      Nonempty (Spec (.of D) ⟶ V) := by
    let L := FractionRing D
    let g := Spec.map (CommRingCat.ofHom (algebraMap D L)) ≫ Spec.map (CommRingCat.ofHom u)
    have hg : IsGenericPoint (g (IsLocalRing.closedPoint L)) Set.univ := by
      have e : g (IsLocalRing.closedPoint L) = (⊥ : PrimeSpectrum R) := by
        have h : IsLocalRing.closedPoint L = (⊥ : PrimeSpectrum L) := Subsingleton.elim _ _
        rw [h]
        apply PrimeSpectrum.ext
        ext x
        change algebraMap D L (u x) = 0 ↔ x = 0
        rw [map_eq_zero_iff _ (IsFractionRing.injective D L), map_eq_zero_iff _ hu]
      rw [e, ← genericPoint_eq_bot_of_affine (.of R)]
      exact genericPoint_spec _
    obtain ⟨i, hi⟩ := liftGeneric f hf g hg
    have hp := hf.1
    rw [IsProper.eq_valuativeCriterion] at hp
    let sq : ValuativeCommSq f :=
      { R := D, K := L, i₁ := i, i₂ := Spec.map (CommRingCat.ofHom u), commSq := ⟨hi⟩ }
    have := hp.1.1.1.existence sq
    exact ⟨sq.commSq.lift⟩
  let k := ZMod 2
  let R := Polynomial k
  let x : R := Polynomial.X
  let r := x * (x + 1)
  have hr : r ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (by
    intro he
    have hh := congrArg (Polynomial.eval (0 : k)) he
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, zero_add] at hh
    exact one_ne_zero hh)
  let A := Localization.Away r
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  let s := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hs : Smooth s := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k R from ⟨inferInstance, inferInstance⟩)
  have hj : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R) r
  have hd : IsDominant j := by
    rw [isDominant_iff, DenseRange]
    exact j.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  have vs : IsVariety s := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have vj : IsVariety (j ≫ s) := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨V, t, f, b, _, _, _, _, hf, _⟩ := H k 2 Nat.prime_two _ _ s (j ≫ s) vs vj
    (j.birationalOver s _ rfl).symm (resolves s vs hs) (resolves _ vj inferInstance)
  let ev : R →+* k := Polynomial.evalRingHom 0
  let P := RingHom.ker ev
  have hP : P ≠ ⊥ := by
    intro e
    have hm : x ∈ P := by
      change Polynomial.eval (0 : k) Polynomial.X = 0
      exact Polynomial.eval_X
    rw [e, Ideal.mem_bot] at hm
    exact Polynomial.X_ne_zero hm
  have : P.IsPrime := RingHom.ker_isPrime ev
  let D := Localization.AtPrime P
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP D
  obtain ⟨a⟩ := specialize (algebraMap R D)
    (IsLocalization.injective D P.primeCompl_le_nonZeroDivisors) f hf
  let z : D →+* k := IsLocalization.lift (M := P.primeCompl) (g := ev)
    (fun y => isUnit_iff_ne_zero.mpr y.property)
  let w : A →+* k := (Spec.preimage (Spec.map (CommRingCat.ofHom z) ≫ a ≫ b)).hom
  have hw : IsUnit (w (algebraMap R A r)) :=
    (IsLocalization.Away.algebraMap_isUnit r).map w
  have he : ∀ y : ZMod 2, y * (y + 1) = 0 := by decide
  apply hw.ne_zero
  have vanishes (q : R →+* k) : q (x * (x + 1)) = 0 := by
    rw [map_mul, map_add, map_one]
    exact he _
  exact vanishes (w.comp (algebraMap R A))
