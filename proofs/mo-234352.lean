import OMAStatements.S_mo_234352
import Mathlib

-- Credit: @pankajarm
-- Proof: localize the integral closure of F[t] (Dedekind) at the place, bound the derivation
-- d/dt on it, and use a separable irreducible polynomial vanishing at the place.

namespace X289B

open IsLocalRing

section Generic

variable {A k0 K : Type*} [CommRing A] [IsDedekindDomain A] [Field k0] [Field K]
  [Algebra A k0] [IsFractionRing A k0] [Algebra k0 K] [Algebra A K] [IsScalarTower A k0 K]
  [FiniteDimensional k0 K] [Algebra.IsSeparable k0 K]

lemma int_mem (P : ValuationSubring K) (hA : ∀ a : A, algebraMap A K a ∈ P) (b : K)
    (hb : IsIntegral A b) : b ∈ P := by
  let _ : Algebra A P := ((algebraMap A K).codRestrict P.toSubring hA).toAlgebra
  have : IsScalarTower A P K := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  have hb' : IsIntegral P b := hb.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb'
  rw [← hy]; exact y.2

variable (A k0) in
/-- The prime of the integral closure below a valuation subring. -/
noncomputable def primeBelow (P : ValuationSubring K) (hA : ∀ a : A, algebraMap A K a ∈ P) :
    Ideal (integralClosure A K) :=
  Ideal.comap ((algebraMap (integralClosure A K) K).codRestrict P.toSubring
    (fun b => int_mem P hA b b.2)) (maximalIdeal P)

lemma mem_primeBelow (P : ValuationSubring K) (hA : ∀ a : A, algebraMap A K a ∈ P)
    (b : integralClosure A K) :
    b ∈ primeBelow A P hA ↔ P.valuation (b : K) < 1 := by
  unfold primeBelow
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

instance primeBelow_isPrime (P : ValuationSubring K) (hA : ∀ a : A, algebraMap A K a ∈ P) :
    (primeBelow A P hA).IsPrime := by
  unfold primeBelow; exact Ideal.comap_isPrime _ _

lemma val_eq_one_of_le (P : ValuationSubring K) (x : K) (hx : x ∈ P) (h : ¬ P.valuation x < 1) :
    P.valuation x = 1 := by
  have := (P.valuation_le_one_iff x).mpr hx
  exact le_antisymm this (not_lt.mp h)

variable (k0) in
include k0 in
lemma rep (P : ValuationSubring K) (hP : P ≠ ⊤) (hA : ∀ a : A, algebraMap A K a ∈ P) (x : K)
    (hx : x ∈ P) : ∃ b c : integralClosure A K, P.valuation (c : K) = 1 ∧ x = b / c := by
  have := integralClosure.isDedekindDomain A k0 K
  have : IsFractionRing (integralClosure A K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A k0 K (integralClosure A K)
  set B := integralClosure A K
  set q := primeBelow A P hA
  have hBP : ∀ b : B, (b : K) ∈ P := fun b => int_mem P hA b b.2
  have hq : q ≠ ⊥ := by
    intro hq
    apply hP
    rw [eq_top_iff]
    intro y _
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hcq : c ∉ q := by rw [hq]; simpa using hc0
    rw [mem_primeBelow] at hcq
    have hc1 := val_eq_one_of_le P _ (hBP c) hcq
    rw [← P.valuation_le_one_iff, map_div₀]
    show P.valuation (algebraMap B K b) / P.valuation (algebraMap B K c) ≤ 1
    have : P.valuation (algebraMap B K c) = 1 := hc1
    rw [this, div_one]
    exact (P.valuation_le_one_iff _).mpr (hBP b)
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq
    (Localization.AtPrime q)
  letI : Algebra (Localization.AtPrime q) K :=
    (IsLocalization.map (M := q.primeCompl) (T := nonZeroDivisors B) K (RingHom.id B)
      (fun y hy => mem_nonZeroDivisors_of_ne_zero (by
        rintro rfl; exact hy q.zero_mem))).toAlgebra
  have : IsScalarTower B (Localization.AtPrime q) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _
      (fun y hy => mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hy q.zero_mem))
  have : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ _
  have hmk : ∀ (b : B) (c : q.primeCompl),
      algebraMap (Localization.AtPrime q) K (IsLocalization.mk' (Localization.AtPrime q) b c) =
        (b : K) / ((c : B) : K) := by
    intro b c
    have hc0 : ((c : B) : K) ≠ 0 := by
      intro h0
      have : (c : B) = 0 := by exact_mod_cast h0
      exact c.2 (this ▸ q.zero_mem)
    rw [eq_div_iff hc0]
    have := congrArg (algebraMap (Localization.AtPrime q) K)
      (IsLocalization.mk'_spec (Localization.AtPrime q) b c)
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact this
  rcases ValuationRing.isInteger_or_isInteger (Localization.AtPrime q) x with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    refine ⟨b, c, ?_, ?_⟩
    · have := c.2
      have h2 : ¬ P.valuation ((c : B) : K) < 1 := by
        rw [← mem_primeBelow P hA]; exact this
      exact val_eq_one_of_le P _ (hBP c) h2
    · rw [← hz, hmk]
  · obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have hz' : x⁻¹ = (b : K) / ((c : B) : K) := by
      rw [← hz, hmk]
    have hc1 : P.valuation ((c : B) : K) = 1 := by
      have := c.2
      have h2 : ¬ P.valuation ((c : B) : K) < 1 := by
        rw [← mem_primeBelow P hA]; exact this
      exact val_eq_one_of_le P _ (hBP c) h2
    by_cases hx0 : x = 0
    · refine ⟨0, 1, by simp, by simp [hx0]⟩
    by_cases hbq : b ∈ q
    · exfalso
      rw [mem_primeBelow] at hbq
      have hv : P.valuation x⁻¹ < 1 := by
        rw [hz', map_div₀, hc1, div_one]; exact hbq
      have hxle : P.valuation x ≤ 1 := (P.valuation_le_one_iff x).mpr hx
      have h1 : P.valuation x * P.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have : P.valuation x * P.valuation x⁻¹ < 1 :=
        calc P.valuation x * P.valuation x⁻¹ ≤ 1 * P.valuation x⁻¹ := mul_le_mul_left hxle _
          _ = P.valuation x⁻¹ := one_mul _
          _ < 1 := hv
      rw [h1] at this; exact lt_irrefl _ this
    · refine ⟨c, b, ?_, ?_⟩
      · have h2 : ¬ P.valuation ((b : B) : K) < 1 := by
          rw [← mem_primeBelow P hA]; exact hbq
        exact val_eq_one_of_le P _ (hBP b) h2
      · rw [← inv_inv x, hz', inv_div]

variable (k0) in
include k0 in
lemma le_of_prime_le (P P' : ValuationSubring K) (hP : P ≠ ⊤) (hA : ∀ a : A, algebraMap A K a ∈ P)
    (hA' : ∀ a : A, algebraMap A K a ∈ P') (hle : primeBelow A P' hA' ≤ primeBelow A P hA) :
    P ≤ P' := by
  intro x hx
  obtain ⟨b, c, hc, rfl⟩ := rep k0 P hP hA x hx
  have hc' : ¬ P'.valuation (c : K) < 1 := by
    intro h
    have : c ∈ primeBelow A P' hA' := (mem_primeBelow P' hA' c).mpr h
    have := (mem_primeBelow P hA c).mp (hle this)
    rw [hc] at this; exact lt_irrefl _ this
  have hc1 := val_eq_one_of_le P' _ (int_mem P' hA' c c.2) hc'
  rw [← P'.valuation_le_one_iff, map_div₀, hc1, div_one]
  exact (P'.valuation_le_one_iff _).mpr (int_mem P' hA' b b.2)

variable (k0) in
include k0 in
lemma genfin (h : integralClosure A K) (h0 : h ≠ 0) :
    {P : ValuationSubring K | P ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ P) ∧
      P.valuation (h : K) < 1}.Finite := by
  classical
  have := integralClosure.isDedekindDomain A k0 K
  let f : ValuationSubring K → Ideal (integralClosure A K) := fun P =>
    if hA : (∀ a : A, algebraMap A K a ∈ P) then primeBelow A P hA else ⊥
  have hf : ∀ P (hA : ∀ a : A, algebraMap A K a ∈ P), f P = primeBelow A P hA := by
    intro P hA; simp only [f, dif_pos hA]
  apply Set.Finite.of_finite_image (f := f)
  · apply Set.Finite.subset
      ((Ideal.finite_factors (I := Ideal.span {h}) (by
        simpa [Ideal.span_singleton_eq_bot] using h0)).image
        (fun v : IsDedekindDomain.HeightOneSpectrum (integralClosure A K) => v.asIdeal))
    rintro I ⟨P, ⟨hP, hA, hv⟩, rfl⟩
    rw [hf P hA]
    have hmem : h ∈ primeBelow A P hA := (mem_primeBelow P hA h).mpr hv
    have hne : primeBelow A P hA ≠ ⊥ := by
      intro hb; rw [hb, Ideal.mem_bot] at hmem; exact h0 hmem
    refine ⟨⟨primeBelow A P hA, inferInstance, hne⟩, ?_, rfl⟩
    show primeBelow A P hA ∣ Ideal.span {h}
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  · rintro P ⟨hP, hA, _⟩ P' ⟨hP', hA', _⟩ heq
    rw [hf P hA, hf P' hA'] at heq
    exact le_antisymm (le_of_prime_le k0 P P' hP hA hA' heq.ge)
      (le_of_prime_le k0 P' P hP' hA' hA heq.le)

variable (k0) in
include k0 in
lemma primeBelow_ne_bot (P : ValuationSubring K) (hP : P ≠ ⊤)
    (hA : ∀ a : A, algebraMap A K a ∈ P) : primeBelow A P hA ≠ ⊥ := by
  have : IsFractionRing (integralClosure A K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A k0 K (integralClosure A K)
  have hBP : ∀ b : integralClosure A K, (b : K) ∈ P := fun b => int_mem P hA b b.2
  intro hq
  apply hP
  rw [eq_top_iff]
  intro y _
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A K) y
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcq : c ∉ primeBelow A P hA := by rw [hq]; simpa using hc0
  rw [mem_primeBelow] at hcq
  have hc1 := val_eq_one_of_le P _ (hBP c) hcq
  rw [← P.valuation_le_one_iff, map_div₀]
  show P.valuation (algebraMap _ K b) / P.valuation (algebraMap _ K c) ≤ 1
  have : P.valuation (algebraMap (integralClosure A K) K c) = 1 := hc1
  rw [this, div_one]
  exact (P.valuation_le_one_iff _).mpr (hBP b)

variable (k0) in
include k0 in
lemma exists_base (P : ValuationSubring K) (hP : P ≠ ⊤)
    (hA : ∀ a : A, algebraMap A K a ∈ P) :
    ∃ a : A, a ≠ 0 ∧ P.valuation (algebraMap A K a) < 1 := by
  have hne := primeBelow_ne_bot k0 P hP hA
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hc := Ideal.comap_ne_bot_of_integral_mem (R := A) hb0 hb
    (Algebra.IsIntegral.isIntegral b)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  refine ⟨a, ha0, ?_⟩
  rw [Ideal.mem_comap, mem_primeBelow] at ha
  exact ha

variable (k0) in
include k0 in
lemma deriv_bound (D : K → K) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap A K a) = algebraMap A K a') :
    ∃ h : integralClosure A K, h ≠ 0 ∧
      ∀ b : integralClosure A K, (h : K) * D b ∈ integralClosure A K := by
  classical
  have : IsFractionRing (integralClosure A K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A k0 K (integralClosure A K)
  have := IsIntegralClosure.finite A k0 K (integralClosure A K)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A K)
  have hden : ∀ b : integralClosure A K, ∃ d : integralClosure A K, d ≠ 0 ∧
      (d : K) * D b ∈ integralClosure A K := by
    intro b
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := integralClosure A K) (D b)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    refine ⟨d, hd0, ?_⟩
    have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
    rw [← hnd]
    show (d : K) * ((n : K) / (d : K)) ∈ integralClosure A K
    rw [mul_div_cancel₀ _ hdK]; exact n.2
  choose d hd0 hdD using hden
  set h : integralClosure A K := ∏ b ∈ s, d b with hh
  have hne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hd0 b
  refine ⟨h, hne, ?_⟩
  have hD0 : D 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  intro b
  have hb : b ∈ Submodule.span A (s : Set (integralClosure A K)) := by rw [hs]; trivial
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d hx
    rw [← hh] at he
    rw [he]
    have : ((d x * e : integralClosure A K) : K) * D x = (e : K) * ((d x : K) * D x) := by
      push_cast; ring
    rw [this]
    exact (integralClosure A K).mul_mem e.2 (hdD x)
  | zero => simp [hD0]
  | add x y _ _ hx hy =>
    have : ((x + y : integralClosure A K) : K) = (x : K) + (y : K) := rfl
    rw [this, hadd, mul_add]
    exact (integralClosure A K).add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨a', ha'⟩ := hDA a
    have : ((a • x : integralClosure A K) : K) = algebraMap A K a * (x : K) := by
      rw [Algebra.smul_def]; rfl
    rw [this, hmul, ha']
    have e2 : (h : K) * (algebraMap A K a * D x + (x : K) * algebraMap A K a') =
        algebraMap A K a * ((h : K) * D x) + algebraMap A K a' * ((h : K) * (x : K)) := by ring
    rw [e2]
    refine (integralClosure A K).add_mem ((integralClosure A K).mul_mem
      ((integralClosure A K).algebraMap_mem a) hx) ((integralClosure A K).mul_mem
      ((integralClosure A K).algebraMap_mem a') ((integralClosure A K).mul_mem h.2 x.2))

end Generic


section Specific

open Polynomial

variable {Fq K : Type} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K]


lemma not_alg : ¬ Algebra.IsAlgebraic (OMA.S_mo_234352.constantField Fq K) K := by
  intro hal
  set ξ : K := algebraMap (RatFunc Fq) K RatFunc.X
  have h1 : IsAlgebraic (OMA.S_mo_234352.constantField Fq K) ξ := hal.isAlgebraic ξ
  have h2 : IsAlgebraic Fq ξ := h1.restrictScalars Fq
  have h3 : Transcendental Fq ξ := by
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc Fq) K).injective]
    exact RatFunc.transcendental_X
  exact h3 h2

lemma transc (s : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K) :
    Transcendental (OMA.S_mo_234352.constantField Fq K) s := by
  intro hs
  apply not_alg (Fq := Fq) (K := K)
  have := IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  exact Algebra.IsAlgebraic.trans (OMA.S_mo_234352.constantField Fq K) (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K

lemma essfin : Algebra.EssFiniteType (OMA.S_mo_234352.constantField Fq K) K := by
  have : Algebra.EssFiniteType Fq (RatFunc Fq) := by
    have : Algebra.EssFiniteType Fq[X] (RatFunc Fq) :=
      Algebra.EssFiniteType.of_isLocalization (RatFunc Fq) (nonZeroDivisors Fq[X])
    exact Algebra.EssFiniteType.comp Fq Fq[X] (RatFunc Fq)
  have : Algebra.EssFiniteType Fq K := Algebra.EssFiniteType.comp Fq (RatFunc Fq) K
  exact Algebra.EssFiniteType.of_comp Fq (OMA.S_mo_234352.constantField Fq K) K

lemma findim (s : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K) :
    FiniteDimensional (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K := by
  have := essfin (Fq := Fq) (K := K)
  have : Algebra.EssFiniteType (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K :=
    Algebra.EssFiniteType.of_comp (OMA.S_mo_234352.constantField Fq K) _ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

lemma side_fin (s : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K) :
    {P : ValuationSubring K | P ≠ ⊤ ∧ (∀ p : (OMA.S_mo_234352.constantField Fq K)[X], aeval s p ∈ P) ∧
      P.valuation s < 1}.Finite := by
  have htr := transc (Fq := Fq) s hsep
  have hfd := findim (Fq := Fq) s hsep
  let e := RatFunc.algEquivOfTranscendental s htr
  let φ : RatFunc (OMA.S_mo_234352.constantField Fq K) →+* K := (algebraMap (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K).comp e.toRingHom
  let _ : Algebra (RatFunc (OMA.S_mo_234352.constantField Fq K)) K := φ.toAlgebra
  let _ : Algebra (OMA.S_mo_234352.constantField Fq K)[X] K := (φ.comp (algebraMap (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)))).toAlgebra
  have : IsScalarTower (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : (algebraMap (RatFunc (OMA.S_mo_234352.constantField Fq K)) K).comp (e.symm.toRingEquiv : _ →+* RatFunc (OMA.S_mo_234352.constantField Fq K)) =
      ((RingEquiv.refl K : K ≃+* K) : K →+* K).comp
        (algebraMap (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K) := by
    ext z
    simp [RingHom.algebraMap_toAlgebra, φ]
  have : FiniteDimensional (RatFunc (OMA.S_mo_234352.constantField Fq K)) K :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  have : Algebra.IsSeparable (RatFunc (OMA.S_mo_234352.constantField Fq K)) K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  have halg : ∀ p : (OMA.S_mo_234352.constantField Fq K)[X], algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K p = aeval s p := by
    intro p
    simp only [RingHom.algebraMap_toAlgebra, φ, RingHom.comp_apply]
    change ((e (algebraMap (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)) p) : IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) : K) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]
    simp
  have hsB : IsIntegral (OMA.S_mo_234352.constantField Fq K)[X] s := by
    have : algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K X = s := by rw [halg]; simp
    rw [← this]; exact isIntegral_algebraMap
  have h0 : (⟨s, hsB⟩ : integralClosure (OMA.S_mo_234352.constantField Fq K)[X] K) ≠ 0 := by
    intro h
    have : s = 0 := congrArg Subtype.val h
    exact htr (this ▸ isAlgebraic_zero)
  have := genfin (RatFunc (OMA.S_mo_234352.constantField Fq K)) (A := (OMA.S_mo_234352.constantField Fq K)[X]) (K := K) ⟨s, hsB⟩ h0
  convert this using 3 with P
  simp only [halg]

lemma side_good (s : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K)
    (D : K → K) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hDp : ∀ p : (OMA.S_mo_234352.constantField Fq K)[X], D (aeval s p) = aeval s (derivative p)) :
    ∃ h : K, h ≠ 0 ∧ {P : ValuationSubring K | P ≠ ⊤ ∧ (∀ p : (OMA.S_mo_234352.constantField Fq K)[X], aeval s p ∈ P) ∧
      P.valuation h < 1}.Finite ∧
      ∀ P : ValuationSubring K, P ≠ ⊤ → (∀ p : (OMA.S_mo_234352.constantField Fq K)[X], aeval s p ∈ P) → ¬ P.valuation h < 1 →
        (∀ x ∈ P, D x ∈ P) ∧ ∃ a : (OMA.S_mo_234352.constantField Fq K)[X], a ≠ 0 ∧ P.valuation (aeval s a) < 1 := by
  have htr := transc (Fq := Fq) s hsep
  have hfd := findim (Fq := Fq) s hsep
  let e := RatFunc.algEquivOfTranscendental s htr
  let φ : RatFunc (OMA.S_mo_234352.constantField Fq K) →+* K := (algebraMap (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K).comp e.toRingHom
  let _ : Algebra (RatFunc (OMA.S_mo_234352.constantField Fq K)) K := φ.toAlgebra
  let _ : Algebra (OMA.S_mo_234352.constantField Fq K)[X] K := (φ.comp (algebraMap (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)))).toAlgebra
  have : IsScalarTower (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : (algebraMap (RatFunc (OMA.S_mo_234352.constantField Fq K)) K).comp (e.symm.toRingEquiv : _ →+* RatFunc (OMA.S_mo_234352.constantField Fq K)) =
      ((RingEquiv.refl K : K ≃+* K) : K →+* K).comp
        (algebraMap (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) K) := by
    ext z
    simp [RingHom.algebraMap_toAlgebra, φ]
  have : FiniteDimensional (RatFunc (OMA.S_mo_234352.constantField Fq K)) K :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  have : Algebra.IsSeparable (RatFunc (OMA.S_mo_234352.constantField Fq K)) K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) he
  have halg : ∀ p : (OMA.S_mo_234352.constantField Fq K)[X], algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K p = aeval s p := by
    intro p
    simp only [RingHom.algebraMap_toAlgebra, φ, RingHom.comp_apply]
    change ((e (algebraMap (OMA.S_mo_234352.constantField Fq K)[X] (RatFunc (OMA.S_mo_234352.constantField Fq K)) p) : IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {s}) : K) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]
    simp
  have hDA : ∀ a : (OMA.S_mo_234352.constantField Fq K)[X], ∃ a' : (OMA.S_mo_234352.constantField Fq K)[X], D (algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K a) = algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K a' := by
    intro a; exact ⟨derivative a, by rw [halg, halg, hDp]⟩
  obtain ⟨h, h0, hh⟩ := deriv_bound (RatFunc (OMA.S_mo_234352.constantField Fq K)) (A := (OMA.S_mo_234352.constantField Fq K)[X]) (K := K) D hadd hmul hDA
  have h0' : (h : K) ≠ 0 := by
    intro hz; exact h0 (Subtype.ext hz)
  refine ⟨h, h0', ?_, ?_⟩
  · have := genfin (RatFunc (OMA.S_mo_234352.constantField Fq K)) (A := (OMA.S_mo_234352.constantField Fq K)[X]) (K := K) h h0
    convert this using 3 with P
    simp only [halg]
  · intro P hP hA' hv
    have hA : ∀ a : (OMA.S_mo_234352.constantField Fq K)[X], algebraMap (OMA.S_mo_234352.constantField Fq K)[X] K a ∈ P := fun a => by rw [halg]; exact hA' a
    have hh1 : P.valuation (h : K) = 1 := val_eq_one_of_le P _ (int_mem P hA _ h.2) hv
    have hDB : ∀ b : integralClosure (OMA.S_mo_234352.constantField Fq K)[X] K, D b ∈ P := by
      intro b
      have hm := int_mem P hA _ (hh b)
      rw [← P.valuation_le_one_iff, map_mul, hh1, one_mul] at hm
      exact (P.valuation_le_one_iff _).mp hm
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨b, c, hc, rfl⟩ := rep (RatFunc (OMA.S_mo_234352.constantField Fq K)) P hP hA x hx
      have hc0 : (c : K) ≠ 0 := by
        intro hz; rw [hz, map_zero] at hc; exact zero_ne_one hc
      have hinv : (c : K)⁻¹ ∈ P := by
        rw [← P.valuation_le_one_iff, map_inv₀, hc, inv_one]
      have key : D (b : K) = (b : K) / c * D c + c * D ((b : K) / c) := by
        rw [← hmul]; congr 1; field_simp
      have : D ((b : K) / c) = (D b - (b : K) / c * D c) * (c : K)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hc0]; linear_combination (-1 : K) * key
      rw [this]
      exact mul_mem (sub_mem (hDB b) (mul_mem hx (hDB c))) hinv
    · obtain ⟨a, ha0, hav⟩ := exists_base (RatFunc (OMA.S_mo_234352.constantField Fq K)) P hP hA
      exact ⟨a, ha0, by rw [← halg]; exact hav⟩

lemma omega_span (t : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t}) K)
    (x : K) : ∃ c : K, KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x = c • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t := by
  set E := IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t}
  set W : Submodule K (Ω[K⁄(OMA.S_mo_234352.constantField Fq K)]) := Submodule.span K {KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t} with hW
  have hE : ∀ a ∈ E, KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K a ∈ W := by
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; rw [hx]; exact Submodule.subset_span rfl
    | algebraMap c => rw [Derivation.map_algebraMap]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | inv x _ hx =>
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero, map_zero]; exact W.zero_mem
      · have h1 : KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K (x * x⁻¹) = 0 := by
          rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero]
        rw [Derivation.leibniz] at h1
        have h2 : x • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x⁻¹ = -(x⁻¹ • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x) := by
          rw [eq_neg_iff_add_eq_zero]; exact h1
        have h3 : KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x⁻¹ = x⁻¹ • (x • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x⁻¹) := by
          rw [smul_smul, inv_mul_cancel₀ hx0, one_smul]
        rw [h3, h2]
        exact W.smul_mem _ (W.neg_mem (W.smul_mem _ hx))
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hx)
  have hmap : ∀ w : Ω[E⁄(OMA.S_mo_234352.constantField Fq K)], KaehlerDifferential.map (OMA.S_mo_234352.constantField Fq K) (OMA.S_mo_234352.constantField Fq K) E K w ∈ W := by
    intro w
    have hw : w ∈ Submodule.span E (Set.range (KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) E)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      rw [KaehlerDifferential.map_D]
      exact hE _ a.2
    | zero => rw [map_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact W.add_mem hy hz
    | smul e z _ hz =>
      rw [LinearMap.map_smul]
      exact Submodule.smul_of_tower_mem W e hz
  have hrange : ∀ y : TensorProduct E K (Ω[E⁄(OMA.S_mo_234352.constantField Fq K)]), KaehlerDifferential.mapBaseChange (OMA.S_mo_234352.constantField Fq K) E K y ∈ W := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact W.zero_mem
    | tmul r w => rw [KaehlerDifferential.mapBaseChange_tmul]; exact W.smul_mem _ (hmap w)
    | add y z hy hz => rw [map_add]; exact W.add_mem hy hz
  have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_isSeparable E K
  have hker : KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x ∈
      LinearMap.ker (KaehlerDifferential.map (OMA.S_mo_234352.constantField Fq K) E K K) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hker
  obtain ⟨y, hy⟩ := hker
  have := hrange y
  rw [hy, hW, Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

lemma dt_ne (t : K) (hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t}) K) :
    KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t ≠ 0 := by
  intro h0
  have hall : ∀ x : K, KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K x = 0 := by
    intro x
    obtain ⟨c, hc⟩ := omega_span (Fq := Fq) t hsep x
    rw [hc, h0, smul_zero]
  have hsub : Subsingleton (Ω[K⁄(OMA.S_mo_234352.constantField Fq K)]) := by
    rw [← Submodule.subsingleton_iff K, ← subsingleton_iff_bot_eq_top,
      ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩; exact hall x
  have : Algebra.FormallyUnramified (OMA.S_mo_234352.constantField Fq K) K := ⟨hsub⟩
  have := essfin (Fq := Fq) (K := K)
  have : Algebra.IsSeparable (OMA.S_mo_234352.constantField Fq K) K := Algebra.FormallyUnramified.isSeparable (OMA.S_mo_234352.constantField Fq K) K
  exact not_alg (Fq := Fq) (K := K) inferInstance

lemma ff_mem (P : ValuationSubring K) (c : (OMA.S_mo_234352.constantField Fq K)) : (c : K) ∈ P := by
  have hint : ∀ x : Fq, IsIntegral ℤ x := by
    intro x
    refine ⟨X ^ Fintype.card Fq - X, ?_, ?_⟩
    · apply monic_X_pow_sub; rw [degree_X]; exact_mod_cast Fintype.one_lt_card
    · simp [FiniteField.pow_card]
  have : Algebra.IsIntegral ℤ Fq := ⟨hint⟩
  have hc : IsIntegral Fq (c : K) := mem_algebraicClosure_iff'.mp c.2
  have hcZ : IsIntegral ℤ (c : K) := isIntegral_trans (A := Fq) _ hc
  exact int_mem P (A := ℤ) (fun a => by rw [eq_intCast]; exact intCast_mem P a) _ hcZ

lemma aeval_mem (P : ValuationSubring K) (s : K) (hs : s ∈ P) (p : (OMA.S_mo_234352.constantField Fq K)[X]) : aeval s p ∈ P := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact ff_mem (Fq := Fq) P c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (ff_mem (Fq := Fq) P c) (pow_mem hs _)

lemma adjoin_inv_eq (t : K) :
    IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t⁻¹} = IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self (OMA.S_mo_234352.constantField Fq K) t⁻¹)
    rwa [inv_inv] at this

lemma lt1 (P : ValuationSubring K) {x y : K} (hx : x ∈ P) (hy : P.valuation y < 1) :
    P.valuation (x * y) < 1 := by
  rw [map_mul]
  calc P.valuation x * P.valuation y ≤ 1 * P.valuation y :=
        mul_le_mul_left ((P.valuation_le_one_iff x).mpr hx) _
    _ = P.valuation y := one_mul _
    _ < 1 := hy

lemma final (t : K) (hsep0 : OMA.S_mo_234352.IsSeparatingElement Fq K t) :
    (OMA.S_mo_234352.badPlaces Fq K t).Finite := by
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t}) K := hsep0
  have hdt := dt_ne (Fq := Fq) t hsep
  choose Dv hDv using omega_span (Fq := Fq) t hsep
  have huniq : ∀ a b : K, a • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t = b • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t →
      a = b := fun a b h => smul_left_injective K hdt h
  have hadd : ∀ x y, Dv (x + y) = Dv x + Dv y := by
    intro x y; apply huniq; rw [add_smul, ← hDv, ← hDv, ← hDv, map_add]
  have hmul : ∀ x y, Dv (x * y) = x * Dv y + y * Dv x := by
    intro x y; apply huniq
    rw [← hDv, Derivation.leibniz, hDv x, hDv y, smul_smul, smul_smul, ← add_smul]
  have hDp : ∀ p : (OMA.S_mo_234352.constantField Fq K)[X], Dv (aeval t p) = aeval t (derivative p) := by
    intro p; apply huniq; rw [← hDv, Derivation.map_aeval]
  obtain ⟨h, h0, hfin1, hgood⟩ := side_good (Fq := Fq) t hsep Dv hadd hmul hDp
  have hsep2 : Algebra.IsSeparable (IntermediateField.adjoin (OMA.S_mo_234352.constantField Fq K) {t⁻¹}) K := by
    rw [adjoin_inv_eq]; exact hsep
  have hfin2 := side_fin (Fq := Fq) t⁻¹ hsep2
  apply (hfin1.union hfin2).subset
  rintro P ⟨hP, tP, hmax, hval⟩
  by_cases ht : t ∈ P
  · have hA : ∀ p : (OMA.S_mo_234352.constantField Fq K)[X], aeval t p ∈ P := aeval_mem (Fq := Fq) P t ht
    by_cases hv : P.valuation h < 1
    · exact Or.inl ⟨hP, hA, hv⟩
    · exfalso
      obtain ⟨hDP, a, ha0, hav⟩ := hgood P hP hA hv
      have hπ : P.valuation (tP : K) < 1 := by
        have : tP ∈ IsLocalRing.maximalIdeal P := by
          rw [hmax]; exact Ideal.mem_span_singleton_self _
        exact (P.valuation_lt_one_iff tP).mp this
      have hπP : (tP : K) ∈ P := tP.2
      let ψ : (OMA.S_mo_234352.constantField Fq K)[X] →+* P := (aeval t).toRingHom.codRestrict P hA
      let Q := Ideal.comap ψ (IsLocalRing.maximalIdeal P)
      have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
      have hmemQ : ∀ p, p ∈ Q ↔ P.valuation (aeval t p) < 1 := by
        intro p
        rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
        rfl
      have haQ : a ∈ Q := (hmemQ a).mpr hav
      have hQne : Q ≠ ⊥ := by
        intro hb; rw [hb, Ideal.mem_bot] at haQ; exact ha0 haQ
      have hgprime : Prime (Submodule.IsPrincipal.generator Q) :=
        Submodule.IsPrincipal.prime_generator_of_isPrime Q hQne
      have hgQ : Submodule.IsPrincipal.generator Q ∈ Q := Submodule.IsPrincipal.generator_mem Q
      set g := Submodule.IsPrincipal.generator Q
      have : PerfectField (OMA.S_mo_234352.constantField Fq K) := Algebra.IsAlgebraic.perfectField Fq
      have hsepg : g.Separable := PerfectField.separable_of_irreducible hgprime.irreducible
      obtain ⟨u, w, huw⟩ := hsepg
      have hgv : P.valuation (aeval t g) < 1 := (hmemQ g).mp hgQ
      have hgm : (⟨aeval t g, hA g⟩ : P) ∈ IsLocalRing.maximalIdeal P :=
        (P.valuation_lt_one_iff _).mpr hgv
      rw [hmax, Ideal.mem_span_singleton'] at hgm
      obtain ⟨y, hy⟩ := hgm
      have hyK : aeval t g = (y : K) * (tP : K) := by
        have := congrArg Subtype.val hy
        exact this.symm
      have hDπP : Dv tP ∈ P := hDP _ hπP
      have hDπ1 : P.valuation (Dv tP) = 1 := by
        by_contra hne
        have hlt : P.valuation (Dv tP) < 1 :=
          lt_of_le_of_ne ((P.valuation_le_one_iff _).mpr hDπP) hne
        have hdg : P.valuation (aeval t (derivative g)) < 1 := by
          rw [← hDp, hyK, hmul]
          apply Valuation.map_add_lt
          · exact lt1 P y.2 hlt
          · rw [mul_comm]; exact lt1 P (hDP _ y.2) hπ
        have h1 : P.valuation (1 : K) < 1 := by
          have := congrArg (aeval t) huw
          rw [map_one, map_add, map_mul, map_mul] at this
          rw [← this]
          apply Valuation.map_add_lt
          · exact lt1 P (aeval_mem (Fq := Fq) P t ht u) hgv
          · exact lt1 P (aeval_mem (Fq := Fq) P t ht w) hdg
        rw [map_one] at h1; exact lt_irrefl _ h1
      have hDπ0 : Dv tP ≠ 0 := by
        intro hz; rw [hz, map_zero] at hDπ1; exact zero_ne_one hDπ1
      have hspec : KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t = (Dv tP)⁻¹ • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K tP := by
        rw [hDv (tP : K), smul_smul, inv_mul_cancel₀ hDπ0, one_smul]
      have hex : ∃! f : K, KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K t = f • KaehlerDifferential.D (OMA.S_mo_234352.constantField Fq K) K tP := by
        refine ⟨(Dv tP)⁻¹, hspec, ?_⟩
        intro f hf
        rw [hDv (tP : K), smul_smul] at hf
        have := huniq 1 (f * Dv tP) (by rw [one_smul]; exact hf)
        exact eq_inv_of_mul_eq_one_left this.symm
      have hdq : OMA.S_mo_234352.diffQuot Fq K t tP = (Dv tP)⁻¹ := by
        unfold OMA.S_mo_234352.diffQuot
        rw [dif_pos hex]
        exact hex.unique hex.exists.choose_spec hspec
      apply hval
      rw [hdq, map_inv₀, hDπ1, inv_one]
  · right
    have hti : P.valuation t⁻¹ < 1 := by
      have : 1 < P.valuation t := by
        rw [← not_le, P.valuation_le_one_iff]; exact ht
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ this
    have htiP : t⁻¹ ∈ P := (P.valuation_le_one_iff _).mp hti.le
    exact ⟨hP, aeval_mem (Fq := Fq) P _ htiP, hti⟩

end Specific

end X289B

theorem OMA.solution : type_of% @OMA.S_mo_234352.main := by
  intro Fq K _ _ _ _ _ _ _ t hsep
  exact X289B.final t hsep
