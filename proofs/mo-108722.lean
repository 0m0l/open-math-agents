import OMAStatements.S_mo_108722
import Mathlib

/-!
(a) The Laurent polynomial of `f` has support in degrees `≥ 0`, the inverted one of `g` in
degrees `≤ 0`, so both are constant and equal. (b) follows from (a) over the dual numbers.
(c) is `KaehlerDifferential.polynomialEquiv`. (d) A `K`-homogeneous injective map `F` would make
the homs `φ` and `X • φ` proportional with a constant factor, which fails after evaluating at
`D X` and using injectivity of the localization map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108722.main := by
  have hsupp : ∀ (B : Type) [CommRing B] (f : Polynomial B) (n : ℤ),
      f.toLaurent.coeff n ≠ 0 → 0 ≤ n := by
    intro B _ f n hn
    have hm : n ∈ f.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr hn
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hm
    obtain ⟨m, -, rfl⟩ := hm
    exact Int.natCast_nonneg m
  have hzero : ∀ (B : Type) [CommRing B] (f g : Polynomial B),
      f.toLaurent = LaurentPolynomial.invert g.toLaurent →
      ∀ n : ℤ, n ≠ 0 → f.toLaurent.coeff n = 0 := by
    intro B _ f g h n hn
    by_contra hc
    have h1 := hsupp B f n hc
    rw [h, LaurentPolynomial.invert_apply] at hc
    have h2 := hsupp B g (-n) hc
    omega
  have hcoef : ∀ (B : Type) [CommRing B] (f g : Polynomial B),
      f.toLaurent = LaurentPolynomial.invert g.toLaurent → f = Polynomial.C (f.coeff 0) := by
    intro B _ f g h
    ext k
    rw [Polynomial.coeff_C]
    split_ifs with hk
    · rw [hk]
    · by_contra hc
      have hm : (k : ℤ) ∈ f.toLaurent.coeff.support := by
        rw [LaurentPolynomial.support_coeff_toLaurent]
        exact Finset.mem_map_of_mem _ (Polynomial.mem_support_iff.mpr hc)
      exact Finsupp.mem_support_iff.mp hm (hzero B f g h k (by exact_mod_cast hk))
  have ha : ∀ (B : Type) [CommRing B] (f g : Polynomial B),
      OMA.S_mo_108722.Compatible f g ↔ ∃! b : B, f = Polynomial.C b ∧ g = Polynomial.C b := by
    intro B _ f g
    constructor
    · intro h
      unfold OMA.S_mo_108722.Compatible at h
      have hg : g.toLaurent = LaurentPolynomial.invert f.toLaurent := by
        rw [h]
        exact (LaurentPolynomial.invert.symm_apply_apply g.toLaurent).symm
      have hf := hcoef B f g h
      have hg' := hcoef B g f hg
      have hab : f.coeff 0 = g.coeff 0 := by
        have h2 := h
        rw [hf, hg', Polynomial.toLaurent_C, Polynomial.toLaurent_C,
          LaurentPolynomial.invert_C] at h2
        have h3 := LaurentPolynomial.ext_iff.mp h2 0
        rw [LaurentPolynomial.C_apply, LaurentPolynomial.C_apply, if_pos rfl, if_pos rfl] at h3
        exact h3
      refine ⟨f.coeff 0, ⟨hf, ?_⟩, fun b hb => ?_⟩
      · rw [hab]
        exact hg'
      · rw [hb.1, Polynomial.coeff_C_zero]
    · rintro ⟨b, ⟨rfl, rfl⟩, -⟩
      unfold OMA.S_mo_108722.Compatible
      rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
  refine ⟨ha, fun K _ => ⟨fun f g => ?_, ?_⟩⟩
  · constructor
    · rintro ⟨hc, hf0, -⟩
      obtain ⟨b, ⟨hfb, hgb⟩, -⟩ := (ha _ f g).mp hc
      rw [hfb, Polynomial.map_C, Polynomial.C_eq_zero] at hf0
      have hb : b = TrivSqZeroExt.inr b.snd := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [TrivSqZeroExt.fst_inr]
          exact hf0
        · rw [TrivSqZeroExt.snd_inr]
      refine ⟨b.snd, ⟨hfb.trans (congrArg _ hb), hgb.trans (congrArg _ hb)⟩, fun v hv => ?_⟩
      have h1 := hv.1.symm.trans hfb
      rw [Polynomial.C_inj] at h1
      rw [← h1, TrivSqZeroExt.snd_inr]
    · rintro ⟨v, ⟨rfl, rfl⟩, -⟩
      refine ⟨(ha _ _ _).mpr ⟨TrivSqZeroExt.inr v, ⟨rfl, rfl⟩,
        fun _ h => (Polynomial.C_inj.mp h.1).symm⟩, ?_, ?_⟩
      · simp
      · simp
  · intro p R
    refine ⟨⟨KaehlerDifferential.polynomialEquiv K, ?_⟩, ?_⟩
    · rw [KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
    · intro F hF hinj
      have hinjL : Function.Injective (algebraMap (Polynomial K) R) :=
        IsLocalization.injective R
          (@Ideal.primeCompl_le_nonZeroDivisors _ _ _ _ (RingHom.ker_isPrime (Polynomial.evalRingHom (0 : K))))
      let φ1 := (Algebra.linearMap (Polynomial K) R).comp
        (KaehlerDifferential.polynomialEquiv K).toLinearMap
      have hφ : ∀ r : Polynomial K,
          (r • φ1) (KaehlerDifferential.D K (Polynomial K) Polynomial.X) =
            algebraMap (Polynomial K) R r := by
        intro r
        rw [LinearMap.smul_apply]
        show r • algebraMap (Polynomial K) R (KaehlerDifferential.polynomialEquiv K
          (KaehlerDifferential.D K (Polynomial K) Polynomial.X)) = algebraMap (Polynomial K) R r
        rw [KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X, map_one,
          Algebra.smul_def, mul_one]
      have hF0 : F 0 = 0 := by
        have h0 := hF 0 0
        rw [map_zero, zero_smul, zero_mul] at h0
        exact h0
      have h1 : F φ1 ≠ 0 := by
        intro h
        have h0 : φ1 = 0 := hinj (h.trans hF0.symm)
        have h2 := hφ 1
        rw [h0, smul_zero, LinearMap.zero_apply, ← map_zero (algebraMap (Polynomial K) R)] at h2
        exact zero_ne_one (hinjL h2)
      have h3 : F (Polynomial.C (F ((Polynomial.X : Polynomial K) • φ1) / F φ1) • φ1) = F ((Polynomial.X : Polynomial K) • φ1) := by
        rw [hF, div_mul_cancel₀ _ h1]
      have h4 : (Polynomial.C (F ((Polynomial.X : Polynomial K) • φ1) / F φ1) • φ1)
            (KaehlerDifferential.D K (Polynomial K) Polynomial.X) =
          ((Polynomial.X : Polynomial K) • φ1) (KaehlerDifferential.D K (Polynomial K) Polynomial.X) := by
        rw [hinj h3]
      rw [hφ, hφ] at h4
      exact Polynomial.X_ne_C _ (hinjL h4).symm
