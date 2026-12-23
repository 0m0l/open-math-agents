import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean#L125-L226 (via LTS Wiki)
-- The lemmas below adapt the LFunctionStructure proof from the same source.
-- Retain the good reduction condition in the local recurrence and use the
-- uniqueness of the place of ℚ of residue characteristic p.
namespace OMA.LFunctionStructure

open ArithmeticFunction IsDedekindDomain NumberField Polynomial

lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e1 : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e2 : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* IsLocalRing.ResidueField ℤ_[p] :=
    IsLocalRing.ResidueField.mapEquiv e1
  let e3 : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    e2.trans (PadicInt.residueField (p := p))
  rw [Nat.card_congr e3.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma localPolynomial_coeff_zero (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  rw [PowerSeries.constantCoeff_invOfUnit]
  rfl

lemma localPowerSeries_mul_localPolynomial (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  exact PowerSeries.invOfUnit_mul (W.localPolynomial R : PowerSeries ℤ) 1
    (by simp [localPolynomial_coeff_zero])

lemma localPowerSeries_recurrence (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    ∃ c : ℤ, ((c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∧
        (W.minimal R).HasGoodReduction R) ∨
      (c = 0 ∧ ¬ (W.minimal R).HasGoodReduction R)) ∧
      ∀ k : ℕ, (W.localPowerSeries R).coeff (k + 2) =
        (W.localPowerSeries R).coeff 1 * (W.localPowerSeries R).coeff (k + 1) -
          c * (W.localPowerSeries R).coeff k := by
  classical
  set f : PowerSeries ℤ := W.localPowerSeries R
  set P : ℤ[X] := W.localPolynomial R
  have hmul : f * (P : PowerSeries ℤ) = 1 := localPowerSeries_mul_localPolynomial R W
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact localPowerSeries_constantCoeff R W
  have hcoeff_quad (a c : ℤ) (hP : P = 1 - C a * X + C c * X ^ 2) :
      ∀ k : ℕ, f.coeff (k + 2) = f.coeff 1 * f.coeff (k + 1) - c * f.coeff k := by
    have hP_ps : (P : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
      rw [hP]
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
    have h1 : f.coeff 1 = a := by
      have hc := congrArg (PowerSeries.coeff 1) hmul
      rw [hP_ps, mul_add, mul_sub, mul_one, map_add, map_sub] at hc
      have h1_zero : (PowerSeries.coeff 1) (1 : PowerSeries ℤ) = 0 := by simp
      have h_ax : (PowerSeries.coeff 1) (f * (PowerSeries.C a * PowerSeries.X)) = a := by
        rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, hf0, one_mul]
      have h_cx2 : (PowerSeries.coeff 1) (f * (PowerSeries.C c * PowerSeries.X ^ 2)) = 0 := by
        rw [pow_two, ← mul_assoc, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
          PowerSeries.coeff_zero_mul_X]
      rw [h1_zero, h_ax, h_cx2, add_zero] at hc
      linarith
    intro k
    have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
    rw [hP_ps, mul_add, mul_sub, mul_one, map_add, map_sub] at hc
    have h_one : (PowerSeries.coeff (k + 2)) (1 : PowerSeries ℤ) = 0 := by simp
    have h_ax : (PowerSeries.coeff (k + 2)) (f * (PowerSeries.C a * PowerSeries.X)) =
        a * f.coeff (k + 1) := by
      rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
      ring
    have h_cx2 : (PowerSeries.coeff (k + 2)) (f * (PowerSeries.C c * PowerSeries.X ^ 2)) =
        c * f.coeff k := by
      rw [pow_two, ← mul_assoc, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
      ring
    rw [h_one, h_ax, h_cx2] at hc
    rw [h1]
    linarith
  have hPdef : P =
      letI W' := W.minimal R
      letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
      letI a : ℤ := q + 1 - (Nat.card (W'.reduction R).toAffine.Point)
      if W'.HasGoodReduction R then 1 - C a * X + C q * X ^ 2
      else if W'.HasSplitMultiplicativeReduction R then 1 - X
      else if W'.HasMultiplicativeReduction R then 1 + X
      else 1 := rfl
  split_ifs at hPdef with hg hs hm
  · exact ⟨_, Or.inl ⟨rfl, hg⟩, hcoeff_quad _ _ hPdef⟩
  · refine ⟨0, Or.inr ⟨rfl, hg⟩, hcoeff_quad 1 0 ?_⟩
    rw [hPdef]; simp
  · refine ⟨0, Or.inr ⟨rfl, hg⟩, hcoeff_quad (-1) 0 ?_⟩
    rw [hPdef]; simp
  · refine ⟨0, Or.inr ⟨rfl, hg⟩, hcoeff_quad 0 0 ?_⟩
    rw [hPdef]; simp

lemma lfunction_apply_prime_pow (E : WeierstrassCurve.Affine ℚ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    E.LFunction (p ^ k) =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff k := by
  intro v
  classical
  have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq_prime]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w => Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have hqv : q v = p := hv_card
  have hq_eq (w : HeightOneSpectrum (𝓞 ℚ)) : q w = (Rat.HeightOneSpectrum.primesEquiv w : ℕ) :=
    residueField_card_eq_prime w
  have hq_inj : Function.Injective q := fun w₁ w₂ h => by
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    rw [← hq_eq w₁, ← hq_eq w₂, h]
  have : Northcott q := ⟨fun B => (Set.finite_le_nat B).preimage hq_inj.injOn⟩
  have hF1 : ∀ w, (F w).constantCoeff = 1 := fun w => localPowerSeries_constantCoeff _ _
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q F hF1 (p ^ k)
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp htend
  let s' := insert v s
  have hprod : (∏ w ∈ s', ArithmeticFunction.ofPowerSeries (q w) (F w)) (p ^ k) =
      E.LFunction (p ^ k) :=
    hs s' (Finset.subset_insert v s)
  have hother (t : Finset (HeightOneSpectrum (𝓞 ℚ))) (ht : ∀ w ∈ t, w ≠ v) :
      ∀ m : ℕ, (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (F w)) (p ^ m) =
        if m = 0 then 1 else 0 := by
    induction t using Finset.induction_on with
    | empty =>
      intro m
      simp [ArithmeticFunction.one_apply, hp.ne_one]
    | @insert w t hwt ih =>
      intro m
      rw [Finset.prod_insert hwt, ArithmeticFunction.mul_apply]
      have hw_ne : w ≠ v := ht w (Finset.mem_insert_self w t)
      have hqw_prime : (q w).Prime := by
        rw [hq_eq w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2
      have hqw_ne : q w ≠ p := fun h => hw_ne (hq_inj (h.trans hqv.symm))
      have hw_at (d : ℕ) (hd : d ∣ p ^ m) :
          ArithmeticFunction.ofPowerSeries (q w) (F w) d = if d = 1 then 1 else 0 := by
        obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
        by_cases hj : j = 0
        · subst hj; simp [hF1 w]
        · rw [if_neg (by intro h; have := (Nat.pow_eq_one.mp h).resolve_left hp.ne_one; exact hj this)]
          rw [ArithmeticFunction.ofPowerSeries_apply hqw_prime.one_lt, Function.extend_apply']
          · rfl
          · rintro ⟨r, hr⟩
            have hr0 : r ≠ 0 := by
              rintro rfl
              simp only [pow_zero] at hr
              exact hj ((Nat.pow_eq_one.mp hr.symm).resolve_left hp.ne_one)
            have hdvd : q w ∣ p ^ j := hr ▸ dvd_pow_self (q w) hr0
            have hdvd' : q w ∣ p := hqw_prime.dvd_of_dvd_pow hdvd
            exact hqw_ne ((Nat.prime_dvd_prime_iff_eq hqw_prime hp).mp hdvd')
      have hsum : ∑ x ∈ (p ^ m).divisorsAntidiagonal,
          ArithmeticFunction.ofPowerSeries (q w) (F w) x.1 *
          (∏ u ∈ t, ArithmeticFunction.ofPowerSeries (q u) (F u)) x.2 =
          ArithmeticFunction.ofPowerSeries (q w) (F w) 1 *
          (∏ u ∈ t, ArithmeticFunction.ofPowerSeries (q u) (F u)) (p ^ m) := by
        rw [Finset.sum_eq_single (1, p ^ m)]
        · rintro ⟨a, b⟩ hab hne
          rw [Nat.mem_divisorsAntidiagonal] at hab
          have ha : a ∣ p ^ m := ⟨b, hab.1.symm⟩
          rw [hw_at a ha]
          split_ifs with ha1
          · subst ha1
            simp only [one_mul] at hab
            exact absurd (by ext; rfl; exact hab.1) hne
          · simp
        · intro hmem
          exfalso
          exact hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _, pow_ne_zero m hp.ne_zero⟩)
      rw [hsum, ArithmeticFunction.ofPowerSeries_apply_one, hF1 w, one_mul]
      exact ih (fun u hu => ht u (Finset.mem_insert_of_mem hu)) m
  rw [← hprod, ← Finset.mul_prod_erase s' _ (Finset.mem_insert_self v s),
    ArithmeticFunction.mul_apply]
  have hsum : ∑ x ∈ (p ^ k).divisorsAntidiagonal,
      ArithmeticFunction.ofPowerSeries (q v) (F v) x.1 *
      (∏ u ∈ s'.erase v, ArithmeticFunction.ofPowerSeries (q u) (F u)) x.2 =
      ArithmeticFunction.ofPowerSeries (q v) (F v) (p ^ k) *
      (∏ u ∈ s'.erase v, ArithmeticFunction.ofPowerSeries (q u) (F u)) 1 := by
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rintro ⟨a, b⟩ hab hne
      rw [Nat.mem_divisorsAntidiagonal] at hab
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨a, by rw [mul_comm]; exact hab.1.symm⟩
      rw [hother (s'.erase v) (fun u hu => (Finset.mem_erase.mp hu).1) j]
      split_ifs with hj0
      · subst hj0
        simp only [pow_zero, mul_one] at hab
        exact absurd (by ext; exact hab.1; rfl) hne
      · simp
    · intro hmem
      exfalso
      exact hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)
  rw [hsum]
  have h1 : (∏ u ∈ s'.erase v, ArithmeticFunction.ofPowerSeries (q u) (F u)) 1 = 1 := by
    simpa [pow_zero] using hother (s'.erase v) (fun u hu => (Finset.mem_erase.mp hu).1) 0
  rw [h1, mul_one, hqv, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]


end OMA.LFunctionStructure

open OMA.LFunctionStructure IsDedekindDomain NumberField in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2.H1 := by
  classical
  intro A B _ _ E p hp c k
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hv : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq_prime]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  obtain ⟨d, hd, hrec⟩ := localPowerSeries_recurrence (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ))
  rw [hv] at hd
  have e : c = d := by
    dsimp only [c]
    rcases hd with ⟨he,hgood⟩ | ⟨he,hbad⟩
    · rw [if_pos]
      · exact he.symm
      · exact ⟨v, hv, hgood⟩
    · rw [if_neg]
      · exact he.symm
      rintro ⟨w,hw,hwgood⟩
      have hwv : w = v := by
        apply Rat.HeightOneSpectrum.primesEquiv.injective
        apply Subtype.ext
        rw [← residueField_card_eq_prime, ← residueField_card_eq_prime, hw, hv]
      subst w
      exact hbad hwgood
  rw [e]
  have h0 := lfunction_apply_prime_pow E p hp k
  have h1 := lfunction_apply_prime_pow E p hp 1
  have h1' := lfunction_apply_prime_pow E p hp (k + 1)
  have h2 := lfunction_apply_prime_pow E p hp (k + 2)
  dsimp only [v] at h0 h1 h1' h2 ⊢
  rw [pow_one] at h1
  rw [h0, h1, h1', h2]
  exact hrec k
