import OMAStatements.S_mo_373622
import Mathlib

open MvPolynomial OMA.S_mo_373622

private lemma isRelPrime_X0_X1 (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    IsRelPrime (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) (X (⟨1, by omega⟩ : Fin n)) := by
  intro d hd0 hd1
  obtain ⟨a, ha⟩ := hd0
  obtain ⟨b, hb⟩ := hd1
  have h0_ne : (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ≠ 0 := MvPolynomial.X_ne_zero _
  have hd_ne : d ≠ 0 := fun h => h0_ne (by rw [ha, h, zero_mul])
  have ha_ne : a ≠ 0 := fun h => h0_ne (by rw [ha, h, mul_zero])
  have hdeg0 : d.totalDegree + a.totalDegree = 1 := by
    have h := MvPolynomial.totalDegree_mul_of_isDomain hd_ne ha_ne
    rw [← ha, MvPolynomial.totalDegree_X] at h
    exact h.symm
  by_cases hd0_deg : d.totalDegree = 0
  · have hc : d = C (coeff 0 d) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0_deg
    have hc_ne : coeff 0 d ≠ 0 := fun h => hd_ne (by rw [hc, h, map_zero])
    rw [hc]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc_ne)
  · exfalso
    have ha0_deg : a.totalDegree = 0 := by omega
    have hc : a = C (coeff 0 a) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0_deg
    have hc_ne : coeff 0 a ≠ 0 := fun h => ha_ne (by rw [hc, h, map_zero])
    have hd_eq : d = C (coeff 0 a)⁻¹ * X ⟨0, by omega⟩ := by
      have : C (coeff 0 a) * d = X ⟨0, by omega⟩ := by rw [← hc, mul_comm]; exact ha.symm
      have := congrArg (fun p => C (coeff 0 a)⁻¹ * p) this
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at this
      exact this
    let pt : Fin n → K := fun i => if i.val = 1 then 1 else 0
    have hev := congrArg (MvPolynomial.eval pt) hb
    rw [hd_eq] at hev
    simp [pt] at hev

theorem OMA.solution : type_of% @OMA.S_mo_373622.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ S hfin q hq
    have hint : IsIntegral R q :=
      Algebra.IsIntegral.isIntegral (R := R) (x := (⟨q, hq⟩ : S)) |> fun h => by
        exact h.map S.val
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  · intro R _ _ _ x y hrel hx hy q ⟨a, m, ham⟩ ⟨b, k, hbk⟩
    have hpow : IsRelPrime (x ^ m) (y ^ k) := hrel.pow_left.pow_right
    have hEq_frac : algebraMap R (FractionRing R) (a * y ^ k) =
        algebraMap R (FractionRing R) (b * x ^ m) := by
      simp only [map_mul]
      rw [← ham, ← hbk]
      ring
    have hEq : a * y ^ k = b * x ^ m :=
      IsFractionRing.injective R (FractionRing R) hEq_frac
    have hdvd : x ^ m ∣ a * y ^ k := ⟨b, by rw [hEq, mul_comm]⟩
    have hdvd_a : x ^ m ∣ a := hpow.dvd_of_dvd_mul_right hdvd
    obtain ⟨r, hr⟩ := hdvd_a
    refine ⟨r, ?_⟩
    have hxm_ne : algebraMap R (FractionRing R) (x ^ m) ≠ 0 := by
      intro h0
      exact pow_ne_zero m hx (IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero]))
    apply mul_right_cancel₀ hxm_ne
    rw [ham, hr, map_mul, mul_comm]
  · intro K _ n hn
    have hrel := isRelPrime_X0_X1 K n hn
    refine ⟨hrel, ?_⟩
    intro q h0 h1
    have hrel_pow : ∀ m k : ℕ, IsRelPrime ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m)
        ((X (⟨1, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ k) :=
      fun m k => hrel.pow_left.pow_right
    obtain ⟨a, m, ham⟩ := h0
    obtain ⟨b, k, hbk⟩ := h1
    have hEq_frac : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (a * X ⟨1, by omega⟩ ^ k) =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (b * X ⟨0, by omega⟩ ^ m) := by
      simp only [map_mul]
      rw [← ham, ← hbk]; ring
    have hEq := IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) hEq_frac
    obtain ⟨r, hr⟩ := (hrel_pow m k).dvd_of_dvd_mul_right ⟨b, by rw [hEq, mul_comm]⟩
    refine ⟨r, ?_⟩
    have hxm_ne : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (X ⟨0, by omega⟩ ^ m) ≠ 0 := by
      intro h0
      exact pow_ne_zero m (MvPolynomial.X_ne_zero _)
        (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    apply mul_right_cancel₀ hxm_ne
    rw [ham, hr, map_mul, mul_comm]
  · intro R S _ _ _ f g hgf hginj hsurj
    have hbij : Function.Bijective f := by
      constructor
      · intro r1 r2 hr
        apply IsFractionRing.injective R (FractionRing R)
        rw [← hgf r1, ← hgf r2, hr]
      · intro s
        obtain ⟨r, hr⟩ := hsurj s
        refine ⟨r, hginj ?_⟩
        rw [hgf r, hr]
    exact ⟨RingEquiv.ofBijective f hbij⟩
  · intro K _ ⟨r, hr⟩
    have hx_ne : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))
        (X 0) ≠ 0 := by
      intro h0
      exact MvPolynomial.X_ne_zero (0 : Fin 1) (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hmul : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))
        (r * X 0) = algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) 1 := by
      rw [map_mul, hr, inv_mul_cancel₀ hx_ne, map_one]
    have hpoly : r * X 0 = 1 := IsFractionRing.injective _ _ hmul
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : K))) hpoly
    simp at hev
