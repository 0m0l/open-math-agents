import OMAStatements.S_mo_405524
import Mathlib

open Polynomial MvPolynomial

namespace Mo405524Work

noncomputable section

-- Section 1: No nonconstant solution to A^4 + B^4 = E^2 in F[T] for char F = 0

lemma natDegree_sub_le_max {F : Type*} [Field F] (p q : Polynomial F) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree := by
  simpa [sub_eq_add_neg, natDegree_neg] using natDegree_add_le p (-q)

lemma natDegree_derivative_mul_le {F : Type*} [Field F] (p q : Polynomial F) :
    (p * derivative q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : derivative q = 0
  · simp [hq]
  have h1 : (p * derivative q).natDegree = p.natDegree + (derivative q).natDegree :=
    natDegree_mul hp hq
  have h2 : (derivative q).natDegree ≤ q.natDegree - 1 := natDegree_derivative_le q
  have hq1 : 1 ≤ q.natDegree := by
    by_contra hlt
    have hq0' : q.natDegree = 0 := by omega
    apply hq
    rw [eq_C_of_natDegree_eq_zero hq0', derivative_C]
  omega

lemma no_fermat4_poly {F : Type*} [Field F] [CharZero F]
    (A B E : Polynomial F) (hcop : IsCoprime A B)
    (hdeg : 1 ≤ max A.natDegree B.natDegree) (heq : A ^ 4 + B ^ 4 = E ^ 2) : False := by
  have hA0 : A ≠ 0 := by
    intro h0; subst h0
    simp only [isCoprime_zero_left] at hcop
    have hBd : B.natDegree = 0 := natDegree_eq_zero_of_isUnit hcop
    simp [hBd] at hdeg
  have hB0 : B ≠ 0 := by
    intro h0; subst h0
    simp only [isCoprime_zero_right] at hcop
    have hAd : A.natDegree = 0 := natDegree_eq_zero_of_isUnit hcop
    simp [hAd] at hdeg
  have hE0 : E ≠ 0 := by
    intro h0; subst h0
    have hAB : A ^ 4 = -B ^ 4 := by
      have : A ^ 4 + B ^ 4 = 0 := by simpa using heq
      exact eq_neg_of_add_eq_zero_left this
    have hcop4 : IsCoprime (A ^ 4) (B ^ 4) := hcop.pow
    have hAdvd : A ^ 4 ∣ B ^ 4 := ⟨-1, by rw [hAB]; ring⟩
    have huA4 : IsUnit (A ^ 4) := by
      rcases hcop4 with ⟨u, v, huv⟩
      rcases hAdvd with ⟨c, hc⟩
      refine isUnit_of_dvd_one ⟨u + v * c, ?_⟩
      calc (1 : Polynomial F) = u * A ^ 4 + v * B ^ 4 := huv.symm
        _ = u * A ^ 4 + v * (A ^ 4 * c) := by rw [hc]
        _ = A ^ 4 * (u + v * c) := by ring
    have huB4 : IsUnit (B ^ 4) := by
      rw [show B ^ 4 = -A ^ 4 by rw [hAB]; ring]
      exact huA4.neg
    have hAd : A.natDegree = 0 := by
      have := natDegree_eq_zero_of_isUnit huA4
      rw [natDegree_pow] at this; omega
    have hBd : B.natDegree = 0 := by
      have := natDegree_eq_zero_of_isUnit huB4
      rw [natDegree_pow] at this; omega
    simp [hAd, hBd] at hdeg
  have hderiv : 2 * A ^ 3 * derivative A + 2 * B ^ 3 * derivative B = E * derivative E := by
    have hd := congrArg derivative heq
    simp only [derivative_add, derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat] at hd
    have h2 : (2 : Polynomial F) * (2 * A ^ 3 * derivative A + 2 * B ^ 3 * derivative B - E * derivative E) = 0 := by
      calc (2 : Polynomial F) * (2 * A ^ 3 * derivative A + 2 * B ^ 3 * derivative B - E * derivative E)
          = (4 * A ^ 3 * derivative A + 4 * B ^ 3 * derivative B) - 2 * E * derivative E := by ring
        _ = 0 := by rw [hd]; ring
    have h2ne : (2 : Polynomial F) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  have hW1 : 2 * B ^ 3 * (A * derivative B - derivative A * B) =
      E * (A * derivative E - 2 * derivative A * E) := by
    calc 2 * B ^ 3 * (A * derivative B - derivative A * B)
        = A * (2 * A ^ 3 * derivative A + 2 * B ^ 3 * derivative B) - 2 * derivative A * (A ^ 4 + B ^ 4) := by ring
      _ = A * (E * derivative E) - 2 * derivative A * E ^ 2 := by rw [hderiv, heq]
      _ = E * (A * derivative E - 2 * derivative A * E) := by ring
  have hW2 : 2 * A ^ 3 * (B * derivative A - derivative B * A) =
      E * (B * derivative E - 2 * derivative B * E) := by
    calc 2 * A ^ 3 * (B * derivative A - derivative B * A)
        = B * (2 * A ^ 3 * derivative A + 2 * B ^ 3 * derivative B) - 2 * derivative B * (A ^ 4 + B ^ 4) := by ring
      _ = B * (E * derivative E) - 2 * derivative B * E ^ 2 := by rw [hderiv, heq]
      _ = E * (B * derivative E - 2 * derivative B * E) := by ring
  have hWne : A * derivative B - derivative A * B ≠ 0 := by
    intro h0
    have heq' : A * derivative B = derivative A * B := sub_eq_zero.mp h0
    have hAdvd : A ∣ derivative A := by
      have : A ∣ derivative A * B := ⟨derivative B, heq'.symm⟩
      exact hcop.dvd_of_dvd_mul_right this
    have hBdvd : B ∣ derivative B := by
      have : B ∣ A * derivative B := ⟨derivative A, by rw [heq']; ring⟩
      exact hcop.symm.dvd_of_dvd_mul_left this
    have hA'0 : derivative A = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hAdvd hne
      have hlt : (derivative A).natDegree < A.natDegree := by
        have hpos : 1 ≤ A.natDegree := by
          by_contra hlt'
          have h0' : A.natDegree = 0 := by omega
          apply hne; rw [eq_C_of_natDegree_eq_zero h0', derivative_C]
        have := natDegree_derivative_le A; omega
      omega
    have hB'0 : derivative B = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hBdvd hne
      have hlt : (derivative B).natDegree < B.natDegree := by
        have hpos : 1 ≤ B.natDegree := by
          by_contra hlt'
          have h0' : B.natDegree = 0 := by omega
          apply hne; rw [eq_C_of_natDegree_eq_zero h0', derivative_C]
        have := natDegree_derivative_le B; omega
      omega
    have hAd : A.natDegree = 0 := Polynomial.derivative_eq_zero.mp hA'0
    have hBd : B.natDegree = 0 := Polynomial.derivative_eq_zero.mp hB'0
    simp [hAd, hBd] at hdeg
  have hcopAE : IsCoprime A E := by
    rcases hcop.pow_right (n := 4) with ⟨u, v, huv⟩
    refine ⟨u - v * A ^ 3, v * E, ?_⟩
    calc (u - v * A ^ 3) * A + v * E * E = u * A + v * (E ^ 2 - A ^ 4) := by ring
      _ = u * A + v * B ^ 4 := by rw [← heq]; ring
      _ = 1 := huv
  have hcopBE : IsCoprime B E := by
    rcases hcop.symm.pow_right (n := 4) with ⟨u, v, huv⟩
    refine ⟨u - v * B ^ 3, v * E, ?_⟩
    calc (u - v * B ^ 3) * B + v * E * E = u * B + v * (E ^ 2 - B ^ 4) := by ring
      _ = u * B + v * A ^ 4 := by rw [← heq]; ring
      _ = 1 := huv
  have hEdeg_le : E.natDegree ≤ 2 * max A.natDegree B.natDegree := by
    have h1 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
    have h2 : (A ^ 4 + B ^ 4).natDegree ≤ max (A ^ 4).natDegree (B ^ 4).natDegree :=
      natDegree_add_le _ _
    rw [heq, h1] at h2
    rw [natDegree_pow, natDegree_pow] at h2
    omega
  by_cases hAB : B.natDegree ≤ A.natDegree
  · have hA1 : 1 ≤ A.natDegree := by omega
    have hne2 : B * derivative E - 2 * derivative B * E ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hW2
      have h2ne : (2 : Polynomial F) ≠ 0 := by norm_num
      have hBA : B * derivative A - derivative B * A ≠ 0 := by
        intro h; apply hWne; linear_combination -h
      exact mul_ne_zero (mul_ne_zero h2ne (pow_ne_zero 3 hA0)) hBA hW2
    have hA3dvd : A ^ 3 ∣ B * derivative E - 2 * derivative B * E := by
      have : A ^ 3 ∣ E * (B * derivative E - 2 * derivative B * E) :=
        ⟨2 * (B * derivative A - derivative B * A), by rw [← hW2]; ring⟩
      exact (hcopAE.pow_left).dvd_of_dvd_mul_left this
    have hle1 : 3 * A.natDegree ≤ (B * derivative E - 2 * derivative B * E).natDegree := by
      have := natDegree_le_of_dvd hA3dvd hne2
      rwa [natDegree_pow] at this
    have hle2 : (B * derivative E - 2 * derivative B * E).natDegree ≤ B.natDegree + E.natDegree - 1 := by
      have t1 : (B * derivative E).natDegree ≤ B.natDegree + E.natDegree - 1 :=
        natDegree_derivative_mul_le B E
      have t2 : (2 * derivative B * E).natDegree ≤ B.natDegree + E.natDegree - 1 := by
        calc (2 * derivative B * E).natDegree
            = ((2 : Polynomial F) * (E * derivative B)).natDegree := by ring_nf
          _ ≤ (2 : Polynomial F).natDegree + (E * derivative B).natDegree := natDegree_mul_le
          _ = (E * derivative B).natDegree := by simp
          _ ≤ E.natDegree + B.natDegree - 1 := natDegree_derivative_mul_le E B
          _ = B.natDegree + E.natDegree - 1 := by omega
      exact (natDegree_sub_le_max _ _).trans (max_le t1 t2)
    omega
  · have hB1 : 1 ≤ B.natDegree := by omega
    have hne1 : A * derivative E - 2 * derivative A * E ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hW1
      have h2ne : (2 : Polynomial F) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero h2ne (pow_ne_zero 3 hB0)) hWne hW1
    have hB3dvd : B ^ 3 ∣ A * derivative E - 2 * derivative A * E := by
      have : B ^ 3 ∣ E * (A * derivative E - 2 * derivative A * E) :=
        ⟨2 * (A * derivative B - derivative A * B), by rw [← hW1]; ring⟩
      exact (hcopBE.pow_left).dvd_of_dvd_mul_left this
    have hle1 : 3 * B.natDegree ≤ (A * derivative E - 2 * derivative A * E).natDegree := by
      have := natDegree_le_of_dvd hB3dvd hne1
      rwa [natDegree_pow] at this
    have hle2 : (A * derivative E - 2 * derivative A * E).natDegree ≤ A.natDegree + E.natDegree - 1 := by
      have t1 : (A * derivative E).natDegree ≤ A.natDegree + E.natDegree - 1 :=
        natDegree_derivative_mul_le A E
      have t2 : (2 * derivative A * E).natDegree ≤ A.natDegree + E.natDegree - 1 := by
        calc (2 * derivative A * E).natDegree
            = ((2 : Polynomial F) * (E * derivative A)).natDegree := by ring_nf
          _ ≤ (2 : Polynomial F).natDegree + (E * derivative A).natDegree := natDegree_mul_le
          _ = (E * derivative A).natDegree := by simp
          _ ≤ E.natDegree + A.natDegree - 1 := natDegree_derivative_mul_le E A
          _ = A.natDegree + E.natDegree - 1 := by omega
      exact (natDegree_sub_le_max _ _).trans (max_le t1 t2)
    omega

-- Section 2: No nonconstant solution to Y^2 = X^4 + 1 in RatFunc F and MvPolynomial fraction fields

lemma dvd_of_sq_dvd_sq {F : Type*} [Field F] {a b : Polynomial F} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  classical
  by_cases ha : a = 0
  · subst ha; simp at h; simp [h]
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := by intro h0; exact ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  let a1 := a / g
  let b1 := b / g
  have ha1 : a = a1 * g := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left a b)).symm
  have hb1 : b = b1 * g := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right a b)).symm
  have hcop : IsCoprime a1 b1 := by
    have := EuclideanDomain.gcd_eq_gcd_ab a b
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA a b * a1 + EuclideanDomain.gcdB a b * b1) = g * 1 := by
      calc g * (EuclideanDomain.gcdA a b * a1 + EuclideanDomain.gcdB a b * b1)
          = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [ha1, hb1]; ring
        _ = g * 1 := by rw [← this, mul_one]
    exact mul_left_cancel₀ hg hmul
  rcases h with ⟨k, hk⟩
  have h1 : a1 ^ 2 ∣ b1 ^ 2 := by
    refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hg) ?_⟩
    calc g ^ 2 * b1 ^ 2 = (b1 * g) ^ 2 := by ring
      _ = b ^ 2 := by rw [← hb1]
      _ = a ^ 2 * k := hk
      _ = (a1 * g) ^ 2 * k := by rw [ha1]
      _ = g ^ 2 * (a1 ^ 2 * k) := by ring
  rcases hcop.pow (m := 2) (n := 2) with ⟨u, v, huv⟩
  rcases h1 with ⟨c, hc⟩
  have hu : IsUnit (a1 ^ 2) := isUnit_of_dvd_one ⟨u + v * c, by
    calc (1 : Polynomial F) = u * a1 ^ 2 + v * b1 ^ 2 := huv.symm
      _ = u * a1 ^ 2 + v * (a1 ^ 2 * c) := by rw [hc]
      _ = a1 ^ 2 * (u + v * c) := by ring⟩
  have hua1 : IsUnit a1 := (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp hu
  rcases hua1.exists_right_inv with ⟨a1', ha1'⟩
  refine ⟨a1' * b1, ?_⟩
  calc b = b1 * g := hb1
    _ = 1 * b1 * g := by ring
    _ = (a1 * a1') * b1 * g := by rw [ha1']
    _ = (a1 * g) * (a1' * b1) := by ring
    _ = a * (a1' * b1) := by rw [← ha1]

lemma ratfunc_no_nonconst_elliptic {F : Type*} [Field F] [CharZero F]
    (X Y : RatFunc F) (heq : Y ^ 2 = X ^ 4 + 1) :
    ∃ x y : F, algebraMap F (RatFunc F) x = X ∧ algebraMap F (RatFunc F) y = Y ∧ y ^ 2 = x ^ 4 + 1 := by
  classical
  obtain ⟨A, B, hB0, hX⟩ : ∃ A B : Polynomial F, B ≠ 0 ∧
      X = algebraMap (Polynomial F) (RatFunc F) A / algebraMap (Polynomial F) (RatFunc F) B := by
    rcases IsFractionRing.div_surjective (A := Polynomial F) X with ⟨A, B, hB, hX⟩
    exact ⟨A, B, mem_nonZeroDivisors_iff_ne_zero.mp hB, hX.symm⟩
  obtain ⟨C, D, hD0, hY⟩ : ∃ C D : Polynomial F, D ≠ 0 ∧
      Y = algebraMap (Polynomial F) (RatFunc F) C / algebraMap (Polynomial F) (RatFunc F) D := by
    rcases IsFractionRing.div_surjective (A := Polynomial F) Y with ⟨C, D, hD, hY⟩
    exact ⟨C, D, mem_nonZeroDivisors_iff_ne_zero.mp hD, hY.symm⟩
  let g1 := EuclideanDomain.gcd A B
  have hg1 : g1 ≠ 0 := by intro h; exact hB0 (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  let A' := A / g1
  let B' := B / g1
  have hA' : A = A' * g1 := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg1 (EuclideanDomain.gcd_dvd_left A B)).symm
  have hB' : B = B' * g1 := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg1 (EuclideanDomain.gcd_dvd_right A B)).symm
  have hB'0 : B' ≠ 0 := by intro h; apply hB0; rw [hB', h, zero_mul]
  have hcopAB : IsCoprime A' B' := by
    have := EuclideanDomain.gcd_eq_gcd_ab A B
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hmul : g1 * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B') = g1 * 1 := by
      calc g1 * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
          = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [hA', hB']; ring
        _ = g1 * 1 := by rw [← this, mul_one]
    exact mul_left_cancel₀ hg1 hmul
  let g2 := EuclideanDomain.gcd C D
  have hg2 : g2 ≠ 0 := by intro h; exact hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  let C' := C / g2
  let D' := D / g2
  have hC' : C = C' * g2 := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg2 (EuclideanDomain.gcd_dvd_left C D)).symm
  have hD' : D = D' * g2 := by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hg2 (EuclideanDomain.gcd_dvd_right C D)).symm
  have hD'0 : D' ≠ 0 := by intro h; apply hD0; rw [hD', h, zero_mul]
  have hcopCD : IsCoprime C' D' := by
    have := EuclideanDomain.gcd_eq_gcd_ab C D
    refine ⟨EuclideanDomain.gcdA C D, EuclideanDomain.gcdB C D, ?_⟩
    have hmul : g2 * (EuclideanDomain.gcdA C D * C' + EuclideanDomain.gcdB C D * D') = g2 * 1 := by
      calc g2 * (EuclideanDomain.gcdA C D * C' + EuclideanDomain.gcdB C D * D')
          = C * EuclideanDomain.gcdA C D + D * EuclideanDomain.gcdB C D := by rw [hC', hD']; ring
        _ = g2 * 1 := by rw [← this, mul_one]
    exact mul_left_cancel₀ hg2 hmul
  have hX' : X = algebraMap (Polynomial F) (RatFunc F) A' / algebraMap (Polynomial F) (RatFunc F) B' := by
    rw [hX, hA', hB', map_mul, map_mul]
    have hg1' : algebraMap (Polynomial F) (RatFunc F) g1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hg1
    exact mul_div_mul_right _ _ hg1'
  have hY' : Y = algebraMap (Polynomial F) (RatFunc F) C' / algebraMap (Polynomial F) (RatFunc F) D' := by
    rw [hY, hC', hD', map_mul, map_mul]
    have hg2' : algebraMap (Polynomial F) (RatFunc F) g2 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hg2
    exact mul_div_mul_right _ _ hg2'
  have hpoly : C' ^ 2 * B' ^ 4 = D' ^ 2 * (A' ^ 4 + B' ^ 4) := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    have hB'ne : algebraMap (Polynomial F) (RatFunc F) B' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hB'0
    have hD'ne : algebraMap (Polynomial F) (RatFunc F) D' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hD'0
    rw [hX', hY'] at heq
    have h1 := heq
    field_simp [hB'ne, hD'ne] at h1
    simpa [map_mul, map_add, map_pow] using h1
  have hcop4 : IsCoprime (A' ^ 4 + B' ^ 4) (B' ^ 4) := by
    rcases hcopAB.pow (m := 4) (n := 4) with ⟨u, v, huv⟩
    refine ⟨u, v - u, ?_⟩
    calc u * (A' ^ 4 + B' ^ 4) + (v - u) * B' ^ 4 = u * A' ^ 4 + v * B' ^ 4 := by ring
      _ = 1 := huv
  have hD2_dvd : D' ^ 2 ∣ B' ^ 4 :=
    (hcopCD.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left ⟨A' ^ 4 + B' ^ 4, hpoly⟩
  have hB4_dvd : B' ^ 4 ∣ D' ^ 2 :=
    (hcop4.symm).dvd_of_dvd_mul_right ⟨C' ^ 2, by linear_combination -hpoly⟩
  have hD_dvd_B2 : D' ∣ B' ^ 2 := dvd_of_sq_dvd_sq (by simpa [← pow_mul] using hD2_dvd)
  have hB2_dvd_D : B' ^ 2 ∣ D' := dvd_of_sq_dvd_sq (by simpa [← pow_mul] using hB4_dvd)
  rcases hB2_dvd_D with ⟨u, hu⟩
  have hu_unit : IsUnit u := by
    rcases hD_dvd_B2 with ⟨v, hv⟩
    have hmul : B' ^ 2 * (u * v) = B' ^ 2 * 1 := by
      calc B' ^ 2 * (u * v) = (B' ^ 2 * u) * v := by ring
        _ = D' * v := by rw [← hu]
        _ = B' ^ 2 * 1 := by rw [← hv, mul_one]
    have huv : u * v = 1 := mul_left_cancel₀ (pow_ne_zero 2 hB'0) hmul
    exact isUnit_of_dvd_one ⟨v, huv.symm⟩
  obtain ⟨c, hc0, rfl⟩ : ∃ c : F, c ≠ 0 ∧ u = Polynomial.C c := by
    have hd := natDegree_eq_zero_of_isUnit hu_unit
    refine ⟨u.coeff 0, ?_, eq_C_of_natDegree_eq_zero hd⟩
    intro h0
    have hu0 : u = 0 := by rw [eq_C_of_natDegree_eq_zero hd, h0, map_zero]
    exact hu_unit.ne_zero hu0
  have hE : (Polynomial.C c⁻¹ * C') ^ 2 = A' ^ 4 + B' ^ 4 := by
    have h1 : B' ^ 4 * C' ^ 2 = B' ^ 4 * (Polynomial.C c ^ 2 * (A' ^ 4 + B' ^ 4)) := by
      calc B' ^ 4 * C' ^ 2 = C' ^ 2 * B' ^ 4 := by ring
        _ = D' ^ 2 * (A' ^ 4 + B' ^ 4) := hpoly
        _ = (B' ^ 2 * Polynomial.C c) ^ 2 * (A' ^ 4 + B' ^ 4) := by rw [hu]
        _ = B' ^ 4 * (Polynomial.C c ^ 2 * (A' ^ 4 + B' ^ 4)) := by ring
    have h2 : C' ^ 2 = Polynomial.C c ^ 2 * (A' ^ 4 + B' ^ 4) :=
      mul_left_cancel₀ (pow_ne_zero 4 hB'0) h1
    calc (Polynomial.C c⁻¹ * C') ^ 2 = Polynomial.C c⁻¹ ^ 2 * C' ^ 2 := by ring
      _ = Polynomial.C c⁻¹ ^ 2 * (Polynomial.C c ^ 2 * (A' ^ 4 + B' ^ 4)) := by rw [h2]
      _ = (Polynomial.C c⁻¹ * Polynomial.C c) ^ 2 * (A' ^ 4 + B' ^ 4) := by ring
      _ = A' ^ 4 + B' ^ 4 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one, one_pow, one_mul]
  have hmax0 : max A'.natDegree B'.natDegree = 0 := by
    by_contra hne
    exact no_fermat4_poly A' B' (Polynomial.C c⁻¹ * C') hcopAB (by omega) hE.symm
  have hAd0 : A'.natDegree = 0 := by omega
  have hBd0 : B'.natDegree = 0 := by omega
  have hCd0 : C'.natDegree = 0 := by
    have h1 : ((Polynomial.C c⁻¹ * C') ^ 2).natDegree = 2 * (Polynomial.C c⁻¹ * C').natDegree :=
      natDegree_pow _ 2
    have h2 : (A' ^ 4 + B' ^ 4).natDegree ≤ max (A' ^ 4).natDegree (B' ^ 4).natDegree :=
      natDegree_add_le _ _
    rw [← hE, h1, natDegree_pow, natDegree_pow, hAd0, hBd0] at h2
    have h3 : (Polynomial.C c⁻¹ * C').natDegree = 0 := by omega
    rwa [natDegree_C_mul (inv_ne_zero hc0)] at h3
  have hDd0 : D'.natDegree = 0 := by
    rw [hu, natDegree_mul_C hc0, natDegree_pow, hBd0, mul_zero]
  set x : F := A'.coeff 0 / B'.coeff 0
  set y : F := C'.coeff 0 / D'.coeff 0
  have hAeq : A' = Polynomial.C (A'.coeff 0) := eq_C_of_natDegree_eq_zero hAd0
  have hBeq : B' = Polynomial.C (B'.coeff 0) := eq_C_of_natDegree_eq_zero hBd0
  have hCeq : C' = Polynomial.C (C'.coeff 0) := eq_C_of_natDegree_eq_zero hCd0
  have hDeq : D' = Polynomial.C (D'.coeff 0) := eq_C_of_natDegree_eq_zero hDd0
  have hXeq : algebraMap F (RatFunc F) x = X := by
    rw [hX', hAeq, hBeq]
    simp only [x, map_div₀]
    rfl
  have hYeq : algebraMap F (RatFunc F) y = Y := by
    rw [hY', hCeq, hDeq]
    simp only [y, map_div₀]
    rfl
  refine ⟨x, y, hXeq, hYeq, ?_⟩
  apply (algebraMap F (RatFunc F)).injective
  rw [map_pow, map_add, map_pow, map_one, hXeq, hYeq, heq]

lemma no_elliptic_mv : ∀ (n : ℕ) (X Y : FractionRing (MvPolynomial (Fin n) ℂ)),
    Y ^ 2 = X ^ 4 + 1 → ∃ c : ℂ, algebraMap ℂ (FractionRing (MvPolynomial (Fin n) ℂ)) c = X := by
  intro n
  induction n with
  | zero =>
    intro X _ _
    let e : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    let φ : FractionRing (MvPolynomial (Fin 0) ℂ) →ₐ[ℂ] ℂ :=
      IsFractionRing.liftAlgHom (g := e.toAlgHom) e.injective
    refine ⟨φ X, ?_⟩
    apply φ.injective
    change φ (algebraMap ℂ _ (φ X)) = φ X
    rw [AlgHom.commutes]
    rfl
  | succ n ih =>
    intro X Y heq
    let e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
      MvPolynomial.finSuccEquiv ℂ n
    let emb2 : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] RatFunc (FractionRing (MvPolynomial (Fin n) ℂ)) :=
      (IsScalarTower.toAlgHom ℂ (Polynomial (FractionRing (MvPolynomial (Fin n) ℂ)))
        (RatFunc (FractionRing (MvPolynomial (Fin n) ℂ)))).comp
        ((Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ)
          (FractionRing (MvPolynomial (Fin n) ℂ)))).comp e.toAlgHom)
    have hemb2_inj : Function.Injective emb2 := by
      have h1 : Function.Injective e := e.injective
      have h2 : Function.Injective (Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ)
          (FractionRing (MvPolynomial (Fin n) ℂ)))) :=
        Polynomial.map_injective _ (IsFractionRing.injective _ _)
      have h3 : Function.Injective (algebraMap (Polynomial (FractionRing (MvPolynomial (Fin n) ℂ)))
          (RatFunc (FractionRing (MvPolynomial (Fin n) ℂ)))) :=
        IsFractionRing.injective _ _
      exact h3.comp (h2.comp h1)
    let φ : FractionRing (MvPolynomial (Fin (n + 1)) ℂ) →ₐ[ℂ]
        RatFunc (FractionRing (MvPolynomial (Fin n) ℂ)) :=
      IsFractionRing.liftAlgHom (g := emb2) hemb2_inj
    have heq' : (φ Y) ^ 2 = (φ X) ^ 4 + 1 := by
      rw [← map_pow, heq, map_add, map_pow, map_one]
    obtain ⟨x, y, hx, _, hxy⟩ := ratfunc_no_nonconst_elliptic (φ X) (φ Y) heq'
    obtain ⟨c, rfl⟩ := ih x y hxy
    refine ⟨c, ?_⟩
    apply φ.injective
    change φ (algebraMap ℂ _ c) = φ X
    rw [← hx, AlgHom.commutes]
    rfl

-- Section 3: Base fields K, L and Galois group

abbrev K := FractionRing (MvPolynomial (Fin 3) ℂ)

abbrev Poly3 := MvPolynomial (Fin 3) ℂ

lemma liftAlgHom_apply_algebraMap {R A B K' : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Field K'] [Field B] [Algebra R A] [Algebra R K'] [Algebra A K'] [IsScalarTower R A K']
    [IsFractionRing A K'] [Algebra R B] (g : A →ₐ[R] B) (hg : Function.Injective g) (a : A) :
    IsFractionRing.liftAlgHom (K := K') hg (algebraMap A K' a) = g a := by
  exact IsFractionRing.lift_algebraMap hg a

structure L where
  val : K

lemma L.ext {x y : L} (h : x.val = y.val) : x = y := by cases x; cases y; congr

noncomputable def L.equivK : L ≃ K where
  toFun := L.val
  invFun := L.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Field L := L.equivK.field

@[simp] lemma L.val_zero : (0 : L).val = 0 := rfl
@[simp] lemma L.val_one : (1 : L).val = 1 := rfl
@[simp] lemma L.val_add (x y : L) : (x + y).val = x.val + y.val := rfl
@[simp] lemma L.val_mul (x y : L) : (x * y).val = x.val * y.val := rfl
@[simp] lemma L.val_neg (x : L) : (-x).val = -x.val := rfl
@[simp] lemma L.val_sub (x y : L) : (x - y).val = x.val - y.val := rfl
@[simp] lemma L.val_inv (x : L) : (x⁻¹).val = x.val⁻¹ := rfl
@[simp] lemma L.val_div (x y : L) : (x / y).val = x.val / y.val := rfl
@[simp] lemma L.val_pow (x : L) (n : ℕ) : (x ^ n).val = x.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

instance : CharZero L :=
  ⟨fun m n h => by
    have hcast : ∀ k : ℕ, (k : L).val = (k : K) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, L.val_add, L.val_one, ih]
    exact Nat.cast_injective (by rw [← hcast m, ← hcast n, h])⟩

noncomputable def L.ringEquivK : L ≃+* K where
  toEquiv := L.equivK
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable instance : Algebra ℂ L :=
  (L.ringEquivK.symm.toRingHom.comp (algebraMap ℂ K)).toAlgebra

@[simp] lemma L.val_algebraMap_C (c : ℂ) : (algebraMap ℂ L c).val = algebraMap ℂ K c := rfl

noncomputable def double02 : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm ![2 * d 0, d 1, 2 * d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp <;> ring

lemma double02_apply_0 (d : Fin 3 →₀ ℕ) : double02 d 0 = 2 * d 0 := by simp [double02]
lemma double02_apply_1 (d : Fin 3 →₀ ℕ) : double02 d 1 = d 1 := by simp [double02]
lemma double02_apply_2 (d : Fin 3 →₀ ℕ) : double02 d 2 = 2 * d 2 := by simp [double02]

lemma double02_injective : Function.Injective double02 := by
  intro d e h
  ext i
  match i with
  | 0 =>
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [double02_apply_0, double02_apply_0] at h0; omega
  | 1 =>
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    rw [double02_apply_1, double02_apply_1] at h1; exact h1
  | 2 =>
    have h2 := congrFun (congrArg DFunLike.coe h) 2
    rw [double02_apply_2, double02_apply_2] at h2; omega

noncomputable def KtoL_poly : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1, MvPolynomial.X 2 ^ 2]

lemma KtoL_poly_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    KtoL_poly (MvPolynomial.monomial d c) = MvPolynomial.monomial (double02 d) c := by
  rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl,
    AlgHom.commutes, map_finsuppProd]
  simp_rw [map_pow]
  have h1 : d.prod (fun i k => KtoL_poly (MvPolynomial.X i) ^ k) =
      MvPolynomial.X 0 ^ (2 * d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (2 * d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Fin.prod_univ_three]
    simp [KtoL_poly, ← pow_mul]
  have h2 : (double02 d).prod (fun i k => (MvPolynomial.X i : Poly3) ^ k) =
      MvPolynomial.X 0 ^ (2 * d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (2 * d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Fin.prod_univ_three]
    simp [double02_apply_0, double02_apply_1, double02_apply_2]
  rw [MvPolynomial.monomial_eq, h1, h2]
  rfl

lemma KtoL_poly_coeff (p : Poly3) (d : Fin 3 →₀ ℕ) :
    (KtoL_poly p).coeff (double02 d) = p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [KtoL_poly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · have h' : double02 e ≠ double02 d := fun heq => h (double02_injective heq)
      simp [h, h']
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]

lemma KtoL_poly_injective : Function.Injective KtoL_poly := by
  intro p q h
  ext d
  rw [← KtoL_poly_coeff p d, ← KtoL_poly_coeff q d, h]

noncomputable def KtoL_poly_to_L : Poly3 →ₐ[ℂ] L where
  toRingHom := L.ringEquivK.symm.toRingHom.comp ((algebraMap Poly3 K).comp KtoL_poly.toRingHom)
  commutes' c := by
    apply L.ext
    change (algebraMap Poly3 K) (KtoL_poly (MvPolynomial.C c)) = algebraMap ℂ K c
    rw [show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl, AlgHom.commutes]
    rfl

lemma KtoL_poly_to_L_injective : Function.Injective KtoL_poly_to_L :=
  L.ringEquivK.symm.injective.comp ((IsFractionRing.injective Poly3 K).comp KtoL_poly_injective)

noncomputable def KtoL_hom : K →ₐ[ℂ] L :=
  IsFractionRing.liftAlgHom (K := K) (g := KtoL_poly_to_L) KtoL_poly_to_L_injective

lemma KtoL_hom_algebraMap (p : Poly3) :
    (KtoL_hom (algebraMap Poly3 K p)).val = algebraMap Poly3 K (KtoL_poly p) := by
  have h := liftAlgHom_apply_algebraMap (K' := K) KtoL_poly_to_L KtoL_poly_to_L_injective p
  exact congrArg L.val h

noncomputable instance : Algebra K L := KtoL_hom.toRingHom.toAlgebra

instance : IsScalarTower ℂ K L :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ L c = KtoL_hom (algebraMap ℂ K c)
    rw [AlgHom.commutes]

-- Galois automorphisms on Poly3 and L
noncomputable def sig_poly : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

noncomputable def tau_poly : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2]

lemma sig_poly_invol : sig_poly.comp sig_poly = AlgHom.id ℂ Poly3 := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [sig_poly]

lemma tau_poly_invol : tau_poly.comp tau_poly = AlgHom.id ℂ Poly3 := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [tau_poly]

lemma sig_tau_poly_comm : sig_poly.comp tau_poly = tau_poly.comp sig_poly := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [sig_poly, tau_poly]

lemma sig_poly_comp_KtoL : sig_poly.comp KtoL_poly = KtoL_poly := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [sig_poly, KtoL_poly]

lemma tau_poly_comp_KtoL : tau_poly.comp KtoL_poly = KtoL_poly := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [tau_poly, KtoL_poly]

lemma sig_poly_sig (p : Poly3) : sig_poly (sig_poly p) = p := AlgHom.congr_fun sig_poly_invol p
lemma tau_poly_tau (p : Poly3) : tau_poly (tau_poly p) = p := AlgHom.congr_fun tau_poly_invol p
lemma sig_poly_tau (p : Poly3) : sig_poly (tau_poly p) = tau_poly (sig_poly p) :=
  AlgHom.congr_fun sig_tau_poly_comm p
lemma sig_poly_KtoL (p : Poly3) : sig_poly (KtoL_poly p) = KtoL_poly p :=
  AlgHom.congr_fun sig_poly_comp_KtoL p
lemma tau_poly_KtoL (p : Poly3) : tau_poly (KtoL_poly p) = KtoL_poly p :=
  AlgHom.congr_fun tau_poly_comp_KtoL p

lemma sig_poly_injective : Function.Injective sig_poly := by
  intro p q h
  have := congrArg sig_poly h
  rwa [sig_poly_sig, sig_poly_sig] at this

lemma tau_poly_injective : Function.Injective tau_poly := by
  intro p q h
  have := congrArg tau_poly h
  rwa [tau_poly_tau, tau_poly_tau] at this

noncomputable def sig_poly_K : Poly3 →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ Poly3 K).comp sig_poly

noncomputable def tau_poly_K : Poly3 →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ Poly3 K).comp tau_poly

lemma sig_poly_K_inj : Function.Injective sig_poly_K :=
  (IsFractionRing.injective Poly3 K).comp sig_poly_injective

lemma tau_poly_K_inj : Function.Injective tau_poly_K :=
  (IsFractionRing.injective Poly3 K).comp tau_poly_injective

noncomputable def sigK_hom : K →ₐ[ℂ] K :=
  IsFractionRing.liftAlgHom (K := K) (g := sig_poly_K) sig_poly_K_inj

noncomputable def tauK_hom : K →ₐ[ℂ] K :=
  IsFractionRing.liftAlgHom (K := K) (g := tau_poly_K) tau_poly_K_inj

lemma sigK_algebraMap (p : Poly3) : sigK_hom (algebraMap Poly3 K p) = algebraMap Poly3 K (sig_poly p) :=
  liftAlgHom_apply_algebraMap (K' := K) sig_poly_K sig_poly_K_inj p

lemma tauK_algebraMap (p : Poly3) : tauK_hom (algebraMap Poly3 K p) = algebraMap Poly3 K (tau_poly p) :=
  liftAlgHom_apply_algebraMap (K' := K) tau_poly_K tau_poly_K_inj p

lemma sigK_invol (x : K) : sigK_hom (sigK_hom x) = x := by
  rcases IsFractionRing.div_surjective (A := Poly3) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, map_div₀, sigK_algebraMap, sigK_algebraMap, sigK_algebraMap, sigK_algebraMap,
    sig_poly_sig, sig_poly_sig]

lemma tauK_invol (x : K) : tauK_hom (tauK_hom x) = x := by
  rcases IsFractionRing.div_surjective (A := Poly3) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, map_div₀, tauK_algebraMap, tauK_algebraMap, tauK_algebraMap, tauK_algebraMap,
    tau_poly_tau, tau_poly_tau]

lemma sigK_tauK_comm (x : K) : sigK_hom (tauK_hom x) = tauK_hom (sigK_hom x) := by
  rcases IsFractionRing.div_surjective (A := Poly3) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, map_div₀, map_div₀, map_div₀,
    tauK_algebraMap, tauK_algebraMap, sigK_algebraMap, sigK_algebraMap,
    sigK_algebraMap, sigK_algebraMap, tauK_algebraMap, tauK_algebraMap,
    sig_poly_tau, sig_poly_tau]

lemma sigK_KtoL (k : K) : sigK_hom (KtoL_hom k).val = (KtoL_hom k).val := by
  rcases IsFractionRing.div_surjective (A := Poly3) k with ⟨p, q, _, rfl⟩
  rw [map_div₀, L.val_div, KtoL_hom_algebraMap, KtoL_hom_algebraMap,
    map_div₀, sigK_algebraMap, sigK_algebraMap, sig_poly_KtoL, sig_poly_KtoL]

lemma tauK_KtoL (k : K) : tauK_hom (KtoL_hom k).val = (KtoL_hom k).val := by
  rcases IsFractionRing.div_surjective (A := Poly3) k with ⟨p, q, _, rfl⟩
  rw [map_div₀, L.val_div, KtoL_hom_algebraMap, KtoL_hom_algebraMap,
    map_div₀, tauK_algebraMap, tauK_algebraMap, tau_poly_KtoL, tau_poly_KtoL]

noncomputable def sigL : L ≃ₐ[K] L where
  toFun x := ⟨sigK_hom x.val⟩
  invFun x := ⟨sigK_hom x.val⟩
  left_inv x := L.ext (sigK_invol x.val)
  right_inv x := L.ext (sigK_invol x.val)
  map_mul' x y := L.ext (map_mul sigK_hom x.val y.val)
  map_add' x y := L.ext (map_add sigK_hom x.val y.val)
  commutes' k := L.ext (sigK_KtoL k)

noncomputable def tauL : L ≃ₐ[K] L where
  toFun x := ⟨tauK_hom x.val⟩
  invFun x := ⟨tauK_hom x.val⟩
  left_inv x := L.ext (tauK_invol x.val)
  right_inv x := L.ext (tauK_invol x.val)
  map_mul' x y := L.ext (map_mul tauK_hom x.val y.val)
  map_add' x y := L.ext (map_add tauK_hom x.val y.val)
  commutes' k := L.ext (tauK_KtoL k)

noncomputable def stL : L ≃ₐ[K] L := sigL.trans tauL

lemma sigL_sigL (x : L) : sigL (sigL x) = x := L.ext (sigK_invol x.val)
lemma tauL_tauL (x : L) : tauL (tauL x) = x := L.ext (tauK_invol x.val)
lemma sigL_tauL (x : L) : sigL (tauL x) = stL x := L.ext (sigK_tauK_comm x.val)
lemma tauL_sigL (x : L) : tauL (sigL x) = stL x := rfl
lemma stL_stL (x : L) : stL (stL x) = x := by
  change tauL (sigL (tauL (sigL x))) = x
  rw [sigL_tauL]; change tauL (tauL (sigL (sigL x))) = x
  rw [sigL_sigL, tauL_tauL]
lemma sigL_stL (x : L) : sigL (stL x) = tauL x := by
  change sigL (tauL (sigL x)) = tauL x
  rw [sigL_tauL]; change tauL (sigL (sigL x)) = tauL x; rw [sigL_sigL]
lemma tauL_stL (x : L) : tauL (stL x) = sigL x := by
  change tauL (tauL (sigL x)) = sigL x; rw [tauL_tauL]
lemma stL_sigL (x : L) : stL (sigL x) = tauL x := by
  change tauL (sigL (sigL x)) = tauL x; rw [sigL_sigL]
lemma stL_tauL (x : L) : stL (tauL x) = sigL x := by
  change tauL (sigL (tauL x)) = sigL x
  rw [sigL_tauL]; change tauL (tauL (sigL x)) = sigL x; rw [tauL_tauL]

noncomputable def tL : L := ⟨algebraMap Poly3 K (MvPolynomial.X 0)⟩
noncomputable def vL : L := ⟨algebraMap Poly3 K (MvPolynomial.X 1)⟩
noncomputable def sL : L := ⟨algebraMap Poly3 K (MvPolynomial.X 2)⟩

lemma sigL_tL : sigL tL = -tL := by
  apply L.ext; change sigK_hom (algebraMap Poly3 K (MvPolynomial.X 0)) = -algebraMap Poly3 K (MvPolynomial.X 0)
  rw [sigK_algebraMap]; simp [sig_poly]
lemma sigL_vL : sigL vL = vL := by
  apply L.ext; change sigK_hom (algebraMap Poly3 K (MvPolynomial.X 1)) = algebraMap Poly3 K (MvPolynomial.X 1)
  rw [sigK_algebraMap]; simp [sig_poly]
lemma sigL_sL : sigL sL = sL := by
  apply L.ext; change sigK_hom (algebraMap Poly3 K (MvPolynomial.X 2)) = algebraMap Poly3 K (MvPolynomial.X 2)
  rw [sigK_algebraMap]; simp [sig_poly]
lemma tauL_tL : tauL tL = tL := by
  apply L.ext; change tauK_hom (algebraMap Poly3 K (MvPolynomial.X 0)) = algebraMap Poly3 K (MvPolynomial.X 0)
  rw [tauK_algebraMap]; simp [tau_poly]
lemma tauL_vL : tauL vL = vL := by
  apply L.ext; change tauK_hom (algebraMap Poly3 K (MvPolynomial.X 1)) = algebraMap Poly3 K (MvPolynomial.X 1)
  rw [tauK_algebraMap]; simp [tau_poly]
lemma tauL_sL : tauL sL = -sL := by
  apply L.ext; change tauK_hom (algebraMap Poly3 K (MvPolynomial.X 2)) = -algebraMap Poly3 K (MvPolynomial.X 2)
  rw [tauK_algebraMap]; simp [tau_poly]
lemma stL_tL : stL tL = -tL := by change tauL (sigL tL) = -tL; rw [sigL_tL, map_neg, tauL_tL]
lemma stL_vL : stL vL = vL := by change tauL (sigL vL) = vL; rw [sigL_vL, tauL_vL]
lemma stL_sL : stL sL = -sL := by change tauL (sigL sL) = -sL; rw [sigL_sL, tauL_sL]

lemma tL_ne_zero : tL ≠ 0 := by
  intro h; have h1 : algebraMap Poly3 K (MvPolynomial.X 0) = algebraMap Poly3 K 0 := by
    rw [map_zero]; exact congrArg L.val h
  exact MvPolynomial.X_ne_zero 0 (IsFractionRing.injective Poly3 K h1)

lemma vL_ne_zero : vL ≠ 0 := by
  intro h; have h1 : algebraMap Poly3 K (MvPolynomial.X 1) = algebraMap Poly3 K 0 := by
    rw [map_zero]; exact congrArg L.val h
  exact MvPolynomial.X_ne_zero 1 (IsFractionRing.injective Poly3 K h1)

lemma sL_ne_zero : sL ≠ 0 := by
  intro h; have h1 : algebraMap Poly3 K (MvPolynomial.X 2) = algebraMap Poly3 K 0 := by
    rw [map_zero]; exact congrArg L.val h
  exact MvPolynomial.X_ne_zero 2 (IsFractionRing.injective Poly3 K h1)

lemma sig_poly_coeff (p : Poly3) (d : Fin 3 →₀ ℕ) :
    (sig_poly p).coeff d = (-1 : ℂ) ^ (d 0) * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : sig_poly (MvPolynomial.monomial e c) = MvPolynomial.monomial e ((-1 : ℂ) ^ (e 0) * c) := by
      rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl,
        AlgHom.commutes, map_finsuppProd, MvPolynomial.monomial_eq, map_mul]
      simp_rw [map_pow]
      have hprod : e.prod (fun i k => sig_poly (MvPolynomial.X i) ^ k) =
          MvPolynomial.C ((-1 : ℂ) ^ (e 0)) * e.prod (fun i k => (MvPolynomial.X i : Poly3) ^ k) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [sig_poly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [neg_pow, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]; ring
      rw [hprod]; change MvPolynomial.C c * _ = _; rw [MvPolynomial.C_pow]; ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]; ring

lemma tau_poly_coeff (p : Poly3) (d : Fin 3 →₀ ℕ) :
    (tau_poly p).coeff d = (-1 : ℂ) ^ (d 2) * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : tau_poly (MvPolynomial.monomial e c) = MvPolynomial.monomial e ((-1 : ℂ) ^ (e 2) * c) := by
      rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl,
        AlgHom.commutes, map_finsuppProd, MvPolynomial.monomial_eq, map_mul]
      simp_rw [map_pow]
      have hprod : e.prod (fun i k => tau_poly (MvPolynomial.X i) ^ k) =
          MvPolynomial.C ((-1 : ℂ) ^ (e 2)) * e.prod (fun i k => (MvPolynomial.X i : Poly3) ^ k) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [tau_poly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [neg_pow, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]; ring
      rw [hprod]; change MvPolynomial.C c * _ = _; rw [MvPolynomial.C_pow]; ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]; ring

lemma even_of_neg_one_pow_mul {c : ℂ} {n : ℕ} (hc : c ≠ 0) (h : (-1 : ℂ) ^ n * c = c) : n % 2 = 0 := by
  have h1 : (-1 : ℂ) ^ n = 1 := mul_right_cancel₀ hc (by simpa using h)
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · rw [hk, pow_add, pow_mul] at h1
    norm_num at h1

noncomputable def half02 (d : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d 0 / 2, d 1, d 2 / 2]

lemma double02_half02 (d : Fin 3 →₀ ℕ) (h0 : d 0 % 2 = 0) (h2 : d 2 % 2 = 0) :
    double02 (half02 d) = d := by
  ext i
  match i with
  | 0 => rw [double02_apply_0]; simp [half02]; omega
  | 1 => rw [double02_apply_1]; simp [half02]
  | 2 => rw [double02_apply_2]; simp [half02]; omega

lemma poly_mem_KtoL_of_fixed (p : Poly3) (hs : sig_poly p = p) (ht : tau_poly p = p) :
    ∃ r : Poly3, KtoL_poly r = p := by
  classical
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (half02 d) (p.coeff d), ?_⟩
  rw [map_sum]
  calc ∑ d ∈ p.support, KtoL_poly (MvPolynomial.monomial (half02 d) (p.coeff d))
      = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have h0 : d 0 % 2 = 0 := even_of_neg_one_pow_mul hne (by
          rw [← sig_poly_coeff, hs])
        have h2 : d 2 % 2 = 0 := even_of_neg_one_pow_mul hne (by
          rw [← tau_poly_coeff, ht])
        rw [KtoL_poly_monomial, double02_half02 d h0 h2]
    _ = p := (MvPolynomial.as_sum p).symm

lemma mem_K_of_fixed (y : L) (hs : sigL y = y) (ht : tauL y = y) :
    ∃ k : K, algebraMap K L k = y := by
  rcases IsFractionRing.div_surjective (A := Poly3) y.val with ⟨p, q, hq, hy⟩
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  set q' : Poly3 := sig_poly q * tau_poly q * sig_poly (tau_poly q)
  have hq'0 : q' ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact fun h => hq0 (sig_poly_injective (by simpa using h))
    · exact fun h => hq0 (tau_poly_injective (by simpa using h))
    · exact fun h => hq0 (tau_poly_injective (sig_poly_injective (by simpa using h)))
  set P : Poly3 := p * q'
  set Q : Poly3 := q * q'
  have hQ0 : Q ≠ 0 := mul_ne_zero hq0 hq'0
  have hQ_sig : sig_poly Q = Q := by
    change sig_poly (q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))) =
      q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))
    simp only [map_mul, sig_poly_sig]
    ring
  have hQ_tau : tau_poly Q = Q := by
    change tau_poly (q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))) =
      q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))
    simp only [map_mul, tau_poly_tau]
    rw [← sig_poly_tau, ← sig_poly_tau, tau_poly_tau]
    ring
  have hyPQ : y.val = algebraMap Poly3 K P / algebraMap Poly3 K Q := by
    rw [← hy]
    have hmulP : algebraMap Poly3 K P = algebraMap Poly3 K p * algebraMap Poly3 K q' := map_mul _ p q'
    have hmulQ : algebraMap Poly3 K Q = algebraMap Poly3 K q * algebraMap Poly3 K q' := map_mul _ q q'
    have hq'K : algebraMap Poly3 K q' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hq'0
    rw [hmulP, hmulQ, mul_div_mul_right _ _ hq'K]
  have hQK : algebraMap Poly3 K Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hQ0
  have hP_sig : sig_poly P = P := by
    apply IsFractionRing.injective Poly3 K
    have h1 : sigK_hom y.val = y.val := congrArg L.val hs
    rw [hyPQ, map_div₀, sigK_algebraMap, sigK_algebraMap, hQ_sig] at h1
    have h2 := congrArg (· * algebraMap Poly3 K Q) h1
    rwa [div_mul_cancel₀ _ hQK, div_mul_cancel₀ _ hQK] at h2
  have hP_tau : tau_poly P = P := by
    apply IsFractionRing.injective Poly3 K
    have h1 : tauK_hom y.val = y.val := congrArg L.val ht
    rw [hyPQ, map_div₀, tauK_algebraMap, tauK_algebraMap, hQ_tau] at h1
    have h2 := congrArg (· * algebraMap Poly3 K Q) h1
    rwa [div_mul_cancel₀ _ hQK, div_mul_cancel₀ _ hQK] at h2
  obtain ⟨P0, hP0⟩ := poly_mem_KtoL_of_fixed P hP_sig hP_tau
  obtain ⟨Q0, hQ0'⟩ := poly_mem_KtoL_of_fixed Q hQ_sig hQ_tau
  refine ⟨algebraMap Poly3 K P0 / algebraMap Poly3 K Q0, ?_⟩
  apply L.ext
  change (KtoL_hom (algebraMap Poly3 K P0 / algebraMap Poly3 K Q0)).val = y.val
  rw [map_div₀, L.val_div, KtoL_hom_algebraMap, KtoL_hom_algebraMap, hP0, hQ0', hyPQ]

-- Section 4: IsBiquadratic K L, Division algebra D, and HasGeneratingSquares ι

noncomputable def L_basis_hom : (Fin 4 → K) →ₗ[K] L where
  toFun f := algebraMap K L (f 0) + algebraMap K L (f 1) * tL +
    algebraMap K L (f 2) * sL + algebraMap K L (f 3) * (tL * sL)
  map_add' f g := by simp only [Pi.add_apply, map_add]; ring
  map_smul' k f := by simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring

lemma L_basis_hom_bijective : Function.Bijective L_basis_hom := by
  constructor
  · intro f g hfg
    have h0 : L_basis_hom (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    set d : Fin 4 → K := f - g
    have e0 : algebraMap K L (d 0) + algebraMap K L (d 1) * tL +
        algebraMap K L (d 2) * sL + algebraMap K L (d 3) * (tL * sL) = 0 := h0
    have e1 := congrArg sigL e0
    have e2 := congrArg tauL e0
    have e3 := congrArg stL e0
    simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, sigL_tL, sigL_sL,
      tauL_tL, tauL_sL, stL_tL, stL_sL] at e1 e2 e3
    have hd0 : algebraMap K L (d 0) = 0 := by
      have h4 : (4 : L) * algebraMap K L (d 0) = 0 := by linear_combination e0 + e1 + e2 + e3
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
    have hd1 : algebraMap K L (d 1) = 0 := by
      have h4 : (4 : L) * tL * algebraMap K L (d 1) = 0 := by linear_combination e0 - e1 + e2 - e3
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) tL_ne_zero)
    have hd2 : algebraMap K L (d 2) = 0 := by
      have h4 : (4 : L) * sL * algebraMap K L (d 2) = 0 := by linear_combination e0 + e1 - e2 - e3
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) sL_ne_zero)
    have hd3 : algebraMap K L (d 3) = 0 := by
      have h4 : (4 : L) * tL * sL * algebraMap K L (d 3) = 0 := by linear_combination e0 - e1 - e2 + e3
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) tL_ne_zero) sL_ne_zero)
    ext i
    have hi : d i = 0 := by
      match i with
      | 0 => exact (algebraMap K L).injective (by rw [map_zero]; exact hd0)
      | 1 => exact (algebraMap K L).injective (by rw [map_zero]; exact hd1)
      | 2 => exact (algebraMap K L).injective (by rw [map_zero]; exact hd2)
      | 3 => exact (algebraMap K L).injective (by rw [map_zero]; exact hd3)
    exact sub_eq_zero.mp hi
  · intro x
    set y0 : L := (x + sigL x + tauL x + stL x) / 4
    set y1 : L := (x - sigL x + tauL x - stL x) / (4 * tL)
    set y2 : L := (x + sigL x - tauL x - stL x) / (4 * sL)
    set y3 : L := (x - sigL x - tauL x + stL x) / (4 * tL * sL)
    have hy0 : ∃ k0 : K, algebraMap K L k0 = y0 := mem_K_of_fixed y0
      (by simp only [y0, map_div₀, map_add, map_ofNat, sigL_sigL, sigL_tauL, sigL_stL]; ring)
      (by simp only [y0, map_div₀, map_add, map_ofNat, tauL_sigL, tauL_tauL, tauL_stL]; ring)
    have hy1 : ∃ k1 : K, algebraMap K L k1 = y1 := mem_K_of_fixed y1
      (by simp only [y1, map_div₀, map_add, map_sub, map_mul, map_ofNat, sigL_sigL, sigL_tauL, sigL_stL, sigL_tL]; field_simp [tL_ne_zero]; ring)
      (by simp only [y1, map_div₀, map_add, map_sub, map_mul, map_ofNat, tauL_sigL, tauL_tauL, tauL_stL, tauL_tL]; ring)
    have hy2 : ∃ k2 : K, algebraMap K L k2 = y2 := mem_K_of_fixed y2
      (by simp only [y2, map_div₀, map_add, map_sub, map_mul, map_ofNat, sigL_sigL, sigL_tauL, sigL_stL, sigL_sL]; ring)
      (by simp only [y2, map_div₀, map_add, map_sub, map_mul, map_ofNat, tauL_sigL, tauL_tauL, tauL_stL, tauL_sL]; field_simp [sL_ne_zero]; ring)
    have hy3 : ∃ k3 : K, algebraMap K L k3 = y3 := mem_K_of_fixed y3
      (by simp only [y3, map_div₀, map_add, map_sub, map_mul, map_ofNat, sigL_sigL, sigL_tauL, sigL_stL, sigL_tL, sigL_sL]; field_simp [tL_ne_zero, sL_ne_zero]; ring)
      (by simp only [y3, map_div₀, map_add, map_sub, map_mul, map_ofNat, tauL_sigL, tauL_tauL, tauL_stL, tauL_tL, tauL_sL]; field_simp [tL_ne_zero, sL_ne_zero]; ring)
    rcases hy0 with ⟨k0, hk0⟩
    rcases hy1 with ⟨k1, hk1⟩
    rcases hy2 with ⟨k2, hk2⟩
    rcases hy3 with ⟨k3, hk3⟩
    refine ⟨![k0, k1, k2, k3], ?_⟩
    change algebraMap K L k0 + algebraMap K L k1 * tL + algebraMap K L k2 * sL + algebraMap K L k3 * (tL * sL) = x
    rw [hk0, hk1, hk2, hk3]
    dsimp only [y0, y1, y2, y3]
    field_simp [tL_ne_zero, sL_ne_zero]
    ring

noncomputable def L_linearEquiv : (Fin 4 → K) ≃ₗ[K] L :=
  LinearEquiv.ofBijective L_basis_hom L_basis_hom_bijective

instance : FiniteDimensional K L := Module.Finite.equiv L_linearEquiv

lemma finrank_K_L : Module.finrank K L = 4 := by
  rw [← LinearEquiv.finrank_eq L_linearEquiv, Module.finrank_fin_fun]

lemma tL_sq_mem_K : tL ^ 2 = algebraMap K L (algebraMap Poly3 K (MvPolynomial.X 0)) := by
  apply L.ext
  change (algebraMap Poly3 K (MvPolynomial.X 0)) ^ 2 = (KtoL_hom (algebraMap Poly3 K (MvPolynomial.X 0))).val
  rw [KtoL_hom_algebraMap]
  simp [KtoL_poly]

lemma sL_sq_mem_K : sL ^ 2 = algebraMap K L (algebraMap Poly3 K (MvPolynomial.X 2)) := by
  apply L.ext
  change (algebraMap Poly3 K (MvPolynomial.X 2)) ^ 2 = (KtoL_hom (algebraMap Poly3 K (MvPolynomial.X 2))).val
  rw [KtoL_hom_algebraMap]
  simp [KtoL_poly]

lemma aut_L_eq_of_ts {g1 g2 : L ≃ₐ[K] L} (ht : g1 tL = g2 tL) (hs : g1 sL = g2 sL) : g1 = g2 := by
  ext x
  obtain ⟨f, rfl⟩ := L_basis_hom_bijective.2 x
  simp only [L_basis_hom, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, AlgEquiv.commutes, ht, hs]

lemma aut_L_cases (g : L ≃ₐ[K] L) : g = 1 ∨ g = sigL ∨ g = tauL ∨ g = stL := by
  have ht2 : g tL ^ 2 = tL ^ 2 := by
    rw [← map_pow, tL_sq_mem_K, AlgEquiv.commutes]
  have hs2 : g sL ^ 2 = sL ^ 2 := by
    rw [← map_pow, sL_sq_mem_K, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht2 with ht | ht <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hs | hs
  · left; exact aut_L_eq_of_ts (by simp [ht]) (by simp [hs])
  · right; right; left; exact aut_L_eq_of_ts (by simp [ht, tauL_tL]) (by simp [hs, tauL_sL])
  · right; left; exact aut_L_eq_of_ts (by simp [ht, sigL_tL]) (by simp [hs, sigL_sL])
  · right; right; right; exact aut_L_eq_of_ts (by simp [ht, stL_tL]) (by simp [hs, stL_sL])

lemma aut_L_sq_eq_one (g : L ≃ₐ[K] L) : g * g = 1 := by
  rcases aut_L_cases g with rfl | rfl | rfl | rfl
  · simp
  · ext x; exact sigL_sigL x
  · ext x; exact tauL_tauL x
  · ext x; exact stL_stL x

lemma isGalois_K_L : IsGalois K L := by
  classical
  apply IsGalois.of_card_aut_eq_finrank
  rw [finrank_K_L]
  have heq : (L ≃ₐ[K] L) ≃ (Fin 2 × Fin 2) :=
    { toFun := fun g => (if g tL = tL then 0 else 1, if g sL = sL then 0 else 1)
      invFun := fun p => match p with
        | (0, 0) => 1
        | (1, 0) => sigL
        | (0, 1) => tauL
        | (1, 1) => stL
      left_inv := fun g => by
        have htne : -tL ≠ tL := by intro h; exact tL_ne_zero (by linear_combination -h / 2)
        have hsne : -sL ≠ sL := by intro h; exact sL_ne_zero (by linear_combination -h / 2)
        rcases aut_L_cases g with rfl | rfl | rfl | rfl <;>
          simp [sigL_tL, sigL_sL, tauL_tL, tauL_sL, stL_tL, stL_sL, htne, hsne]
      right_inv := fun ⟨a, b⟩ => by
        have htne : -tL ≠ tL := by intro h; exact tL_ne_zero (by linear_combination -h / 2)
        have hsne : -sL ≠ sL := by intro h; exact sL_ne_zero (by linear_combination -h / 2)
        match a, b with
        | 0, 0 => simp
        | 1, 0 => simp [sigL_tL, sigL_sL, htne]
        | 0, 1 => simp [tauL_tL, tauL_sL, hsne]
        | 1, 1 => simp [stL_tL, stL_sL, htne, hsne] }
  rw [Nat.card_congr heq]
  simp

-- Division algebra D over K with two biquadratic maximal subfields

noncomputable def B1 : L := vL ^ 4 + 1
noncomputable def B2 : L := vL * (vL ^ 4 + 1)

lemma sigL_B1 : sigL B1 = B1 := by simp [B1, sigL_vL]
lemma tauL_B1 : tauL B1 = B1 := by simp [B1, tauL_vL]
lemma stL_B1 : stL B1 = B1 := by simp [B1, stL_vL]
lemma sigL_B2 : sigL B2 = B2 := by simp [B2, sigL_vL]
lemma tauL_B2 : tauL B2 = B2 := by simp [B2, tauL_vL]
lemma stL_B2 : stL B2 = B2 := by simp [B2, stL_vL]

structure D where
  a : L
  b : L
  c : L
  d : L

lemma D.ext {x y : D} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; congr

instance : Zero D := ⟨⟨0, 0, 0, 0⟩⟩
instance : One D := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add D := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg D := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub D := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
noncomputable instance : Mul D := ⟨fun x y =>
  ⟨x.a * y.a + x.b * sigL y.b * B1 + x.c * tauL y.c * B2 + x.d * stL y.d * (B1 * B2),
   x.a * y.b + x.b * sigL y.a + x.c * tauL y.d * B2 + x.d * stL y.c * B2,
   x.a * y.c + x.b * sigL y.d * B1 + x.c * tauL y.a + x.d * stL y.b * B1,
   x.a * y.d + x.b * sigL y.c + x.c * tauL y.b + x.d * stL y.a⟩⟩

@[simp] lemma D.zero_a : (0 : D).a = 0 := rfl
@[simp] lemma D.zero_b : (0 : D).b = 0 := rfl
@[simp] lemma D.zero_c : (0 : D).c = 0 := rfl
@[simp] lemma D.zero_d : (0 : D).d = 0 := rfl
@[simp] lemma D.one_a : (1 : D).a = 1 := rfl
@[simp] lemma D.one_b : (1 : D).b = 0 := rfl
@[simp] lemma D.one_c : (1 : D).c = 0 := rfl
@[simp] lemma D.one_d : (1 : D).d = 0 := rfl
@[simp] lemma D.add_a (x y : D) : (x + y).a = x.a + y.a := rfl
@[simp] lemma D.add_b (x y : D) : (x + y).b = x.b + y.b := rfl
@[simp] lemma D.add_c (x y : D) : (x + y).c = x.c + y.c := rfl
@[simp] lemma D.add_d (x y : D) : (x + y).d = x.d + y.d := rfl
@[simp] lemma D.neg_a (x : D) : (-x).a = -x.a := rfl
@[simp] lemma D.neg_b (x : D) : (-x).b = -x.b := rfl
@[simp] lemma D.neg_c (x : D) : (-x).c = -x.c := rfl
@[simp] lemma D.neg_d (x : D) : (-x).d = -x.d := rfl
@[simp] lemma D.sub_a (x y : D) : (x - y).a = x.a - y.a := rfl
@[simp] lemma D.sub_b (x y : D) : (x - y).b = x.b - y.b := rfl
@[simp] lemma D.sub_c (x y : D) : (x - y).c = x.c - y.c := rfl
@[simp] lemma D.sub_d (x y : D) : (x - y).d = x.d - y.d := rfl
@[simp] lemma D.mul_a (x y : D) :
    (x * y).a = x.a * y.a + x.b * sigL y.b * B1 + x.c * tauL y.c * B2 + x.d * stL y.d * (B1 * B2) := rfl
@[simp] lemma D.mul_b (x y : D) :
    (x * y).b = x.a * y.b + x.b * sigL y.a + x.c * tauL y.d * B2 + x.d * stL y.c * B2 := rfl
@[simp] lemma D.mul_c (x y : D) :
    (x * y).c = x.a * y.c + x.b * sigL y.d * B1 + x.c * tauL y.a + x.d * stL y.b * B1 := rfl
@[simp] lemma D.mul_d (x y : D) :
    (x * y).d = x.a * y.d + x.b * sigL y.c + x.c * tauL y.b + x.d * stL y.a := rfl

noncomputable instance : Ring D where
  add_assoc _ _ _ := by apply D.ext <;> simp <;> ring
  zero_add _ := by apply D.ext <;> simp
  add_zero _ := by apply D.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by apply D.ext <;> simp <;> ring
  neg_add_cancel _ := by apply D.ext <;> simp
  add_comm _ _ := by apply D.ext <;> simp <;> ring
  mul_assoc x y z := by
    apply D.ext <;>
    simp only [D.mul_a, D.mul_b, D.mul_c, D.mul_d, map_add, map_mul,
      sigL_B1, sigL_B2, tauL_B1, tauL_B2, stL_B1, stL_B2,
      sigL_sigL, tauL_tauL, stL_stL, sigL_tauL, tauL_sigL,
      sigL_stL, stL_sigL, tauL_stL, stL_tauL] <;> ring
  one_mul _ := by apply D.ext <;> simp
  mul_one _ := by apply D.ext <;> simp
  left_distrib _ _ _ := by apply D.ext <;> simp [map_add] <;> ring
  right_distrib _ _ _ := by apply D.ext <;> simp <;> ring
  zero_mul _ := by apply D.ext <;> simp
  mul_zero _ := by apply D.ext <;> simp

noncomputable instance : SMul K D :=
  ⟨fun k x => ⟨algebraMap K L k * x.a, algebraMap K L k * x.b, algebraMap K L k * x.c, algebraMap K L k * x.d⟩⟩

noncomputable instance : Algebra K D where
  algebraMap :=
    { toFun := fun k => ⟨algebraMap K L k, 0, 0, 0⟩
      map_one' := by apply D.ext <;> simp
      map_mul' := fun x y => by apply D.ext <;> simp
      map_zero' := by apply D.ext <;> simp
      map_add' := fun x y => by apply D.ext <;> simp }
  commutes' k x := by
    apply D.ext <;> simp [AlgEquiv.commutes] <;> ring
  smul_def' k x := by
    apply D.ext <;> simp [HSMul.hSMul, SMul.smul]

noncomputable def D_linearEquiv_L4 : D ≃ₗ[K] (Fin 4 → L) where
  toFun x := ![x.a, x.b, x.c, x.d]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' k x := by ext i; fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv x := by apply D.ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

instance : FiniteDimensional K D := Module.Finite.equiv D_linearEquiv_L4.symm

lemma finrank_K_D : Module.finrank K D = 16 := by
  rw [LinearEquiv.finrank_eq D_linearEquiv_L4, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, finrank_K_L]

lemma center_D (x : D) (hx : ∀ y : D, x * y = y * x) : ∃ k : K, algebraMap K D k = x := by
  have ht := hx ⟨tL, 0, 0, 0⟩
  have hs := hx ⟨sL, 0, 0, 0⟩
  have hj1 := hx ⟨0, 1, 0, 0⟩
  have hj2 := hx ⟨0, 0, 1, 0⟩
  have hb : x.b = 0 := by
    have h1 := congrArg D.b ht
    simp only [D.mul_b, mul_zero, add_zero, zero_mul, zero_add, map_zero, sigL_tL] at h1
    have h2 : (2 : L) * tL * x.b = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) tL_ne_zero)
  have hd : x.d = 0 := by
    have h1 := congrArg D.d ht
    simp only [D.mul_d, mul_zero, add_zero, zero_mul, zero_add, map_zero, stL_tL] at h1
    have h2 : (2 : L) * tL * x.d = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) tL_ne_zero)
  have hc : x.c = 0 := by
    have h1 := congrArg D.c hs
    simp only [D.mul_c, mul_zero, add_zero, zero_mul, zero_add, map_zero, tauL_sL] at h1
    have h2 : (2 : L) * sL * x.c = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) sL_ne_zero)
  have hsig : sigL x.a = x.a := by
    have h1 := congrArg D.b hj1
    simp only [D.mul_b, mul_zero, add_zero, zero_mul, zero_add, mul_one, one_mul, hb, hc, hd, map_zero] at h1
    exact h1.symm
  have htau : tauL x.a = x.a := by
    have h1 := congrArg D.c hj2
    simp only [D.mul_c, mul_zero, add_zero, zero_mul, zero_add, mul_one, one_mul, hb, hc, hd, map_zero] at h1
    exact h1.symm
  obtain ⟨k, hk⟩ := mem_K_of_fixed x.a hsig htau
  refine ⟨k, D.ext hk hb.symm hc.symm hd.symm⟩

-- Proof that D has no zero divisors (via F0 = C(u)[sqrt(u^8 + 1)] and lexicographic leading term)

abbrev Rat1 := RatFunc ℂ
def u1 : Rat1 := RatFunc.X

lemma u1_sq_not_const (c : ℂ) : algebraMap ℂ Rat1 c ≠ u1 ^ 2 := by
  intro h
  have h1 : algebraMap (Polynomial ℂ) Rat1 (Polynomial.C c) =
      algebraMap (Polynomial ℂ) Rat1 (Polynomial.X ^ 2) := by
    have hu : u1 = algebraMap (Polynomial ℂ) Rat1 Polynomial.X := rfl
    rw [hu, ← map_pow] at h
    exact h
  have h2 : Polynomial.C c = (Polynomial.X : Polynomial ℂ) ^ 2 :=
    IsFractionRing.injective (Polynomial ℂ) Rat1 h1
  have h3 := congrArg Polynomial.natDegree h2
  simp at h3

structure F0 where
  p : Rat1
  q : Rat1

lemma F0.ext {x y : F0} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by cases x; cases y; congr

instance : Zero F0 := ⟨⟨0, 0⟩⟩
instance : One F0 := ⟨⟨1, 0⟩⟩
instance : Add F0 := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
instance : Neg F0 := ⟨fun x => ⟨-x.p, -x.q⟩⟩
instance : Sub F0 := ⟨fun x y => ⟨x.p - y.p, x.q - y.q⟩⟩
instance : Mul F0 := ⟨fun x y =>
  ⟨x.p * y.p + x.q * y.q * (u1 ^ 8 + 1), x.p * y.q + x.q * y.p⟩⟩

@[simp] lemma F0.zero_p : (0 : F0).p = 0 := rfl
@[simp] lemma F0.zero_q : (0 : F0).q = 0 := rfl
@[simp] lemma F0.one_p : (1 : F0).p = 1 := rfl
@[simp] lemma F0.one_q : (1 : F0).q = 0 := rfl
@[simp] lemma F0.add_p (x y : F0) : (x + y).p = x.p + y.p := rfl
@[simp] lemma F0.add_q (x y : F0) : (x + y).q = x.q + y.q := rfl
@[simp] lemma F0.neg_p (x : F0) : (-x).p = -x.p := rfl
@[simp] lemma F0.neg_q (x : F0) : (-x).q = -x.q := rfl
@[simp] lemma F0.sub_p (x y : F0) : (x - y).p = x.p - y.p := rfl
@[simp] lemma F0.sub_q (x y : F0) : (x - y).q = x.q - y.q := rfl
@[simp] lemma F0.mul_p (x y : F0) : (x * y).p = x.p * y.p + x.q * y.q * (u1 ^ 8 + 1) := rfl
@[simp] lemma F0.mul_q (x y : F0) : (x * y).q = x.p * y.q + x.q * y.p := rfl

instance : CommRing F0 where
  add_assoc _ _ _ := by apply F0.ext <;> simp <;> ring
  zero_add _ := by apply F0.ext <;> simp
  add_zero _ := by apply F0.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by apply F0.ext <;> simp <;> ring
  neg_add_cancel _ := by apply F0.ext <;> simp
  add_comm _ _ := by apply F0.ext <;> simp <;> ring
  mul_assoc _ _ _ := by apply F0.ext <;> simp <;> ring
  one_mul _ := by apply F0.ext <;> simp
  mul_one _ := by apply F0.ext <;> simp
  left_distrib _ _ _ := by apply F0.ext <;> simp <;> ring
  right_distrib _ _ _ := by apply F0.ext <;> simp <;> ring
  zero_mul _ := by apply F0.ext <;> simp
  mul_zero _ := by apply F0.ext <;> simp
  mul_comm _ _ := by apply F0.ext <;> simp <;> ring

lemma F0_norm_ne_zero {x : F0} (hx : x ≠ 0) : x.p ^ 2 - (u1 ^ 8 + 1) * x.q ^ 2 ≠ 0 := by
  intro h
  by_cases hq : x.q = 0
  · have hp0 : x.p = 0 := by
      have : x.p ^ 2 = 0 := by simpa [hq] using h
      exact eq_zero_of_pow_eq_zero this
    exact hx (F0.ext hp0 hq)
  · have heq : (x.p / x.q) ^ 2 = (u1 ^ 2) ^ 4 + 1 := by
      field_simp [hq]
      linear_combination h
    obtain ⟨c, _, hc, _⟩ := ratfunc_no_nonconst_elliptic (u1 ^ 2) (x.p / x.q) heq
    exact u1_sq_not_const c hc

lemma F0_mul_ne_zero {x y : F0} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  have hnx : x.p ^ 2 - (u1 ^ 8 + 1) * x.q ^ 2 ≠ 0 := F0_norm_ne_zero hx
  have h1 : (⟨x.p, -x.q⟩ : F0) * (x * y) = 0 := by rw [hxy, mul_zero]
  have h2 : (⟨x.p, -x.q⟩ : F0) * x = ⟨x.p ^ 2 - (u1 ^ 8 + 1) * x.q ^ 2, 0⟩ := by
    apply F0.ext <;> simp <;> ring
  rw [← mul_assoc, h2] at h1
  have hp : (x.p ^ 2 - (u1 ^ 8 + 1) * x.q ^ 2) * y.p = 0 := by
    have := congrArg F0.p h1; simpa using this
  have hq : (x.p ^ 2 - (u1 ^ 8 + 1) * x.q ^ 2) * y.q = 0 := by
    have := congrArg F0.q h1; simpa using this
  exact hy (F0.ext ((mul_eq_zero.mp hp).resolve_left hnx) ((mul_eq_zero.mp hq).resolve_left hnx))

-- negU : Rat1 →ₐ[ℂ] Rat1 sending u1 ↦ -u1
noncomputable def negU_poly : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (-Polynomial.X)

lemma negU_poly_invol (p : Polynomial ℂ) : negU_poly (negU_poly p) = p := by
  have h : negU_poly.comp negU_poly = AlgHom.id ℂ (Polynomial ℂ) := by
    apply Polynomial.algHom_ext; simp [negU_poly]
  exact AlgHom.congr_fun h p

lemma negU_poly_inj : Function.Injective negU_poly := by
  intro p q h; have := congrArg negU_poly h; rwa [negU_poly_invol, negU_poly_invol] at this

noncomputable def negU_to_Rat1 : Polynomial ℂ →ₐ[ℂ] Rat1 :=
  (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) Rat1).comp negU_poly

noncomputable def negU : Rat1 →ₐ[ℂ] Rat1 :=
  IsFractionRing.liftAlgHom (K := Rat1) (g := negU_to_Rat1)
    ((IsFractionRing.injective (Polynomial ℂ) Rat1).comp negU_poly_inj)

lemma negU_algebraMap (p : Polynomial ℂ) :
    negU (algebraMap (Polynomial ℂ) Rat1 p) = algebraMap (Polynomial ℂ) Rat1 (negU_poly p) :=
  liftAlgHom_apply_algebraMap (K' := Rat1) negU_to_Rat1
    ((IsFractionRing.injective (Polynomial ℂ) Rat1).comp negU_poly_inj) p

lemma negU_u1 : negU u1 = -u1 := by
  change negU (algebraMap (Polynomial ℂ) Rat1 Polynomial.X) = -algebraMap (Polynomial ℂ) Rat1 Polynomial.X
  rw [negU_algebraMap]; simp [negU_poly]

lemma negU_invol (x : Rat1) : negU (negU x) = x := by
  rcases IsFractionRing.div_surjective (A := Polynomial ℂ) x with ⟨p, q, _, rfl⟩
  rw [map_div₀, map_div₀, negU_algebraMap, negU_algebraMap, negU_algebraMap, negU_algebraMap,
    negU_poly_invol, negU_poly_invol]

noncomputable def embedV_poly : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.X ^ 2)

lemma embedV_poly_eq_comp (p : Polynomial ℂ) : embedV_poly p = p.comp (Polynomial.X ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, Polynomial.add_comp, ihp, ihq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [embedV_poly, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

lemma embedV_poly_inj : Function.Injective embedV_poly := by
  intro p q h
  have h0 : embedV_poly (p - q) = 0 := by rw [map_sub, h, sub_self]
  rw [embedV_poly_eq_comp] at h0
  have h1 : p - q = 0 := by
    by_contra hne
    have hlc : ((p - q).comp (Polynomial.X ^ 2)).leadingCoeff = (p - q).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp)]
      simp
    rw [h0] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hlc.symm
  exact sub_eq_zero.mp h1

def embedV : Polynomial ℂ →ₐ[ℂ] Rat1 :=
  (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) Rat1).comp embedV_poly

lemma embedV_inj : Function.Injective embedV :=
  (IsFractionRing.injective (Polynomial ℂ) Rat1).comp embedV_poly_inj

lemma negU_embedV (p : Polynomial ℂ) : negU (embedV p) = embedV p := by
  change negU (algebraMap (Polynomial ℂ) Rat1 (embedV_poly p)) =
    algebraMap (Polynomial ℂ) Rat1 (embedV_poly p)
  rw [negU_algebraMap]
  congr 1
  have h : negU_poly.comp embedV_poly = embedV_poly := by
    apply Polynomial.algHom_ext; simp [negU_poly, embedV_poly]
  exact AlgHom.congr_fun h p

lemma embedV_X : embedV Polynomial.X = u1 ^ 2 := by
  simp only [embedV, AlgHom.comp_apply, embedV_poly, Polynomial.aeval_X,
    IsScalarTower.coe_toAlgHom', map_pow]
  rfl

-- Twist automorphism on F0
def twistRat (n : ℕ) (x : Rat1) : Rat1 :=
  if n % 2 = 0 then x else negU x

lemma twistRat_add (n : ℕ) (x y : Rat1) : twistRat n (x + y) = twistRat n x + twistRat n y := by
  unfold twistRat; split_ifs <;> simp
lemma twistRat_mul (n : ℕ) (x y : Rat1) : twistRat n (x * y) = twistRat n x * twistRat n y := by
  unfold twistRat; split_ifs <;> simp
lemma twistRat_embedV (n : ℕ) (p : Polynomial ℂ) : twistRat n (embedV p) = embedV p := by
  unfold twistRat; split_ifs <;> simp [negU_embedV]
lemma twistRat_u1 (n : ℕ) : twistRat n u1 = (-1 : Rat1) ^ n * u1 := by
  unfold twistRat
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) % 2 = 0 := by omega
    rw [if_pos h, show k + k = 2 * k by omega, pow_mul]; norm_num
  · have h : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg h, negU_u1, pow_add, pow_mul]; norm_num
lemma twistRat_invol (n : ℕ) (x : Rat1) : twistRat n (twistRat n x) = x := by
  unfold twistRat; split_ifs <;> simp [negU_invol]
lemma twistRat_u1_pow8 (n : ℕ) : twistRat n (u1 ^ 8 + 1) = u1 ^ 8 + 1 := by
  unfold twistRat; split_ifs
  · rfl
  · simp [map_add, map_pow, negU_u1]; ring

noncomputable def twistF0 (k m : ℕ) (x : F0) : F0 :=
  ⟨twistRat (k + m) x.p, (-1 : Rat1) ^ k * twistRat (k + m) x.q⟩

lemma twistF0_invol (k m : ℕ) (x : F0) : twistF0 k m (twistF0 k m x) = x := by
  apply F0.ext
  · simp [twistF0, twistRat_invol]
  · simp only [twistF0, twistRat_mul, twistRat_invol]
    have h1 : twistRat (k + m) ((-1 : Rat1) ^ k) = (-1 : Rat1) ^ k := by
      unfold twistRat; split_ifs <;> simp
    rw [h1, ← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul]
    norm_num

lemma twistF0_ne_zero (k m : ℕ) {x : F0} (hx : x ≠ 0) : twistF0 k m x ≠ 0 := by
  intro h; apply hx
  have := congrArg (twistF0 k m) h
  rw [twistF0_invol] at this
  have h0 : twistF0 k m 0 = 0 := by
    apply F0.ext <;> simp [twistF0, twistRat]
  rwa [h0] at this

-- Slice of Poly3 at (k, m) as Polynomial ℂ in variable 1
noncomputable def slice (p : Poly3) (k m : ℕ) : Polynomial ℂ :=
  ∑ d ∈ p.support, if d 0 = k ∧ d 2 = m then Polynomial.monomial (d 1) (p.coeff d) else 0

lemma slice_coeff (p : Poly3) (k m r : ℕ) :
    (slice p k m).coeff r = p.coeff (Finsupp.equivFunOnFinite.symm ![k, r, m]) := by
  classical
  unfold slice
  rw [Polynomial.finsetSum_coeff]
  set d0 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k, r, m]
  have hd0 : ∀ d : Fin 3 →₀ ℕ, (d 0 = k ∧ d 2 = m) ∧ d 1 = r ↔ d = d0 := by
    intro d
    constructor
    · rintro ⟨⟨h0, h2⟩, h1⟩
      ext i; match i with | 0 => simp [d0, h0] | 1 => simp [d0, h1] | 2 => simp [d0, h2]
    · rintro rfl; simp [d0]
  have hterm : ∀ d ∈ p.support,
      (if d 0 = k ∧ d 2 = m then Polynomial.monomial (d 1) (p.coeff d) else 0).coeff r =
      if d = d0 then p.coeff d else 0 := by
    intro d _
    by_cases h1 : d 0 = k ∧ d 2 = m
    · rw [if_pos h1, Polynomial.coeff_monomial]
      by_cases h2 : d 1 = r
      · rw [if_pos h2, if_pos ((hd0 d).mp ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg (fun h => h2 ((hd0 d).mpr h).2)]
    · rw [if_neg h1, Polynomial.coeff_zero, if_neg (fun h => h1 ((hd0 d).mpr h).1)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : d0 ∈ p.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]; exact (MvPolynomial.notMem_support_iff.mp hmem).symm

lemma slice_zero (k m : ℕ) : slice 0 k m = 0 := by
  ext r; simp [slice_coeff]

lemma slice_add (p q : Poly3) (k m : ℕ) : slice (p + q) k m = slice p k m + slice q k m := by
  ext r; simp [slice_coeff]

lemma slice_eq_zero_iff (p : Poly3) : (∀ k m, slice p k m = 0) ↔ p = 0 := by
  constructor
  · intro h
    ext d
    have h1 := congrArg (fun f : Polynomial ℂ => f.coeff (d 1)) (h (d 0) (d 2))
    rw [slice_coeff, Polynomial.coeff_zero] at h1
    have hd : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] = d := by
      ext i; match i with | 0 => simp | 1 => simp | 2 => simp
    rwa [hd] at h1
  · rintro rfl k m; exact slice_zero k m

lemma slice_sig (p : Poly3) (k m : ℕ) :
    slice (sig_poly p) k m = Polynomial.C ((-1 : ℂ) ^ k) * slice p k m := by
  ext r
  rw [slice_coeff, sig_poly_coeff, Polynomial.coeff_C_mul, slice_coeff]
  simp

lemma slice_tau (p : Poly3) (k m : ℕ) :
    slice (tau_poly p) k m = Polynomial.C ((-1 : ℂ) ^ m) * slice p k m := by
  ext r
  rw [slice_coeff, tau_poly_coeff, Polynomial.coeff_C_mul, slice_coeff]
  simp

lemma slice_st (p : Poly3) (k m : ℕ) :
    slice (tau_poly (sig_poly p)) k m = Polynomial.C ((-1 : ℂ) ^ (k + m)) * slice p k m := by
  rw [slice_tau, slice_sig, ← mul_assoc, ← map_mul, ← pow_add, add_comm]

lemma slice_mul (p q : Poly3) (K M : ℕ) :
    slice (p * q) K M = ∑ k1 ∈ Finset.range (K + 1), ∑ m1 ∈ Finset.range (M + 1),
      slice p k1 m1 * slice q (K - k1) (M - m1) := by
  classical
  ext r
  rw [slice_coeff, MvPolynomial.coeff_mul]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  set d0 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![K, r, M]
  have hLHS : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d0, p.coeff x.1 * q.coeff x.2 =
      ∑ k1 ∈ Finset.range (K + 1), ∑ m1 ∈ Finset.range (M + 1),
        ∑ r1 ∈ Finset.HasAntidiagonal.antidiagonal r,
          (slice p k1 m1).coeff r1.1 * (slice q (K - k1) (M - m1)).coeff r1.2 := by
    let f : ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) → (ℕ × ℕ × (ℕ × ℕ)) :=
      fun x => (x.1 0, x.1 2, (x.1 1, x.2 1))
    let g : (ℕ × ℕ × (ℕ × ℕ)) → ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) :=
      fun t => (Finsupp.equivFunOnFinite.symm ![t.1, t.2.2.1, t.2.1],
                Finsupp.equivFunOnFinite.symm ![K - t.1, t.2.2.2, M - t.2.1])
    let T := (Finset.range (K + 1)) ×ˢ ((Finset.range (M + 1)) ×ˢ (Finset.HasAntidiagonal.antidiagonal r))
    have hbij : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d0, p.coeff x.1 * q.coeff x.2 =
        ∑ t ∈ T, p.coeff (g t).1 * q.coeff (g t).2 := by
      refine Finset.sum_nbij f ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have h0 : x.1 0 + x.2 0 = K := by
          have := congrFun (congrArg DFunLike.coe hx) 0; simpa [d0] using this
        have h1 : x.1 1 + x.2 1 = r := by
          have := congrFun (congrArg DFunLike.coe hx) 1; simpa [d0] using this
        have h2 : x.1 2 + x.2 2 = M := by
          have := congrFun (congrArg DFunLike.coe hx) 2; simpa [d0] using this
        simp only [T, f, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, by omega, h1⟩
      · intro x hx y hy hxy
        have hx' : x.1 + x.2 = d0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hy' : y.1 + y.2 = d0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
        simp only [f, Prod.mk.injEq] at hxy
        rcases hxy with ⟨h0, h2, h1, _⟩
        have hfst : x.1 = y.1 := by
          ext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
        have hsnd : x.2 = y.2 := by
          ext i
          have hxi := congrFun (congrArg DFunLike.coe hx') i
          have hyi := congrFun (congrArg DFunLike.coe hy') i
          have h1' := congrFun (congrArg DFunLike.coe hfst) i
          simp only [Finsupp.coe_add, Pi.add_apply] at hxi hyi
          omega
        exact Prod.ext hfst hsnd
      · intro t ht
        rw [Finset.mem_coe] at ht
        simp only [T, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at ht
        rcases ht with ⟨hk, hm, hr⟩
        refine ⟨g t, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; match i with
          | 0 => simp [g, d0]; omega
          | 1 => simp [g, d0]; omega
          | 2 => simp [g, d0]; omega
        · simp [f, g]
      · intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have h0 : x.1 0 + x.2 0 = K := by
          have := congrFun (congrArg DFunLike.coe hx) 0; simpa [d0] using this
        have h2 : x.1 2 + x.2 2 = M := by
          have := congrFun (congrArg DFunLike.coe hx) 2; simpa [d0] using this
        have hx1 : (g (f x)).1 = x.1 := by
          ext i; match i with | 0 => simp [f, g] | 1 => simp [f, g] | 2 => simp [f, g]
        have hx2 : (g (f x)).2 = x.2 := by
          ext i; match i with
          | 0 => simp [f, g]; omega
          | 1 => simp [f, g]
          | 2 => simp [f, g]; omega
        rw [hx1, hx2]
    rw [hbij]
    simp only [T, Finset.sum_product, g, slice_coeff]
  exact hLHS

lemma slice_mul_vpoly (p : Poly3) (k m : ℕ) :
    slice (p * (MvPolynomial.X 1 ^ 4 + 1)) k m = slice p k m * (Polynomial.X ^ 4 + 1) := by
  have hv4 : ∀ k' m', slice (MvPolynomial.X 1 ^ 4 + 1 : Poly3) k' m' =
      if k' = 0 ∧ m' = 0 then Polynomial.X ^ 4 + 1 else 0 := by
    intro k' m'
    ext s
    rw [slice_coeff]
    have hadd : (MvPolynomial.X 1 ^ 4 + 1 : Poly3) =
        MvPolynomial.monomial (Finsupp.single 1 4) 1 + MvPolynomial.monomial 0 1 := by
      simp [MvPolynomial.X_pow_eq_monomial]
    rw [hadd, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h0 : k' = 0 ∧ m' = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have h1 : Finsupp.single (1 : Fin 3) 4 = Finsupp.equivFunOnFinite.symm ![0, s, 0] ↔ 4 = s := by
        constructor
        · intro h; have := congrFun (congrArg DFunLike.coe h) 1; simpa using this
        · rintro rfl; ext i; match i with | 0 => simp | 1 => simp | 2 => simp
      have h2 : (0 : Fin 3 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, s, 0] ↔ 0 = s := by
        constructor
        · intro h; have := congrFun (congrArg DFunLike.coe h) 1; simpa using this
        · rintro rfl; ext i; match i with | 0 => simp | 1 => simp | 2 => simp
      simp [h1, h2, Polynomial.coeff_X_pow, Polynomial.coeff_one, eq_comm]
    · have h1 : Finsupp.single (1 : Fin 3) 4 ≠ Finsupp.equivFunOnFinite.symm ![k', s, m'] := by
        intro h; apply h0; constructor
        · have := congrFun (congrArg DFunLike.coe h) 0; simpa using this.symm
        · have := congrFun (congrArg DFunLike.coe h) 2; simpa using this.symm
      have h2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![k', s, m'] := by
        intro h; apply h0; constructor
        · have := congrFun (congrArg DFunLike.coe h) 0; simpa using this.symm
        · have := congrFun (congrArg DFunLike.coe h) 2; simpa using this.symm
      simp [h0, h1, h2]
  rw [slice_mul]
  simp only [hv4]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m1 hm1 hne
      rw [Finset.mem_range] at hm1
      have hne' : ¬ (k - k = 0 ∧ m - m1 = 0) := by omega
      rw [if_neg hne', mul_zero]
    · intro hm; simp at hm
  · intro k1 hk1 hne
    rw [Finset.mem_range] at hk1
    apply Finset.sum_eq_zero; intro m1 _
    have hne' : ¬ (k - k1 = 0 ∧ m - m1 = 0) := by omega
    rw [if_neg hne', mul_zero]
  · intro hk; simp at hk

lemma slice_mul_v1 (p : Poly3) (k m : ℕ) :
    slice (p * MvPolynomial.X 1) k m = slice p k m * Polynomial.X := by
  have hv1 : ∀ k' m', slice (MvPolynomial.X 1 : Poly3) k' m' =
      if k' = 0 ∧ m' = 0 then Polynomial.X else 0 := by
    intro k' m'
    ext s
    rw [slice_coeff, MvPolynomial.X, MvPolynomial.coeff_monomial]
    by_cases h0 : k' = 0 ∧ m' = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have h1 : Finsupp.single (1 : Fin 3) 1 = Finsupp.equivFunOnFinite.symm ![0, s, 0] ↔ 1 = s := by
        constructor
        · intro h; have := congrFun (congrArg DFunLike.coe h) 1; simpa using this
        · rintro rfl; ext i; match i with | 0 => simp | 1 => simp | 2 => simp
      simp [h1, Polynomial.coeff_X, eq_comm]
    · have h1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.equivFunOnFinite.symm ![k', s, m'] := by
        intro h; apply h0; constructor
        · have := congrFun (congrArg DFunLike.coe h) 0; simpa using this.symm
        · have := congrFun (congrArg DFunLike.coe h) 2; simpa using this.symm
      simp [h0, h1]
  rw [slice_mul]
  simp only [hv1]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m1 hm1 hne
      rw [Finset.mem_range] at hm1
      have hne' : ¬ (k - k = 0 ∧ m - m1 = 0) := by omega
      rw [if_neg hne', mul_zero]
    · intro hm; simp at hm
  · intro k1 hk1 hne
    rw [Finset.mem_range] at hk1
    apply Finset.sum_eq_zero; intro m1 _
    have hne' : ¬ (k - k1 = 0 ∧ m - m1 = 0) := by omega
    rw [if_neg hne', mul_zero]
  · intro hk; simp at hk

structure DPoly where
  a : Poly3
  b : Poly3
  c : Poly3
  d : Poly3

noncomputable def B1p : Poly3 := MvPolynomial.X 1 ^ 4 + 1
noncomputable def B2p : Poly3 := MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 4 + 1)

noncomputable def mulDPoly (x y : DPoly) : DPoly :=
  ⟨x.a * y.a + x.b * sig_poly y.b * B1p + x.c * tau_poly y.c * B2p + x.d * tau_poly (sig_poly y.d) * (B1p * B2p),
   x.a * y.b + x.b * sig_poly y.a + x.c * tau_poly y.d * B2p + x.d * tau_poly (sig_poly y.c) * B2p,
   x.a * y.c + x.b * sig_poly y.d * B1p + x.c * tau_poly y.a + x.d * tau_poly (sig_poly y.b) * B1p,
   x.a * y.d + x.b * sig_poly y.c + x.c * tau_poly y.b + x.d * tau_poly (sig_poly y.a)⟩

noncomputable def coeffF0 (x : DPoly) (k m : ℕ) : F0 :=
  ⟨embedV (slice x.a k m) + u1 * (u1 ^ 8 + 1) * embedV (slice x.d k m),
   embedV (slice x.b k m) + u1 * embedV (slice x.c k m)⟩

lemma coeffF0_eq_zero_iff (x : DPoly) :
    (∀ k m, coeffF0 x k m = 0) ↔ x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
  constructor
  · intro h
    have hslice : ∀ k m, slice x.a k m = 0 ∧ slice x.b k m = 0 ∧ slice x.c k m = 0 ∧ slice x.d k m = 0 := by
      intro k m
      have hp := congrArg F0.p (h k m)
      have hq := congrArg F0.q (h k m)
      simp only [coeffF0, F0.zero_p, F0.zero_q] at hp hq
      have hp' := congrArg negU hp
      have hq' := congrArg negU hq
      simp only [map_add, map_mul, map_pow, map_one, map_zero, negU_embedV, negU_u1] at hp' hq'
      have hpa : embedV (slice x.a k m) = 0 := by
        have h2 : (2 : Rat1) * embedV (slice x.a k m) = 0 := by linear_combination hp + hp'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hpd : embedV (slice x.d k m) = 0 := by
        have h2 : (2 : Rat1) * u1 * (u1 ^ 8 + 1) * embedV (slice x.d k m) = 0 := by linear_combination hp - hp'
        have hu0 : u1 ≠ 0 := by
          intro h0; exact u1_sq_not_const 0 (by simp [h0])
        have hu8 : u1 ^ 8 + 1 ≠ 0 := by
          intro h0
          have h1 : (0 : Rat1) ^ 2 = (u1 ^ 2) ^ 4 + 1 := by linear_combination -h0
          obtain ⟨c, _, hc, _⟩ := ratfunc_no_nonconst_elliptic (u1 ^ 2) 0 h1
          exact u1_sq_not_const c hc
        exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu0) hu8)
      have hpb : embedV (slice x.b k m) = 0 := by
        have h2 : (2 : Rat1) * embedV (slice x.b k m) = 0 := by linear_combination hq + hq'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hpc : embedV (slice x.c k m) = 0 := by
        have h2 : (2 : Rat1) * u1 * embedV (slice x.c k m) = 0 := by linear_combination hq - hq'
        have hu0 : u1 ≠ 0 := by
          intro h0; exact u1_sq_not_const 0 (by simp [h0])
        exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hu0)
      exact ⟨embedV_inj (by simpa using hpa), embedV_inj (by simpa using hpb),
             embedV_inj (by simpa using hpc), embedV_inj (by simpa using hpd)⟩
    exact ⟨(slice_eq_zero_iff x.a).mp (fun k m => (hslice k m).1),
           (slice_eq_zero_iff x.b).mp (fun k m => (hslice k m).2.1),
           (slice_eq_zero_iff x.c).mp (fun k m => (hslice k m).2.2.1),
           (slice_eq_zero_iff x.d).mp (fun k m => (hslice k m).2.2.2)⟩
  · rintro ⟨ha, hb, hc, hd⟩ k m
    apply F0.ext <;> simp [coeffF0, ha, hb, hc, hd, slice_zero]

lemma embedV_C (c : ℂ) : embedV (Polynomial.C c) = algebraMap ℂ Rat1 c := by
  change (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) Rat1) (embedV_poly (algebraMap ℂ (Polynomial ℂ) c)) =
    algebraMap ℂ Rat1 c
  rw [AlgHom.commutes]
  rfl

lemma embedV_X4_add_one : embedV (Polynomial.X ^ 4 + 1) = u1 ^ 8 + 1 := by
  rw [map_add, map_pow, map_one, embedV_X]; ring

lemma coeffF0_mulDPoly (x y : DPoly) (K M : ℕ) :
    coeffF0 (mulDPoly x y) K M =
      ∑ k1 ∈ Finset.range (K + 1), ∑ m1 ∈ Finset.range (M + 1),
        twistF0 (K - k1) (M - m1) (coeffF0 x k1 m1) * coeffF0 y (K - k1) (M - m1) := by
  have hB1 : ∀ p k m, slice (p * B1p) k m = slice p k m * (Polynomial.X ^ 4 + 1) :=
    fun p k m => slice_mul_vpoly p k m
  have hB2 : ∀ p k m, slice (p * B2p) k m = slice p k m * Polynomial.X * (Polynomial.X ^ 4 + 1) := by
    intro p k m
    have : p * B2p = (p * MvPolynomial.X 1) * (MvPolynomial.X 1 ^ 4 + 1) := by simp [B2p]; ring
    rw [this, slice_mul_vpoly, slice_mul_v1]
  have hB12 : ∀ p k m, slice (p * (B1p * B2p)) k m =
      slice p k m * Polynomial.X * (Polynomial.X ^ 4 + 1) ^ 2 := by
    intro p k m
    have : p * (B1p * B2p) = ((p * MvPolynomial.X 1) * (MvPolynomial.X 1 ^ 4 + 1)) * (MvPolynomial.X 1 ^ 4 + 1) := by
      simp [B1p, B2p]; ring
    rw [this, slice_mul_vpoly, slice_mul_vpoly, slice_mul_v1]; ring
  have hsumF0_p : ∀ (s : Finset ℕ) (f : ℕ → F0), (∑ i ∈ s, f i).p = ∑ i ∈ s, (f i).p := by
    intro s f; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s h ih => simp [Finset.sum_insert h, ih]
  have hsumF0_q : ∀ (s : Finset ℕ) (f : ℕ → F0), (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q := by
    intro s f; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s h ih => simp [Finset.sum_insert h, ih]
  have hneg1 : ∀ n : ℕ, embedV (Polynomial.C ((-1 : ℂ) ^ n)) = (-1 : Rat1) ^ n := by
    intro n; rw [embedV_C, map_pow, map_neg, map_one]
  have hneg1_base : embedV (Polynomial.C (-1 : ℂ)) = (-1 : Rat1) := by
    rw [embedV_C, map_neg, map_one]
  have htr1 : ∀ n, twistRat n (1 : Rat1) = 1 := fun n => by unfold twistRat; split_ifs <;> simp
  have htr8 : ∀ n, twistRat n (u1 ^ 8) = u1 ^ 8 := fun n => by
    unfold twistRat; split_ifs
    · rfl
    · simp [map_pow, negU_u1]; ring
  apply F0.ext
  · simp only [coeffF0, mulDPoly, slice_add, hB1, hB2, hB12, map_add, map_mul, map_pow,
      embedV_X, slice_mul, map_sum,
      hsumF0_p, F0.mul_p, twistF0, twistRat_add, twistRat_mul, twistRat_embedV, twistRat_u1,
      htr1, htr8, slice_sig, slice_tau, hneg1_base, map_one,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    refine Finset.sum_congr rfl fun m1 _ => ?_
    have hpow : ((-1 : Rat1) ^ (K - k1)) * ((-1 : Rat1) ^ (K - k1 + (M - m1))) = (-1 : Rat1) ^ (M - m1) := by
      rw [← pow_add, show K - k1 + (K - k1 + (M - m1)) = 2 * (K - k1) + (M - m1) by omega,
        pow_add, pow_mul]; norm_num
    have hpow2 : ((-1 : Rat1) ^ (K - k1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (embedV (slice x.c k1 m1) * embedV (slice y.c (K - k1) (M - m1)) * u1 ^ 2 * (u1 ^ 8 + 1)) * (-hpow)
      + (embedV (slice x.c k1 m1) * embedV (slice y.b (K - k1) (M - m1)) * u1 * (u1 ^ 8 + 1) * (-1) ^ (M - m1)) * (-hpow2)
  · simp only [coeffF0, mulDPoly, slice_add, hB1, hB2, hB12, map_add, map_mul, map_pow,
      embedV_X, slice_mul, map_sum,
      hsumF0_q, F0.mul_q, twistF0, twistRat_add, twistRat_mul, twistRat_embedV, twistRat_u1,
      htr1, htr8, slice_sig, slice_tau, hneg1_base, map_one,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    refine Finset.sum_congr rfl fun m1 _ => ?_
    have hpow : ((-1 : Rat1) ^ (K - k1)) * ((-1 : Rat1) ^ (K - k1 + (M - m1))) = (-1 : Rat1) ^ (M - m1) := by
      rw [← pow_add, show K - k1 + (K - k1 + (M - m1)) = 2 * (K - k1) + (M - m1) by omega,
        pow_add, pow_mul]; norm_num
    linear_combination (embedV (slice x.c k1 m1) * embedV (slice y.d (K - k1) (M - m1)) * u1 ^ 2 * (u1 ^ 8 + 1) +
      embedV (slice x.c k1 m1) * embedV (slice y.a (K - k1) (M - m1)) * u1) * (-hpow)

lemma exists_lex_max_DPoly (x : DPoly) (hx : ¬ (x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0)) :
    ∃ k m : ℕ, coeffF0 x k m ≠ 0 ∧
      ∀ k' m' : ℕ, (k < k' ∨ (k' = k ∧ m < m')) → coeffF0 x k' m' = 0 := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (x.a.support ∪ x.b.support ∪ x.c.support ∪ x.d.support).image (fun d => (d 0, d 2))
  have hsupp : ∀ k m, coeffF0 x k m ≠ 0 → (k, m) ∈ S := by
    intro k m hne
    by_contra hnot
    apply hne
    have h0 : ∀ p : Poly3, (∀ d ∈ p.support, (d 0, d 2) ≠ (k, m)) → slice p k m = 0 := by
      intro p hp
      unfold slice
      apply Finset.sum_eq_zero; intro d hd
      rw [if_neg]; rintro ⟨h1, h2⟩
      exact hp d hd (Prod.ext h1 h2)
    have ha := h0 x.a (fun d hd heq => hnot (Finset.mem_image.mpr ⟨d, by simp [hd], heq⟩))
    have hb := h0 x.b (fun d hd heq => hnot (Finset.mem_image.mpr ⟨d, by simp [hd], heq⟩))
    have hc := h0 x.c (fun d hd heq => hnot (Finset.mem_image.mpr ⟨d, by simp [hd], heq⟩))
    have hd := h0 x.d (fun d hd heq => hnot (Finset.mem_image.mpr ⟨d, by simp [hd], heq⟩))
    apply F0.ext <;> simp [coeffF0, ha, hb, hc, hd]
  let S' := S.filter (fun p => coeffF0 x p.1 p.2 ≠ 0)
  have hS'ne : S'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    rw [← coeffF0_eq_zero_iff]
    intro k m
    by_contra hne
    have hmem : (k, m) ∈ S' := Finset.mem_filter.mpr ⟨hsupp k m hne, hne⟩
    rw [h] at hmem; simp at hmem
  let ks := S'.image Prod.fst
  have hks_ne : ks.Nonempty := hS'ne.image _
  let kmax := ks.max' hks_ne
  let ms := (S'.filter (fun p => p.1 = kmax)).image Prod.snd
  have hms_ne : ms.Nonempty := by
    have hkmem : kmax ∈ ks := Finset.max'_mem ks hks_ne
    rcases Finset.mem_image.mp hkmem with ⟨p, hp, hpfst⟩
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpfst⟩, rfl⟩⟩
  let mmax := ms.max' hms_ne
  have hmmax_mem : mmax ∈ ms := Finset.max'_mem ms hms_ne
  rcases Finset.mem_image.mp hmmax_mem with ⟨⟨k0, m0⟩, hmem, hm0⟩
  rcases Finset.mem_filter.mp hmem with ⟨hS'mem, hk0⟩
  dsimp only at hk0 hm0
  refine ⟨k0, m0, (Finset.mem_filter.mp hS'mem).2, ?_⟩
  intro k' m' hgt
  by_contra hne
  have hmem' : (k', m') ∈ S' := Finset.mem_filter.mpr ⟨hsupp k' m' hne, hne⟩
  rcases hgt with hklt | ⟨rfl, hmlt⟩
  · have hle : k' ≤ kmax := Finset.le_max' ks k' (Finset.mem_image.mpr ⟨(k', m'), hmem', rfl⟩)
    omega
  · have hle : m' ≤ mmax := Finset.le_max' ms m' (Finset.mem_image.mpr ⟨(k', m'), Finset.mem_filter.mpr ⟨hmem', hk0⟩, rfl⟩)
    omega

lemma mulDPoly_ne_zero (x y : DPoly)
    (hx : ¬ (x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0))
    (hy : ¬ (y.a = 0 ∧ y.b = 0 ∧ y.c = 0 ∧ y.d = 0)) :
    ¬ ((mulDPoly x y).a = 0 ∧ (mulDPoly x y).b = 0 ∧ (mulDPoly x y).c = 0 ∧ (mulDPoly x y).d = 0) := by
  obtain ⟨kx, mx, hxe, hxmax⟩ := exists_lex_max_DPoly x hx
  obtain ⟨ky, my, hye, hymax⟩ := exists_lex_max_DPoly y hy
  intro hzero
  have h0 : coeffF0 (mulDPoly x y) (kx + ky) (mx + my) = 0 := (coeffF0_eq_zero_iff _).mpr hzero _ _
  rw [coeffF0_mulDPoly] at h0
  have hsum : ∑ k1 ∈ Finset.range (kx + ky + 1), ∑ m1 ∈ Finset.range (mx + my + 1),
      twistF0 (kx + ky - k1) (mx + my - m1) (coeffF0 x k1 m1) * coeffF0 y (kx + ky - k1) (mx + my - m1) =
      twistF0 ky my (coeffF0 x kx mx) * coeffF0 y ky my := by
    rw [Finset.sum_eq_single kx]
    · rw [Finset.sum_eq_single mx]
      · simp
      · intro m1 hm1 hne
        rw [Finset.mem_range] at hm1
        by_cases hlt : mx < m1
        · rw [hxmax kx m1 (Or.inr ⟨rfl, hlt⟩)]
          have : twistF0 (kx + ky - kx) (mx + my - m1) 0 = 0 := by apply F0.ext <;> simp [twistF0, twistRat]
          rw [this, zero_mul]
        · have hgt : my < mx + my - m1 := by omega
          rw [show kx + ky - kx = ky by omega, hymax ky (mx + my - m1) (Or.inr ⟨rfl, hgt⟩), mul_zero]
      · intro hm; simp at hm
    · intro k1 hk1 hne
      rw [Finset.mem_range] at hk1
      apply Finset.sum_eq_zero; intro m1 _
      by_cases hlt : kx < k1
      · rw [hxmax k1 m1 (Or.inl hlt)]
        have : twistF0 (kx + ky - k1) (mx + my - m1) 0 = 0 := by apply F0.ext <;> simp [twistF0, twistRat]
        rw [this, zero_mul]
      · have hgt : ky < kx + ky - k1 := by omega
        rw [hymax (kx + ky - k1) (mx + my - m1) (Or.inl hgt), mul_zero]
    · intro hk; simp at hk
  rw [hsum] at h0
  exact F0_mul_ne_zero (twistF0_ne_zero ky my hxe) hye h0

noncomputable def embedDPoly (x : DPoly) : D :=
  ⟨⟨algebraMap Poly3 K x.a⟩, ⟨algebraMap Poly3 K x.b⟩, ⟨algebraMap Poly3 K x.c⟩, ⟨algebraMap Poly3 K x.d⟩⟩

lemma embedDPoly_mul (x y : DPoly) : embedDPoly (mulDPoly x y) = embedDPoly x * embedDPoly y := by
  apply D.ext <;>
  · apply L.ext
    change algebraMap Poly3 K _ = _
    simp only [mulDPoly, embedDPoly, B1p, B2p, B1, B2, vL, D.mul_a, D.mul_b, D.mul_c, D.mul_d,
      L.val_add, L.val_mul, L.val_pow, L.val_one, sigL, tauL, stL,
      AlgEquiv.coe_mk, Equiv.coe_fn_mk, AlgEquiv.trans_apply,
      sigK_algebraMap, tauK_algebraMap, map_add, map_mul, map_pow, map_one]

lemma exists_clear_denom_D (x : D) : ∃ (k : K) (xp : DPoly), k ≠ 0 ∧ k • x = embedDPoly xp := by
  rcases IsFractionRing.div_surjective (A := Poly3) x.a.val with ⟨pa, qa, hqa, hxa⟩
  rcases IsFractionRing.div_surjective (A := Poly3) x.b.val with ⟨pb, qb, hqb, hxb⟩
  rcases IsFractionRing.div_surjective (A := Poly3) x.c.val with ⟨pc, qc, hqc, hxc⟩
  rcases IsFractionRing.div_surjective (A := Poly3) x.d.val with ⟨pd, qd, hqd, hxd⟩
  have hqa0 : qa ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqa
  have hqb0 : qb ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqb
  have hqc0 : qc ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqc
  have hqd0 : qd ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqd
  let q : Poly3 := qa * qb * qc * qd
  have hq0 : q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqa0 hqb0) hqc0) hqd0
  let q' : Poly3 := sig_poly q * tau_poly q * sig_poly (tau_poly q)
  have hq'0 : q' ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact fun h => hq0 (sig_poly_injective (by simpa using h))
    · exact fun h => hq0 (tau_poly_injective (by simpa using h))
    · exact fun h => hq0 (tau_poly_injective (sig_poly_injective (by simpa using h)))
  let Q : Poly3 := q * q'
  have hQ0 : Q ≠ 0 := mul_ne_zero hq0 hq'0
  have hQ_sig : sig_poly Q = Q := by
    change sig_poly (q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))) = _
    simp only [map_mul, sig_poly_sig]; ring
  have hQ_tau : tau_poly Q = Q := by
    change tau_poly (q * (sig_poly q * tau_poly q * sig_poly (tau_poly q))) = _
    simp only [map_mul, tau_poly_tau]
    rw [← sig_poly_tau, ← sig_poly_tau, tau_poly_tau]; ring
  obtain ⟨Q0, hQ0'⟩ := poly_mem_KtoL_of_fixed Q hQ_sig hQ_tau
  have hQ0ne : Q0 ≠ 0 := by intro h; apply hQ0; rw [← hQ0', h, map_zero]
  refine ⟨algebraMap Poly3 K Q0,
    ⟨pa * (qb * qc * qd * q'), pb * (qa * qc * qd * q'), pc * (qa * qb * qd * q'), pd * (qa * qb * qc * q')⟩,
    (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hQ0ne, ?_⟩
  have hQK : (algebraMap K L (algebraMap Poly3 K Q0)).val = algebraMap Poly3 K Q := by
    change (KtoL_hom (algebraMap Poly3 K Q0)).val = _
    rw [KtoL_hom_algebraMap, hQ0']
  apply D.ext
  · apply L.ext
    change (algebraMap K L (algebraMap Poly3 K Q0)).val * x.a.val = algebraMap Poly3 K (pa * (qb * qc * qd * q'))
    rw [hQK, ← hxa]
    have hqaK : algebraMap Poly3 K qa ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hqa0
    have : Q = qa * (qb * qc * qd * q') := by dsimp only [Q, q]; ring
    rw [this, map_mul, map_mul]; field_simp [hqaK]; simp only [map_mul]; ring
  · apply L.ext
    change (algebraMap K L (algebraMap Poly3 K Q0)).val * x.b.val = algebraMap Poly3 K (pb * (qa * qc * qd * q'))
    rw [hQK, ← hxb]
    have hqbK : algebraMap Poly3 K qb ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hqb0
    have : Q = qb * (qa * qc * qd * q') := by dsimp only [Q, q]; ring
    rw [this, map_mul, map_mul]; field_simp [hqbK]; simp only [map_mul]; ring
  · apply L.ext
    change (algebraMap K L (algebraMap Poly3 K Q0)).val * x.c.val = algebraMap Poly3 K (pc * (qa * qb * qd * q'))
    rw [hQK, ← hxc]
    have hqcK : algebraMap Poly3 K qc ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hqc0
    have : Q = qc * (qa * qb * qd * q') := by dsimp only [Q, q]; ring
    rw [this, map_mul, map_mul]; field_simp [hqcK]; simp only [map_mul]; ring
  · apply L.ext
    change (algebraMap K L (algebraMap Poly3 K Q0)).val * x.d.val = algebraMap Poly3 K (pd * (qa * qb * qc * q'))
    rw [hQK, ← hxd]
    have hqdK : algebraMap Poly3 K qd ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hqd0
    have : Q = qd * (qa * qb * qc * q') := by dsimp only [Q, q]; ring
    rw [this, map_mul, map_mul]; field_simp [hqdK]; simp only [map_mul]; ring

lemma D_mul_ne_zero {x y : D} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  obtain ⟨kx, xp, hkx, hxeq⟩ := exists_clear_denom_D x
  obtain ⟨ky, yp, hky, hyeq⟩ := exists_clear_denom_D y
  have hxp : ¬ (xp.a = 0 ∧ xp.b = 0 ∧ xp.c = 0 ∧ xp.d = 0) := by
    rintro ⟨ha, hb, hc, hd⟩
    have h0 : kx • x = 0 := by
      rw [hxeq]; apply D.ext <;> apply L.ext <;> simp [embedDPoly, ha, hb, hc, hd]
    have : x = 0 := by
      have := congrArg (kx⁻¹ • ·) h0
      simpa [smul_smul, inv_mul_cancel₀ hkx] using this
    exact hx this
  have hyp : ¬ (yp.a = 0 ∧ yp.b = 0 ∧ yp.c = 0 ∧ yp.d = 0) := by
    rintro ⟨ha, hb, hc, hd⟩
    have h0 : ky • y = 0 := by
      rw [hyeq]; apply D.ext <;> apply L.ext <;> simp [embedDPoly, ha, hb, hc, hd]
    have : y = 0 := by
      have := congrArg (ky⁻¹ • ·) h0
      simpa [smul_smul, inv_mul_cancel₀ hky] using this
    exact hy this
  have hprod0 : embedDPoly (mulDPoly xp yp) = 0 := by
    rw [embedDPoly_mul, ← hxeq, ← hyeq, smul_mul_smul_comm, hxy, smul_zero]
  have hmp := mulDPoly_ne_zero xp yp hxp hyp
  apply hmp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact IsFractionRing.injective Poly3 K (by rw [map_zero]; exact congrArg (fun z : D => z.a.val) hprod0)
  · exact IsFractionRing.injective Poly3 K (by rw [map_zero]; exact congrArg (fun z : D => z.b.val) hprod0)
  · exact IsFractionRing.injective Poly3 K (by rw [map_zero]; exact congrArg (fun z : D => z.c.val) hprod0)
  · exact IsFractionRing.injective Poly3 K (by rw [map_zero]; exact congrArg (fun z : D => z.d.val) hprod0)

lemma D_exists_inv (x : D) (hx : x ≠ 0) : ∃ y : D, x * y = 1 ∧ y * x = 1 := by
  let f : D →ₗ[K] D :=
    { toFun := fun y => x * y
      map_add' := fun y z => mul_add x y z
      map_smul' := fun k y => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [Algebra.commutes k y, ← mul_assoc, Algebra.commutes k (x * y)] }
  have hfinj : Function.Injective f := by
    intro y z hyz
    have h0 : x * (y - z) = 0 := by rw [mul_sub, sub_eq_zero]; exact hyz
    by_contra hne
    exact D_mul_ne_zero hx (sub_ne_zero.mpr hne) h0
  have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
  obtain ⟨y, hy⟩ := hfsurj 1
  have hxy : x * y = 1 := hy
  have hyx : y * x = 1 := by
    have h1 : x * (y * x - 1) = 0 := by rw [mul_sub, ← mul_assoc, hxy, one_mul, mul_one, sub_self]
    by_contra hne
    exact D_mul_ne_zero hx (sub_ne_zero.mpr hne) h1
  exact ⟨y, hxy, hyx⟩

instance : DivisionRing D := by
  classical
  exact
    { (inferInstance : Ring D) with
      inv := fun x => if h : x = 0 then 0 else Classical.choose (D_exists_inv x h)
      exists_pair_ne := ⟨0, 1, fun h => by
        have := congrArg D.a h; simp at this⟩
      mul_inv_cancel := fun x hx => by
        simp only [dif_neg hx]
        exact (Classical.choose_spec (D_exists_inv x hx)).1
      inv_zero := dif_pos rfl
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

-- Section 5: ι : L →ₐ[K] D, HasGeneratingSquares ι, Ks, L0, ι0, IsBiquadratic K L0, ¬ HasGeneratingSquares ι0

def ιL : L →ₐ[K] D where
  toFun x := ⟨x, 0, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by apply D.ext <;> simp
  map_zero' := rfl
  map_add' x y := by apply D.ext <;> simp
  commutes' _ := rfl

lemma B1_ne_zero : B1 ≠ 0 := by
  intro h
  have h1 : algebraMap Poly3 K (MvPolynomial.X 1 ^ 4 + 1) = algebraMap Poly3 K 0 := by
    rw [map_zero]
    have hv : B1.val = algebraMap Poly3 K (MvPolynomial.X 1 ^ 4 + 1) := by
      simp [B1, vL]
    rw [← hv, h, L.val_zero]
  have h2 := IsFractionRing.injective Poly3 K h1
  have h3 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h2
  simp at h3

lemma B2_ne_zero : B2 ≠ 0 := mul_ne_zero vL_ne_zero B1_ne_zero

lemma sL_add_tL_add_one_ne_zero : sL + 1 + tL ≠ 0 := by
  intro h
  have h1 : algebraMap Poly3 K (MvPolynomial.X 2 + 1 + MvPolynomial.X 0) = algebraMap Poly3 K 0 := by
    rw [map_zero]
    have hv : (sL + 1 + tL).val = algebraMap Poly3 K (MvPolynomial.X 2 + 1 + MvPolynomial.X 0) := by
      simp [sL, tL]
    rw [← hv, h, L.val_zero]
  have h2 := IsFractionRing.injective Poly3 K h1
  have h3 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h2
  simp at h3

lemma hasGenSq_L :
    ∃ (u : (L ≃ₐ[K] L) → Dˣ) (b : (L ≃ₐ[K] L) → L),
      u 1 = 1 ∧
      (∀ σ x, (u σ : D) * ιL x = ιL (σ x) * (u σ : D)) ∧
      (∀ σ, (u σ : D) ^ 2 = ιL (b σ)) ∧
      IntermediateField.adjoin ℂ (Set.range b) = ⊤ := by
  classical
  have hsig_ne1 : sigL ≠ 1 := by
    intro h
    have h1 := AlgEquiv.congr_fun h tL
    rw [sigL_tL, AlgEquiv.one_apply] at h1
    exact tL_ne_zero (by linear_combination -h1 / 2)
  have htau_ne1 : tauL ≠ 1 := by
    intro h
    have h1 := AlgEquiv.congr_fun h sL
    rw [tauL_sL, AlgEquiv.one_apply] at h1
    exact sL_ne_zero (by linear_combination -h1 / 2)
  have hst_ne1 : stL ≠ 1 := by
    intro h
    have h1 := AlgEquiv.congr_fun h tL
    rw [stL_tL, AlgEquiv.one_apply] at h1
    exact tL_ne_zero (by linear_combination -h1 / 2)
  have htau_nesig : tauL ≠ sigL := by
    intro h
    have h1 := AlgEquiv.congr_fun h tL
    rw [tauL_tL, sigL_tL] at h1
    exact tL_ne_zero (by linear_combination h1 / 2)
  have hst_nesig : stL ≠ sigL := by
    intro h
    have h1 := AlgEquiv.congr_fun h sL
    rw [stL_sL, sigL_sL] at h1
    exact sL_ne_zero (by linear_combination -h1 / 2)
  have hst_netau : stL ≠ tauL := by
    intro h
    have h1 := AlgEquiv.congr_fun h tL
    rw [stL_tL, tauL_tL] at h1
    exact tL_ne_zero (by linear_combination -h1 / 2)
  let uSig : D := ⟨0, sL + 1 + tL, 0, 0⟩
  let uTau : D := ⟨0, 0, tL + 1 + sL, 0⟩
  let uSt : D := ⟨0, 0, 0, B1⁻¹⟩
  have huSig_ne : uSig ≠ 0 := fun h => sL_add_tL_add_one_ne_zero (congrArg D.b h)
  have huTau_ne : uTau ≠ 0 := fun h => sL_add_tL_add_one_ne_zero (by
    have := congrArg D.c h; dsimp [uTau] at this; linear_combination this)
  have huSt_ne : uSt ≠ 0 := fun h => inv_ne_zero B1_ne_zero (congrArg D.d h)
  let u : (L ≃ₐ[K] L) → Dˣ := fun g =>
    if g = 1 then 1
    else if g = sigL then Units.mk0 uSig huSig_ne
    else if g = tauL then Units.mk0 uTau huTau_ne
    else Units.mk0 uSt huSt_ne
  let b : (L ≃ₐ[K] L) → L := fun g =>
    if g = 1 then 1
    else if g = sigL then ((sL + 1) ^ 2 - tL ^ 2) * B1
    else if g = tauL then ((tL + 1) ^ 2 - sL ^ 2) * B2
    else vL
  refine ⟨u, b, ?_, ?_, ?_, ?_⟩
  · simp [u]
  · intro g x
    rcases aut_L_cases g with rfl | rfl | rfl | rfl
    · simp [u]
    · simp only [u, if_neg hsig_ne1, ↓reduceIte, Units.val_mk0]
      apply D.ext <;> simp [uSig, ιL] <;> ring
    · simp only [u, if_neg htau_ne1, if_neg htau_nesig, ↓reduceIte, Units.val_mk0]
      apply D.ext <;> simp [uTau, ιL] <;> ring
    · simp only [u, if_neg hst_ne1, if_neg hst_nesig, if_neg hst_netau, ↓reduceIte, Units.val_mk0]
      apply D.ext <;> simp [uSt, ιL] <;> ring
  · intro g
    rcases aut_L_cases g with rfl | rfl | rfl | rfl
    · simp [u, b, ιL]; rfl
    · simp only [u, b, if_neg hsig_ne1, ↓reduceIte, Units.val_mk0, sq]
      apply D.ext
      · simp only [D.mul_a, uSig, ιL, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, zero_mul, zero_add, add_zero, map_add, map_one, sigL_sL, sigL_tL]
        ring
      · simp [uSig, ιL]
      · simp [uSig, ιL]
      · simp [uSig, ιL]
    · simp only [u, b, if_neg htau_ne1, if_neg htau_nesig, ↓reduceIte, Units.val_mk0, sq]
      apply D.ext
      · simp only [D.mul_a, uTau, ιL, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, zero_mul, zero_add, add_zero, map_add, map_one, tauL_sL, tauL_tL]
        ring
      · simp [uTau, ιL]
      · simp [uTau, ιL]
      · simp [uTau, ιL]
    · simp only [u, b, if_neg hst_ne1, if_neg hst_nesig, if_neg hst_netau, ↓reduceIte, Units.val_mk0, sq]
      apply D.ext
      · simp only [D.mul_a, uSt, ιL, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, zero_mul, zero_add, add_zero, map_inv₀, stL_B1]
        have hB2eq : B2 = vL * B1 := rfl
        rw [hB2eq]
        field_simp [B1_ne_zero]
      · simp [uSt, ιL]
      · simp [uSt, ιL]
      · simp [uSt, ιL]
  · set E : IntermediateField ℂ L := IntermediateField.adjoin ℂ (Set.range b)
    have hmem_st : vL ∈ E := by
      have : b stL = vL := by simp [b, hst_ne1, hst_nesig, hst_netau]
      rw [← this]
      exact IntermediateField.subset_adjoin ℂ (Set.range b) ⟨stL, rfl⟩
    have hmem_sig : ((sL + 1) ^ 2 - tL ^ 2) * B1 ∈ E := by
      have : b sigL = ((sL + 1) ^ 2 - tL ^ 2) * B1 := by simp [b, hsig_ne1]
      rw [← this]
      exact IntermediateField.subset_adjoin ℂ (Set.range b) ⟨sigL, rfl⟩
    have hmem_tau : ((tL + 1) ^ 2 - sL ^ 2) * B2 ∈ E := by
      have : b tauL = ((tL + 1) ^ 2 - sL ^ 2) * B2 := by simp [b, htau_ne1, htau_nesig]
      rw [← this]
      exact IntermediateField.subset_adjoin ℂ (Set.range b) ⟨tauL, rfl⟩
    have hmem_B1 : B1 ∈ E := by
      dsimp only [B1]; exact E.add_mem (E.pow_mem hmem_st 4) E.one_mem
    have hmem_B2 : B2 ∈ E := by
      dsimp only [B2]; exact E.mul_mem hmem_st hmem_B1
    set P : L := (sL + 1) ^ 2 - tL ^ 2
    set R : L := (tL + 1) ^ 2 - sL ^ 2
    have hmem_P : P ∈ E := by
      have : P = (P * B1) / B1 := by field_simp [B1_ne_zero]
      rw [this]; exact E.div_mem hmem_sig hmem_B1
    have hmem_R : R ∈ E := by
      have : R = (R * B2) / B2 := by field_simp [B2_ne_zero]
      rw [this]; exact E.div_mem hmem_tau hmem_B2
    have hPR_ne : P + R ≠ 0 := by
      have h1 : P + R = 2 * (sL + 1 + tL) := by dsimp only [P, R]; ring
      rw [h1]
      exact mul_ne_zero (by norm_num) sL_add_tL_add_one_ne_zero
    have hmem_sum : sL + tL ∈ E := by
      have h1 : sL + tL = (P + R - 2) / 2 := by dsimp only [P, R]; ring
      rw [h1]
      exact E.div_mem (E.sub_mem (E.add_mem hmem_P hmem_R) (E.natCast_mem 2)) (E.natCast_mem 2)
    have hmem_diff : sL - tL ∈ E := by
      have h1 : sL - tL = (P - R) / (P + R) := by
        field_simp [hPR_ne]; dsimp only [P, R]; ring
      rw [h1]
      exact E.div_mem (E.sub_mem hmem_P hmem_R) (E.add_mem hmem_P hmem_R)
    have hmem_sL : sL ∈ E := by
      have h1 : sL = ((sL + tL) + (sL - tL)) / 2 := by ring
      rw [h1]; exact E.div_mem (E.add_mem hmem_sum hmem_diff) (E.natCast_mem 2)
    have hmem_tL : tL ∈ E := by
      have h1 : tL = ((sL + tL) - (sL - tL)) / 2 := by ring
      rw [h1]; exact E.div_mem (E.sub_mem hmem_sum hmem_diff) (E.natCast_mem 2)
    rw [eq_top_iff]
    intro x _
    rcases IsFractionRing.div_surjective (A := Poly3) x.val with ⟨p, q, _, hxq⟩
    have hpoly : ∀ r : Poly3, (⟨algebraMap Poly3 K r⟩ : L) ∈ E := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have : (⟨algebraMap Poly3 K (MvPolynomial.C c)⟩ : L) = algebraMap ℂ L c := by
          apply L.ext; rfl
        rw [this]; exact E.algebraMap_mem c
      | add p q ihp ihq =>
        have : (⟨algebraMap Poly3 K (p + q)⟩ : L) = ⟨algebraMap Poly3 K p⟩ + ⟨algebraMap Poly3 K q⟩ := by
          apply L.ext; simp
        rw [this]; exact E.add_mem ihp ihq
      | mul_X p i ihp =>
        have : (⟨algebraMap Poly3 K (p * MvPolynomial.X i)⟩ : L) =
            ⟨algebraMap Poly3 K p⟩ * ⟨algebraMap Poly3 K (MvPolynomial.X i)⟩ := by
          apply L.ext; simp
        rw [this]; apply E.mul_mem ihp
        match i with
        | 0 => exact hmem_tL
        | 1 => exact hmem_st
        | 2 => exact hmem_sL
    have hx_eq : x = (⟨algebraMap Poly3 K p⟩ : L) / ⟨algebraMap Poly3 K q⟩ := by
      apply L.ext; exact hxq.symm
    rw [hx_eq]
    exact E.div_mem (hpoly p) (hpoly q)

-- Intermediate field Ks = K(s) = C(x0, v, s) and biquadratic field L0 = Ks(sqrt(v^4 + 1))

structure Ks where
  val : K

lemma Ks.ext {x y : Ks} (h : x.val = y.val) : x = y := by cases x; cases y; congr

def Ks.equivK : Ks ≃ K where
  toFun := Ks.val
  invFun := Ks.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Field Ks := Ks.equivK.field

@[simp] lemma Ks.val_zero : (0 : Ks).val = 0 := rfl
@[simp] lemma Ks.val_one : (1 : Ks).val = 1 := rfl
@[simp] lemma Ks.val_add (x y : Ks) : (x + y).val = x.val + y.val := rfl
@[simp] lemma Ks.val_mul (x y : Ks) : (x * y).val = x.val * y.val := rfl
@[simp] lemma Ks.val_neg (x : Ks) : (-x).val = -x.val := rfl
@[simp] lemma Ks.val_sub (x y : Ks) : (x - y).val = x.val - y.val := rfl
@[simp] lemma Ks.val_inv (x : Ks) : (x⁻¹).val = x.val⁻¹ := rfl
@[simp] lemma Ks.val_div (x y : Ks) : (x / y).val = x.val / y.val := rfl
@[simp] lemma Ks.val_pow (x : Ks) (n : ℕ) : (x ^ n).val = x.val ^ n := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ, ih]

instance : CharZero Ks :=
  ⟨fun m n h => by
    have hcast : ∀ k : ℕ, (k : Ks).val = (k : K) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, Ks.val_add, Ks.val_one, ih]
    exact Nat.cast_injective (by rw [← hcast m, ← hcast n, h])⟩

def Ks.ringEquivK : Ks ≃+* K where
  toEquiv := Ks.equivK
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance : Algebra ℂ Ks :=
  (Ks.ringEquivK.symm.toRingHom.comp (algebraMap ℂ K)).toAlgebra

@[simp] lemma Ks.val_algebraMap_C (c : ℂ) : (algebraMap ℂ Ks c).val = algebraMap ℂ K c := rfl

def double2 : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm ![d 0, d 1, 2 * d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp <;> ring

lemma double2_apply_0 (d : Fin 3 →₀ ℕ) : double2 d 0 = d 0 := by simp [double2]
lemma double2_apply_1 (d : Fin 3 →₀ ℕ) : double2 d 1 = d 1 := by simp [double2]
lemma double2_apply_2 (d : Fin 3 →₀ ℕ) : double2 d 2 = 2 * d 2 := by simp [double2]

lemma double2_injective : Function.Injective double2 := by
  intro d e h; ext i
  match i with
  | 0 => have h0 := congrFun (congrArg DFunLike.coe h) 0; rwa [double2_apply_0, double2_apply_0] at h0
  | 1 => have h1 := congrFun (congrArg DFunLike.coe h) 1; rwa [double2_apply_1, double2_apply_1] at h1
  | 2 => have h2 := congrFun (congrArg DFunLike.coe h) 2; rw [double2_apply_2, double2_apply_2] at h2; omega

def double0 : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm ![2 * d 0, d 1, d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp <;> ring

lemma double0_apply_0 (d : Fin 3 →₀ ℕ) : double0 d 0 = 2 * d 0 := by simp [double0]
lemma double0_apply_1 (d : Fin 3 →₀ ℕ) : double0 d 1 = d 1 := by simp [double0]
lemma double0_apply_2 (d : Fin 3 →₀ ℕ) : double0 d 2 = d 2 := by simp [double0]

lemma double0_injective : Function.Injective double0 := by
  intro d e h; ext i
  match i with
  | 0 => have h0 := congrFun (congrArg DFunLike.coe h) 0; rw [double0_apply_0, double0_apply_0] at h0; omega
  | 1 => have h1 := congrFun (congrArg DFunLike.coe h) 1; rwa [double0_apply_1, double0_apply_1] at h1
  | 2 => have h2 := congrFun (congrArg DFunLike.coe h) 2; rwa [double0_apply_2, double0_apply_2] at h2

def KtoKs_poly : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 ^ 2]

def KsToL_poly : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1, MvPolynomial.X 2]

lemma KtoKs_poly_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    KtoKs_poly (MvPolynomial.monomial d c) = MvPolynomial.monomial (double2 d) c := by
  rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl,
    AlgHom.commutes, map_finsuppProd]
  simp_rw [map_pow]
  have h1 : d.prod (fun i k => KtoKs_poly (MvPolynomial.X i) ^ k) =
      MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (2 * d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [KtoKs_poly, ← pow_mul]
  have h2 : (double2 d).prod (fun i k => (MvPolynomial.X i : Poly3) ^ k) =
      MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (2 * d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [double2_apply_0, double2_apply_1, double2_apply_2]
  rw [MvPolynomial.monomial_eq, h1, h2]; rfl

lemma KtoKs_poly_inj : Function.Injective KtoKs_poly := by
  have hcoeff : ∀ (p : Poly3) (d : Fin 3 →₀ ℕ), (KtoKs_poly p).coeff (double2 d) = p.coeff d := by
    intro p d; induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [KtoKs_poly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : e = d
      · subst h; simp
      · have h' : double2 e ≠ double2 d := fun heq => h (double2_injective heq)
        simp [h, h']
    | add p q ihp ihq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
  intro p q h; ext d; rw [← hcoeff p d, ← hcoeff q d, h]

lemma KsToL_poly_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    KsToL_poly (MvPolynomial.monomial d c) = MvPolynomial.monomial (double0 d) c := by
  rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl,
    AlgHom.commutes, map_finsuppProd]
  simp_rw [map_pow]
  have h1 : d.prod (fun i k => KsToL_poly (MvPolynomial.X i) ^ k) =
      MvPolynomial.X 0 ^ (2 * d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [KsToL_poly, ← pow_mul]
  have h2 : (double0 d).prod (fun i k => (MvPolynomial.X i : Poly3) ^ k) =
      MvPolynomial.X 0 ^ (2 * d 0) * MvPolynomial.X 1 ^ (d 1) * MvPolynomial.X 2 ^ (d 2) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [double0_apply_0, double0_apply_1, double0_apply_2]
  rw [MvPolynomial.monomial_eq, h1, h2]; rfl

lemma KsToL_poly_inj : Function.Injective KsToL_poly := by
  have hcoeff : ∀ (p : Poly3) (d : Fin 3 →₀ ℕ), (KsToL_poly p).coeff (double0 d) = p.coeff d := by
    intro p d; induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [KsToL_poly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : e = d
      · subst h; simp
      · have h' : double0 e ≠ double0 d := fun heq => h (double0_injective heq)
        simp [h, h']
    | add p q ihp ihq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
  intro p q h; ext d; rw [← hcoeff p d, ← hcoeff q d, h]

lemma KsToL_comp_KtoKs : KsToL_poly.comp KtoKs_poly = KtoL_poly := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [KsToL_poly, KtoKs_poly, KtoL_poly]

lemma sig_poly_comp_KsToL : sig_poly.comp KsToL_poly = KsToL_poly := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sig_poly, KsToL_poly]

lemma tau_poly_comp_KtoKs : tau_poly.comp KtoKs_poly = KtoKs_poly := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [tau_poly, KtoKs_poly]

def KtoKs_poly_to_Ks : Poly3 →ₐ[ℂ] Ks where
  toRingHom := Ks.ringEquivK.symm.toRingHom.comp ((algebraMap Poly3 K).comp KtoKs_poly.toRingHom)
  commutes' c := by
    apply Ks.ext
    change (algebraMap Poly3 K) (KtoKs_poly (MvPolynomial.C c)) = algebraMap ℂ K c
    rw [show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl, AlgHom.commutes]; rfl

lemma KtoKs_poly_to_Ks_inj : Function.Injective KtoKs_poly_to_Ks :=
  Ks.ringEquivK.symm.injective.comp ((IsFractionRing.injective Poly3 K).comp KtoKs_poly_inj)

def KtoKs_hom : K →ₐ[ℂ] Ks :=
  IsFractionRing.liftAlgHom (K := K) (g := KtoKs_poly_to_Ks) KtoKs_poly_to_Ks_inj

lemma KtoKs_hom_algebraMap (p : Poly3) :
    (KtoKs_hom (algebraMap Poly3 K p)).val = algebraMap Poly3 K (KtoKs_poly p) :=
  congrArg Ks.val (liftAlgHom_apply_algebraMap (K' := K) KtoKs_poly_to_Ks KtoKs_poly_to_Ks_inj p)

instance : Algebra K Ks := KtoKs_hom.toRingHom.toAlgebra

instance : IsScalarTower ℂ K Ks :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ Ks c = KtoKs_hom (algebraMap ℂ K c); rw [AlgHom.commutes]

def KsToL_poly_to_L : Poly3 →ₐ[ℂ] L where
  toRingHom := L.ringEquivK.symm.toRingHom.comp ((algebraMap Poly3 K).comp KsToL_poly.toRingHom)
  commutes' c := by
    apply L.ext
    change (algebraMap Poly3 K) (KsToL_poly (MvPolynomial.C c)) = algebraMap ℂ K c
    rw [show MvPolynomial.C c = algebraMap ℂ Poly3 c from rfl, AlgHom.commutes]; rfl

lemma KsToL_poly_to_L_inj : Function.Injective KsToL_poly_to_L :=
  L.ringEquivK.symm.injective.comp ((IsFractionRing.injective Poly3 K).comp KsToL_poly_inj)

def KsToL_K : K →ₐ[ℂ] L :=
  IsFractionRing.liftAlgHom (K := K) (g := KsToL_poly_to_L) KsToL_poly_to_L_inj

lemma KsToL_K_algebraMap (p : Poly3) :
    (KsToL_K (algebraMap Poly3 K p)).val = algebraMap Poly3 K (KsToL_poly p) :=
  congrArg L.val (liftAlgHom_apply_algebraMap (K' := K) KsToL_poly_to_L KsToL_poly_to_L_inj p)

def KsToL_hom : Ks →ₐ[K] L where
  toFun x := KsToL_K x.val
  map_one' := map_one KsToL_K
  map_mul' x y := map_mul KsToL_K x.val y.val
  map_zero' := map_zero KsToL_K
  map_add' x y := map_add KsToL_K x.val y.val
  commutes' k := by
    rcases IsFractionRing.div_surjective (A := Poly3) k with ⟨p, q, _, rfl⟩
    apply L.ext
    change (KsToL_K (KtoKs_hom (algebraMap Poly3 K p / algebraMap Poly3 K q)).val).val =
      (KtoL_hom (algebraMap Poly3 K p / algebraMap Poly3 K q)).val
    rw [map_div₀, map_div₀, Ks.val_div, L.val_div, KtoKs_hom_algebraMap, KtoKs_hom_algebraMap,
      KtoL_hom_algebraMap, KtoL_hom_algebraMap, map_div₀, L.val_div,
      KsToL_K_algebraMap, KsToL_K_algebraMap]
    have hp : KsToL_poly (KtoKs_poly p) = KtoL_poly p := AlgHom.congr_fun KsToL_comp_KtoKs p
    have hq : KsToL_poly (KtoKs_poly q) = KtoL_poly q := AlgHom.congr_fun KsToL_comp_KtoKs q
    rw [hp, hq]

lemma sigL_KsToL (x : Ks) : sigL (KsToL_hom x) = KsToL_hom x := by
  rcases IsFractionRing.div_surjective (A := Poly3) x.val with ⟨p, q, _, hxq⟩
  apply L.ext
  change sigK_hom (KsToL_K x.val).val = (KsToL_K x.val).val
  rw [← hxq, map_div₀, L.val_div, KsToL_K_algebraMap, KsToL_K_algebraMap,
    map_div₀, sigK_algebraMap, sigK_algebraMap]
  have hp : sig_poly (KsToL_poly p) = KsToL_poly p := AlgHom.congr_fun sig_poly_comp_KsToL p
  have hq : sig_poly (KsToL_poly q) = KsToL_poly q := AlgHom.congr_fun sig_poly_comp_KsToL q
  rw [hp, hq]

def vKs : Ks := ⟨algebraMap Poly3 K (MvPolynomial.X 1)⟩
def sKs : Ks := ⟨algebraMap Poly3 K (MvPolynomial.X 2)⟩
def B1Ks : Ks := vKs ^ 4 + 1

lemma KsToL_vKs : KsToL_hom vKs = vL := by
  apply L.ext; change (KsToL_K (algebraMap Poly3 K (MvPolynomial.X 1))).val = _
  rw [KsToL_K_algebraMap]; simp [KsToL_poly, vL]

lemma KsToL_B1Ks : KsToL_hom B1Ks = B1 := by
  simp only [B1Ks, B1, map_add, map_pow, map_one, KsToL_vKs]

lemma sKs_ne_zero : sKs ≠ 0 := by
  intro h; have h1 : algebraMap Poly3 K (MvPolynomial.X 2) = algebraMap Poly3 K 0 := by
    rw [map_zero]; exact congrArg Ks.val h
  exact MvPolynomial.X_ne_zero 2 (IsFractionRing.injective Poly3 K h1)

lemma vKs_not_const (c : ℂ) : algebraMap ℂ Ks c ≠ vKs := by
  intro h
  have h1 : algebraMap Poly3 K (MvPolynomial.C c) = algebraMap Poly3 K (MvPolynomial.X 1) := congrArg Ks.val h
  have h2 := IsFractionRing.injective Poly3 K h1
  have e0 := congrArg (MvPolynomial.eval ![0, 0, 0]) h2
  have e1 := congrArg (MvPolynomial.eval ![0, 1, 0]) h2
  simp at e0 e1
  rw [e0] at e1; norm_num at e1

def tauKs : Ks ≃ₐ[K] Ks where
  toFun x := ⟨tauK_hom x.val⟩
  invFun x := ⟨tauK_hom x.val⟩
  left_inv x := Ks.ext (tauK_invol x.val)
  right_inv x := Ks.ext (tauK_invol x.val)
  map_mul' x y := Ks.ext (map_mul tauK_hom x.val y.val)
  map_add' x y := Ks.ext (map_add tauK_hom x.val y.val)
  commutes' k := by
    rcases IsFractionRing.div_surjective (A := Poly3) k with ⟨p, q, _, rfl⟩
    apply Ks.ext
    change tauK_hom (KtoKs_hom (algebraMap Poly3 K p / algebraMap Poly3 K q)).val =
      (KtoKs_hom (algebraMap Poly3 K p / algebraMap Poly3 K q)).val
    rw [map_div₀, Ks.val_div, KtoKs_hom_algebraMap, KtoKs_hom_algebraMap,
      map_div₀, tauK_algebraMap, tauK_algebraMap]
    have hp : tau_poly (KtoKs_poly p) = KtoKs_poly p := AlgHom.congr_fun tau_poly_comp_KtoKs p
    have hq : tau_poly (KtoKs_poly q) = KtoKs_poly q := AlgHom.congr_fun tau_poly_comp_KtoKs q
    rw [hp, hq]

lemma tauKs_tauKs (x : Ks) : tauKs (tauKs x) = x := Ks.ext (tauK_invol x.val)
lemma tauKs_vKs : tauKs vKs = vKs := by
  apply Ks.ext; change tauK_hom (algebraMap Poly3 K (MvPolynomial.X 1)) = _
  rw [tauK_algebraMap]; simp [tau_poly, vKs]
lemma tauKs_sKs : tauKs sKs = -sKs := by
  apply Ks.ext; change tauK_hom (algebraMap Poly3 K (MvPolynomial.X 2)) = -algebraMap Poly3 K (MvPolynomial.X 2)
  rw [tauK_algebraMap]; simp [tau_poly]
lemma tauKs_B1Ks : tauKs B1Ks = B1Ks := by simp [B1Ks, tauKs_vKs]

def half2 (d : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2 / 2]

lemma double2_half2 (d : Fin 3 →₀ ℕ) (h2 : d 2 % 2 = 0) : double2 (half2 d) = d := by
  ext i; match i with
  | 0 => rw [double2_apply_0]; simp [half2]
  | 1 => rw [double2_apply_1]; simp [half2]
  | 2 => rw [double2_apply_2]; simp [half2]; omega

lemma poly_mem_KtoKs_of_fixed (p : Poly3) (ht : tau_poly p = p) : ∃ r : Poly3, KtoKs_poly r = p := by
  classical
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (half2 d) (p.coeff d), ?_⟩
  rw [map_sum]
  calc ∑ d ∈ p.support, KtoKs_poly (MvPolynomial.monomial (half2 d) (p.coeff d))
      = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have h2 : d 2 % 2 = 0 := even_of_neg_one_pow_mul hne (by rw [← tau_poly_coeff, ht])
        rw [KtoKs_poly_monomial, double2_half2 d h2]
    _ = p := (MvPolynomial.as_sum p).symm

lemma mem_K_of_fixed_Ks (y : Ks) (ht : tauKs y = y) : ∃ k : K, algebraMap K Ks k = y := by
  rcases IsFractionRing.div_surjective (A := Poly3) y.val with ⟨p, q, hq, hy⟩
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  set q' : Poly3 := tau_poly q
  have hq'0 : q' ≠ 0 := fun h => hq0 (tau_poly_injective (by simpa using h))
  set P : Poly3 := p * q'
  set Q : Poly3 := q * q'
  have hQ0 : Q ≠ 0 := mul_ne_zero hq0 hq'0
  have hQ_tau : tau_poly Q = Q := by
    change tau_poly (q * tau_poly q) = q * tau_poly q
    rw [map_mul, tau_poly_tau]; ring
  have hyPQ : y.val = algebraMap Poly3 K P / algebraMap Poly3 K Q := by
    rw [← hy]
    have hmulP : algebraMap Poly3 K P = algebraMap Poly3 K p * algebraMap Poly3 K q' := map_mul _ p q'
    have hmulQ : algebraMap Poly3 K Q = algebraMap Poly3 K q * algebraMap Poly3 K q' := map_mul _ q q'
    have hq'K : algebraMap Poly3 K q' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hq'0
    rw [hmulP, hmulQ, mul_div_mul_right _ _ hq'K]
  have hQK : algebraMap Poly3 K Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Poly3 K)).mpr hQ0
  have hP_tau : tau_poly P = P := by
    apply IsFractionRing.injective Poly3 K
    have h1 : tauK_hom y.val = y.val := congrArg Ks.val ht
    rw [hyPQ, map_div₀, tauK_algebraMap, tauK_algebraMap, hQ_tau] at h1
    have h2 := congrArg (· * algebraMap Poly3 K Q) h1
    rwa [div_mul_cancel₀ _ hQK, div_mul_cancel₀ _ hQK] at h2
  obtain ⟨P0, hP0⟩ := poly_mem_KtoKs_of_fixed P hP_tau
  obtain ⟨Q0, hQ0'⟩ := poly_mem_KtoKs_of_fixed Q hQ_tau
  refine ⟨algebraMap Poly3 K P0 / algebraMap Poly3 K Q0, ?_⟩
  apply Ks.ext
  change (KtoKs_hom (algebraMap Poly3 K P0 / algebraMap Poly3 K Q0)).val = y.val
  rw [map_div₀, Ks.val_div, KtoKs_hom_algebraMap, KtoKs_hom_algebraMap, hP0, hQ0', hyPQ]

def Ks_basis_hom : (Fin 2 → K) →ₗ[K] Ks where
  toFun f := algebraMap K Ks (f 0) + algebraMap K Ks (f 1) * sKs
  map_add' f g := by simp only [Pi.add_apply, map_add]; ring
  map_smul' k f := by simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring

lemma Ks_basis_hom_bijective : Function.Bijective Ks_basis_hom := by
  constructor
  · intro f g hfg
    have h0 : Ks_basis_hom (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    set d : Fin 2 → K := f - g
    have e0 : algebraMap K Ks (d 0) + algebraMap K Ks (d 1) * sKs = 0 := h0
    have e1 := congrArg tauKs e0
    simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, tauKs_sKs] at e1
    have hd0 : algebraMap K Ks (d 0) = 0 := by
      have h2 : (2 : Ks) * algebraMap K Ks (d 0) = 0 := by linear_combination e0 + e1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hd1 : algebraMap K Ks (d 1) = 0 := by
      have h2 : (2 : Ks) * sKs * algebraMap K Ks (d 1) = 0 := by linear_combination e0 - e1
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) sKs_ne_zero)
    ext i
    have hi : d i = 0 := by
      match i with
      | 0 => exact (algebraMap K Ks).injective (by rw [map_zero]; exact hd0)
      | 1 => exact (algebraMap K Ks).injective (by rw [map_zero]; exact hd1)
    exact sub_eq_zero.mp hi
  · intro x
    set y0 : Ks := (x + tauKs x) / 2
    set y1 : Ks := (x - tauKs x) / (2 * sKs)
    have hy0 : ∃ k0 : K, algebraMap K Ks k0 = y0 := mem_K_of_fixed_Ks y0
      (by simp only [y0, map_div₀, map_add, map_ofNat, tauKs_tauKs]; ring)
    have hy1 : ∃ k1 : K, algebraMap K Ks k1 = y1 := mem_K_of_fixed_Ks y1
      (by simp only [y1, map_div₀, map_sub, map_mul, map_ofNat, tauKs_tauKs, tauKs_sKs]; field_simp [sKs_ne_zero]; ring)
    rcases hy0 with ⟨k0, hk0⟩
    rcases hy1 with ⟨k1, hk1⟩
    refine ⟨![k0, k1], ?_⟩
    change algebraMap K Ks k0 + algebraMap K Ks k1 * sKs = x
    rw [hk0, hk1]; dsimp only [y0, y1]; field_simp [sKs_ne_zero]; ring

def Ks_linearEquiv : (Fin 2 → K) ≃ₗ[K] Ks :=
  LinearEquiv.ofBijective Ks_basis_hom Ks_basis_hom_bijective

instance : FiniteDimensional K Ks := Module.Finite.equiv Ks_linearEquiv

lemma finrank_K_Ks : Module.finrank K Ks = 2 := by
  rw [← LinearEquiv.finrank_eq Ks_linearEquiv, Module.finrank_fin_fun]

-- Field L0 = Ks[sqrt(v^4 + 1)]
structure L0 where
  p : Ks
  q : Ks

lemma L0.ext {x y : L0} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by cases x; cases y; congr

instance : Zero L0 := ⟨⟨0, 0⟩⟩
instance : One L0 := ⟨⟨1, 0⟩⟩
instance : Add L0 := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
instance : Neg L0 := ⟨fun x => ⟨-x.p, -x.q⟩⟩
instance : Sub L0 := ⟨fun x y => ⟨x.p - y.p, x.q - y.q⟩⟩
instance : Mul L0 := ⟨fun x y => ⟨x.p * y.p + x.q * y.q * B1Ks, x.p * y.q + x.q * y.p⟩⟩

@[simp] lemma L0.zero_p : (0 : L0).p = 0 := rfl
@[simp] lemma L0.zero_q : (0 : L0).q = 0 := rfl
@[simp] lemma L0.one_p : (1 : L0).p = 1 := rfl
@[simp] lemma L0.one_q : (1 : L0).q = 0 := rfl
@[simp] lemma L0.add_p (x y : L0) : (x + y).p = x.p + y.p := rfl
@[simp] lemma L0.add_q (x y : L0) : (x + y).q = x.q + y.q := rfl
@[simp] lemma L0.neg_p (x : L0) : (-x).p = -x.p := rfl
@[simp] lemma L0.neg_q (x : L0) : (-x).q = -x.q := rfl
@[simp] lemma L0.sub_p (x y : L0) : (x - y).p = x.p - y.p := rfl
@[simp] lemma L0.sub_q (x y : L0) : (x - y).q = x.q - y.q := rfl
@[simp] lemma L0.mul_p (x y : L0) : (x * y).p = x.p * y.p + x.q * y.q * B1Ks := rfl
@[simp] lemma L0.mul_q (x y : L0) : (x * y).q = x.p * y.q + x.q * y.p := rfl

instance : CommRing L0 where
  add_assoc _ _ _ := by apply L0.ext <;> simp <;> ring
  zero_add _ := by apply L0.ext <;> simp
  add_zero _ := by apply L0.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by apply L0.ext <;> simp <;> ring
  neg_add_cancel _ := by apply L0.ext <;> simp
  add_comm _ _ := by apply L0.ext <;> simp <;> ring
  mul_assoc _ _ _ := by apply L0.ext <;> simp <;> ring
  one_mul _ := by apply L0.ext <;> simp
  mul_one _ := by apply L0.ext <;> simp
  left_distrib _ _ _ := by apply L0.ext <;> simp <;> ring
  right_distrib _ _ _ := by apply L0.ext <;> simp <;> ring
  zero_mul _ := by apply L0.ext <;> simp
  mul_zero _ := by apply L0.ext <;> simp
  mul_comm _ _ := by apply L0.ext <;> simp <;> ring

lemma L0_norm_ne_zero {x : L0} (hx : x ≠ 0) : x.p ^ 2 - B1Ks * x.q ^ 2 ≠ 0 := by
  intro h
  by_cases hq : x.q = 0
  · have hp2 : x.p ^ 2 = 0 := by simpa [hq] using h
    exact hx (L0.ext (eq_zero_of_pow_eq_zero hp2) hq)
  · have heq : ((x.p / x.q).val) ^ 2 = (vKs.val) ^ 4 + 1 := by
      have h1 : (x.p / x.q) ^ 2 = vKs ^ 4 + 1 := by
        field_simp [hq]; dsimp only [B1Ks] at h; linear_combination h
      have h2 := congrArg Ks.val h1
      simpa using h2
    obtain ⟨c, hc⟩ := no_elliptic_mv 3 vKs.val (x.p / x.q).val heq
    exact vKs_not_const c (Ks.ext hc)

instance : Field L0 :=
  { (inferInstance : CommRing L0) with
    inv := fun x =>
      let n := x.p ^ 2 - B1Ks * x.q ^ 2
      ⟨x.p / n, -x.q / n⟩
    exists_pair_ne := ⟨0, 1, fun h => by have := congrArg L0.p h; simp at this⟩
    mul_inv_cancel := fun x hx => by
      have hn : x.p ^ 2 - B1Ks * x.q ^ 2 ≠ 0 := L0_norm_ne_zero hx
      apply L0.ext
      · simp only [L0.mul_p, L0.one_p]; field_simp [hn]; ring
      · simp only [L0.mul_q, L0.one_q]; field_simp [hn]; ring
    inv_zero := by apply L0.ext <;> simp
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

instance : CharZero L0 :=
  ⟨fun m n h => by
    have hcast : ∀ k : ℕ, (k : L0).p = (k : Ks) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, L0.add_p, L0.one_p, ih]
    exact Nat.cast_injective (by rw [← hcast m, ← hcast n, h])⟩

instance : SMul K L0 := ⟨fun k x => ⟨algebraMap K Ks k * x.p, algebraMap K Ks k * x.q⟩⟩
instance : SMul ℂ L0 := ⟨fun c x => ⟨algebraMap ℂ Ks c * x.p, algebraMap ℂ Ks c * x.q⟩⟩

instance : Algebra K L0 where
  algebraMap :=
    { toFun := fun k => ⟨algebraMap K Ks k, 0⟩
      map_one' := by apply L0.ext <;> simp
      map_mul' := fun x y => by apply L0.ext <;> simp
      map_zero' := by apply L0.ext <;> simp
      map_add' := fun x y => by apply L0.ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' k x := by apply L0.ext <;> simp [HSMul.hSMul, SMul.smul]

instance : Algebra ℂ L0 where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ Ks c, 0⟩
      map_one' := by apply L0.ext <;> simp
      map_mul' := fun x y => by apply L0.ext <;> simp
      map_zero' := by apply L0.ext <;> simp
      map_add' := fun x y => by apply L0.ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by apply L0.ext <;> simp [HSMul.hSMul, SMul.smul]

@[simp] lemma L0.algebraMap_K_p (k : K) : (algebraMap K L0 k).p = algebraMap K Ks k := rfl
@[simp] lemma L0.algebraMap_K_q (k : K) : (algebraMap K L0 k).q = 0 := rfl
@[simp] lemma L0.algebraMap_C_p (c : ℂ) : (algebraMap ℂ L0 c).p = algebraMap ℂ Ks c := rfl
@[simp] lemma L0.algebraMap_C_q (c : ℂ) : (algebraMap ℂ L0 c).q = 0 := rfl

instance : IsScalarTower ℂ K L0 :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply L0.ext
    · change algebraMap ℂ Ks c = algebraMap K Ks (algebraMap ℂ K c)
      rw [← IsScalarTower.algebraMap_apply]
    · rfl

def L0_linearEquiv_Ks2 : L0 ≃ₗ[K] (Fin 2 → Ks) where
  toFun x := ![x.p, x.q]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' k x := by ext i; fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by apply L0.ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

instance : FiniteDimensional K L0 := Module.Finite.equiv L0_linearEquiv_Ks2.symm

lemma finrank_K_L0 : Module.finrank K L0 = 4 := by
  rw [LinearEquiv.finrank_eq L0_linearEquiv_Ks2, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, finrank_K_Ks]

def sigL0 : L0 ≃ₐ[K] L0 where
  toFun x := ⟨x.p, -x.q⟩
  invFun x := ⟨x.p, -x.q⟩
  left_inv x := by apply L0.ext <;> simp
  right_inv x := by apply L0.ext <;> simp
  map_mul' x y := by apply L0.ext <;> simp <;> ring
  map_add' x y := by apply L0.ext <;> simp <;> ring
  commutes' k := by apply L0.ext <;> simp

def tauL0 : L0 ≃ₐ[K] L0 where
  toFun x := ⟨tauKs x.p, tauKs x.q⟩
  invFun x := ⟨tauKs x.p, tauKs x.q⟩
  left_inv x := by apply L0.ext <;> simp [tauKs_tauKs]
  right_inv x := by apply L0.ext <;> simp [tauKs_tauKs]
  map_mul' x y := by apply L0.ext <;> simp [tauKs_B1Ks]
  map_add' x y := by apply L0.ext <;> simp
  commutes' k := by apply L0.ext <;> simp [AlgEquiv.commutes]

def stL0 : L0 ≃ₐ[K] L0 := sigL0.trans tauL0

def sL0 : L0 := ⟨sKs, 0⟩
def j1L0 : L0 := ⟨0, 1⟩
def vL0 : L0 := ⟨vKs, 0⟩

lemma sL0_ne_zero : sL0 ≠ 0 := fun h => sKs_ne_zero (congrArg L0.p h)
lemma j1L0_ne_zero : j1L0 ≠ 0 := fun h => one_ne_zero (congrArg L0.q h)

lemma sigL0_sL0 : sigL0 sL0 = sL0 := by apply L0.ext <;> simp [sigL0, sL0]
lemma sigL0_j1L0 : sigL0 j1L0 = -j1L0 := by apply L0.ext <;> simp [sigL0, j1L0]
lemma tauL0_sL0 : tauL0 sL0 = -sL0 := by apply L0.ext <;> simp [tauL0, sL0, tauKs_sKs]
lemma tauL0_j1L0 : tauL0 j1L0 = j1L0 := by apply L0.ext <;> simp [tauL0, j1L0]
lemma stL0_sL0 : stL0 sL0 = -sL0 := by change tauL0 (sigL0 sL0) = -sL0; rw [sigL0_sL0, tauL0_sL0]
lemma stL0_j1L0 : stL0 j1L0 = -j1L0 := by change tauL0 (sigL0 j1L0) = -j1L0; rw [sigL0_j1L0, map_neg, tauL0_j1L0]

lemma sL0_sq_mem_K : sL0 ^ 2 = algebraMap K L0 (algebraMap Poly3 K (MvPolynomial.X 2)) := by
  apply L0.ext
  · apply Ks.ext
    rw [sq, L0.mul_p, L0.algebraMap_K_p]
    change (sKs * sKs + 0 * 0 * B1Ks).val = (KtoKs_hom (algebraMap Poly3 K (MvPolynomial.X 2))).val
    rw [KtoKs_hom_algebraMap]; simp [KtoKs_poly, sKs, sq]
  · simp [sq, sL0]

lemma j1L0_sq_mem_K : j1L0 ^ 2 = algebraMap K L0 (algebraMap Poly3 K (MvPolynomial.X 1 ^ 4 + 1)) := by
  apply L0.ext
  · apply Ks.ext
    rw [sq, L0.mul_p, L0.algebraMap_K_p]
    change (0 * 0 + 1 * 1 * B1Ks).val = (KtoKs_hom (algebraMap Poly3 K (MvPolynomial.X 1 ^ 4 + 1))).val
    rw [KtoKs_hom_algebraMap]; simp [KtoKs_poly, B1Ks, vKs]
  · simp [sq, j1L0, pow_succ]

lemma aut_L0_eq_of_sj {g1 g2 : L0 ≃ₐ[K] L0} (hs : g1 sL0 = g2 sL0) (hj : g1 j1L0 = g2 j1L0) : g1 = g2 := by
  ext x
  obtain ⟨fp, hfp⟩ := Ks_basis_hom_bijective.2 x.p
  obtain ⟨fq, hfq⟩ := Ks_basis_hom_bijective.2 x.q
  have hx : x = algebraMap K L0 (fp 0) + algebraMap K L0 (fp 1) * sL0 +
      (algebraMap K L0 (fq 0) + algebraMap K L0 (fq 1) * sL0) * j1L0 := by
    apply L0.ext
    · simp only [L0.add_p, L0.mul_p, L0.add_q, L0.mul_q, L0.algebraMap_K_p, L0.algebraMap_K_q,
        sL0, j1L0, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      exact hfp.symm
    · simp only [L0.add_q, L0.mul_q, L0.add_p, L0.mul_p, L0.algebraMap_K_p, L0.algebraMap_K_q,
        sL0, j1L0, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      exact hfq.symm
  rw [hx]
  simp only [map_add, map_mul, AlgEquiv.commutes, hs, hj]

lemma aut_L0_cases (g : L0 ≃ₐ[K] L0) : g = 1 ∨ g = sigL0 ∨ g = tauL0 ∨ g = stL0 := by
  have hs2 : g sL0 ^ 2 = sL0 ^ 2 := by rw [← map_pow, sL0_sq_mem_K, AlgEquiv.commutes]
  have hj2 : g j1L0 ^ 2 = j1L0 ^ 2 := by rw [← map_pow, j1L0_sq_mem_K, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hs | hs <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj2 with hj | hj
  · left; exact aut_L0_eq_of_sj (by simp [hs]) (by simp [hj])
  · right; left; exact aut_L0_eq_of_sj (by simp [hs, sigL0_sL0]) (by simp [hj, sigL0_j1L0])
  · right; right; left; exact aut_L0_eq_of_sj (by simp [hs, tauL0_sL0]) (by simp [hj, tauL0_j1L0])
  · right; right; right; exact aut_L0_eq_of_sj (by simp [hs, stL0_sL0]) (by simp [hj, stL0_j1L0])

lemma aut_L0_sq_eq_one (g : L0 ≃ₐ[K] L0) : g * g = 1 := by
  rcases aut_L0_cases g with rfl | rfl | rfl | rfl
  · simp
  · ext x; apply L0.ext <;> simp [sigL0]
  · ext x; apply L0.ext <;> simp [tauL0, tauKs_tauKs]
  · ext x; apply L0.ext <;> simp [stL0, sigL0, tauL0, tauKs_tauKs]

lemma isGalois_K_L0 : IsGalois K L0 := by
  classical
  apply IsGalois.of_card_aut_eq_finrank
  rw [finrank_K_L0]
  have hsne : -sL0 ≠ sL0 := by intro h; exact sL0_ne_zero (by linear_combination -h / 2)
  have hjne : -j1L0 ≠ j1L0 := by intro h; exact j1L0_ne_zero (by linear_combination -h / 2)
  have heq : (L0 ≃ₐ[K] L0) ≃ (Fin 2 × Fin 2) :=
    { toFun := fun g => (if g sL0 = sL0 then 0 else 1, if g j1L0 = j1L0 then 0 else 1)
      invFun := fun p => match p with
        | (0, 0) => 1
        | (0, 1) => sigL0
        | (1, 0) => tauL0
        | (1, 1) => stL0
      left_inv := fun g => by
        rcases aut_L0_cases g with rfl | rfl | rfl | rfl <;>
          simp [sigL0_sL0, sigL0_j1L0, tauL0_sL0, tauL0_j1L0, stL0_sL0, stL0_j1L0, hsne, hjne]
      right_inv := fun ⟨a, b⟩ => by
        match a, b with
        | 0, 0 => simp
        | 0, 1 => simp [sigL0_sL0, sigL0_j1L0, hjne]
        | 1, 0 => simp [tauL0_sL0, tauL0_j1L0, hsne]
        | 1, 1 => simp [stL0_sL0, stL0_j1L0, hsne, hjne] }
  rw [Nat.card_congr heq]
  simp

def ι0 : L0 →ₐ[K] D where
  toFun z := ⟨KsToL_hom z.p, KsToL_hom z.q, 0, 0⟩
  map_one' := by apply D.ext <;> simp
  map_mul' x y := by
    apply D.ext
    · simp only [D.mul_a, L0.mul_p, map_add, map_mul, sigL_KsToL, KsToL_B1Ks, zero_mul, add_zero]
    · simp only [D.mul_b, L0.mul_q, map_add, map_mul, sigL_KsToL, zero_mul, add_zero]
    · simp
    · simp
  map_zero' := by apply D.ext <;> simp
  map_add' x y := by apply D.ext <;> simp
  commutes' k := by
    apply D.ext
    · change KsToL_hom (algebraMap K Ks k) = algebraMap K L k
      exact AlgHom.commutes KsToL_hom k
    · change KsToL_hom 0 = 0; exact map_zero KsToL_hom
    · rfl
    · rfl

-- Proof that HasGeneratingSquares ι0 is False

lemma isAlgebraic_inv_over_subalgebra {R : Subalgebra ℂ L0} {x : L0}
    (hx : IsAlgebraic R x) : IsAlgebraic R x⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; simp [isAlgebraic_zero]
  rcases hx with ⟨p, hp0, hp⟩
  let n : ℕ := p.natDegree
  let q : Polynomial R := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial (n - i) (p.coeff i)
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hc0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
    have hcoeff : q.coeff 0 = p.leadingCoeff := by
      dsimp only [q]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial, if_pos (Nat.sub_self n)]; rfl
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_monomial, if_neg (by omega)]
      · intro hn; simp at hn
    rw [hcoeff] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc0
  · have hmul : x ^ n * Polynomial.aeval x⁻¹ q = Polynomial.aeval x p := by
      dsimp only [q]
      rw [map_sum, Finset.mul_sum, Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.aeval_monomial]
      change x ^ n * ((p.coeff i : L0) * (x⁻¹) ^ (n - i)) = (p.coeff i : L0) * x ^ i
      have hpow : x ^ n * (x⁻¹) ^ (n - i) = x ^ i := by
        have hxn : x ^ n = x ^ i * x ^ (n - i) := by rw [← pow_add]; congr 1; omega
        rw [hxn, mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]
      linear_combination (p.coeff i : L0) * hpow
    rw [hp] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n h0)

lemma isAlgebraic_of_mem_adjoin {S : Set L0} {x : L0} (hx : x ∈ IntermediateField.adjoin ℂ S) :
    IsAlgebraic (Algebra.adjoin ℂ S) x := by
  let R : Subalgebra ℂ L0 := Algebra.adjoin ℂ S
  change IsAlgebraic R x
  refine IntermediateField.adjoin_induction ℂ (p := fun y _ => IsAlgebraic R y)
    ?_ ?_ ?_ ?_ ?_ hx
  · intro s hs
    exact isAlgebraic_algebraMap (⟨s, Algebra.subset_adjoin hs⟩ : R)
  · intro c
    exact isAlgebraic_algebraMap (⟨algebraMap ℂ L0 c, Subalgebra.algebraMap_mem _ c⟩ : R)
  · intro a b _ _ ha hb; exact ha.add hb
  · intro a _ ha; exact isAlgebraic_inv_over_subalgebra ha
  · intro a b _ _ ha hb; exact ha.mul hb

lemma not_hasGenSq_L0 :
    ¬ (∃ (u : (L0 ≃ₐ[K] L0) → Dˣ) (b : (L0 ≃ₐ[K] L0) → L0),
      u 1 = 1 ∧
      (∀ σ x, (u σ : D) * ι0 x = ι0 (σ x) * (u σ : D)) ∧
      (∀ σ, (u σ : D) ^ 2 = ι0 (b σ)) ∧
      IntermediateField.adjoin ℂ (Set.range b) = ⊤) := by
  rintro ⟨u, b, hu1, _, hsq, hgen⟩
  have hb1 : b 1 = 1 := by
    apply ι0.injective
    change ι0 (b 1) = ι0 1
    rw [← hsq 1, hu1, Units.val_one, one_pow, map_one]
  let w : Fin 3 → L0 := ![b sigL0, b tauL0, b stL0]
  have hgen_w : IntermediateField.adjoin ℂ (Set.range w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨g, rfl⟩
    rcases aut_L0_cases g with rfl | rfl | rfl | rfl
    · rw [hb1]; exact (IntermediateField.adjoin ℂ (Set.range w)).one_mem
    · exact IntermediateField.subset_adjoin ℂ (Set.range w) ⟨0, rfl⟩
    · exact IntermediateField.subset_adjoin ℂ (Set.range w) ⟨1, rfl⟩
    · exact IntermediateField.subset_adjoin ℂ (Set.range w) ⟨2, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) L0 :=
    ⟨fun x => isAlgebraic_of_mem_adjoin (by rw [hgen_w]; trivial)⟩
  let embPoly : Poly3 →ₐ[ℂ] L0 :=
    (IsScalarTower.toAlgHom ℂ K L0).comp (IsScalarTower.toAlgHom ℂ Poly3 K)
  have hemb_inj : Function.Injective embPoly :=
    (algebraMap K L0).injective.comp (IsFractionRing.injective Poly3 K)
  have hind_X : AlgebraicIndependent ℂ (fun i : Fin 3 => embPoly (MvPolynomial.X i)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 3) ℂ).map hemb_inj.injOn
  have hle_trdeg : (Cardinal.mk (Fin 3)) ≤ Algebra.trdeg ℂ L0 :=
    hind_X.cardinalMk_le_trdeg
  haveI : FaithfulSMul ℂ L0 :=
    (faithfulSMul_iff_algebraMap_injective ℂ L0).mpr (algebraMap ℂ L0).injective
  have htb : IsTranscendenceBasis ℂ w :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ w hle_trdeg
  have haeval_inj : Function.Injective (MvPolynomial.aeval w : Poly3 →ₐ[ℂ] L0) :=
    htb.1
  let Φ : K →ₐ[ℂ] L0 := IsFractionRing.liftAlgHom (K := K) (g := MvPolynomial.aeval w) haeval_inj
  have hΦ_surj : Function.Surjective Φ := by
    have hrange : Φ.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hgen_w]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨algebraMap Poly3 K (MvPolynomial.X i), ?_⟩
      change IsFractionRing.liftAlgHom (K := K) haeval_inj (algebraMap Poly3 K (MvPolynomial.X i)) = w i
      rw [liftAlgHom_apply_algebraMap (K' := K) (MvPolynomial.aeval w) haeval_inj]
      simp
    intro y
    have hy : y ∈ Φ.fieldRange := by rw [hrange]; trivial
    exact hy
  obtain ⟨X, hX⟩ := hΦ_surj vL0
  obtain ⟨Y, hY⟩ := hΦ_surj j1L0
  have heq_L0 : j1L0 ^ 2 = vL0 ^ 4 + 1 := by
    apply L0.ext <;> simp [j1L0, vL0, B1Ks, pow_succ]
  have heq_K : Y ^ 2 = X ^ 4 + 1 := by
    apply Φ.injective
    change Φ (Y ^ 2) = Φ (X ^ 4 + 1)
    rw [map_pow, map_add, map_pow, map_one, hX, hY, heq_L0]
  obtain ⟨c, hc⟩ := no_elliptic_mv 3 X Y heq_K
  have hv_const : algebraMap ℂ L0 c = vL0 := by
    rw [← hX, ← hc, AlgHom.commutes]
  exact vKs_not_const c (congrArg L0.p hv_const)

end

end Mo405524Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405524.main) := by
  intro h
  have hL0 :=
    h Mo405524Work.K Mo405524Work.L Mo405524Work.L0 Mo405524Work.D
      Mo405524Work.ιL Mo405524Work.ι0
      Mo405524Work.finrank_K_D
      Mo405524Work.center_D
      ⟨Mo405524Work.isGalois_K_L, Mo405524Work.finrank_K_L, Mo405524Work.aut_L_sq_eq_one⟩
      ⟨Mo405524Work.isGalois_K_L0, Mo405524Work.finrank_K_L0, Mo405524Work.aut_L0_sq_eq_one⟩
      Mo405524Work.hasGenSq_L
  exact Mo405524Work.not_hasGenSq_L0 hL0
