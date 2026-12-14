import OMAStatements.S_mo_503833

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_503833_R2

open Polynomial
open OMA.S_mo_503833 (g iter)

-- The calculation uses the original numerator convention, without normalizing by a scalar.
private theorem g_two : g 2 = C (1 : ℚ) + C (-2) * X ^ 2 := by
  simp only [g, iter, Function.iterate_succ_apply', Function.iterate_zero_apply,
    C_1, C_neg]
  rw [show (2 : ℚ) = (2 : ℕ) by norm_num, map_natCast]
  ring

private theorem g_three :
    g 3 = C (1 : ℚ) + C (-6) * X ^ 2 + C 9 * X ^ 4 + C (-3) * X ^ 6 := by
  simp only [g, iter, Function.iterate_succ_apply', Function.iterate_zero_apply,
    C_1]
  rw [show (-6 : ℚ) = -(6 : ℕ) by norm_num,
    show (9 : ℚ) = (9 : ℕ) by norm_num,
    show (-3 : ℚ) = -(3 : ℕ) by norm_num]
  simp only [map_neg, map_natCast]
  ring

private theorem irreducible_of_reverse {f : ℚ[X]} (hf : f.coeff 0 ≠ 0)
    (hr : Irreducible f.reverse) : Irreducible f := by
  have unit_of_reverse_unit (a : ℚ[X]) (ha : a.coeff 0 ≠ 0)
      (hu : IsUnit a.reverse) : IsUnit a := by
    have hdeg : a.reverse.natDegree = a.natDegree := by
      rw [reverse_natDegree, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ha, Nat.sub_zero]
    have hz : a.natDegree = 0 := hdeg ▸ natDegree_eq_zero_of_isUnit hu
    have e : a = C (a.coeff 0) := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr hz
    exact e ▸ (isUnit_iff_ne_zero.mpr ha).map C
  refine ⟨fun hu => hr.not_isUnit ?_, ?_⟩
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    have e : f = C (f.coeff 0) := (eq_C_coeff_zero_iff_natDegree_eq_zero).2 hdeg
    rw [e, reverse_C]
    exact (isUnit_iff_ne_zero.mpr hf).map C
  · intro a b e
    have hab : a.coeff 0 * b.coeff 0 ≠ 0 := by
      simpa only [← mul_coeff_zero, ← e] using hf
    have er : f.reverse = a.reverse * b.reverse := by rw [e, reverse_mul_of_domain]
    exact (hr.isUnit_or_isUnit er).imp (unit_of_reverse_unit a (left_ne_zero_of_mul hab))
      (unit_of_reverse_unit b (right_ne_zero_of_mul hab))

private theorem eisenstein_reciprocal_form {r : ℤ} (hr : Prime r)
    (hsq : ¬ r ^ 2 ∣ -r) {d : ℕ} (hd : 0 < d) {a : ℤ[X]}
    (ha : a.natDegree < d) (h0 : a.coeff 0 = -1) :
    Irreducible ((X ^ d + C r * a).map (Int.castRingHom ℚ)) := by
  let b : ℤ[X] := X ^ d + C r * a
  have hc (n : ℕ) : b.coeff n = (if n = d then 1 else 0) + r * a.coeff n := by
    simp [b, coeff_X_pow]
  have hcb : b.coeff d = 1 := by
    rw [hc, if_pos rfl, coeff_eq_zero_of_natDegree_lt ha, mul_zero, add_zero]
  have hb : b.natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hcb.trans_ne (by decide))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hc, if_neg (ne_of_gt hn), coeff_eq_zero_of_natDegree_lt (ha.trans hn)]
    simp
  have hm : b.Monic := by
    change b.coeff b.natDegree = 1
    rw [hb, hcb]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).1
  apply IsEisensteinAt.irreducible _ (Ideal.isPrime_span_singleton_of_prime hr) hm.isPrimitive
    (hb.symm ▸ hd)
  constructor
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hr.not_isUnit (isUnit_iff_dvd_one.mpr h)
  · intro n hn
    rw [hb] at hn
    rw [hc, if_neg (ne_of_lt hn), zero_add, Ideal.mem_span_singleton]
    exact dvd_mul_right r _
  · rw [hc, if_neg (ne_of_lt hd), h0, zero_add, mul_neg_one, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hsq

private theorem g_two_reverse : (g 2).reverse = X ^ 2 + C (-2 : ℚ) := by
  rw [g_two]
  have hd : (C (1 : ℚ) + C (-2) * X ^ 2).natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have h0 : n ≠ 0 := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, h0, ne_of_gt hn, if_false, add_zero]
    · norm_num [coeff_C, coeff_one, coeff_C_mul_X_pow]
  ext n
  rw [coeff_reverse, hd]
  by_cases h : n ≤ 2
  · rw [revAt_le h]
    interval_cases n <;> norm_num [coeff_C, coeff_one, coeff_C_mul_X_pow, coeff_X_pow]
  · have hn : 2 < n := by omega
    rw [revAt_eq_self_of_lt hn]
    have h0 : n ≠ 0 := by omega
    simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_X_pow, h0, ne_of_gt hn,
      if_false, add_zero]

private theorem g_three_reverse :
    (g 3).reverse = X ^ 6 + C (-6 : ℚ) * X ^ 4 + C 9 * X ^ 2 + C (-3) := by
  rw [g_three]
  have hd : (C (1 : ℚ) + C (-6) * X ^ 2 + C 9 * X ^ 4 + C (-3) * X ^ 6).natDegree = 6 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have h0 : n ≠ 0 := by omega
      have h2 : n ≠ 2 := by omega
      have h4 : n ≠ 4 := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, h0, h2, h4, ne_of_gt hn, if_false,
        add_zero]
    · norm_num [coeff_C, coeff_one, coeff_C_mul_X_pow]
  ext n
  rw [coeff_reverse, hd]
  by_cases h : n ≤ 6
  · rw [revAt_le h]
    interval_cases n <;> norm_num [coeff_C, coeff_one, coeff_C_mul_X_pow, coeff_X_pow]
  · have hn : 6 < n := by omega
    rw [revAt_eq_self_of_lt hn]
    have h0 : n ≠ 0 := by omega
    have h2 : n ≠ 2 := by omega
    have h4 : n ≠ 4 := by omega
    simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_X_pow, h0, h2, h4, ne_of_gt hn,
      if_false, add_zero]

/-- The primes for which the full reciprocal polynomial is Eisenstein at the period. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 3 → Irreducible (g p)

/-- For the remaining primes it suffices to rule out monic divisors of at most half
 of the degree; no restriction on the other factor is needed. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    0 < (g p).natDegree ∧
      ∀ q : ℚ[X], q.Monic → 0 < q.natDegree →
        q.natDegree ≤ (g p).natDegree / 2 → ¬ q ∣ g p

/-- The degree-two and degree-six cases are proved over ℚ, not just in the squared variable. -/
theorem bounded_primes : H1 := by
  intro p hp h
  have hp2 := hp.two_le
  interval_cases p
  · apply irreducible_of_reverse (by norm_num [g_two, coeff_C, coeff_C_mul_X_pow])
    rw [g_two_reverse]
    have h := eisenstein_reciprocal_form (r := 2) (d := 2) (a := C (-1))
      (by exact Int.prime_iff_natAbs_prime.mpr Nat.prime_two) (by norm_num)
      (by decide) (by simp) (by simp)
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, ← C_mul,
      C_ofNat] using h
  · apply irreducible_of_reverse (by norm_num [g_three, coeff_C, coeff_C_mul_X_pow])
    rw [g_three_reverse]
    have ha : (C (-2 : ℤ) * X ^ 4 + C 3 * X ^ 2 + C (-1)).natDegree < 6 := by
      suffices hb : (C (-2 : ℤ) * X ^ 4 + C 3 * X ^ 2 + C (-1)).natDegree ≤ 4 by omega
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have h0 : n ≠ 0 := by omega
      have h2 : n ≠ 2 := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, h0, h2, ne_of_gt hn, if_false, add_zero]
    have h := eisenstein_reciprocal_form (r := 3) (d := 6)
      (by exact Int.prime_iff_natAbs_prime.mpr Nat.prime_three) (by norm_num) (by decide)
      ha (by norm_num [coeff_C, coeff_C_mul_X_pow])
    have e : (X ^ 6 + C (3 : ℤ) * (C (-2) * X ^ 4 + C 3 * X ^ 2 + C (-1))).map
        (Int.castRingHom ℚ) = X ^ 6 + C (-6 : ℚ) * X ^ 4 + C 9 * X ^ 2 + C (-3) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul, add_assoc]
      norm_num [← add_assoc]
    exact e ▸ h

theorem main : H1 → H2 → type_of% @OMA.S_mo_503833.main := by
  intro small large p hp
  by_cases h : p ≤ 3
  · exact small p hp h
  · have hp5 : 5 ≤ p := by
      by_contra hn
      have e : p = 4 := by omega
      subst p
      norm_num at hp
    obtain ⟨hd, hdiv⟩ := large p hp hp5
    have hn : g p ≠ 0 := by
      intro e
      simp [e] at hd
    apply (Polynomial.irreducible_iff_lt_natDegree_lt hn
      (not_isUnit_of_natDegree_pos _ hd)).2
    intro q hm hq
    rw [Finset.mem_Ioc] at hq
    exact hdiv q hm hq.1 hq.2

end OMA.R_mo_503833_R2
