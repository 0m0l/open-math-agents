import OMAStatements.S_mo_498644
import Mathlib

namespace OMA.P_mo_498644

open Polynomial IntermediateField

universe u

theorem capelli (n : ℕ) (hn : n ≠ 0) {K : Type u} [Field K] (hi : ∃ i : K, i ^ 2 = -1) {a : K}
    (ha : ∀ p : ℕ, p.Prime → ∀ b : K, b ^ p ≠ a) : Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => exact absurd rfl hn
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime hp (ha p hp))
    intro E _ _ x hx
    have : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    obtain ⟨i, hi2⟩ := hi
    apply IH hn' ⟨algebraMap K K⟮x⟯ i, by rw [← map_pow, hi2, map_neg, map_one]⟩
    intro q hq b hb
    have hnorm : Algebra.norm K b ^ q = (-1) ^ p * -a := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen this,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen, hx, hp.ne_zero.symm]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rw [show ((-1 : K) ^ 2 * -a) = -a by ring] at hnorm
      rcases hq.eq_two_or_odd' with rfl | hqodd
      · apply ha 2 Nat.prime_two (i * Algebra.norm K b)
        rw [mul_pow, hi2, hnorm]; ring
      · apply ha q hq (-Algebra.norm K b)
        rw [hqodd.neg_pow, hnorm, neg_neg]
    · rw [hodd.neg_one_pow, neg_one_mul, neg_neg] at hnorm
      exact ha q hq _ hnorm

theorem laurent_irred {K : Type} [Field K] (hi : ∃ i : K, i ^ 2 = -1) (a : K)
    (ha : ∀ p : ℕ, p.Prime → ∀ b : K, b ^ p ≠ a) (ha0 : a ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) :
      LaurentPolynomial K) := by
  have hc : ∀ p : ℕ, p.Prime → ∀ b : K, b ^ p ≠ a⁻¹ := by
    intro p hp b hb
    apply ha p hp b⁻¹
    rw [inv_pow, hb, inv_inv]
  have hirr : Irreducible (X ^ n - C a⁻¹ : K[X]) := capelli n (by omega) hi hc
  have hprime : Prime (X ^ n - C a⁻¹ : K[X]) := hirr.prime
  have hne : (X ^ n - C a⁻¹ : K[X]) ≠ 0 := hprime.ne_zero
  have hdisj : Disjoint ((Submonoid.powers (X : K[X]) : Set K[X]))
      ↑(Ideal.span {(X ^ n - C a⁻¹ : K[X])}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hk
    have h1 : (X ^ n - C a⁻¹) ∣ (X : K[X]) := hprime.dvd_of_dvd_pow hk
    have h2 : (X : K[X]) ∣ X ^ n - C a⁻¹ := hirr.dvd_symm irreducible_X h1
    rw [X_dvd_iff] at h2
    have hn0 : n ≠ 0 := by omega
    simp [coeff_X_pow, Ne.symm hn0] at h2
    exact ha0 h2
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K) _ ((Ideal.span_singleton_prime hne).mpr hprime) hdisj
  rw [Ideal.map_span, Set.image_singleton] at hP
  have hne' : algebraMap K[X] (LaurentPolynomial K) (X ^ n - C a⁻¹) ≠ 0 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent]
    intro h
    exact hne (Polynomial.toLaurent_injective (by rw [h, map_zero]))
  have hP' := ((Ideal.span_singleton_prime hne').mp hP).irreducible
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, map_sub, Polynomial.toLaurent_X_pow,
    Polynomial.toLaurent_C] at hP'
  have hu : IsUnit (-LaurentPolynomial.C a : LaurentPolynomial K) :=
    ((isUnit_iff_ne_zero.mpr ha0).map LaurentPolynomial.C).neg
  have heq : (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K) =
      -LaurentPolynomial.C a * (LaurentPolynomial.T (n : ℤ) - LaurentPolynomial.C a⁻¹) := by
    rw [neg_mul, mul_sub, ← map_mul, mul_inv_cancel₀ ha0, map_one]
    ring
  rw [heq]
  exact (irreducible_isUnit_mul hu).mpr hP'

end OMA.P_mo_498644

open OMA.P_mo_498644 in
theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  have hi : ∃ i : K, i ^ 2 = -1 := by
    obtain ⟨ζ, hζ⟩ := hroots 4 (by norm_num)
    exact ⟨ζ, (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right⟩
  have ha' : ∀ p : ℕ, p.Prime → ∀ b : K, b ^ p ≠ a := fun p hp b => ha b p hp.two_le
  have ha0 : a ≠ 0 := fun h => ha 0 2 le_rfl (by simp [h])
  exact laurent_irred hi a ha' ha0 n hn
