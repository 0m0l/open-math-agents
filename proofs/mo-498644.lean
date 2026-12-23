import OMAStatements.S_mo_498644
import Mathlib

open Polynomial IntermediateField

universe u

private theorem key {n : ℕ} (hn : n ≠ 0) : ∀ {K : Type u} [Field K],
    (∀ q : ℕ, q.Prime → ∃ c : K, c ^ q = -1) → ∀ {a : K},
    (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) → Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => intro K _ _ a _; simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    intro K _ hK a ha
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    apply IH hn0
    · intro q hq
      obtain ⟨c, hc⟩ := hK q hq
      exact ⟨algebraMap K _ c, by rw [← map_pow, hc, map_neg, map_one]⟩
    intro q hq hqn b hb
    obtain ⟨c, hc⟩ := hK q hq
    apply ha q hq (dvd_mul_of_dvd_right hqn p) (c ^ (p + 1) * Algebra.norm K b)
    rw [mul_pow, ← pow_mul, mul_comm (p + 1) q, pow_mul, hc, ← map_pow, hb,
      ← adjoin.powerBasis_gen this, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx, hp.ne_zero.symm]
    ring_nf
    have e : (-1 : K) ^ (p * 2) = 1 := by rw [mul_comm, pow_mul]; simp
    rw [e, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  have hK : ∀ q : ℕ, q.Prime → ∃ c : K, c ^ q = -1 := by
    intro q hq
    obtain ⟨ζ, hζ⟩ := hroots (2 * q) (by have := hq.pos; omega)
    have h2 := hζ.pow_of_dvd hq.ne_zero (dvd_mul_left q 2)
    rw [Nat.mul_div_cancel _ hq.pos] at h2
    exact ⟨ζ, h2.eq_neg_one_of_two_right⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 0 2 le_rfl (by simp)
  have hirr : Irreducible (X ^ n - C a⁻¹ : K[X]) := by
    apply key (by omega) hK
    intro p hp _ b hb
    apply ha b⁻¹ p hp.two_le
    rw [inv_pow, hb, inv_inv]
  set P : K[X] := 1 - C a * X ^ n with hPdef
  have hPe : P = C (-a) * (X ^ n - C a⁻¹) := by
    rw [hPdef, mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ ha0, map_neg, map_neg, C_1]
    ring
  have hP : Irreducible P := by
    rw [hPe, irreducible_isUnit_mul (isUnit_C.2 (by simpa using ha0))]
    exact hirr
  have hPp : Prime P := hP.prime
  have hd : Disjoint (Submonoid.powers (X : K[X]) : Set K[X]) (Ideal.span {P} : Set K[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hk
    have h1 : P ∣ X := hPp.dvd_of_dvd_pow hk
    have h2 : X ∣ P := hP.dvd_symm irreducible_X h1
    rw [X_dvd_iff, hPdef] at h2
    have : (0 : ℕ) ≠ n := by omega
    simp [coeff_X_pow, this] at h2
  have hI := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K) (Ideal.span {P})
    ((Ideal.span_singleton_prime hP.ne_zero).2 hPp) hd
  rw [Ideal.map_span, Set.image_singleton] at hI
  have himg : algebraMap K[X] (LaurentPolynomial K) P =
      1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, hPdef, map_sub, map_one, map_mul,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  rw [himg] at hI
  have hne : (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) :
      LaurentPolynomial K) ≠ 0 := by
    rw [← himg, LaurentPolynomial.algebraMap_eq_toLaurent]
    exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hP.ne_zero
  exact ((Ideal.span_singleton_prime hne).1 hI).irreducible
