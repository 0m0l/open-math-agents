import OMAReductions.R_mo_39801_R1
import Mathlib

-- Reduction mo-39801.R1.H1.R1 of step mo-39801.R1.H1
-- Credit: @para1lel

/-!
Reduction of `mo-39801.R1.H1` to two orthogonal hypotheses:

- `H1`: Global Hasse Norm Theorem for cyclic cubic Kummer extensions of a number field
  containing a primitive cube root of unity `ω` (`ω^2 + ω + 1 = 0`).
- `H2`: Local solvability of the cubic norm equation `x^3 + a*y^3 + a^2*z^3 - 3*a*x*y*z = b`
  at every finite place of any number field containing `√D`, where `a = v / u` and `b = -v̄ / u`.

The reduction body proves completely in Lean:
1. For negative squarefree `D` with `D % 4 ≠ 1`, `ℤ[√D]` is isomorphic to the ring of integers
   of `K = ℚ(√D)`, hence `I^3 = (u)` implies `u.norm = (absNorm I)^3` (and similarly for `v`).
2. Construction of the biquadratic number field `F = ℚ(√D, ω)` with `s^2 = D` and `ω^2 + ω + 1 = 0`.
3. Pure-cubic norm descent from `K(ω)` to `K` via cofactor inversion (`B^3 / B^2 = B`).
4. Explicit birational identity mapping any solution of `Φ_A(x, y, z) = B` in `K` to a nonzero
   `K`-point on the cubic surface `u*X^3 - ū*Y^3 - v*Z^3 + v̄*W^3 = 0`.
5. Explicit secant-line Galois descent mapping any nonzero `K`-point on the cubic surface
   to a nonzero rational matrix `A : Matrix (Fin 2) (Fin 2) ℚ` with `f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1)`.
-/

namespace OMA.R_mo_39801_R1_H1_R1

open OMA.S_mo_39801

/-- Global Hasse Norm Theorem for cyclic cubic Kummer extensions of a number field
containing a primitive cube root of unity. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ω a b : F),
    ω ^ 2 + ω + 1 = 0 → a ≠ 0 → b ≠ 0 →
    (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ∃ x y z : v.adicCompletion F,
        x ^ 3 + algebraMap F (v.adicCompletion F) a * y ^ 3 +
          (algebraMap F (v.adicCompletion F) a) ^ 2 * z ^ 3 -
          3 * algebraMap F (v.adicCompletion F) a * x * y * z =
          algebraMap F (v.adicCompletion F) b) →
    ∃ x y z : F, x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z = b

/-- Local solvability of the cubic norm equation at every finite place of a number field
containing a square root of `D`, for generators `u, v` of ideal cubes in `ℤ[√D]`. -/
def H2 : Prop :=
  ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
  ∀ (I J : Ideal (Zsqrtd D)) (u v : Zsqrtd D), u ≠ 0 → v ≠ 0 →
    I ^ 3 = Ideal.span {u} → J ^ 3 = Ideal.span {v} →
  ∀ (F : Type) [Field F] [NumberField F] (s : F), s ^ 2 = (D : F) →
    let uF : F := (u.re : F) + (u.im : F) * s
    let vF : F := (v.re : F) + (v.im : F) * s
    let vbarF : F := (v.re : F) - (v.im : F) * s
    let a : F := vF / uF
    let b : F := -vbarF / uF
    ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ∃ x y z : w.adicCompletion F,
        x ^ 3 + algebraMap F (w.adicCompletion F) a * y ^ 3 +
          (algebraMap F (w.adicCompletion F) a) ^ 2 * z ^ 3 -
          3 * algebraMap F (w.adicCompletion F) a * x * y * z =
          algebraMap F (w.adicCompletion F) b

section Proof

open scoped QuadraticAlgebra

/-! Part 1: Quadratic field `K = ℚ(√D)` and biquadratic field `F = ℚ(√D, ω)` -/

private abbrev QuadField (D : ℤ) := QuadraticAlgebra ℚ (D : ℚ) 0

private lemma quadField_fact {D : ℤ} (hD : D < 0) :
    Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r) := by
  refine ⟨fun r hr => ?_⟩
  have hD' : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
  nlinarith [sq_nonneg r]

private lemma squarefree_no_sq_dvd {D : ℤ} (hsf : Squarefree D) {d : ℕ} (hd : (d : ℤ) ^ 2 ∣ D) :
    d = 1 := by
  have hu : IsUnit (d : ℤ) := hsf (d : ℤ) (by simpa [sq] using hd)
  have habs : (d : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
  simpa using habs

private lemma quadOmega_fact {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    (hsf : Squarefree D) (hmod : D % 4 ≠ 1) :
    Fact (∀ r : QuadField D, r ^ 2 ≠ (-1 : QuadField D) + (-1 : QuadField D) * r) := by
  refine ⟨fun r hr => ?_⟩
  have hsq : (2 * r + 1) ^ 2 = (-3 : QuadField D) := by
    linear_combination 4 * hr
  set p : ℚ := (2 * r + 1).re
  set q : ℚ := (2 * r + 1).im
  have hre : p ^ 2 + (D : ℚ) * q ^ 2 = -3 := by
    have h1 := congrArg QuadraticAlgebra.re hsq
    simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.re_ofNat] at h1
    change p * p + (D : ℚ) * q * q = -3 at h1
    linarith
  have him : 2 * p * q = 0 := by
    have h1 := congrArg QuadraticAlgebra.im hsq
    simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.im_ofNat] at h1
    have h2 : p * q + q * p = 0 := by simpa [p, q] using h1
    linarith
  rcases mul_eq_zero.mp him with hp0 | hq0
  · have hp : p = 0 := by linarith
    rw [hp] at hre
    have hDq : (D : ℚ) * q ^ 2 = -3 := by linarith
    have hnum_den : (D : ℤ) * q.num ^ 2 = -3 * (q.den : ℤ) ^ 2 := by
      have hqeq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hqeq] at hDq
      have hDq' : (D : ℚ) * (q.num : ℚ) ^ 2 = -3 * (q.den : ℚ) ^ 2 := by
        field_simp [hden0] at hDq
        linarith
      exact_mod_cast hDq'
    have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
    have hcop_sq : IsCoprime (q.num ^ 2) ((q.den : ℤ) ^ 2) := (hcop.pow_left).pow_right
    have hden_dvd : (q.den : ℤ) ^ 2 ∣ D := by
      have h1 : (q.den : ℤ) ^ 2 ∣ D * q.num ^ 2 := ⟨-3, by linarith⟩
      exact hcop_sq.symm.dvd_of_dvd_mul_right h1
    have hden1 : q.den = 1 := squarefree_no_sq_dvd hsf hden_dvd
    have hnum_den1 : D * q.num ^ 2 = -3 := by
      rw [hden1] at hnum_den
      norm_num at hnum_den
      exact hnum_den
    have hnum_dvd : q.num ^ 2 ∣ (-3 : ℤ) := ⟨D, by linarith⟩
    have hnum_abs : q.num.natAbs ^ 2 ∣ 3 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hnum_dvd
      simpa [Int.natAbs_pow] using h1
    have hnum1 : q.num.natAbs = 1 := by
      have hle : q.num.natAbs ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hnum_abs
      have hne0 : q.num.natAbs ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide)] at hnum_abs
        exact absurd (Nat.eq_zero_of_zero_dvd hnum_abs) (by decide)
      have hge1 : 1 ≤ q.num.natAbs := Nat.pos_of_ne_zero hne0
      have hle1 : q.num.natAbs ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ q.num.natAbs := by omega
        nlinarith
      omega
    have hnum_sq : q.num ^ 2 = 1 := by
      have h1 : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
      rw [hnum1] at h1
      norm_num at h1
      exact h1.symm
    rw [hnum_sq] at hnum_den1
    have hD3 : D = -3 := by linarith
    omega
  · rw [hq0] at hre
    nlinarith [sq_nonneg p]

private abbrev BiquadField (D : ℤ) := QuadraticAlgebra (QuadField D) (-1) (-1)

private lemma numberField_quadField {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)] :
    NumberField (QuadField D) := by
  have : FiniteDimensional ℚ (QuadField D) :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (R := ℚ) (D : ℚ) 0)
  have : CharZero (QuadField D) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (QuadField D)).injective
  exact {}

private lemma numberField_biquadField {D : ℤ}
    [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    [Fact (∀ r : QuadField D, r ^ 2 ≠ (-1 : QuadField D) + (-1 : QuadField D) * r)] :
    NumberField (BiquadField D) := by
  have : FiniteDimensional ℚ (QuadField D) :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (R := ℚ) (D : ℚ) 0)
  have : FiniteDimensional (QuadField D) (BiquadField D) :=
    Module.Finite.of_basis (QuadraticAlgebra.basis (R := QuadField D) (-1) (-1))
  have : IsScalarTower ℚ (QuadField D) (BiquadField D) :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change (q : BiquadField D) = algebraMap (QuadField D) (BiquadField D) (q : QuadField D)
      rw [map_ratCast]
  have : FiniteDimensional ℚ (BiquadField D) :=
    Module.Finite.trans (QuadField D) (BiquadField D)
  have : CharZero (QuadField D) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (QuadField D)).injective
  have : CharZero (BiquadField D) :=
    charZero_of_injective_algebraMap (algebraMap (QuadField D) (BiquadField D)).injective
  exact {}

/-! Part 2: Ring of integers of `ℚ(√D)` is `ℤ[√D]`, giving `u.norm = (absNorm I)^3` -/

private def zsqrtdToQuad (D : ℤ) : Zsqrtd D →+* QuadField D where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma zsqrtdToQuad_re (D : ℤ) (z : Zsqrtd D) : (zsqrtdToQuad D z).re = z.re := rfl
private lemma zsqrtdToQuad_im (D : ℤ) (z : Zsqrtd D) : (zsqrtdToQuad D z).im = z.im := rfl

private lemma zsqrtdToQuad_injective (D : ℤ) : Function.Injective (zsqrtdToQuad D) := by
  intro x y h
  have hre : (x.re : ℚ) = (y.re : ℚ) := congrArg QuadraticAlgebra.re h
  have him : (x.im : ℚ) = (y.im : ℚ) := congrArg QuadraticAlgebra.im h
  ext
  · exact Int.cast_injective hre
  · exact Int.cast_injective him

private lemma isIntegral_zsqrtdToQuad (D : ℤ) (z : Zsqrtd D) :
    IsIntegral ℤ (zsqrtdToQuad D z) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C z.norm, ?_, ?_⟩
  · have hdegCX : (Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree ≤ 1 := by
      calc (Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree
          ≤ (Polynomial.C (2 * z.re) : Polynomial ℤ).degree + (Polynomial.X : Polynomial ℤ).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 1 := by norm_num
    have hlt2 : (Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      have h2 : (Polynomial.X ^ 2 : Polynomial ℤ).degree = 2 := by simp
      rw [h2]
      exact lt_of_le_of_lt hdegCX (by decide)
    have hmon : (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).Monic :=
      Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) hlt2
    refine Polynomial.Monic.add_of_left hmon ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt2]
    have h2 : (Polynomial.X ^ 2 : Polynomial ℤ).degree = 2 := by simp
    rw [h2]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ext
    · simp [zsqrtdToQuad, Zsqrtd.norm, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      ring
    · simp [zsqrtdToQuad, Zsqrtd.norm, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      ring

private lemma quadField_star_isIntegral {D : ℤ} (z : QuadField D) (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (star z) := by
  let σ : QuadField D →ₐ[ℤ] QuadField D :=
    { toFun := star
      map_one' := star_one _
      map_mul' := fun x y => by rw [star_mul, mul_comm]
      map_zero' := star_zero _
      map_add' := star_add
      commutes' := fun n => by
        ext <;> simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast] }
  exact hz.map σ

private lemma isIntegral_rat_int {q : ℚ} (hq : IsIntegral ℤ q) : ∃ n : ℤ, q = n := by
  have hmem := IsIntegrallyClosed.isIntegral_iff.mp hq
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, hn.symm⟩

private lemma int_mem_of_isIntegral_quad {D : ℤ} (hsf : Squarefree D) (hmod : D % 4 ≠ 1)
    (z : QuadField D) (hz : IsIntegral ℤ z) :
    ∃ w : Zsqrtd D, zsqrtdToQuad D w = z := by
  have hstar : IsIntegral ℤ (star z) := quadField_star_isIntegral z hz
  have htr : IsIntegral ℤ (z + star z) := hz.add hstar
  have hnm : IsIntegral ℤ (z * star z) := hz.mul hstar
  have htr_eq : z + star z = algebraMap ℚ (QuadField D) (2 * z.re) := by
    ext <;> simp [two_mul]
  have hnm_eq : z * star z = algebraMap ℚ (QuadField D) (z.re ^ 2 - (D : ℚ) * z.im ^ 2) := by
    ext <;> simp [sq] <;> ring
  have hrat_int : ∀ q : ℚ, IsIntegral ℤ (algebraMap ℚ (QuadField D) q) → ∃ n : ℤ, q = n := by
    intro q hq
    obtain ⟨p, hp_mon, hp_eval⟩ := hq
    apply isIntegral_rat_int
    refine ⟨p, hp_mon, ?_⟩
    have hcomp : (algebraMap ℚ (QuadField D)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (QuadField D) :=
      Subsingleton.elim _ _
    have h1 : algebraMap ℚ (QuadField D) (Polynomial.eval₂ (algebraMap ℤ ℚ) q p) = 0 := by
      rw [Polynomial.hom_eval₂, hcomp]
      exact hp_eval
    have hinj : Function.Injective (algebraMap ℚ (QuadField D)) := by
      intro x y hxy
      simpa using congrArg QuadraticAlgebra.re hxy
    exact hinj (by simpa using h1)
  obtain ⟨m, hm⟩ := hrat_int (2 * z.re) (htr_eq ▸ htr)
  obtain ⟨k, hk⟩ := hrat_int (z.re ^ 2 - (D : ℚ) * z.im ^ 2) (hnm_eq ▸ hnm)
  have h4Db : 4 * (D : ℚ) * z.im ^ 2 = ((m ^ 2 - 4 * k : ℤ) : ℚ) := by
    push_cast
    linear_combination (2 * z.re + (m : ℚ)) * hm - 4 * hk
  have hnum_den : 4 * D * z.im.num ^ 2 = (m ^ 2 - 4 * k) * (z.im.den : ℤ) ^ 2 := by
    have hqeq : z.im = (z.im.num : ℚ) / (z.im.den : ℚ) := (Rat.num_div_den z.im).symm
    have hden0 : (z.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.im.den_nz
    rw [hqeq] at h4Db
    have h1 : 4 * (D : ℚ) * (z.im.num : ℚ) ^ 2 = ((m ^ 2 - 4 * k : ℤ) : ℚ) * (z.im.den : ℚ) ^ 2 := by
      field_simp [hden0] at h4Db
      linarith
    exact_mod_cast h1
  have hcop : IsCoprime z.im.num (z.im.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr z.im.reduced
  have hcop_sq : IsCoprime (z.im.num ^ 2) ((z.im.den : ℤ) ^ 2) := (hcop.pow_left).pow_right
  have hden_dvd_4D : (z.im.den : ℤ) ^ 2 ∣ 4 * D := by
    have h1 : (z.im.den : ℤ) ^ 2 ∣ (4 * D) * z.im.num ^ 2 := ⟨m ^ 2 - 4 * k, by linarith⟩
    exact hcop_sq.symm.dvd_of_dvd_mul_right h1
  have hden_eq : z.im.den = 1 ∨ z.im.den = 2 := by
    by_cases h2 : 2 ∣ z.im.den
    · obtain ⟨t, ht⟩ := h2
      have ht_dvd : (t : ℤ) ^ 2 ∣ D := by
        obtain ⟨c, hc⟩ := hden_dvd_4D
        refine ⟨c, ?_⟩
        rw [ht] at hc
        push_cast at hc
        linarith
      have ht1 : t = 1 := squarefree_no_sq_dvd hsf ht_dvd
      right; omega
    · have hcop2 : IsCoprime ((z.im.den : ℤ) ^ 2) (4 : ℤ) := by
        have hodd : IsCoprime (z.im.den : ℤ) 2 := by
          have : Nat.Coprime z.im.den 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
          exact_mod_cast this.isCoprime
        have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
        rw [h4]
        exact (hodd.pow_left).pow_right
      have hdvdD : (z.im.den : ℤ) ^ 2 ∣ D := hcop2.dvd_of_dvd_mul_left hden_dvd_4D
      left; exact squarefree_no_sq_dvd hsf hdvdD
  rcases hden_eq with h1 | h2
  · have hzim : z.im = (z.im.num : ℚ) := by
      rw [← Rat.num_div_den z.im, h1]; simp
    have hm2 : m ^ 2 = 4 * (k + D * z.im.num ^ 2) := by
      rw [h1] at hnum_den
      norm_num at hnum_den
      linarith
    have hm_even : 2 ∣ m := by
      have h4m : (2 : ℤ) ∣ m * m := ⟨2 * (k + D * z.im.num ^ 2), by linarith⟩
      exact Int.prime_two.dvd_or_dvd h4m |>.elim id id
    obtain ⟨a, ha⟩ := hm_even
    have hzre : z.re = (a : ℚ) := by
      rw [ha] at hm; push_cast at hm; linarith
    refine ⟨⟨a, z.im.num⟩, ?_⟩
    ext
    · change (a : ℚ) = z.re; exact hzre.symm
    · change (z.im.num : ℚ) = z.im; exact hzim.symm
  · exfalso
    rw [h2] at hnum_den
    norm_num at hnum_den
    have h4 : m ^ 2 - D * z.im.num ^ 2 = 4 * k := by linarith
    have hodd : z.im.num % 2 ≠ 0 := by
      intro heven
      have h2num : (2 : ℤ) ∣ z.im.num := Int.dvd_of_emod_eq_zero heven
      have h2den : (2 : ℤ) ∣ (z.im.den : ℤ) := by rw [h2]; exact dvd_refl 2
      have h1 : (2 : ℤ) ∣ 1 := by
        obtain ⟨x, y, hxy⟩ := hcop
        rw [← hxy]
        exact dvd_add (dvd_mul_of_dvd_right h2num x) (dvd_mul_of_dvd_right h2den y)
      omega
    have hnum_sq_mod4 : z.im.num ^ 2 % 4 = 1 := by
      set t : ℤ := z.im.num / 2
      have hdecomp : z.im.num = 2 * t + 1 := by omega
      have hsq : z.im.num ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [hdecomp]; ring
      omega
    have hm_sq_mod4 : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
      set t : ℤ := m / 4
      have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hm4 with h | h | h | h
      · left
        have hdecomp : m = 4 * t := by omega
        have hsq : m ^ 2 = 4 * (4 * t ^ 2) := by rw [hdecomp]; ring
        omega
      · right
        have hdecomp : m = 4 * t + 1 := by omega
        have hsq : m ^ 2 = 4 * (4 * t ^ 2 + 2 * t) + 1 := by rw [hdecomp]; ring
        omega
      · left
        have hdecomp : m = 4 * t + 2 := by omega
        have hsq : m ^ 2 = 4 * (4 * t ^ 2 + 4 * t + 1) := by rw [hdecomp]; ring
        omega
      · right
        have hdecomp : m = 4 * t + 3 := by omega
        have hsq : m ^ 2 = 4 * (4 * t ^ 2 + 6 * t + 2) + 1 := by rw [hdecomp]; ring
        omega
    have hD_mod4 : (D * z.im.num ^ 2) % 4 = D % 4 := by
      rw [Int.mul_emod, hnum_sq_mod4, mul_one, Int.emod_emod]
    have hD01 : D % 4 = 0 ∨ D % 4 = 1 := by
      have hrel : (m ^ 2 - D * z.im.num ^ 2) % 4 = 0 := by rw [h4]; omega
      omega
    rcases hD01 with hD0 | hD1
    · have h4D : (2 : ℤ) ^ 2 ∣ D := by
        have hdiv : (4 : ℤ) ∣ D := Int.dvd_of_emod_eq_zero hD0
        convert hdiv using 1
        norm_num
      have h2eq1 : (2 : ℕ) = 1 := squarefree_no_sq_dvd hsf h4D
      omega
    · exact hmod hD1

private lemma norm_eq_cube_of_ideal_cube {D : ℤ} (hD : D < 0) (hsf : Squarefree D) (hmod : D % 4 ≠ 1)
    (I : Ideal (Zsqrtd D)) (u : Zsqrtd D) (hu : u ≠ 0) (hI : I ^ 3 = Ideal.span {u}) :
    ∃ m : ℕ, m ≠ 0 ∧ u.norm = (m : ℤ) ^ 3 := by
  have := quadField_fact hD
  have := numberField_quadField (D := D)
  let f : Zsqrtd D →+* NumberField.RingOfIntegers (QuadField D) :=
    { toFun := fun z => ⟨zsqrtdToQuad D z, isIntegral_zsqrtdToQuad D z⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let e : Zsqrtd D ≃+* NumberField.RingOfIntegers (QuadField D) :=
    RingEquiv.ofBijective f
      ⟨fun x y h => zsqrtdToQuad_injective D (congrArg Subtype.val h),
       fun ⟨z, hz⟩ => by
         obtain ⟨w, hw⟩ := int_mem_of_isIntegral_quad hsf hmod z hz
         exact ⟨w, Subtype.ext hw⟩⟩
  let I' : Ideal (NumberField.RingOfIntegers (QuadField D)) := I.map e.toRingHom
  have hI' : I' ^ 3 = Ideal.span {e u} := by
    rw [← Ideal.map_pow, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have habs : (Ideal.absNorm I') ^ 3 = (Algebra.norm ℤ (e u)).natAbs := by
    rw [← map_pow, hI', Ideal.absNorm_span_singleton]
  have hnorm_rat : (Algebra.norm ℤ (e u) : ℚ) = (u.norm : ℚ) := by
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (zsqrtdToQuad D u) = (u.norm : ℚ)
    rw [Algebra.norm_apply]
    have hdet := QuadraticAlgebra.det_toLinearMap_eq_norm (zsqrtdToQuad D u)
    change (DistribSMul.toLinearMap ℚ (QuadField D) (zsqrtdToQuad D u)).det = (u.norm : ℚ)
    rw [hdet]
    simp [QuadraticAlgebra.norm, zsqrtdToQuad, Zsqrtd.norm]
  have hnorm_int : Algebra.norm ℤ (e u) = u.norm := by exact_mod_cast hnorm_rat
  have hu_pos : 0 < u.norm := by
    simp only [Zsqrtd.norm]
    by_cases hr : u.re = 0
    · by_cases hi : u.im = 0
      · exfalso; exact hu (by ext <;> assumption)
      · nlinarith [sq_pos_of_ne_zero hi]
    · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg u.im]
  have hnat : u.norm.natAbs = (Ideal.absNorm I') ^ 3 := by
    rw [← hnorm_int, ← habs]
  have hm_ne : Ideal.absNorm I' ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hnat
    have := Int.natAbs_eq_zero.mp hnat
    omega
  refine ⟨Ideal.absNorm I', hm_ne, ?_⟩
  have hcast : ((u.norm.natAbs : ℕ) : ℤ) = u.norm := Int.natAbs_of_nonneg hu_pos.le
  rw [← hcast, hnat]
  push_cast
  rfl

/-! Part 3: Pure-cubic norm descent from `K(ω)` to `K` via cofactor inversion -/

private lemma norm_form_cofactor {K : Type*} [Field K] {a b x y z : K}
    (hb : b ≠ 0) (h : x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z = b ^ 2) :
    let x' := (x ^ 2 - a * y * z) / b
    let y' := (a * z ^ 2 - x * y) / b
    let z' := (y ^ 2 - x * z) / b
    x' ^ 3 + a * y' ^ 3 + a ^ 2 * z' ^ 3 - 3 * a * x' * y' * z' = b := by
  dsimp only
  field_simp [hb]
  linear_combination (x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z + b ^ 2) * h

private lemma quad_star_fix_mem {K : Type*} [Field K] {α β : K} {w : QuadraticAlgebra K α β}
    (hstar : star w = w) (h2 : (2 : K) ≠ 0) :
    ∃ r : K, algebraMap K (QuadraticAlgebra K α β) r = w := by
  have him : -w.im = w.im := congrArg QuadraticAlgebra.im hstar
  have him0 : w.im = 0 := by
    have h1 : (2 : K) * w.im = 0 := by
      calc (2 : K) * w.im = w.im + w.im := two_mul _
        _ = (-w.im) + w.im := by rw [him]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h1).resolve_left h2
  refine ⟨w.re, ?_⟩
  ext
  · simp
  · simp [him0]

private lemma norm_descent_from_omega {K F : Type*} [Field K] [Field F]
    (φ : K →+* F) (σ : F →+* F)
    (hσ_inv : ∀ x : F, σ (σ x) = x)
    (hσ_fix : ∀ r : K, σ (φ r) = φ r)
    (hσ_mem : ∀ w : F, σ w = w → ∃ r : K, φ r = w)
    {a b : K} (hb : b ≠ 0)
    (hsol : ∃ x y z : F,
      x ^ 3 + φ a * y ^ 3 + (φ a) ^ 2 * z ^ 3 - 3 * φ a * x * y * z = φ b) :
    ∃ x y z : K, x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z = b := by
  obtain ⟨x, y, z, hxyz⟩ := hsol
  set aF := φ a
  set bF := φ b
  have haF : σ aF = aF := hσ_fix a
  have hbF : σ bF = bF := hσ_fix b
  have hσ_eq :
      (σ x) ^ 3 + aF * (σ y) ^ 3 + aF ^ 2 * (σ z) ^ 3 -
        3 * aF * (σ x) * (σ y) * (σ z) = bF := by
    have h1 := congrArg σ hxyz
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, haF, hbF] at h1
    exact h1
  let X2 := x * σ x + aF * (y * σ z + z * σ y)
  let Y2 := x * σ y + y * σ x + aF * z * σ z
  let Z2 := x * σ z + y * σ y + z * σ x
  have hX2_σ : σ X2 = X2 := by
    simp only [X2, map_add, map_mul, hσ_inv, haF]; ring
  have hY2_σ : σ Y2 = Y2 := by
    simp only [Y2, map_add, map_mul, hσ_inv, haF]; ring
  have hZ2_σ : σ Z2 = Z2 := by
    simp only [Z2, map_add, map_mul, hσ_inv]; ring
  obtain ⟨x2, hx2⟩ := hσ_mem X2 hX2_σ
  obtain ⟨y2, hy2⟩ := hσ_mem Y2 hY2_σ
  obtain ⟨z2, hz2⟩ := hσ_mem Z2 hZ2_σ
  have hprod : X2 ^ 3 + aF * Y2 ^ 3 + aF ^ 2 * Z2 ^ 3 - 3 * aF * X2 * Y2 * Z2 = bF ^ 2 := by
    have hmul :
        X2 ^ 3 + aF * Y2 ^ 3 + aF ^ 2 * Z2 ^ 3 - 3 * aF * X2 * Y2 * Z2 =
          (x ^ 3 + aF * y ^ 3 + aF ^ 2 * z ^ 3 - 3 * aF * x * y * z) *
            ((σ x) ^ 3 + aF * (σ y) ^ 3 + aF ^ 2 * (σ z) ^ 3 -
              3 * aF * (σ x) * (σ y) * (σ z)) := by
      dsimp only [X2, Y2, Z2]; ring
    rw [hmul, hxyz, hσ_eq, sq]
  have hprodK : x2 ^ 3 + a * y2 ^ 3 + a ^ 2 * z2 ^ 3 - 3 * a * x2 * y2 * z2 = b ^ 2 := by
    apply φ.injective
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    rw [hx2, hy2, hz2]
    exact hprod
  exact ⟨(x2 ^ 2 - a * y2 * z2) / b, (a * z2 ^ 2 - x2 * y2) / b, (y2 ^ 2 - x2 * z2) / b,
    norm_form_cofactor hb hprodK⟩

private def biquadStarHom {K : Type*} [Field K]
    [Fact (∀ r : K, r ^ 2 ≠ (-1 : K) + (-1 : K) * r)] :
    QuadraticAlgebra K (-1) (-1) →+* QuadraticAlgebra K (-1) (-1) where
  toFun := star
  map_one' := star_one _
  map_mul' x y := by rw [star_mul, mul_comm]
  map_zero' := star_zero _
  map_add' := star_add

/-! Part 4: Explicit birational map from cubic norm solutions to `K`-points on the cubic surface -/

private lemma cubic_surface_of_norm {K : Type*} [Field K]
    {u ubar v vbar lam : K} (hu : u ≠ 0) (hlam : lam ≠ 0)
    (hrel : ubar / u = -(lam ^ 3)⁻¹ * ((v / u) * (-vbar / u)))
    (hsol : ∃ x y z : K,
      x ^ 3 + (v / u) * y ^ 3 + (v / u) ^ 2 * z ^ 3 - 3 * (v / u) * x * y * z = -vbar / u) :
    ∃ X Y Z W : K, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ W ≠ 0) ∧
      u * X ^ 3 - ubar * Y ^ 3 - v * Z ^ 3 + vbar * W ^ 3 = 0 := by
  obtain ⟨x, y, z, hxyz⟩ := hsol
  by_cases hyz : y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hyz
    refine ⟨x, 0, 0, 1, Or.inr (Or.inr (Or.inr one_ne_zero)), ?_⟩
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero, one_pow, mul_one] at hxyz ⊢
    have h1 : u * x ^ 3 = -vbar := by
      rw [hxyz]; field_simp [hu]
    linear_combination h1
  · refine ⟨x * y - (v / u) * z ^ 2, lam * z, x * z - y ^ 2, y, ?_, ?_⟩
    · by_cases hy : y = 0
      · have hz : z ≠ 0 := fun hz0 => hyz ⟨hy, hz0⟩
        exact Or.inr (Or.inl (mul_ne_zero hlam hz))
      · exact Or.inr (Or.inr (Or.inr hy))
    · have hid :
          (x * y - (v / u) * z ^ 2) ^ 3 - (v / u) * (x * z - y ^ 2) ^ 3 =
            (x ^ 3 + (v / u) * y ^ 3 + (v / u) ^ 2 * z ^ 3 - 3 * (v / u) * x * y * z) *
              (y ^ 3 - (v / u) * z ^ 3) := by
        ring
      rw [hxyz] at hid
      have hlam3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam
      have hubar : ubar = -(lam ^ 3)⁻¹ * (u * ((v / u) * (-vbar / u))) := by
        have h1 := congrArg (u * ·) hrel
        field_simp [hu, hlam3] at h1 ⊢
        linear_combination h1
      have hmul := congrArg (u * ·) hid
      rw [hubar]
      field_simp [hu, hlam3] at hmul ⊢
      linear_combination hmul

/-! Part 5: Explicit secant-line Galois descent from `K`-points to rational points -/

private lemma quad_descent_to_rat {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    (u v : Zsqrtd D)
    (hK : ∃ X Y Z W : QuadField D, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ W ≠ 0) ∧
      zsqrtdToQuad D u * X ^ 3 - star (zsqrtdToQuad D u) * Y ^ 3 -
        zsqrtdToQuad D v * Z ^ 3 + star (zsqrtdToQuad D v) * W ^ 3 = 0) :
    let f (z : Zsqrtd D) (r s : ℚ) : ℚ :=
      z.im * r ^ 3 + 3 * z.re * r ^ 2 * s + 3 * D * z.im * r * s ^ 2 + D * z.re * s ^ 3
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ≠ 0 ∧
      f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1) := by
  intro f
  obtain ⟨X, Y, Z, W, hne, hsurf⟩ := hK
  set uK := zsqrtdToQuad D u
  set vK := zsqrtdToQuad D v
  let F : QuadField D → QuadField D → QuadField D → QuadField D → QuadField D :=
    fun x y z w => uK * x ^ 3 - star uK * y ^ 3 - vK * z ^ 3 + star vK * w ^ 3
  have hF_star : ∀ x y z w : QuadField D,
      F (star y) (star x) (star w) (star z) = -star (F x y z w) := by
    intro x y z w
    simp only [F, star_add, star_sub, star_mul, star_pow, star_star]
    ring
  have hFP : F X Y Z W = 0 := hsurf
  have hFP' : F (star Y) (star X) (star W) (star Z) = 0 := by
    rw [hF_star, hFP, star_zero, neg_zero]
  set α : QuadField D :=
    uK * X ^ 2 * star Y - star uK * Y ^ 2 * star X - vK * Z ^ 2 * star W + star vK * W ^ 2 * star Z
  set β : QuadField D :=
    uK * X * (star Y) ^ 2 - star uK * Y * (star X) ^ 2 - vK * Z * (star W) ^ 2 + star vK * W * (star Z) ^ 2
  have hβ_eq : β = -star α := by
    simp only [α, β, star_add, star_sub, star_mul, star_pow, star_star]
    ring
  have hline : ∀ s t : QuadField D,
      F (s * X + t * star Y) (s * Y + t * star X) (s * Z + t * star W) (s * W + t * star Z) =
        3 * s * t * (s * α + t * β) := by
    intro s t
    have hid :
        F (s * X + t * star Y) (s * Y + t * star X) (s * Z + t * star W) (s * W + t * star Z) =
          s ^ 3 * F X Y Z W + 3 * s ^ 2 * t * α + 3 * s * t ^ 2 * β +
            t ^ 3 * F (star Y) (star X) (star W) (star Z) := by
      simp only [F, α, β]
      ring
    rw [hid, hFP, hFP']
    ring
  have h2ne : (2 : QuadField D) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] at hre
    norm_num at hre
  have hex_inv : ∃ Q0 Q2 : QuadField D, (Q0 ≠ 0 ∨ Q2 ≠ 0) ∧ F Q0 (star Q0) Q2 (star Q2) = 0 := by
    by_cases hα : α = 0
    · have hβ0 : β = 0 := by rw [hβ_eq, hα, star_zero, neg_zero]
      let sqD : QuadField D := ⟨0, 1⟩
      have hsqD_star : star sqD = -sqD := by ext <;> simp [sqD]
      have hsqD_ne : sqD ≠ 0 := by
        intro h0
        have := congrArg QuadraticAlgebra.im h0
        norm_num [sqD] at this
      by_cases hsum : X + star Y = 0 ∧ Z + star W = 0
      · refine ⟨sqD * X + (-sqD) * star Y, sqD * Z + (-sqD) * star W, ?_, ?_⟩
        · by_contra hboth
          push Not at hboth
          have h1 : X - star Y = 0 := by
            have : sqD * (X - star Y) = 0 := by linear_combination hboth.1
            exact (mul_eq_zero.mp this).resolve_left hsqD_ne
          have h2 : Z - star W = 0 := by
            have : sqD * (Z - star W) = 0 := by linear_combination hboth.2
            exact (mul_eq_zero.mp this).resolve_left hsqD_ne
          have hX0 : X = 0 := by
            have h2X : (2 : QuadField D) * X = 0 := by linear_combination hsum.1 + h1
            exact (mul_eq_zero.mp h2X).resolve_left h2ne
          have hY0 : Y = 0 := by
            have : star Y = 0 := by linear_combination hsum.1 - hX0
            simpa using congrArg star this
          have hZ0 : Z = 0 := by
            have h2Z : (2 : QuadField D) * Z = 0 := by linear_combination hsum.2 + h2
            exact (mul_eq_zero.mp h2Z).resolve_left h2ne
          have hW0 : W = 0 := by
            have : star W = 0 := by linear_combination hsum.2 - hZ0
            simpa using congrArg star this
          rcases hne with h | h | h | h <;> contradiction
        · have hs0 : star (sqD * X + (-sqD) * star Y) = sqD * Y + (-sqD) * star X := by
            simp only [star_add, star_mul, star_neg, star_star, hsqD_star]; ring
          have hs2 : star (sqD * Z + (-sqD) * star W) = sqD * W + (-sqD) * star Z := by
            simp only [star_add, star_mul, star_neg, star_star, hsqD_star]; ring
          rw [hs0, hs2, hline sqD (-sqD), hα, hβ0]
          ring
      · refine ⟨1 * X + 1 * star Y, 1 * Z + 1 * star W, ?_, ?_⟩
        · simp only [one_mul]
          by_contra hboth
          push Not at hboth
          exact hsum hboth
        · have hs0 : star (1 * X + 1 * star Y) = 1 * Y + 1 * star X := by
            simp only [one_mul, star_add, star_star]; ring
          have hs2 : star (1 * Z + 1 * star W) = 1 * W + 1 * star Z := by
            simp only [one_mul, star_add, star_star]; ring
          rw [hs0, hs2, hline 1 1, hα, hβ0]
          ring
    · refine ⟨β * X + (-α) * star Y, β * Z + (-α) * star W, ?_, ?_⟩
      · by_contra hboth
        push Not at hboth
        have hY_eq : star Y = (β / α) * X := by
          have h1 : α * star Y = β * X := by linear_combination -hboth.1
          field_simp [hα]; linear_combination h1
        have hW_eq : star W = (β / α) * Z := by
          have h1 : α * star W = β * Z := by linear_combination -hboth.2
          field_simp [hα]; linear_combination h1
        have hstarβ : star β = -α := by rw [hβ_eq, star_neg, star_star]
        have hX_eq : star X = (β / α) * Y := by
          have hsb := congrArg star hboth.1
          simp only [star_add, star_mul, star_neg, star_star, star_zero, hstarβ] at hsb
          have h1 : α * star X = β * Y := by
            rw [hβ_eq]
            linear_combination -hsb
          field_simp [hα]; linear_combination h1
        have hZ_eq : star Z = (β / α) * W := by
          have hsb := congrArg star hboth.2
          simp only [star_add, star_mul, star_neg, star_star, star_zero, hstarβ] at hsb
          have h1 : α * star Z = β * W := by
            rw [hβ_eq]
            linear_combination -hsb
          field_simp [hα]; linear_combination h1
        have hα0 : α = 0 := by
          have h1 : α = (β / α) * F X Y Z W := by
            calc α = uK * X ^ 2 * star Y - star uK * Y ^ 2 * star X -
                    vK * Z ^ 2 * star W + star vK * W ^ 2 * star Z := rfl
              _ = (β / α) * (uK * X ^ 3 - star uK * Y ^ 3 - vK * Z ^ 3 + star vK * W ^ 3) := by
                    rw [hY_eq, hX_eq, hW_eq, hZ_eq]; ring
              _ = (β / α) * F X Y Z W := rfl
          rw [h1, hFP, mul_zero]
        exact hα hα0
      · have hs0 : star (β * X + (-α) * star Y) = β * Y + (-α) * star X := by
          simp only [star_add, star_mul, star_neg, star_star, hβ_eq]; ring
        have hs2 : star (β * Z + (-α) * star W) = β * W + (-α) * star Z := by
          simp only [star_add, star_mul, star_neg, star_star, hβ_eq]; ring
        rw [hs0, hs2, hline β (-α)]
        ring
  obtain ⟨Q0, Q2, hQne, hFQ⟩ := hex_inv
  refine ⟨!![Q0.re, Q0.im; Q2.re, Q2.im], ?_, ?_⟩
  · intro hA0
    have h00 : Q0.re = 0 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hA0
    have h01 : Q0.im = 0 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hA0
    have h10 : Q2.re = 0 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hA0
    have h11 : Q2.im = 0 := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) hA0
    rcases hQne with h0 | h2
    · exact h0 (by ext <;> simp [h00, h01])
    · exact h2 (by ext <;> simp [h10, h11])
  · have him : (F Q0 (star Q0) Q2 (star Q2)).im = 0 := by
      rw [hFQ]; exact QuadraticAlgebra.im_zero
    have hcalc : (F Q0 (star Q0) Q2 (star Q2)).im =
        2 * (f u Q0.re Q0.im - f v Q2.re Q2.im) := by
      simp only [F, uK, vK, f, pow_succ, pow_zero, one_mul,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        zsqrtdToQuad_re, zsqrtdToQuad_im]
      ring
    rw [hcalc] at him
    change f u Q0.re Q0.im = f v Q2.re Q2.im
    linarith

private lemma apply_H1_H2 {F : Type} [Field F] [NumberField F]
    (h1 : H1) (h2 : H2) {D : ℤ} (hD : D < 0) (hsf : Squarefree D) (hmod : D % 4 ≠ 1)
    {I J : Ideal (Zsqrtd D)} {u v : Zsqrtd D} (hu : u ≠ 0) (hv : v ≠ 0)
    (hI : I ^ 3 = Ideal.span {u}) (hJ : J ^ 3 = Ideal.span {v})
    (w0 s : F) (hw0 : w0 ^ 2 + w0 + 1 = 0) (hs : s ^ 2 = (D : F))
    (a b : F) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ((v.re : F) + (v.im : F) * s) / ((u.re : F) + (u.im : F) * s) = a)
    (hb : -((v.re : F) - (v.im : F) * s) / ((u.re : F) + (u.im : F) * s) = b) :
    ∃ x y z : F, x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z = b := by
  refine h1 F w0 a b hw0 ha0 hb0 fun w => ?_
  obtain ⟨x, y, z, hxyz⟩ := h2 D hD hsf hmod I J u v hu hv hI hJ F s hs w
  rw [ha, hb] at hxyz
  exact ⟨x, y, z, hxyz⟩

private lemma omega_sq_add_add_one {K : Type*} [Field K]
    [Fact (∀ r : K, r ^ 2 ≠ (-1 : K) + (-1 : K) * r)] :
    let w0 : QuadraticAlgebra K (-1) (-1) := ⟨0, 1⟩
    w0 ^ 2 + w0 + 1 = 0 := by
  intro w0
  ext <;> simp [w0, sq]

private lemma biquad_s_sq {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    [Fact (∀ r : QuadField D, r ^ 2 ≠ (-1 : QuadField D) + (-1 : QuadField D) * r)] :
    (algebraMap (QuadField D) (BiquadField D) ⟨0, 1⟩) ^ 2 = (D : BiquadField D) := by
  have hsq : (⟨0, 1⟩ : QuadField D) ^ 2 = (D : QuadField D) := by
    ext <;> simp [sq, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  rw [← map_pow, hsq, map_intCast]

private lemma biquad_map_zsqrtd {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    [Fact (∀ r : QuadField D, r ^ 2 ≠ (-1 : QuadField D) + (-1 : QuadField D) * r)]
    (z : Zsqrtd D) :
    (z.re : BiquadField D) + (z.im : BiquadField D) *
      algebraMap (QuadField D) (BiquadField D) ⟨0, 1⟩ =
      algebraMap (QuadField D) (BiquadField D) (zsqrtdToQuad D z) := by
  have hz : zsqrtdToQuad D z = (z.re : QuadField D) + (z.im : QuadField D) * ⟨0, 1⟩ := by
    ext <;> simp [zsqrtdToQuad_re, zsqrtdToQuad_im, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast]
  rw [hz, map_add, map_mul, map_intCast, map_intCast]

private lemma biquad_map_star_zsqrtd {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    [Fact (∀ r : QuadField D, r ^ 2 ≠ (-1 : QuadField D) + (-1 : QuadField D) * r)]
    (z : Zsqrtd D) :
    (z.re : BiquadField D) - (z.im : BiquadField D) *
      algebraMap (QuadField D) (BiquadField D) ⟨0, 1⟩ =
      algebraMap (QuadField D) (BiquadField D) (star (zsqrtdToQuad D z)) := by
  have hz : star (zsqrtdToQuad D z) = (z.re : QuadField D) - (z.im : QuadField D) * ⟨0, 1⟩ := by
    ext <;> simp [zsqrtdToQuad_re, zsqrtdToQuad_im, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast]
  rw [hz, map_sub, map_mul, map_intCast, map_intCast]

private lemma quad_mul_star_eq_cube {D : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    (z : Zsqrtd D) {m : ℕ} (hm : z.norm = (m : ℤ) ^ 3) :
    zsqrtdToQuad D z * star (zsqrtdToQuad D z) = (m : QuadField D) ^ 3 := by
  have hpow : (m : QuadField D) ^ 3 = algebraMap ℚ (QuadField D) ((m : ℚ) ^ 3) := by
    rw [map_pow, map_natCast]
  rw [hpow]
  ext
  · change (zsqrtdToQuad D z * star (zsqrtdToQuad D z)).re = (m : ℚ) ^ 3
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, zsqrtdToQuad_re, zsqrtdToQuad_im]
    have hmQ : (z.norm : ℚ) = (m : ℚ) ^ 3 := by exact_mod_cast hm
    rw [← hmQ]
    simp [Zsqrtd.norm]; ring
  · change (zsqrtdToQuad D z * star (zsqrtdToQuad D z)).im = 0
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, zsqrtdToQuad_re, zsqrtdToQuad_im]
    ring

private lemma main_algebraic_step {K F : Type} [Field K] [Field F] [NumberField F]
    (h1 : H1) (h2 : H2) {D : ℤ} (hD : D < 0) (hsf : Squarefree D) (hmod : D % 4 ≠ 1)
    {I J : Ideal (Zsqrtd D)} {u v : Zsqrtd D} (hu : u ≠ 0) (hv : v ≠ 0)
    (hI : I ^ 3 = Ideal.span {u}) (hJ : J ^ 3 = Ideal.span {v})
    (φ : K →+* F) (σ : F →+* F)
    (hσ_inv : ∀ x : F, σ (σ x) = x)
    (hσ_fix : ∀ r : K, σ (φ r) = φ r)
    (hσ_mem : ∀ w : F, σ w = w → ∃ r : K, φ r = w)
    (w0 s : F) (hw0 : w0 ^ 2 + w0 + 1 = 0) (hs : s ^ 2 = (D : F))
    (uK ubarK vK vbarK : K) (huK : uK ≠ 0) (hvK : vK ≠ 0) (hvbarK : vbarK ≠ 0)
    (m n : ℕ) (hm0 : (m : K) ≠ 0) (hn0 : (n : K) ≠ 0)
    (hmu : uK * ubarK = (m : K) ^ 3) (hnv : vK * vbarK = (n : K) ^ 3)
    (hmap_u : (u.re : F) + (u.im : F) * s = φ uK)
    (hmap_v : (v.re : F) + (v.im : F) * s = φ vK)
    (hmap_vbar : (v.re : F) - (v.im : F) * s = φ vbarK) :
    ∃ X Y Z W : K, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ W ≠ 0) ∧
      uK * X ^ 3 - ubarK * Y ^ 3 - vK * Z ^ 3 + vbarK * W ^ 3 = 0 := by
  have haK : vK / uK ≠ 0 := div_ne_zero hvK huK
  have hbK : -vbarK / uK ≠ 0 := div_ne_zero (neg_ne_zero.mpr hvbarK) huK
  have ha_eq : (((v.re : F) + (v.im : F) * s) / ((u.re : F) + (u.im : F) * s)) =
      φ (vK / uK) := by
    rw [hmap_u, hmap_v, ← map_div₀]
  have hb_eq : (-((v.re : F) - (v.im : F) * s) / ((u.re : F) + (u.im : F) * s)) =
      φ (-vbarK / uK) := by
    rw [hmap_u, hmap_vbar, ← map_neg, ← map_div₀]
  have hglobF := apply_H1_H2 h1 h2 hD hsf hmod hu hv hI hJ w0 s hw0 hs
    (φ (vK / uK)) (φ (-vbarK / uK))
    ((map_ne_zero φ).mpr haK) ((map_ne_zero φ).mpr hbK)
    ha_eq hb_eq
  have hglobK := norm_descent_from_omega φ σ hσ_inv hσ_fix hσ_mem hbK hglobF
  have hlam : (n : K) / (m : K) ≠ 0 := div_ne_zero hn0 hm0
  have hrel : ubarK / uK = -(((n : K) / (m : K)) ^ 3)⁻¹ * ((vK / uK) * (-vbarK / uK)) := by
    have h1 : uK * ubarK * (n : K) ^ 3 = (m : K) ^ 3 * (vK * vbarK) := by
      rw [hmu, hnv]
    field_simp [huK, hm0, hn0]
    linear_combination h1
  exact cubic_surface_of_norm huK hlam hrel hglobK

end Proof

theorem main : H1 → H2 → OMA.R_mo_39801_R1.H1 := by
  open scoped QuadraticAlgebra in
  intro h1 h2 D hD hsf hmod I J u v hu hv hI hJ _hij
  have := quadField_fact hD
  have := quadOmega_fact (D := D) hsf hmod
  have := numberField_biquadField (D := D)
  obtain ⟨m, hm0, hum⟩ := norm_eq_cube_of_ideal_cube hD hsf hmod I u hu hI
  obtain ⟨n, hn0, hvn⟩ := norm_eq_cube_of_ideal_cube hD hsf hmod J v hv hJ
  have huK : zsqrtdToQuad D u ≠ 0 := fun h => hu (zsqrtdToQuad_injective D (by simpa using h))
  have hvK : zsqrtdToQuad D v ≠ 0 := fun h => hv (zsqrtdToQuad_injective D (by simpa using h))
  have hvbarK : star (zsqrtdToQuad D v) ≠ 0 := fun h => hvK (by simpa using congrArg star h)
  have h2K : (2 : QuadField D) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] at hre
    norm_num at hre
  have hKpt := main_algebraic_step (K := QuadField D) (F := BiquadField D)
    h1 h2 hD hsf hmod hu hv hI hJ
    (algebraMap (QuadField D) (BiquadField D))
    (biquadStarHom (K := QuadField D))
    (fun x => star_star x)
    (fun r => by ext <;> simp [biquadStarHom])
    (fun w hw => quad_star_fix_mem hw h2K)
    ⟨0, 1⟩ (algebraMap (QuadField D) (BiquadField D) ⟨0, 1⟩)
    (omega_sq_add_add_one (K := QuadField D)) (biquad_s_sq (D := D))
    (zsqrtdToQuad D u) (star (zsqrtdToQuad D u)) (zsqrtdToQuad D v) (star (zsqrtdToQuad D v))
    huK hvK hvbarK
    m n (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr hn0)
    (quad_mul_star_eq_cube u hum) (quad_mul_star_eq_cube v hvn)
    (biquad_map_zsqrtd u) (biquad_map_zsqrtd v) (biquad_map_star_zsqrtd v)
  exact quad_descent_to_rat u v hKpt

end OMA.R_mo_39801_R1_H1_R1
