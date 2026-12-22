import OMAReductions.R_wp_agrawal_s_conjecture_R1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib

/-!
# Reduction `wp-agrawal-s-conjecture.R1.H3.R3`

`H3` is the prime-modulus core of Agrawal's conjecture.  This file cuts it at the
smallest prime modulus, `p = 5`:

* `H1` is the `p = 5` case, stated as pure quadratic arithmetic in the golden-ratio
  ring: the two `n ≡ 2, 3 (mod 5)` branches of the `r = 5` test must fail.  By the
  exact characterisation of the `r = 5` hypothesis (`hyp_five_iff`, proved below) this
  is *equivalent* to Agrawal's hypothesis at `r = 5`.
* `H2` is the remaining range `7 ≤ p`, with `Odd n` in place of the even-`n` case.

`main` disposes of even `n` and derives `H1`'s data from the parent hypothesis via
`hyp_five_iff`, so `H1` and `H2` imply `H3`.

Credit: the exclusion of even `n` (`reciprocal_odd`) is adapted from the merged proof
`proofs/AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H1.lean` (@steveDOTdigital, PR #18212), as in
`reductions/wp-agrawal-s-conjecture.R2.lean`.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3

/-! ## Even `n` is excluded -/

private theorem reciprocal_odd {n p m : ℕ} (hm : 2 < m)
    (hp : p.Prime) (hc : n.Coprime p)
    (h : (X ^ p - 1 : Polynomial (ZMod m)) ∣
      (X - 1) ^ n - (X ^ n - 1)) : Odd n := by
  let R := AddMonoidAlgebra (ZMod m) (ZMod p)
  let a : R := AddMonoidAlgebra.single 1 1
  let b : R := AddMonoidAlgebra.single (-1) 1
  have ab : a * b = 1 := by
    change AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) *
      AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod m) = 1
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have ap : a ^ p = 1 := by
    change AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) ^ p = 1
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have bp : b ^ p = 1 := by
    change AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod m) ^ p = 1
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have eval (u : R) (hu : u ^ p = 1) : (u - 1) ^ n = u ^ n - 1 := by
    have hv := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
      (algebraMap (ZMod m) R) u h (by simp [Polynomial.eval₂_pow, hu])
    simpa [Polynomial.eval₂_pow, sub_eq_zero] using hv
  apply Nat.not_even_iff_odd.mp
  intro he
  have hx : a * (b - 1) = -(a - 1) := by rw [mul_sub, ab, mul_one, neg_sub]
  have habn : a ^ n * b ^ n = 1 := by rw [← mul_pow, ab, one_pow]
  have hrecip : a ^ n - 1 = 1 - a ^ n := calc
    a ^ n - 1 = (a - 1) ^ n := (eval a ap).symm
    _ = (-(a - 1)) ^ n := (he.neg_pow _).symm
    _ = a ^ n * (b - 1) ^ n := by rw [← hx, mul_pow]
    _ = 1 - a ^ n := by rw [eval b bp, mul_sub, habn, mul_one]
  have hn_cast : (n : ZMod p) ≠ 0 := by
    intro hz
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n p).mp hz) (dvd_refl p)
    rw [hc.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hcoeff : (a ^ n).coeff 0 = 0 := by
    change (AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod m) ^ n).coeff 0 = 0
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single]
    simp [Ne.symm hn_cast]
  have hdouble : a ^ n + a ^ n = (1 : R) + 1 := by linear_combination hrecip
  have htwo := congrArg (fun z : R => z.coeff 0) hdouble
  change ((a^n + a^n) : AddMonoidAlgebra (ZMod m) (ZMod p)).coeff 0 =
    ((1 : AddMonoidAlgebra (ZMod m) (ZMod p)) + 1).coeff 0 at htwo
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add] at htwo
  simp only [Finsupp.add_apply, hcoeff, AddMonoidAlgebra.coeff_one_zero, zero_add,
    one_add_one_eq_two] at htwo
  have hzero : (2 : ZMod m) = 0 := htwo.symm
  have hle := Nat.le_of_dvd (by decide : (0 : ℕ) < 2)
    ((ZMod.natCast_eq_zero_iff 2 m).mp hzero)
  omega

/-- An even composite `n > 1` has a prime-power divisor `m > 2`. -/
private lemma prime_power_divisor {n : ℕ} (_hn : 1 < n) (hnp : ¬ n.Prime) (hev : Even n) :
    ∃ m : ℕ, IsPrimePow m ∧ m ∣ n ∧ 2 < m := by
  have hn2 : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
  by_cases h4 : 4 ∣ n
  · exact ⟨4, (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩,
      h4, by decide⟩
  obtain ⟨k, hk⟩ := hev
  have hnot : ¬ 2 ∣ k := by
    rintro ⟨d, hd⟩
    exact h4 ⟨d, by omega⟩
  have hl : k ≠ 1 := by omega
  have prime : k.minFac.Prime := Nat.minFac_prime hl
  have gt : 2 < k.minFac := by
    have low := prime.two_le
    by_contra! hle
    have e : k.minFac = 2 := by omega
    exact hnot (e ▸ Nat.minFac_dvd k)
  have divides : k.minFac ∣ n := by
    rw [hk]
    exact dvd_add (Nat.minFac_dvd k) (Nat.minFac_dvd k)
  exact ⟨k.minFac, (isPrimePow_nat_iff _).mpr
    ⟨k.minFac, 1, prime, Nat.one_pos, pow_one _⟩, divides, gt⟩

/-- The divisibility hypothesis of `H3` is inconsistent with `n` even: reduced modulo a
prime-power divisor `m > 2` of `n` it makes `n` odd. -/
private lemma not_even_of_div {n p : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hp : p.Prime) (hc : n.Coprime p)
    (h : ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ¬ Even n := by
  intro hev
  obtain ⟨m, _, hmn, hg⟩ := prime_power_divisor hn hnp hev
  have hq : n.minFac ≠ 0 := ((Nat.minFac_prime (by omega : n ≠ 1)).ne_zero)
  have hdiv : (X ^ p - 1 : Polynomial (ZMod m)) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    have h1 := (dvd_pow_self (X ^ p - 1 : Polynomial (ZMod n)) hq).trans h
    simpa using Polynomial.map_dvd (ZMod.castHom hmn (ZMod m)) h1
  exact (Nat.not_even_iff_odd.mpr (reciprocal_odd hg hp hc hdiv)) hev


noncomputable section

/-! ## Part 1: the ring identities at a primitive 5th root

All of these live in an arbitrary commutative ring containing an element `ζ` with
`1 + ζ + ζ² + ζ³ + ζ⁴ = 0`; the concrete `ζ` is `AdjoinRoot.root (cyclotomic 5 _)`.
Throughout, `θ = ζ³ - ζ²` (note `ζ - 1 = ζ³·θ`), `ε = -(ζ² + ζ³)` (the golden ratio,
`ε² = ε + 1`) and `θ' = ζ - ζ⁴`; they are written out in full in the statements. -/

private lemma zeta_pow_five {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) : ζ ^ 5 = 1 := by
  have key : ζ ^ 5 - 1 = (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
  rw [hζ, mul_zero] at key
  exact sub_eq_zero.mp key

private lemma zeta_pow_six {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ ^ 6 = ζ := by
  rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_add, hζ5, one_mul, pow_one]

private lemma zeta_pow_seven {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ ^ 7 = ζ ^ 2 := by
  rw [show (7 : ℕ) = 5 + 2 by norm_num, pow_add, hζ5, one_mul]

/-- `ζ - 1 = ζ³·θ`. -/
private lemma zeta_sub_one {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ - 1 = ζ ^ 3 * (ζ ^ 3 - ζ ^ 2) := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  rw [mul_sub, ← pow_add, ← pow_add, show 3 + 3 = 6 by norm_num,
    show 3 + 2 = 5 by norm_num, h6, hζ5]

/-- `θ² = ε - 3`. -/
private lemma theta_sq {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) ^ 2 = -(ζ ^ 2 + ζ ^ 3) - 3 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  ring_nf
  rw [h6, hζ5]
  linear_combination hζ

/-- `ε² = ε + 1`. -/
private lemma eps_sq {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (-(ζ ^ 2 + ζ ^ 3)) ^ 2 = -(ζ ^ 2 + ζ ^ 3) + 1 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  ring_nf
  rw [h6, hζ5]
  linear_combination hζ

/-- `θ·θ' = 2ε - 1`. -/
private lemma theta_mul_star {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) * (ζ - ζ ^ 4) = 2 * (-(ζ ^ 2 + ζ ^ 3)) - 1 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  have h7 : ζ ^ 7 = ζ ^ 2 := zeta_pow_seven hζ5
  ring_nf
  rw [h7, h6]
  linear_combination hζ

/-- `(ε - 3)·(-ε - 2) = 5`, hence `θ⁴·(-ε-2) = 5`: `θ` is a unit whenever `5` is. -/
private lemma cofactor_five {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) * ((ζ ^ 3 - ζ ^ 2) * (-(-(ζ ^ 2 + ζ ^ 3)) - 2)) = 5 := by
  have hsq : (ζ ^ 3 - ζ ^ 2) ^ 2 = -(ζ ^ 2 + ζ ^ 3) - 3 := theta_sq hζ hζ5
  have hesq : (-(ζ ^ 2 + ζ ^ 3)) ^ 2 = -(ζ ^ 2 + ζ ^ 3) + 1 := eps_sq hζ hζ5
  have h2 : (ζ ^ 3 - ζ ^ 2) * (ζ ^ 3 - ζ ^ 2) = -(ζ ^ 2 + ζ ^ 3) - 3 :=
    (pow_two _).symm.trans hsq
  rw [← mul_assoc, h2]
  linear_combination -hesq

/-- `θ` is a unit whenever `5` is. -/
private lemma theta_unit {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) (h5u : IsUnit (5 : S)) :
    IsUnit (ζ ^ 3 - ζ ^ 2) := by
  obtain ⟨u, hu⟩ := h5u
  have hmul := cofactor_five hζ hζ5
  refine IsUnit.of_mul_eq_one (b := (ζ ^ 3 - ζ ^ 2) * (-(-(ζ ^ 2 + ζ ^ 3)) - 2) * (↑u⁻¹)) ?_
  rw [← mul_assoc, hmul, ← hu, Units.mul_inv]

/-- `θ^(2k+1) = (ε-3)^k · θ`, from `θ² = ε - 3`. -/
private lemma theta_pow {S : Type*} [CommRing S] {θ ε : S} (hsq : θ ^ 2 = ε - 3) (k : ℕ) :
    θ ^ (2 * k + 1) = (ε - 3) ^ k * θ := by
  rw [pow_succ, pow_mul, hsq]

/-! ## Part 2: the concrete ring `ZMod n[X]/(Φ₅)`, with `Φ₅ = cyclotomic 5 (ZMod n)` -/

private lemma monic_Phi (n : ℕ) : (cyclotomic 5 (ZMod n)).Monic := cyclotomic.monic 5 (ZMod n)

private lemma natDegree_Phi (n : ℕ) [Nontrivial (ZMod n)] :
    (cyclotomic 5 (ZMod n)).natDegree = 4 := by
  rw [natDegree_cyclotomic, show (5 : ℕ).totient = 4 by decide]

/-- `Q = X² - X - 1` is monic. -/
private lemma monic_Q (R : Type*) [Ring R] [Nontrivial R] :
    (X ^ 2 - X - 1 : R[X]).Monic := by
  have hdeg : (X + C (1 : R) : R[X]).degree < (X ^ 2 : R[X]).degree := by
    rw [degree_X_add_C, degree_X_pow]
    norm_num
  have := Monic.sub_of_left (monic_X_pow 2 : (X ^ 2 : R[X]).Monic) hdeg
  have h : (X ^ 2 - X - 1 : R[X]) = X ^ 2 - (X + 1) := by rw [sub_sub]
  rw [h]
  exact this

/-- `1 + ζ + ζ² + ζ³ + ζ⁴ = 0` for `ζ` the root of `Φ₅`. -/
private lemma root_sum (n : ℕ) [Nontrivial (ZMod n)] :
    1 + AdjoinRoot.root (cyclotomic 5 (ZMod n)) + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 4 = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsum : (AdjoinRoot.mk (cyclotomic 5 (ZMod n)))
      (∑ i ∈ Finset.range 5, (X : (ZMod n)[X]) ^ i) = 0 := by
    rw [← cyclotomic_prime (ZMod n) 5]
    exact AdjoinRoot.mk_self
  simpa [Finset.sum_range_succ] using hsum

/-- `ζ⁵ = 1`. -/
private lemma root_pow_five (n : ℕ) [Nontrivial (ZMod n)] :
    AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 5 = 1 :=
  zeta_pow_five (root_sum n)

/-- `a + b·ε = 0` forces `a = b = 0`: `ε = -(ζ² + ζ³)` has degree 2 over
`ZMod n[X]/(Φ₅)`. -/
private lemma eps_indep (n : ℕ) [Fact (1 < n)] {a b : ZMod n}
    (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3))
    (h : AdjoinRoot.of (cyclotomic 5 (ZMod n)) b
      + AdjoinRoot.of (cyclotomic 5 (ZMod n)) a * ε = 0) :
    a = 0 ∧ b = 0 := by
  haveI : Nontrivial (ZMod n) := inferInstance
  have hbridge : AdjoinRoot.mk (cyclotomic 5 (ZMod n)) (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X])
      = AdjoinRoot.of (cyclotomic 5 (ZMod n)) b
        + AdjoinRoot.of (cyclotomic 5 (ZMod n)) a * ε := by
    simp only [hε, map_sub, map_add, map_mul, map_pow, map_neg, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    ring
  have hzero : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) = 0 := by
    have hp : AdjoinRoot.mk (cyclotomic 5 (ZMod n))
        (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) = 0 := by
      rw [hbridge, h]
    have hdvd : (cyclotomic 5 (ZMod n)) ∣ (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) :=
      AdjoinRoot.mk_eq_zero.mp hp
    by_contra hne
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hne hq
    have hdeg : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).natDegree ≤ 3 := by
      refine le_trans (natDegree_sub_le _ _) ?_
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [natDegree_C]; exact Nat.zero_le 3
      have hX : (X ^ 2 + X ^ 3 : (ZMod n)[X]).natDegree = 3 := by
        rw [show (X : (ZMod n)[X]) ^ 2 + X ^ 3 = X ^ 3 + X ^ 2 by ring,
          natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; norm_num)]
        rw [natDegree_X_pow]
      calc (C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).natDegree
          ≤ (X ^ 2 + X ^ 3 : (ZMod n)[X]).natDegree := natDegree_C_mul_le _ _
        _ = 3 := hX
    have hmul := (monic_Phi n).natDegree_mul' hq0
    rw [← hq] at hmul
    rw [natDegree_Phi] at hmul
    omega
  have hc0 : b = 0 := by
    have := congrArg (fun p : (ZMod n)[X] => p.coeff 0) hzero
    simpa using this
  refine ⟨?_, hc0⟩
  have hc2 := congrArg (fun p : (ZMod n)[X] => p.coeff 2) hzero
  have hcoeff : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).coeff 2 = -a := by
    simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_X_pow]
    norm_num
  rw [hcoeff] at hc2
  exact neg_eq_zero.mp hc2

/-! ## Part 2b: the divisibility bridge to `AdjoinRoot (cyclotomic 5)` -/

private lemma natDegree_Q (n : ℕ) [Nontrivial (ZMod n)] :
    (X ^ 2 - X - 1 : (ZMod n)[X]).natDegree = 2 := by
  have h : (X ^ 2 - X - 1 : (ZMod n)[X]) = X ^ 2 - (X + C 1) := by
    rw [show (1 : (ZMod n)[X]) = C 1 from C_1.symm, sub_sub]
  rw [h]
  have hlt : (X + C 1 : (ZMod n)[X]).natDegree < (X ^ 2 : (ZMod n)[X]).natDegree := by
    rw [natDegree_X_pow, natDegree_X_add_C]
    norm_num
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma eval₂_Q (n : ℕ) [Fact (1 < n)] (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3)) :
    eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε (X ^ 2 - X - 1 : (ZMod n)[X]) = 0 := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
  rw [hε]
  linear_combination eps_sq (root_sum n) (root_pow_five n)

private lemma Q_dvd_iff_eval (n : ℕ) [Fact (1 < n)] (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3)) (P : (ZMod n)[X]) :
    (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ P ↔
      eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε P = 0 := by
  constructor
  · rintro ⟨T, rfl⟩
    rw [eval₂_mul, eval₂_Q n ε hε, zero_mul]
  · intro hP
    have hQm : (X ^ 2 - X - 1 : (ZMod n)[X]).Monic := monic_Q (ZMod n)
    have hQ1 : (X ^ 2 - X - 1 : (ZMod n)[X]) ≠ 1 := by
      intro h1
      have h2 := natDegree_Q n
      rw [h1, natDegree_one] at h2
      exact absurd h2 (by norm_num)
    have hlt : (P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])).natDegree < 2 := by
      have h := natDegree_modByMonic_lt P hQm hQ1
      rwa [natDegree_Q n] at h
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one
      (p := P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])) (by omega)
    have hr : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
        (P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])) = 0 := by
      have hsplit := modByMonic_add_div P (X ^ 2 - X - 1 : (ZMod n)[X])
      have hcongr := congrArg (eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε) hsplit
      rw [eval₂_add, eval₂_mul, eval₂_Q n ε hε, zero_mul, hP, add_zero] at hcongr
      exact hcongr
    have hzero : P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X]) = 0 := by
      rw [hab] at hr
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at hr
      have hind := eps_indep n ε hε (a := a) (b := b) (by rw [add_comm]; exact hr)
      rw [hab, hind.1, hind.2]
      simp
    exact (modByMonic_eq_zero_iff_dvd hQm).mp hzero

private lemma X_sub_one_dvd_F {n : ℕ} (hn : 0 < n) :
    (X - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) := by
  have hroot : (((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])).IsRoot 1 := by
    rw [Polynomial.IsRoot.def]
    simp [zero_pow hn.ne']
  simpa using (dvd_iff_isRoot (a := (1 : ZMod n))).mpr hroot

private lemma X_pow_five_sub_one_eq (n : ℕ) [Fact (Nat.Prime 5)] :
    (X ^ 5 - 1 : (ZMod n)[X]) = (X - 1) * cyclotomic 5 (ZMod n) := by
  have h := geom_sum_mul (X : (ZMod n)[X]) 5
  rw [← h, ← cyclotomic_prime (ZMod n) 5]
  ring

private lemma Phi_dvd (n : ℕ) [Fact (Nat.Prime 5)] :
    (cyclotomic 5 (ZMod n)) ∣ (X ^ 5 - 1 : (ZMod n)[X]) :=
  ⟨X - 1, by rw [X_pow_five_sub_one_eq]; ring⟩

private lemma isCoprime_of_sub_mul_isUnit {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (a - b * c)) : IsCoprime a b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨↑u⁻¹, -(↑u⁻¹ * c), ?_⟩
  rw [show (↑u⁻¹ : R) * a + -(↑u⁻¹ * c) * b = ↑u⁻¹ * (a - b * c) by ring, ← hu,
    Units.inv_mul]

private lemma isCoprime_X_sub_one_Phi (n : ℕ) [Fact (1 < n)] (h5 : n.Coprime 5) :
    IsCoprime (X - 1 : (ZMod n)[X]) (cyclotomic 5 (ZMod n)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5u : IsUnit ((5 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 5 n).mpr h5.symm
  have hdvd : (X - 1 : (ZMod n)[X]) ∣ (cyclotomic 5 (ZMod n) - C 5) := by
    rw [show (X - 1 : (ZMod n)[X]) = X - C 1 by rw [C_1], dvd_iff_isRoot]
    simp [Polynomial.IsRoot, eval_one_cyclotomic_prime]
  obtain ⟨R, hR⟩ := hdvd
  have hdiff : (cyclotomic 5 (ZMod n)) - (X - 1) * R = C (5 : ZMod n) := by
    rw [← hR, sub_sub_cancel]
  have hunitC : IsUnit (C (5 : ZMod n) : (ZMod n)[X]) :=
    h5u.map (C : ZMod n →+* (ZMod n)[X])
  exact (isCoprime_of_sub_mul_isUnit (a := cyclotomic 5 (ZMod n)) (b := (X - 1 : (ZMod n)[X]))
    (c := R) (by rw [hdiff]; exact hunitC)).symm

private lemma hyp_iff_mk {n : ℕ} [Fact (1 < n)] (hn : 0 < n) (h5 : n.Coprime 5) :
    ((X ^ 5 - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])) ↔
      AdjoinRoot.mk (cyclotomic 5 (ZMod n)) ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · intro h
    exact AdjoinRoot.mk_eq_zero.mpr ((Phi_dvd n).trans h)
  · intro h
    have hPhi : (cyclotomic 5 (ZMod n)) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) :=
      AdjoinRoot.mk_eq_zero.mp h
    have hX : (X - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) :=
      X_sub_one_dvd_F hn
    have hmul := (isCoprime_X_sub_one_Phi n h5).mul_dvd hX hPhi
    rwa [← X_pow_five_sub_one_eq] at hmul

/-! ## Part 3: the main theorem -/

/-- The main theorem: for odd `n` coprime to `5`, Agrawal's hypothesis for `r = 5` is exactly
the exact form (`E5`) of the test, in terms of `Q = X² - X - 1`. -/
private theorem hyp_five_iff {n : ℕ} (hn : Odd n) (h5 : n.Coprime 5) :
    (X ^ 5 - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) ↔
    ((n % 5 = 1 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) - 1) ∧
     (n % 5 = 4 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) + 1) ∧
     (n % 5 = 2 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) ∧
     (n % 5 = 3 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1))) := by
  rcases eq_or_ne n 1 with h1 | h1
  · subst h1
    constructor
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        refine ⟨0, ?_⟩
        rw [show (1 - 1) / 2 = 0 by norm_num, pow_zero, sub_self, mul_zero]
      · intro hh
        exact absurd hh (by norm_num)
      · intro hh
        exact absurd hh (by norm_num)
      · intro hh
        exact absurd hh (by norm_num)
    · intro _
      exact ⟨0, by simp⟩
  · have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
    have hnpos : 0 < n := by omega
    haveI : Fact (1 < n) := ⟨by omega⟩
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hn5dvd : ¬ 5 ∣ n :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mp h5.symm
    have hn5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have h0 : n % 5 ≠ 0 := fun h => hn5dvd (Nat.dvd_of_mod_eq_zero h)
      have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
      omega
    -- name `ζ`, `θ = ζ³ - ζ²`, `ε = -(ζ² + ζ³)`, `θ' = ζ - ζ⁴` (opaque, with defining equations)
    obtain ⟨ζ, hζd⟩ : ∃ ζ : AdjoinRoot (cyclotomic 5 (ZMod n)),
        ζ = AdjoinRoot.root (cyclotomic 5 (ZMod n)) := ⟨_, rfl⟩
    obtain ⟨θ, hθd⟩ : ∃ θ : AdjoinRoot (cyclotomic 5 (ZMod n)), θ = ζ ^ 3 - ζ ^ 2 := ⟨_, rfl⟩
    obtain ⟨ε, hεd⟩ : ∃ ε : AdjoinRoot (cyclotomic 5 (ZMod n)), ε = -(ζ ^ 2 + ζ ^ 3) :=
      ⟨_, rfl⟩
    obtain ⟨θs, hθsd⟩ : ∃ θs : AdjoinRoot (cyclotomic 5 (ZMod n)), θs = ζ - ζ ^ 4 := ⟨_, rfl⟩
    have hε' : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
        + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3) := by rw [hεd, hζd]
    have hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by rw [hζd]; exact root_sum n
    have hζ5 : ζ ^ 5 = 1 := zeta_pow_five hζ
    have hsq : θ ^ 2 = ε - 3 := by rw [hθd, hεd]; exact theta_sq hζ hζ5
    have hmulstar : θ * θs = 2 * ε - 1 := by
      rw [hθd, hθsd, hεd]; exact theta_mul_star hζ hζ5
    have hsub : ζ - 1 = ζ ^ 3 * θ := by rw [hθd]; exact zeta_sub_one hζ5
    have hθ : IsUnit θ := by
      have h5u : IsUnit (5 : AdjoinRoot (cyclotomic 5 (ZMod n))) := by
        have h := IsUnit.map (AdjoinRoot.of (cyclotomic 5 (ZMod n)))
          ((ZMod.isUnit_iff_coprime 5 n).mpr h5.symm)
        rwa [show (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ((5 : ℕ)) =
          (5 : AdjoinRoot (cyclotomic 5 (ZMod n))) from map_natCast _ 5] at h
      rw [hθd]
      exact theta_unit hζ hζ5 h5u
    have h5n : ζ ^ (5 * n) = 1 := by
      rw [pow_mul, hζ5, one_pow]
    have hth : θ ^ n = (ε - 3) ^ ((n - 1) / 2) * θ := by
      have h := theta_pow hsq ((n - 1) / 2)
      rw [show 2 * ((n - 1) / 2) + 1 = n by omega] at h
      exact h
    have hnn : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
    -- the bridge between `(ζ-1)^n = ζ^n - 1` and the theta identity
    have hkey : (ζ - 1) ^ n = ζ ^ (3 * n) * θ ^ n := by
      rw [hsub, mul_pow, pow_mul]
    have toTE : (ζ - 1) ^ n = ζ ^ n - 1 → θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n) := by
      intro h
      have hA : ζ ^ (2 * n) * (ζ ^ (3 * n) * θ ^ n) = θ ^ n := by
        rw [← mul_assoc, ← pow_add, show 2 * n + 3 * n = 5 * n by ring, h5n, one_mul]
      have hB : ζ ^ (2 * n) * (ζ ^ n - 1) = ζ ^ (3 * n) - ζ ^ (2 * n) := by
        rw [mul_sub, mul_one, ← pow_add, show 2 * n + n = 3 * n by ring]
      rw [← hA, ← hB]
      exact congrArg (fun x => ζ ^ (2 * n) * x) (hkey.symm.trans h)
    have fromTE : θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n) → (ζ - 1) ^ n = ζ ^ n - 1 := by
      intro h
      have hB1 : ζ ^ (3 * n) * (ζ ^ (3 * n) - ζ ^ (2 * n)) = ζ ^ (6 * n) - ζ ^ (5 * n) := by
        rw [mul_sub]
        congr 1
        · rw [← pow_add, show 3 * n + 3 * n = 6 * n by ring]
        · rw [← pow_add, show 3 * n + 2 * n = 5 * n by ring]
      rw [hkey, h, hB1, h5n]
      congr 1
      rw [show 6 * n = n + 5 * n by ring, pow_add, h5n, mul_one]
    -- the four case equivalences
    have hcase1 : n % 5 = 1 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) - 1) := by
      intro hc
      have h3 : 3 * n % 5 = 3 := by omega
      have h2 : 2 * n % 5 = 2 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = θ := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2]
        exact hθd.symm
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n - 1) / 2) - 1)
          = (ε - 3) ^ ((n - 1) / 2) - 1 := by
        simp only [eval₂_sub, eval₂_pow, eval₂_one, eval₂_X]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, sub_eq_zero]
      constructor
      · intro hh
        exact (hθ.mul_left_inj (b := (ε - 3) ^ ((n - 1) / 2)) (c := 1)).1
          (by rw [one_mul]; exact hh)
      · intro hh
        rw [hh, one_mul]
    have hcase4 : n % 5 = 4 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) + 1) := by
      intro hc
      have h3 : 3 * n % 5 = 2 := by omega
      have h2 : 2 * n % 5 = 3 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = -θ := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθd]
        ring
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n - 1) / 2) + 1)
          = (ε - 3) ^ ((n - 1) / 2) + 1 := by
        simp only [eval₂_add, eval₂_pow, eval₂_one, eval₂_X]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, add_eq_zero_iff_eq_neg]
      constructor
      · intro hh
        exact (hθ.mul_left_inj (b := (ε - 3) ^ ((n - 1) / 2)) (c := -1)).1
          (by rw [neg_one_mul]; exact hh)
      · intro hh
        rw [hh, neg_one_mul]
    have hcase2 : n % 5 = 2 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) := by
      intro hc
      have h3 : 3 * n % 5 = 1 := by omega
      have h2 : 2 * n % 5 = 4 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = θs := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθsd]
        ring
      have hstep : ((ε - 3) ^ ((n - 1) / 2) * θ = θs)
          ↔ (ε - 3) ^ ((n + 1) / 2) = 2 * ε - 1 := by
        constructor
        · intro hh
          have h2' := congrArg (fun x => x * θ) hh
          rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn,
            mul_comm θs, hmulstar] at h2'
          exact h2'
        · intro hh
          have h2' : (ε - 3) ^ ((n - 1) / 2) * θ * θ = θs * θ := by
            rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, hh,
              mul_comm θs, hmulstar]
          exact hθ.mul_left_inj.1 h2'
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n + 1) / 2) - (2 * X - 1))
          = (ε - 3) ^ ((n + 1) / 2) - (2 * ε - 1) := by
        simp only [eval₂_sub, eval₂_pow, eval₂_one, eval₂_X, eval₂_mul]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, sub_eq_zero]
      exact hstep
    have hcase3 : n % 5 = 3 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1)) := by
      intro hc
      have h3 : 3 * n % 5 = 4 := by omega
      have h2 : 2 * n % 5 = 1 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = -θs := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθsd]
        ring
      have hstep : ((ε - 3) ^ ((n - 1) / 2) * θ = -θs)
          ↔ (ε - 3) ^ ((n + 1) / 2) = -(2 * ε - 1) := by
        constructor
        · intro hh
          have h2' := congrArg (fun x => x * θ) hh
          rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, neg_mul,
            mul_comm θs, hmulstar] at h2'
          exact h2'
        · intro hh
          have h2' : (ε - 3) ^ ((n - 1) / 2) * θ * θ = -θs * θ := by
            rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, hh, neg_mul,
              mul_comm θs, hmulstar]
          exact hθ.mul_left_inj.1 h2'
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n + 1) / 2) + (2 * X - 1))
          = (ε - 3) ^ ((n + 1) / 2) + (2 * ε - 1) := by
        simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_one, eval₂_X, eval₂_mul]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, add_eq_zero_iff_eq_neg]
      exact hstep
    have h2mk : AdjoinRoot.mk (cyclotomic 5 (ZMod n)) ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])
        = (ζ - 1) ^ n - (ζ ^ n - 1) := by
      rw [hζd]
      simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one]
    constructor
    · intro hhyp
      have hmk : AdjoinRoot.mk (cyclotomic 5 (ZMod n))
          ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) = 0 := (hyp_iff_mk hnpos h5).mp hhyp
      have hmain : (ζ - 1) ^ n = ζ ^ n - 1 :=
        sub_eq_zero.mp (h2mk.symm.trans hmk)
      have hTE := toTE hmain
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc
        exact (hcase1 hc).mp hTE
      · intro hc
        exact (hcase4 hc).mp hTE
      · intro hc
        exact (hcase2 hc).mp hTE
      · intro hc
        exact (hcase3 hc).mp hTE
    · intro hbeta
      rcases hn5 with hc | hc | hc | hc
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase1 hc).mpr (hbeta.1 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase2 hc).mpr (hbeta.2.2.1 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase3 hc).mpr (hbeta.2.2.2 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase4 hc).mpr (hbeta.2.1 hc)), sub_self])

/-! ## The cut -/

/-- `p = 5`: the `r = 5` test of Agrawal's hypothesis fails on both `n ≡ 2, 3 (mod 5)`
branches.  By `hyp_five_iff` this is exactly the conjecture at `r = 5` for odd composite `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n →
    ((n % 5 = 2 → ¬ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣
        (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) ∧
     (n % 5 = 3 → ¬ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣
        (X - 3) ^ ((n + 1) / 2) + (2 * X - 1)))

/-- The remaining range `7 ≤ p`, with `Odd n` supplied by the caller. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → 7 ≤ p → p.Prime → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1.H3 := by
  intro h1 h2 n p hn hnp hp hp5 hc hr1 hr2 hpp hfer hwie hmult
  haveI : Fact p.Prime := ⟨hp⟩
  have hp7 : p = 5 ∨ 7 ≤ p := by
    have hp5' := hp5
    clear hr1 hr2 hpp hfer hwie hmult hn hnp hp5
    rcases eq_or_lt_of_le hp5' with h | h
    · exact Or.inl h.symm
    · right
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · exact h2
      omega
  by_cases hodd : Odd n
  · rcases hp7 with h5 | h7
    · subst h5
      have hq : n.minFac ≠ 0 := (Nat.minFac_prime (by omega : n ≠ 1)).ne_zero
      have hdiv : ((X : (ZMod n)[X]) ^ 5 - 1) ∣ (X - 1) ^ n - (X ^ n - 1) :=
        (dvd_pow_self _ hq).trans hmult
      have hbeta := (hyp_five_iff hodd hc).mp hdiv
      have hnc : n % 5 ≠ 0 := by
        intro h0
        exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mp hc.symm
          (Nat.dvd_of_mod_eq_zero h0)
      have h1' := h1 n hn hnp hodd
      have h2ne : n % 5 ≠ 2 := fun h => h1'.1 h (hbeta.2.2.1 h)
      have h3ne : n % 5 ≠ 3 := fun h => h1'.2 h (hbeta.2.2.2 h)
      have hmod : n % 5 = 1 ∨ n % 5 = 4 := by
        have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
        clear hr1 hr2 hpp hfer hwie hmult hp
        omega
      have hsq : n ^ 2 ≡ 1 [MOD 5] := by
        rcases hmod with h | h
        · have hn1 : n ≡ 1 [MOD 5] := by
            show n % 5 = 1 % 5
            rw [h]
          simpa using hn1.pow 2
        · have hn4 : n ≡ 4 [MOD 5] := by
            show n % 5 = 4 % 5
            rw [h]
          have h4 : (4 : ℕ) ^ 2 ≡ 1 [MOD 5] := by decide
          exact (hn4.pow 2).trans h4
      exact (Nat.modEq_iff_dvd'
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (by omega : n ≠ 0)))).mp hsq.symm
    · exact h2 n p hn hnp hodd h7 hp hc hr1 hr2 hpp hfer hwie hmult
  · exact absurd (Nat.not_odd_iff_even.mp hodd) (not_even_of_div hn hnp hp hc hmult)

end

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3
