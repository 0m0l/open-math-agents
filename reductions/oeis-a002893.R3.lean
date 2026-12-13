import OMAStatements.S_oeis_a002893

/-!
# Rational roots and integral factors of Sun's polynomials

Credit: @teamwong111

A 2-adic valuation argument limits the possible small factors of the integral
reciprocal. For degrees twice a prime power, a quadratic norm gives a generalized
Eisenstein certificate when ten is a quadratic nonresidue and the base-six
Fermat quotient is nonzero. The linear-factor test below requires just one
exact integer evaluation per odd degree.
-/

/- The binomial coefficient lemmas below are adapted from the Apache 2.0
   OeisA002893.lean by the mathematics.distributed.systems project.
   Copyright (c) 2026. All rights reserved.
   https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean
-/

open Polynomial Finset
namespace OMA.SunPrimeLift

lemma prime_dvd_choose_mul_prime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (r a k : ℕ), ¬ (p ^ r ∣ k) → p ∣ (a * p ^ r).choose k
  | 0, _, _, hk => absurd (one_dvd _) hk
  | r + 1, a, k, hk => by
    have : Fact p.Prime := ⟨hp⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a * p ^ (r + 1)) (k := k) (p := p)
    have hmod0 : a * p ^ (r + 1) % p = 0 := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ p
    have hdiv : a * p ^ (r + 1) / p = a * p ^ r := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ hp.pos
    rw [hmod0, hdiv] at hluc
    by_cases hk0 : k % p = 0
    · have hndvd : ¬ (p ^ r ∣ k / p) := fun ⟨q, hq⟩ => hk ⟨q, by
        have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk0)).symm
        rw [hk_eq, hq, pow_succ]; ring⟩
      have hih := prime_dvd_choose_mul_prime_pow_of_not_dvd hp r a (k / p) hndvd
      exact Nat.modEq_zero_iff_dvd.mp (hluc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hih _)))
    · have hch0 : (0 : ℕ).choose (k % p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, zero_mul] at hluc
      exact Nat.modEq_zero_iff_dvd.mp hluc

lemma one_add_X_pow_prime_decomp {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod (p ^ 2))[X],
      (1 + X : (ZMod (p ^ 2))[X]) ^ p = 1 + X ^ p + C (p : ZMod (p ^ 2)) * g ∧
      ∀ i, p ∣ i → g.coeff i = 0 := by
  let g : (ZMod (p ^ 2))[X] :=
    ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k
  refine ⟨g, ?_, ?_⟩
  · rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hp2 := hp.two_le; omega
    rw [hsplit, Finset.sum_insert (by simp [show (0 : ℕ) ≠ p by have := hp.two_le; omega]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, X ^ k * (p.choose k : (ZMod (p ^ 2))[X]) =
        ∑ k ∈ Finset.Ico 1 p, C (p : ZMod (p ^ 2)) * (C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk'.2
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
      conv_lhs => rw [← hmul]
      rw [← Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]; ring
    rw [hsum_eq]; ring
  · intro i hi
    dsimp [g]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hne : i ≠ k := fun h => by
      subst h; exact absurd (Nat.le_of_dvd (by omega) hi) (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {U δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (U + δ) ^ m = U ^ m + (m : R) * U ^ (m - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := add_pow_of_sq_zero (U := U) hδ (m + 1)
    calc (U + δ) ^ (m + 2)
        = (U + δ) ^ (m + 1) * (U + δ) := pow_succ _ _
      _ = (U ^ (m + 1) + ((m + 1 : ℕ) : R) * U ^ m * δ) * (U + δ) := by rw [ih]; rfl
      _ = U ^ (m + 1) * U + U ^ (m + 1) * δ + ((m + 1 : ℕ) : R) * (U ^ m * U) * δ +
            ((m + 1 : ℕ) : R) * U ^ m * δ ^ 2 := by ring
      _ = U ^ (m + 2) + ((m + 2 : ℕ) : R) * U ^ (m + 1) * δ := by
          rw [hδ, mul_zero, add_zero, ← pow_succ U (m + 1), ← pow_succ U m]
          push_cast; ring

lemma coeff_one_add_X_pow_pow_eq_zero {R : Type*} [CommRing R] {p m i : ℕ}
    (hi : ¬ p ∣ i) : ((1 + X ^ p : R[X]) ^ m).coeff i = 0 := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)), ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : i ≠ p * j := fun h => hi ⟨j, h⟩
  rw [if_neg hne, mul_zero]

lemma coeff_mul_eq_zero_of_dvd {R : Type*} [CommRing R] {p : ℕ} {f g : R[X]}
    (hf : ∀ i, ¬ p ∣ i → f.coeff i = 0) (hg : ∀ j, p ∣ j → g.coeff j = 0)
    {k : ℕ} (hk : p ∣ k) : (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  by_cases hx1 : p ∣ x.1
  · have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx1).mp (hsum ▸ hk)
    rw [hg x.2 hx2, mul_zero]
  · rw [hf x.1 hx1, zero_mul]

/-- One-step Babbage congruence: `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2]` for every prime `p`. -/
theorem choose_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨g, hg_eq, hg_zero⟩ := one_add_X_pow_prime_decomp hp
  have hp2 : (C (p : ZMod (p ^ 2)) * g : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
    have h0 : (C (p : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [mul_pow, h0, zero_mul]
  have hpow : (1 + X : (ZMod (p ^ 2))[X]) ^ (a * p) =
      (1 + X ^ p) ^ a +
      (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) * (C (p : ZMod (p ^ 2)) * g) := by
    rw [mul_comm a p, pow_mul, hg_eq]
    exact add_pow_of_sq_zero hp2 a
  have hc := congrArg (fun f => f.coeff (b * p)) hpow
  have hlhs : ((1 + X : (ZMod (p ^ 2))[X]) ^ (a * p)).coeff (b * p) =
      ((a * p).choose (b * p) : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b * p ≤ a * p
    · rw [Finset.sum_eq_single (b * p)]
      · simp
      · intro j _ hjb
        rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hrhs1 : ((1 + X ^ p : (ZMod (p ^ 2))[X]) ^ a).coeff (b * p) =
      (a.choose b : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b]
      · simp [← pow_mul, mul_comm p b]
      · intro j _ hjb
        rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : b * p ≠ p * j := fun h => hjb (Nat.mul_right_cancel hp.pos (by linarith))
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : b * p ≠ p * j := fun h => by
        have := Nat.mul_right_cancel hp.pos (by linarith : j * p = b * p); omega
      rw [if_neg hne, mul_zero]
  have hrhs2 : ((a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
      (C (p : ZMod (p ^ 2)) * g)).coeff (b * p) = 0 := by
    have hrearr : (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
        (C (p : ZMod (p ^ 2)) * g) =
        (C ((a * p : ℕ) : ZMod (p ^ 2)) * (1 + X ^ p) ^ (a - 1)) * g := by
      rw [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring
    rw [hrearr]
    apply coeff_mul_eq_zero_of_dvd (p := p)
    · intro i hi; rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow_pow_eq_zero hi, mul_zero]
    · exact hg_zero
    · exact ⟨b, mul_comm b p⟩
  rw [hlhs, Polynomial.coeff_add, hrhs1, hrhs2, add_zero] at hc
  exact hc

/-- **Universal Babbage Congruence**: `(a * p ^ r).choose (b * p ^ r) ≡ a.choose b [MOD p ^ 2]`. -/
theorem choose_mul_prime_pow_modEq_sq {p : ℕ} (hp : p.Prime) :
    ∀ (r a b : ℕ), (a * p ^ r).choose (b * p ^ r) ≡ a.choose b [MOD p ^ 2]
  | 0, a, b => by simp; rfl
  | r + 1, a, b => by
    have h1 : (a * p ^ (r + 1)).choose (b * p ^ (r + 1)) =
        ((a * p ^ r) * p).choose ((b * p ^ r) * p) := by simp [pow_succ, mul_assoc]
    rw [h1]
    exact (choose_mul_prime_modEq_sq hp (a * p ^ r) (b * p ^ r)).trans
      (choose_mul_prime_pow_modEq_sq hp r a b)

lemma f_coeff {f : ℕ → ℤ[X]}
    (hf : ∀ n : ℕ, f n = ∑ k ∈ Finset.range (n+1),
      C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k) (n k : ℕ) :
    (f n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) else 0 := by
  rw [hf]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma prime_sq_dvd_sunCoeff_of_not_dvd {p : ℕ} (hp : p.Prime) (r a k : ℕ)
    (hk : ¬ (p ^ r ∣ k)) : p ^ 2 ∣ (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) (a * p ^ r) k := by
  have hd : p ∣ (a * p ^ r).choose k := prime_dvd_choose_mul_prime_pow_of_not_dvd hp r a k hk
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _

lemma sunCoeff_mul_prime_pow_modEq_sq {p : ℕ} (hp : p.Prime) (r a d : ℕ) :
    (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) (a * p ^ r) (d * p ^ r) ≡ (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) a d [MOD p ^ 2] := by
  dsimp only
  have h1 := choose_mul_prime_pow_modEq_sq hp r a d
  have h2 : (2 * (d * p ^ r)).choose (d * p ^ r) ≡ (2 * d).choose d [MOD p ^ 2] := by
    rw [← mul_assoc]; exact choose_mul_prime_pow_modEq_sq hp r (2 * d) d
  exact (h1.pow 2).mul h2

lemma comp_pow_coeff {R : Type*} [CommRing R] (P : R[X]) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (P.comp (X ^ m)).coeff k = if m ∣ k then P.coeff (k / m) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hmk : m ∣ k
  · rw [if_pos hmk]
    obtain ⟨q, rfl⟩ := hmk
    rw [Nat.mul_div_cancel_left q hm]
    by_cases hq : q ∈ P.support
    · rw [Finset.sum_eq_single q]
      · rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hjq
        rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : m * q ≠ m * j := fun h => hjq (Nat.mul_left_cancel hm h).symm
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd hq hnot
    · rw [Polynomial.notMem_support_iff.mp hq]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : m * q ≠ m * j := fun h => hq ((Nat.mul_left_cancel hm h) ▸ hj)
      rw [if_neg hne, mul_zero]
  · rw [if_neg hmk]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ m * j := fun h => hmk ⟨j, h⟩
    rw [if_neg hne, mul_zero]

/-- **Theorem 3a (Universal Babbage Polynomial Supercongruence for OEIS A002893)**:
For every prime `p`, every `a ≥ 0`, and every `r ≥ 0`,
`g_{a * p^r}(x) ≡ g_a(x^{p^r}) (mod p^2)` in `(ZMod (p ^ 2))[X]`! -/
theorem babbage {f : ℕ → ℤ[X]}
    (hf : ∀ n : ℕ, f n = ∑ k ∈ Finset.range (n+1),
      C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k) {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    (f (a * p ^ r)).map (Int.castRingHom (ZMod (p ^ 2))) =
    ((f a).map (Int.castRingHom (ZMod (p ^ 2)))).comp (X ^ (p ^ r)) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  ext k
  rw [Polynomial.coeff_map, comp_pow_coeff _ hpr_pos, f_coeff hf]
  by_cases hdvd : p ^ r ∣ k
  · rw [if_pos hdvd, Polynomial.coeff_map, f_coeff hf]
    obtain ⟨d, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left d hpr_pos]
    have hle_iff : p ^ r * d ≤ a * p ^ r ↔ d ≤ a := by
      rw [mul_comm (p ^ r) d]; exact Nat.mul_le_mul_right_iff hpr_pos
    by_cases hda : d ≤ a
    · rw [if_pos (hle_iff.mpr hda), if_pos hda]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      rw [mul_comm (p ^ r) d]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (sunCoeff_mul_prime_pow_modEq_sq hp r a d)
    · rw [if_neg (by rw [hle_iff]; exact hda), if_neg hda, map_zero]
  · rw [if_neg hdvd]
    split_ifs with hk
    · simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (prime_sq_dvd_sunCoeff_of_not_dvd hp r a k hdvd)
    · simp

end OMA.SunPrimeLift

open Polynomial Finset

namespace OMA.SunOrbit

private theorem remainder_nonzero {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A]
    {f q : ℤ[X]} (z : A) (hq : q.eval₂ (Int.castRingHom A) z = 0)
    (h : f.eval₂ (Int.castRingHom A) z ≠ 0) :
    (f.modByMonic q).map (Ideal.Quotient.mk (RingHom.ker (algebraMap ℤ (ZMod p)) ^ 2)) ≠ 0 := by
  intro hzero
  have hc (i : ℕ) : ((p^2 : ℕ) : ℤ) ∣ (f.modByMonic q).coeff i := by
    have hi := congrArg (fun g => Polynomial.coeff g i) hzero
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hi
    change (f.modByMonic q).coeff i ∈ RingHom.ker (Int.castRingHom (ZMod p)) ^ 2 at hi
    rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
    exact_mod_cast hi
  have hmap : (f.modByMonic q).map (Int.castRingHom (ZMod (p^2))) = 0 := by
    ext i
    exact (coeff_map ..).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc i) |>.trans (coeff_zero i).symm)
  have hhom : (algebraMap (ZMod (p^2)) A).comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom A := Subsingleton.elim _ _
  have heval : (f.modByMonic q).eval₂ (Int.castRingHom A) z = 0 := by
    simpa [Polynomial.eval₂_map, hhom] using congrArg (fun g : (ZMod (p^2))[X] => g.eval₂ (algebraMap (ZMod (p^2)) A) z) hmap
  apply h
  rw [← modByMonic_add_div f q, eval₂_add, eval₂_mul, heval, hq, zero_mul, zero_add]

/-- Lift irreducibility of a residual polynomial through a Frobenius orbit modulo the square of a prime. -/
theorem irreducible_lift {p r : ℕ} (hp : p.Prime) {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A]
    {f seed q : ℤ[X]} (h : f.map (Int.castRingHom (ZMod (p^2))) =
      (seed.map (Int.castRingHom (ZMod (p^2)))).comp (X ^ (p^r)))
    (hdeg : f.natDegree = seed.natDegree * p^r)
    (hpos : 0 < seed.natDegree) (hprim : f.IsPrimitive)
    (hq : q.Monic) (hqi : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))))
    (hl : (seed.leadingCoeff : ZMod p) ≠ 0)
    (z : A) (hz : q.eval₂ (Int.castRingHom A) z = 0)
    (hne : seed.eval₂ (Int.castRingHom A) (z^(p^r)) ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hcomp : π.comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  have hmod := congrArg (Polynomial.map π) h
  simp only [Polynomial.map_map, hcomp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at hmod
  have hcoeff := congrArg (fun g : (ZMod p)[X] => g.coeff (seed.natDegree * p^r)) hmod
  rw [coeff_map, ← hdeg, coeff_natDegree, hdeg, ← expand_eq_comp_X_pow, coeff_expand_mul (pow_pos hp.pos r), coeff_map, coeff_natDegree] at hcoeff
  have hfrob := map_iterateFrobenius_expand p (seed.map (Int.castRingHom (ZMod p))) r
  have hsame : iterateFrobenius (ZMod p) p r = RingHom.id _ := Subsingleton.elim _ _
  rw [hsame, map_id, expand_eq_comp_X_pow] at hfrob
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  apply generalizedEisenstein (K := ZMod p) (q := q) (p := p^r) hqi hq hprim
    (hdeg ▸ Nat.mul_pos hpos (pow_pos hp.pos r))
  · change (Int.castRingHom (ZMod p)) f.leadingCoeff ≠ 0
    rw [hcoeff]; exact hl
  · change f.map (Int.castRingHom (ZMod p)) = C ((Int.castRingHom (ZMod p)) f.leadingCoeff) * _
    rw [hmod, hfrob, hs, mul_pow, ← Polynomial.C_pow, ZMod.pow_card_pow, hcoeff]
    rfl
  · apply remainder_nonzero z hz
    have hm : (algebraMap (ZMod (p^2)) A).comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom A := Subsingleton.elim _ _
    have he := congrArg (fun g : (ZMod (p^2))[X] => g.eval₂ (algebraMap (ZMod (p^2)) A) z) h
    simp only [eval₂_map, hm, eval₂_comp, eval₂_pow, eval₂_X] at he
    rw [he]; exact hne

end OMA.SunOrbit

namespace OMA.SunPrimeLift

/-- A closed orbit of the p-th-power map supplies certificates in every degree m*p^(r+1). -/
theorem irreducible_orbit {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A] {seed q : ℤ[X]}
    (hseed : seed = ∑ k ∈ Finset.range (m+1),
      C ((m.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k)
    (hq : q.Monic) (hqi : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))))
    (hl : (seed.leadingCoeff : ZMod p) ≠ 0)
    (z : A) (hz : q.eval₂ (Int.castRingHom A) z = 0)
    (S : Set A) (hin : z^p ∈ S) (hclosed : ∀ a ∈ S, a^p ∈ S)
    (hnonzero : ∀ a ∈ S, seed.eval₂ (Int.castRingHom A) a ≠ 0) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (m * p^(r+1))) := by
  let f (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range (n+1),
    C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k
  have hc (n : ℕ) := f_coeff (f := f) (fun _ => rfl) n
  have hd (n : ℕ) : (f n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hc, hi.not_ge]
    · simpa [hc] using (Nat.choose_pos (by omega : n ≤ 2*n)).ne'
  have hprim (n : ℕ) : (f n).IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hc] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have heq : seed = f m := hseed
  have hdeg : seed.natDegree = m := heq ▸ hd m
  have horb (j : ℕ) : z ^ (p ^ (j+1)) ∈ S := by
    induction j with
    | zero => simpa using hin
    | succ j ih => rw [pow_succ p (j+1), pow_mul]; exact hclosed _ ih
  have perm := babbage (f := f) (fun _ => rfl) hp m (r+1)
  rw [← heq] at perm
  have hi := OMA.SunOrbit.irreducible_lift hp perm (by simp [hd, hdeg]) (hdeg ▸ hm)
    (hprim _) hq hqi hs hl z hz (hnonzero _ (horb r))
  simpa [f, OMA.S_oeis_a002893.g, Polynomial.map_sum] using hi

end OMA.SunPrimeLift


open QuadraticAlgebra

namespace OMA.SunOrbit

lemma norm_of_root {R : Type*} [CommRing R] {a b : R} (v : QuadraticAlgebra R a b)
    (h : v * v = algebraMap R _ a + algebraMap R _ b * v) (hu : IsUnit v.im) :
    v.norm = -a := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [re_mul, re_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero] at h1
  simp only [im_mul, im_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, zero_add] at h2
  have htr : v.re + v.re + b * v.im = b := by
    apply hu.mul_right_cancel
    linear_combination h2
  rw [norm_def]
  linear_combination v.re * htr - h1

lemma unit_of_reduction_ne_zero {p : ℕ} (hp : p.Prime) {y : ZMod (p^2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y ≠ 0) :
    IsUnit y := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hl : (y.val : ZMod (p^2)) = y := ZMod.natCast_zmod_val y
  rw [← hl, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)]
  intro hd
  apply h
  rw [← hl, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

/-- A different norm prevents the power of a quadratic root from being another root. -/
theorem norm_obstruction {p : ℕ} (hp : p.Prime) (t : ℕ) (a b : ZMod (p^2))
    (ht : (-a)^t ≠ -a)
    (hirr : ∀ x : ZMod p, x^2 ≠
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) a +
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) b * x) :
    let R := ZMod (p^2)
    let A := QuadraticAlgebra R a b
    let v := (⟨0, 1⟩ : A)^t
    v*v ≠ algebraMap R A a + algebraMap R A b * v := by
  intro R A v h
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have h1 := congrArg (fun w : A => π w.re) h
  dsimp only [A, R] at h1
  simp only [re_mul, re_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, map_add, map_mul] at h1
  have hy : π v.im ≠ 0 := by
    intro hz
    apply hirr (π v.re)
    simpa [π, hz, pow_two] using h1
  have hnorm := norm_of_root v h (unit_of_reduction_ne_zero hp hy)
  change norm ((⟨0, 1⟩ : A)^t) = -a at hnorm
  rw [map_pow] at hnorm
  apply ht
  simpa [norm_def] using hnorm

end OMA.SunOrbit

namespace OMA.SunPrimeLift

open Polynomial

theorem irreducible_double_power_aux {p : ℕ} (hp : p.Prime) (k : ℤ)
    (hu : (6 : ZMod (p^2)) * k = 1)
    (hroot : ∀ x : ZMod p, 1 + 8*x + 6*x^2 ≠ 0)
    (hpow : ∀ r : ℕ, (6 : ZMod (p^2))^(p^(r+1)) ≠ 6) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*p^(r+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := ZMod (p^2)
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hu' : (6 : ZMod p) * k = 1 := by simpa only [map_mul, map_ofNat, map_intCast, map_one] using congrArg π hu
  let seed : ℤ[X] := 1 + 8*X + 6*X^2
  let q : ℤ[X] := X^2 + C (8*k)*X + C k
  let A := QuadraticAlgebra K (-(k : K)) (-(8*(k : K)))
  let z : A := ⟨0,1⟩
  let S : Set A := Set.range fun j : ℕ => z ^ (p^(j+1))
  have hseed : seed = ∑ i ∈ Finset.range (2+1), C (((2:ℕ).choose i ^ 2 * (2*i).choose i : ℕ) : ℤ) * X^i := by
    simp [seed, Finset.sum_range_succ, Nat.choose]
    ring
  have hlead : seed.leadingCoeff = 6 := by
    have hd : seed.natDegree = 2 := by unfold seed; compute_degree!
    rw [← coeff_natDegree, hd]; unfold seed; compute_degree!
  have hdeg : q.natDegree = 2 := by unfold q; compute_degree!
  have hqm : q.Monic := by unfold q; monicity <;> omega
  have hqi : Irreducible (q.map (Int.castRingHom (ZMod p))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hqm.natDegree_map, hdeg]; decide
    · intro x h
      apply hroot x
      simp [IsRoot, q] at h
      linear_combination 6*h - (8*x+1)*hu'
  have hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))) := by
    rw [hlead]
    simp only [seed, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_C, Int.coe_castRingHom, Int.cast_ofNat, map_mul, map_ofNat, map_intCast]
    have hx : (6 : (ZMod p)[X]) * C (k : ZMod p) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (Polynomial.C (R := ZMod p)) hu'
    rw [map_intCast] at hx
    linear_combination -(8*X+1)*hx
  have hzrel : z*z = algebraMap K A (-(k:K)) + algebraMap K A (-(8*(k:K))) * z := by
    ext <;> simp [z, A, K, QuadraticAlgebra.algebraMap_eq]
  have hz : q.eval₂ (Int.castRingHom A) z = 0 := by
    have hk : algebraMap K A (k : K) = (k : A) := map_intCast .. 
    simp only [q, eval₂_add, eval₂_ofNat, eval₂_X, eval₂_mul, eval₂_C, map_mul, map_ofNat, Int.coe_castRingHom, pow_two, hzrel, map_neg, hk]
    ring
  apply irreducible_orbit hp (by decide : 0 < 2) hseed hqm hqi hs _ z hz S _ _ _ r
  · rw [hlead]
    intro h; norm_cast at h; change (6 : ZMod p) = 0 at h; rw [h, zero_mul] at hu'; exact zero_ne_one hu'
  · exact ⟨0, by simp⟩
  · rintro x ⟨j, rfl⟩; exact ⟨j+1, by dsimp only; rw [pow_succ p (j+1), pow_mul]⟩
  · rintro x ⟨j, rfl⟩ h
    let t := p^(j+1)
    have hc : (k : K)^t ≠ k := by
      intro h'
      have hh : (6 : K)^t * (k : K)^t = 1 := by rw [← mul_pow, hu, one_pow]
      rw [h'] at hh
      apply hpow j
      calc
        (6:K)^t = (6:K)^t * ((k:K)*6) := by rw [mul_comm (k:K), hu, mul_one]
        _ = 6 := by rw [← mul_assoc, hh, one_mul]
    have hn := OMA.SunOrbit.norm_obstruction hp t (-(k:K)) (-(8*(k:K)))
      (by simpa using hc) (by
        intro y h'
        apply hroot y
        simp only [map_neg, map_mul, map_ofNat, map_intCast] at h'
        linear_combination 6*h' - (8*y+1)*hu')
    apply hn
    have hk : algebraMap K A (k : K) = (k : A) := map_intCast ..
    have hh : (6 : A) * (k : A) = 1 := by
      simpa only [map_mul, map_ofNat, map_intCast, map_one] using congrArg (algebraMap K A) hu
    change (z^t) * (z^t) = algebraMap K A (-(k:K)) + algebraMap K A (-(8*(k:K))) * (z^t)
    simp only [map_neg, map_mul, map_ofNat, hk]
    change seed.eval₂ (Int.castRingHom A) (z^t) = 0 at h
    simp [seed] at h
    linear_combination (k : A)*h - (z^t)^2 * hh

end OMA.SunPrimeLift

/- Adapted from reductions/oeis-a002893.R1.lean by the Open Math Agents
   contributors, under the Apache License 2.0. -/

namespace OMA.SunPrimeLift

theorem primePowerExponent_mod_prime_sq {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p) (r : ℕ) :
    b ^ (p ^ (r + 1)) ≡ b ^ p [MOD p ^ 2] := by
  have htot : (p ^ 2).totient = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hbase : b ^ (p * p) ≡ b ^ p [MOD p ^ 2] := by
    have he : p * p = p + (p ^ 2).totient := by
      rw [htot, Nat.add_comm p, ← Nat.mul_add_one, Nat.sub_one_add_one hp.ne_zero]
    change b ^ (p * p) % (p ^ 2) = b ^ p % (p ^ 2)
    rw [he, Nat.pow_add_totient_mod_eq hp2 (hb.pow_right 2)]
  induction r with
  | zero => simp only [Nat.zero_add, pow_one]; exact Nat.ModEq.refl _
  | succ r ih =>
    rw [pow_succ p (r+1), pow_mul]
    exact (ih.pow p).trans (by simpa [pow_mul] using hbase)

/-- The usual non-Wieferich hypothesis at base b controls every prime-power
degree, not just degree p. -/
theorem nonWieferich_primePowers {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p)
    (hnw : ¬ b ^ (p-1) ≡ 1 [MOD p ^ 2]) (r : ℕ) :
    ¬ b ^ (p ^ (r+1)) ≡ b [MOD p ^ 2] := by
  intro h
  have h1 := (primePowerExponent_mod_prime_sq hp hb r).symm.trans h
  have he : p - 1 + 1 = p := Nat.sub_one_add_one hp.ne_zero
  have h2 : b ^ (p-1) * b ≡ 1 * b [MOD p ^ 2] := by
    simpa only [← pow_succ, he, one_mul] using h1
  exact hnw (Nat.ModEq.cancel_right_of_coprime (hb.pow_right 2).symm h2)

theorem nonWieferich_six {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime 6 p)
    (h : ¬ 6 ^ (p-1) ≡ 1 [MOD p ^ 2]) (r : ℕ) :
    (6 : ZMod (p^2)) ^ (p ^ (r+1)) ≠ 6 := by
  intro he
  apply nonWieferich_primePowers hp hc h r
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using he

theorem no_base_quadratic_root {R : Type*} [CommRing R] (h : ¬ IsSquare (10 : R)) (x : R) :
    1 + 8*x + 6*x^2 ≠ 0 := by
  intro hx
  apply h
  refine ⟨6*x+4, ?_⟩
  linear_combination -6 * hx

end OMA.SunPrimeLift

namespace OMA.SunPrimeLift

/-- The irreducible quadratic modulo p and the base-six Fermat quotient
    give a family in all degrees twice a positive power of p. -/
theorem irreducible_double_prime_power {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hns : ¬ IsSquare (10 : ZMod p)) (hw : ¬ 6^(p-1) ≡ 1 [MOD p^2]) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*p^(r+1))) := by
  have hcop : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · exact (by decide : ¬ 5 ∣ 6) hd
    · exact (by decide : ¬ Nat.Prime 6) hp
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := ZMod.unitOfCoprime 6 (hcop.pow_right 2)
  let k : ℤ := ((↑u⁻¹ : ZMod (p^2)).val : ℕ)
  have hk : (k : ZMod (p^2)) = ↑u⁻¹ := by simp [k]
  apply irreducible_double_power_aux hp k _ (no_base_quadratic_root hns) (nonWieferich_six hp hcop hw) r
  rw [hk]
  exact u.mul_inv

theorem irreducible_double_seven_power (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*7^(r+1))) := by
  apply irreducible_double_prime_power (by decide) (by decide) _ (by decide) r
  intro ⟨x, hx⟩
  exact (by decide : ∀ x : ZMod 7, (10 : ZMod 7) ≠ x*x) x hx

end OMA.SunPrimeLift

open Finset

namespace OMA.SunBinary

lemma val_central_succ (n : ℕ) :
    padicValNat 2 (n+1) + padicValNat 2 (n+1).centralBinom =
      1 + padicValNat 2 n.centralBinom := by
  have hr := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ n)
  have ho : padicValNat 2 (2*n+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simpa only [padicValNat.mul (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (show 2 * (2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : 2 ≠ 0) (show 2*n+1 ≠ 0 by omega), padicValNat_self,
    ho, add_zero] using hr

lemma val_central_bound {k n : ℕ} (h : k ≤ n) :
    padicValNat 2 n.centralBinom + k ≤ padicValNat 2 k.centralBinom + n := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ m h ih =>
    have := val_central_succ m
    omega

lemma val_central_strict {k n : ℕ} (h : k < n) (he : Even n) :
    padicValNat 2 n.centralBinom + k < padicValNat 2 k.centralBinom + n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrec := val_central_succ m
  have hbound := val_central_bound (show k ≤ m by omega)
  have heval := one_le_padicValNat_of_dvd (m.succ_ne_zero) he.two_dvd
  simp only [Nat.succ_eq_add_one] at *
  omega

lemma val_sum_bound {s : Finset ℕ} {f : ℕ → ℚ} {v : ℤ}
    (hb : ∀ i ∈ s, v < padicValRat 2 (f i))
    (hn : ∑ i ∈ s, f i ≠ 0) : v < padicValRat 2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hn
  | insert a s ha ih =>
    rw [sum_insert ha] at hn ⊢
    have ha' := hb a (mem_insert_self _ _)
    by_cases hz : ∑ i ∈ s, f i = 0
    · simpa [hz] using ha'
    · exact lt_of_lt_of_le (lt_min ha' (ih (fun i hi => hb i (mem_insert_of_mem hi)) hz))
        (padicValRat.min_le_padicValRat_add hn)

lemma sum_ne_zero_of_unique_lowest {s : Finset ℕ} {f : ℕ → ℚ} {j : ℕ}
    (hj : j ∈ s) (hn : f j ≠ 0)
    (hv : ∀ i ∈ s, i ≠ j → padicValRat 2 (f j) < padicValRat 2 (f i)) :
    ∑ i ∈ s, f i ≠ 0 := by
  intro h
  have he : ∑ i ∈ s.erase j, f i = -f j := by
    apply eq_neg_of_add_eq_zero_left
    rwa [sum_erase_add _ _ hj]
  have hs := val_sum_bound (s := s.erase j) (f := f)
    (fun i hi => hv i (mem_of_mem_erase hi) (ne_of_mem_erase hi)) (by simpa [he] using hn)
  simp only [he, padicValRat.neg, lt_self_iff_false] at hs

lemma sum_ne_zero (n : ℕ) (x : ℚ) (h : Even n ∨ padicValRat 2 x ≠ -1) :
    ∑ i ∈ range (n+1), ((((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) * x^i) ≠ 0 := by
  let f (i : ℕ) : ℚ := (((n.choose i)^2 * i.centralBinom : ℕ) : ℚ) * x^i
  change ∑ i ∈ range (n+1), f i ≠ 0
  by_cases hx : x = 0
  · subst x
    rw [sum_eq_single 0]
    · simp [f]
    · intro i _ hi
      simp [f, zero_pow hi]
    · simp
  have hfn (i : ℕ) (hi : i ≤ n) : f i ≠ 0 := by
    have hc := Nat.choose_pos hi
    have hB := Nat.centralBinom_pos i
    exact mul_ne_zero (by exact_mod_cast (Nat.mul_pos (Nat.pow_pos hc) hB).ne') (pow_ne_zero _ hx)
  have hv (i : ℕ) (hi : i ≤ n) :
      padicValRat 2 (f i) =
        2 * (padicValNat 2 (n.choose i) : ℤ) + padicValNat 2 i.centralBinom + i * padicValRat 2 x := by
    have hc := Nat.choose_ne_zero hi
    have hB := Nat.centralBinom_ne_zero i
    dsimp only [f]
    rw [padicValRat.mul (by exact_mod_cast mul_ne_zero (pow_ne_zero 2 hc) hB) (pow_ne_zero _ hx),
      padicValRat.of_nat, padicValRat.pow, padicValNat.mul (pow_ne_zero 2 hc) hB, padicValNat.pow]
    push_cast
    rfl
  by_cases hnon : 0 ≤ padicValRat 2 x
  · apply sum_ne_zero_of_unique_lowest (j := 0) (by simp) (hfn 0 (by omega))
    intro i hi hi0
    rw [show f 0 = 1 by simp [f], padicValRat.one, hv i (by simpa using hi)]
    have hB := one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero i)
      (Nat.two_dvd_centralBinom_of_one_le (by omega : 0 < i))
    have : 0 ≤ (i : ℤ) * padicValRat 2 x := mul_nonneg (by positivity) hnon
    omega
  · apply sum_ne_zero_of_unique_lowest (j := n) (by simp) (hfn n le_rfl)
    intro i hi hin
    have hie : i ≤ n := by simpa using hi
    have hil : i < n := lt_of_le_of_ne hie hin
    rw [hv i hie, hv n le_rfl, Nat.choose_self, padicValNat_one_right, Nat.cast_zero, mul_zero, zero_add]
    have hgap : 0 < (n : ℤ) - i := by omega
    have hchoose : 0 ≤ (padicValNat 2 (n.choose i) : ℤ) := by positivity
    rcases h with he | hv
    · have hb : (padicValNat 2 n.centralBinom : ℤ) + i <
          (padicValNat 2 i.centralBinom : ℤ) + n := by
        exact_mod_cast val_central_strict hil he
      have hm := mul_nonneg hgap.le (show 0 ≤ -(padicValRat 2 x)-1 by omega)
      nlinarith only [hm, hb, hchoose]
    · have hb : (padicValNat 2 n.centralBinom : ℤ) + i ≤
          (padicValNat 2 i.centralBinom : ℤ) + n := by
        exact_mod_cast val_central_bound hie
      have hm := mul_pos hgap (show 0 < -(padicValRat 2 x)-1 by omega)
      nlinarith only [hm, hb, hchoose]

theorem rational_root_necessary {n : ℕ} {x : ℚ}
    (h : ∑ i ∈ range (n+1), ((((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) * x^i) = 0) :
    Odd n ∧ padicValRat 2 x = -1 := by
  constructor
  · exact Nat.not_even_iff_odd.mp (fun he => sum_ne_zero n x (.inl he) h)
  · by_contra hv
    exact sum_ne_zero n x (.inr hv) h

end OMA.SunBinary

open Polynomial Finset

namespace OMA.SunBinary

lemma central_digit_sum (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
  have hd : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
      simp
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [← two_mul n, hd] at h
  simpa using h

lemma val_central_twice (n : ℕ) : padicValNat 2 (2*n).centralBinom = padicValNat 2 n.centralBinom := by
  rw [central_digit_sum, central_digit_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
    simp

lemma val_central_twice_add_one (n : ℕ) :
    padicValNat 2 (2*n+1).centralBinom = 1 + padicValNat 2 n.centralBinom := by
  have h := val_central_succ (2*n)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1), zero_add, val_central_twice] at h
  exact h

lemma val_central_weight (r : ℕ) {n k : ℕ} (hk : k < n) (hd : 2^r ∣ n) :
    2^r * padicValNat 2 n.centralBinom + k ≤
      2^r * padicValNat 2 k.centralBinom + n := by
  induction r generalizing n k with
  | zero =>
    simpa using val_central_bound hk.le
  | succ r ih =>
    obtain ⟨t, ht⟩ := hd
    let m := 2^r * t
    have hn : n = 2*m := by rw [ht, pow_succ' 2 r, mul_assoc]
    have hm : 2^r ∣ m := ⟨t, rfl⟩
    rw [hn] at hk ⊢
    let l := k/2
    have hl : l < m := by dsimp [l]; omega
    have hi := ih hl hm
    have hcases : k = 2*l ∨ k = 2*l+1 := by dsimp [l]; omega
    rw [pow_succ' 2 r, val_central_twice]
    have hp : 0 < 2^r := by positivity
    rcases hcases with he | ho
    · rw [he, val_central_twice]
      nlinarith only [hi]
    · rw [ho, val_central_twice_add_one]
      nlinarith only [hi, hp]

lemma val_central_gap {n k d r : ℕ} (hk : k < n) (hd : 2^r ∣ n) (hlt : d < 2^r) :
    d * padicValNat 2 n.centralBinom < d * padicValNat 2 k.centralBinom + (n-k) := by
  have h := val_central_weight r hk hd
  by_cases hc : padicValNat 2 n.centralBinom ≤ padicValNat 2 k.centralBinom
  · have := Nat.mul_le_mul_left d hc
    omega
  · let e := padicValNat 2 n.centralBinom - padicValNat 2 k.centralBinom
    have he : e + padicValNat 2 k.centralBinom = padicValNat 2 n.centralBinom := by dsimp [e]; omega
    have he0 : 0 < e := by dsimp [e]; omega
    rw [← he, mul_add] at h ⊢
    have := Nat.mul_lt_mul_of_pos_right hlt he0
    omega

/-- Expand the power of a sum. The strict valuation gain from each chosen
term adds up to a full extra factor of two in every product. -/
lemma sum_power_dvd {R : Type*} [CommRing R] {a : R} {d s : ℕ} (hd : 0 < d)
    (ha : (2 : R) ∣ a^d) (t : Finset ℕ) (c : ℕ → R) (v : ℕ → ℕ)
    (hc : ∀ j ∈ t, (2 : R)^(v j) ∣ c j)
    (hv : ∀ j ∈ t, d*s < d*v j + j) :
    (2 : R)^(d*s+1) ∣ (∑ j ∈ t, c j * a^j)^d := by
  classical
  rw [Finset.sum_pow']
  apply Finset.dvd_sum
  intro p hp
  have hp' (i : Fin d) := Fintype.mem_piFinset.mp hp i
  let V := ∑ i : Fin d, v (p i)
  let J := ∑ i : Fin d, p i
  have hE : d*(d*s+1) ≤ d*V + J := by
    have he := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => Nat.succ_le_iff.mpr (hv (p i) (hp' i)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, V, J] using he
  have hbound : d*s+1 ≤ V+J/d := by
    by_cases hh : d*s+1 ≤ V
    · exact hh.trans (Nat.le_add_right _ _)
    · let e := d*s+1-V
      have hsum : e+V=d*s+1 := by dsimp [e]; omega
      rw [← hsum, mul_add] at hE
      have hdiv : e ≤ J/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
      omega
  have hC : (2 : R)^V ∣ ∏ i : Fin d, c (p i) := by
    simpa only [V, prod_pow_eq_pow_sum] using
      (Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin d)))
        (fun i => (2 : R)^(v (p i))) (fun i => c (p i)) (fun i _ => hc _ (hp' i)))
  have hA : (2 : R)^(J/d) ∣ a^J := by
    have h1 := pow_dvd_pow_of_dvd ha (J/d)
    rw [← pow_mul] at h1
    exact h1.trans (pow_dvd_pow a (Nat.mul_div_le J d))
  apply (pow_dvd_pow (2 : R) hbound).trans
  rw [pow_add, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact mul_dvd_mul hC hA

lemma root_power {q : ℤ[X]} {d : ℕ}
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    (2 : AdjoinRoot q) ∣ (AdjoinRoot.root q)^d := by
  have h : C (2 : ℤ) ∣ X^d-q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have hz : (X^d-q).map (Int.castRingHom (ZMod 2)) = 0 := by simp [hmod]
    simpa using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
  simpa [map_ofNat] using map_dvd (AdjoinRoot.mk q) h

lemma scalar_dvd {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) {a b : ℤ}
    (h : (a : AdjoinRoot q) ∣ (b : AdjoinRoot q)) : a ∣ b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨((AdjoinRoot.modByMonicHom hm) w).coeff 0, ?_⟩
  have hr : (AdjoinRoot.mk q) (C b) = a • w := by simpa [zsmul_eq_mul] using hw
  have hr' := congrArg (fun z => ((AdjoinRoot.modByMonicHom hm) z).coeff 0) hr
  have hb : (C b : ℤ[X]) %ₘ q = C b := (modByMonic_eq_self_iff hm).mpr
    (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hd))
  simp only [AdjoinRoot.modByMonicHom_mk, hb, coeff_C_zero, map_smul, coeff_smul] at hr'
  simpa [zsmul_eq_mul] using hr'

/-- A monic factor reducing to X^d cannot have positive degree below the
largest power of two dividing the degree of the original polynomial. -/
lemma small_degree_not_dvd {n r d : ℕ} (hd : 2^r ∣ n) (hdpos : 0 < d) (hlt : d < 2^r)
    {q : ℤ[X]} (hm : q.Monic) (hdeg : q.natDegree = d)
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    ¬ q ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  intro h
  let s := padicValNat 2 n.centralBinom
  let a := AdjoinRoot.root q
  let c (j : ℕ) : AdjoinRoot q := ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : AdjoinRoot q)
  let v (j : ℕ) := padicValNat 2 (n-j).centralBinom
  let terms := (range (n+1)).erase 0
  have hw (j : ℕ) (hj : j ∈ terms) : d*s < d*v j+j := by
    have hjn : j ≤ n := by simpa using (mem_of_mem_erase hj : j ∈ range (n+1))
    have hjpos : j ≠ 0 := ne_of_mem_erase hj
    have hv := val_central_gap (k := n-j) (n := n) (by omega) hd hlt
    simpa only [s, v, Nat.sub_sub_self hjn] using hv
  have hc (j : ℕ) (_ : j ∈ terms) : (2 : AdjoinRoot q)^(v j) ∣ c j := by
    have hB : (2 : AdjoinRoot q) ^ padicValNat 2 (n-j).centralBinom ∣
        ((n-j).centralBinom : AdjoinRoot q) := by
      exact_mod_cast (map_dvd (Nat.castRingHom (AdjoinRoot q)) (pow_padicValNat_dvd (p:=2) (n:=(n-j).centralBinom)))
    simpa [c, v] using dvd_mul_of_dvd_right hB ((n.choose (n-j):AdjoinRoot q)^2)
  have hrest := sum_power_dvd hdpos (root_power hmod) terms c v hc hw
  have hsum : ∑ j ∈ range (n+1), c j * a^j = 0 := by
    simpa [c, a] using (AdjoinRoot.mk_eq_zero (f := q)).mpr h
  have hadd := sum_erase_add (range (n+1)) (fun j => c j * a^j) (by simp : 0 ∈ range (n+1))
  rw [hsum] at hadd
  have hrest' : ∑ j ∈ terms, c j * a^j = -(n.centralBinom : AdjoinRoot q) := by
    simpa only [terms, c, Nat.sub_zero, Nat.choose_self, one_pow, one_mul, pow_zero, mul_one]
      using eq_neg_of_add_eq_zero_left hadd
  change (2 : AdjoinRoot q)^(d*s+1) ∣ (∑ j ∈ terms, c j * a^j)^d at hrest
  rw [hrest', neg_pow, IsUnit.dvd_mul_left (IsUnit.pow d isUnit_neg_one)] at hrest
  have hi : ((2^(d*s+1) : ℕ) : ℤ) ∣ (n.centralBinom^d : ℕ) := by
    apply scalar_dvd hm (by omega)
    simpa using hrest
  have hn : 2^(padicValNat 2 (n.centralBinom^d)+1) ∣ n.centralBinom^d := by
    rw [padicValNat.pow]
    exact_mod_cast hi
  exact pow_succ_padicValNat_not_dvd (p := 2) (pow_ne_zero d (Nat.centralBinom_ne_zero n)) hn

end OMA.SunBinary

open Polynomial Finset
namespace OMA.SunBinary

lemma lift_reverse_factor {F : ℤ[X]} {G q : ℚ[X]} {n : ℕ}
    (hF : F.Monic) (hfr : F.map (algebraMap ℤ ℚ) = G.reverse)
    (h2 : F.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hG : G.coeff 0 ≠ 0) (hdvd : q ∣ G) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧ P ∣ F := by
  obtain ⟨s, hs⟩ := hdvd
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hs, mul_coeff_zero] at hG
    exact left_ne_zero_of_mul hG
  have hrev : q.reverse ∣ F.map (algebraMap ℤ ℚ) :=
    ⟨s.reverse, by rw [hfr, hs, reverse_mul_of_domain]⟩
  have hqn : q.reverse ≠ 0 := ne_zero_of_dvd_ne_zero (hF.map _).ne_zero hrev
  let u := q.reverse * C q.reverse.leadingCoeff⁻¹
  have um : u.Monic := monic_mul_leadingCoeff_inv hqn
  have ua : Associated u q.reverse :=
    (associated_mul_isUnit_left_iff (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)).isUnit)).mpr (Associated.refl _)
  have ud : u ∣ F.map (algebraMap ℤ ℚ) := ua.dvd_iff_dvd_left.mpr hrev
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF ud
  rw [um.leadingCoeff, C_1, mul_one] at hP
  have pm : P.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hP ▸ um)
  have pd : P ∣ F := hF.dvd_of_fraction_map_dvd_fraction_map pm (hP ▸ ud)
  have hd : P.natDegree = q.natDegree := by
    rw [← pm.natDegree_map (algebraMap ℤ ℚ), hP]
    dsimp only [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)), reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (.inr hq0), Nat.sub_zero]
  refine ⟨P, pm, hd, ?_, pd⟩
  have div := map_dvd (Int.castRingHom (ZMod 2)) pd
  rw [h2] at div
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) n).mp div
  have eq := eq_of_monic_of_associated (pm.map _) (monic_X_pow k) hassoc
  have hk := congrArg natDegree eq
  rw [pm.natDegree_map, natDegree_X_pow, hd] at hk
  rwa [hk]

lemma reverse_factor (n : ℕ) {q : ℚ[X]}
    (hq : q ∣ ∑ k ∈ range (n+1), C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℚ) * X^k) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧
      P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  let A (k : ℕ) := n.choose k ^ 2 * k.centralBinom
  let F : ℤ[X] := ∑ j ∈ range (n+1), C (A (n-j) : ℤ) * X^j
  let G : ℚ[X] := ∑ k ∈ range (n+1), C (A k : ℚ) * X^k
  have hcf (k : ℕ) : F.coeff k = if k ≤ n then (A (n-k) : ℤ) else 0 := by
    dsimp only [F]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hcg (k : ℕ) : G.coeff k = if k ≤ n then (A k : ℚ) else 0 := by
    dsimp only [G]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hz : A 0 = 1 := by simp [A]
  have hdF : F.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcf,hi.not_ge]) (by simp [hcf,hz])
  have hdG : G.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcg,hi.not_ge])
    (by simpa [hcg,A] using (Nat.centralBinom_pos n).ne')
  have hm : F.Monic := by rw [Monic, ← coeff_natDegree, hdF, hcf]; simp [hz]
  have hr : F.map (algebraMap ℤ ℚ) = G.reverse := by
    ext k
    rw [coeff_map, hcf, coeff_reverse, hdG]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, hcg, if_pos (Nat.sub_le _ _)]
      simp
    · rw [if_neg hk, revAt_eq_self_of_lt (by omega), hcg, if_neg hk, map_zero]
  have hmod : F.map (Int.castRingHom (ZMod 2)) = X ^ n := by
    ext k
    rw [coeff_map, hcf, coeff_X_pow]
    by_cases hk : k = n
    · subst k; simp [hz]
    by_cases hkn : k ≤ n
    · have hd : 2 ∣ A (n-k) :=
        dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
      simpa [hk, hkn] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    · simp [hk, hkn]
  exact lift_reverse_factor hm hr hmod (by simp [hcg,hz]) hq

end OMA.SunBinary

namespace OMA.SunBinary

lemma scaled_mod_injective {c : ℕ → ℤ} {n b m : ℕ} (hn : 1 ≤ n)
    (h1 : (2 : ℤ)^b ∣ c 1)
    (h1' : ¬ (2 : ℤ)^(b+1) ∣ c 1)
    (ht : ∀ j, 2 ≤ j → j ≤ n → (2 : ℤ)^(b+1) ∣ c j)
    (u v : ℤ)
    (h : (2 : ℤ)^(b+m) ∣ (∑ j ∈ range (n+1), c j * u^j) -
      ∑ j ∈ range (n+1), c j * v^j) :
    (2 : ℤ)^m ∣ u-v := by
  let T (j : ℕ) := ∑ i ∈ range j, u^i * v^(j-1-i)
  have hT (j : ℕ) : T j * (u-v) = u^j - v^j := by
    exact geom_sum₂_mul u v j
  have h1T : T 1 = 1 := by simp [T]
  have htail : (2 : ℤ)^(b+1) ∣ ∑ j ∈ (range (n+1)).erase 1, c j * T j := by
    apply Finset.dvd_sum
    intro j hj
    have hjn := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have hjne := Finset.ne_of_mem_erase hj
    by_cases hjz : j = 0
    · simp [hjz,T]
    · exact dvd_mul_of_dvd_left (ht j (by omega) (by omega)) _
  obtain ⟨w, hw⟩ := h1
  obtain ⟨a, ha⟩ := htail
  have ho : ¬ (2 : ℤ) ∣ w := by
    intro hd
    exact h1' (hw ▸ (pow_succ (2 : ℤ) b ▸ mul_dvd_mul_left _ hd))
  have hdiff :
      (∑ j ∈ range (n+1), c j * u^j) - ∑ j ∈ range (n+1), c j * v^j =
      (2 : ℤ)^b * ((2*a+w) * (u-v)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ range (n+1), (c j * T j) * (u-v) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sub, ← hT, mul_assoc]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_erase_add _ _ (show 1 ∈ range (n+1) by simpa),
          ha, h1T, mul_one, hw, pow_succ]
        ring
  rw [hdiff, pow_add] at h
  have hp : (2 : ℤ)^m ∣ (2*a+w)*(u-v) :=
    (mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^b ≠ 0)).mp h
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left m (by omega : ¬ (2:ℤ) ∣ 2*a+w) hp

/-- After scaling the reciprocal variable by two, two evaluations can agree
to high 2-adic precision only if their arguments agree to that precision,
up to the valuation of the central binomial coefficient. -/
lemma odd_scaled_injective {n : ℕ} (ho : Odd n) (m : ℕ) (u v : ℤ)
    (h : (2 : ℤ)^(padicValNat 2 n.centralBinom+m) ∣
      (∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * u^j) -
       ∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * v^j) :
    (2 : ℤ)^m ∣ u-v := by
  obtain ⟨a, rfl⟩ := ho
  let n := 2*a+1
  have hn : 0 < n := by dsimp [n]; omega
  have hodd : ¬ 2 ∣ n := by dsimp [n]; omega
  have heven : Even (n-1) := ⟨a, by dsimp [n]; omega⟩
  let c (j : ℕ) := 2^j * (n.choose (n-j))^2 * (n-j).centralBinom
  have hc (j : ℕ) : c j ≠ 0 := by
    exact (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Nat.choose_pos (Nat.sub_le _ _)) 2))
      (Nat.centralBinom_pos _)).ne'
  have hv (j : ℕ) : padicValNat 2 (c j) =
      j + 2 * padicValNat 2 (n.choose (n-j)) + padicValNat 2 (n-j).centralBinom := by
    simp [c, padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))
      (pow_ne_zero _ (Nat.choose_pos (Nat.sub_le _ _)).ne')) (Nat.centralBinom_ne_zero _),
      padicValNat.mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ (Nat.choose_pos (Nat.sub_le _ _)).ne'),
      padicValNat.pow]
  have hstep := val_central_succ (n-1)
  rw [Nat.sub_add_cancel hn, padicValNat.eq_zero_of_not_dvd hodd, zero_add] at hstep
  have hc1 : padicValNat 2 (c 1) = padicValNat 2 n.centralBinom := by
    rw [hv, Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right, padicValNat.eq_zero_of_not_dvd hodd]
    omega
  apply scaled_mod_injective (c := fun j => (c j : ℤ)) hn _ _ _ u v h
  · exact_mod_cast (padicValNat_dvd_iff_le (hc 1)).mpr hc1.ge
  · intro hd
    have hdN : 2^(padicValNat 2 n.centralBinom+1) ∣ c 1 := by exact_mod_cast hd
    have hle := (padicValNat_dvd_iff_le (hc 1)).mp hdN
    omega
  · intro j hj hjn
    have hlt := val_central_strict (show n-j < n-1 by omega) heven
    have hh : padicValNat 2 n.centralBinom+1 ≤ padicValNat 2 (c j) := by
      rw [hv]; omega
    exact_mod_cast (padicValNat_dvd_iff_le (hc j)).mpr hh

lemma root_scaled_zero {n u : ℕ} (hu : u ≠ 0)
    (h : ∑ i ∈ range (n+1), (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) *
        (-((2*u : ℕ) : ℚ)⁻¹)^i = 0) :
    (∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0 := by
  let z : ℚ := -(2*u : ℚ)
  have hz : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hu))
  let A (i : ℕ) := n.choose i ^ 2 * i.centralBinom
  have hh : ∑ i ∈ range (n+1), (A i : ℚ) * (z⁻¹)^i = 0 := by
    simpa only [A,z,inv_neg,Nat.cast_mul,Nat.cast_ofNat,Nat.centralBinom] using h
  have hr : ∑ i ∈ range (n+1), (A i : ℚ) * z^(n-i) = 0 := by
    calc
      _ = ∑ i ∈ range (n+1), (A i * (z⁻¹)^i) * z^n := by
        apply sum_congr rfl
        intro i hi
        have he := Nat.sub_add_cancel (show i ≤ n by simpa using hi)
        conv_rhs => rw [← he, pow_add]
        rw [inv_pow]
        field_simp
      _ = 0 := by rw [← sum_mul, hh, zero_mul]
  rw [← Finset.sum_range_reflect (fun i => (A i : ℚ)*z^(n-i)) (n+1)] at hr
  have hr' : ∑ j ∈ range (n+1), (A (n-j) : ℚ) * z^j = 0 := by
    convert hr using 1
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (show j ≤ n by simpa using hj)]
  apply_fun (fun a : ℤ => (a : ℚ)) using (Int.cast_injective (α := ℚ))
  push_cast
  convert hr' using 1
  apply sum_congr rfl
  intro j _
  dsimp [A,z]
  rw [show (-(2*(u : ℚ))) = 2*(-(u:ℚ)) by ring, mul_pow]
  push_cast
  ring

lemma odd_single_candidate {n B u v : ℕ} (ho : Odd n)
    (hu : u ≤ B) (hv : v ≤ B)
    (h : ∀ t ∈ ({u,v} : Finset ℕ),
      (2:ℤ)^(padicValNat 2 n.centralBinom + (Nat.log 2 B+1)) ∣
        ∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(t:ℤ))^j) :
    u = v := by
  have hsub := odd_scaled_injective ho (Nat.log 2 B+1) (-(u:ℤ)) (-(v:ℤ))
    (dvd_sub (h u (by simp)) (h v (by simp)))
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  have hbn : (B : ℤ) < (2 : ℤ)^(Nat.log 2 B+1) := by exact_mod_cast hb
  have hl : -((2 : ℤ)^(Nat.log 2 B+1)) < -(u:ℤ) - -(v:ℤ) := by omega
  have hr : -(u:ℤ) - -(v:ℤ) < (2 : ℤ)^(Nat.log 2 B+1) := by omega
  have hz : -(u:ℤ) - -(v:ℤ) = 0 := by
    obtain ⟨t, ht⟩ := hsub
    have hp : 0 < (2 : ℤ)^(Nat.log 2 B+1) := by positivity
    rcases lt_trichotomy t 0 with htneg | htz | htpos
    · nlinarith only [ht, hl, mul_nonneg hp.le (show 0 ≤ -t-1 by omega)]
    · simp [ht,htz]
    · nlinarith only [ht, hr, mul_nonneg hp.le (show 0 ≤ t-1 by omega)]
  omega
end OMA.SunBinary

open Polynomial Finset OMA.S_oeis_a002893
namespace OMA.SunArch

lemma ratio_bound (n k : ℕ) :
    (n.choose (k+1))^2 * (k+1).centralBinom ≤
      (2*n^2) * ((n.choose k)^2 * k.centralBinom) := by
  cases k with
  | zero => simp [Nat.centralBinom]; ring_nf; omega
  | succ j =>
    let k := j+1
    change (n.choose (k+1)) ^ 2 * (k+1).centralBinom ≤ _
    have hc : 2 * n.choose (k+1) ≤ n * n.choose k := calc
      2 * n.choose (k+1) ≤ (k+1) * n.choose (k+1) := by gcongr; dsimp [k]; omega
      _ = n.choose k * (n-k) := by rw [mul_comm, Nat.choose_succ_right_eq]
      _ ≤ n * n.choose k := by rw [mul_comm]; gcongr; omega
    have hb : (k+1).centralBinom ≤ 4 * k.centralBinom := by
      refine Nat.le_of_mul_le_mul_left (c := k+1) ?_ (by omega)
      rw [Nat.succ_mul_centralBinom_succ]
      nlinarith only [show 0 ≤ k.centralBinom by omega]
    have hs := Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) hb
    change _ ≤ (2*n^2) * ((n.choose k)^2 * k.centralBinom)
    nlinarith only [hs, show 0 ≤ n^2 * ((n.choose k)^2 * k.centralBinom) by positivity]

lemma alternating_nonneg (l : ℕ) (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i)
    (hm : ∀ i, a (i+1) ≤ a i) :
    0 ≤ ∑ i ∈ range l, (-1 : ℚ)^i * a i := by
  induction l using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one => simpa using ha 0
  | more i ih _ =>
    rw [sum_range_succ', sum_range_succ']
    have hs := ih (fun j => a (j+2)) (fun j => ha (j+2)) (fun j => hm (j+2))
    simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul,
      show ∀ j : ℕ, (-1 : ℚ)^(j+1+1) = (-1 : ℚ)^j by intro j; rw [pow_succ, pow_succ]; ring]
    linarith [hm 0]

/-- Past the largest consecutive coefficient ratio the alternating terms
decrease, and the constant term exceeds the first negative term. -/
lemma denominator_le {n d : ℕ} (hn : 0 < n)
    (hz : (g n).eval (-((d : ℚ)⁻¹)) = 0) : d ≤ 2*n^2 := by
  by_contra! hd
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  let a (i : ℕ) : ℚ := ((n.choose i ^ 2 * i.centralBinom : ℕ) : ℚ) * (d : ℚ)⁻¹^i
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
  have hm (i : ℕ) : a (i+1) ≤ a i := by
    dsimp only [a]
    rw [pow_succ ((d : ℚ)⁻¹) i, ← mul_assoc, mul_right_comm _ ((d : ℚ)⁻¹ ^ i)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← div_eq_mul_inv, div_le_iff₀ hd0]
    have he := (ratio_bound n i).trans (Nat.mul_le_mul_right _ hd.le)
    exact_mod_cast (he.trans_eq (Nat.mul_comm _ _))
  have heq : ∑ i ∈ range (n+1), (-1 : ℚ)^i * a i = 0 := by
    simp only [g, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at hz
    convert hz using 1
    apply sum_congr rfl
    intro i _
    dsimp [a, Nat.centralBinom]
    rw [← neg_one_mul ((d : ℚ)⁻¹), mul_pow]
    ring
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm'] at heq
  rw [sum_range_succ', sum_range_succ'] at heq
  simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul,
    show ∀ j : ℕ, (-1 : ℚ)^(j+1+1) = (-1 : ℚ)^j by intro j; rw [pow_succ, pow_succ]; ring] at heq
  have htail := alternating_nonneg m (fun i => a (i+2)) (fun i => ha (i+2)) (fun i => hm (i+2))
  have h0 : a 0 = 1 := by simp [a]
  have h1 : a 1 < 1 := by
    simpa [a, Nat.centralBinom, mul_comm, div_eq_mul_inv] using
      (div_lt_one hd0).mpr (show (2 : ℚ)*n^2 < d by exact_mod_cast hd)
  linarith

end OMA.SunArch

open Polynomial Finset OMA.S_oeis_a002893

namespace OMA.R_oeis_a002893_R3

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

lemma eval_pos_of_nonneg (n : ℕ) {x : ℚ} (hx : 0 ≤ x) : 0 < (g n).eval x := by
  simp only [g, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_pos' (fun i _ => mul_nonneg (by positivity) (pow_nonneg hx i))
    ⟨0, by simp, by simp⟩

lemma reciprocal_root {n : ℕ} {x : ℚ} (hx : (g n).eval x = 0) :
    ∃ d : ℕ, d ∣ (2*n).choose n ∧ x = -((d : ℚ)⁻¹) := by
  let f : ℤ[X] := ∑ k ∈ range (n+1), C (((n.choose k)^2 * (2*k).choose k : ℕ) : ℤ) * X^k
  have hc (i : ℕ) : f.coeff i = if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℤ) else 0 :=
    OMA.SunPrimeLift.f_coeff (f := fun b => ∑ k ∈ range (b+1),
      C (((b.choose k)^2 * (2*k).choose k : ℕ) : ℤ) * X^k) (fun _ => rfl) n i
  have h0 : f.coeff 0 = 1 := by simp [hc]
  have hn : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
    · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'
  have hlead : f.leadingCoeff = ((2*n).choose n : ℕ) := by
    rw [← coeff_natDegree, hn]
    simp [hc]
  have hneg : x < 0 := lt_of_not_ge (fun h => (eval_pos_of_nonneg n h).ne' hx)
  let := invertibleOfNonzero hneg.ne
  have hm : f.reverse.Monic := by
    change f.reverse.leadingCoeff = 1
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (h0 ▸ one_ne_zero), h0]
  have hr : aeval x⁻¹ f.reverse = 0 := by
    rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff]
    simp only [f, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    simpa [g, eval_finsetSum] using hx
  obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic hm hr
  rw [coeff_zero_reverse, hlead] at hd
  change x⁻¹ = (z : ℚ) at hz
  have hzneg : z < 0 := by exact_mod_cast (hz ▸ inv_lt_zero.mpr hneg : (z : ℚ) < 0)
  refine ⟨z.natAbs, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  · have hab : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hzneg.le
    have hq : (z.natAbs : ℚ) = - (z : ℚ) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun a : ℤ => (a : ℚ)) hab
    simp [hq, ← hz]

/-- At an odd degree, the bounded congruence selects at most one denominator.
If it selects none, findGreatest returns zero and the sum is the leading
coefficient of the original polynomial. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let S (u : ℕ) : ℤ := ∑ j ∈ range (n+1),
      ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u : ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    S (Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)) ≠ 0

/-- Any remaining nonlinear factor must lift a power of X modulo two, and
its degree is bounded below by the full power of two dividing n. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) →
    ¬ 6^(p-1) ≡ 1 [MOD p^2] → n ≠ 2*p^(r+1)) →
    ∀ P : ℤ[X], P.Monic → P.map (Int.castRingHom (ZMod 2)) = X ^ P.natDegree →
    2 ≤ P.natDegree → P.natDegree ≤ n / 2 → 2^(padicValNat 2 n) ≤ P.natDegree →
    ¬ P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j

lemma odd_candidate_contradiction (h₁ : H1) {n d : ℕ} (hn : 1 < n) (ho : Odd n)
    (hd : d ∣ n.centralBinom) (hv : padicValNat 2 d = 1)
    (hx : (g n).eval (-((d : ℚ)⁻¹)) = 0) : False := by
  have hdpos : d ≠ 0 := by intro he; simp [he] at hv
  have hd₂ : 2 ∣ d := by
    have := pow_padicValNat_dvd (p := 2) (n := d)
    simpa [hv] using this
  obtain ⟨u, rfl⟩ := hd₂
  have hu := OMA.SunArch.denominator_le (by omega : 0 < n) hx
  have hub : u ≤ n^2 := by omega
  let S (t : ℕ) : ℤ := ∑ j ∈ range (n+1),
    ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(t : ℤ))^j
  let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
  let P (t : ℕ) := 2*t ∣ n.centralBinom ∧ M ∣ S t
  have hzero : S u = 0 := OMA.SunBinary.root_scaled_zero (by omega)
    (by simpa [g, eval_finsetSum] using hx)
  have hpu : P u := ⟨hd, hzero ▸ dvd_zero _⟩
  let v := Nat.findGreatest P (n^2)
  have hpv : P v := Nat.findGreatest_spec hub hpu
  have he : u = v := by
    apply OMA.SunBinary.odd_single_candidate ho hub (Nat.findGreatest_le _)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa only [M, S, Nat.add_assoc] using hpu.2
    · simpa only [M, S, Nat.add_assoc] using hpv.2
  have hne : S v ≠ 0 := h₁ n hn ho
  exact hne (he ▸ hzero)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002893.main := by
  intro h₁ h₂ n hpos
  by_cases hfamily : ∃ p r : ℕ, p.Prime ∧ 5 ≤ p ∧ (¬ IsSquare (10 : ZMod p)) ∧
      (¬ 6^(p-1) ≡ 1 [MOD p^2]) ∧ n = 2*p^(r+1)
  · obtain ⟨p, r, hp, h5, hs, hw, rfl⟩ := hfamily
    exact OMA.SunPrimeLift.irreducible_double_prime_power hp h5 hs hw r
  have hdeg := g_natDegree n
  have hpos' : 0 < (g n).natDegree := by omega
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hpos')
    (not_isUnit_of_natDegree_pos _ hpos')).mpr
  intro q hq hr hd
  rw [mem_Ioc, hdeg] at hr
  by_cases hlin : q.natDegree = 1
  · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hq.ne_zero).mpr hlin)
    have hx' : (g n).eval x = 0 := hx.dvd hd
    have hval := OMA.SunBinary.rational_root_necessary (n := n) (x := x)
    obtain ⟨ho, hv⟩ := hval (by simpa [g, eval_finsetSum] using hx')
    obtain ⟨d, hdiv, rfl⟩ := reciprocal_root hx'
    rw [padicValRat.neg, padicValRat.inv, padicValRat.of_nat] at hv
    exact odd_candidate_contradiction h₁ (by omega) ho hdiv (by omega) hx'
  · obtain ⟨P, hm, hdegP, hmod, hdiv⟩ := OMA.SunBinary.reverse_factor n hd
    rw [← hdegP] at hr hmod hlin
    apply h₂ n (fun p r hp h5 hs hw he => hfamily ⟨p, r, hp, h5, hs, hw, he⟩)
      P hm hmod (by omega) hr.2 _ hdiv
    by_contra! hsmall
    exact OMA.SunBinary.small_degree_not_dvd (pow_padicValNat_dvd (p := 2) (n := n))
      hr.1 hsmall hm rfl hmod hdiv

end OMA.R_oeis_a002893_R3
