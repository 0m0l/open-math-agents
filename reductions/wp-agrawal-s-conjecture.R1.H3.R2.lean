import OMAReductions.R_wp_agrawal_s_conjecture_R1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib

/-!
# Reduction `wp-agrawal-s-conjecture.R1.H3.R2`

`H3` is the prime-modulus core of Agrawal's conjecture. This file cuts it along the sign of
the Gauss factor `p* = (-1)^((p-1)/2) * p`, carrying the Euler criterion
`p*^((n-1)/2) ≡ (n/p) (mod n)` (proved below from the polynomial congruence, via Gauss's
lemma) as an explicit hypothesis in each half. `main` disposes of even `n` and derives the
Euler hypothesis from the parent's data, so `H1` and `H2` imply `H3`.

Credit: the exclusion of even `n` (`reciprocal_odd`) is adapted from the merged proof
`proofs/AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H1.lean` (@steveDOTdigital, PR #18212), as in
`reductions/wp-agrawal-s-conjecture.R2.lean`.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R2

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


/-! ## The Euler criterion -/


/-!
# An Euler criterion from Agrawal's hypothesis

For odd `n`, coprime to an odd prime `p`, the hypothesis
`X^p - 1 ∣ (X - 1)^n - (X^n - 1)` in `(ZMod n)[X]` implies the Euler-type congruence

  `(p*)^((n-1)/2) = (n/p)  in ZMod n`,  where `p* = (-1)^((p-1)/2) * p`.

This is one direction only; the converse is false.

The proof uses Gauss's lemma and the cyclotomic identity `∏_{b=1}^{p-1} (1 - ζ^b) = p`.
-/


open Polynomial

/-! ## Part 1: the complex product identity -/

/-- `∏_{b=1}^{p-1} (1 - ω^b) = p` for `ω` a primitive `p`-th root of unity in `ℂ`. -/
theorem prod_one_sub_pow_eq_p (p : ℕ) [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∏ b ∈ Finset.Ico 1 p, (1 - ω ^ b) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hroot : (p : ℂ) = ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) := by
    have hc := cyclotomic_eq_prod_X_sub_primitiveRoots (K := ℂ) hω
    have h := congrArg (Polynomial.eval (1 : ℂ)) hc
    simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one_cyclotomic_prime]
      using h
  rw [hroot]
  refine Finset.prod_bij (fun b _ => ω ^ b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_Ico] at hb
    rw [mem_primitiveRoots hp.pos]
    exact hω.pow_of_coprime b
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb.1 hb.2)).symm
  · intro b₁ hb₁ b₂ hb₂ h
    rw [Finset.mem_Ico] at hb₁ hb₂
    exact hω.pow_inj hb₁.2 hb₂.2 h
  · intro μ hμ
    rw [mem_primitiveRoots hp.pos] at hμ
    obtain ⟨i, hip, hic, rfl⟩ := (hω.isPrimitiveRoot_iff).mp hμ
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, hip⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp at hic
      exact absurd hic hp.ne_one
    · exact hpos
  · intro b _; rfl

/-! ## Part 2: the integer polynomial divisibility -/

/-- `Φ_p` divides `∏_{b=1}^{p-1} (1 - X^b) - p` over `ℤ`. -/
theorem cyclotomic_dvd_prod_sub (p : ℕ) [Fact p.Prime] :
    (cyclotomic p ℤ) ∣ (∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : ℤ[X])) - C (p : ℤ) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hωdef
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [cyclotomic_eq_minpoly hω hp.pos]
  refine minpoly.isIntegrallyClosed_dvd ?_ ?_
  · refine ⟨X ^ p - 1, monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
    simp [hω.pow_eq_one]
  · have hone := prod_one_sub_pow_eq_p p hω
    simp only [map_sub, map_prod, map_one, map_pow, aeval_X, aeval_C, map_natCast]
    rw [hone]
    ring

/-! ## Part 3: elementary Nat and unit lemmas -/

/-- `(p - t) * n % p = (p - t * n % p) % p` for `t ≤ p`. -/
private lemma sub_mul_mod {p : ℕ} (hp : 0 < p) {t n : ℕ} (ht : t ≤ p) :
    (p - t) * n % p = (p - t * n % p) % p := by
  have hsum : (p - t) * n + t * n = p * n := by
    rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right n ht)]
  have hmod : ((p - t) * n % p + t * n % p) % p = 0 := by
    rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
  set ra := (p - t) * n % p with hra
  set rb := t * n % p with hrb
  have hra_lt : ra < p := Nat.mod_lt _ hp
  have hrb_lt : rb < p := Nat.mod_lt _ hp
  have hmod' : (ra + rb) % p = 0 := hmod
  have hdvd : p ∣ ra + rb := Nat.dvd_of_mod_eq_zero hmod'
  have h2p : ra + rb < 2 * p := by omega
  have hcases : ra + rb = 0 ∨ ra + rb = p := by
    rcases Nat.eq_zero_or_pos (ra + rb) with h | h
    · exact Or.inl h
    · have hge : 0 < (ra + rb) / p := Nat.div_pos (Nat.le_of_dvd h hdvd) hp
      have hlt : (ra + rb) / p < 2 := by
        rw [Nat.div_lt_iff_lt_mul hp]
        omega
      have hone : (ra + rb) / p = 1 := by omega
      have hmul := Nat.div_mul_cancel hdvd
      rw [hone, one_mul] at hmul
      exact Or.inr hmul.symm
  rcases hcases with h0 | hp'
  · have hrb0 : rb = 0 := (Nat.add_eq_zero_iff.mp h0).2
    have hra0 : ra = 0 := (Nat.add_eq_zero_iff.mp h0).1
    rw [hra0, hrb0, Nat.sub_zero, Nat.mod_self]
  · have hrbpos : 0 < rb := by
      rcases Nat.eq_zero_or_pos rb with h | h
      · rw [h, Nat.add_zero] at hp'; omega
      · exact h
    have hra' : ra = p - rb := by omega
    rw [hra']
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `Odd` gives `p % 2 = 1`, hence `2 * (p / 2) + 1 = p`. -/
private lemma two_mul_div_two_add_one {p : ℕ} (hp : p % 2 = 1) : 2 * (p / 2) + 1 = p := by
  omega

section Gauss

variable {S : Type*} [CommRing S] {p n : ℕ}

/-- `ζ` is a unit when `ζ ^ p = 1`, `p ≠ 0`. -/
private lemma isUnit_of_pow_eq_one (hp : 0 < p) {ζ : S} (h : ζ ^ p = 1) : IsUnit ζ := by
  refine IsUnit.of_mul_eq_one (b := ζ ^ (p - 1)) ?_
  calc ζ * ζ ^ (p - 1) = ζ ^ 1 * ζ ^ (p - 1) := by rw [pow_one]
    _ = ζ ^ (1 + (p - 1)) := (pow_add ζ 1 (p - 1)).symm
    _ = ζ ^ p := by rw [show 1 + (p - 1) = p from by omega]
    _ = 1 := h

/-- The negation symmetry of `f t = ζ^t - ζ^(p-t)`. -/
private lemma f_neg {ζ : S} {t : ℕ} (ht : t ≤ p) :
    ζ ^ (p - t) - ζ ^ (p - (p - t)) = -(ζ ^ t - ζ ^ (p - t)) := by
  rw [Nat.sub_sub_self ht]
  ring

end Gauss

/-! ## Part 4: arithmetic helpers for the Gauss step -/

/-- Multiplication by `n` modulo the prime `p` is injective on `[0, p)`. -/
private lemma mul_mod_inj {n p : ℕ} [Fact p.Prime] (hc : n.Coprime p) {a b : ℕ}
    (ha : a < p) (hb : b < p) (h : a * n % p = b * n % p) : a = b := by
  have hu : IsUnit ((n : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr hc
  have hne : ((n : ℕ) : ZMod p) ≠ 0 := hu.ne_zero
  have h1 : ((a * n : ℕ) : ZMod p) = ((b * n : ℕ) : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact h
  push_cast at h1
  have h2 : (a : ZMod p) = (b : ZMod p) := mul_right_cancel₀ hne h1
  rw [ZMod.natCast_eq_natCast_iff] at h2
  exact Nat.ModEq.eq_of_lt_of_lt h2 ha hb

/-- Two residues of small multiples of `n` cannot sum to `p`. -/
private lemma add_mod_ne {n p : ℕ} [Fact p.Prime] (hc : n.Coprime p) {a b : ℕ}
    (hpos : 0 < a + b) (hab : a + b < p) (h : a * n % p + b * n % p = p) : False := by
  have hpn : p.Coprime n := hc.symm
  have h1 : (a * n % p + b * n % p) % p = ((a + b) * n) % p := by
    rw [← Nat.add_mod]
    congr 1
    ring
  have h2 : ((a + b) * n) % p = 0 := by rw [← h1, h, Nat.mod_self]
  have hdvd : p ∣ (a + b) * n := Nat.dvd_of_mod_eq_zero h2
  exact Nat.not_dvd_of_pos_of_lt hpos hab (hpn.dvd_of_dvd_mul_right hdvd)

/-- `∑_{k=1}^{p-1} (p - k) = p * (p-1)/2` for odd `p`. -/
private lemma odd_sum_Ico {p : ℕ} (hpmod : p % 2 = 1) :
    ∑ k ∈ Finset.Ico 1 p, (p - k) = p * ((p - 1) / 2) := by
  have hbij : ∑ k ∈ Finset.Ico 1 p, (p - k) = ∑ k ∈ Finset.Ico 1 p, k := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb h
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      exact ⟨p - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k _
      rfl
  rw [hbij]
  have hins : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 p := by simp only [Finset.mem_Ico]; omega
  have hsum := Finset.sum_range_id p
  rw [hins, Finset.sum_insert h0, zero_add] at hsum
  rw [hsum]
  have hodd : Odd p := Nat.odd_iff.mpr hpmod
  have h2dvd : 2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact Nat.mul_div_assoc p h2dvd

section GaussStep

variable {S : Type*} [CommRing S] {p n : ℕ} [Fact p.Prime]

/-- `ζ^t - ζ^(p-t)` written as a product. -/
private lemma f_eq {ζ : S} (hζp : ζ ^ p = 1) {t : ℕ} (ht : t ≤ p) :
    ζ ^ (p - t) * (ζ ^ (2 * t) - 1) = ζ ^ t - ζ ^ (p - t) := by
  have h1 : ζ ^ (p - t) * ζ ^ (2 * t) = ζ ^ (p - t + 2 * t) := (pow_add _ _ _).symm
  have h2 : p - t + 2 * t = p + t := by omega
  have h3 : ζ ^ (p + t) = ζ ^ t := by rw [pow_add, hζp, one_mul]
  calc ζ ^ (p - t) * (ζ ^ (2 * t) - 1)
      = ζ ^ (p - t) * ζ ^ (2 * t) - ζ ^ (p - t) * 1 := by ring
    _ = ζ ^ (p - t + 2 * t) - ζ ^ (p - t) := by simp only [h1, mul_one]
    _ = ζ ^ (p + t) - ζ ^ (p - t) := by rw [h2]
    _ = ζ ^ t - ζ ^ (p - t) := by rw [h3]

/-- The square of `f t`, in terms of the pair `(t, p - t)`. -/
private lemma f_sq {ζ : S} (t : ℕ) :
    (ζ ^ t - ζ ^ (p - t)) ^ 2 = -((ζ ^ t - ζ ^ (p - t)) * (ζ ^ (p - t) - ζ ^ t)) := by
  ring

/-- The power identity `f(t)^n = f(tn mod p)`. -/
private lemma f_pow_n {ζ : S} (hζp : ζ ^ p = 1)
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) {t : ℕ} (ht : t ≤ p) :
    (ζ ^ t - ζ ^ (p - t)) ^ n = ζ ^ (t * n % p) - ζ ^ (p - t * n % p) := by
  have hp : p.Prime := Fact.out
  have h2tp : (ζ ^ (2 * t)) ^ p = 1 := by
    rw [← pow_mul, pow_mul', hζp, one_pow]
  have hh := hyp (ζ ^ (2 * t)) h2tp
  have hstep : (ζ ^ t - ζ ^ (p - t)) ^ n = ζ ^ (t * n) - ζ ^ ((p - t) * n) := by
    have hft : ζ ^ t - ζ ^ (p - t) = ζ ^ (p - t) * (ζ ^ (2 * t) - 1) := (f_eq hζp ht).symm
    have h1 : (ζ ^ (p - t)) ^ n = ζ ^ ((p - t) * n) := by rw [← pow_mul]
    have h2 : (ζ ^ (2 * t)) ^ n = ζ ^ (2 * t * n) := by rw [← pow_mul]
    rw [hft, mul_pow, h1, hh, h2]
    have hexp : (p - t) * n + 2 * t * n = (p + t) * n := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hpowed : ζ ^ ((p + t) * n) = ζ ^ (t * n) := by
      have hsplit : (p + t) * n = p * n + t * n := by ring
      rw [hsplit, pow_add, pow_mul, hζp, one_pow, one_mul]
    calc ζ ^ ((p - t) * n) * (ζ ^ (2 * t * n) - 1)
        = ζ ^ ((p - t) * n) * ζ ^ (2 * t * n) - ζ ^ ((p - t) * n) * 1 := by ring
      _ = ζ ^ ((p - t) * n + 2 * t * n) - ζ ^ ((p - t) * n) := by simp only [← pow_add, mul_one]
      _ = ζ ^ ((p + t) * n) - ζ ^ ((p - t) * n) := by rw [hexp]
      _ = ζ ^ (t * n) - ζ ^ ((p - t) * n) := by rw [hpowed]
  rw [hstep]
  calc ζ ^ (t * n) - ζ ^ ((p - t) * n)
      = ζ ^ (t * n % p) - ζ ^ ((p - t) * n % p) := by
        rw [pow_eq_pow_mod (t * n) hζp, pow_eq_pow_mod ((p - t) * n) hζp]
    _ = ζ ^ (t * n % p) - ζ ^ ((p - t * n % p) % p) := by
        rw [sub_mul_mod hp.pos ht]
    _ = ζ ^ (t * n % p) - ζ ^ (p - t * n % p) := by
        rw [← pow_eq_pow_mod (p - t * n % p) hζp]

/-- `∏_{b≠0} (1 - ζ^b) = p` for a root `ζ` of `Φ_p` in any commutative ring. -/
theorem cyclotomic_dvd_prod_sub' (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    cyclotomic p R ∣ (∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : R[X])) - C (p : R) := by
  have hmap := map_dvd (Int.castRingHom R) (cyclotomic_dvd_prod_sub p)
  simpa [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_prod,
    Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X] using hmap

/-- Split the full product at `p/2`, reindexing the upper half by `v ↦ p - v`. -/
private lemma prod_f_split {ζ : S} {p : ℕ} (hpmod : p % 2 = 1) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k))
      = (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)))
        * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ (p - u) - ζ ^ u) := by
  have hunion : Finset.Ico 1 (p / 2).succ ∪ Finset.Ico (p / 2).succ p = Finset.Ico 1 p :=
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
  have hdisj : Disjoint (Finset.Ico 1 (p / 2).succ) (Finset.Ico (p / 2).succ p) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Ico] at hx hy
    omega
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_bij (fun v _ => p - v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_Ico] at hv ⊢
    omega
  · intro a ha b hb h
    simp only [Finset.mem_Ico] at ha hb
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    refine ⟨p - b, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro v hv
    simp only [Finset.mem_Ico] at hv
    rw [Nat.sub_sub_self (by omega)]

/-- Doubling is a permutation of `{1, …, p-1}` modulo `p`. -/
private lemma prod_two_mul {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1) = ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 2 < p := by
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  have hcop : Nat.Coprime 2 p :=
    ((hp.coprime_iff_not_dvd (n := 2)).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hp3)).symm
  have hne : ∀ k ∈ Finset.Ico 1 p, 2 * k % p ≠ 0 := by
    intro k hk h0
    simp only [Finset.mem_Ico] at hk
    have hdvd : p ∣ 2 * k := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by norm_num) hp3) h
    · exact (Nat.not_dvd_of_pos_of_lt hk.1 hk.2) h
  have hinj : Set.InjOn (fun k => 2 * k % p) ↑(Finset.Ico 1 p) := by
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    refine mul_mod_inj (n := 2) hcop ha.2 hb.2 ?_
    rw [Nat.mul_comm a 2, Nat.mul_comm b 2]
    exact h
  have hsub : (Finset.Ico 1 p).image (fun k => 2 * k % p) ⊆ Finset.Ico 1 p := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_Ico] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    have := hne k (by simp only [Finset.mem_Ico]; exact ⟨hk.1, hk.2⟩)
    omega
  have himage : (Finset.Ico 1 p).image (fun k => 2 * k % p) = Finset.Ico 1 p := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj]
  calc ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1)
      = ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k % p) - 1) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        simp only [pow_eq_pow_mod (2 * k) hζp]
    _ = ∏ b ∈ (Finset.Ico 1 p).image (fun k => 2 * k % p), (ζ ^ b - 1) :=
        (Finset.prod_image (s := Finset.Ico 1 p) (g := fun k => 2 * k % p)
          (f := fun x => ζ ^ x - 1) hinj).symm
    _ = ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) := by rw [himage]

/-- The full product `∏_{k=1}^{p-1} (ζ^k - ζ^{p-k})` equals `p`. -/
private lemma prod_f_full {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S)) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k)) = (p : S) := by
  have h1 : ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k))
      = (∏ k ∈ Finset.Ico 1 p, ζ ^ (p - k))
        * ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k hk
    simp only [Finset.mem_Ico] at hk
    exact (f_eq hζp (by omega)).symm
  have hfirst : ∏ k ∈ Finset.Ico 1 p, ζ ^ (p - k) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum, odd_sum_Ico hpmod, pow_mul, hζp, one_pow]
  have hlast : ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) = (p : S) := by
    have hneg : ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1)
        = ∏ b ∈ Finset.Ico 1 p, (-(1 - ζ ^ b) : S) := by
      refine Finset.prod_congr rfl ?_
      intro b _
      ring
    rw [hneg, Finset.prod_neg, Nat.card_Ico, hprod,
      Even.neg_one_pow (⟨(p - 1) / 2, by omega⟩ : Even (p - 1)), one_mul]
  rw [h1, hfirst, one_mul, prod_two_mul hpmod hζp, hlast]

/-- `G² = (-1)^{(p-1)/2} · p`. -/
private lemma prod_f_sq {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S)) :
    (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u))) ^ 2
      = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
  have hcard : (Finset.Ico 1 (p / 2).succ).card = p / 2 := by
    rw [Nat.card_Ico]
    omega
  have hstep : ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) ^ 2
      = (-1 : S) ^ (p / 2)
        * ((∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)))
          * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ (p - u) - ζ ^ u)) := by
    have h1 : ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) ^ 2
        = ∏ u ∈ Finset.Ico 1 (p / 2).succ,
            (-((ζ ^ u - ζ ^ (p - u)) * (ζ ^ (p - u) - ζ ^ u)) : S) := by
      refine Finset.prod_congr rfl ?_
      intro u _
      exact f_sq u
    rw [h1, Finset.prod_neg, Finset.prod_mul_distrib, hcard]
  rw [← Finset.prod_pow, hstep, ← prod_f_split hpmod, prod_f_full hpmod hζp hprod,
    show p / 2 = (p - 1) / 2 by omega]

/-- Gauss's lemma step: `G^n = (n/p) · G`. -/
private lemma gauss_prod_pow {ζ : S} {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n)
    (hc : n.Coprime p) (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S))
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) :
    (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u))) ^ n
      = ((legendreSym p n : ℤ) : S)
        * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) := by
  have hp : p.Prime := Fact.out
  have hpmod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hhalf : 2 * (p / 2) + 1 = p := two_mul_div_two_add_one hpmod
  have hpn : ¬ p ∣ n := (hp.coprime_iff_not_dvd).mp hc.symm
  set A := Finset.Ico 1 (p / 2).succ with hA
  set r : ℕ → ℕ := fun u => u * n % p with hr
  set σ : ℕ → S := fun u => if r u ≤ p / 2 then (1 : S) else -1 with hσ
  set φ : ℕ → ℕ := fun u => if r u ≤ p / 2 then r u else p - r u with hφ
  set N := A.filter (fun u => p / 2 < r u) with hN
  have hmem : ∀ u ∈ A, 1 ≤ u ∧ u < (p / 2).succ := by
    intro u hu
    simpa [hA, Finset.mem_Ico] using hu
  have hrlt : ∀ u, r u < p := fun u => Nat.mod_lt _ hp.pos
  have hlt : ∀ u ∈ A, u < p := fun u hu =>
    lt_of_le_of_lt (Nat.le_of_lt_succ (hmem u hu).2) (Nat.div_lt_self hp.pos (by decide))
  have hrpos : ∀ u ∈ A, 0 < r u := by
    intro u hu
    rcases Nat.eq_zero_or_pos (r u) with h0 | h0
    · have h0' : u * n % p = 0 := by simpa [hr] using h0
      rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0') with h | h
      · exact absurd h (Nat.not_dvd_of_pos_of_lt (hmem u hu).1 (hlt u hu))
      · exact absurd h hpn
    · exact h0
  have hφmem : ∀ u ∈ A, φ u ∈ A := by
    intro u hu
    have hu' := hmem u hu
    have hrp := hrpos u hu
    have hrl := hrlt u
    by_cases hle : r u ≤ p / 2
    · simp only [hA, Finset.mem_Ico, hφ, if_pos hle]
      omega
    · have hgt : p / 2 < r u := by omega
      simp only [hA, Finset.mem_Ico, hφ, if_neg hle]
      omega
  have hσφ : ∀ u ∈ A, ζ ^ (r u) - ζ ^ (p - r u)
      = σ u * (ζ ^ (φ u) - ζ ^ (p - φ u)) := by
    intro u hu
    by_cases hle : r u ≤ p / 2
    · simp only [hσ, hφ, if_pos hle]
      ring
    · simp only [hσ, hφ, if_neg hle]
      rw [Nat.sub_sub_self (le_of_lt (hrlt u))]
      ring
  have hφinj : Set.InjOn φ ↑A := by
    intro a ha b hb hab
    have ha' := hmem a ha
    have hb' := hmem b hb
    have hra := hrpos a ha
    have hrb := hrpos b hb
    have hral := hrlt a
    have hrbl := hrlt b
    by_cases h1 : r a ≤ p / 2
    · by_cases h2 : r b ≤ p / 2
      · simp only [hφ, if_pos h1, if_pos h2] at hab
        exact mul_mod_inj (n := n) hc (hlt a ha) (hlt b hb) (by simpa [hr] using hab)
      · simp only [hφ, if_pos h1, if_neg h2] at hab
        have hsum : r a + r b = p := by
          rw [hab, Nat.sub_add_cancel (le_of_lt hrbl)]
        have habp : a + b < p := by
          have ha3 : a ≤ p / 2 := Nat.le_of_lt_succ ha'.2
          have hb3 : b ≤ p / 2 := Nat.le_of_lt_succ hb'.2
          omega
        exact (add_mod_ne (n := n) hc (by omega) habp hsum).elim
    · by_cases h2 : r b ≤ p / 2
      · simp only [hφ, if_neg h1, if_pos h2] at hab
        have hsum : r a + r b = p := by
          rw [← hab, Nat.add_sub_of_le (le_of_lt hral)]
        have habp : a + b < p := by
          have ha3 : a ≤ p / 2 := Nat.le_of_lt_succ ha'.2
          have hb3 : b ≤ p / 2 := Nat.le_of_lt_succ hb'.2
          omega
        exact (add_mod_ne (n := n) hc (by omega) habp hsum).elim
      · simp only [hφ, if_neg h1, if_neg h2] at hab
        have : r a = r b := by omega
        exact mul_mod_inj (n := n) hc (hlt a ha) (hlt b hb) (by simpa [hr] using this)
  have himage : A.image φ = A := by
    have hsub : A.image φ ⊆ A := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact hφmem u hu
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hφinj]
  have hGφ : ∏ u ∈ A, (ζ ^ (φ u) - ζ ^ (p - φ u))
      = ∏ u ∈ A, (ζ ^ u - ζ ^ (p - u)) := by
    calc ∏ u ∈ A, (ζ ^ (φ u) - ζ ^ (p - φ u))
        = ∏ x ∈ A.image φ, (ζ ^ x - ζ ^ (p - x)) :=
          (Finset.prod_image (f := fun x => ζ ^ x - ζ ^ (p - x)) hφinj).symm
      _ = ∏ u ∈ A, (ζ ^ u - ζ ^ (p - u)) := by rw [himage]
  have hσprod : ∏ u ∈ A, σ u = (-1 : S) ^ N.card := by
    have h1 : ∀ u ∈ A, σ u = if u ∈ N then (-1 : S) else 1 := by
      intro u hu
      by_cases hle : r u ≤ p / 2
      · have hnot : u ∉ N := by
          simp only [hN, Finset.mem_filter, not_and]
          intro _ hgt
          omega
        simp only [hσ, if_pos hle, hnot, if_false]
      · have hin : u ∈ N := by
          simp only [hN, Finset.mem_filter]
          exact ⟨hu, Nat.lt_of_not_le hle⟩
        simp only [hσ, if_neg hle, hin, if_true]
    calc ∏ u ∈ A, σ u
        = ∏ u ∈ A, (if u ∈ N then (-1 : S) else 1) := Finset.prod_congr rfl h1
      _ = ∏ u ∈ N, (if u ∈ N then (-1 : S) else 1) :=
          (Finset.prod_subset (Finset.filter_subset (fun u => p / 2 < r u) A)
            (by intro x _ hx; rw [if_neg hx])).symm
      _ = ∏ _u ∈ N, (-1 : S) := Finset.prod_congr rfl (by intro u hu; rw [if_pos hu])
      _ = (-1 : S) ^ N.card := Finset.prod_const _
  have hcastN : ((legendreSym p n : ℤ) : S) = (-1 : S) ^ N.card := by
    have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
      intro h
      exact hpn ((ZMod.natCast_eq_zero_iff n p).mp (by simpa only [Int.cast_natCast] using h))
    have hg := ZMod.gauss_lemma (p := p) (a := (n : ℤ)) hp2 hne
    have hcard : N.card = ((Finset.Ico 1 (p / 2).succ).filter
        (fun x : ℕ => p / 2 < (((n : ℤ) : ZMod p) * (x : ZMod p)).val)).card := by
      rw [hN, hA]
      congr 1
      refine Finset.filter_congr ?_
      intro x _
      show p / 2 < r x ↔ p / 2 < (((n : ℤ) : ZMod p) * (x : ZMod p)).val
      have hx : ((n : ℤ) : ZMod p) * (x : ZMod p) = ((n * x : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [hx, ZMod.val_natCast]
      simp only [hr]
      rw [Nat.mul_comm]
    rw [hg, hcard, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hstep : (∏ u ∈ A, (ζ ^ u - ζ ^ (p - u))) ^ n
      = ∏ u ∈ A, (ζ ^ (r u) - ζ ^ (p - r u)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro u hu
    have hu' : u ≤ p := by have := (hmem u hu).2; omega
    simpa [hr] using f_pow_n hζp hyp hu'
  rw [hstep, Finset.prod_congr rfl hσφ, Finset.prod_mul_distrib, hσprod, hGφ, hcastN]

/-- The Euler criterion: the Agrawal congruence modulo `X^p - 1` forces
`(p*)^((n-1)/2) = (n/p)` in `ZMod n`. -/
theorem gauss_step {ζ : S} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n) (hc : n.Coprime p)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S))
    (hpu : IsUnit (p : S))
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) :
    (((-1) ^ ((p - 1) / 2) * p : ℤ) : S) ^ ((n - 1) / 2)
      = ((legendreSym p n : ℤ) : S) := by
  have hp : p.Prime := Fact.out
  have hpmod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set G := ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) with hG
  have hG2 : G ^ 2 = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
    rw [hG]
    exact prod_f_sq hpmod hζp hprod
  have hGn : G ^ n = ((legendreSym p n : ℤ) : S) * G := by
    rw [hG]
    exact gauss_prod_pow hp2 hn hc hζp hprod hyp
  have hunit : IsUnit ((-1 : S) ^ ((p - 1) / 2) * (p : S)) :=
    ((isUnit_one.neg).pow _).mul hpu
  have h1 : G ^ (n + 1) = ((legendreSym p n : ℤ) : S) * ((-1 : S) ^ ((p - 1) / 2) * (p : S)) := by
    rw [pow_succ, hGn, mul_assoc, ← pow_two, hG2]
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have h2 : G ^ (n + 1) = G ^ (n - 1) * ((-1 : S) ^ ((p - 1) / 2) * (p : S)) := by
    rw [← show n - 1 + 2 = n + 1 by omega, pow_add, hG2]
  have hGeq : G ^ (n - 1) = ((legendreSym p n : ℤ) : S) :=
    (hunit.mul_left_inj.1 (h1.symm.trans h2)).symm
  have hpow : G ^ (n - 1) = ((-1 : S) ^ ((p - 1) / 2) * (p : S)) ^ ((n - 1) / 2) := by
    rw [show n - 1 = 2 * ((n - 1) / 2) by omega, pow_mul, hG2,
      show 2 * ((n - 1) / 2) / 2 = (n - 1) / 2 by omega]
  have hbase : ((((-1) ^ ((p - 1) / 2) * p : ℤ) : S)) = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
    push_cast
    ring
  rw [hbase, ← hpow, hGeq]

end GaussStep

/-- A monic polynomial of positive degree has no nonzero constant multiples. -/
private lemma C_eq_zero_of_dvd {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) {c : R} (h : f ∣ C c) : c = 0 := by
  rcases h with ⟨q, hq⟩
  by_contra hc
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hc (C_eq_zero.mp hq)
  have hnd := hf.natDegree_mul' hq0
  rw [← hq, Polynomial.natDegree_C] at hnd
  omega

/-- **The Euler criterion for Agrawal's congruence.** -/
theorem euler_of_hyp {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n)
    (hc : n.Coprime p)
    (h : (X ^ p - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (((-1) ^ ((p - 1) / 2) * p : ℤ) : ZMod n) ^ ((n - 1) / 2)
      = ((legendreSym p n : ℤ) : ZMod n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim _ _
  have hp : p.Prime := Fact.out
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn1lt : 1 < n := by omega
  haveI : Fact (1 < n) := ⟨hn1lt⟩
  have hpunit : IsUnit ((p : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hc.symm
  let Φ : (ZMod n)[X] := cyclotomic p (ZMod n)
  have hΦmonic : Φ.Monic := cyclotomic.monic p (ZMod n)
  have hΦdeg : 0 < Φ.natDegree := by
    rw [show Φ = cyclotomic p (ZMod n) from rfl, natDegree_cyclotomic, Nat.totient_prime hp]
    exact Nat.sub_pos_of_lt hp.one_lt
  have hζp : (AdjoinRoot.root Φ) ^ p = 1 := by
    have hdvd : Φ ∣ (X ^ p - 1 : (ZMod n)[X]) := by
      have hprod := prod_cyclotomic_eq_X_pow_sub_one hp.pos (ZMod n)
      rw [show Φ = cyclotomic p (ZMod n) from rfl, ← hprod]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne_zero⟩)
    rcases hdvd with ⟨q, hq⟩
    have h' : (AdjoinRoot.mk Φ) (X ^ p - 1 : (ZMod n)[X]) = 0 := by
      rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h'
    exact sub_eq_zero.mp h'
  have hprod : ∏ b ∈ Finset.Ico 1 p, (1 - (AdjoinRoot.root Φ) ^ b) = (p : AdjoinRoot Φ) := by
    rcases cyclotomic_dvd_prod_sub' (ZMod n) p with ⟨q, hq⟩
    have h' : (AdjoinRoot.mk Φ)
        ((∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : (ZMod n)[X])) - C (p : ZMod n)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    simp only [map_sub, map_prod, map_pow, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h'
    rw [show (AdjoinRoot.of Φ) (p : ZMod n) = ((p : ℕ) : AdjoinRoot Φ) from map_natCast _ p] at h'
    exact sub_eq_zero.mp h'
  have hhyp : ∀ x : AdjoinRoot Φ, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1 := by
    intro x hx
    rcases h with ⟨Q, hQ⟩
    have h' := congrArg (eval₂ (AdjoinRoot.of Φ) x) hQ
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, eval₂_mul, hx,
      sub_self, zero_mul] at h'
    exact sub_eq_zero.mp h'
  have hpu : IsUnit ((p : ℕ) : AdjoinRoot Φ) := by
    have := IsUnit.map (AdjoinRoot.of Φ) hpunit
    simpa using this
  have key := gauss_step (S := AdjoinRoot Φ) (p := p) (n := n) (ζ := AdjoinRoot.root Φ)
    hp2 hn hc hζp hprod hpu hhyp
  set A : ZMod n := (((-1) ^ ((p - 1) / 2) * p : ℤ) : ZMod n) with hA
  set B : ZMod n := ((legendreSym p n : ℤ) : ZMod n) with hB
  have keyS : (AdjoinRoot.of Φ) (A ^ ((n - 1) / 2)) = (AdjoinRoot.of Φ) B := by
    rw [map_pow]
    rw [show (AdjoinRoot.of Φ) A = ((A : ZMod n) : AdjoinRoot Φ) from rfl]
    rw [show ((A : ZMod n) : AdjoinRoot Φ) = (((-1) ^ ((p - 1) / 2) * p : ℤ) : AdjoinRoot Φ) from by
      rw [hA]; exact map_intCast _ _]
    rw [show (AdjoinRoot.of Φ) B = ((legendreSym p n : ℤ) : AdjoinRoot Φ) from by
      rw [hB]; exact map_intCast _ _]
    exact key
  have hmk : (AdjoinRoot.mk Φ) (C (A ^ ((n - 1) / 2))) = (AdjoinRoot.mk Φ) (C B) := by
    rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C]
    exact keyS
  have hdvd : Φ ∣ C (A ^ ((n - 1) / 2)) - C B := (AdjoinRoot.mk_eq_mk).mp hmk
  rw [← map_sub] at hdvd
  have hzero : A ^ ((n - 1) / 2) - B = 0 := C_eq_zero_of_dvd hΦmonic hΦdeg hdvd
  exact sub_eq_zero.mp hzero


/-! ## The Euler hypothesis, split by the sign of `p*` -/

/-- For `p ≡ 1 (mod 4)` the Gauss factor `p* = (-1)^((p-1)/2) * p` is just `p`. -/
private lemma base_of_mod_four_one {n p : ℕ} (h : p % 4 = 1) :
    (((-1) ^ ((p - 1) / 2) * (p : ℤ) : ℤ) : ZMod n) = (p : ZMod n) := by
  have h2 : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [Even.neg_one_pow h2, one_mul]
  push_cast
  rfl

/-- For `p ≡ 3 (mod 4)` the Gauss factor is `-p`. -/
private lemma base_of_mod_four_three {n p : ℕ} (h : p % 4 = 3) :
    (((-1) ^ ((p - 1) / 2) * (p : ℤ) : ℤ) : ZMod n) = -(p : ZMod n) := by
  have h2 : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [Odd.neg_one_pow h2]
  push_cast
  ring

/-- `n` is nonzero modulo the prime `p` when the two are coprime. -/
private lemma natCast_ne_zero_of_coprime {n p : ℕ} (hp : p.Prime) (hc : Nat.Coprime n p) :
    ((n : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have h1 : (n : ZMod p) = 0 := by simpa using h0
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h1
  have hg := Nat.dvd_gcd hdvd (dvd_refl p)
  rw [hc.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

/-- Odd `n`, with the Euler criterion as an explicit hypothesis,
in the case `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p % 4 = 1 →
    (IsSquare (n : ZMod p) → (p : ZMod n) ^ ((n - 1) / 2) = 1) →
    (¬ IsSquare (n : ZMod p) → (p : ZMod n) ^ ((n - 1) / 2) = -1) →
    p ∣ n ^ 2 - 1

/-- The same for `p ≡ 3 (mod 4)`, where the Euler base is `-p`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p % 4 = 3 →
    (IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = 1) →
    (¬ IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = -1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1.H3 := by
  intro h1 h2 n p hn hnp hp hp5 hc hr1 hr2 hpp hfer hwie hmult
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hodd : Odd n
  · have hp2 : p ≠ 2 := by omega
    have hq : n.minFac ≠ 0 := (Nat.minFac_prime (by omega : n ≠ 1)).ne_zero
    have hdiv : ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) :=
      (dvd_pow_self _ hq).trans hmult
    have heul := euler_of_hyp hp2 hodd hc hdiv
    have hnz := natCast_ne_zero_of_coprime hp hc
    have hoddp : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    have key : ∀ b : ZMod n, (((-1) ^ ((p - 1) / 2) * (p : ℤ) : ℤ) : ZMod n) = b →
        ((IsSquare (n : ZMod p) → b ^ ((n - 1) / 2) = 1) ∧
         (¬ IsSquare (n : ZMod p) → b ^ ((n - 1) / 2) = -1)) := by
      intro b hb
      constructor
      · intro hs
        have hl : legendreSym p n = 1 := by
          rw [legendreSym.eq_one_iff]
          · simpa using hs
          · exact hnz
        have h' := heul
        rw [hb, hl] at h'
        simpa using h'
      · intro hs
        have hl : legendreSym p n = -1 := by
          apply (legendreSym.eq_neg_one_iff (p := p)).mpr
          simpa using hs
        have h' := heul
        rw [hb, hl] at h'
        simpa using h'
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h41 | h43
    · obtain ⟨a1, a2⟩ := key (p : ZMod n) (base_of_mod_four_one h41)
      exact h1 n p hn hnp hodd hp hp5 hc hr1 hr2 hpp hfer hwie hmult h41 a1 a2
    · obtain ⟨a1, a2⟩ := key (-(p : ZMod n)) (base_of_mod_four_three h43)
      exact h2 n p hn hnp hodd hp hp5 hc hr1 hr2 hpp hfer hwie hmult h43 a1 a2
  · exact absurd (Nat.not_odd_iff_even.mp hodd) (not_even_of_div hn hnp hp hc hmult)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R2
