import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2

/-!
# Base-2 Wieferich primes at periods `2^k`: Pell–Wieferich primes

Step `AgrawalConjecture.agrawal_conjecture.R2.H2.R2.H2` asks that a base-2 Wieferich prime `p`
passes `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(2^k) - 1)` only for `k ≤ 3`. This reduction shows that
the test at period 8 already forces `p` to be a Pell–Wieferich prime: `p^2` divides the Pell number
`P_(p - (2/p))`, where `P_n` is the `√2`-coordinate of `(1 + √2)^n` and `(2/p) = 1` exactly when
`p ≡ ±1 (mod 8)`. So the step holds if no base-2 Wieferich prime is a Pell–Wieferich prime.

* `H1`: primes `p ≡ ±1 (mod 8)`, exponent `p - 1`.
* `H2`: primes `p ≡ ±3 (mod 8)`, exponent `p + 1`.

The known base-2 Wieferich primes are 1093 (`≡ 5`) and 3511 (`≡ 7`); the Pell–Wieferich primes
below `2 · 10^6` are 13, 31 and 1546463, so no prime below `2 · 10^6` is both. The Wieferich
condition cannot be dropped: 13 and 31 are Pell–Wieferich primes. Neither hypothesis is the test
in disguise: 13, 31 and 1546463 fail the test at period 8.

Proof idea. Let `ζ` be the class of `X` in `(ZMod (p^2))[X] / (X^4 + 1)` and `η = -ζ^3 = ζ⁻¹`.
For `k ≥ 3`, `X^4 + 1` divides `X^(2^k) - 1`, and `ζ`, `η` are both roots of `X^4 + 1`, so the
test gives `(ζ - 1)^p = ζ^p - 1` and `(η - 1)^p = η^p - 1`. Put `s = ζ + η`, so `s^2 = 2` and
`(ζ - 1)(η - 1) = 2 - s = s (s - 1)`. Multiplying the two equations gives
`(2 - s)^p = 2 - ε s` with `ε = ±1` according to `p mod 8`. Cancelling `s` (multiply by `s`, then cancel the unit `2`, as `p` is odd)
and using `s^(p-1) = 2^((p-1)/2)` gives `2^((p-1)/2) (s - 1)^p = s - ε`; multiplying by
`(s + 1)^p = (s - 1)^(-p)` gives `(1 + s)^(p - ε) = 2^((p-1)/2)`, a constant. The ring map
`ℤ√2 → (ZMod (p^2))[X] / (X^4 + 1)` sending `√2` to `s = ζ - ζ^3` keeps the two coordinates
apart, so the `√2`-coordinate of `(1 + √2)^(p - ε)` is divisible by `p^2`. The argument uses only
the period-8 component (so it would even exclude `k = 3`) and does not use the Wieferich condition.
-/

open Polynomial

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1

/-- If `y^4 + 1 = 0`, the test congruence at period `2^k` (`k ≥ 3`) gives `(y - 1)^p = y^p - 1`. -/
private theorem root_pow_sub_one {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] (p : ℕ)
    (q : S[X]) (hq : (X - 1 : S[X]) ^ p - (X ^ p - 1) = (X ^ 4 + 1) * q) (y : A)
    (hy : y ^ 4 + 1 = 0) : (y - 1) ^ p = y ^ p - 1 := by
  have e := congrArg (Polynomial.aeval y) hq
  simp only [map_sub, map_pow, aeval_X, map_one, map_mul, map_add, hy, zero_mul] at e
  exact sub_eq_zero.mp e

/-- Reduction of `ζ^p + η^p` modulo 8, for `ζ^4 = -1` and `η = -ζ^3`. -/
private theorem sum_pow {A : Type*} [CommRing A] (p : ℕ) (ζ : A) (hζ : ζ ^ 4 + 1 = 0) :
    ((p % 8 = 1 ∨ p % 8 = 7) → ζ ^ p + (-ζ ^ 3) ^ p = 1 * (ζ - ζ ^ 3)) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → ζ ^ p + (-ζ ^ 3) ^ p = (-1) * (ζ - ζ ^ 3)) := by
  have h8 : ζ ^ 8 = 1 := by linear_combination (ζ ^ 4 - 1) * hζ
  have h8' : (-ζ ^ 3) ^ 8 = 1 := by
    calc (-ζ ^ 3) ^ 8 = (ζ ^ 8) ^ 3 := by ring
      _ = 1 := by rw [h8, one_pow]
  rw [pow_eq_pow_mod p h8, pow_eq_pow_mod p h8']
  constructor
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]
      linear_combination (-ζ ^ 17 + ζ ^ 13 - ζ ^ 9 + ζ ^ 5 + ζ ^ 3 - ζ) * hζ
  · rintro (h | h)
    · rw [h]
      linear_combination (-ζ ^ 5 + ζ) * hζ
    · rw [h]
      linear_combination (-ζ ^ 11 + ζ ^ 7 - ζ ^ 3 + ζ) * hζ

/-- The algebraic core: from the two test equations, `2^m (s - 1)^p = s - ε`. -/
private theorem core_eps {A : Type*} [CommRing A] (p m : ℕ) (hpm : p = 2 * m + 1)
    (hu : IsUnit (2 : A)) (ζ ε : A) (hζ : ζ ^ 4 + 1 = 0)
    (h1 : (ζ - 1) ^ p = ζ ^ p - 1) (h2 : (-ζ ^ 3 - 1) ^ p = (-ζ ^ 3) ^ p - 1)
    (hε : ζ ^ p + (-ζ ^ 3) ^ p = ε * (ζ - ζ ^ 3)) :
    2 ^ m * (ζ - ζ ^ 3 - 1) ^ p = (ζ - ζ ^ 3) - ε := by
  obtain ⟨s, hs⟩ : ∃ s, s = ζ - ζ ^ 3 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = -ζ ^ 3 := ⟨_, rfl⟩
  rw [← hη] at h2 hε
  rw [← hs] at hε ⊢
  have hζη : ζ * η = 1 := by rw [hη]; linear_combination (-1 : A) * hζ
  have hss : s * s = 2 := by rw [hs]; linear_combination (ζ ^ 2 - 2) * hζ
  have hsum : ζ + η = s := by rw [hs, hη]; ring
  have hprod : (ζ - 1) * (η - 1) = 2 - s := by
    have : (ζ - 1) * (η - 1) = ζ * η - (ζ + η) + 1 := by ring
    rw [this, hζη, hsum]; ring
  have E1 : (2 - s) ^ p = 2 - ε * s := by
    calc (2 - s) ^ p = ((ζ - 1) * (η - 1)) ^ p := by rw [hprod]
      _ = (ζ - 1) ^ p * (η - 1) ^ p := mul_pow _ _ _
      _ = (ζ ^ p - 1) * (η ^ p - 1) := by rw [h1, h2]
      _ = (ζ * η) ^ p - (ζ ^ p + η ^ p) + 1 := by rw [mul_pow]; ring
      _ = 2 - ε * s := by rw [hζη, one_pow, hε]; ring
  have hs2 : s ^ 2 = 2 := by rw [sq]; exact hss
  have hsp : s ^ p = s * 2 ^ m := by
    rw [hpm, pow_succ, pow_mul, hs2]; ring
  have h2s : 2 - s = s * (s - 1) := by linear_combination (-1 : A) * hss
  have E3 : s * (2 ^ m * (s - 1) ^ p) = s * (s - ε) := by
    calc s * (2 ^ m * (s - 1) ^ p) = s ^ p * (s - 1) ^ p := by rw [hsp]; ring
      _ = (2 - s) ^ p := by rw [h2s, mul_pow]
      _ = 2 - ε * s := E1
      _ = s * (s - ε) := by linear_combination (-1 : A) * hss
  have E4 : 2 * (2 ^ m * (s - 1) ^ p) = 2 * (s - ε) := by
    calc 2 * (2 ^ m * (s - 1) ^ p) = s * (s * (2 ^ m * (s - 1) ^ p)) := by
          rw [← mul_assoc s s, hss]
      _ = s * (s * (s - ε)) := by rw [E3]
      _ = 2 * (s - ε) := by rw [← mul_assoc s s, hss]
  exact hu.mul_left_cancel E4

/-- Case `ε = 1`: `(1 + s)^(2m) = 2^m`. -/
private theorem unit_pow_one {A : Type*} [CommRing A] (p m : ℕ) (hpm : p = 2 * m + 1) (s : A)
    (hss : s * s = 2) (E : 2 ^ m * (s - 1) ^ p = s - 1) : (1 + s) ^ (2 * m) = 2 ^ m := by
  have huv : (s - 1) * (1 + s) = 1 := by linear_combination hss
  symm
  calc 2 ^ m = 2 ^ m * ((s - 1) * (1 + s)) ^ p := by rw [huv, one_pow, mul_one]
    _ = (2 ^ m * (s - 1) ^ p) * (1 + s) ^ p := by rw [mul_pow]; ring
    _ = (s - 1) * (1 + s) ^ p := by rw [E]
    _ = (s - 1) * (1 + s) * (1 + s) ^ (2 * m) := by rw [hpm]; ring
    _ = (1 + s) ^ (2 * m) := by rw [huv, one_mul]

/-- Case `ε = -1`: `(1 + s)^(2m + 2) = 2^m`. -/
private theorem unit_pow_neg {A : Type*} [CommRing A] (p m : ℕ) (hpm : p = 2 * m + 1) (s : A)
    (hss : s * s = 2) (E : 2 ^ m * (s - 1) ^ p = s - -1) : (1 + s) ^ (2 * m + 2) = 2 ^ m := by
  have huv : (s - 1) * (1 + s) = 1 := by linear_combination hss
  symm
  calc 2 ^ m = 2 ^ m * ((s - 1) * (1 + s)) ^ p := by rw [huv, one_pow, mul_one]
    _ = (2 ^ m * (s - 1) ^ p) * (1 + s) ^ p := by rw [mul_pow]; ring
    _ = (s - -1) * (1 + s) ^ p := by rw [E]
    _ = (1 + s) ^ (2 * m + 2) := by rw [hpm]; ring

/-- The ring map `ℤ√2 → A` sending `√2` to a square root `s` of 2. -/
private theorem lift_pow {A : Type*} [CommRing A] (s : A) (hs : s * s = 2) (N : ℕ) :
    (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).re : A) + (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).im : A) * s
      = (1 + s) ^ N := by
  have hs' : s * s = ((2 : ℤ) : A) := by simpa using hs
  have h2 : ∀ w : Zsqrtd 2, (Zsqrtd.lift ⟨s, hs'⟩ : Zsqrtd 2 →+* A) w
      = (w.re : A) + (w.im : A) * s := fun w => by
    first | rfl | simp
  have h1 : (Zsqrtd.lift ⟨s, hs'⟩ : Zsqrtd 2 →+* A) (1 + Zsqrtd.sqrtd) = 1 + s := by
    rw [h2]; simp
  rw [← h2 ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N), map_pow, h1]

/-- Coordinates in `S[X] / (X^4 + 1)` with respect to `1` and `ζ - ζ^3` are independent. -/
private theorem coord_zero {S : Type*} [CommRing S] [Nontrivial S] (a b : S)
    (h : algebraMap S (AdjoinRoot (X ^ 4 + 1 : S[X])) a +
      algebraMap S (AdjoinRoot (X ^ 4 + 1 : S[X])) b *
        (AdjoinRoot.root (X ^ 4 + 1 : S[X]) - AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 3) = 0) :
    b = 0 := by
  have h1 : AdjoinRoot.mk (X ^ 4 + 1 : S[X]) (C a + C b * (X - X ^ 3)) = 0 := by
    rw [map_add, map_mul, map_sub, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    first | exact h | (rw [AdjoinRoot.algebraMap_eq] at h; exact h) | simpa using h
  have h2 := AdjoinRoot.mk_eq_zero.mp h1
  have hm : (X ^ 4 + 1 : S[X]).Monic := by
    first
      | simpa using Polynomial.monic_X_pow_add_C (1 : S) (n := 4) (by norm_num)
      | monicity!
  have h4 : (X ^ 4 + 1 : S[X]).natDegree = 4 := by
    first
      | simpa using Polynomial.natDegree_X_pow_add_C (n := 4) (r := (1 : S))
      | compute_degree!
  have hdeg : (C a + C b * (X - X ^ 3) : S[X]).natDegree ≤ 3 := by
    first
      | compute_degree
      | exact natDegree_add_le_of_degree_le ((natDegree_C a).le.trans (by norm_num))
          ((natDegree_C_mul_le b _).trans ((natDegree_sub_le_of_le natDegree_X_le
            (natDegree_X_pow_le 3)).trans (by simp)))
  have hg : (C a + C b * (X - X ^ 3) : S[X]) = 0 := by
    by_contra h0
    exact hm.not_dvd_of_natDegree_lt h0 (by omega) h2
  have hc := congrArg (fun r : S[X] => r.coeff 1) hg
  simpa [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C] using hc

/-- If `(1 + s)^N = 2^m` in `S[X] / (X^4 + 1)`, then the `√2`-coordinate of `(1 + √2)^N` is zero
in `S`. -/
private theorem im_cast_zero {S : Type*} [CommRing S] [Nontrivial S] (N m : ℕ)
    (h : (1 + (AdjoinRoot.root (X ^ 4 + 1 : S[X]) - AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 3)) ^ N
      = 2 ^ m) :
    (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).im : S) = 0 := by
  have hζ : AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 4 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ 4 + 1 : S[X])
    simpa using this
  have hss : (AdjoinRoot.root (X ^ 4 + 1 : S[X]) - AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 3) *
      (AdjoinRoot.root (X ^ 4 + 1 : S[X]) - AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 3) = 2 := by
    linear_combination (AdjoinRoot.root (X ^ 4 + 1 : S[X]) ^ 2 - 2) * hζ
  have hl := lift_pow _ hss N
  rw [h] at hl
  apply coord_zero (S := S) ((((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).re : S) - 2 ^ m)
  have e1 : algebraMap S (AdjoinRoot (X ^ 4 + 1 : S[X]))
      ((((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).re : S) - 2 ^ m) =
      (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).re : AdjoinRoot (X ^ 4 + 1 : S[X])) - 2 ^ m := by
    first
      | (simp only [map_sub, map_pow, map_intCast, map_ofNat]; done)
      | (simp [-AdjoinRoot.algebraMap_eq]; done)
      | (simp; rw [map_ofNat])
  have e2 : algebraMap S (AdjoinRoot (X ^ 4 + 1 : S[X]))
      ((((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).im : S)) =
      (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ N).im : AdjoinRoot (X ^ 4 + 1 : S[X])) := by
    simp
  rw [e1, e2]
  linear_combination hl

/-- The ring-theoretic content: from the test at period 8 (as a divisibility by `X^4 + 1`), the
`√2`-coordinate of `(1 + √2)^(p - ε)` vanishes in `S`. -/
private theorem pell_exact {S : Type*} [CommRing S] [Nontrivial S] (p m : ℕ) (hpm : p = 2 * m + 1)
    (hu : IsUnit (2 : S)) (q : S[X])
    (hq : (X - 1 : S[X]) ^ p - (X ^ p - 1) = (X ^ 4 + 1) * q) :
    ((p % 8 = 1 ∨ p % 8 = 7) → (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (2 * m)).im : S) = 0) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → (((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (2 * m + 2)).im : S) = 0) := by
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = AdjoinRoot.root (X ^ 4 + 1 : S[X]) := ⟨_, rfl⟩
  have hζ : ζ ^ 4 + 1 = 0 := by
    rw [hζdef]
    have := AdjoinRoot.eval₂_root (X ^ 4 + 1 : S[X])
    simpa using this
  have hη : (-ζ ^ 3) ^ 4 + 1 = 0 := by linear_combination (ζ ^ 8 - ζ ^ 4 + 1) * hζ
  have hss : (ζ - ζ ^ 3) * (ζ - ζ ^ 3) = 2 := by linear_combination (ζ ^ 2 - 2) * hζ
  have hu' : IsUnit (2 : AdjoinRoot (X ^ 4 + 1 : S[X])) := by
    have := hu.map (algebraMap S (AdjoinRoot (X ^ 4 + 1 : S[X])))
    first | simpa using this | (rwa [map_ofNat] at this)
  have h1 := root_pow_sub_one (A := AdjoinRoot (X ^ 4 + 1 : S[X])) p q hq ζ hζ
  have h2 := root_pow_sub_one (A := AdjoinRoot (X ^ 4 + 1 : S[X])) p q hq (-ζ ^ 3) hη
  obtain ⟨hs1, hs2⟩ := sum_pow p ζ hζ
  constructor
  · intro h8
    have E := core_eps p m hpm hu' ζ 1 hζ h1 h2 (hs1 h8)
    have hv := unit_pow_one p m hpm (ζ - ζ ^ 3) hss E
    rw [hζdef] at hv
    exact im_cast_zero _ _ hv
  · intro h8
    have E := core_eps p m hpm hu' ζ (-1) hζ h1 h2 (hs2 h8)
    have hv := unit_pow_neg p m hpm (ζ - ζ ^ 3) hss E
    rw [hζdef] at hv
    exact im_cast_zero _ _ hv

private theorem dvd_of_im (p : ℕ) (z : ℤ) (h : (z : ZMod (p ^ 2)) = 0) : (p : ℤ) ^ 2 ∣ z := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ 2)).mp h
  first | exact_mod_cast this | simpa using this

/-- No base-2 Wieferich prime `p ≡ ±1 (mod 8)` is a Pell–Wieferich prime:
`p^2` does not divide the `√2`-coordinate of `(1 + √2)^(p - 1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ¬ (p : ℤ) ^ 2 ∣ ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p - 1)).im

/-- No base-2 Wieferich prime `p ≡ ±3 (mod 8)` is a Pell–Wieferich prime:
`p^2` does not divide the `√2`-coordinate of `(1 + √2)^(p + 1)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ¬ (p : ℤ) ^ 2 ∣ ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p + 1)).im

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 p k hp hk hpc hW hpass
  by_contra hk3
  have hk3' : 3 ≤ k := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hpc (by decide)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  haveI : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.one_lt⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hpass
  have hdiv : (X ^ 4 + 1 : (ZMod (p ^ 2))[X]) ∣ X ^ (2 ^ k) - 1 := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have h2k : 2 ^ k = 8 * 2 ^ j := by rw [hj]; ring
    have h8 : (X ^ 4 + 1 : (ZMod (p ^ 2))[X]) ∣ X ^ 8 - 1 := ⟨X ^ 4 - 1, by ring⟩
    rw [h2k, pow_mul]
    exact h8.trans (sub_one_dvd_pow_sub_one (X ^ 8 : (ZMod (p ^ 2))[X]) (2 ^ j))
  obtain ⟨q, hq⟩ := hdiv.trans hpass
  have hu : IsUnit (2 : ZMod (p ^ 2)) := by
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (Nat.Coprime.pow_right 2 hpc.symm)
    first | exact_mod_cast this | simpa using this
  obtain ⟨hA, hB⟩ := pell_exact p m hm hu q hq
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have e1 : p - 1 = 2 * m := by omega
  have e2 : p + 1 = 2 * m + 2 := by omega
  rcases hp8 with h | h | h | h
  · exact h1 p hp (Or.inl h) hW (by rw [e1]; exact dvd_of_im p _ (hA (Or.inl h)))
  · exact h2 p hp (Or.inl h) hW (by rw [e2]; exact dvd_of_im p _ (hB (Or.inl h)))
  · exact h2 p hp (Or.inr h) hW (by rw [e2]; exact dvd_of_im p _ (hB (Or.inr h)))
  · exact h1 p hp (Or.inr h) hW (by rw [e1]; exact dvd_of_im p _ (hA (Or.inr h)))

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1
