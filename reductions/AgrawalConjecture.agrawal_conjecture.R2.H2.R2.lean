import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2

/-!
# The prime-square step only concerns Wieferich primes

Step `AgrawalConjecture.agrawal_conjecture.R2.H2` asks that `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(q^k) - 1)`
holds only for `2^k ∣ 8` and `3`. This reduction shows that the test at period `q^k` forces
`q^(p-1) ≡ 1 (mod p^2)`: `p` is a Wieferich prime to base `q`.

Proof idea (a norm argument). Let `ζ` be the class of `X` in `(ZMod (p^2))[X] / Φ_{q^k}` and
`U` the residues modulo `q^k` prime to `q`. Substituting `X ↦ X^j` in the test gives
`(ζ^j - 1)^p = ζ^(jp) - 1` for every `j`, and `j ↦ jp` permutes `U`, so `P = ∏_{j ∈ U} (ζ^j - 1)`
satisfies `P^p = P`. Over the integers `∏_{j ∈ U} (X^j - 1) ≡ ± Φ_{q^k}(1) = ± q` modulo `Φ_{q^k}`,
hence `(±q)^p = ±q` in `ZMod (p^2)` and `q^(p-1) ≡ 1 (mod p^2)`.

* `H1`: odd periods `q^k`, at base-`q` Wieferich primes `p`.
* `H2`: periods `2^k`, at base-2 Wieferich primes `p` (1093 and 3511 are the known ones).

The filter is not the test itself: 1093 and 3511 (base 2) pass the test at periods 2 and 4 but
not at 8, and 11 (base 3) passes at period 3 but not at 9.
-/

open Polynomial

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2

/-- Product over the units modulo `q^k` of `1 - μ^j` for a primitive root `μ`. -/
private theorem unit_prod_eq (q k : ℕ) [Fact q.Prime] (hk : 0 < k) {μ : ℂ}
    (hμ : IsPrimitiveRoot μ (q ^ k)) :
    ∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j), (1 - μ ^ j) = (q : ℂ) := by
  have hq : q.Prime := Fact.out
  have hpos : 0 < q ^ k := pow_pos hq.pos k
  haveI : NeZero (q ^ k) := ⟨hpos.ne'⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hroot : (q : ℂ) = ∏ ν ∈ primitiveRoots (q ^ (k' + 1)) ℂ, (1 - ν) := by
    have hc := cyclotomic_eq_prod_X_sub_primitiveRoots (K := ℂ) hμ
    have h := congrArg (Polynomial.eval (1 : ℂ)) hc
    simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one_cyclotomic_prime_pow]
      using h
  rw [hroot]
  refine Finset.prod_bij (fun j _ => μ ^ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [mem_primitiveRoots hpos]
    exact hμ.pow_of_coprime j hj.2.symm
  · intro a ha b hb h
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    exact hμ.pow_inj ha.1 hb.1 h
  · intro ν hν
    rw [mem_primitiveRoots hpos] at hν
    obtain ⟨i, hip, hic, rfl⟩ := (hμ.isPrimitiveRoot_iff).mp hν
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hip, hic.symm⟩
  · intro _ _; rfl

/-- Over the integers, `∏_{j ∈ U} (X^j - 1) ≡ (-1)^|U| q` modulo `Φ_{q^k}`. -/
private theorem cyclotomic_dvd_unit_prod (q k : ℕ) [Fact q.Prime] (hk : 0 < k) :
    cyclotomic (q ^ k) ℤ ∣
      (∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j), (X ^ j - 1 : ℤ[X])) -
        C (((-1 : ℤ) ^ ((Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j)).card) *
          (q : ℤ)) := by
  have hq : q.Prime := Fact.out
  have hpos : 0 < q ^ k := pow_pos hq.pos k
  haveI : NeZero (q ^ k) := ⟨hpos.ne'⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((q ^ k : ℕ) : ℂ)) with hωdef
  have hω : IsPrimitiveRoot ω (q ^ k) := Complex.isPrimitiveRoot_exp (q ^ k) hpos.ne'
  rw [cyclotomic_eq_minpoly hω hpos]
  refine minpoly.isIntegrallyClosed_dvd (hω.isIntegral hpos) ?_
  have key : ∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j), (ω ^ j - 1) =
      (-1 : ℂ) ^ ((Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j)).card * (q : ℂ) := by
    have h1 : ∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j), (ω ^ j - 1) =
        ∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j),
          ((-1 : ℂ) * (1 - ω ^ j)) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, unit_prod_eq q k hk hω]
  have hev : aeval ω ((∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j),
      (X ^ j - 1 : ℤ[X])) -
        C (((-1 : ℤ) ^ ((Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j)).card) *
          (q : ℤ))) =
      (∏ j ∈ (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j), (ω ^ j - 1)) -
        (-1 : ℂ) ^ ((Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j)).card *
          (q : ℂ) := by
    simp
  rw [hev, key, sub_self]

/-- Substituting `X ↦ z^j` in the test congruence. -/
private theorem subst_pow {R A : Type*} [CommRing R] [CommRing A] (r p : ℕ) (ι : R →+* A) (z : A)
    (hz : z ^ r = 1)
    (h : Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ r - 1} : Set _)) ((X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ r - 1} : Set _)) (X ^ p - 1)) (j : ℕ) :
    (z ^ j - 1) ^ p = z ^ (j * p) - 1 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨g, hg⟩ := h
  have hzj : (z ^ j) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have e : Polynomial.eval₂ ι (z ^ j) ((X - 1) ^ p - (X ^ p - 1)) =
      Polynomial.eval₂ ι (z ^ j) ((X ^ r - 1) * g) := by rw [hg]
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hzj, sub_self, zero_mul] at e
  rw [pow_mul]
  exact sub_eq_zero.mp e

/-- If `ζ^r = 1` and `p` is prime to `r`, the product over the units modulo `r` of `ζ^j - 1`
is fixed by the `p`-th power map, provided each factor satisfies the Frobenius-like identity. -/
private theorem prod_perm {A : Type*} [CommRing A] (r p : ℕ) (hr : 0 < r) (hpr : p.Coprime r)
    (z : A) (hz : z ^ r = 1) (h : ∀ j, (z ^ j - 1) ^ p = z ^ (j * p) - 1) :
    (∏ j ∈ (Finset.range r).filter (fun j => r.Coprime j), (z ^ j - 1)) ^ p =
      ∏ j ∈ (Finset.range r).filter (fun j => r.Coprime j), (z ^ j - 1) := by
  rw [← Finset.prod_pow]
  have h2 : ∀ j ∈ (Finset.range r).filter (fun j => r.Coprime j),
      (z ^ j - 1) ^ p = z ^ ((j * p) % r) - 1 := by
    intro j _
    rw [h, pow_eq_pow_mod (j * p) hz]
  rw [Finset.prod_congr rfl h2]
  haveI : NeZero r := ⟨hr.ne'⟩
  let b := ((p : ZMod r)⁻¹).val
  have hb : b * p ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [b] using ZMod.val_inv_mul hpr)
  have hbp : b.Coprime r := by
    have hg := hb.gcd_eq
    have hbp' : (b * p).Coprime r := by
      unfold Nat.Coprime
      rw [hg]
      simp
    exact Nat.Coprime.of_dvd_left (dvd_mul_right b p) hbp'
  have hmem : ∀ t : ℕ, t.Coprime r → ∀ j ∈ (Finset.range r).filter (fun j => r.Coprime j),
      j * t % r ∈ (Finset.range r).filter (fun j => r.Coprime j) := by
    intro t ht j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨Nat.mod_lt _ hr, ?_⟩
    have hrm : r.Coprime (j * t) := Nat.Coprime.mul_right hj.2 ht.symm
    unfold Nat.Coprime at hrm ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hrm
  have inv : ∀ s t : ℕ, s * t ≡ 1 [MOD r] → ∀ j < r, j * s % r * t % r = j := by
    intro s t hst j hj
    rw [Nat.mod_mul_mod, mul_assoc]
    have := hst.mul_left j
    unfold Nat.ModEq at this
    rw [this, mul_one, Nat.mod_eq_of_lt hj]
  refine Finset.prod_nbij' (fun j => j * p % r) (fun j => j * b % r) (hmem p hpr) (hmem b hbp)
    ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact inv p b (by rw [mul_comm]; exact hb) j hj.1
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact inv b p hb j hj.1
  · intro j _
    rfl

/-- A constant divisible by a cyclotomic polynomial is zero. -/
private theorem const_of_cyclo_dvd {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) (hr : 0 < r)
    (a : R) (h : cyclotomic r R ∣ C a) : a = 0 := by
  by_contra ha
  obtain ⟨g, hg⟩ := h
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact ha (by simpa using hg)
  have hle := congrArg Polynomial.natDegree hg
  rw [(cyclotomic.monic r R).natDegree_mul' hg0, natDegree_cyclotomic, natDegree_C] at hle
  have := Nat.totient_pos.2 hr
  omega

/-- The core: passing the prime-square test at period `q^k` forces `q^(p-1) ≡ 1 (mod p^2)`. -/
private theorem wieferich_core (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hk : 0 < k)
    (hpq : p.Coprime q)
    (h : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} :
          Set _)) ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} :
          Set _)) (Polynomial.X ^ p - 1)) :
    q ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.one_lt⟩
  have hrpos : 0 < q ^ k := pow_pos hq.pos k
  have hpr : p.Coprime (q ^ k) := Nat.Coprime.pow_right k hpq
  let I : Ideal (ZMod (p ^ 2))[X] := Ideal.span {cyclotomic (q ^ k) (ZMod (p ^ 2))}
  let ι : ZMod (p ^ 2) →+* (ZMod (p ^ 2))[X] ⧸ I := (Ideal.Quotient.mk I).comp C
  let ζ : (ZMod (p ^ 2))[X] ⧸ I := Ideal.Quotient.mk I X
  have hζ : ζ ^ (q ^ k) = 1 := by
    have hmem : (X : (ZMod (p ^ 2))[X]) ^ (q ^ k) - 1 ∈ I :=
      Ideal.mem_span_singleton.mpr (cyclotomic.dvd_X_pow_sub_one _ _)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
    exact h0
  have hsub := subst_pow (q ^ k) p ι ζ hζ h
  have hP := prod_perm (q ^ k) p hrpos hpr ζ hζ hsub
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
      U = (Finset.range (q ^ k)).filter (fun j => (q ^ k).Coprime j) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ 2), c = (-1) ^ U.card * (q : ZMod (p ^ 2)) := ⟨_, rfl⟩
  rw [← hU] at hP
  have hPc : ∏ j ∈ U, (ζ ^ j - 1) = ι c := by
    have hd := Polynomial.map_dvd (Int.castRingHom (ZMod (p ^ 2)))
      (cyclotomic_dvd_unit_prod q k hk)
    rw [map_cyclotomic] at hd
    obtain ⟨g, hg⟩ := hd
    rw [← hU] at hg
    have h0 : Ideal.Quotient.mk I (Polynomial.map (Int.castRingHom (ZMod (p ^ 2)))
        ((∏ j ∈ U, (X ^ j - 1 : ℤ[X])) - C ((-1 : ℤ) ^ U.card * (q : ℤ)))) = 0 := by
      rw [hg, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
        zero_mul]
    have hcast : (Int.castRingHom (ZMod (p ^ 2))) ((-1 : ℤ) ^ U.card * (q : ℤ)) = c := by
      rw [hc]; simp
    simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_C, hcast, map_sub, map_prod, map_pow, map_one,
      sub_eq_zero] at h0
    exact h0
  rw [hPc, ← map_pow] at hP
  have hcc : c ^ p = c := by
    have h1 : ι (c ^ p - c) = 0 := by rw [map_sub, hP, sub_self]
    have h2 : Ideal.Quotient.mk I (C (c ^ p - c)) = 0 := h1
    have h3 : cyclotomic (q ^ k) (ZMod (p ^ 2)) ∣ C (c ^ p - c) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
    exact sub_eq_zero.mp (const_of_cyclo_dvd _ hrpos _ h3)
  have hqu : IsUnit (q : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime q (p ^ 2)).mpr (Nat.Coprime.pow_right 2 hpq.symm)
  have hcu : IsUnit c := by
    rw [hc]
    exact ((isUnit_one.neg).pow _).mul hqu
  have hp1 : c ^ (p - 1) = 1 := by
    have : c ^ (p - 1) * c = 1 * c := by
      rw [← pow_succ, one_mul, Nat.sub_add_cancel hp.pos]
      exact hcc
    exact hcu.mul_right_cancel this
  have hev : Even (U.card * (p - 1)) := by
    rcases hp.eq_two_or_odd' with hp2 | hodd
    · have hq2 : q ≠ 2 := by
        rintro rfl
        rw [hp2] at hpq
        exact absurd hpq (by decide)
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hr3 : 2 < q ^ k := lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' q)
      have hcard : U.card = Nat.totient (q ^ k) := by
        rw [hU]; exact (Nat.totient_eq_card_coprime _).symm
      rw [hcard]
      exact (Nat.totient_even hr3).mul_right _
    · exact (Nat.Odd.sub_odd hodd odd_one).mul_left _
  have hqp : (q : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have h5 := hp1
    rw [hc, mul_pow, ← pow_mul, hev.neg_one_pow, one_mul] at h5
    exact h5
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa using hqp

/-- At an odd prime-power period `q^k`, a base-`q` Wieferich prime passes the prime-square test
only for `q^k = 3`. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q → q ≠ 2 →
    q ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    q = 3 ∧ k = 1

/-- At a period `2^k`, a base-2 Wieferich prime passes the prime-square test only for `k ≤ 3`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k → p.Coprime 2 →
    2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    k ≤ 3

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2.H2 := by
  intro h1 h2 p q k hp hq hk hpq hpass
  have hpass' : Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) := by
    simp only [map_pow, map_sub, map_one]
    exact hpass
  have hW := wieferich_core p q k hp hq hk hpq hpass'
  by_cases hq2 : q = 2
  · subst hq2
    exact Or.inl ⟨rfl, h2 p k hp hk hpq hW hpass'⟩
  · exact Or.inr (h1 p q k hp hq hk hpq hq2 hW hpass')

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2
