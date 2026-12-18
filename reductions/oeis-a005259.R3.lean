import OMAStatements.S_oeis_a005259

-- Credit: @teamwong111
/-!
For N = p^r, the Apéry polynomial at m*N reduces to the polynomial at m
evaluated at X^N modulo p². At m = 2 the seed is 1 + 36X + 36X².
For p at least five and congruent to 3 or 5 modulo 8 its reduction is
irreducible. A factorization at 2*N would lift the two seed roots under
the Nth power map, preserving their product modulo p². The resulting
congruence contradicts the base-36 non-Wieferich hypothesis.

At an odd prime degree a derivative argument shows that every nontrivial
factorization would have a rational root. A congruence modulo p² excludes
that root for non-Wieferich primes, and two finite-field certificates
exclude roots at degrees 1093 and 3511.
-/

namespace OMA.R_oeis_a005259_R3

open Polynomial Finset OMA.S_oeis_a005259

lemma prime_dvd_sparse_choose {p : ℕ} (hp : p.Prime) (r a k : ℕ) (hk : ¬ p^r ∣ k) :
    p ∣ (a*p^r).choose k := by
  by_contra hc
  apply hk
  have hcop := (hp.coprime_iff_not_dvd.mpr hc).pow_left r
  apply hcop.dvd_of_dvd_mul_left
  have hn : a*p^r ≠ 0 := by
    intro h
    simp [h, Nat.choose_eq_zero_of_lt (show 0 < k by by_contra! H; simp_all)] at hc
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; exact hk (dvd_zero _))
  rw [ht, ← Nat.add_one_mul_choose_eq]
  have hd : p^r ∣ t.succ := by rw [← ht]; exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_left hd _

/-- Vandermonde at a multiple of a prime power has just two terms modulo the square
of the prime, since each interior term contains two binomial multiples of the prime. -/
lemma choose_scaled {p : ℕ} (hp : p.Prime) (r a b : ℕ) :
    (((a*p^r).choose (b*p^r) : ℕ) : ZMod (p^2)) = a.choose b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have hbp : 0 < (b+1)*p^r := Nat.mul_pos (by omega) (pow_pos hp.pos _)
      simp [Nat.choose_eq_zero_of_lt hbp]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      let P := p^r
      have hP : 0 < P := pow_pos hp.pos _
      change (((((a+1)*P).choose ((b+1)*P)) : ℕ) : ZMod (p^2)) = (a+1).choose (b+1)
      rw [Nat.succ_mul a, add_comm (a*P) P, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      have hle : P ≤ (b+1)*P := by rw [Nat.succ_mul]; omega
      have he : (b+1)*P-P=b*P := by rw [Nat.succ_mul]; omega
      calc
        _ = ∑ k ∈ range ((b+1)*P+1),
            ((if k=0 then ((a*P).choose ((b+1)*P) : ZMod (p^2)) else 0) +
            (if k=P then ((a*P).choose (b*P) : ZMod (p^2)) else 0)) := by
          apply sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          by_cases h0 : k = 0
          · subst k; simp [Ne.symm (Nat.ne_of_gt hP)]
          by_cases heq : k = P
          · subst k; simp [hP.ne', he]
          simp only [if_neg h0, if_neg heq, add_zero]
          by_cases hkP : k < P
          · have h1 : p ∣ P.choose k := hp.dvd_choose_pow h0 heq
            have h2 : ¬ P ∣ (b+1)*P-k := by
              intro h
              have h3 : P ∣ k := by
                simpa [Nat.sub_sub_self (by omega : k ≤ (b+1)*P)] using
                  Nat.dvd_sub (dvd_mul_left P (b+1)) h
              exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hkP) h3
            apply (ZMod.natCast_eq_zero_iff ..).mpr
            simpa [pow_two] using mul_dvd_mul h1 (prime_dvd_sparse_choose hp r a _ h2)
          · simp [Nat.choose_eq_zero_of_lt (by omega : P < k)]
        _ = _ := by
          rw [sum_add_distrib]
          have hlt : p^r < 1 + (b+1)*p^r := by change P < 1 + (b+1)*P; omega
          simp [P, ih, Nat.choose_succ_succ, add_comm, hlt]

lemma scaled_coeff {p : ℕ} (hp : p.Prime) (r a b : ℕ) :
    ((((a * p^r).choose (b * p^r))^2 * ((a*p^r+b*p^r).choose (b*p^r))^2 : ℕ) :
      ZMod (p^2)) = (a.choose b : ZMod (p^2))^2 * ((a+b).choose b : ZMod (p^2))^2 := by
  simp only [Nat.cast_mul, Nat.cast_pow, ← add_mul, choose_scaled hp]

theorem poly_scaled {p : ℕ} (hp : p.Prime) (r a : ℕ) :
    (∑ k ∈ range (a*p^r+1), C (((a*p^r).choose k ^ 2 * (a*p^r+k).choose k ^ 2 : ℕ) : ZMod (p^2)) * X^k) =
      expand (ZMod (p^2)) (p^r)
        (∑ k ∈ range (a+1), C ((a.choose k ^ 2 * (a+k).choose k ^ 2 : ℕ) : ZMod (p^2)) * X^k) := by
  let A (n : ℕ) := ∑ k ∈ range (n+1), C ((n.choose k^2 * (n+k).choose k^2 : ℕ) : ZMod (p^2)) * X^k
  have hc (n k : ℕ) : (A n).coeff k = ((n.choose k^2 * (n+k).choose k^2 : ℕ) : ZMod (p^2)) := by
    simp only [A, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  change A (a*p^r) = expand (ZMod (p^2)) (p^r) (A a)
  ext k
  by_cases hk : p^r ∣ k
  · obtain ⟨t,rfl⟩ := hk
    rw [mul_comm (p^r) t, coeff_expand_mul (pow_pos hp.pos _), hc, hc]
    simpa using scaled_coeff hp r a t
  · rw [coeff_expand (pow_pos hp.pos _), if_neg hk, hc]
    exact (ZMod.natCast_eq_zero_iff ..).mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (prime_dvd_sparse_choose hp r a k hk) 2) _)

theorem two_sparse {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (∑ k ∈ range (2*p^r+1),
      C ((((2*p^r).choose k ^ 2 * (2*p^r+k).choose k ^ 2 : ℕ)) : ZMod (p^2)) * X^k) =
      1 + C 36 * X^(p^r) + C 36 * X^(2*p^r) := by
  rw [poly_scaled hp r 2]
  norm_num [Finset.sum_range_succ, Nat.choose, expand_X, ← pow_mul, Nat.mul_comm]
  simp only [map_ofNat]

private theorem unit_frobenius_difference {B : Type*} [CommRing B] {p : ℕ}
    (hp : p.Prime) (hp2 : (p : B)^2 = 0) (u v : B) (hu : IsUnit (u-v)) (r : ℕ) :
    IsUnit (u^(p^r)-v^(p^r)) := by
  let I : Ideal B := Ideal.span {(p : B)}
  let π := Ideal.Quotient.mk I
  have e : π (u^(p^r) - v^(p^r) - (u-v)^(p^r)) = 0 := by
    rcases subsingleton_or_nontrivial (B ⧸ I) with hs | hs
    · exact Subsingleton.elim _ _
    · have hp0 : (p : B ⧸ I) = 0 := by
        change π (p : B) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      let : Fact p.Prime := ⟨hp⟩
      let : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
      simp [map_sub, map_pow, sub_pow_char_pow]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hn : IsNilpotent (u^(p^r) - v^(p^r) - (u-v)^(p^r)) := by
    refine ⟨2, ?_⟩
    rw [ha, mul_pow, hp2, zero_mul]
  simpa using hn.isUnit_add_right_of_commute (hu.pow (p^r)) (Commute.all _ _)

private theorem quadratic_power_obstruction {p : ℕ} (hp : p.Prime) (r : ℕ) (t : ℤ)
    (hdisc : IsUnit (1-4*(t : ZMod (p^2))))
    (hnorm : (t : ZMod (p^2)) ^ (p^r) ≠ t) :
    ¬ ((X^2+X+C (t : ZMod (p^2))) ∣ (X^(2*p^r)+X^(p^r)+C (t : ZMod (p^2)))) := by
  let R := ZMod (p^2)
  let B := QuadraticAlgebra R (-(t : R)) (-1)
  let f := algebraMap R B
  let u : B := QuadraticAlgebra.omega
  let v := -1-u
  let c := f (t : R)
  have hroot : u^2+u+c=0 := by
    rw [pow_two u]
    have h := QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := R) (a := -(t:R)) (b := -1)
    change u*u = f (-(t:R)) + f (-1)*u at h
    rw [h]
    simp only [map_neg, map_one, c]
    ring
  have hroot' : v^2+v+c=0 := by dsimp [v]; linear_combination hroot
  have huv : u*v = c := by dsimp [v]; linear_combination -hroot
  have hd : IsUnit (u-v) := by
    have e : (u-v)^2 = f (1-4*(t : R)) := by
      simp only [map_sub, map_one, map_mul, map_ofNat]
      dsimp only [v,c,f] at *
      linear_combination 4*hroot
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (e ▸ hdisc.map f)
  have hchar : (p : B)^2 = 0 := by
    have e : (p : R)^2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self _
    rw [← map_natCast f p]
    simpa only [map_pow,map_zero] using congrArg f e
  let N := p^r
  have hunit := unit_frobenius_difference hp hchar u v hd r
  intro hdiv
  have H (x : B) (hx : x^2+x+c=0) : (x^N)^2 + x^N + c=0 := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x hdiv
    have h₀ : eval₂ f x (X^2+X+C (t : R)) = 0 := by
      simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] using hx
    simpa only [N, c, eval₂_add, eval₂_X, eval₂_pow, eval₂_C, mul_comm 2 (p^r), pow_mul] using h h₀
  have e₁ := H u hroot
  have e₂ := H v hroot'
  have eprod : (u^N-v^N)*(u^N+v^N+1)=0 := by linear_combination e₁-e₂
  have esum : u^N+v^N+1=0 := hunit.mul_right_inj.mp (by simpa using eprod)
  apply hnorm
  apply (QuadraticAlgebra.algebraMap_injective (a := -(t : R)) (b := -1))
  change f ((t:R)^N) = c
  rw [map_pow, show f (t:R)=c from rfl, ← huv, mul_pow, huv]
  linear_combination (u^N)*esum-e₁

-- The exponent congruence and cancellation argument below are adapted from
-- the opening number-theoretic lemmas in oeis-a005259.R2.
/-- Above the first power of a prime, the powers of Frobenius agree on a
rational integer prime to that prime, modulo its square. -/
private theorem twice_index_power_exponent {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p) (r : ℕ) :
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
private theorem twice_index_nonWieferich {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p)
    (hnw : ¬ b ^ (p-1) ≡ 1 [MOD p ^ 2]) (r : ℕ) :
    ¬ b ^ (p ^ (r+1)) ≡ b [MOD p ^ 2] := by
  intro h
  have h1 := (twice_index_power_exponent hp hb r).symm.trans h
  have he : p - 1 + 1 = p := Nat.sub_one_add_one hp.ne_zero
  have h2 : b ^ (p-1) * b ≡ 1 * b [MOD p ^ 2] := by
    simpa only [← pow_succ, he, one_mul] using h1
  exact hnw (Nat.ModEq.cancel_right_of_coprime (hb.pow_right 2).symm h2)

private theorem apery_quadratic_parameters {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hns : ¬ IsSquare (2 : ZMod p)) (hnw : ¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) (r : ℕ) :
    ∃ t : ℤ, (36 : ZMod (p^2)) * t = 1 ∧ Irreducible (X^2+X+C (t : ZMod p)) ∧
      IsUnit (1 - 4 * (t : ZMod (p^2))) ∧ (t : ZMod (p^2))^(p^(r+1)) ≠ t := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop2 : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hcop3 : (3:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have hcop : (36:ℕ).Coprime p := (hcop2.mul_left hcop3).pow_left 2
  let u := ZMod.unitOfCoprime 36 (hcop.pow_right 2)
  have hu : (u : ZMod (p^2)) = 36 := by simp [u]
  let t : ℤ := ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)).val
  have ht : (t : ZMod (p^2)) = ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) := by simp [t]
  have hi : (36 : ZMod (p^2)) * t = 1 := by rw [ht, ← hu, Units.mul_inv]
  let π : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self _ (by decide)) _
  have hπ36 : π 36 = 36 := map_natCast π 36
  have hi1 : (36 : ZMod p) * t = 1 := by simpa [hπ36] using congrArg π hi
  refine ⟨t, hi, ?_, ?_, ?_⟩
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X^2 + X + C (t : ZMod p) : (ZMod p)[X]).natDegree = 2 := by compute_degree!
      rw [Finset.mem_Icc, hd]
      decide
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
      have h8 : (6*x+3)^2 = 8 := by linear_combination 36*hx - hi1
      have h2 : (2 : ZMod p) ≠ 0 := by
        change ((2 : ℕ) : ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      apply hns
      refine ⟨(6*x+3)/2, ?_⟩
      rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ h2), h8]
      norm_num
  · have h32 : IsUnit (32 : ZMod (p^2)) := (ZMod.unitOfCoprime 32 ((hcop2.pow_left 5).pow_right 2)).isUnit
    have htu : IsUnit (t : ZMod (p^2)) := ht ▸ (u⁻¹).isUnit
    rw [show 1 - 4*(t : ZMod (p^2)) = 32*t by linear_combination -hi]
    exact h32.mul htu
  · intro he
    have huPow : u^(p^(r+1)) = u := by
      apply inv_injective
      rw [← inv_pow]
      apply Units.ext
      simpa [ht] using he
    have h36Pow : (36 : ZMod (p^2))^(p^(r+1)) = 36 := by
      simpa [hu] using congrArg (fun z : (ZMod (p^2))ˣ => (z : ZMod (p^2))) huPow
    apply twice_index_nonWieferich hp hcop hnw r
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using h36Pow

set_option maxHeartbeats 1200000 in
private theorem apery_twice_prime_aux {p : ℕ} (hp : p.Prime) (r : ℕ) (t : ℤ)
    (ht : (36 : ZMod (p^2)) * (t : ZMod (p^2)) = 1)
    (hirr : Irreducible (X^2+X+C (t : ZMod p)))
    (hnd : ¬ ((X^2+X+C (t : ZMod (p^2))) ∣
      (X^(2*p^r)+X^(p^r)+C (t : ZMod (p^2)))))
    (hSparse : (∑ k ∈ Finset.range (2*p^r+1),
       C (((((2*p^r).choose k)^2 * ((2*p^r+k).choose k)^2 : ℕ) : ZMod (p^2))) * X^k)
         = 1 + C 36 * X^(p^r) + C 36 * X^(2*p^r)) :
    Irreducible (∑ k ∈ Finset.range (2 * p^r + 1),
      C (((2*p^r).choose k : ℚ)^2 * ((2*p^r+k).choose k : ℚ)^2) * X^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let N := p ^ r
  let a (k : ℕ) := (2*N).choose k ^ 2 * (2*N+k).choose k ^ 2
  let f : ℤ[X] := ∑ k ∈ range (2*N+1), C (a k : ℤ) * X^k
  let q : ℤ[X] := X^2 + X + C t
  have hN : 0 < N := pow_pos hp.pos r
  have hcoeff (k : ℕ) : f.coeff k = if k ≤ 2*N then (a k : ℤ) else 0 := by
    simp [f, finsetSum_coeff, coeff_X_pow]
  have hconst : f.coeff 0 = 1 := by simp [hcoeff, a]
  have hn : (a (2*N) : ℤ) ≠ 0 := by
    simp only [a, Nat.choose_self, one_pow, one_mul, Nat.cast_ne_zero]
    exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'
  have hdeg : f.natDegree = 2*N := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hcoeff, not_le.mpr hk]
    · simpa [hcoeff] using hn
  have hsq : f.map (Int.castRingHom (ZMod (p^2))) =
      1 + C 36 * X^N + C 36 * X^(2*N) := by
    simpa [f, N, a, Polynomial.map_sum] using hSparse
  let π : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _
  have hπ36 : π 36 = 36 := map_natCast π 36
  have ht1 : (36 : ZMod p) * (t : ZMod p) = 1 := by
    simpa [hπ36] using congrArg π ht
  have h36 : (36 : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_mul] at ht1
    exact zero_ne_one ht1
  have hpmap : f.map (Int.castRingHom (ZMod p)) = 1 + C 36 * X^N + C 36 * X^(2*N) := by
    have h := congrArg (Polynomial.map π) hsq
    rw [Polynomial.map_map] at h
    have hπ : π.comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
    rw [hπ] at h
    simpa [hπ36] using h
  have hlead : (f.leadingCoeff : ZMod p) = 36 := by
    rw [← coeff_natDegree, hdeg]
    change (Int.castRingHom (ZMod p)) (f.coeff (2*N)) = 36
    rw [← coeff_map, hpmap]
    simp [coeff_one, coeff_C_mul, coeff_X_pow, show 2*N ≠ 0 by omega, show 2*N ≠ N by omega]
  have hqm : q.Monic := by dsimp [q]; monicity <;> decide
  have hq : Irreducible (q.map (algebraMap ℤ (ZMod p))) := by
    simpa [q] using hirr
  have hfprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hconst] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have hRat : f.map (Int.castRingHom ℚ) = ∑ k ∈ range (2*p^r+1),
      C (((2*p^r).choose k : ℚ)^2 * ((2*p^r+k).choose k : ℚ)^2) * X^k := by
    simp [f, a, N, Polynomial.map_sum]
  rw [← hRat]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfprim).mp
  apply generalizedEisenstein (K := ZMod p) (q := q) (p := N) hq hqm hfprim
    (hdeg ▸ by omega) (by change (f.leadingCoeff : ZMod p) ≠ 0; rwa [hlead])
  · change f.map (Int.castRingHom (ZMod p)) = C (f.leadingCoeff : ZMod p) * _
    rw [hpmap, hlead]
    rw [show q.map (algebraMap ℤ (ZMod p)) = X^2+X+C (t : ZMod p) by simp [q]]
    simp only [N, add_pow_char_pow, ← C_pow, ZMod.pow_card_pow, ← pow_mul, mul_add, ← C_mul, ht1, C_1]
    ring
  · intro bad
    have hb : (f %ₘ q).map (Int.castRingHom (ZMod (p^2))) = 0 := by
      ext k
      have hk := congrArg (fun g => Polynomial.coeff g k) bad
      rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hk
      change (f %ₘ q).coeff k ∈ RingHom.ker (Int.castRingHom (ZMod p)) ^ 2 at hk
      rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hk
      rw [coeff_map, coeff_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hk)
    rw [map_modByMonic _ hqm, modByMonic_eq_zero_iff_dvd (hqm.map _), hsq] at hb
    rw [show q.map (Int.castRingHom (ZMod (p^2))) = X^2+X+C (t : ZMod (p^2)) by simp [q]] at hb
    have hm := dvd_mul_of_dvd_right hb (C (t : ZMod (p^2)))
    apply hnd
    convert hm using 1
    rw [mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← C_mul, mul_comm (t : ZMod (p^2)),
      ht, C_1, one_mul, one_mul]
    ring

/-- Irreducibility for twice a positive power of a prime with the two stated congruence properties. -/
theorem apery_twice_prime_power (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) (hnw : ¬ 36^(p-1) ≡ 1 [MOD p^2]) :
    Irreducible (aperyPoly (2*p^(r+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨t, ht, hirr, hdisc, hnorm⟩ := apery_quadratic_parameters hp hp5 hns hnw r
  exact apery_twice_prime_aux hp (r+1) t ht hirr
    (quadratic_power_obstruction hp (r+1) t hdisc hnorm) (two_sparse hp (r+1))

private theorem derivative_eisenstein_of_no_root {p : ℕ} (hp : p.Prime)
    (f : ℤ[X]) (t : ℤ) (hdeg : 0 < f.natDegree) (hprim : f.IsPrimitive)
    (hlead : (f.leadingCoeff : ZMod p) ≠ 0)
    (hshape : f.map (Int.castRingHom (ZMod p)) =
      C (f.leadingCoeff : ZMod p) * (X-C (t : ZMod p))^f.natDegree)
    (hder : ¬ (p : ℤ)^2 ∣ f.derivative.eval t)
    (hno : ∀ x : ℚ, ¬ (f.map (Int.castRingHom ℚ)).IsRoot x) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let L : (ZMod p)[X] := X - C (t : ZMod p)
  have hLin : Irreducible L := irreducible_X_sub_C _
  have hdivs {g : ℤ[X]} (hgd : g ∣ f) (hunit : ¬ IsUnit g) :
      (p : ℤ) ∣ g.eval t ∧ (p : ℤ) ∣ g.derivative.eval t := by
    have hg2 : 2 ≤ g.natDegree := by
      by_contra! h
      by_cases h0 : g.natDegree = 0
      · obtain ⟨b, he⟩ := natDegree_eq_zero.mp h0
        rw [← he] at hgd hunit
        exact hunit (IsUnit.map _ ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) b hgd))
      · have hdeg1 : (g.map (Int.castRingHom ℚ)).degree = 1 := by
          rw [degree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
          rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos (by decide)]
          omega
        obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one hdeg1
        exact hno x (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans (Polynomial.map_dvd _ hgd)))
    have hgl : φ g.leadingCoeff ≠ 0 := by
      obtain ⟨k,hk⟩ := hgd
      rw [hk, leadingCoeff_mul, Int.cast_mul] at hlead
      exact (mul_ne_zero_iff.mp hlead).1
    have hpow : g.map φ ∣ L^f.natDegree := by
      have hC : IsUnit (C (f.leadingCoeff : ZMod p)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlead)
      apply hC.dvd_mul_left.mp
      rw [← hshape]
      exact Polynomial.map_dvd _ hgd
    obtain ⟨m, _, hm⟩ := (dvd_prime_pow hLin.prime _).mp hpow
    have hmg : (g.map φ).natDegree = m := by
      simpa only [natDegree_pow, show L.natDegree = 1 from natDegree_X_sub_C _, mul_one] using natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hm)
    have hgm : (g.map φ).natDegree = g.natDegree := natDegree_map_eq_iff.mpr (Or.inl hgl)
    have hm2 : 2 ≤ m := by omega
    have hL2 : L^2 ∣ g.map φ := (pow_dvd_pow L hm2).trans hm.symm.dvd
    have hD := pow_sub_one_dvd_derivative_of_pow_dvd hL2
    have hval (k : ℤ[X]) (hk : L ∣ k.map φ) : (p : ℤ) ∣ k.eval t := by
      have he := dvd_iff_isRoot.mp hk
      change (k.map φ).eval (φ t) = 0 at he
      rw [eval_map_apply] at he
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
    exact ⟨hval g ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hL2),
      hval _ (by simpa [derivative_map] using hD)⟩
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨not_isUnit_of_natDegree_pos _ hdeg, ?_⟩
  intro g h eq
  by_contra! hu
  obtain ⟨hg,hg'⟩ := hdivs (eq ▸ dvd_mul_right g h) hu.1
  obtain ⟨hh,hh'⟩ := hdivs (eq ▸ dvd_mul_left h g) hu.2
  apply hder
  rw [eq, derivative_mul, eval_add, eval_mul, eval_mul, pow_two]
  exact dvd_add (mul_dvd_mul hg' hh) (mul_dvd_mul hg hh')

private theorem apery_prime_of_no_root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hSparse : (∑ k ∈ Finset.range (p+1),
       C (((p.choose k)^2 * ((p+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k)
          = 1 + C 4 * X^p)
    (hno : ∀ x : ℚ, ¬ (∑ k ∈ Finset.range (p+1),
       C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k).IsRoot x) :
    Irreducible (∑ k ∈ Finset.range (p+1),
       C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a (k : ℕ) := p.choose k ^ 2 * (p+k).choose k ^ 2
  let f : ℤ[X] := ∑ k ∈ Finset.range (p+1), C (a k : ℤ) * X^k
  have hcoeff (k : ℕ) : f.coeff k = if k ≤ p then (a k : ℤ) else 0 := by
    simp [f, finsetSum_coeff, coeff_X_pow]
  have hconst : f.coeff 0 = 1 := by simp [hcoeff, a]
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hconst] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have hdeg : f.natDegree = p := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hcoeff, not_le.mpr hk]
    · simp only [hcoeff, le_refl, if_true, a, Nat.choose_self, one_pow, one_mul, Nat.cast_ne_zero]
      exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'
  have hsq : f.map (Int.castRingHom (ZMod (p^2))) = 1 + C 4 * X^p := by
    simpa [f, a, Polynomial.map_sum] using hSparse
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hπ4 : π 4 = 4 := map_natCast π 4
  have hpmap : f.map (Int.castRingHom (ZMod p)) = 1 + C 4 * X^p := by
    have h := congrArg (Polynomial.map π) hsq
    rw [Polynomial.map_map, show π.comp (Int.castRingHom (ZMod (p^2))) =
      Int.castRingHom (ZMod p) from Subsingleton.elim _ _] at h
    simpa [hπ4] using h
  have hlead : (f.leadingCoeff : ZMod p) = 4 := by
    rw [← coeff_natDegree, hdeg]
    change (Int.castRingHom (ZMod p)) (f.coeff p) = 4
    rw [← coeff_map, hpmap]
    simp [coeff_one, coeff_C_mul, coeff_X_pow, hp.ne_zero]
  have hcop : (4:ℕ).Coprime p := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2
  let u := ZMod.unitOfCoprime 4 (hcop.pow_right 2)
  have hu : (u : ZMod (p^2)) = 4 := by simp [u]
  let t : ℤ := ((-u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)).val
  have ht : (t : ZMod (p^2)) = ((-u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) := by simp [t]
  have htunit : IsUnit (t : ZMod (p^2)) := ht ▸ (-u⁻¹).isUnit
  have ht4 : (4: ZMod (p^2)) * t = -1 := by rw [ht, ← hu]; simp
  have ht4' : (4 : ZMod p) * t = -1 := by simpa [hπ4] using congrArg π ht4
  have hn4 : (4 : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at ht4'
  have hRat : f.map (Int.castRingHom ℚ) = ∑ k ∈ Finset.range (p+1),
      C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k := by
    simp [f, a, Polynomial.map_sum]
  rw [← hRat] at hno ⊢
  apply derivative_eisenstein_of_no_root hp f t (hdeg ▸ hp.pos) hprim (hlead ▸ hn4) _ _ hno
  · rw [hpmap, hlead, hdeg, sub_pow_char, ← C_pow, ZMod.pow_card, mul_sub, ← C_mul, ht4']
    simp; ring
  · intro hd
    have hz : ((f.derivative.eval t : ℤ) : ZMod (p^2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast hd)
    change (Int.castRingHom (ZMod (p^2))) (f.derivative.eval t) = 0 at hz
    rw [← eval_map_apply, ← derivative_map, hsq, derivative_add, derivative_one, zero_add,
      derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X] at hz
    have hfin : (p : ZMod (p^2)) = 0 := by
      apply (hu ▸ u.isUnit).mul_left_inj.mp
      apply (htunit.pow (p-1)).mul_right_inj.mp
      simpa [mul_assoc, mul_comm, mul_left_comm] using hz
    have hdvd := (ZMod.natCast_eq_zero_iff ..).mp hfin
    exact (Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le])) hdvd

private theorem one_sparse_apery {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range (p+1), C (((p.choose k)^2 * ((p+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k) =
      1 + C 4 * X^p := by
  have h := poly_scaled hp 1 1
  simp only [pow_one, one_mul] at h
  rw [h]
  norm_num [Finset.sum_range_succ, Nat.choose, expand_X]
  simp only [map_ofNat]

private theorem choose_lucas_pair {q : ℕ} (hq : q.Prime) (d e i j : ℕ) (he : e < q) (hj : j < q) :
      ((d*q+e).choose (i*q+j) : ZMod q) = e.choose j * d.choose i := by
    let : Fact q.Prime := ⟨hq⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := d*q+e) (k := i*q+j) (p := q)
    have A := (ZMod.natCast_eq_natCast_iff ..).mpr h
    simpa [Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt he, Nat.div_eq_of_lt hj,
      Nat.add_comm (_*q), Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hj] using A

private theorem field_digit_eval {q : ℕ} (hq : q.Prime) (a b : ℕ) (hb : 2*b < q)
    (x : ZMod q) :
    let T (n k : ℕ) := (n.choose k : ZMod q)^2 * ((n+k).choose k : ZMod q)^2 * x^k
    (∑ k ∈ range (a*q+b+1), T (a*q+b) k) =
      (∑ i ∈ range (a+1), T a i) * (∑ j ∈ range (b+1), T b j) := by
  let : Fact q.Prime := ⟨hq⟩
  intro T
  have ht (i j : ℕ) (hj : j < q) : T (a*q+b) (i*q+j) = T a i * T b j := by
    dsimp [T]
    rw [choose_lucas_pair hq _ _ _ _ (by omega) hj]
    by_cases h : j ≤ b
    · rw [show a*q+b+(i*q+j) = (a+i)*q+(b+j) by ring, choose_lucas_pair hq _ _ _ _ (by omega) hj]
      rw [pow_add, mul_comm i q, pow_mul, ZMod.pow_card]
      ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : b < j)]
  have blocks (z : ℕ) : (∑ k ∈ range (z*q), T (a*q+b) k) =
      ∑ i ∈ range z, ∑ j ∈ range q, T (a*q+b) (i*q+j) := by
    induction z with
    | zero => simp
    | succ z ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
  have trunc (d m : ℕ) (hle : d+1 ≤ m) :
      (∑ k ∈ range m, T d k) = ∑ k ∈ range (d+1), T d k := by
    symm
    apply sum_subset (range_mono hle)
    intro i _ hi
    have hdi : d < i := by simpa [Finset.mem_range] using hi
    simp [T, Nat.choose_eq_zero_of_lt hdi]
  rw [← trunc (a*q+b) ((a+1)*q) (by rw [Nat.succ_mul]; omega), blocks]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← trunc b q (by omega), mul_sum]
  apply sum_congr rfl
  intro j hj
  exact ht _ _ (mem_range.mp hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem no_residue_1093 : ∀ x : ZMod 151,
    (∑ k ∈ range (7+1), ((7 : ℕ).choose k : ZMod 151)^2 * ((7+k).choose k : ZMod 151)^2 * x^k) *
    (∑ k ∈ range (36+1), ((36 : ℕ).choose k : ZMod 151)^2 * ((36+k).choose k : ZMod 151)^2 * x^k) ≠ 0 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem no_residue_3511 : ∀ x : ZMod 103,
    (∑ k ∈ range (34+1), ((34 : ℕ).choose k : ZMod 103)^2 * ((34+k).choose k : ZMod 103)^2 * x^k) *
    (∑ k ∈ range (9+1), ((9 : ℕ).choose k : ZMod 103)^2 * ((9+k).choose k : ZMod 103)^2 * x^k) ≠ 0 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

private theorem no_rational_root_of_mod {q : ℕ} (hq : q.Prime) (f : ℤ[X])
    (hl : (f.leadingCoeff : ZMod q) ≠ 0)
    (hn : ∀ y : ZMod q, ¬ (f.map (Int.castRingHom (ZMod q))).IsRoot y) :
    ∀ x : ℚ, ¬ (f.map (Int.castRingHom ℚ)).IsRoot x := by
  let : Fact q.Prime := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  intro x hx
  have h₀ : aeval x f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hx
  let d : ℤ := IsFractionRing.den ℤ x
  let n : ℤ := IsFractionRing.num ℤ x
  have hd : φ d ≠ 0 := by
    intro hh
    obtain ⟨c,hc⟩ := den_dvd_of_is_root h₀
    apply hl
    change φ f.leadingCoeff = 0
    rw [hc, map_mul, show φ (IsFractionRing.den ℤ x : ℤ) = 0 from hh, zero_mul]
  have hx' : (f.scaleRoots d).eval n = 0 := num_isRoot_scaleRoots_of_aeval_eq_zero h₀
  have h := congrArg φ hx'
  rw [← eval_map_apply, map_scaleRoots _ _ _ hl, map_zero] at h
  let y := φ n / φ d
  have hy : φ n = φ d * y := by dsimp [y]; field_simp
  rw [hy, scaleRoots_eval_mul] at h
  exact hn y ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd))

private theorem no_root_from_digits {q : ℕ} (hq : q.Prime) (a b : ℕ) (hb : 2*b < q)
    (hcoef : ((2*a).choose a : ZMod q) * ((2*b).choose b : ZMod q) ≠ 0)
    (hne : ∀ x : ZMod q,
      (∑ k ∈ range (a+1), (a.choose k : ZMod q)^2 * ((a+k).choose k : ZMod q)^2 * x^k) *
      (∑ k ∈ range (b+1), (b.choose k : ZMod q)^2 * ((b+k).choose k : ZMod q)^2 * x^k) ≠ 0) :
    let n := a*q+b
    ∀ x : ℚ, ¬ (∑ k ∈ range (n+1), C ((n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)^2) * X^k).IsRoot x := by
  let : Fact q.Prime := ⟨hq⟩
  intro n
  let f : ℤ[X] := ∑ k ∈ range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k
  have hc (k : ℕ) : f.coeff k = if k ≤ n then (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2 else 0 := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  have hdeg : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk; simp [hc, not_le.mpr hk]
    · simp only [hc, le_refl, if_true, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
      apply pow_ne_zero
      exact_mod_cast (Nat.choose_pos (n := n+n) (k := n) (by omega)).ne'
  have hl : (f.leadingCoeff : ZMod q) ≠ 0 := by
    rw [← coeff_natDegree, hdeg, hc, if_pos le_rfl]
    have hluc := choose_lucas_pair hq (2*a) (2*b) a b hb (by omega)
    rw [show n+n=(2*a)*q+2*b by dsimp [n]; ring]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [show n=a*q+b from rfl, hluc]
    exact pow_ne_zero _ (by simpa only [mul_comm] using hcoef)
  have hQ : f.map (Int.castRingHom ℚ) = ∑ k ∈ range (n+1), C ((n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)^2) * X^k := by
    simp [f, Polynomial.map_sum]
  rw [← hQ]
  apply no_rational_root_of_mod hq f hl
  intro y hy
  apply hne y
  rw [← field_digit_eval hq a b hb y]
  simpa [f, IsRoot, Polynomial.map_sum, eval_finsetSum, n] using hy

private theorem no_rat_1093 :
    ∀ x : ℚ, ¬ (∑ k ∈ range (1093+1), C (((1093 : ℕ).choose k : ℚ)^2 * ((1093+k).choose k : ℚ)^2) * X^k).IsRoot x :=
  no_root_from_digits (q := 151) (by decide) 7 36 (by decide) (by rw [Nat.choose_eq_fast_choose]; decide) no_residue_1093

private theorem no_rat_3511 :
    ∀ x : ℚ, ¬ (∑ k ∈ range (3511+1), C (((3511 : ℕ).choose k : ℚ)^2 * ((3511+k).choose k : ℚ)^2) * X^k).IsRoot x :=
  no_root_from_digits (q := 103) (by decide) 34 9 (by decide) (by rw [Nat.choose_eq_fast_choose]; decide) no_residue_3511

-- Base-squaring cancellation from oeis-a005259.R2.
/-- At an odd prime, a base and its square are Wieferich simultaneously. -/
private theorem nonWieferich_square_base {p b : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hb : b.Coprime p) (hnw : ¬ b ^ (p-1) ≡ 1 [MOD p ^ 2]) :
    ¬ (b ^ 2) ^ (p-1) ≡ 1 [MOD p ^ 2] := by
  let a := b ^ (p-1)
  have hfermat : a ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hb
  have hcop2 : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm
  have hcop : (a+1).Coprime p := by
    change (a+1).gcd p = 1
    exact (hfermat.add_right 1).gcd_eq.trans hcop2
  intro h
  have hsq : a^2 ≡ 1 [MOD p ^ 2] := by
    simpa only [a, ← pow_mul, mul_comm 2 (p-1)] using h
  have hprod : a * (a+1) ≡ 1 * (a+1) [MOD p ^ 2] := by
    simpa [pow_two, Nat.mul_add, Nat.add_comm 1 a] using hsq.add_right a
  exact hnw (Nat.ModEq.cancel_right_of_coprime (hcop.pow_right 2).symm hprod)

private theorem no_rat_nonwieferich {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnw : ¬ 2 ^ (p-1) ≡ 1 [MOD p^2])
    (hSparse : (∑ k ∈ Finset.range (p+1),
       C (((p.choose k)^2 * ((p+k).choose k)^2 : ℕ) : ZMod (p^2)) * X^k) = 1 + C 4 * X^p) :
    ∀ x : ℚ, ¬ (∑ k ∈ Finset.range (p+1),
       C ((p.choose k : ℚ)^2 * ((p+k).choose k : ℚ)^2) * X^k).IsRoot x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a (k : ℕ) := p.choose k ^ 2 * (p+k).choose k ^ 2
  let f : ℤ[X] := ∑ k ∈ Finset.range (p+1), C (a k : ℤ) * X^k
  let φ := Int.castRingHom (ZMod (p^2))
  have hsq : f.map φ = 1 + C 4 * X^p := by
    simpa [φ, f, a, Polynomial.map_sum] using hSparse
  have hcoeff (k : ℕ) : f.coeff k = if k ≤ p then (a k : ℤ) else 0 := by
    simp [f, finsetSum_coeff, coeff_X_pow]
  have hdeg : f.natDegree = p := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk; simp [hcoeff, not_le.mpr hk]
    · simp only [hcoeff, le_refl, if_true, a, Nat.choose_self, one_pow, one_mul, Nat.cast_ne_zero]
      exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'
  have hcop2 := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hlead : IsUnit (φ f.leadingCoeff) := by
    rw [← coeff_natDegree, hdeg, ← coeff_map, hsq]
    simp only [coeff_add, coeff_one, coeff_C_mul_X_pow, if_neg hp.ne_zero, zero_add]
    exact (ZMod.unitOfCoprime 4 ((hcop2.pow_left 2).pow_right 2)).isUnit
  intro x hx
  have hx' : aeval x f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    simpa [f, a, Polynomial.map_sum, IsRoot, eval_finsetSum] using hx
  let d : ℤ := IsFractionRing.den ℤ x
  let n : ℤ := IsFractionRing.num ℤ x
  have hd : IsUnit (φ d) := isUnit_of_dvd_unit (map_dvd φ (den_dvd_of_is_root hx')) hlead
  let y := (↑hd.unit⁻¹ : ZMod (p^2)) * φ n
  have hy : φ n = φ d * y := by
    calc
      φ n = (hd.unit : ZMod (p^2)) * y := by simp [y, ← mul_assoc]
      _ = φ d * y := congrArg (· * y) hd.unit_spec
  have H : (f.scaleRoots d).eval n = 0 := num_isRoot_scaleRoots_of_aeval_eq_zero hx'
  have H' := congrArg φ H
  rw [← eval_map_apply, map_scaleRoots _ _ _ hlead.ne_zero, hy, scaleRoots_eval_mul, map_zero] at H'
  have hval : (f.map φ).eval y = 0 :=
    (hd.pow _).mul_right_inj.mp (by simpa using H')
  rw [hsq, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hval
  have he : (4 : ZMod (p^2)) * y^p = -1 := by linear_combination hval
  have hunit : IsUnit y := by
    apply (isUnit_pow_iff hp.ne_zero).mp
    apply isUnit_of_mul_isUnit_right (x := (4 : ZMod (p^2)))
    rw [he]; exact isUnit_one.neg
  have hexp : y ^ (p*(p-1)) = 1 := by
    have htot : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
    rw [← htot, ← ZMod.card_units_eq_totient, ← hunit.unit_spec, ← Units.val_pow_eq_pow_val,
      pow_card_eq_one, Units.val_one]
  have hev : Even (p-1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  have h4 := congrArg (fun z : ZMod (p^2) => z^(p-1)) he
  simp only [mul_pow, ← pow_mul, hexp, mul_one, hev.neg_one_pow] at h4
  apply nonWieferich_square_base hp hp2 hcop2 hnw
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa using h4

lemma apery_one : Irreducible (aperyPoly 1) := by
  convert (irreducible_C_mul_X_add_C (by norm_num : (4 : ℚ) ≠ 0) isRelPrime_one_right :
    Irreducible (C (4 : ℚ) * X + C 1)) using 1
  norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose, add_comm]
  exact (Polynomial.C_eq_natCast 4).symm

lemma apery_two : Irreducible (aperyPoly 2) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have he : (aperyPoly 2).natDegree = 2 := by
      norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose]
      compute_degree <;> norm_num
    simp [he]
  · intro x hx
    norm_num [Polynomial.IsRoot, aperyPoly, Finset.sum_range_succ, Nat.choose] at hx
    have hs : IsSquare (2 : ℚ) := ⟨3*x+3/2, by nlinarith⟩
    obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
    by_cases h : k ≤ 1
    · interval_cases k <;> norm_num at hk
    · nlinarith

/-- Odd composite degrees. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Irreducible (aperyPoly n)

/-- Rational-root exclusion at the remaining base-2 Wieferich primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 → ∀ x : ℚ, ¬ (aperyPoly p).IsRoot x

/-- Doubling an irreducible degree outside the certified prime-power families. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → (p % 8 = 3 ∨ p % 8 = 5) →
      (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) → m ≠ p^(r+1)) →
    Irreducible (aperyPoly m) → Irreducible (aperyPoly (2*m))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a005259.main := by
  intro hodd hroots hdbl n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · simpa [h1] using apery_one
    by_cases h2 : n = 2
    · simpa [h2] using apery_two
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, hm⟩ := he
      rw [← two_mul] at hm
      subst n
      by_cases h : ∃ p r : ℕ, p.Prime ∧ 5 ≤ p ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧
          (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) ∧ m = p^(r+1)
      · obtain ⟨p,r,hp,hle,hs,hw,rfl⟩ := h
        exact apery_twice_prime_power p r hp hle hs hw
      · exact hdbl m (by omega) (fun p r hp hle hs hw he => h ⟨p,r,hp,hle,hs,hw,he⟩)
          (ih m (by omega) (by omega))
    · by_cases hp : n.Prime
      · apply apery_prime_of_no_root hp (by omega) (one_sparse_apery hp)
        by_cases hw : 2^(n-1) ≡ 1 [MOD n^2]
        · by_cases he : n = 1093
          · subst n
            exact no_rat_1093
          by_cases he' : n = 3511
          · subst n
            exact no_rat_3511
          exact hroots n hp (by omega) hw he he'
        · exact no_rat_nonwieferich hp (by omega) hw (one_sparse_apery hp)
      · exact hodd n (by omega) ho hp

end OMA.R_oeis_a005259_R3
