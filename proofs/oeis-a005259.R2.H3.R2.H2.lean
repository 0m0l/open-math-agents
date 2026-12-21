import OMAReductions.R_oeis_a005259_R2_H3_R2

open Polynomial Finset
namespace AperyArithmetic

private theorem off_prime (p n i : ℕ) [Fact p.Prime] (hi : ¬p ∣ i) :
    p ∣ (p*n).choose i := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*n) (k:=i)
  have hz : (0:ℕ).choose (i%p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (by simpa [Nat.dvd_iff_mod_eq_zero] using hi))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [hz] using h

/-- Simultaneously multiplying the two entries of a binomial coefficient by
    a prime preserves it modulo the square of that prime. -/
theorem binomial_prime_square (p n k : ℕ) [hp : Fact p.Prime] :
    ((p*n).choose (p*k) : ZMod (p^2)) = (n.choose k : ZMod (p^2)) := by
  have hp0 := hp.out.pos
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (Nat.mul_pos hp0 (Nat.succ_pos k))]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      let t := p*(k+1)
      have ht : p ≤ t := by dsimp [t]; rw [Nat.mul_succ]; omega
      have hsum (i : ℕ) (hi : i ∈ range (t+1)) :
          ((p.choose i : ℕ) : ZMod (p^2)) * ((p*n).choose (t-i) : ZMod (p^2)) =
           (if i=0 then ((p*n).choose t : ZMod (p^2)) else 0) +
           (if i=p then ((p*n).choose (p*k) : ZMod (p^2)) else 0) := by
        by_cases hz : i=0
        · subst i; simp [Ne.symm hp0.ne']
        by_cases heq : i=p
        · subst i; simp [hp0.ne',t,Nat.mul_succ]
        simp only [if_neg hz, if_neg heq, add_zero]
        by_cases hgt : p < i
        · simp [Nat.choose_eq_zero_of_lt hgt]
        have ho : ¬p ∣ i := fun h => heq (le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))
        have hji : ¬p ∣ t-i := by
          intro h
          have hit : i ≤ t := by simpa using hi
          have hsumt : p ∣ i + (t-i) := by rw [Nat.add_sub_of_le hit]; exact dvd_mul_right ..
          exact ho ((Nat.dvd_add_iff_left h).mpr hsumt)
        have hdiv : p^2 ∣ p.choose i * (p*n).choose (t-i) := by
          rw [sq]
          exact Nat.mul_dvd_mul (by simpa using off_prime p 1 i ho) (off_prime p n (t-i) hji)
        exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr hdiv
      rw [Nat.mul_succ p n, add_comm (p*n) p, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      change (∑ i ∈ range (t+1), ((p.choose i * (p*n).choose (t-i) : ℕ) : ZMod (p^2))) = _
      simp only [Nat.cast_mul]
      rw [sum_congr rfl hsum, sum_add_distrib]
      simp [sum_ite_eq', mem_range, Nat.lt_succ_of_le ht, t, ih, Nat.choose_succ_succ]; ring

private theorem apery_coef_step {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((((p*n).choose (p*k) ^ 2 * (p*n+p*k).choose (p*k) ^ 2 : ℕ) : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  rw [← Nat.mul_add]
  push_cast
  rw [binomial_prime_square p n k, binomial_prime_square p (n+k) k]

private theorem apery_coef_pow_step {p : ℕ} [Fact p.Prime] (n k a : ℕ) :
    ((((p^a*n).choose (p^a*k) ^ 2 * (p^a*n+p^a*k).choose (p^a*k) ^ 2 : ℕ)
      : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]; rw [apery_coef_step, ih]

private theorem apery_coef_pow_off {p : ℕ} [Fact p.Prime] (n k a : ℕ) (hk : ¬p^a ∣ k) :
    ((((p^a*n).choose k ^ 2 * (p^a*n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) = 0 := by
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]
    by_cases h : p ∣ k
    · obtain ⟨j,rfl⟩ := h
      rw [apery_coef_step]
      apply ih
      exact fun hd => hk (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd)
    · obtain ⟨s,hs⟩ := off_prime p (p^a*n) k h
      apply (ZMod.natCast_eq_zero_iff ..).mpr
      rw [hs]
      exact ⟨s^2 * (p*(p^a*n)+k).choose k ^ 2, by ring⟩

/-- Scaling degree three by a prime power scales the exponents of the four
    surviving Apéry coefficients modulo the square of that prime. -/
theorem integral_tower (p a : ℕ) [hp : Fact p.Prime] (F : ℤ[X])
    (hc : ∀ k : ℕ, F.coeff k = ((((3*p^a).choose k)^2 * ((3*p^a+k).choose k)^2 : ℕ) : ℤ)) :
    F.map (Int.castRingHom (ZMod (p^2))) =
      1 + 144*X^(p^a) + 900*X^(2*p^a) + 400*X^(3*p^a) := by
  ext k
  rw [coeff_map, hc, eq_intCast]
  push_cast
  have h0 : 0 < p^a := pow_pos hp.out.pos _
  have hn : 3*p^a = p^a*3 := Nat.mul_comm _ _
  by_cases h : p^a ∣ k
  · obtain ⟨j,rfl⟩ := h
    have hdiag := apery_coef_pow_step (p:=p) 3 j a
    push_cast at hdiag
    rw [hn, hdiag]
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, hp.out.ne_zero, Ne.symm h0.ne']
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    · have ht : 3 < j.succ.succ.succ.succ := by omega
      have hb : p^a*3 < p^a*j.succ.succ.succ.succ := Nat.mul_lt_mul_of_pos_left ht h0
      have hk2 : p^a*(j+1+1+1+1) ≠ 2*p^a := by
        intro he
        change p^a*3 < p^a*(j+1+1+1+1) at hb
        rw [he] at hb
        omega
      simp [Nat.choose_eq_zero_of_lt ht, coeff_one, coeff_X_pow, hp.out.ne_zero, hk2]
  · have hz := apery_coef_pow_off (p:=p) 3 k a h
    push_cast at hz
    rw [hn, hz]
    have hk0 : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have hk1 : k ≠ p^a := by rintro rfl; exact h (dvd_refl _)
    have hk2 : k ≠ p^a*2 := by rintro rfl; exact h (dvd_mul_right ..)
    have hk3 : k ≠ p^a*3 := by rintro rfl; exact h (dvd_mul_right ..)
    simp [coeff_one, coeff_X_pow, hk0, hk1, hk2, hk3, mul_comm 2 (p^a)]

end AperyArithmetic

open Polynomial
open scoped BigOperators
namespace AperyPolynomial

noncomputable def ap (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k (((n.choose k : R)*((n+k).choose k : R))^2)

theorem ap_coeff {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ap R n).coeff k = (((n.choose k : R)*((n+k).choose k : R))^2) := by
  classical
  rw [ap,finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : k ≤ n
  · simp [h,Finset.mem_range]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]

theorem ap_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (ap R n).map f = ap S n := by
  ext k
  simp [coeff_map,ap_coeff]


theorem ap_three {R : Type*} [CommRing R] :
    ap R 3 = 1+144*X+900*X^2+400*X^3 := by
  norm_num [ap,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial,Nat.choose]

theorem ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c h
  apply isUnit_iff_dvd_one.mpr
  simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0

theorem ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ap_coeff,Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff]
    have h := Nat.choose_pos (show n≤n+n by omega)
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    exact pow_ne_zero _ (by exact_mod_cast h.ne')


theorem ap_coeff_int (n k : ℕ) :
    (ap ℤ n).coeff k = (((n.choose k)^2 * ((n+k).choose k)^2 : ℕ) : ℤ) := by
  simp [ap_coeff, mul_pow]


end AperyPolynomial

open Polynomial
open scoped BigOperators

namespace AperyPrime

open AperyPolynomial (ap ap_coeff ap_coeff_int ap_deg ap_primitive ap_map ap_three)

/-- The Apéry polynomial of degree three times a prime power is a cubic dilation modulo the square. -/
theorem ap_dilate (p r : ℕ) [Fact p.Prime] :
    ap (ZMod (p^2)) (3*p^r) = expand (ZMod (p^2)) (p^r) (ap (ZMod (p^2)) 3) := by
  have h := AperyArithmetic.integral_tower p r _ (ap_coeff_int (3*p^r))
  rw [ap_map] at h
  rw [h, ap_three]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, expand_X]
  rw [← pow_mul, ← pow_mul]
  congr 3 <;> ring

theorem ap_residue (p r : ℕ) [Fact p.Prime] :
    ap (ZMod p) (3*p^r) = ap (ZMod p) 3 ^ (p^r) := by
  let red := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have h := congrArg (Polynomial.map red) (ap_dilate p r)
  rw [ap_map, map_expand, ap_map] at h
  rw [h]
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← expand_expand, ZMod.expand_card, map_pow, ih, pow_mul]

end AperyPrime

open Polynomial
namespace AperyPrime

private abbrev redZ (m : ℕ) := Int.castRingHom (ZMod m)

private theorem all_coeff_dvd (m : ℕ) (F : ℤ[X]) :
    F.map (redZ m) = 0 ↔ ∀ k, (m : ℤ) ∣ F.coeff k := by
  constructor
  · intro h k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [redZ, coeff_map] using congrArg (fun z : (ZMod m)[X] => z.coeff k) h
  · intro h
    ext k
    rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)

private theorem divides_iff_remainder (m : ℕ) (q F : ℤ[X]) (hm : q.Monic) :
    q.map (redZ m) ∣ F.map (redZ m) ↔ ∀ k, (m : ℤ) ∣ (F %ₘ q).coeff k := by
  rw [← modByMonic_eq_zero_iff_dvd (hm.map _), ← map_modByMonic _ hm, all_coeff_dvd]

private theorem scale_divides_iff (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic) :
    q.map (redZ (p^2)) ∣ (C (p : ℤ)* F).map (redZ (p^2)) ↔ q.map (redZ p) ∣ F.map (redZ p) := by
  rw [divides_iff_remainder _ _ _ hm, divides_iff_remainder _ _ _ hm, ← smul_eq_C_mul, smul_modByMonic]
  simp only [coeff_smul, smul_eq_mul, pow_two, Nat.cast_mul, mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)]

private theorem nil_lift (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic)
    (h : q.map (redZ p) ∣ F.map (redZ p)) :
    q.map (redZ (p^2)) ∣ (F^p).map (redZ (p^2)) := by
  have hdiv := (C_dvd_iff_dvd_coeff (p:ℤ) (F %ₘ q)).2 ((divides_iff_remainder p q F hm).1 h)
  obtain ⟨g,hg⟩ := hdiv
  let π := Polynomial.mapRingHom (redZ (p^2))
  let ψ := AdjoinRoot.mk (q.map (redZ (p^2)))
  have hq : ψ (π q) = 0 := AdjoinRoot.mk_self
  have hf : ψ (π F) = ψ (π (C (p : ℤ))) * ψ (π g) := by
    have he := congrArg (fun t => ψ (π t)) (modByMonic_add_div F q)
    rw [hg] at he
    simpa only [map_add, map_mul, hq, zero_mul, add_zero] using he.symm
  have h0 : π (C (p : ℤ)) ^ 2 = 0 := by
    have hchar : ((p:ZMod (p^2))^2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    change ((C (p:ℤ)).map (redZ (p^2)))^2 = 0
    simpa [redZ, ← C_pow] using congrArg (C : ZMod (p^2) →+* (ZMod (p^2))[X]) hchar
  have hsq : (ψ (π F))^2 = 0 := by
    rw [hf, mul_pow, ← map_pow, h0, map_zero, zero_mul]
  have hpow : (ψ (π F))^p = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    calc
      (ψ (π F))^p = (ψ (π F))^(2+r) := congrArg (fun j : ℕ => (ψ (π F))^j) hr
      _ = 0 := by rw [pow_add, hsq, zero_mul]
  apply AdjoinRoot.mk_eq_zero.mp
  change ψ (π (F^p)) = 0
  simpa only [map_pow] using hpow

private theorem expand_tower_mod (p r : ℕ) [Fact p.Prime] (F : ℤ[X]) :
    (expand ℤ (p^r) F).map (redZ p) = (F.map (redZ p))^(p^r) := by
  rw [map_expand]
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← expand_expand, ZMod.expand_card, map_pow, ih, pow_mul]

/-- Failure of divisibility at the first dilation persists at every positive prime-power dilation. -/
theorem obstruction_propagates (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic)
    (hirr : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hbase : q.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)))
    (htest : ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣ (expand ℤ p F).map (Int.castRingHom (ZMod (p^2))))
    (a : ℕ) :
    ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣ (expand ℤ (p^(a+1)) F).map (Int.castRingHom (ZMod (p^2))) := by
  have hz : (expand ℤ p F - F^p).map (redZ p) = 0 := by
    rw [Polynomial.map_sub,map_expand,ZMod.expand_card,Polynomial.map_pow,sub_self]
  obtain ⟨D,hD⟩ := (C_dvd_iff_dvd_coeff (p:ℤ) (expand ℤ p F - F^p)).2 ((all_coeff_dvd _ _).1 hz)
  have hid : expand ℤ p F = F^p + C (p : ℤ) * D := by rw [← hD]; abel
  have notD : ¬ q.map (redZ p) ∣ D.map (redZ p) := by
    intro h
    apply htest
    rw [hid,Polynomial.map_add]
    exact dvd_add (nil_lift p q F hm hbase) ((scale_divides_iff p q D hm).2 h)
  have hr : q.map (redZ p) ∣ (expand ℤ (p^a) F).map (redZ p) := by
    rw [expand_tower_mod]
    exact hbase.trans (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero))
  have hidA := congrArg (expand ℤ (p^a)) hid
  rw [expand_expand, ← pow_succ, map_add, map_pow, map_mul, expand_C] at hidA
  intro hb
  rw [hidA,Polynomial.map_add] at hb
  have hd := (dvd_add_right (nil_lift p q (expand ℤ (p^a) F) hm hr)).mp hb
  have z := (scale_divides_iff p q (expand ℤ (p^a) D) hm).mp hd
  rw [expand_tower_mod] at z
  exact notD (hirr.prime.dvd_of_dvd_pow z)

end AperyPrime

/- The large-x prime interval estimate below is adapted from the Open Proof Network
   Nagura formalization, graph erdos-849, node variant-3969f1f7--h2--h1--h4--h2--h3--h2--h1,
   commit 50616dbb71a6ab8e69efd6947c126a75482f20bc, attestation 002212.
   Open Proof Network Lean code is licensed under the Apache License, Version 2.0.
   This version specializes the interval to (3m, 4m) and replaces the finite range proof. -/
namespace AperyInterval
open Nat
private theorem cL (m : ℕ) : m + m / 30 ≤ (if 1 ≤ m then 1 else 0) + m / 2 + m / 3 + m / 5 := by
  have hk : ∀ r < 30, r ≤ (if 1 ≤ r then 1 else 0) + r / 2 + r / 3 + r / 5 := by decide
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 30 ∧ m = 30 * q + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have e2 : (30 * q + r) / 2 = 15 * q + r / 2 := by omega
  have e3 : (30 * q + r) / 3 = 10 * q + r / 3 := by omega
  have e5 : (30 * q + r) / 5 = 6 * q + r / 5 := by omega
  have e30 : (30 * q + r) / 30 = q := by omega
  have h := hk r hr
  rw [e2, e3, e5, e30]
  generalize r / 2 = a at *; generalize r / 3 = b at *; generalize r / 5 = c at *
  split_ifs at h ⊢ <;> omega

/-- `true` only if `f r` holds for every `r < n`. -/
private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

private theorem allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ r < n, f r = true := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact ih h.2 r hr
    · exact h.1

private theorem cU (m : ℕ) : (if 1 ≤ m then 1 else 0) + m / 2 + m / 3 + m / 5 + m / 7 + m / 42 + m / 210 ≤
    (if 6 ≤ m then 1 else 0) + m + m / 10 + m / 14 + m / 30 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 210 ∧ m = 210 * q + r :=
    ⟨m / 210, m % 210, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 210).symm⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, zero_add]
    simpa using allBelow_spec (fun r => decide ((if 1 ≤ r then 1 else 0) + r / 2 + r / 3 + r / 5 + r / 7
      + r / 42 + r / 210 ≤ (if 6 ≤ r then 1 else 0) + r + r / 10 + r / 14 + r / 30)) 210
      (by decide +kernel) r hr
  · have h : r / 2 + r / 3 + r / 5 + r / 7 + r / 42 + r / 210 ≤ r + r / 10 + r / 14 + r / 30 := by
      simpa using allBelow_spec (fun r => decide (r / 2 + r / 3 + r / 5 + r / 7 + r / 42 + r / 210
        ≤ r + r / 10 + r / 14 + r / 30)) 210 (by decide +kernel) r hr
    -- `(210 q + r) / d = r / d + (210 / d) q` for each divisor `d` of 210
    have dv : ∀ d k : ℕ, 0 < d → d * k = 210 → (210 * q + r) / d = r / d + k * q := fun d k hd hk => by
      rw [show 210 * q + r = r + d * (k * q) by rw [← mul_assoc, hk]; ring, Nat.add_mul_div_left _ _ hd]
    rw [if_pos (by omega), if_pos (by omega), dv 2 105 (by norm_num) (by norm_num),
      dv 3 70 (by norm_num) (by norm_num), dv 5 42 (by norm_num) (by norm_num),
      dv 7 30 (by norm_num) (by norm_num), dv 42 5 (by norm_num) (by norm_num),
      dv 210 1 (by norm_num) (by norm_num), dv 10 21 (by norm_num) (by norm_num),
      dv 14 15 (by norm_num) (by norm_num), dv 30 7 (by norm_num) (by norm_num)]
    linarith

private theorem count_pow_le {p m b : ℕ} (hp : 1 < p) (hb : Nat.log p m < b) :
    (∑ i ∈ Finset.Ico 1 b, if p ^ i ≤ m then 1 else 0) = Nat.log p m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.log_zero_right]
    exact Finset.sum_eq_zero fun i _ => if_neg (by have := Nat.pow_pos (n := i) (by omega : 0 < p); omega)
  · rw [Finset.sum_boole]
    have : (Finset.Ico 1 b).filter (fun i => p ^ i ≤ m) = Finset.Ico 1 (Nat.log p m + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; rw [← Nat.le_log_iff_pow_le hp hm.ne']; omega
    rw [this]; simp

private theorem fact_val {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) (d : ℕ) :
    (n / d)!.factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i / d := by
  rw [factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

private theorem lcm_val {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) (c : ℕ) (hc : 0 < c) :
    (lcmUpto (n / c)).factorization p = ∑ i ∈ Finset.Ico 1 b, if c ≤ n / p ^ i then 1 else 0 := by
  rw [factorization_lcmUpto _ hp,
    ← count_pow_le hp.one_lt (lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n c)) hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < p ^ i := Nat.pow_pos (n := i) hp.pos
  have e : p ^ i ≤ n / c ↔ c ≤ n / p ^ i := by
    rw [Nat.le_div_iff_mul_le hc, Nat.le_div_iff_mul_le h1, Nat.mul_comm]
  exact if_congr e rfl rfl

private theorem lcm_val1 {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    (lcmUpto n).factorization p = ∑ i ∈ Finset.Ico 1 b, if 1 ≤ n / p ^ i then 1 else 0 := by
  have := lcm_val hp hb 1 one_pos
  rwa [Nat.div_one] at this

private theorem lower_dvd (n : ℕ) : n ! * (n / 30)! ∣ lcmUpto n * ((n / 2)! * (n / 3)! * (n / 5)!) := by
  rw [← Nat.factorization_le_iff_dvd (by positivity)
    (Nat.mul_ne_zero (lcmUpto_ne_zero n) (by positivity))]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, lcmUpto_ne_zero,
      or_self, not_false_eq_true, Finsupp.add_apply]
    rw [factorization_factorial hp hb, lcm_val1 hp hb, fact_val hp hb, fact_val hp hb,
      fact_val hp hb, fact_val hp hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := cL (n / p ^ i)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem upper_dvd (n : ℕ) :
    lcmUpto n * ((n / 2)! * (n / 3)! * (n / 5)! * (n / 7)! * (n / 42)! * (n / 210)!) ∣
      lcmUpto (n / 6) * (n ! * (n / 10)! * (n / 14)! * (n / 30)!) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (lcmUpto_ne_zero n) (by positivity))
    (Nat.mul_ne_zero (lcmUpto_ne_zero _) (by positivity))]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, lcmUpto_ne_zero,
      or_self, not_false_eq_true, Finsupp.add_apply]
    rw [factorization_factorial hp hb, lcm_val1 hp hb, lcm_val hp hb 6 (by norm_num),
      fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb,
      fact_val hp hb, fact_val hp hb, fact_val hp hb]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := cU (n / p ^ i)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `Real.log` of a natural number is monotone along divisibility into a positive number. -/
private theorem log_le_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : Real.log (a : ℝ) ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [CharP.cast_eq_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr (Nat.le_of_dvd hb h))

private theorem psi_lower (n : ℕ) :
    Real.log (n ! : ℝ) + Real.log ((n / 30)! : ℝ) - Real.log ((n / 2)! : ℝ) - Real.log ((n / 3)! : ℝ)
      - Real.log ((n / 5)! : ℝ) ≤ Chebyshev.psi n := by
  have h := log_le_of_dvd (Nat.mul_pos (lcmUpto_pos n) (by positivity)) (lower_dvd n)
  rw [Chebyshev.psi_eq_log_lcmUpto]
  push_cast at h
  have hf : ∀ k : ℕ, ((k ! : ℕ) : ℝ) ≠ 0 := fun k => by positivity
  have hl : ∀ k : ℕ, ((lcmUpto k : ℕ) : ℝ) ≠ 0 := fun k => by exact_mod_cast lcmUpto_ne_zero k
  repeat rw [Real.log_mul (by first | exact hl _ | positivity) (by first | exact hl _ | positivity)] at h
  linarith

private theorem psi_upper_step (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ Real.log (n ! : ℝ) + Real.log ((n / 10)! : ℝ) + Real.log ((n / 14)! : ℝ)
      + Real.log ((n / 30)! : ℝ) - Real.log ((n / 2)! : ℝ) - Real.log ((n / 3)! : ℝ)
      - Real.log ((n / 5)! : ℝ) - Real.log ((n / 7)! : ℝ) - Real.log ((n / 42)! : ℝ)
      - Real.log ((n / 210)! : ℝ) := by
  have h := log_le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (by positivity)) (upper_dvd n)
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto]
  push_cast at h
  have hf : ∀ k : ℕ, ((k ! : ℕ) : ℝ) ≠ 0 := fun k => by positivity
  have hl : ∀ k : ℕ, ((lcmUpto k : ℕ) : ℝ) ≠ 0 := fun k => by exact_mod_cast lcmUpto_ne_zero k
  repeat rw [Real.log_mul (by first | exact hl _ | positivity) (by first | exact hl _ | positivity)] at h
  linarith

private theorem log_fact_ge (m : ℕ) : (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_log_factorial_stirling hm.ne'
  have h1 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

private theorem log_fact_le (m : ℕ) : Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have ha := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at ha
  rw [Stirling.log_stirlingSeq_formula] at ha
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)] at ha
  have hm2 : Real.log (2 * ((k + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hk.ne'
  simp only [Nat.succ_eq_add_one] at ha
  push_cast at ha hm2 ⊢
  rw [hm2] at ha
  linarith

/-- For `1 ≤ a ≤ b`: `a log a - a ≤ b log b - b`. -/
private theorem g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < a) hb)
  rw [Real.log_div (by linarith) hb.ne'] at h
  have h2 : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left h hb.le
  have e : b * (a / b - 1) = a - b := by field_simp
  have h3 : 0 ≤ (b - a) * Real.log a := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  rw [e] at h2
  linarith

/-- For `1 ≤ a ≤ b`: `b log b - b - (b - a) log b ≤ a log a - a`. -/
private theorem g_lip {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.log b - b - (b - a) * Real.log b ≤ a * Real.log a - a := by
  have ha0 : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < b) ha0)
  rw [Real.log_div (by linarith) ha0.ne'] at h
  have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha0.le
  have e : a * (b / a - 1) = b - a := by field_simp
  rw [e] at h2
  linarith

/-- `m = ⌊n/d⌋` sits in `[n/d - 1, n/d]`, and `m ≥ 1` when `d ≤ n`. -/
private theorem fl_bounds (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (1 : ℝ) ≤ (n / d : ℕ) ∧ ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ (n / d : ℕ) + 1 ∧ (n : ℝ) / d ≤ n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨by exact_mod_cast Nat.div_pos hdn hd, Nat.cast_div_le, ?_, ?_⟩
  · rw [div_le_iff₀ hd']
    have := Nat.lt_mul_div_succ n hd
    have h2 : (n : ℝ) < d * ((n / d : ℕ) + 1 : ℕ) := by exact_mod_cast this
    push_cast at h2; linarith
  · exact div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd)

private theorem fl_lower (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (n : ℝ) / d * Real.log ((n : ℝ) / d) - (n : ℝ) / d - Real.log n ≤ Real.log ((n / d)! : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := fl_bounds n d hd hdn
  have hb1 : 1 ≤ (n : ℝ) / d := le_trans h1 h2
  have hg := g_lip h1 h2
  have hf := log_fact_ge (n / d)
  have hl : Real.log ((n : ℝ) / d) ≤ Real.log n := Real.log_le_log (by linarith) h4
  have hl0 : 0 ≤ Real.log ((n : ℝ) / d) := Real.log_nonneg hb1
  have : ((n : ℝ) / d - (n / d : ℕ)) * Real.log ((n : ℝ) / d) ≤ Real.log ((n : ℝ) / d) := by
    nlinarith
  linarith

private theorem fl_upper (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    Real.log ((n / d)! : ℝ) ≤ (n : ℝ) / d * Real.log ((n : ℝ) / d) - (n : ℝ) / d + Real.log n / 2 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := fl_bounds n d hd hdn
  have hg := g_mono h1 h2
  have hf := log_fact_le (n / d)
  have hl : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (le_trans h2 h4)
  linarith

/-- `log (n / d) = log n - log d`, with the denominator written through its prime factors. -/
private theorem log_div_eq (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : Real.log d = L) :
    Real.log ((n : ℝ) / d) = Real.log n - L := by
  rw [Real.log_div (by positivity) (by positivity), hL]

private theorem psiL (n : ℕ) (hn : 30 ≤ n) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * n - 5 / 2 * Real.log n - 3
      ≤ Chebyshev.psi n := by
  have hp : 0 < n := by omega
  have l2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have l3 : Real.log (3 : ℕ) = Real.log 3 := by norm_num
  have l5 : Real.log (5 : ℕ) = Real.log 5 := by norm_num
  have l30 : Real.log (30 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show ((30 : ℕ) : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h := psi_lower n
  have h1 := log_fact_ge n
  have h30 := fl_lower n 30 (by norm_num) hn
  have h2 := fl_upper n 2 (by norm_num) (by omega)
  have h3 := fl_upper n 3 (by norm_num) (by omega)
  have h5 := fl_upper n 5 (by norm_num) (by omega)
  rw [log_div_eq n hp 30 (by norm_num) _ l30] at h30
  rw [log_div_eq n hp 2 (by norm_num) _ l2] at h2
  rw [log_div_eq n hp 3 (by norm_num) _ l3] at h3
  rw [log_div_eq n hp 5 (by norm_num) _ l5] at h5
  push_cast at h30 h2 h3 h5
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  field_simp at h30 h2 h3 h5
  linarith

private theorem psiU_step (n : ℕ) (hn : 210 ≤ n) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5
      + 1 / 10 * Real.log 7) * n + 8 * Real.log n + 4 := by
  have hp : 0 < n := by omega
  have m2 : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by push_cast; exact Real.log_mul (by positivity) (by positivity)
  have l2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have l3 : Real.log (3 : ℕ) = Real.log 3 := by norm_num
  have l5 : Real.log (5 : ℕ) = Real.log 5 := by norm_num
  have l7 : Real.log (7 : ℕ) = Real.log 7 := by norm_num
  have l10 : Real.log (10 : ℕ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, m2 2 5 (by norm_num) (by norm_num), l2, l5]
  have l14 : Real.log (14 : ℕ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℕ) = 2 * 7 by norm_num, m2 2 7 (by norm_num) (by norm_num), l2, l7]
  have l30 : Real.log (30 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, m2 _ 5 (by norm_num) (by norm_num),
      m2 2 3 (by norm_num) (by norm_num), l2, l3, l5]
  have l42 : Real.log (42 : ℕ) = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num, m2 _ 7 (by norm_num) (by norm_num),
      m2 2 3 (by norm_num) (by norm_num), l2, l3, l7]
  have l210 : Real.log (210 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num, m2 _ 7 (by norm_num) (by norm_num),
      m2 _ 5 (by norm_num) (by norm_num), m2 2 3 (by norm_num) (by norm_num), l2, l3, l5, l7]
  have h := psi_upper_step n
  have h1 := log_fact_le n
  have a10 := fl_upper n 10 (by norm_num) (by omega)
  have a14 := fl_upper n 14 (by norm_num) (by omega)
  have a30 := fl_upper n 30 (by norm_num) (by omega)
  have b2 := fl_lower n 2 (by norm_num) (by omega)
  have b3 := fl_lower n 3 (by norm_num) (by omega)
  have b5 := fl_lower n 5 (by norm_num) (by omega)
  have b7 := fl_lower n 7 (by norm_num) (by omega)
  have b42 := fl_lower n 42 (by norm_num) (by omega)
  have b210 := fl_lower n 210 (by norm_num) hn
  rw [log_div_eq n hp 10 (by norm_num) _ l10] at a10
  rw [log_div_eq n hp 14 (by norm_num) _ l14] at a14
  rw [log_div_eq n hp 30 (by norm_num) _ l30] at a30
  rw [log_div_eq n hp 2 (by norm_num) _ l2] at b2
  rw [log_div_eq n hp 3 (by norm_num) _ l3] at b3
  rw [log_div_eq n hp 5 (by norm_num) _ l5] at b5
  rw [log_div_eq n hp 7 (by norm_num) _ l7] at b7
  rw [log_div_eq n hp 42 (by norm_num) _ l42] at b42
  rw [log_div_eq n hp 210 (by norm_num) _ l210] at b210
  push_cast at a10 a14 a30 b2 b3 b5 b7 b42 b210
  field_simp at a10 a14 a30 b2 b3 b5 b7 b42 b210
  linarith

/-- Two-sided bound on `-log (1 - x)` from the first `n` terms of its series. -/
private theorem neg_log_one_sub_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg hx0]; exact hx) n
  rw [abs_of_nonneg hx0] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

private theorem log3_le : Real.log 3 ≤ 1.0987 := by
  obtain ⟨-, h⟩ := neg_log_one_sub_bounds (1 / 3) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 3) = Real.log 2 - Real.log 3 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

private theorem log5_bounds : 1.6094 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.62 := by
  obtain ⟨h1, h2⟩ := neg_log_one_sub_bounds (1 / 5) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1 : ℝ) - 1 / 5 = 2 ^ 2 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [e] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

private theorem log7_le : Real.log 7 ≤ 1.946 := by
  obtain ⟨h1, -⟩ := neg_log_one_sub_bounds (1 / 8) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 8) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 8 = 7 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [e] at h1
  norm_num [Finset.sum_range_succ] at h1
  linarith [Real.log_two_lt_d9]

/-- The margin between the lower constant and the upper constant. -/
private theorem margin : 0.025 ≤ (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5)
    - (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7) := by
  linarith [Real.log_two_gt_d9, log3_le, log5_bounds.1, log7_le]

private theorem psi_small (n : ℕ) (hn : n < 210) : Chebyshev.psi n ≤ 1300 := by
  have h1 : Chebyshev.psi n ≤ Real.log (n ! : ℝ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]; exact log_le_of_dvd (Nat.factorial_pos n) (lcmUpto_dvd_factorial n)
  have h2 := log_fact_le n
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hl : Real.log n ≤ 6 := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
    rw [← Real.exp_nat_mul] at he
    have : (n : ℝ) ≤ 209 := by exact_mod_cast (by omega : n ≤ 209)
    norm_num at he ⊢; linarith
  have hn' : (n : ℝ) ≤ 209 := by exact_mod_cast (by omega : n ≤ 209)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem psiU (n : ℕ) :
    Chebyshev.psi n ≤ 6 / 5 * (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5
      + 1 / 10 * Real.log 7) * n + 5 * Real.log (n + 1) ^ 2 + 1300 := by
  set k := 34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7
  have hk : 0 ≤ k := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 7 by norm_num)
    positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsq : 0 ≤ 5 * Real.log (n + 1) ^ 2 := by positivity
    have hkn : 0 ≤ 6 / 5 * k * n := by positivity
    rcases lt_or_ge n 210 with hn | hn
    · linarith [psi_small n hn]
    have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by norm_num))
    set m := n / 6 with hm
    have hstep : Chebyshev.psi n - Chebyshev.psi m ≤ k * n + 8 * Real.log n + 4 := psiU_step n hn
    have hm6 : (m : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
    have hm5 : ((m : ℝ) + 1) * 5 ≤ n + 1 := by
      have : (m + 1) * 5 ≤ n + 1 := by omega
      exact_mod_cast this
    set u := Real.log ((n : ℝ) + 1)
    set v := Real.log ((m : ℝ) + 1)
    have hv0 : 0 ≤ v := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have huv : Real.log 5 + v ≤ u := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlogn : Real.log n ≤ u := Real.log_le_log (by positivity) (by linarith)
    have hu3 : 3 ≤ u := by
      have : (21 : ℝ) ≤ n + 1 := by
        have : (210 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) 3
      rw [← Real.exp_nat_mul] at he
      norm_num at he; linarith
    obtain ⟨h5l, h5u⟩ := log5_bounds
    have hvv : v ^ 2 ≤ (u - Real.log 5) ^ 2 := pow_le_pow_left₀ hv0 (by linarith) 2
    have a1 : 1.6094 * u ≤ Real.log 5 * u := mul_le_mul_of_nonneg_right h5l (by linarith)
    have a2 : Real.log 5 ^ 2 ≤ 2.6244 := by nlinarith
    have a3 : k * ((m : ℝ) * 6) ≤ k * n := mul_le_mul_of_nonneg_left hm6 hk
    nlinarith

private theorem exists_prime_of_theta_lt {a b : ℕ} (h : Chebyshev.theta (a : ℝ) < Chebyshev.theta (b : ℝ)) :
    ∃ p, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  refine absurd h (not_lt.mpr ?_)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hc
    have := H p hp.2 (by omega)
    omega
  · intro p _ _; exact Real.log_natCast_nonneg p

/-- With `t = (2x)^(1/8)`: `log (2x) ≤ 8 t`, `√(2x) = t ^ 4`, `2x = t ^ 8`. -/
private theorem eighth_root (y : ℝ) (hy : 1 ≤ y) :
    ∃ t : ℝ, 0 < t ∧ t ^ 8 = y ∧ t ^ 4 = √y ∧ Real.log y ≤ 8 * t := by
  refine ⟨√(√(√y)), by positivity, ?_, ?_, ?_⟩
  · have h1 : √(√(√y)) ^ 2 = √(√y) := Real.sq_sqrt (by positivity)
    have h2 : √(√y) ^ 2 = √y := Real.sq_sqrt (by positivity)
    have h3 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
    calc √(√(√y)) ^ 8 = ((√(√(√y)) ^ 2) ^ 2) ^ 2 := by ring
      _ = y := by rw [h1, h2, h3]
  · have h1 : √(√(√y)) ^ 2 = √(√y) := Real.sq_sqrt (by positivity)
    have h2 : √(√y) ^ 2 = √y := Real.sq_sqrt (by positivity)
    calc √(√(√y)) ^ 4 = (√(√(√y)) ^ 2) ^ 2 := by ring
      _ = √y := by rw [h1, h2]
  · have e : Real.log y = 8 * Real.log (√(√(√y))) := by
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by linarith)]
      ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (show 0 < √(√(√y)) by positivity)
    linarith

private theorem large (x : ℕ) (hx : 10 ^ 8 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 5 * p < 6 * x := by
  set N := (6 * x - 1) / 5 with hN
  have hN1 : 5 * N ≤ 6 * x - 1 := Nat.mul_div_le _ _
  have hN2 : 6 * x - 5 ≤ 5 * N := by omega
  suffices h : Chebyshev.theta (x : ℝ) < Chebyshev.theta (N : ℝ) by
    obtain ⟨p, hp, hxp, hpN⟩ := exists_prime_of_theta_lt h
    exact ⟨p, hp, hxp, by omega⟩
  set a := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 with ha
  set k := 34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7
    with hk
  have hm : 0.025 ≤ a - k := margin
  have ha0 : 0 ≤ a := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  have ha1 : a ≤ 1 := by linarith [Real.log_two_lt_d9, log3_le, log5_bounds.2]
  set X : ℝ := (x : ℝ) with hX
  have hX9 : (10 : ℝ) ^ 8 ≤ X := by rw [hX]; exact_mod_cast hx
  have hNlo : 6 / 5 * X - 1 ≤ (N : ℝ) := by
    have : ((6 * x - 5 : ℕ) : ℝ) ≤ (5 * N : ℕ) := by exact_mod_cast hN2
    push_cast [show 5 ≤ 6 * x by omega] at this
    linarith
  have hNhi : (N : ℝ) ≤ 2 * X := by
    have : ((5 * N : ℕ) : ℝ) ≤ (6 * x : ℕ) := by exact_mod_cast (by omega : 5 * N ≤ 6 * x)
    push_cast at this
    linarith
  have hN30 : 30 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  -- the four estimates
  have e1 := Chebyshev.psi_sub_theta_le hN1r
  have e2 := psiL N hN30
  have e3 := Chebyshev.theta_le_psi X
  have e4 := psiU x
  rw [← hX] at e4
  rw [← ha] at e2
  rw [← hk] at e4
  -- bound every error term by `L = log (2X)`
  obtain ⟨t, ht0, ht8, ht4, htl⟩ := eighth_root (2 * X) (by linarith)
  set L := Real.log (2 * X)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlN : Real.log N ≤ L := Real.log_le_log (by linarith) hNhi
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg hN1r
  have hlX : Real.log (X + 1) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlX0 : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hsN : √(N : ℝ) ≤ t ^ 4 := ht4 ▸ Real.sqrt_le_sqrt hNhi
  have p1 : 2 * √(N : ℝ) * Real.log N ≤ 2 * t ^ 4 * (8 * t) :=
    mul_le_mul (by linarith) (by linarith) hlN0 (by positivity)
  have p2 : Real.log (X + 1) ^ 2 ≤ (8 * t) ^ 2 := pow_le_pow_left₀ hlX0 (by linarith) 2
  have p3 : a * (6 / 5 * X - 1) ≤ a * N := mul_le_mul_of_nonneg_left hNlo ha0
  have p4 : 0.025 * X ≤ (a - k) * X := mul_le_mul_of_nonneg_right hm (by linarith)
  -- the polynomial inequality in `t ≥ 14`
  have ht14 : 10.9 ≤ t := le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) ht0.le (by rw [ht8]; norm_num at hX9 ⊢; linarith)
  have q1 : (1295 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) ht14 3; norm_num at this; linarith
  have q2 : 1295 * t ^ 5 ≤ t ^ 8 := by
    have := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ t ^ 5)
    have e : t ^ 3 * t ^ 5 = t ^ 8 := by ring
    linarith
  have q3 : 1295 * t ^ 2 ≤ t ^ 5 := by
    have := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ t ^ 2)
    have e : t ^ 3 * t ^ 2 = t ^ 5 := by ring
    linarith
  have q4 : 10.9 * t ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht14 ht0.le
    have e : t * t = t ^ 2 := by ring
    linarith
  have r1 : 2 * t ^ 4 * (8 * t) = 16 * t ^ 5 := by ring
  have r2 : (8 * t) ^ 2 = 64 * t ^ 2 := by ring
  rw [r1] at p1
  rw [r2] at p2
  linarith


private def Covers (m : ℕ) : Prop :=
  ∀ k : ℕ, m ≤ k → ∃ q : ℕ, q.Prime ∧ 3*k < q ∧ q < 4*k

private theorem step {m b q : ℕ} (hp : q.Prime) (hu : q < 4*m)
    (hl : 3*(b-1) < q) (next : Covers b) : Covers m := by
  intro k hk
  by_cases h : b ≤ k
  · exact next k h
  · exact ⟨q, hp, by omega, by omega⟩

/-- A prime strictly between three and four times any integer m at least two. -/
theorem window : ∀ m : ℕ, 2 ≤ m → ∃ q : ℕ, q.Prime ∧ 3*m < q ∧ q < 4*m := by
  change Covers 2
  apply step (b := 3) (q := 7) (by norm_num1) (by decide) (by decide)
  apply step (b := 4) (q := 11) (by norm_num1) (by decide) (by decide)
  apply step (b := 5) (q := 13) (by norm_num1) (by decide) (by decide)
  apply step (b := 7) (q := 19) (by norm_num1) (by decide) (by decide)
  apply step (b := 8) (q := 23) (by norm_num1) (by decide) (by decide)
  apply step (b := 11) (q := 31) (by norm_num1) (by decide) (by decide)
  apply step (b := 15) (q := 43) (by norm_num1) (by decide) (by decide)
  apply step (b := 20) (q := 59) (by norm_num1) (by decide) (by decide)
  apply step (b := 27) (q := 79) (by norm_num1) (by decide) (by decide)
  apply step (b := 36) (q := 107) (by norm_num1) (by decide) (by decide)
  apply step (b := 47) (q := 139) (by norm_num1) (by decide) (by decide)
  apply step (b := 61) (q := 181) (by norm_num1) (by decide) (by decide)
  apply step (b := 81) (q := 241) (by norm_num1) (by decide) (by decide)
  apply step (b := 106) (q := 317) (by norm_num1) (by decide) (by decide)
  apply step (b := 141) (q := 421) (by norm_num1) (by decide) (by decide)
  apply step (b := 188) (q := 563) (by norm_num1) (by decide) (by decide)
  apply step (b := 251) (q := 751) (by norm_num1) (by decide) (by decide)
  apply step (b := 333) (q := 997) (by norm_num1) (by decide) (by decide)
  apply step (b := 443) (q := 1327) (by norm_num1) (by decide) (by decide)
  apply step (b := 587) (q := 1759) (by norm_num1) (by decide) (by decide)
  apply step (b := 783) (q := 2347) (by norm_num1) (by decide) (by decide)
  apply step (b := 1041) (q := 3121) (by norm_num1) (by decide) (by decide)
  apply step (b := 1387) (q := 4159) (by norm_num1) (by decide) (by decide)
  apply step (b := 1844) (q := 5531) (by norm_num1) (by decide) (by decide)
  apply step (b := 2457) (q := 7369) (by norm_num1) (by decide) (by decide)
  apply step (b := 3273) (q := 9817) (by norm_num1) (by decide) (by decide)
  apply step (b := 4355) (q := 13063) (by norm_num1) (by decide) (by decide)
  apply step (b := 5807) (q := 17419) (by norm_num1) (by decide) (by decide)
  apply step (b := 7743) (q := 23227) (by norm_num1) (by decide) (by decide)
  apply step (b := 10324) (q := 30971) (by norm_num1) (by decide) (by decide)
  apply step (b := 13761) (q := 41281) (by norm_num1) (by decide) (by decide)
  apply step (b := 18341) (q := 55021) (by norm_num1) (by decide) (by decide)
  apply step (b := 24455) (q := 73363) (by norm_num1) (by decide) (by decide)
  apply step (b := 32605) (q := 97813) (by norm_num1) (by decide) (by decide)
  apply step (b := 43471) (q := 130411) (by norm_num1) (by decide) (by decide)
  apply step (b := 57956) (q := 173867) (by norm_num1) (by decide) (by decide)
  apply step (b := 77275) (q := 231823) (by norm_num1) (by decide) (by decide)
  apply step (b := 103031) (q := 309091) (by norm_num1) (by decide) (by decide)
  apply step (b := 137375) (q := 412123) (by norm_num1) (by decide) (by decide)
  apply step (b := 183161) (q := 549481) (by norm_num1) (by decide) (by decide)
  apply step (b := 244211) (q := 732631) (by norm_num1) (by decide) (by decide)
  apply step (b := 325608) (q := 976823) (by norm_num1) (by decide) (by decide)
  apply step (b := 434133) (q := 1302397) (by norm_num1) (by decide) (by decide)
  apply step (b := 578844) (q := 1736531) (by norm_num1) (by decide) (by decide)
  apply step (b := 771791) (q := 2315371) (by norm_num1) (by decide) (by decide)
  apply step (b := 1029038) (q := 3087113) (by norm_num1) (by decide) (by decide)
  apply step (b := 1372048) (q := 4116143) (by norm_num1) (by decide) (by decide)
  apply step (b := 1829394) (q := 5488181) (by norm_num1) (by decide) (by decide)
  apply step (b := 2439185) (q := 7317553) (by norm_num1) (by decide) (by decide)
  apply step (b := 3252243) (q := 9756727) (by norm_num1) (by decide) (by decide)
  apply step (b := 4336324) (q := 13008971) (by norm_num1) (by decide) (by decide)
  apply step (b := 5781764) (q := 17345291) (by norm_num1) (by decide) (by decide)
  apply step (b := 7709018) (q := 23127053) (by norm_num1) (by decide) (by decide)
  apply step (b := 10278688) (q := 30836063) (by norm_num1) (by decide) (by decide)
  apply step (b := 13704913) (q := 41114737) (by norm_num1) (by decide) (by decide)
  apply step (b := 18273215) (q := 54819643) (by norm_num1) (by decide) (by decide)
  apply step (b := 24364286) (q := 73092857) (by norm_num1) (by decide) (by decide)
  apply step (b := 32485711) (q := 97457131) (by norm_num1) (by decide) (by decide)
  apply step (b := 43314255) (q := 129942763) (by norm_num1) (by decide) (by decide)
  intro k hk
  obtain ⟨q, hq, hlo, hhi⟩ := large (3*k) (by omega)
  exact ⟨q, hq, hlo, by omega⟩

end AperyInterval

open Polynomial
namespace AperyExtra

noncomputable def recip (n : ℕ) : ℤ[X] := (AperyPolynomial.ap ℤ n).reverse

theorem recip_monic (n : ℕ) : (recip n).Monic := by
  rw [Monic, recip, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero]
  · simp [AperyPolynomial.ap_coeff]
  · simp [AperyPolynomial.ap_coeff]

theorem recip_degree (n : ℕ) : (recip n).natDegree = n := by
  have hc : (AperyPolynomial.ap ℤ n).coeff 0 ≠ 0 := by simp [AperyPolynomial.ap_coeff]
  rw [recip, reverse_natDegree, AperyPolynomial.ap_deg,
    natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero]

theorem recip_coeff (n k : ℕ) (hk : k ≤ n) :
    (recip n).coeff k = (((n.choose (n-k)) * ((n+(n-k)).choose (n-k)) : ℕ) : ℤ)^2 := by
  rw [recip, coeff_reverse, AperyPolynomial.ap_deg, revAt_le hk, AperyPolynomial.ap_coeff]
  push_cast
  rfl

end AperyExtra

open Polynomial
namespace AperyExtra

private theorem order_not_lt {p s t : ℕ} [hp : Fact p.Prime] (g h : ℤ[X])
    (gs : ¬(p : ℤ) ∣ g.coeff s) (gl : ∀ i < s, (p : ℤ) ∣ g.coeff i)
    (hl : ∀ i < t, (p : ℤ) ∣ h.coeff i) (hc : ¬(p : ℤ)^2 ∣ h.coeff 0)
    (d : (p : ℤ)^2 ∣ (g*h).coeff s) : ¬s < t := by
  intro hst
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self] at d
  have e : (p : ℤ)^2 ∣ ∑ i ∈ Finset.range s, g.coeff i * h.coeff (s-i) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_two]
    exact mul_dvd_mul (gl i (Finset.mem_range.mp hi)) (hl _ (by omega))
  have hcop : IsCoprime ((p:ℤ)^2) (g.coeff s) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr gs).pow_left
  exact hc (hcop.dvd_of_dvd_mul_left ((dvd_add_right e).mp d))

theorem equal_orders {p s t : ℕ} [Fact p.Prime] (g h : ℤ[X])
    (gs : ¬(p : ℤ) ∣ g.coeff s) (gl : ∀ i < s, (p : ℤ) ∣ g.coeff i)
    (ht : ¬(p : ℤ) ∣ h.coeff t) (hl : ∀ i < t, (p : ℤ) ∣ h.coeff i)
    (gc : ¬(p : ℤ)^2 ∣ g.coeff 0) (hc : ¬(p : ℤ)^2 ∣ h.coeff 0)
    (low : ∀ i < s+t, (p : ℤ)^2 ∣ (g*h).coeff i) : s=t := by
  have h₁ : ¬s<t := fun hst => order_not_lt g h gs gl hl hc (low s (by omega)) hst
  have h₂ : ¬t<s := fun hts => order_not_lt h g ht hl gl gc
    (by rw [mul_comm h g]; exact low t (by omega)) hts
  omega

theorem no_factor_of_low_divisibility {p m L : ℕ} [hp : Fact p.Prime] (hL : 2*m < L)
    (g h : ℤ[X]) (hm : (g*h).Monic)
    (dg : g.natDegree = m) (dh : h.natDegree = 2*m)
    (low : ∀ i < L, (p : ℤ)^2 ∣ (g*h).coeff i)
    (unit : ¬(p : ℤ)^3 ∣ (g*h).coeff 0) : False := by
  let φ := Int.castRingHom (ZMod p)
  let G := g.map φ
  let H := h.map φ
  let s := G.natTrailingDegree
  let t := H.natTrailingDegree
  have hnGH := (hm.map φ).ne_zero
  rw [Polynomial.map_mul] at hnGH
  have hnG : G ≠ 0 := left_ne_zero_of_mul hnGH
  have hnH : H ≠ 0 := right_ne_zero_of_mul hnGH
  have s_le : s ≤ m := ((natTrailingDegree_le_natDegree G).trans natDegree_map_le).trans_eq dg
  have t_le : t ≤ 2*m := ((natTrailingDegree_le_natDegree H).trans natDegree_map_le).trans_eq dh
  have hz (f : ℤ[X]) (i : ℕ) : (f.map φ).coeff i = 0 ↔ (p:ℤ) ∣ f.coeff i := by
    rw [coeff_map]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have sum_le : L ≤ s+t := by
    by_contra! contra
    have d := (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans (low _ contra)
    have hz' := (hz _ _).mpr d
    rw [Polynomial.map_mul] at hz'
    have nz := coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hnG hnH)
    rw [natTrailingDegree_mul hnG hnH] at nz
    exact nz hz'
  have gl (i) (hi : i<s) : (p : ℤ) ∣ g.coeff i :=
    (hz _ _).mp (coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hl (i) (hi : i<t) : (p : ℤ) ∣ h.coeff i :=
    (hz _ _).mp (coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hc : ¬(p : ℤ)^2 ∣ h.coeff 0 := by
    intro hc
    apply unit
    rw [show (g*h).coeff 0 = g.coeff 0 * h.coeff 0 by simp [coeff_mul], pow_succ' _ 2]
    exact mul_dvd_mul (gl 0 (by omega)) hc
  exact order_not_lt g h (by
    intro hs
    exact (coeff_natTrailingDegree_ne_zero.mpr hnG) ((hz _ _).mpr hs)) gl hl hc
      (low s (by omega)) (by omega)

end AperyExtra

namespace AperyExtra

private theorem carry_one {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : k < p)
    (ht : p ≤ n+k) : ((n+k).choose k).factorization p = 1 := by
  have hn0 : n+k ≠ 0 := by have := hp.pos; omega
  have hmax : n+k < p^2 := by have := hp.two_le; nlinarith
  rw [Nat.factorization_choose' (b := 2) hp (Nat.log_lt_of_lt_pow hn0 hmax),
      show Finset.Ico 1 2 = {1} by decide]
  have h1 : p^1 ≤ k % p^1 + n % p^1 := by
    rw [pow_one, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn, Nat.add_comm k n]
    exact ht
  rw [Finset.filter_singleton, if_pos h1, Finset.card_singleton]

theorem recip_tail_dvd {p n i : ℕ} (hp : p.Prime) (hn : n < p) (hi : i ≤ n)
    (ht : p ≤ n+(n-i)) :
    (p : ℤ)^2 ∣ (((n.choose (n-i)) * ((n+(n-i)).choose (n-i)) : ℕ) : ℤ)^2 := by
  apply pow_dvd_pow_of_dvd
  apply Int.natCast_dvd_natCast.mpr
  apply dvd_mul_of_dvd_right _ _
  have hnz := (Nat.choose_pos (Nat.le_add_left (n-i) n)).ne'
  have H := carry_one hp hn (show n-i < p by omega) ht
  have hz : p^1 ∣ (n+(n-i)).choose (n-i) :=
    (hp.pow_dvd_iff_le_factorization hnz).mpr (by omega)
  simpa using hz

theorem recip_const_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (ht : p ≤ n+n) :
    ¬(p : ℤ)^3 ∣ (((n.choose n) * ((n+n).choose n) : ℕ) : ℤ)^2 := by
  simp only [Nat.choose_self, one_mul]
  intro hd
  have h : p^3 ∣ ((n+n).choose n)^2 := by exact_mod_cast hd
  have hnz := (Nat.choose_pos (Nat.le_add_left n n)).ne'
  have h' := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hnz)).mp h
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, carry_one hp hn hn ht] at h'
  omega

end AperyExtra

open Polynomial
namespace AperyExtra

theorem no_aux_factor {m q : ℕ} (hq : q.Prime) (h₁ : 3*m<q) (h₂ : q≤4*m)
    (g h : ℤ[X]) (dg : g.natDegree=m)
    (dh : h.natDegree=2*m) (hf : recip (3*m)=g*h) : False := by
  let : Fact q.Prime := ⟨hq⟩
  apply no_factor_of_low_divisibility (p := q) (L := 6*m-q+1) (by omega) g h
    (hf ▸ recip_monic _) dg dh
  · intro i hi
    rw [←hf, recip_coeff _ _ (by omega)]
    exact recip_tail_dvd hq h₁ (by omega) (by omega)
  · rw [←hf, recip_coeff _ _ (Nat.zero_le _), Nat.sub_zero]
    exact recip_const_not_dvd hq h₁ (by omega)

theorem no_forward_factor {m q : ℕ} (hq : q.Prime) (h₁ : 3*m<q) (h₂ : q≤4*m)
    (g h : ℤ[X]) (dg : g.natDegree=m) (dh : h.natDegree=2*m)
    (hf : AperyPolynomial.ap ℤ (3*m)=g*h) : False := by
  have hc : g.coeff 0 * h.coeff 0 = 1 := by
    have H := congrArg (fun u : ℤ[X] => u.coeff 0) hf
    simpa [AperyPolynomial.ap_coeff, coeff_mul] using H.symm
  have d (f : ℤ[X]) (h₀ : f.coeff 0 ≠ 0) : f.reverse.natDegree=f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h₀), Nat.sub_zero]
  apply no_aux_factor hq h₁ h₂ g.reverse h.reverse
    ((d _ (left_ne_zero_of_mul_eq_one hc)).trans dg)
    ((d _ (right_ne_zero_of_mul_eq_one hc)).trans dh)
  rw [recip,hf,reverse_mul_of_domain]

end AperyExtra

open Polynomial
namespace AperyExtra
open AperyPolynomial

private abbrev red (m : ℕ) := Int.castRingHom (ZMod m)

private theorem common_lift {p : ℕ} [Fact p.Prime] (Q g h : ℤ[X]) (hm : Q.Monic)
    (hg : Q.map (red p) ∣ g.map (red p)) (hh : Q.map (red p) ∣ h.map (red p)) :
    Q.map (red (p^2)) ∣ (g*h).map (red (p^2)) := by
  let π := Polynomial.mapRingHom (red (p^2))
  let ψ := AdjoinRoot.mk (Q.map (red (p^2)))
  have hQ : ψ (π Q) = 0 := AdjoinRoot.mk_self
  have lift_one (f : ℤ[X]) (hf : Q.map (red p) ∣ f.map (red p)) :
      ∃ k, ψ (π f) = ψ (π (C (p : ℤ))) * ψ (π k) := by
    rw [←modByMonic_eq_zero_iff_dvd (hm.map _), ←map_modByMonic _ hm] at hf
    have hd : C (p : ℤ) ∣ f %ₘ Q := by
      apply (C_dvd_iff_dvd_coeff ..).mpr
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [red,coeff_map,eq_intCast,coeff_zero] using
        congrArg (fun z : (ZMod p)[X] => z.coeff i) hf
    obtain ⟨k,hk⟩ := hd
    have e := congrArg (fun t => ψ (π t)) (modByMonic_add_div f Q)
    rw [hk] at e
    exact ⟨k, by simpa only [map_add,map_mul,hQ,zero_mul,add_zero] using e.symm⟩
  obtain ⟨b,hb⟩ := lift_one g hg
  obtain ⟨c,hc⟩ := lift_one h hh
  have hc2 : π (C (p : ℤ)) ^ 2 = 0 := by
    have hz : (p:ZMod (p^2))^2 = 0 := by rw [←Nat.cast_pow, ZMod.natCast_self]
    change ((C (p:ℤ)).map (red (p^2)))^2=0
    simpa [red, ←C_pow] using congrArg (C : ZMod (p^2) →+* (ZMod (p^2))[X]) hz
  apply AdjoinRoot.mk_eq_zero.mp
  change ψ (π (g*h)) = 0
  rw [map_mul,map_mul,hb,hc]
  calc
    _ = ψ (π (C (p:ℤ)))^2 * (ψ (π b)*ψ (π c)) := by ring
    _ = 0 := by rw [←map_pow,hc2,map_zero,zero_mul]

theorem coprime_mixed {p : ℕ} [hp : Fact p.Prime] (a : ℕ) (g h : ℤ[X])
    (fac : ap ℤ (3*p^(a+1))=g*h)
    (tests : ∀ d : (ZMod p)[X], Irreducible d → d ∣ ap (ZMod p) 3 →
      ∃ Q : ℤ[X], Q.Monic ∧ Irreducible (Q.map (red p)) ∧
        Q.map (red p) ∣ d ∧
        ¬Q.map (red (p^2)) ∣ (expand ℤ p (ap ℤ 3)).map (red (p^2))) :
    IsCoprime (g.map (red p)) (h.map (red p)) := by
  have f := congrArg (Polynomial.map (red p)) fac
  rw [ap_map,Polynomial.map_mul,AperyPrime.ap_residue] at f
  have hn : (ap (ZMod p) 3) ≠ 0 := by
    intro hz
    have hc := congrArg (fun v : (ZMod p)[X] => v.coeff 0) hz
    simp [ap_coeff] at hc
  apply isCoprime_of_irreducible_dvd
  · rintro ⟨hzero,_⟩
    rw [hzero,zero_mul] at f
    exact pow_ne_zero _ hn f
  · intro d di dg dh
    have df := dg.trans (dvd_mul_right _ (h.map (red p)))
    rw [←f] at df
    have ds := di.prime.dvd_of_dvd_pow df
    obtain ⟨Q,hm,hi,Qd,ht⟩ := tests d di ds
    have base : Q.map (red p) ∣ (ap ℤ 3).map (red p) := by
      rw [ap_map]; exact Qd.trans ds
    apply AperyPrime.obstruction_propagates p Q (ap ℤ 3) hm hi base ht a
    rw [map_expand,ap_map,←AperyPrime.ap_dilate,←ap_map (red (p^2)),fac]
    exact common_lift Q g h hm (Qd.trans dg) (Qd.trans dh)

end AperyExtra

open Polynomial
namespace AperyExtra
open AperyPolynomial

private abbrev rZ (n : ℕ) := Int.castRingHom (ZMod n)
private noncomputable def lin (r : ℤ) : ℤ[X] := X-C r
private noncomputable def quad (b c : ℤ) : ℤ[X] := X^2+(C b*X+C c)

private theorem notreduce {p : ℕ} {B : Type*} [CommRing B] [Algebra (ZMod (p^2)) B]
    (Q : ℤ[X]) (t : B) (hz : aeval t (Q.map (rZ (p^2))) = 0)
    (hn : 1+144*t^p+900*(t^p)^2+400*(t^p)^3 ≠ 0) :
    ¬Q.map (rZ (p^2)) ∣ (expand ℤ p (ap ℤ 3)).map (rZ (p^2)) := by
  rintro ⟨k,hk⟩
  have e := congrArg (aeval t) hk
  rw [map_mul,hz,zero_mul,map_expand,ap_map,expand_eq_comp_X_pow,Polynomial.aeval_comp,
    map_pow,aeval_X,ap_three] at e
  exact hn (by simpa [map_ofNat] using e)

private theorem cover_two {p : ℕ} [hp : Fact p.Prime] (r b c : ℤ)
    (h400 : (400 : ZMod p) ≠ 0)
    (h0 : (400 : ZMod p)*(-r)*c=1) (h1 : (400 : ZMod p)*(c-r*b)=144)
    (h2 : (400 : ZMod p)*(b-r)=900)
    (hquad : ∀ x : ZMod p, x^2 + (b*x+c) ≠ 0)
    (hlinTest : ¬(lin r).map (rZ (p^2)) ∣ (expand ℤ p (ap ℤ 3)).map (rZ (p^2)))
    (hquadTest : ¬(quad b c).map (rZ (p^2)) ∣ (expand ℤ p (ap ℤ 3)).map (rZ (p^2)))
    (a : ℕ) (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1))=g*h) :
    IsCoprime (g.map (rZ p)) (h.map (rZ p)) := by
  have m₁ : (lin r).Monic := monic_X_sub_C _
  have m₂ : (quad b c).Monic := by unfold quad; apply monic_X_pow_add; compute_degree; norm_num
  have i₁ : Irreducible ((lin r).map (rZ p)) := by
    simp only [lin, Polynomial.map_sub, map_X, map_C]; exact irreducible_X_sub_C _
  have i₂ : Irreducible ((quad b c).map (rZ p)) := by
    have hd : ((quad b c).map (rZ p)).natDegree = 2 := by
      rw [m₂.natDegree_map]; unfold quad; compute_degree <;> norm_num
    apply ((m₂.map _).irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro x hx
    have z := (mem_roots (m₂.map (rZ p)).ne_zero).mp hx
    exact hquad x (by simpa [Polynomial.IsRoot,quad,rZ] using z)
  have E : ap (ZMod p) 3 =
      C (400 : ZMod p)*((lin r).map (rZ p))*((quad b c).map (rZ p)) := by
    rw [ap_three]
    calc
      _ = C ((400:ZMod p)*(-r)*c) + C ((400:ZMod p)*(c-r*b))*X +
          C ((400:ZMod p)*(b-r))*X^2 + C (400:ZMod p)*X^3 := by rw [h0,h1,h2]; simp [C_ofNat]
      _ = _ := by simp [lin,quad,rZ]; ring
  apply coprime_mixed a g h fac
  intro d di dh
  rw [E] at dh
  rcases di.prime.dvd_mul.mp dh with dl | dq
  · rcases di.prime.dvd_mul.mp dl with du | dl
    · exact (di.not_isUnit (isUnit_of_dvd_unit du (h400.isUnit.map C))).elim
    · exact ⟨lin r,m₁,i₁,(di.associated_of_dvd i₁ dl).symm.dvd,hlinTest⟩
  · exact ⟨quad b c,m₂,i₂,(di.associated_of_dvd i₂ dq).symm.dvd,hquadTest⟩

def seedAtPower {R : Type*} [CommRing R] (p : ℕ) (t : R) : R :=
  1+144*t^p+900*(t^p)^2+400*(t^p)^3

abbrev mixedRoot (p : ℕ) (b c : ℤ) :
    QuadraticAlgebra (ZMod (p^2)) (-c) (-b) := QuadraticAlgebra.omega

theorem coprime_of_linear_quadratic {p : ℕ} [Fact p.Prime] (r b c : ℤ)
    (h400 : (400 : ZMod p) ≠ 0)
    (h0 : (400 : ZMod p)*(-r)*c=1) (h1 : (400 : ZMod p)*(c-r*b)=144)
    (h2 : (400 : ZMod p)*(b-r)=900) (hq : ∀ x : ZMod p, x^2+(b*x+c)≠0)
    (hl : seedAtPower p (r : ZMod (p^2)) ≠ 0)
    (hw : seedAtPower p (mixedRoot p b c) ≠ 0)
    (a : ℕ) (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1))=g*h) :
    IsCoprime (g.map (rZ p)) (h.map (rZ p)) := by
  apply cover_two r b c h400 h0 h1 h2 hq _ _ a g h fac
  · apply notreduce _ (r : ZMod (p^2)) _ hl
    simp [lin,rZ]
  · apply notreduce _ (mixedRoot p b c) _ hw
    simp [quad,rZ,mixedRoot,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]

end AperyExtra

open Polynomial
namespace AperyExtra
open AperyPolynomial

private abbrev iz (n : ℕ) := Int.castRingHom (ZMod n)

private theorem ap_nonzero (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    ap R n ≠ 0 := by
  intro h
  have := congrArg (fun f : R[X] => f.coeff 0) h
  simp [ap_coeff] at this

theorem degree_of_coprime (p a : ℕ) [hp : Fact p.Prime]
    (hd : (ap (ZMod p) 3).natDegree = 3)
    (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1)) = g*h)
    (co : IsCoprime (g.map (iz p)) (h.map (iz p))) : p^(a+1) ∣ g.natDegree := by
  classical
  let m := p^(a+1)
  let G := g.map (iz p)
  let H := h.map (iz p)
  have prod : G*H = ap (ZMod p) 3 ^ m := by
    have z := congrArg (Polynomial.map (iz p)) fac
    rw [ap_map, Polynomial.map_mul, AperyPrime.ap_residue] at z
    exact z.symm
  have pn : G*H ≠ 0 := prod ▸ pow_ne_zero _ (ap_nonzero _ _)
  have gn := left_ne_zero_of_mul pn
  have hn := right_ne_zero_of_mul pn
  obtain ⟨d,he⟩ := exists_associated_pow_of_mul_eq_pow' co prod
  have degG : G.natDegree = g.natDegree := by
    have all := congrArg Polynomial.natDegree prod
    rw [natDegree_mul gn hn, natDegree_pow, hd] at all
    have sz := congrArg Polynomial.natDegree fac
    have gz : g ≠ 0 := fun z => gn (by simp [G,z])
    have hz : h ≠ 0 := fun z => hn (by simp [H,z])
    rw [ap_deg,natDegree_mul gz hz] at sz
    have bg : G.natDegree ≤ g.natDegree := natDegree_map_le
    have bh : H.natDegree ≤ h.natDegree := natDegree_map_le
    change 3*m = _ at sz
    omega
  have de : (d^m).natDegree = G.natDegree := le_antisymm
    (natDegree_le_of_dvd he.dvd gn)
    (natDegree_le_of_dvd he.symm.dvd (he.ne_zero_iff.mpr gn))
  rw [←degG,←de,natDegree_pow]
  exact dvd_mul_right _ _

end AperyExtra

open Polynomial
namespace AperyExtra
open AperyPolynomial

theorem family_of_coprime (p a : ℕ) [hp : Fact p.Prime]
    (hd : (ap (ZMod p) 3).natDegree = 3)
    (hc : ∀ g h : ℤ[X], ap ℤ (3*p^(a+1)) = g*h →
      IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p)))) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  let m := p^(a+1)
  let P := ap ℤ (3*m)
  have hm : 2 ≤ m := by
    exact hp.out.two_le.trans (Nat.le_self_pow (by omega : a + 1 ≠ 0) p)
  obtain ⟨q,hq,hlo,hhi⟩ := AperyInterval.window m hm
  have pne : P ≠ 0 := by
    intro h
    have he := congrArg (fun t : ℤ[X] => t.coeff 0) h
    simp [P,ap_coeff] at he
  have primal : Irreducible P := by
    constructor
    · intro u
      have hu := natDegree_eq_zero_of_isUnit u
      rw [show P.natDegree = 3*m from ap_deg _] at hu
      omega
    · intro g h fac
      have gz : g ≠ 0 := by rintro rfl; simp [pne] at fac
      have hz : h ≠ 0 := by rintro rfl; simp [pne] at fac
      have hlc : g.natDegree + h.natDegree = 3*m := by
        rw [←natDegree_mul gz hz,←fac]; exact ap_deg _
      have scalar (t s : ℤ[X]) (f : P = t*s) (dt : t.natDegree = 0) : IsUnit t := by
        have e := eq_C_of_natDegree_eq_zero dt
        have d : C (t.coeff 0) ∣ P := by rw [f,←e]; exact dvd_mul_right _ _
        exact e ▸ (isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive (3*m)) _ d).map C
      by_cases g0 : g.natDegree=0
      · exact Or.inl (scalar g h fac g0)
      by_cases h0 : h.natDegree=0
      · exact Or.inr (scalar h g (fac.trans (mul_comm _ _)) h0)
      obtain ⟨k,hk⟩ := degree_of_coprime p a hd g h fac (hc g h fac)
      change g.natDegree = m*k at hk
      have kpos : 0 < k := by
        by_contra! hz
        have z : k = 0 := by omega
        simp [z,g0] at hk
      have klt : k < 3 := by
        by_contra! hh
        have h := Nat.mul_le_mul_left m hh
        rw [← hk,mul_comm m 3] at h
        omega
      have cases : k=1 ∨ k=2 := by omega
      exfalso
      rcases cases with rfl | rfl
      · rw [mul_one] at hk
        exact no_forward_factor hq hlo hhi.le g h hk (by omega) fac
      · exact no_forward_factor hq hlo hhi.le h g (by omega) (by omega) (fac.trans (mul_comm _ _))
  have result := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive (3*m))).mp primal
  rw [ap_map] at result
  simpa only [OMA.S_oeis_a005259.aperyPoly, ap, C_mul_X_pow_eq_monomial, mul_pow, m] using result

end AperyExtra

namespace AperyExtra

private def scan (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => test lo
  | depth+1, lo => scan test depth lo && scan test depth (lo+2^depth)

private theorem scan_sound (test : ℕ → Bool) (d l x : ℕ)
    (ok : scan test d l = true) (lower : l ≤ x) (upper : x < l+2^d) : test x=true := by
  induction d generalizing l with
  | zero =>
    have e : x=l := by simp at upper; omega
    simpa [scan,e] using ok
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at ok
    rw [pow_succ] at upper
    by_cases h : x < l+2^d
    · exact ih l ok.1 lower h
    · exact ih (l+2^d) ok.2 (by omega) (by omega)

def quadRootTest (p b c : ℕ) : Bool :=
  decide (p ≤ 2^(p.log2+1)) && scan (fun x => ((x+b)*x+c)%p != 0) (p.log2+1) 0

theorem quadRootTest_sound (p b c : ℕ) [NeZero p] (ok : quadRootTest p b c=true)
    (x : ZMod p) : x^2 + ((b : ZMod p)*x+c) ≠ 0 := by
  rw [quadRootTest, Bool.and_eq_true] at ok
  obtain ⟨hbound,hscan⟩ := ok
  have h := scan_sound _ _ _ x.val hscan (Nat.zero_le _) (by
    simpa using x.val_lt.trans_le (of_decide_eq_true hbound))
  have hnonzero : ((x.val+b)*x.val+c)%p ≠ 0 := by simpa using h
  intro hzero
  apply hnonzero
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination hzero

end AperyExtra

namespace AperyExtra

private abbrev Quad (p b c : ℕ) :=
  QuadraticAlgebra (ZMod (p^2)) (-(c : ZMod (p^2))) (-(b : ZMod (p^2)))

private def quadLoop {p b c : ℕ} (w : Quad p b c) (e : ℕ) (y : Quad p b c) :
    List (Bool × ℕ × ℕ) → Bool
  | [] => decide (e = p) && decide (1 + 144*y + 900*y^2 + 400*y^3 ≠ 0)
  | (bit, u, v) :: tail =>
    let next : Quad p b c := ⟨u,v⟩
    decide ((if bit then y*y*w else y*y) = next) &&
      quadLoop w (if bit then 2*e+1 else 2*e) next tail

/-- Each row gives the next exponent bit and the two coordinates after squaring
    and, for a set bit, multiplying by the generator. The final exponent must equal p. -/
def quadPass (p b c : ℕ) (steps : List (Bool × ℕ × ℕ)) : Bool :=
  let w : Quad p b c := ⟨0,1⟩
  quadLoop w 1 w steps

private theorem quadLoop_sound {p b c : ℕ} (w : Quad p b c) (steps : List (Bool × ℕ × ℕ))
    (e : ℕ) (y : Quad p b c) (hy : w^e = y) (ok : quadLoop w e y steps = true) :
    1 + 144*w^p + 900*(w^p)^2 + 400*(w^p)^3 ≠ 0 := by
  induction steps generalizing e y with
  | nil =>
    simp only [quadLoop,Bool.and_eq_true,decide_eq_true_eq] at ok
    have how : w^p = y := (congrArg (fun n : ℕ => w^n) ok.1.symm).trans hy
    rw [how]
    exact ok.2
  | cons row tail ih =>
    rcases row with ⟨bit,u,v⟩
    simp only [quadLoop,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply ih _ _ _ ok.2
    cases bit <;> simpa [two_mul,pow_add,hy,mul_assoc] using ok.1

theorem quadPass_sound (p b c : ℕ) (steps : List (Bool × ℕ × ℕ))
    (h : quadPass p b c steps = true) :
    let W : QuadraticAlgebra (ZMod (p^2)) (-(c : ZMod (p^2))) (-(b : ZMod (p^2))) := ⟨0,1⟩
    1 + 144*W^p + 900*(W^p)^2 + 400*(W^p)^3 ≠ 0 := by
  exact quadLoop_sound _ steps 1 _ (pow_one _) h

end AperyExtra

open Polynomial
namespace AperyExtra
open AperyPolynomial

private def mixedScalars (p r b c : ℕ) : Prop :=
  p.Prime ∧ (400 : ZMod p) ≠ 0 ∧
  (400 : ZMod p)*(-(r : ZMod p))*c=1 ∧
  (400 : ZMod p)*((c : ZMod p)-r*b)=144 ∧
  (400 : ZMod p)*((b : ZMod p)-r)=900 ∧ seedAtPower p (r : ZMod (p^2)) ≠ 0

private instance (p r b c : ℕ) : Decidable (mixedScalars p r b c) := by
  unfold mixedScalars
  infer_instance

private def mixedCheck (p r b c : ℕ) (trace : List (Bool × ℕ × ℕ)) : Bool :=
  decide (mixedScalars p r b c) && quadRootTest p b c && quadPass p b c trace

private theorem mixedRow_family {p r b c : ℕ} {trace : List (Bool × ℕ × ℕ)}
    (check : mixedCheck p r b c trace = true) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  rw [mixedCheck, Bool.and_eq_true, Bool.and_eq_true] at check
  obtain ⟨⟨s, roots⟩, traceOK⟩ := check
  obtain ⟨hp,hc,h0,h1,h2,hl⟩ := of_decide_eq_true s
  let : Fact p.Prime := ⟨hp⟩
  have degree : (ap (ZMod p) 3).natDegree=3 := by
    rw [ap_three]
    compute_degree <;> simp_all
  apply family_of_coprime p a degree
  apply coprime_of_linear_quadratic (p:=p) (r:ℤ) (b:ℤ) (c:ℤ) hc
  · simpa only [Int.cast_natCast] using h0
  · simpa only [Int.cast_natCast] using h1
  · simpa only [Int.cast_natCast] using h2
  · simpa only [Int.cast_natCast] using quadRootTest_sound p b c roots
  · simpa only [Int.cast_natCast] using hl
  · let goalAt (c' b' : ZMod (p^2)) : Prop :=
      seedAtPower p (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^2)) (-c') (-b')) ≠ 0
    change goalAt ((c : ℤ) : ZMod (p^2)) ((b : ℤ) : ZMod (p^2))
    rw [Int.cast_natCast,Int.cast_natCast]
    exact quadPass_sound p b c trace traceOK

def mixedPrimes : List ℕ := [7,19,29,31,41,53,59,73,83,97,101,103,107,113,127,131,137,139,151,157,163,167,191,193,197,223,229,239,251,257,269,277,293,311,331,337,347,367,373,389,401,409,419,433,439,443,457,479,509,541,569,593,599,607,643,683,701,709,719,727,751,809,811,827,829,859,877,907,929,937,953,967,971,977,991]

set_option maxRecDepth 6000 in
private theorem mixed7 : mixedCheck 7 6 3 1 [(true,3,8),(true,46,34)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed19 : mixedCheck 19 12 0 11 [(false,350,0),(false,121,0),(true,0,201),(true,0,341)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed29 : mixedCheck 29 15 10 10 [(true,100,90),(true,91,576),(false,697,533),(true,135,695)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed31 : mixedCheck 31 28 7 24 [(true,168,25),(true,461,425),(true,410,731),(true,923,836)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed41 : mixedCheck 41 18 10 18 [(false,1663,1671),(true,1434,1562),(false,1107,1226),(false,327,291),(true,1179,409)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed53 : mixedCheck 53 17 6 43 [(true,258,2802),(false,2659,1712),(true,1194,483),(false,985,862),(true,2273,1483)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed59 : mixedCheck 59 8 25 21 [(true,525,604),(true,405,3145),(false,163,49),(true,2606,1794),(true,860,3421)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed73 : mixedCheck 73 27 11 55 [(false,5274,5318),(false,1699,5208),(true,3750,3786),(false,2091,4784),(false,4840,1024),(true,3420,4087)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed83 : mixedCheck 83 77 17 71 [(false,6818,6872),(true,5204,6338),(false,967,2373),(false,4919,1659),(true,762,2446),(true,647,4896)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed97 : mixedCheck 97 66 44 6 [(true,264,1930),(false,808,2639),(false,3086,4535),(false,3173,4329),(false,5812,3483),(true,9268,290)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed101 : mixedCheck 101 98 75 42 [(true,3150,5583),(false,6924,945),(false,9304,1368),(true,6277,6650),(false,6542,3550),(true,4672,2827)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed103 : mixedCheck 103 82 7 47 [(true,329,2),(false,1963,1288),(false,8084,442),(true,1733,6063),(true,5055,4398),(true,6997,720)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed107 : mixedCheck 107 47 76 97 [(true,7372,5679),(false,6111,7586),(true,8976,1809),(false,6280,3875),(true,9496,10479),(true,4204,2032)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed113 : mixedCheck 113 111 85 88 [(true,7480,7137),(true,10656,5666),(false,11172,7013),(false,5518,6925),(false,2683,8811),(true,2740,5084)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed127 : mixedCheck 127 120 27 106 [(true,2862,623),(true,2571,2637),(true,2328,1138),(true,4056,11788),(true,6743,4862),(true,481,15366)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed131 : mixedCheck 131 53 88 6 [(false,17155,17073),(false,5055,6024),(false,7608,8248),(false,12133,4512),(false,5765,6935),(true,8081,1068),(true,1877,13099)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed137 : mixedCheck 137 26 131 80 [(false,18689,18638),(false,3657,6380),(false,4545,86),(true,11987,3786),(false,18618,16009),(false,6693,12276),(true,16446,13288)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed139 : mixedCheck 139 2 39 45 [(false,19276,19282),(false,10864,2154),(false,9334,18212),(true,2202,9367),(false,11183,18730),(true,17573,1502),(true,7189,11675)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed151 : mixedCheck 151 40 80 126 [(false,22675,22721),(false,7511,9782),(true,14544,4976),(false,8512,14736),(true,21506,700),(true,19360,16561),(true,22268,12834)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed157 : mixedCheck 157 153 116 89 [(false,24560,24533),(false,18138,12639),(true,22826,21680),(true,4605,11022),(true,13279,14100),(false,15002,14327),(true,18096,8477)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed163 : mixedCheck 163 33 76 109 [(false,26460,26493),(true,24964,1040),(false,17654,12180),(false,22526,17477),(false,4015,7965),(true,7089,13746),(true,19158,25264)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed167 : mixedCheck 167 72 116 156 [(false,27733,27773),(true,16432,10501),(false,10927,27446),(false,13798,16590),(true,21416,3533),(true,11336,13680),(true,18755,17868)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed191 : mixedCheck 191 108 158 73 [(false,36408,36323),(true,20886,6736),(true,338,1515),(true,18191,15999),(true,24803,34097),(true,2384,3500),(true,25818,11077)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed193 : mixedCheck 193 57 11 141 [(true,1551,37229),(false,2514,8058),(false,22754,30532),(false,15079,32004),(false,19435,18394),(false,19361,19713),(true,13692,5789)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed197 : mixedCheck 197 152 105 27 [(true,2835,10998),(false,7813,12663),(false,36089,5571),(false,15511,11014),(true,14986,2175),(false,24866,29555),(true,38310,9258)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed223 : mixedCheck 223 166 1 95 [(true,95,49635),(false,14998,23033),(true,36744,46448),(true,12693,36209),(true,34273,45931),(true,34643,25280),(true,7135,40585)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed229 : mixedCheck 229 180 125 95 [(true,11875,15530),(true,23093,26135),(false,40710,27439),(false,13843,926),(true,38473,21190),(false,783,3117),(true,8119,23586)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed239 : mixedCheck 239 123 185 232 [(true,42920,33993),(true,10070,47469),(false,25856,20968),(true,25869,41871),(true,31843,19210),(true,45197,20943),(true,11765,2867)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed251 : mixedCheck 251 91 156 50 [(true,7800,24286),(true,53569,30823),(true,29065,59046),(true,40439,7308),(false,12950,14502),(true,37572,41450),(true,9884,32127)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed257 : mixedCheck 257 102 40 102 [(false,65947,66009),(false,45351,10209),(false,48674,35378),(false,22667,20442),(false,45711,56028),(false,29344,44161),(false,48930,33108),(true,44421,513)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed269 : mixedCheck 269 112 47 35 [(false,72326,72314),(false,68632,44189),(false,14452,43845),(false,14213,31581),(true,18496,62860),(true,46182,43901),(false,16702,1341),(true,11251,9683)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed277 : mixedCheck 277 38 248 95 [(false,76634,76481),(false,74278,63199),(false,18347,18453),(true,36409,60306),(false,9082,55557),(true,27552,51314),(false,57960,22357),(true,55152,19943)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed293 : mixedCheck 293 257 186 184 [(false,85665,85663),(false,21018,72267),(true,414,41721),(false,52989,66098),(false,66688,511),(true,1100,57757),(false,82281,10135),(true,22375,19044)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed311 : mixedCheck 311 57 137 109 [(false,96612,96584),(false,93922,69980),(true,55794,45406),(true,38253,26510),(false,1100,77161),(true,30631,7565),(true,94854,35370),(true,88809,46960)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed331 : mixedCheck 331 126 211 252 [(false,109309,109350),(true,29842,92245),(false,97192,42213),(false,76471,95735),(true,63622,17575),(false,51372,36997),(true,86417,14753),(true,91476,12908)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed337 : mixedCheck 337 164 82 211 [(false,113358,113487),(true,10964,1996),(false,63656,92924),(true,5178,90402),(false,5447,101827),(false,103198,41048),(false,101704,47286),(true,12387,11120)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed347 : mixedCheck 347 63 152 249 [(false,120160,120257),(true,85943,43519),(false,102391,62810),(true,93588,55657),(true,24685,76387),(false,66800,80980),(true,100658,3388),(true,13381,111386)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed367 : mixedCheck 367 248 342 10 [(false,134679,134347),(true,56839,73971),(true,6465,21754),(false,110179,41942),(true,103279,43033),(true,131859,28798),(true,130594,14646),(true,130677,15046)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed373 : mixedCheck 373 234 143 146 [(false,138983,138986),(true,111750,47866),(true,23115,109445),(true,18992,108303),(false,105459,20261),(true,4165,15888),(false,104260,50877),(true,11793,48116)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed389 : mixedCheck 389 28 322 365 [(true,117530,103319),(false,45596,90070),(false,135958,144390),(false,134119,58800),(false,15788,58708),(true,30466,29557),(false,9939,40836),(true,66586,29952)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed401 : mixedCheck 401 122 24 378 [(true,9072,198),(false,106453,78800),(false,90663,89643),(true,72312,158918),(false,104319,37095),(false,6933,125658),(false,121294,134149),(true,22031,47718)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed409 : mixedCheck 409 188 88 168 [(true,14784,7576),(false,18704,72135),(false,137789,163166),(true,30274,59060),(true,164334,104010),(false,1815,153695),(false,158171,28967),(true,86211,34355)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed419 : mixedCheck 419 231 338 379 [(true,128102,113865),(false,81173,155855),(true,146358,55265),(false,165509,39544),(false,62111,165083),(false,51642,7677),(true,43511,100447),(true,114887,68715)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed433 : mixedCheck 433 172 66 129 [(true,8514,4227),(false,8478,30476),(true,118299,66999),(true,119713,108029),(false,52944,49428),(false,84180,34644),(false,185500,151485),(true,155381,169735)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed439 : mixedCheck 439 126 238 31 [(true,7378,56613),(false,65226,187153),(true,3847,131735),(true,173357,125202),(false,118865,12076),(true,53025,118668),(true,134642,156544),(true,9859,143552)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed443 : mixedCheck 443 279 392 160 [(true,62720,153504),(false,117298,75444),(true,145741,9688),(true,44831,13901),(true,87517,80702),(false,172090,33829),(true,98926,43420),(true,130293,45185)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed457 : mixedCheck 457 78 423 328 [(true,138744,178601),(true,68843,141136),(false,14380,28504),(false,20585,205914),(true,58232,155774),(false,199645,53503),(false,123515,167939),(true,36594,30618)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed479 : mixedCheck 479 427 70 269 [(true,18830,4631),(true,96818,130209),(false,11809,225687),(true,160161,154899),(true,102333,129199),(true,227384,111699),(true,219217,202306),(true,209732,185851)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed509 : mixedCheck 509 307 182 373 [(true,67886,32751),(true,102420,105136),(true,52303,244593),(true,128758,162183),(true,107711,159797),(true,97828,211167),(false,152260,95135),(true,14579,27994)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed541 : mixedCheck 541 179 46 141 [(false,292540,292635),(false,14206,208317),(false,42385,35973),(false,31754,10841),(true,30980,57617),(true,268459,5844),(true,114847,134342),(false,203752,196061),(true,166041,201251)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed569 : mixedCheck 569 541 401 471 [(false,323290,323360),(false,244644,1219),(false,311927,247950),(true,224298,80330),(true,94592,208319),(true,200348,89846),(false,280771,97361),(false,246630,8144),(true,174851,100712)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed593 : mixedCheck 593 521 375 563 [(false,351086,351274),(false,266119,83576),(true,273891,208412),(false,230822,47719),(true,251304,178580),(false,175259,64029),(false,136039,256368),(false,127920,336667),(true,76122,235420)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed599 : mixedCheck 599 574 127 36 [(false,358765,358674),(false,138254,113567),(true,332778,180260),(false,95667,212738),(true,194261,353542),(false,100004,347000),(true,62284,36737),(true,310760,102928),(true,141237,158734)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed607 : mixedCheck 607 559 106 84 [(false,368365,368343),(false,168579,300588),(true,303127,190562),(false,75183,186910),(true,3727,261093),(true,335780,83654),(true,259821,83609),(true,119055,340076),(true,46633,199095)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed643 : mixedCheck 643 419 582 470 [(false,412979,412867),(true,266289,350535),(false,113994,334192),(false,41015,129836),(false,39106,63320),(false,5259,84672),(false,230456,100982),(true,80071,214500),(true,14207,322785)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed683 : mixedCheck 683 236 409 276 [(false,466213,466080),(true,71242,238548),(false,249201,164655),(true,73579,173902),(false,241063,66314),(true,417517,462058),(false,321512,88491),(true,161972,135052),(true,7104,172115)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed701 : mixedCheck 701 42 570 555 [(false,490846,490831),(true,393654,86211),(false,172669,424424),(true,381267,364833),(true,306504,412780),(true,223872,435725),(true,6287,251388),(false,477755,200039),(true,453678,14019)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed709 : mixedCheck 709 139 673 640 [(false,502041,502008),(true,229047,484310),(true,81527,287479),(false,187700,359322),(false,104999,447418),(false,476700,298915),(true,99920,414351),(false,178437,167312),(true,377224,85079)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed719 : mixedCheck 719 247 429 673 [(false,516288,516532),(true,70602,374070),(true,357090,90334),(false,274601,173727),(false,130936,187308),(true,325943,499237),(true,55047,253124),(true,234232,382935),(true,256973,268186)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed727 : mixedCheck 727 580 37 610 [(false,527919,528492),(true,191756,269520),(true,457200,85742),(false,1488,148683),(true,325772,281067),(false,453770,137940),(true,406167,58101),(true,175086,301148),(true,128642,351867)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed751 : mixedCheck 751 408 598 390 [(false,563611,563403),(true,145730,406240),(true,42720,197685),(true,63752,372481),(false,206021,145059),(true,196574,332180),(true,428034,519339),(true,425937,399961),(true,300553,440085)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed809 : mixedCheck 809 716 516 520 [(true,268320,265736),(false,616990,492306),(false,366861,248955),(true,90578,164076),(false,108681,418385),(true,636584,590489),(false,20151,467649),(false,499066,86925),(true,426636,566299)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed811 : mixedCheck 811 758 152 249 [(true,37848,22855),(false,192733,318286),(false,175383,622985),(true,58789,596577),(false,591078,553379),(true,651255,163491),(false,98344,60661),(true,327737,470514),(true,166103,469568)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed827 : mixedCheck 827 765 147 248 [(true,36456,21361),(false,510834,164529),(false,167238,241227),(true,15082,441480),(true,552560,126650),(true,467549,494064),(false,337755,447816),(true,624051,598398),(true,386062,492064)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed829 : mixedCheck 829 739 534 155 [(true,82770,285001),(false,147032,529569),(false,603464,264517),(true,292279,279016),(true,311436,676503),(true,389590,2373),(true,164009,67033),(false,28550,31953),(true,486089,582786)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed859 : mixedCheck 859 609 826 485 [(true,400610,681791),(false,315666,9824),(true,321020,728149),(false,713312,433667),(true,222405,308378),(true,175965,285678),(false,476582,531337),(true,347416,538401),(true,177846,677750)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed877 : mixedCheck 877 459 242 857 [(true,207394,57707),(false,331913,564701),(true,718342,744663),(true,117424,79749),(false,621610,426370),(true,525843,196915),(true,105489,388609),(false,488240,27638),(true,246195,222757)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed907 : mixedCheck 907 198 427 667 [(true,284809,181662),(true,379771,662426),(false,720556,685647),(false,337838,542542),(false,95402,10269),(true,18884,134215),(false,263017,820774),(true,680066,702371),(true,520191,623108)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed929 : mixedCheck 929 10 709 736 [(true,521824,501945),(true,66885,608090),(false,646814,601059),(true,637313,469251),(false,191997,224981),(false,792910,851452),(false,728622,103779),(false,782278,739906),(true,675603,644725)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed937 : mixedCheck 937 783 551 151 [(true,83201,303450),(true,808545,798123),(false,51691,413415),(true,704036,162921),(false,629638,267109),(true,192092,151315),(false,740263,316482),(false,343100,6913),(true,188723,680261)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed953 : mixedCheck 953 566 330 831 [(true,274230,108069),(true,887682,186943),(false,237134,158719),(true,470905,821387),(true,133170,619558),(true,186893,326251),(false,625494,750323),(false,329913,324659),(true,448533,29542)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed967 : mixedCheck 967 521 765 84 [(true,64260,585141),(true,769955,743686),(true,695244,297823),(false,456607,222490),(false,390364,210997),(false,845728,347687),(true,722077,34848),(true,21482,126293),(true,310609,213706)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed971 : mixedCheck 971 404 649 842 [(true,546458,420359),(true,734360,307032),(true,689518,713675),(false,875160,35866),(false,377098,285120),(true,899605,855026),(false,572402,236437),(true,327468,894824),(true,24597,231097)] = true := rfl

set_option maxRecDepth 6000 in
private theorem mixed977 : mixedCheck 977 549 307 812 [(true,249284,93437),(true,561292,24160),(true,334675,375161),(false,93642,601686),(true,721991,418698),(false,166370,549112),(false,651771,608707),(false,297705,579376),(true,189231,249134)] = true := rfl

set_option maxRecDepth 24000 in
private theorem mixed991 : mixedCheck 991 308 558 461 [(true,257238,310903),(true,736390,636584),(true,159531,743891),(false,625356,17189),(true,726759,828761),(true,779000,479967),(true,536664,181069),(true,778461,431805),(true,530618,396399)] = true := rfl

/-- The linear and quadratic residues both survive their first Frobenius test
    for each of these primes, so every positive exponent is certified. -/
theorem certified_mixed (p : ℕ) (hp : p ∈ mixedPrimes) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  simp only [mixedPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mixedRow_family mixed7 a
  · exact mixedRow_family mixed19 a
  · exact mixedRow_family mixed29 a
  · exact mixedRow_family mixed31 a
  · exact mixedRow_family mixed41 a
  · exact mixedRow_family mixed53 a
  · exact mixedRow_family mixed59 a
  · exact mixedRow_family mixed73 a
  · exact mixedRow_family mixed83 a
  · exact mixedRow_family mixed97 a
  · exact mixedRow_family mixed101 a
  · exact mixedRow_family mixed103 a
  · exact mixedRow_family mixed107 a
  · exact mixedRow_family mixed113 a
  · exact mixedRow_family mixed127 a
  · exact mixedRow_family mixed131 a
  · exact mixedRow_family mixed137 a
  · exact mixedRow_family mixed139 a
  · exact mixedRow_family mixed151 a
  · exact mixedRow_family mixed157 a
  · exact mixedRow_family mixed163 a
  · exact mixedRow_family mixed167 a
  · exact mixedRow_family mixed191 a
  · exact mixedRow_family mixed193 a
  · exact mixedRow_family mixed197 a
  · exact mixedRow_family mixed223 a
  · exact mixedRow_family mixed229 a
  · exact mixedRow_family mixed239 a
  · exact mixedRow_family mixed251 a
  · exact mixedRow_family mixed257 a
  · exact mixedRow_family mixed269 a
  · exact mixedRow_family mixed277 a
  · exact mixedRow_family mixed293 a
  · exact mixedRow_family mixed311 a
  · exact mixedRow_family mixed331 a
  · exact mixedRow_family mixed337 a
  · exact mixedRow_family mixed347 a
  · exact mixedRow_family mixed367 a
  · exact mixedRow_family mixed373 a
  · exact mixedRow_family mixed389 a
  · exact mixedRow_family mixed401 a
  · exact mixedRow_family mixed409 a
  · exact mixedRow_family mixed419 a
  · exact mixedRow_family mixed433 a
  · exact mixedRow_family mixed439 a
  · exact mixedRow_family mixed443 a
  · exact mixedRow_family mixed457 a
  · exact mixedRow_family mixed479 a
  · exact mixedRow_family mixed509 a
  · exact mixedRow_family mixed541 a
  · exact mixedRow_family mixed569 a
  · exact mixedRow_family mixed593 a
  · exact mixedRow_family mixed599 a
  · exact mixedRow_family mixed607 a
  · exact mixedRow_family mixed643 a
  · exact mixedRow_family mixed683 a
  · exact mixedRow_family mixed701 a
  · exact mixedRow_family mixed709 a
  · exact mixedRow_family mixed719 a
  · exact mixedRow_family mixed727 a
  · exact mixedRow_family mixed751 a
  · exact mixedRow_family mixed809 a
  · exact mixedRow_family mixed811 a
  · exact mixedRow_family mixed827 a
  · exact mixedRow_family mixed829 a
  · exact mixedRow_family mixed859 a
  · exact mixedRow_family mixed877 a
  · exact mixedRow_family mixed907 a
  · exact mixedRow_family mixed929 a
  · exact mixedRow_family mixed937 a
  · exact mixedRow_family mixed953 a
  · exact mixedRow_family mixed967 a
  · exact mixedRow_family mixed971 a
  · exact mixedRow_family mixed977 a
  · exact mixedRow_family mixed991 a

end AperyExtra

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R2.H2 := by
  intro p a hp
  exact AperyExtra.certified_mixed p hp a
