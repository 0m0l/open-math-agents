import OMAReductions.R_oeis_a344146_R1

namespace A344146MersenneLifts

open Polynomial OMA.R_oeis_a344146_R1.InfFam

noncomputable section

private theorem root_sub_isUnit {f : (ZMod 2)[X]} {z : ZMod 2} (hf : f.eval z = 1) :
    IsUnit (AdjoinRoot.root f - AdjoinRoot.of f z) := by
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := z)
  have h := congrArg (AdjoinRoot.mk f) hu
  simp only [hf, map_sub, map_mul, map_one, AdjoinRoot.mk_self, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C, zero_sub] at h
  refine IsUnit.of_mul_eq_one (-(AdjoinRoot.mk f u)) ?_
  change (AdjoinRoot.root f - AdjoinRoot.of f z) * -AdjoinRoot.mk f u = 1
  rw [mul_neg, ← h, neg_neg]

/-- At a Mersenne prime, the two linear exclusions and Frobenius identity
    certify divisibility by the primitive cyclotomic polynomial. -/
theorem seed_dvd_cyclotomic {d : ℕ} {f : (ZMod 2)[X]} (hp : (2 ^ d - 1).Prime)
    (hzero : f.eval 0 = 1) (hone : f.eval 1 = 1)
    (htrace : (AdjoinRoot.root f) ^ (2 ^ d) = AdjoinRoot.root f) :
    f ∣ cyclotomic (2 ^ d - 1) (ZMod 2) := by
  refine dvd_cyc_of_primitive hp.pos f ?_ ?_ ?_
  · rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact htrace
  · simpa only [map_zero, sub_zero] using root_sub_isUnit hzero
  · intro q hq hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
    subst q
    rw [Nat.div_self hp.pos, pow_one]
    simpa only [map_one] using root_sub_isUnit hone

private theorem penta_natDegree {d a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (had : a < d) : ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])).natDegree = d := by
  compute_degree!
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  all_goals omega

/-- A certified binary seed of degree `d` lifts with all exponents multiplied
    by `(2^d - 1)^k` when `2^d - 1` is prime. -/
theorem lift {d a b c : ℕ} (hd : 2 ≤ d) (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (had : a < d) (hp : (2 ^ d - 1).Prime)
    (htrace : (AdjoinRoot.root ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]))) ^ (2 ^ d) = AdjoinRoot.root ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])))
    (k : ℕ) : Irreducible ((X ^ (d * (2 ^ d - 1) ^ k) + X ^ (a * (2 ^ d - 1) ^ k) + X ^ (b * (2 ^ d - 1) ^ k) + X ^ (c * (2 ^ d - 1) ^ k) + 1 : (ZMod 2)[X])) := by
  let e : ℕ := 2 ^ d - 1
  let t : ℕ := e ^ k
  have hz : ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])).eval 0 = 1 := by
    simp [show d ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega, hc.ne']
  have ho : ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])).eval 1 = 1 := by
    simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]
    decide
  have hpow : 2 ^ d = 1 + e * 1 := by
    rw [mul_one, add_comm, Nat.sub_add_cancel Nat.one_le_two_pow]
  have h := expand_irreducible t (pow_pos hp.pos _) e d 1 _ (by omega) hpow
    (seed_dvd_cyclotomic hp hz ho htrace) (penta_natDegree hc hcb hba had) (orderOf_two_pow_sub_one hd) (by
      intro q hq hdvd
      exact ⟨hq.dvd_of_dvd_pow hdvd, hq.not_dvd_one⟩)
  simpa only [map_add, map_pow, map_one, expand_X, ← pow_mul, mul_comm t] using h

set_option maxHeartbeats 1000000 in
/-- An already proved irreducible binary seed supplies its Frobenius identity automatically. -/
theorem lift_of_irreducible {d a b c : ℕ} (hd : 2 ≤ d) (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (had : a < d) (hp : (2 ^ d - 1).Prime) (hi : Irreducible ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]))) (k : ℕ) :
    Irreducible ((X ^ (d * (2 ^ d - 1) ^ k) + X ^ (a * (2 ^ d - 1) ^ k) + X ^ (b * (2 ^ d - 1) ^ k) + X ^ (c * (2 ^ d - 1) ^ k) + 1 : (ZMod 2)[X])) := by
  have hdiv : ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])).natDegree ∣ d := by
    rw [penta_natDegree hc hcb hba had]
  have h : (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ X ^ (Nat.card (ZMod 2)) ^ d - X :=
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp hdiv
  have hcard : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hcard, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at h
  exact lift hd hc hcb hba had hp h k

private theorem root_penta_eq_zero (d a b c : ℕ) :
    let x := AdjoinRoot.root ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]))
    x ^ d + x ^ a + x ^ b + x ^ c + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root ((X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]))
  simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h

private theorem trace7 {A : Type*} [CommRing A] (x : A)
    (htwo : (2 : A) = 0) (hx : x^7 + x^3 + x^2 + x^1 + 1 = 0) :
    x^(2^7) = x := by
  have step0 : x^(2^0) = x := by simp
  have step1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], step0]
    try ring
  have step2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], step1]
    try ring
  have step3 : x^(2^3) = x + x^2 + x^3 + x^4 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], step2]
    linear_combination (x) * hx + ((-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^4) * htwo
  have step4 : x^(2^4) = x + x^3 + x^6 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], step3]
    linear_combination (x) * hx + ((-1) * x + (1) * x^4 + (2) * x^5 + (1) * x^6 + (1) * x^7) * htwo
  have step5 : x^(2^5) = 1 + x^2 + x^4 + x^5 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], step4]
    linear_combination (1 + x + x^5) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^8 + (1) * x^9) * htwo
  have step6 : x^(2^6) = 1 + x + x^2 + x^4 + x^5 + x^6 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], step5]
    linear_combination (x + x^3) * hx + ((-1) * x + (-1) * x^3 + (1) * x^7 + (1) * x^9) * htwo
  have step7 : x^(2^7) = x := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], step6]
    linear_combination (1 + x^3 + x^5) * hx + ((1) * x^2 + (1) * x^4 + (1) * x^5 + (2) * x^6 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11) * htwo
  exact step7

/-- An explicit irreducible pentanomial in every degree `7 · 127^k`. -/
theorem degree7 (k : ℕ) : Irreducible
    (X^(7 * 127^k) + X^(3 * 127^k) + X^(2 * 127^k) + X^(1 * 127^k) + 1 : (ZMod 2)[X]) := by
  have hfrob : (AdjoinRoot.root ((X ^ 7 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X]))) ^ (2 ^ 7) = AdjoinRoot.root ((X ^ 7 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X])) :=
    trace7 _ (two_eq_zero_adjoin _) (root_penta_eq_zero 7 3 2 1)
  have hp : (2 ^ 7 - 1 : ℕ).Prime :=
    lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  have h := lift (d := 7) (a := 3) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hfrob k
  simpa only [show (2 ^ 7 - 1 : ℕ) = 127 by decide] using h


private theorem trace13 {A : Type*} [CommRing A] (x : A)
    (htwo : (2 : A) = 0) (hx : x^13 + x^5 + x^2 + x^1 + 1 = 0) :
    x^(2^13) = x := by
  have step0 : x^(2^0) = x := by simp
  have step1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], step0]
    try ring
  have step2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], step1]
    try ring
  have step3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], step2]
    try ring
  have step4 : x^(2^4) = x^3 + x^4 + x^5 + x^8 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], step3]
    linear_combination (x^3) * hx + ((-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^8) * htwo
  have step5 : x^(2^5) = x^3 + x^4 + x^5 + x^6 + x^10 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], step4]
    linear_combination (x^3) * hx + ((-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^11 + (1) * x^12 + (1) * x^13) * htwo
  have step6 : x^(2^6) = x^6 + x^7 + x^9 + x^10 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], step5]
    linear_combination (x^7) * hx + ((1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^13 + (1) * x^14 + (1) * x^15 + (1) * x^16) * htwo
  have step7 : x^(2^7) = x + x^2 + x^3 + x^5 + x^8 + x^9 + x^10 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], step6]
    linear_combination (x + x^5 + x^7) * hx + ((-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^10 + (1) * x^13 + (1) * x^15 + (2) * x^16 + (1) * x^17 + (1) * x^19) * htwo
  have step8 : x^(2^8) = x^2 + x^3 + x^9 + x^12 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], step7]
    linear_combination (x^3 + x^5 + x^7) * hx + ((1) * x^4 + (1) * x^6 + (2) * x^10 + (3) * x^11 + (1) * x^12 + (2) * x^13 + (1) * x^14 + (1) * x^15 + (1) * x^17 + (1) * x^18 + (1) * x^19) * htwo
  have step9 : x^(2^9) = 1 + x + x^2 + x^3 + x^5 + x^7 + x^8 + x^10 + x^11 + x^12 := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], step8]
    linear_combination (1 + x^3 + x^5 + x^11) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^7 + (-1) * x^8 + (-1) * x^10 + (-1) * x^13 + (1) * x^14 + (1) * x^15 + (-1) * x^16 + (1) * x^21) * htwo
  have step10 : x^(2^10) = x + x^4 + x^5 + x^6 + x^7 + x^8 := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], step9]
    linear_combination (1 + x^7 + x^9 + x^11) * hx + ((1) * x^2 + (2) * x^3 + (1) * x^4 + (1) * x^5 + (1) * x^6 + (1) * x^7 + (2) * x^8 + (1) * x^9 + (3) * x^10 + (2) * x^11 + (3) * x^12 + (3) * x^13 + (2) * x^14 + (3) * x^15 + (1) * x^16 + (2) * x^17 + (2) * x^18 + (2) * x^19 + (1) * x^20 + (1) * x^21 + (1) * x^22 + (1) * x^23) * htwo
  have step11 : x^(2^11) = x + x^4 + x^5 + x^6 + x^10 + x^12 := by
    rw [show x^(2^11) = (x^(2^10))^2 by rw [← pow_mul, ← pow_succ], step10]
    linear_combination (x + x^3) * hx + ((-1) * x + (-1) * x^3 + (-1) * x^4 + (1) * x^7 + (1) * x^8 + (2) * x^9 + (1) * x^10 + (2) * x^11 + (2) * x^12 + (2) * x^13 + (1) * x^14 + (1) * x^15) * htwo
  have step12 : x^(2^12) = 1 + x + x^3 + x^4 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 := by
    rw [show x^(2^12) = (x^(2^11))^2 by rw [← pow_mul, ← pow_succ], step11]
    linear_combination (1 + x^3 + x^7 + x^11) * hx + ((-1) * 1 + (-1) * x + (-1) * x^3 + (-1) * x^4 + (1) * x^6 + (-1) * x^8 + (1) * x^10 + (1) * x^11 + (-1) * x^12 + (1) * x^14 + (1) * x^15 + (1) * x^16 + (1) * x^17 + (1) * x^18 + (1) * x^22) * htwo
  have step13 : x^(2^13) = x := by
    rw [show x^(2^13) = (x^(2^12))^2 by rw [← pow_mul, ← pow_succ], step12]
    linear_combination (1 + x^5 + x^7 + x^9 + x^11) * hx + ((1) * x^3 + (2) * x^4 + (1) * x^7 + (2) * x^8 + (1) * x^9 + (2) * x^10 + (3) * x^11 + (3) * x^12 + (2) * x^13 + (2) * x^14 + (3) * x^15 + (2) * x^16 + (2) * x^17 + (2) * x^18 + (3) * x^19 + (2) * x^20 + (2) * x^21 + (1) * x^22 + (1) * x^23) * htwo
  exact step13

/-- An explicit irreducible pentanomial in every degree `13 · 8191^k`. -/
theorem degree13 (k : ℕ) : Irreducible
    (X^(13 * 8191^k) + X^(5 * 8191^k) + X^(2 * 8191^k) + X^(1 * 8191^k) + 1 : (ZMod 2)[X]) := by
  have hfrob : (AdjoinRoot.root ((X ^ 13 + X ^ 5 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X]))) ^ (2 ^ 13) = AdjoinRoot.root ((X ^ 13 + X ^ 5 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X])) :=
    trace13 _ (two_eq_zero_adjoin _) (root_penta_eq_zero 13 5 2 1)
  have hp : (2 ^ 13 - 1 : ℕ).Prime :=
    lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  have h := lift (d := 13) (a := 5) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hfrob k
  simpa only [show (2 ^ 13 - 1 : ℕ) = 8191 by decide] using h


private theorem trace17 {A : Type*} [CommRing A] (x : A)
    (htwo : (2 : A) = 0) (hx : x^17 + x^3 + x^2 + x^1 + 1 = 0) :
    x^(2^17) = x := by
  have step0 : x^(2^0) = x := by simp
  have step1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], step0]
    try ring
  have step2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], step1]
    try ring
  have step3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], step2]
    try ring
  have step4 : x^(2^4) = x^16 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], step3]
    try ring
  have step5 : x^(2^5) = 1 + x^4 + x^15 + x^16 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], step4]
    linear_combination (1 + x + x^15) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^15 + (-1) * x^16 + (-1) * x^17 + (-1) * x^18) * htwo
  have step6 : x^(2^6) = x^4 + x^8 + x^13 + x^14 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], step5]
    linear_combination (1 + x + x^13 + x^15) * hx + ((-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^13 + (-1) * x^14 + (-1) * x^17 + (-1) * x^18 + (1) * x^19 + (1) * x^20 + (1) * x^31) * htwo
  have step7 : x^(2^7) = x^8 + x^9 + x^10 + x^13 + x^14 + x^16 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], step6]
    linear_combination (x^9 + x^11) * hx + ((-1) * x^9 + (-1) * x^10 + (-1) * x^11 + (-1) * x^13 + (-1) * x^14 + (1) * x^17 + (1) * x^18 + (1) * x^21 + (1) * x^22 + (1) * x^27) * htwo
  have step8 : x^(2^8) = 1 + x + x^2 + x^4 + x^5 + x^6 + x^9 + x^10 + x^13 + x^14 + x^15 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], step7]
    linear_combination (1 + x^3 + x^9 + x^11 + x^15) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^9 + (-1) * x^10 + (-1) * x^11 + (-1) * x^12 + (-1) * x^13 + (-1) * x^14 + (-1) * x^15 + (1) * x^18 + (1) * x^19 + (1) * x^21 + (2) * x^22 + (2) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^26 + (1) * x^27 + (1) * x^29 + (1) * x^30) * htwo
  have step9 : x^(2^9) = 1 + x + x^4 + x^5 + x^6 + x^8 + x^9 + x^12 + x^15 + x^16 := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], step8]
    linear_combination (x + x^3 + x^9 + x^11 + x^13) * hx + ((1) * x^2 + (1) * x^5 + (2) * x^6 + (2) * x^7 + (1) * x^8 + (1) * x^9 + (3) * x^10 + (2) * x^11 + (1) * x^13 + (3) * x^14 + (4) * x^15 + (2) * x^16 + (2) * x^17 + (2) * x^18 + (4) * x^19 + (2) * x^20 + (1) * x^21 + (1) * x^22 + (2) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^27 + (1) * x^28 + (1) * x^29) * htwo
  have step10 : x^(2^10) = x + x^3 + x^7 + x^9 + x^12 + x^13 + x^14 + x^16 := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], step9]
    linear_combination (1 + x^7 + x^13 + x^15) * hx + ((-1) * x^3 + (1) * x^4 + (2) * x^5 + (2) * x^6 + (1) * x^8 + (2) * x^9 + (2) * x^10 + (1) * x^11 + (2) * x^12 + (2) * x^13 + (1) * x^14 + (1) * x^15 + (2) * x^16 + (2) * x^17 + (1) * x^18 + (1) * x^19 + (3) * x^20 + (3) * x^21 + (1) * x^22 + (1) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^27 + (1) * x^28 + (1) * x^31) * htwo
  have step11 : x^(2^11) = 1 + x + x^3 + x^6 + x^7 + x^8 + x^13 + x^15 + x^16 := by
    rw [show x^(2^11) = (x^(2^10))^2 by rw [← pow_mul, ← pow_succ], step10]
    linear_combination (1 + x^7 + x^9 + x^11 + x^15) * hx + ((-1) * 1 + (-1) * x + (-1) * x^3 + (1) * x^4 + (-1) * x^7 + (-1) * x^9 + (1) * x^10 + (-1) * x^11 + (1) * x^14 + (1) * x^15 + (1) * x^16 + (1) * x^17 + (2) * x^19 + (1) * x^20 + (2) * x^21 + (1) * x^22 + (2) * x^23 + (2) * x^25 + (1) * x^26 + (1) * x^27 + (1) * x^28 + (1) * x^29 + (1) * x^30) * htwo
  have step12 : x^(2^12) = x^2 + x^4 + x^6 + x^9 + x^10 + x^11 + x^13 + x^16 := by
    rw [show x^(2^12) = (x^(2^11))^2 by rw [← pow_mul, ← pow_succ], step11]
    linear_combination (1 + x + x^9 + x^13 + x^15) * hx + ((-1) * x^2 + (1) * x^6 + (2) * x^7 + (2) * x^8 + (1) * x^9 + (1) * x^13 + (2) * x^14 + (1) * x^15 + (2) * x^16 + (2) * x^19 + (1) * x^20 + (2) * x^21 + (2) * x^22 + (2) * x^23 + (1) * x^24 + (1) * x^28 + (1) * x^29 + (1) * x^31) * htwo
  have step13 : x^(2^13) = 1 + x + x^2 + x^7 + x^9 + x^10 + x^11 + x^15 + x^16 := by
    rw [show x^(2^13) = (x^(2^12))^2 by rw [← pow_mul, ← pow_succ], step12]
    linear_combination (1 + x^3 + x^5 + x^9 + x^15) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^7 + (1) * x^8 + (-1) * x^9 + (1) * x^12 + (2) * x^13 + (1) * x^14 + (2) * x^15 + (1) * x^17 + (1) * x^18 + (2) * x^19 + (2) * x^20 + (1) * x^21 + (2) * x^22 + (1) * x^23 + (1) * x^24 + (1) * x^25 + (1) * x^26 + (1) * x^27 + (1) * x^29) * htwo
  have step14 : x^(2^14) = x + x^7 + x^8 + x^13 := by
    rw [show x^(2^14) = (x^(2^13))^2 by rw [← pow_mul, ← pow_succ], step13]
    linear_combination (1 + x^3 + x^5 + x^13 + x^15) * hx + ((1) * x^2 + (-1) * x^5 + (-1) * x^6 + (2) * x^9 + (2) * x^10 + (3) * x^11 + (2) * x^12 + (2) * x^16 + (2) * x^17 + (2) * x^18 + (1) * x^19 + (1) * x^20 + (1) * x^21 + (1) * x^22 + (1) * x^23 + (1) * x^24 + (2) * x^25 + (2) * x^26 + (1) * x^27 + (1) * x^31) * htwo
  have step15 : x^(2^15) = x^2 + x^9 + x^10 + x^11 + x^12 + x^14 + x^16 := by
    rw [show x^(2^15) = (x^(2^14))^2 by rw [← pow_mul, ← pow_succ], step14]
    linear_combination (x^9) * hx + ((1) * x^8 + (-1) * x^10 + (-1) * x^11 + (-1) * x^12 + (1) * x^14 + (1) * x^15 + (1) * x^20 + (1) * x^21) * htwo
  have step16 : x^(2^16) = 1 + x + x^2 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 := by
    rw [show x^(2^16) = (x^(2^15))^2 by rw [← pow_mul, ← pow_succ], step15]
    linear_combination (1 + x^3 + x^5 + x^7 + x^11 + x^15) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^10 + (-1) * x^15 + (-1) * x^17 + (1) * x^18 + (1) * x^19 + (1) * x^20 + (2) * x^21 + (1) * x^22 + (2) * x^23 + (1) * x^24 + (2) * x^25 + (2) * x^26 + (1) * x^27 + (1) * x^28 + (1) * x^30) * htwo
  have step17 : x^(2^17) = x := by
    rw [show x^(2^17) = (x^(2^16))^2 by rw [← pow_mul, ← pow_succ], step16]
    linear_combination (1 + x^3 + x^5 + x^7 + x^9 + x^11 + x^13 + x^15) * hx + ((1) * x^2 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (1) * x^10 + (2) * x^11 + (2) * x^12 + (2) * x^13 + (2) * x^14 + (2) * x^15 + (2) * x^16 + (1) * x^17 + (1) * x^18 + (1) * x^19 + (1) * x^20 + (2) * x^21 + (2) * x^22 + (3) * x^23 + (3) * x^24 + (4) * x^25 + (3) * x^26 + (3) * x^27 + (2) * x^28 + (2) * x^29 + (1) * x^30 + (1) * x^31) * htwo
  exact step17

/-- An explicit irreducible pentanomial in every degree `17 · 131071^k`. -/
theorem degree17 (k : ℕ) : Irreducible
    (X^(17 * 131071^k) + X^(3 * 131071^k) + X^(2 * 131071^k) + X^(1 * 131071^k) + 1 : (ZMod 2)[X]) := by
  have hfrob : (AdjoinRoot.root ((X ^ 17 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X]))) ^ (2 ^ 17) = AdjoinRoot.root ((X ^ 17 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X])) :=
    trace17 _ (two_eq_zero_adjoin _) (root_penta_eq_zero 17 3 2 1)
  have hp : (2 ^ 17 - 1 : ℕ).Prime :=
    lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  have h := lift (d := 17) (a := 3) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hfrob k
  simpa only [show (2 ^ 17 - 1 : ℕ) = 131071 by decide] using h


private theorem trace19 {A : Type*} [CommRing A] (x : A)
    (htwo : (2 : A) = 0) (hx : x^19 + x^5 + x^2 + x^1 + 1 = 0) :
    x^(2^19) = x := by
  have step0 : x^(2^0) = x := by simp
  have step1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], step0]
    try ring
  have step2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], step1]
    try ring
  have step3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], step2]
    try ring
  have step4 : x^(2^4) = x^16 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], step3]
    try ring
  have step5 : x^(2^5) = x^13 + x^14 + x^15 + x^18 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], step4]
    linear_combination (x^13) * hx + ((-1) * x^13 + (-1) * x^14 + (-1) * x^15 + (-1) * x^18) * htwo
  have step6 : x^(2^6) = 1 + x + x^2 + x^3 + x^4 + x^7 + x^10 + x^13 + x^14 + x^16 + x^17 + x^18 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], step5]
    linear_combination (1 + x^3 + x^7 + x^9 + x^11 + x^17) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^10 + (-1) * x^11 + (-1) * x^12 + (-1) * x^13 + (-1) * x^14 + (-1) * x^16 + (-1) * x^17 + (-1) * x^18 + (-1) * x^19 + (-1) * x^22 + (1) * x^27 + (1) * x^28 + (1) * x^29 + (1) * x^31 + (1) * x^32 + (1) * x^33) * htwo
  have step7 : x^(2^7) = x + x^3 + x^6 + x^7 + x^8 + x^10 + x^11 + x^12 + x^13 + x^14 + x^16 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], step6]
    linear_combination (1 + x^3 + x^7 + x^9 + x^13 + x^15 + x^17) * hx + ((1) * x^2 + (1) * x^3 + (2) * x^4 + (1) * x^5 + (1) * x^6 + (1) * x^7 + (1) * x^10 + (1) * x^11 + (1) * x^13 + (2) * x^14 + (1) * x^15 + (2) * x^16 + (4) * x^17 + (3) * x^18 + (2) * x^19 + (4) * x^20 + (3) * x^21 + (2) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^26 + (2) * x^27 + (1) * x^28 + (1) * x^29 + (2) * x^30 + (2) * x^31 + (1) * x^32 + (1) * x^33 + (1) * x^34 + (1) * x^35) * htwo
  have step8 : x^(2^8) = x + x^4 + x^6 + x^11 + x^13 + x^14 + x^15 + x^16 + x^18 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], step7]
    linear_combination (x + x^3 + x^5 + x^7 + x^9 + x^13) * hx + ((-1) * x + (-1) * x^3 + (-1) * x^5 + (-1) * x^6 + (1) * x^9 + (1) * x^11 + (1) * x^12 + (2) * x^13 + (2) * x^14 + (2) * x^15 + (2) * x^16 + (4) * x^17 + (2) * x^18 + (4) * x^19 + (3) * x^20 + (3) * x^21 + (3) * x^22 + (3) * x^23 + (3) * x^24 + (2) * x^25 + (2) * x^26 + (2) * x^27 + (1) * x^28 + (1) * x^29 + (1) * x^30) * htwo
  have step9 : x^(2^9) = 1 + x + x^5 + x^7 + x^10 + x^12 + x^15 + x^16 + x^17 := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], step8]
    linear_combination (1 + x^7 + x^9 + x^11 + x^13 + x^17) * hx + ((-1) * 1 + (-1) * x + (-1) * x^9 + (-1) * x^11 + (-1) * x^13 + (1) * x^15 + (2) * x^17 + (2) * x^19 + (2) * x^20 + (1) * x^21 + (2) * x^22 + (2) * x^24 + (1) * x^25 + (1) * x^26 + (2) * x^27 + (1) * x^28 + (3) * x^29 + (1) * x^30 + (2) * x^31 + (1) * x^32 + (1) * x^33 + (1) * x^34) * htwo
  have step10 : x^(2^10) = 1 + x^2 + x^5 + x^6 + x^7 + x^11 + x^12 + x^17 + x^18 := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], step9]
    linear_combination (x^5 + x^11 + x^13 + x^15) * hx + ((1) * x + (1) * x^8 + (1) * x^10 + (1) * x^12 + (1) * x^15 + (1) * x^16 + (3) * x^17 + (1) * x^19 + (1) * x^20 + (1) * x^21 + (3) * x^22 + (1) * x^23 + (1) * x^24 + (1) * x^25 + (1) * x^26 + (2) * x^27 + (1) * x^28 + (1) * x^29 + (1) * x^31 + (1) * x^32 + (1) * x^33) * htwo
  have step11 : x^(2^11) = x^3 + x^4 + x^7 + x^12 + x^14 + x^15 + x^16 + x^18 := by
    rw [show x^(2^11) = (x^(2^10))^2 by rw [← pow_mul, ← pow_succ], step10]
    linear_combination (1 + x + x^5 + x^15 + x^17) * hx + ((-1) * x + (-1) * x^3 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (2) * x^11 + (2) * x^12 + (2) * x^13 + (1) * x^14 + (-1) * x^15 + (2) * x^17 + (2) * x^18 + (1) * x^19 + (1) * x^22 + (3) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^28 + (2) * x^29 + (1) * x^30 + (1) * x^35) * htwo
  have step12 : x^(2^12) = 1 + x + x^2 + x^3 + x^4 + x^5 + x^7 + x^9 + x^12 + x^14 + x^15 + x^16 + x^17 := by
    rw [show x^(2^12) = (x^(2^11))^2 by rw [← pow_mul, ← pow_succ], step11]
    linear_combination (1 + x^3 + x^5 + x^9 + x^11 + x^13 + x^17) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-2) * x^5 + (-1) * x^9 + (-1) * x^12 + (-1) * x^13 + (-1) * x^14 + (1) * x^18 + (2) * x^19 + (1) * x^20 + (2) * x^21 + (1) * x^22 + (1) * x^23 + (1) * x^25 + (1) * x^26 + (1) * x^27 + (1) * x^28 + (1) * x^29 + (2) * x^30 + (1) * x^31 + (1) * x^32 + (1) * x^33 + (1) * x^34) * htwo
  have step13 : x^(2^13) = 1 + x + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^17 := by
    rw [show x^(2^13) = (x^(2^12))^2 by rw [← pow_mul, ← pow_succ], step12]
    linear_combination (x + x^5 + x^9 + x^11 + x^13 + x^15) * hx + ((1) * x^2 + (1) * x^3 + (2) * x^4 + (2) * x^5 + (1) * x^6 + (2) * x^7 + (2) * x^8 + (2) * x^9 + (1) * x^10 + (1) * x^11 + (2) * x^12 + (1) * x^13 + (2) * x^14 + (2) * x^15 + (4) * x^16 + (4) * x^17 + (4) * x^18 + (5) * x^19 + (2) * x^20 + (4) * x^21 + (2) * x^22 + (2) * x^23 + (2) * x^24 + (1) * x^25 + (2) * x^26 + (1) * x^27 + (1) * x^28 + (2) * x^29 + (1) * x^30 + (2) * x^31 + (1) * x^32 + (1) * x^33) * htwo
  have step14 : x^(2^14) = 1 + x^2 + x^5 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^15 + x^17 + x^18 := by
    rw [show x^(2^14) = (x^(2^13))^2 by rw [← pow_mul, ← pow_succ], step13]
    linear_combination (x^5 + x^9 + x^15) * hx + ((1) * x + (1) * x^3 + (2) * x^4 + (1) * x^5 + (2) * x^6 + (2) * x^7 + (3) * x^8 + (3) * x^9 + (3) * x^10 + (3) * x^11 + (4) * x^12 + (5) * x^13 + (4) * x^14 + (4) * x^15 + (3) * x^16 + (4) * x^17 + (4) * x^18 + (3) * x^19 + (3) * x^20 + (3) * x^21 + (3) * x^22 + (2) * x^23 + (2) * x^24 + (1) * x^25 + (2) * x^26 + (1) * x^27 + (1) * x^29 + (1) * x^31) * htwo
  have step15 : x^(2^15) = x + x^2 + x^4 + x^6 + x^7 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 := by
    rw [show x^(2^15) = (x^(2^14))^2 by rw [← pow_mul, ← pow_succ], step14]
    linear_combination (1 + x^5 + x^11 + x^15 + x^17) * hx + ((-1) * x + (-1) * x^6 + (1) * x^7 + (1) * x^8 + (2) * x^9 + (2) * x^10 + (1) * x^11 + (2) * x^12 + (1) * x^13 + (2) * x^14 + (2) * x^15 + (1) * x^16 + (4) * x^17 + (3) * x^18 + (3) * x^19 + (4) * x^20 + (2) * x^21 + (3) * x^22 + (3) * x^23 + (2) * x^24 + (3) * x^25 + (3) * x^26 + (3) * x^27 + (2) * x^28 + (2) * x^29 + (1) * x^30 + (1) * x^32 + (1) * x^33 + (1) * x^35) * htwo
  have step16 : x^(2^16) = x^2 + x^3 + x^6 + x^8 + x^12 + x^14 + x^15 + x^16 + x^18 := by
    rw [show x^(2^16) = (x^(2^15))^2 by rw [← pow_mul, ← pow_succ], step15]
    linear_combination (x^3 + x^5 + x^7 + x^9 + x^11 + x^13) * hx + ((1) * x^8 + (2) * x^13 + (1) * x^14 + (2) * x^15 + (2) * x^16 + (4) * x^17 + (3) * x^18 + (3) * x^19 + (3) * x^20 + (2) * x^21 + (2) * x^22 + (2) * x^23 + (1) * x^24 + (2) * x^25 + (2) * x^26 + (3) * x^27 + (2) * x^28 + (2) * x^29 + (1) * x^30 + (1) * x^31) * htwo
  have step17 : x^(2^17) = 1 + x + x^2 + x^3 + x^5 + x^7 + x^8 + x^9 + x^15 + x^17 := by
    rw [show x^(2^17) = (x^(2^16))^2 by rw [← pow_mul, ← pow_succ], step16]
    linear_combination (1 + x^3 + x^5 + x^9 + x^11 + x^13 + x^17) * hx + ((-1) * 1 + (-1) * x + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^7 + (-1) * x^13 + (1) * x^14 + (1) * x^16 + (1) * x^17 + (2) * x^18 + (3) * x^20 + (2) * x^21 + (1) * x^22 + (1) * x^23 + (2) * x^24 + (2) * x^26 + (1) * x^27 + (1) * x^28 + (1) * x^29 + (2) * x^30 + (1) * x^31 + (1) * x^32 + (1) * x^33 + (1) * x^34) * htwo
  have step18 : x^(2^18) = 1 + x + x^3 + x^4 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 := by
    rw [show x^(2^18) = (x^(2^17))^2 by rw [← pow_mul, ← pow_succ], step17]
    linear_combination (x + x^11 + x^15) * hx + ((1) * x^2 + (1) * x^3 + (1) * x^4 + (2) * x^5 + (1) * x^6 + (2) * x^7 + (3) * x^8 + (3) * x^9 + (3) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^14 + (1) * x^15 + (1) * x^16 + (2) * x^17 + (2) * x^18 + (1) * x^19 + (1) * x^20 + (2) * x^22 + (1) * x^23 + (2) * x^24 + (1) * x^25 + (1) * x^26 + (1) * x^32) * htwo
  have step19 : x^(2^19) = x := by
    rw [show x^(2^19) = (x^(2^18))^2 by rw [← pow_mul, ← pow_succ], step18]
    linear_combination (1 + x^5 + x^7 + x^9 + x^11 + x^13 + x^15 + x^17) * hx + ((1) * x^3 + (2) * x^4 + (-1) * x^9 + (1) * x^11 + (1) * x^12 + (2) * x^13 + (3) * x^14 + (3) * x^15 + (3) * x^16 + (3) * x^17 + (3) * x^18 + (2) * x^19 + (2) * x^20 + (3) * x^21 + (2) * x^22 + (2) * x^23 + (2) * x^24 + (3) * x^25 + (3) * x^26 + (4) * x^27 + (4) * x^28 + (4) * x^29 + (3) * x^30 + (3) * x^31 + (2) * x^32 + (2) * x^33 + (1) * x^34 + (1) * x^35) * htwo
  exact step19

/-- An explicit irreducible pentanomial in every degree `19 · 524287^k`. -/
theorem degree19 (k : ℕ) : Irreducible
    (X^(19 * 524287^k) + X^(5 * 524287^k) + X^(2 * 524287^k) + X^(1 * 524287^k) + 1 : (ZMod 2)[X]) := by
  have hfrob : (AdjoinRoot.root ((X ^ 19 + X ^ 5 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X]))) ^ (2 ^ 19) = AdjoinRoot.root ((X ^ 19 + X ^ 5 + X ^ 2 + X ^ 1 + 1 : (ZMod 2)[X])) :=
    trace19 _ (two_eq_zero_adjoin _) (root_penta_eq_zero 19 5 2 1)
  have hp : (2 ^ 19 - 1 : ℕ).Prime :=
    lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  have h := lift (d := 19) (a := 5) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hfrob k
  simpa only [show (2 ^ 19 - 1 : ℕ) = 524287 by decide] using h

end

end A344146MersenneLifts

namespace OMA.R_oeis_a344146_R1_H2_R1

open Polynomial OMA.R_oeis_a344146_R1.InfFam

private theorem degrees_four_five (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 4 * 5 ^ k ∧
      Irreducible (X ^ (4 * 5 ^ k) + X ^ a + X ^ b + X ^ c + 1 :
        Polynomial (ZMod 2)) := by
  refine OMA.R_oeis_a344146_R1.InfFam.penta_lift (e := 5) (d := 4) (m := 3)
    (a := 3) (b := 2) (c := 1) (t := 5 ^ k)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by positivity) ?_
  · have h : cyclotomic 5 (ZMod 2) =
        (X ^ 4 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : Polynomial (ZMod 2)) := by
      rw [show 5 = (5 : ℕ) ^ (0 + 1) by decide,
        cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 5)]
      simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
    rw [h]
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 4) (by decide)
    intro p hp hdiv
    have hp2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from hdiv)
    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst p
    decide
  · intro p hp hdiv
    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (hp.dvd_of_dvd_pow hdiv)
    subst p
    decide

private theorem degrees_five (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 5 * 31^k ∧
      Irreducible (X^(5*31^k) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 31) (m := 1) (a := 3) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    (orderOf_two_pow_sub_one (d := 5) (by decide))
    (pow_pos (by decide) _) ?_
  · let : Fact (Nat.Prime 31) := ⟨by decide⟩
    rw [cyclotomic_prime (ZMod 2) 31]
    refine ⟨1 + X^4 + X^5 + X^6 + X^8 + X^10 + X^13 + X^15 + X^16 + X^17 + X^18 + X^21 + X^22 + X^24 + X^25, ?_⟩
    norm_num [Finset.sum_range_succ]
    ring_nf
    have h3 : (3 : (ZMod 2)[X]) = 1 := by simpa only [map_ofNat, map_one] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (show (3 : ZMod 2) = 1 by decide)
    have h5 : (5 : (ZMod 2)[X]) = 1 := by simpa only [map_ofNat, map_one] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (show (5 : ZMod 2) = 1 by decide)
    simp only [h3, h5, mul_one]
  · intro q hq hqd
    exact ⟨hq.dvd_of_dvd_pow hqd, hq.not_dvd_one⟩

private theorem exists_pentanomial_of_scaled {d a b c m : ℕ} (k : ℕ)
    (hm : 0 < m) (hc : 0 < c) (hcb : c < b) (hba : b < a) (had : a < d)
    (hirr : Irreducible (X^(d*m^k) + X^(a*m^k) + X^(b*m^k) + X^(c*m^k) + 1 : (ZMod 2)[X])) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < d * m ^ k ∧
      Irreducible (X^(d*m^k) + X^a' + X^b' + X^c' + 1 : (ZMod 2)[X]) := by
  have hk := pow_pos hm k
  exact ⟨a * m ^ k, b * m ^ k, c * m ^ k, Nat.mul_pos hc hk,
    Nat.mul_lt_mul_of_pos_right hcb hk, Nat.mul_lt_mul_of_pos_right hba hk,
    Nat.mul_lt_mul_of_pos_right had hk, hirr⟩

/-- Degrees without numerical lifting data need an independent construction. -/
def H1 : Prop :=
  ∀ n : ℕ, (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k) ∧
  (¬ ∃ k : ℕ, n = 7 * 127 ^ k) ∧
  (¬ ∃ k : ℕ, n = 13 * 8191 ^ k) ∧
  (¬ ∃ k : ℕ, n = 17 * 131071 ^ k) ∧
  (¬ ∃ k : ℕ, n = 19 * 524287 ^ k)) →
    (¬ ∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])

/-- For liftable degrees it suffices to find a pentanomial at a smaller seed degree. -/
def H2 : Prop :=
  ∀ n : ℕ, (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k) ∧
  (¬ ∃ k : ℕ, n = 7 * 127 ^ k) ∧
  (¬ ∃ k : ℕ, n = 13 * 8191 ^ k) ∧
  (¬ ∃ k : ℕ, n = 17 * 131071 ^ k) ∧
  (¬ ∃ k : ℕ, n = 19 * 524287 ^ k)) →
    (∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ d t e m a b c : ℕ, (4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) ∧
      0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2)

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1.H2 := by
  classical
  intro h1 h2 n hn h6 h8 h9 h10 h11 h12
  by_cases h4 : ∃ k : ℕ, n = 4 * 5 ^ k
  · obtain ⟨k, rfl⟩ := h4
    exact degrees_four_five k
  by_cases h5 : ∃ k : ℕ, n = 5 * 31 ^ k
  · obtain ⟨k, rfl⟩ := h5
    exact degrees_five k
  by_cases h7 : ∃ k : ℕ, n = 7 * 127 ^ k
  · obtain ⟨k, rfl⟩ := h7
    exact exists_pentanomial_of_scaled (d := 7) (a := 3) (b := 2) (c := 1) (m := 127) k
      (by decide) (by decide) (by decide) (by decide) (by decide) (A344146MersenneLifts.degree7 k)
  by_cases h13 : ∃ k : ℕ, n = 13 * 8191 ^ k
  · obtain ⟨k, rfl⟩ := h13
    exact exists_pentanomial_of_scaled (d := 13) (a := 5) (b := 2) (c := 1) (m := 8191) k
      (by decide) (by decide) (by decide) (by decide) (by decide) (A344146MersenneLifts.degree13 k)
  by_cases h17 : ∃ k : ℕ, n = 17 * 131071 ^ k
  · obtain ⟨k, rfl⟩ := h17
    exact exists_pentanomial_of_scaled (d := 17) (a := 3) (b := 2) (c := 1) (m := 131071) k
      (by decide) (by decide) (by decide) (by decide) (by decide) (A344146MersenneLifts.degree17 k)
  by_cases h19 : ∃ k : ℕ, n = 19 * 524287 ^ k
  · obtain ⟨k, rfl⟩ := h19
    exact exists_pentanomial_of_scaled (d := 19) (a := 5) (b := 2) (c := 1) (m := 524287) k
      (by decide) (by decide) (by decide) (by decide) (by decide) (A344146MersenneLifts.degree19 k)
  by_cases hlift : ∃ d t e m : ℕ,
      4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
      orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)
  · obtain ⟨d, t, e, m, a, b, c, hdat, hc, hcb, hba, had, hf⟩ :=
      h2 n ⟨hn, h6, h8, h9, h10, h11, h12, h4, h5, h7, h13, h17, h19⟩ hlift
    obtain ⟨_, ht, rfl, hm, ho, hq⟩ := hdat
    exact penta_lift hc hcb hba had hm hf ho (by omega) hq
  · exact h1 n ⟨hn, h6, h8, h9, h10, h11, h12, h4, h5, h7, h13, h17, h19⟩ hlift

end OMA.R_oeis_a344146_R1_H2_R1
