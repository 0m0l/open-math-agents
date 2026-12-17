import OMAReductions.R_oeis_a396456_R1
import Mathlib



namespace PrimeCompleteMersenne
open OMA.S_oeis_a396456

private theorem downward {b m p q : ℕ} (hc : PrimeComplete (2^b*(2^m-1)))
    (hp : p.Prime) (hp2 : ¬ p ∣ 2) (hq : q.Prime) (hqM : q ∣ 2^m-1) (hle : p ≤ q) :
    p ∣ 2^m-1 :=
  (hp.dvd_mul.mp (hc.2 p q hp hq (dvd_mul_of_dvd_right hqM _) hle)).resolve_left
    (fun h => hp2 (hp.dvd_of_dvd_pow h))

private theorem period {p d n : ℕ} (h : 2^d ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%d) [MOD p] := by
  calc
    2^n = 2^(n%d)*(2^d)^(n/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%d)*1^(n/d) [MOD p] := (h.pow (n/d)).mul_left _
    _ = _ := by simp

theorem order_dvd {p d n : ℕ} (hd : 0 < d) (hper : 2^d ≡ 1 [MOD p])
    (hfirst : ∀ i : Fin d, 2^i.val % p = 1 % p → i.val = 0)
    (h : p ∣ 2^n-1) : d ∣ n := by
  have hn := ((Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr h).symm
  have hc := (period (n := n) hper).symm.trans hn
  exact Nat.dvd_of_mod_eq_zero (hfirst ⟨_,Nat.mod_lt n hd⟩ hc)

private theorem odd_part_large {t : ℕ} (ht : Odd t) (h3 : 3 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^t-1 ∧ 7 ≤ q := by
  have ht2 : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have he : ¬2 ∣ t := fun h => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h)
  have hsize : 7 ≤ 2^t-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) h3; omega
  let q := (2^t-1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : q ∣ 2^t-1 := Nat.minFac_dvd _
  refine ⟨q,hp,hq,?_⟩
  by_contra! hsmall
  have hlow := hp.two_le
  interval_cases q
  · omega
  · exact he (order_dvd (d := 2) (by decide) (by decide) (by decide) hq)
  · exact (by decide : ¬Nat.Prime 4) hp
  · exact he (dvd_trans (by decide : 2 ∣ 4)
      (order_dvd (d := 4) (by decide) (by decide) (by decide) hq))
  · exact (by decide : ¬Nat.Prime 6) hp

private theorem small_or_large_prime {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ 2^m-1 ∧ 7 ≤ q := by
  by_cases hm : m=0
  · subst m
    simpa using hc.1
  obtain ⟨k,t,ht,hform⟩ := Nat.exists_eq_two_pow_mul_odd hm
  by_cases h : t=1
  · rw [h,mul_one] at hform
    by_cases hk : k<3
    · interval_cases k <;> norm_num at hform <;> omega
    · right; right; right
      have h8 : 8 ∣ m := hform ▸ (pow_dvd_pow 2 (show 3 ≤ k by omega))
      exact ⟨17,by decide,dvd_trans (by decide : 17 ∣ 2^8-1)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 h8),by decide⟩
  · right; right; right
    obtain ⟨s,hs⟩ := ht
    obtain ⟨q,hq,hd,hbig⟩ := odd_part_large (t := t) ⟨s,hs⟩ (by omega)
    exact ⟨q,hq,dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 2
      (show t ∣ m by rw [hform]; exact dvd_mul_left _ _)),hbig⟩

set_option maxRecDepth 8192 in
/-- A nonexceptional exponent must be a multiple of 127 and every odd prime up
to the Mersenne prime of exponent 127 must divide the original Mersenne number. -/
theorem prime_barrier {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨
      (127 ∣ m ∧ ∀ p : ℕ, p.Prime → 2 < p → p ≤ 2^127-1 → p ∣ 2^m-1) := by
  rcases small_or_large_prime hc with h|h|h|⟨q,hq,hd,hbig⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  have h7 := downward hc (p := 7) (by decide) (by decide) hq hd hbig
  have h5 := downward hc (p := 5) (by decide) (by decide) hq hd (by omega)
  have h3m := order_dvd (d := 3) (by decide) (by decide) (by decide) h7
  have h4m := order_dvd (d := 4) (by decide) (by decide) (by decide) h5
  have h12 : 12 ∣ m := by omega
  have h13 := dvd_trans (by decide : 13 ∣ 2^12-1) (Nat.pow_sub_one_dvd_pow_sub_one 2 h12)
  have h11 := downward hc (p := 11) (by decide) (by decide) (by decide) h13 (by decide)
  have h10m := order_dvd (d := 10) (by decide) (by decide) (by decide) h11
  have h60 : 60 ∣ m := by omega
  have h1321 := dvd_trans (by decide : 1321 ∣ 2^60-1) (Nat.pow_sub_one_dvd_pow_sub_one 2 h60)
  have h509 := downward hc (p := 509) (by norm_num) (by decide) (by norm_num) h1321 (by decide)
  have h508 := order_dvd (d := 508) (by decide) (by decide +kernel) (by decide +kernel) h509
  have h127 : 127 ∣ m := dvd_trans (by decide : 127 ∣ 508) h508
  refine ⟨h127,?_⟩
  intro p hp hlarge hle
  have hM : (mersenne 127).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  exact downward hc hp (fun h => (Nat.le_of_dvd (by decide : 0<2) h).not_gt hlarge)
    hM (Nat.pow_sub_one_dvd_pow_sub_one 2 h127) hle

end PrimeCompleteMersenne

namespace PrimeCompleteMersenne
open OMA.S_oeis_a396456

/-- A common prime divisor of M_r and M_m forces r to divide m when r is prime. -/
theorem prime_exponent_of_shared_factor {r m q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hqr : q ∣ 2^r-1) (hqm : q ∣ 2^m-1) : r ∣ m := by
  by_contra hn
  have hc := (hr.coprime_iff_not_dvd.mpr hn).gcd_eq_one
  have hd := Nat.dvd_gcd hqr hqm
  rw [Nat.pow_sub_one_gcd_pow_sub_one,hc] at hd
  exact hq.not_dvd_one (by simpa using hd)

private theorem primorial_of_primes {k x : ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ x) :
    primorial k ∣ x := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hp
    exact h p hr (Finset.mem_range_succ_iff.mp hl)

/-- Every possible exceptional exponent is a multiple of the primorial of 127. -/
theorem primorial_barrier {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨ primorial 127 ∣ m := by
  rcases prime_barrier hc with h|h|h|⟨_,allp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  apply primorial_of_primes
  intro r hr hrle
  have hr2 := hr.two_le
  have hM : 3 ≤ 2^r-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) hr2; omega
  let q := (2^r-1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ 2^r-1 := Nat.minFac_dvd _
  have hodd : ¬2 ∣ 2^r-1 := by have := dvd_pow_self 2 hr.ne_zero; omega
  have h2 : 2 < q := by
    have := hq.two_le
    exact lt_of_le_of_ne this (fun e => hodd (e ▸ hd))
  have hle : q ≤ 2^127-1 := (Nat.le_of_dvd (by omega) hd).trans
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) hrle) 1)
  exact prime_exponent_of_shared_factor hr hq hd (allp q hq h2 hle)

/-- A prime divisor at or above k forces every prime up to k into twice the odd part. -/
theorem primorial_dvd_twice {b m q k : ℕ} (hc : PrimeComplete (2^b*(2^m-1)))
    (hq : q.Prime) (hd : q ∣ 2^m-1) (hk : k ≤ q) :
    primorial k ∣ 2*(2^m-1) := by
  apply primorial_of_primes
  intro p hp hpk
  by_cases h : p=2
  · subst p
    exact dvd_mul_right _ _
  · have hnot : ¬p ∣ 2 := fun hh => h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.ne_one)
    exact dvd_mul_of_dvd_right (downward hc hp hnot hq hd (hpk.trans hk)) 2

end PrimeCompleteMersenne


/-! A factorial ratio with period 30 improves the elementary lcm lower bound.
Each prime-power layer contributes at most one to the ratio. -/
namespace ChebyshevThirty
open Nat Finset Chebyshev

private theorem floor_bound (n : ℕ) :
    n + n/30 ≤ n/2 + n/3 + n/5 + 1 := by
  have he := Nat.mod_add_div n 30
  have hlt : n%30 < 30 := Nat.mod_lt _ (by decide)
  generalize n%30 = r at he hlt
  interval_cases r <;> omega

private theorem div_scale (k d c : ℕ) (hc : 0<c) : ((c*k)/d)/c = k/d := by
  calc
    _ = ((c*k)/c)/d := by simp only [Nat.div_div_eq_div_mul,Nat.mul_comm d c]
    _ = _ := by rw [Nat.mul_div_cancel_left _ hc]

private theorem layer (k d : ℕ) :
    30*k/d + k/d ≤ 15*k/d + 10*k/d + 6*k/d + 1 := by
  have h := floor_bound (30*k/d)
  have f (c t : ℕ) (hc : 0<c) (hct : c*t=30) :
      ((30*k)/d)/c = (t*k)/d := by rw [←hct,Nat.mul_assoc,div_scale _ _ _ hc]
  rw [f 30 1 (by decide) (by decide),f 2 15 (by decide) (by decide),
    f 3 10 (by decide) (by decide),f 5 6 (by decide) (by decide),one_mul] at h
  exact h

private theorem ratio_dvd (k : ℕ) :
    (30*k).factorial*k.factorial ∣
      ((15*k).factorial*(10*k).factorial*(6*k).factorial)*lcmUpto (30*k) := by
  have hD : (15*k).factorial*(10*k).factorial*(6*k).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero _) k.factorial_ne_zero)
    (mul_ne_zero hD (lcmUpto_ne_zero _))]
  intro p hp
  let L := Nat.log p (30*k)
  have f (a : ℕ) (ha : a ≤ 30*k) :
      a.factorial.factorization p = ∑ i ∈ Ico 1 (L+1), a/(p^i) :=
    Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right ha))
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) k.factorial_ne_zero,
    Nat.factorization_mul hD (lcmUpto_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add,Pi.add_apply, factorization_lcmUpto _ hp]
  rw [f (30*k) (by omega), f k (by omega), f (15*k) (by omega), f (10*k) (by omega),
    f (6*k) (by omega)]
  have hs := Finset.sum_le_sum (s := Ico 1 (L+1)) (fun i _ => layer k (p^i))
  simpa [Finset.sum_add_distrib, Nat.card_Ico,L] using hs

private theorem ratio_step (k : ℕ) :
    2^32*((15*k+1).ascFactorial 15*(10*k+1).ascFactorial 10*(6*k+1).ascFactorial 6)
      ≤ (30*k+1).ascFactorial 30*(k+1) := by
  simp only [Nat.ascFactorial]
  ring_nf
  omega

private theorem factorial_step (d k : ℕ) :
    (d*(k+1)).factorial = (d*k).factorial*(d*k+1).ascFactorial d := by
  rw [Nat.factorial_mul_ascFactorial, Nat.mul_add, Nat.mul_one]

private theorem ratio_growth (k : ℕ) :
    2^(32*k)*((15*k).factorial*(10*k).factorial*(6*k).factorial) ≤
      (30*k).factorial*k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 32*(k+1)=32*k+32 by omega,pow_add,factorial_step 15,factorial_step 10,
      factorial_step 6, factorial_step 30, Nat.factorial_succ]
    have h := Nat.mul_le_mul ih (ratio_step k)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- At every multiple of thirty, the lcm of 1,...,30k exceeds 2^(32k). -/
theorem lcm_lower (k : ℕ) : 2^(32*k) ≤ lcmUpto (30*k) := by
  have hp := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (15*k)) (Nat.factorial_pos (10*k))) (Nat.factorial_pos (6*k))
  have h := (ratio_growth k).trans (Nat.le_of_dvd (Nat.mul_pos hp (lcmUpto_pos _)) (ratio_dvd k))
  rw [Nat.mul_comm _ (lcmUpto _)] at h
  exact Nat.le_of_mul_le_mul_right h hp

end ChebyshevThirty
namespace ChebyshevThirty
open Real Chebyshev

private theorem error_bound {x : ℝ} (hx : 2^40 ≤ x) :
    2 * √x * log x ≤ x / 100 := by
  let t := √(√x)
  have hx0 : 0 ≤ x := by linarith
  have ht2 : t^2 = √x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t^4 = x := by rw [show t^4=(t^2)^2 by ring, ht2,Real.sq_sqrt hx0]
  have ht : 1024 ≤ t := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    norm_num at hx ⊢
    exact hx
  have htlog : log x ≤ 4*t := by
    rw [←ht4,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (show 0<t by linarith)]
  have he := mul_le_mul_of_nonneg_left htlog (show 0 ≤ 2*√x by positivity)
  have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ t^3 by positivity)
  rw [←ht2] at he ⊢
  nlinarith only [he,hh,ht4,show 0≤t^3 by positivity]

/-- At every multiple of thirty above 2^40 the primorial beats twice the Mersenne number. -/
theorem primorial_lower (k : ℕ) (hk : 2^40 ≤ 30*k) :
    2*(2^(30*k)-1) < primorial (30*k) := by
  let m := 30*k
  have hm : 2^40 ≤ m := hk
  have hr : (2:ℝ)^40 ≤ (m : ℝ) := by exact_mod_cast hm
  have herr := error_bound hr
  have hpsi : (32*k : ℕ)*Real.log 2 ≤ Chebyshev.psi (m : ℝ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^(32*k))
      (show (2:ℝ)^(32*k) ≤ (Nat.lcmUpto m : ℝ) by exact_mod_cast lcm_lower k)
    simpa only [Real.log_pow] using h
  have ht := Chebyshev.psi_sub_theta_le (x := (m : ℝ)) (by linarith)
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at ht
  have hlog : Real.log ((2:ℝ)^(m+1)) < Real.log (primorial m) := by
    rw [Real.log_pow]
    dsimp [m] at *
    push_cast at *
    have hl := Real.log_two_gt_d9
    have hkpos : 1 ≤ (k:ℝ) := by linarith
    have hgap := mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0 ≤ Real.log 2 - 0.6 by linarith)
    nlinarith
  have hstrong : 2^(m+1) < primorial m := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos m)).mp hlog
  rw [pow_succ] at hstrong
  change 2*(2^m-1) < primorial m
  omega

end ChebyshevThirty
namespace CyclotomicLargePrime
open Nat Polynomial
private noncomputable def value (m : ℕ) := ((cyclotomic m ℤ).eval 2).natAbs

private theorem abs_mersenne (n : ℕ) : ((2:ℤ)^n-1).natAbs = 2^n-1 := by
  have H := Int.natAbs_natCast_sub_natCast_of_ge (Nat.one_le_pow n 2 (by decide))
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using H

private theorem small_vs_totient {n : ℕ} (hn : 0 < n) : n ≤ 2*2^n.totient := by
  obtain ⟨k,t,ht,hform⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have htpos : 0 < t := by obtain ⟨j,hj⟩ := ht; omega
  have hf := Nat.totient_pos.mpr htpos
  have hpow : 1 < 2^t.totient := Nat.one_lt_pow hf.ne' (by decide)
  have hc := ht.coprime_two_left
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp (Nat.ModEq.pow_totient hc).symm
  have hbound : t ≤ 2^t.totient := by have := Nat.le_of_dvd (by omega) hd; omega
  rw [hform,Nat.totient_mul (hc.pow_left k)]
  cases k with
  | zero => simp; omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub,mul_one]
    have hk := k.lt_two_pow_self
    have H : k+t.totient ≤ 2^k*t.totient := by
      have hh := Nat.mul_le_mul_right t.totient (show k+1≤2^k by omega)
      have := Nat.mul_le_mul_left k hf
      nlinarith
    have HH := Nat.pow_le_pow_right (by decide : 0 < 2) H
    rw [pow_add] at HH
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (2^k) hbound,HH]

private theorem geom_four {j : ℕ} (hj : 4≤j) : 4*2^j ≤ 3^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,pow_add]
  have h := Nat.pow_le_pow_left (by decide : 2≤3) i
  norm_num
  omega

private theorem large_value {d : ℕ} (hd : 0 < d) (he : 2∣d) (h5 : 5∣d) :
    d*2 < value (d*2) := by
  have hd5 := Nat.le_of_dvd hd h5
  have hf := Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd h5)
  have hphi : 4≤d.totient := by exact (show 4=Nat.totient 5 by decide) ▸ hf
  have hlt := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := d) (q := 4) (by omega) (by decide)
  change 3^d.totient < ((cyclotomic d ℤ).eval 4).natAbs at hlt
  have hX : value (d*2) = ((cyclotomic d ℤ).eval 4).natAbs := by
    unfold value
    rw [←Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two he,Polynomial.expand_eval]
    rfl
  rw [hX]
  exact lt_of_le_of_lt (by nlinarith only [small_vs_totient hd,geom_four hphi]) hlt

private theorem product_dvd {m e : ℕ} (he : e ∣ m) (hlt : e < m) :
    (2^e-1)*value m ∣ 2^m-1 := by
  have hh := Polynomial.eval_dvd (x := (2:ℤ))
    (Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨he,hlt⟩))
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one] at hh
  have H := Int.natAbs_dvd_natAbs.mpr hh
  simpa only [Int.natAbs_mul,abs_mersenne,value] using H

private theorem value_dvd {m : ℕ} (hm : 1 < m) : value m ∣ 2^m-1 := by
  simpa using product_dvd (one_dvd m) hm

private theorem descent {p e : ℕ} (hp : p.Prime) (h : p ∣ 2^(e*p)-1) :
    p ∣ 2^e-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := (ZMod.natCast_eq_natCast_iff 1 (2^(e*p)) p).mpr
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr h)
  rw [pow_mul,Nat.cast_pow,ZMod.pow_card] at hc
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
    ((ZMod.natCast_eq_natCast_iff 1 (2^e) p).mp hc)

private theorem valuation_at_bad_prime {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hpm : p∣m) (hv : p∣value m) : (value m).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,he⟩ := hpm
  have hep : 0 < e := by
    by_contra! h
    have hz : e=0 := by omega
    rw [hz,mul_zero] at he
    omega
  have heq : m=e*p := by simpa [Nat.mul_comm] using he
  have hd := dvd_trans hv (value_dvd hm)
  have hp2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show m≠0 by omega)
    have := Nat.one_le_pow m 2 (by decide)
    omega
  have ha := descent hp (heq ▸ hd)
  have hgt : 1 < 2^e := Nat.one_lt_pow hep.ne' (by decide)
  have hn : ¬p∣2^e := fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hgt ha hn hp.ne_zero
  simp only [one_pow,←pow_mul,←heq,padicValNat.self hp.one_lt] at hlte
  have hel : e < m := by rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hep
  have hpdt := product_dvd (heq ▸ dvd_mul_right e p) hel
  have hnz : 2^m-1≠0 := by have := Nat.one_lt_pow (show m≠0 by omega) (by decide : 1 < 2); omega
  have hnz2 := ne_zero_of_dvd_ne_zero hnz hpdt
  have hfac := (Nat.factorization_le_iff_dvd hnz2 hnz).mpr hpdt p
  rw [Nat.factorization_mul (by omega) (right_ne_zero_of_mul hnz2)] at hfac
  simp only [Finsupp.coe_add,Pi.add_apply, Nat.factorization_def _ hp] at hfac ⊢
  omega

private theorem order_prime {p m : ℕ} (hp : p.Prime) (hn : ¬p∣m) (hv : p∣value m)
    (hm : 1 < m) : m≤p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (m : ZMod p) := NeZero.of_not_dvd (ZMod p) hn
  have hroot : Polynomial.IsRoot (cyclotomic m (ZMod p)) 2 := by
    rw [Polynomial.IsRoot.def]
    have hcast : (2 : ZMod p) = (Int.castRingHom (ZMod p)) 2 := by norm_num
    rw [hcast]
    rw [←Polynomial.map_cyclotomic_int m (ZMod p), Polynomial.eval_map, Polynomial.eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact_mod_cast hv
  have hodd : ¬p∣2 := by
    intro ht
    have h2 := (Nat.dvd_prime Nat.prime_two).mp ht |>.resolve_left hp.ne_one
    subst p
    have hvM := dvd_trans hv (value_dvd hm)
    have := dvd_pow_self 2 (show m≠0 by omega)
    have := Nat.one_le_pow m 2 (by decide)
    omega
  have hz : (2 : ZMod p) ≠ 0 := by exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hodd)
  have hg := ZMod.orderOf_dvd_card_sub_one hz
  rw [← (Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf] at hg
  have := Nat.le_of_dvd (by have := hp.two_le; omega) hg
  omega

/-- A primitive prime divisor at an exponent divisible by 4 and 10. -/
theorem large_prime {d : ℕ} (hd : 0 < d) (he : 2∣d) (h5 : 5∣d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^(d*2)-1 ∧ d*2 ≤ p := by
  let m := d*2
  have hm : 1 < m := by dsimp [m]; omega
  have hlarge := large_value hd he h5
  change m < value m at hlarge
  by_contra! hn
  have hdiv : value m ∣ m := by
    rw [← Nat.factorization_prime_le_iff_dvd (by omega) (by omega)]
    intro p hp
    by_cases h : p∣value m
    · have hpM := dvd_trans h (value_dvd hm)
      have hbad : p∣m := by by_contra hpm; exact (hn p hp hpM).not_ge (order_prime hp hpm h hm)
      have hpos := (Nat.Prime.factorization_pos_of_dvd hp (by omega : m≠0) hbad)
      exact (valuation_at_bad_prime hp hm hbad h).trans hpos
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      omega
  exact hlarge.not_ge (Nat.le_of_dvd (by omega) hdiv)

end CyclotomicLargePrime

theorem OMA.solution : OMA.R_oeis_a396456_R1.H1 := by
  intro b m _ hc
  rcases PrimeCompleteMersenne.primorial_barrier hc with h|h|h|hmul
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  have hm : 0 < m := by
    by_contra! h
    have hz : m=0 := by omega
    subst m
    simpa using hc.1
  rcases PrimeCompleteMersenne.prime_barrier hc with h|h|h|⟨_,allp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  have h5 := allp 5 (by decide) (by decide) (by decide +kernel)
  have h4 : 4∣m := PrimeCompleteMersenne.order_dvd (d := 4) (by decide) (by decide) (by decide) h5
  have h30 := dvd_trans (by decide +kernel : 30 ∣ primorial 127) hmul
  have hsize := (show 2^40 ≤ primorial 127 by decide +kernel).trans (Nat.le_of_dvd hm hmul)
  obtain ⟨k,hk⟩ := h30
  have heq : m=(m/2)*2 := by omega
  obtain ⟨p,hp,hdiv,hle⟩ := CyclotomicLargePrime.large_prime
    (d := m/2) (by omega) (by omega) (by omega)
  rw [←heq] at hdiv hle
  have hd := PrimeCompleteMersenne.primorial_dvd_twice hc hp hdiv hle
  have hpos : 0<2*(2^m-1) := by
    have := Nat.one_lt_pow hm.ne' (by decide : 1<2)
    omega
  have hb := Nat.le_of_dvd hpos hd
  rw [hk] at hb hsize
  exact False.elim ((ChebyshevThirty.primorial_lower k hsize).not_ge hb)
