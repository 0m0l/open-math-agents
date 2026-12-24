import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R3
import Mathlib

/-!
# A cube-root sieve for the short square gaps in Brocard's conjecture

This addresses the short-interval step of @theopavlove's R3. Write p < q
for consecutive primes, x = p² and y = q². Remove the multiples of all
primes r with r³ ≤ y from the open interval (x,y). Let S count the survivors.

Every prime in the interval survives by Bertrand's postulate. Every other
survivor is a product d e of primes with d³ > y and d ≤ p < q ≤ e.
Grouping by d gives an exact correction T, a sum of prime-counting
differences on intervals with endpoints divided by d. The use of y-1
keeps the upper endpoint open. Independently, inclusion-exclusion gives
S as a signed sum of floor differences using only primes up to the cube
root of y. The theorem gap_formula proves S = P + T at every index,
where P is the number of primes in (x,y).

The two open estimates concern only the short gaps specified in R3.
In units of (y-x)/log y they ask for S ≥ 3/2 and T ≤ 4/5 eventually.
The resulting bound P ≥ (7/10)(y-x)/log y implies the requested four
primes. Neither analytic estimate is assumed in the finite identities.
-/

namespace BrocardSieve
open Finset Filter ArithmeticFunction

/- A composite survivor has a unique small prime factor and a prime cofactor. -/
/-- Above the cube-root cutoff every composite survivor has just two prime factors. -/
theorem rough_factor {m y : ℕ} (hm : 2 ≤ m) (hy : m < y)
    (rough : y < m.minFac ^ 3) (hc : ¬ m.Prime) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧
      m.minFac ≤ m / m.minFac ∧ m.minFac * (m / m.minFac) = m := by
  have hd := Nat.minFac_prime (show m ≠ 1 by omega)
  have le := Nat.minFac_le_div (by omega : 0 < m) hc
  have prod := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  refine ⟨hd,?_,le,prod⟩
  by_contra bad
  have hb := hd.two_le.trans le
  have hf := Nat.minFac_prime (show m / m.minFac ≠ 1 by omega)
  have hdvd : m / m.minFac ∣ m := ⟨m.minFac, by rw [Nat.mul_comm,prod]⟩
  have hle := Nat.minFac_le_of_dvd hf.two_le
    ((Nat.minFac_dvd (m / m.minFac)).trans hdvd)
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) bad)
  have hcube : m.minFac ^ 3 ≤ m := by
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hsq).trans_eq prod
  exact (hy.trans rough).not_ge hcube

/-- Consecutiveness puts the two factors on opposite sides of the gap. -/
theorem straddling {n m : ℕ}
    (lo : (n.nth Nat.Prime)^2 < m) (hi : m < ((n+1).nth Nat.Prime)^2)
    (rough : ((n+1).nth Nat.Prime)^2 < m.minFac ^ 3) (hc : ¬ m.Prime) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ n.nth Nat.Prime ∧
      (n+1).nth Nat.Prime ≤ m / m.minFac ∧ m.minFac * (m / m.minFac) = m := by
  have hp := Nat.add_two_le_nth_prime n
  have hm : 2 ≤ m := by nlinarith
  obtain ⟨hd,he,le,prod⟩ := rough_factor hm hi rough hc
  have dl : m.minFac < (n+1).nth Nat.Prime := by
    by_contra! h
    exact hi.not_ge (by rw [sq]; exact (Nat.mul_le_mul h (h.trans le)).trans_eq prod)
  have dp := Nat.le_nth_of_lt_nth_succ dl hd
  refine ⟨hd,he,dp,?_,prod⟩
  by_contra! h
  have ep := Nat.le_nth_of_lt_nth_succ h he
  exact lo.not_ge (by rw [sq]; exact prod.symm.trans_le (Nat.mul_le_mul dp ep))

/- Handle strict endpoints with natural-number division. -/
theorem count_quotient {x y d : ℕ} :
    (((Ioc (x/d) ((y-1)/d)).filter Nat.Prime).card) =
      Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d) := by
  generalize x / d = a
  generalize (y - 1) / d = b
  unfold Nat.primeCounting Nat.primeCounting'
  by_cases h : a ≤ b
  · rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hs : (range (a+1)).filter Nat.Prime ⊆ (range (b+1)).filter Nat.Prime :=
      filter_subset_filter _ (range_mono (by omega))
    rw [← card_sdiff_of_subset hs]
    congr 1
    ext n
    simp only [mem_filter, mem_Ioc]
    by_cases hp : n.Prime <;> simp [hp]
    omega
  · rw [Ioc_eq_empty_of_le (by omega : b ≤ a)]
    simp [Nat.sub_eq_zero_of_le (Nat.count_monotone Nat.Prime (show b+1 ≤ a+1 by omega))]

theorem quotient_window {x y d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    e ∈ Ioc (x/d) ((y-1)/d) ↔ x < d*e ∧ d*e < y := by
  rw [mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.mul_comm e d]
  have hp := Nat.mul_pos hd he
  omega

/- Group the composite survivors by their least factor. -/
theorem small_factor {d e : ℕ} (hd : d.Prime) (he : e.Prime) (h : d ≤ e) :
    (d*e).minFac = d := by
  have hf := Nat.minFac_prime (show d*e ≠ 1 from by
    have := Nat.mul_le_mul hd.two_le he.two_le
    omega)
  have hu := Nat.minFac_le_of_dvd hd.two_le (dvd_mul_right d e)
  rcases hf.dvd_mul.mp (Nat.minFac_dvd (d*e)) with h'|h'
  · exact (Nat.prime_dvd_prime_iff_eq hf hd).mp h'
  · exact hu.antisymm (h.trans_eq ((Nat.prime_dvd_prime_iff_eq hf he).mp h').symm)

theorem factor_fiber {n d : ℕ} (hd : d.Prime) (hdp : d ≤ n.nth Nat.Prime)
    (hz : ((n+1).nth Nat.Prime)^2 < d^3) :
    let x := (n.nth Nat.Prime)^2
    let y := ((n+1).nth Nat.Prime)^2
    (((Ioo x y).filter (fun m => y < m.minFac ^ 3 ∧ ¬ m.Prime)).filter
      (fun m => m.minFac = d)).card =
      Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d) := by
  intro x y
  rw [← count_quotient (d:=d)]
  symm
  refine card_bij (fun e _ => d*e) ?_ ?_ ?_
  · intro e he
    obtain ⟨hw,hpe⟩ := mem_filter.mp he
    obtain ⟨lo,hi⟩ := (quotient_window hd.pos hpe.pos).mp hw
    have hde : d ≤ e := by
      by_contra! h
      exact lo.not_ge (by unfold x; rw [sq]; exact Nat.mul_le_mul hdp (h.le.trans hdp))
    have hf := small_factor hd hpe hde
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,
      by rw [hf]; exact ⟨hz,Nat.not_prime_mul hd.ne_one hpe.ne_one⟩⟩,hf⟩
  · intro e₁ _ e₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd.pos h
  · intro m hm
    obtain ⟨hs,hmf⟩ := mem_filter.mp hm
    obtain ⟨hw,hz',hnp⟩ := mem_filter.mp hs
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hw
    obtain ⟨_,he,_,_,hprod⟩ := straddling (n:=n) lo hi hz' hnp
    rw [hmf] at he hprod
    refine ⟨m/d,mem_filter.mpr ⟨(quotient_window hd.pos he.pos).mpr ?_,he⟩,hprod⟩
    rw [hprod]
    exact ⟨lo,hi⟩

theorem composite_sum (n : ℕ) :
    let p := n.nth Nat.Prime
    let x := p^2
    let y := ((n+1).nth Nat.Prime)^2
    ((Ioo x y).filter (fun m => y < m.minFac ^ 3 ∧ ¬ m.Prime)).card =
      ∑ d ∈ (Icc 2 p).filter (fun d => d.Prime ∧ y < d^3),
        (Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d)) := by
  intro p x y
  let D := (Icc 2 p).filter (fun d => d.Prime ∧ y < d^3)
  let C := (Ioo x y).filter (fun m => y < m.minFac ^ 3 ∧ ¬ m.Prime)
  have hmap : Set.MapsTo Nat.minFac (C : Set ℕ) D := by
    intro m hm
    obtain ⟨hw,hz,hc⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hw
    obtain ⟨hd,_,hdp,_,_⟩ := straddling (n:=n) lo hi hz hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.two_le,hdp⟩,hd,hz⟩
  refine (card_eq_sum_card_fiberwise hmap).trans (sum_congr rfl ?_)
  intro d h
  obtain ⟨hw,hd,hz⟩ := mem_filter.mp h
  exact factor_fiber (n:=n) hd (mem_Icc.mp hw).2 hz

/- Bertrand guarantees that the sieve retains every prime in the interval. -/
theorem next_le_twice (n : ℕ) : (n+1).nth Nat.Prime ≤ 2 * n.nth Nat.Prime := by
  have h := Nat.add_two_le_nth_prime n
  obtain ⟨r,hr,hpr,hrp⟩ := Nat.exists_prime_lt_and_le_two_mul (n.nth Nat.Prime) (by omega)
  by_contra! hq
  exact hpr.not_ge (Nat.le_nth_of_lt_nth_succ (hrp.trans_lt hq) hr)

theorem prime_survives {n m : ℕ} (lo : (n.nth Nat.Prime)^2 < m) (hm : m.Prime) :
    ((n+1).nth Nat.Prime)^2 < m.minFac^3 := by
  rw [hm.minFac_eq]
  have hp := Nat.add_two_le_nth_prime n
  have hq := next_le_twice n
  have hqm : (n+1).nth Nat.Prime < m := by nlinarith
  have hs := Nat.pow_lt_pow_left hqm (by decide : 2 ≠ 0)
  exact hs.trans_le (Nat.pow_le_pow_right hm.pos (by decide : 2 ≤ 3))

/-- A finite identity valid even at n = 0. -/
theorem sieve_identity (n : ℕ) :
    let p := n.nth Nat.Prime
    let x := p^2
    let y := ((n+1).nth Nat.Prime)^2
    ((Ioo x y).filter (fun m => y < m.minFac ^ 3)).card =
      ((Ioo x y).filter Nat.Prime).card +
      ∑ d ∈ (Icc 2 p).filter (fun d => d.Prime ∧ y < d^3),
        (Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d)) := by
  intro p x y
  let S := (Ioo x y).filter (fun m => y < m.minFac ^ 3)
  have primes : S.filter Nat.Prime = (Ioo x y).filter Nat.Prime := by
    ext m
    simp only [S,mem_filter,mem_Ioo]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,prime_survives (n:=n) h.1.1 h.2⟩,h.2⟩⟩
  have hc := card_filter_add_card_filter_not (s:=S) Nat.Prime
  rw [primes] at hc
  refine hc.symm.trans (congrArg (_ + ·) ?_)
  unfold S
  rw [filter_filter]
  exact composite_sum n

/- Counting multiples uses the same interval convention. -/
theorem count_multiples {x y d : ℕ} (hd : 0 < d) :
    ((Ioo x y).filter (fun m => d ∣ m)).card = (y-1)/d - x/d := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun e _ => d * e)
  · intro e he
    have hp : 0 < e := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp he).1
    exact mem_filter.mpr ⟨mem_Ioo.mpr ((quotient_window hd hp).mp he), dvd_mul_right d e⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro m hm
    obtain ⟨h, e, rfl⟩ := mem_filter.mp hm
    have hp : 0 < e := by
      by_contra! hn
      rw [show e = 0 by omega, mul_zero] at h
      exact Nat.not_lt_zero _ (mem_Ioo.mp h).1
    exact ⟨e, (quotient_window hd hp).mpr (mem_Ioo.mp h), rfl⟩

/- Relate the least prime factor to the product of sieving primes. -/
theorem rough_iff {m y : ℕ} (hm : 2 ≤ m) :
    y < m.minFac ^ 3 ↔
      Nat.Coprime m (∏ r ∈ (Icc 2 y).filter (fun r => r.Prime ∧ r^3 ≤ y), r) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hy r hr
    obtain ⟨_, hp, hr3⟩ := mem_filter.mp hr
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hy.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 3).trans hr3)
  · intro h
    by_contra! hle
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hmy := (Nat.le_self_pow (by decide : 3 ≠ 0) m.minFac).trans hle
    have hc := h m.minFac (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hmy⟩, hp, hle⟩)
    exact hp.coprime_iff_not_dvd.mp hc.symm (Nat.minFac_dvd m)

theorem sieve_product_pos (y : ℕ) :
    0 < ∏ r ∈ (Icc 2 y).filter (fun r => r.Prime ∧ r^3 ≤ y), r := by
  exact prod_pos fun _ hr => (mem_filter.mp hr).2.1.pos

/- Möbius inversion gives a finite inclusion-exclusion identity. -/
theorem coprime_indicator {M : ℕ} (hM : 0 < M) (m : ℕ) :
    (if Nat.Coprime m M then (1 : ℤ) else 0) =
      ∑ d ∈ M.divisors, if d ∣ m then moebius d else 0 := by
  have hd : (M.divisors.filter (fun d => d ∣ m)) = (m.gcd M).divisors := by
    have hg := Nat.gcd_pos_of_pos_right m hM
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,hg.ne'⟩,fun h => ⟨⟨h.1.2,hM.ne'⟩,h.1.1⟩⟩
  rw [← sum_filter,hd,← coe_zeta_mul_apply,coe_zeta_mul_moebius,one_apply]

theorem sifted_card {M : ℕ} (hM : 0 < M) (A : Finset ℕ) :
    ((A.filter (fun m => Nat.Coprime m M)).card : ℤ) =
      ∑ d ∈ M.divisors, moebius d * ((A.filter (fun m => d ∣ m)).card : ℤ) := by
  calc
    _ = ∑ m ∈ A, if Nat.Coprime m M then (1 : ℤ) else 0 := by simp
    _ = ∑ d ∈ M.divisors, ∑ m ∈ A, if d ∣ m then moebius d else 0 := by
      simp_rw [coprime_indicator hM]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/- Combine the two evaluations of the sifted set. -/
/-- Evaluate the sieve using only the small primes and integer quotients. -/
theorem floor_sum {x y : ℕ} (hx : 1 ≤ x) :
    let M := ∏ r ∈ (Icc 2 y).filter (fun r => r.Prime ∧ r^3 ≤ y), r
    (∑ d ∈ M.divisors, moebius d * (((y-1)/d - x/d : ℕ) : ℤ)) =
      (((Ioo x y).filter (fun m => y < m.minFac^3)).card : ℤ) := by
  intro M
  have hs : (Ioo x y).filter (fun m => y < m.minFac^3) =
      (Ioo x y).filter (fun m => Nat.Coprime m M) := by
    refine filter_congr fun m h => rough_iff (hx.trans_lt (mem_Ioo.mp h).1)
  rw [hs,sifted_card (sieve_product_pos y)]
  refine sum_congr rfl fun d hd => ?_
  rw [count_multiples (Nat.pos_of_mem_divisors hd)]

/-- This identity does not require any short-interval estimate. -/
theorem gap_formula (n : ℕ) :
    let p := n.nth Nat.Prime
    let x := p^2
    let y := ((n+1).nth Nat.Prime)^2
    let M := ∏ r ∈ (Icc 2 y).filter (fun r => r.Prime ∧ r^3 ≤ y), r
    (∑ d ∈ M.divisors, moebius d * (((y-1)/d - x/d : ℕ) : ℤ)) =
      (((Ioo x y).filter Nat.Prime).card : ℤ) +
      ((∑ d ∈ (Icc 2 p).filter (fun d => d.Prime ∧ y < d^3),
        (Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d)) : ℕ) : ℤ) := by
  intro p x y M
  have hp := Nat.add_two_le_nth_prime n
  have hx : 1 ≤ x := by unfold x p; nlinarith
  have h := floor_sum (y:=y) hx
  refine h.trans ?_
  rw [← Nat.cast_add]
  exact congrArg Nat.cast (sieve_identity n)

/- An elementary lower bound for the width in units of log y. -/
theorem log_width : ∀ᶠ n : ℕ in atTop,
    let p := n.nth Nat.Prime
    let q := (n+1).nth Nat.Prime
    0 < Real.log ((q^2 : ℕ) : ℝ) ∧
      10 * Real.log ((q^2 : ℕ) : ℝ) < ((q^2 - p^2 : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1000 : ℕ)] with n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p < q := hm (Nat.lt_succ_self n)
  have hq : 1000 ≤ q := hn.trans ((Nat.le_succ n).trans (hm.id_le _))
  have hqr : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  have hpr : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hpos : 0 < (q : ℝ) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) / 20 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at hlog
  have hc := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)
  change 0 < Real.log (↑(q^2) : ℝ) ∧ 10 * Real.log (↑(q^2) : ℝ) < (↑(q^2 - p^2) : ℝ)
  rw [Nat.cast_sub (Nat.pow_le_pow_left hpq.le 2), Nat.cast_pow, Nat.cast_pow, Real.log_pow]
  norm_num
  constructor
  · exact Real.log_pos (by linarith)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (show 0 ≤ (q : ℝ) + p - 1 by linarith [Nat.cast_nonneg (α := ℝ) p])]

end BrocardSieve

open Filter Finset BrocardSieve

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R3_H2_R1

/-- A lower bound on a signed sum of floor differences over divisors of a primorial. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  let x := (n.nth Nat.Prime)^2
  let y := ((n+1).nth Nat.Prime)^2
  let M := ∏ r ∈ (Icc 2 y).filter (fun r => r.Prime ∧ r^3 ≤ y), r
  y ≤ x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) →
    3 * ((y - x : ℕ) : ℝ) ≤
      2 * Real.log y * ((∑ d ∈ M.divisors, ArithmeticFunction.moebius d *
        (((y-1)/d - x/d : ℕ) : ℤ) : ℤ) : ℝ)

/-- An upper bound on a sum of prime counts over smaller intervals.
No pointwise bound on an individual summand is required. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let p := n.nth Nat.Prime
  let x := p^2
  let y := ((n+1).nth Nat.Prime)^2
  y ≤ x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) →
    5 * Real.log y * ((∑ d ∈ (Icc 2 p).filter (fun d => d.Prime ∧ y < d^3),
      (Nat.primeCounting ((y-1)/d) - Nat.primeCounting (x/d)) : ℕ) : ℝ) ≤
      4 * ((y - x : ℕ) : ℝ)

/-- The two estimates give a quantitative lower bound on the prime count. -/
theorem lower_bound (h₁ : H1) (h₂ : H2) : ∀ᶠ n : ℕ in atTop,
    let x := (n.nth Nat.Prime)^2
    let y := ((n+1).nth Nat.Prime)^2
    y ≤ x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) →
      7 * ((y - x : ℕ) : ℝ) ≤
        10 * Real.log y * (((Ioo x y).filter Nat.Prime).card : ℝ) := by
  filter_upwards [h₁,h₂] with n hS hT
  intro x y hw
  have hs := hS hw
  have ht := hT hw
  have hi := gap_formula n
  dsimp only at hi
  rw [hi, Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add] at hs
  unfold x y
  linarith only [hs,ht]

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R3.H2 := by
  intro h₁ h₂
  filter_upwards [lower_bound h₁ h₂,log_width] with n h hlog
  intro x y hw
  obtain ⟨hpos,hwidth⟩ := hlog
  have hl := h hw
  by_contra! hsmall
  have hc : (((Ioo x y).filter Nat.Prime).card : ℝ) < 4 := by exact_mod_cast hsmall
  have hlt := mul_lt_mul_of_pos_left hc hpos
  unfold x y at hlt
  linarith only [hl,hwidth,hlt,hpos]

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R3_H2_R1
