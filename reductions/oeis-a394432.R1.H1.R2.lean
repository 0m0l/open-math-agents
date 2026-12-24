import OMAReductions.R_oeis_a394432_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic

/-!
# Least modulus for square inputs to the order test

This reduction verifies every square input below `2^3001`. The remaining
hypotheses concern nonsquare inputs and squares beyond that bound.
For squares, the order at an even or mixed modulus is at most a quarter
of that modulus. A product of safe primes in each dyadic band then guarantees
an eligible odd prime under this cutoff. The certificates use exact natural
arithmetic and coprimality with a factorial to verify the listed primes.

The modular-order and threshold lemmas marked below follow the earlier
reduction by @ordinarybob. The square-band approach was checked with an independent
mathematical second opinion.
-/


namespace OMA.R_oeis_a394432_R1_H1_R2

open OMA.S_oeis_a394432

private theorem period_iff (number modulus period : ℕ) :
    (number : ZMod modulus) ^ period = 1 ↔ 1 ≡ number ^ period [MOD modulus] := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

private theorem divisor_order {smaller modulus : ℕ} (number : ℕ) (divides : smaller ∣ modulus) :
    orderOf (number : ZMod smaller) ∣ orderOf (number : ZMod modulus) := by
  apply orderOf_dvd_of_pow_eq_one
  apply (period_iff _ _ _).mpr
  exact ((period_iff _ _ _).mp (pow_orderOf_eq_one (number : ZMod modulus))).of_dvd divides

private theorem crt_order (number : ℕ) {left right : ℕ} (coprime : left.Coprime right) :
    orderOf (number : ZMod (left * right)) = Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right)) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [period_iff, ← Nat.modEq_and_modEq_iff_modEq_mul coprime]
    exact ⟨(period_iff _ _ _).mp (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)),
      (period_iff _ _ _).mp (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))⟩
  · exact Nat.lcm_dvd (divisor_order number (Nat.dvd_mul_right left right))
      (divisor_order number (Nat.dvd_mul_left right left))

private theorem threshold_gt_two {number : ℕ} (large : 3 ≤ number) : 2 < threshold number := by
  have largeReal : (3 : ℝ) ≤ number := by exact_mod_cast large
  have bigger : (2 : ℝ) ^ 3 < (number : ℝ) ^ 2 := by nlinarith [sq_nonneg ((number : ℝ) - 3)]
  have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : 0 < (2 : ℝ) ^ 3) bigger
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at logs
  norm_num at logs
  unfold threshold
  nlinarith [sq_nonneg (Real.logb 2 (number : ℝ) - 3 / 2)]

private theorem two_base : IsTerm 2 1 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun modulus member => member.1⟩
  have unit : ((2 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [unit, orderOf_one]
  norm_num [threshold, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]



private theorem totient_returns {b m : ℕ} (hc : b.Coprime m) :
    (b : ZMod m) ^ m.totient = 1 :=
  (period_iff _ _ _).mpr (Nat.ModEq.pow_totient hc).symm

private theorem square_order_pos {b m : ℕ} (hm : 0 < m) (hc : b.Coprime m) :
    0 < orderOf ((b ^ 2 : ℕ) : ZMod m) := by
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨m.totient, Nat.totient_pos.mpr hm, totient_returns (hc.pow_left 2)⟩

theorem square_order_dvd_half_totient {b m : ℕ} (hm : 2 < m) (hc : b.Coprime m) :
    orderOf ((b ^ 2 : ℕ) : ZMod m) ∣ m.totient / 2 := by
  have he : 2 * (m.totient / 2) = m.totient := by
    obtain ⟨k, hk⟩ := Nat.totient_even hm
    omega
  apply orderOf_dvd_of_pow_eq_one
  rw [Nat.cast_pow, ← pow_mul, he]
  exact totient_returns hc

private theorem square_order_bound {b m : ℕ} (hm : 2 < m) (hc : b.Coprime m) :
    2 * orderOf ((b ^ 2 : ℕ) : ZMod m) ≤ m.totient := by
  have hp : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := Nat.totient_even hm
  have hb := Nat.le_of_dvd (show 0 < m.totient / 2 by omega) (square_order_dvd_half_totient hm hc)
  omega

theorem square_order_lt_quarter_of_split {b l r : ℕ} (hl : 2 < l) (hr : 2 < r)
    (h : l.Coprime r) (hc : b.Coprime (l * r)) :
    4 * orderOf ((b ^ 2 : ℕ) : ZMod (l * r)) < l * r := by
  obtain ⟨hcl, hcr⟩ := Nat.coprime_mul_iff_right.mp hc
  let dl := orderOf ((b ^ 2 : ℕ) : ZMod l)
  let dr := orderOf ((b ^ 2 : ℕ) : ZMod r)
  have hdl : 2 * dl < l := (square_order_bound hl hcl).trans_lt (Nat.totient_lt l (by omega))
  have hdr : 2 * dr < r := (square_order_bound hr hcr).trans_lt (Nat.totient_lt r (by omega))
  have h1 := Nat.mul_lt_mul_of_lt_of_le hdl hdr.le (by omega : 0 < r)
  have h2 : dl.lcm dr ≤ dl * dr := Nat.lcm_le_mul (square_order_pos (by omega) hcl) (square_order_pos (by omega) hcr)
  rw [crt_order _ h]
  calc
    4 * dl.lcm dr ≤ 4 * (dl * dr) := Nat.mul_le_mul_left _ h2
    _ = (2 * dl) * (2 * dr) := by ring
    _ < l * r := h1

theorem square_order_small_even {b m : ℕ} (hm : 2 < m) (he : Even m) (hc : b.Coprime m) :
    4 * orderOf ((b ^ 2 : ℕ) : ZMod m) ≤ m := by
  obtain ⟨k, hk⟩ := he
  have hφ : m.totient ≤ k := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_range k]
    refine Finset.card_le_card_of_injOn (fun i : ℕ => i / 2) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      have h2 : 2 ∣ m := ⟨k, by omega⟩
      obtain ⟨u, hu⟩ := (hi.2.coprime_dvd_left h2).odd_of_left
      obtain ⟨v, hv⟩ := (hj.2.coprime_dvd_left h2).odd_of_left
      change i / 2 = j / 2 at heq
      omega
  have h := square_order_bound hm hc
  omega

theorem square_minimum_odd_prime_power {b r : ℕ} (hb : 1 < b) (term : IsTerm (b ^ 2) r)
    (hsmall : (r : ℝ) < 4 * threshold (b ^ 2)) : ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ r = p ^ k := by
  have hbase : 3 ≤ b ^ 2 := by nlinarith
  have hth := threshold_gt_two hbase
  obtain ⟨hr, hc, hd⟩ := term.1
  have hcb : b.Coprime r := (Nat.coprime_pow_left_iff (by decide : 0 < 2) b r).mp hc
  have horder : orderOf ((b ^ 2 : ℕ) : ZMod r) ≤ r :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hr) (orderOf_dvd_of_pow_eq_one (totient_returns hc))).trans
      (Nat.totient_le r)
  have hor : (orderOf ((b ^ 2 : ℕ) : ZMod r) : ℝ) ≤ r := by exact_mod_cast horder
  have hbig : 2 < r := by exact_mod_cast hth.trans_le (hd.trans hor)
  have hodd : Odd r := by
    rcases Nat.even_or_odd r with he | ho
    · have h := square_order_small_even hbig he hcb
      have h' : 4 * (orderOf ((b ^ 2 : ℕ) : ZMod r) : ℝ) ≤ r := by exact_mod_cast h
      linarith
    · exact ho
  revert hsmall hcb hd hbig hodd
  clear term hr hc horder
  induction r using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      intro _ _ _ _ ho
      have hop : Odd p := hp.odd_of_ne_two (fun e => by
        subst p
        exact ho.not_two_dvd_nat (dvd_pow_self 2 hk.ne'))
      exact ⟨p,k,hp,hop,hk,rfl⟩
  | zero => omega
  | one => omega
  | coprime l r hl hr h _ _ =>
      intro hs hd hsC _ ho
      have hlor := Nat.odd_mul.mp ho
      have hlb : 2 < l := by obtain ⟨a, ha⟩ := hlor.1; omega
      have hrb : 2 < r := by obtain ⟨a, ha⟩ := hlor.2; omega
      have hb := square_order_lt_quarter_of_split hlb hrb h hsC
      have hb' : 4 * (orderOf ((b ^ 2 : ℕ) : ZMod (l * r)) : ℝ) < (l * r : ℕ) := by exact_mod_cast hb
      linarith

private theorem prod_primes_dvd {s : Finset ℕ} {a : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ∣ a) : ∏ p ∈ s, p ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hprime := hp p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hps]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply hprime.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨q, hq, hdiv⟩ := ((Nat.prime_iff.mp hprime).dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      have he := (Nat.prime_dvd_prime_iff_eq hprime (hp q (Finset.mem_insert_of_mem hq))).mp hdiv
      exact hps (he.symm ▸ hq)
    · exact hd p (Finset.mem_insert_self _ _)
    · exact ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
        (fun q hq => hd q (Finset.mem_insert_of_mem hq))

theorem safe_prime_square_witness {b : ℕ} (hb : 1 < b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ((p - 1) / 2).Prime)
    (hsize : b * (b ^ 2 - 1) < ∏ p ∈ s, p) :
    ∃ p ∈ s, p.Prime ∧ (b ^ 2).Coprime p ∧
      orderOf ((b ^ 2 : ℕ) : ZMod p) = (p - 1) / 2 := by
  classical
  have hx : ∃ p ∈ s, ¬ p ∣ b * (b ^ 2 - 1) := by
    by_contra! he
    have hpos : 0 < b * (b ^ 2 - 1) := by
      have : 1 < b ^ 2 := by nlinarith
      exact Nat.mul_pos (by omega) (by omega)
    exact hsize.not_ge (Nat.le_of_dvd hpos (prod_primes_dvd (fun p hp => (hs p hp).1) he))
  obtain ⟨p, hp, hne⟩ := hx
  obtain ⟨hpp, hq⟩ := hs p hp
  have hcop : b.Coprime p := (hpp.coprime_iff_not_dvd.mpr (fun h => hne (dvd_mul_of_dvd_left h _))).symm
  have hpo := hpp.odd_of_ne_two (fun he => by subst p; exact Nat.not_prime_zero hq)
  have htt : 2 * ((p - 1) / 2) = p.totient := by
    rw [Nat.totient_prime hpp]
    obtain ⟨j, hj⟩ := hpo
    omega
  let _ : Fact (((p - 1) / 2).Prime) := ⟨hq⟩
  refine ⟨p, hp, hpp, hcop.pow_left 2, orderOf_eq_prime ?_ ?_⟩
  · rw [Nat.cast_pow, ← pow_mul, htt]
    exact totient_returns hcop
  · intro he
    have hd := (Nat.modEq_iff_dvd' (show 1 ≤ b ^ 2 by nlinarith)).mp ((period_iff b p 2).mp (by exact_mod_cast he))
    exact hne (dvd_mul_of_dvd_right hd _)


theorem square_band {b k : ℕ} (hb : 1 < b) (hlo : 2 ^ k ≤ b ^ 2) (hhi : b ^ 2 < 2 ^ (k + 1))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ ((p - 1) / 2).Prime ∧
      (k + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * k ^ 2)
    (hprod : 2 ^ (3 * (k + 1)) ≤ (∏ p ∈ s, p) ^ 2) :
    ∃ r p e : ℕ, IsTerm (b ^ 2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e := by
  have hbpos : (0 : ℝ) < (b ^ 2 : ℕ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < b)
  have hlo' : (2 : ℝ)^k ≤ (b ^ 2 : ℕ) := by exact_mod_cast hlo
  have hhi' : ((b ^ 2 : ℕ) : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hhi
  have hlogan : (k : ℝ) ≤ Real.logb 2 (b ^ 2 : ℕ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ)^k) hlo'
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have hlogbn : Real.logb 2 (b ^ 2 : ℕ) < (k + 1 : ℕ) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hbpos hhi'
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have htlower : (k : ℝ) ^ 2 ≤ threshold (b^2) := by
    unfold threshold
    exact pow_le_pow_left₀ (by positivity) hlogan _
  have htupper : threshold (b^2) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    unfold threshold
    exact pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ k).trans hlogan) hlogbn.le _
  have hcube : (b ^ 3) ^ 2 < 2 ^ (3 * (k + 1)) := by
    have h := pow_lt_pow_left₀ hhi (by positivity : 0 ≤ b ^ 2) (by decide : 3 ≠ 0)
    simpa only [← pow_mul, mul_comm] using h
  have hcompare : b * (b^2 - 1) < ∏ p ∈ s, p := by
    have h := hcube.trans_le hprod
    have h' : b ^ 3 < ∏ p ∈ s, p := lt_of_pow_lt_pow_left₀ 2 (by positivity) h
    calc
      b * (b^2 - 1) ≤ b * b^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = b^3 := by ring
      _ < _ := h'
  obtain ⟨q, hq, hqp, hqco, hqorder⟩ := safe_prime_square_witness hb s
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩) hcompare
  have hm : threshold (b^2) ≤ (orderOf ((b^2 : ℕ) : ZMod q) : ℝ) := by
    rw [hqorder]
    exact htupper.trans (by exact_mod_cast (hs q hq).2.2.1)
  have hex : ∃ r : ℕ, 0 < r ∧ (b^2).Coprime r ∧
      threshold (b^2) ≤ (orderOf ((b^2 : ℕ) : ZMod r) : ℝ) := ⟨q,hqp.pos,hqco,hm⟩
  let r := Nat.find hex
  have hr : IsTerm (b^2) r := ⟨Nat.find_spec hex,fun _ => Nat.find_min' hex⟩
  have hrq : r ≤ q := hr.2 ⟨hqp.pos,hqco,hm⟩
  have hp : (q : ℝ) < 4 * (k : ℝ)^2 := by exact_mod_cast (hs q hq).2.2.2
  obtain ⟨p, e, hp, ho, he, hshape⟩ := square_minimum_odd_prime_power hb hr
    ((by exact_mod_cast hrq : (r : ℝ) ≤ q).trans_lt (hp.trans_le (mul_le_mul_of_nonneg_left htlower (by norm_num))))
  exact ⟨r,p,e,hr,hp,ho,he,hshape⟩

private theorem prime_of_factorial_coprime {q m : ℕ} (hq : 1 < q) (hqm : q ≤ m ^ 2)
    (hc : (Nat.factorialBinarySplitting m).Coprime q) : q.Prime := by
  by_contra hn
  have hmin := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hm : q.minFac ≤ m := by
    by_contra! h
    exact (not_le_of_gt (pow_lt_pow_left₀ h (Nat.zero_le _) (by decide : 2 ≠ 0))) (hmin.trans hqm)
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  rw [← Nat.factorial_eq_factorialBinarySplitting] at hc
  exact hp.ne_one ((hc.of_dvd_left (Nat.dvd_factorial hp.pos hm)).eq_one_of_dvd (Nat.minFac_dvd q))

private theorem square_of_data {b k lo hi : ℕ} (hb : 1 < b)
    (hlo : 2 ^ k ≤ b ^ 2) (hhi : b ^ 2 < 2 ^ (k + 1))
    (ha : lo ≤ k) (hz : k ≤ hi) (ps : List ℕ) (hd :
    ps.Nodup ∧
      ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
        (hi + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * lo ^ 2)) = true ∧
      (Nat.factorialBinarySplitting (2 * lo)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
      (2 : ℕ) ^ (3 * (hi + 1)) ≤ ps.prod ^ 2) :
    ∃ r p e : ℕ, IsTerm (b ^ 2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e := by
  obtain ⟨hn, hpr, hcop, hprod⟩ := hd
  apply square_band hb hlo hhi ps.toFinset
  · intro p hp
    have h := of_decide_eq_true (List.all_eq_true.mp hpr p (List.mem_toFinset.mp hp))
    obtain ⟨hpp, hq, hqbound, hpbound⟩ := h
    have dprod : p * ((p - 1) / 2) ∣ (ps.map (fun p => p * ((p - 1) / 2))).prod := by
      rw [← List.prod_toFinset _ hn]
      exact Finset.dvd_prod_of_mem _ hp
    have hpoly : 4 * lo ^ 2 = (2 * lo) ^ 2 := by ring
    have totbound : p ≤ (2 * lo) ^ 2 := hpoly ▸ hpbound.le
    have hp' := prime_of_factorial_coprime hpp totbound
      (hcop.of_dvd_right ((Nat.dvd_mul_right _ _).trans dprod))
    have hq' := prime_of_factorial_coprime hq ((by omega : (p - 1) / 2 ≤ p).trans totbound)
      (hcop.of_dvd_right ((Nat.dvd_mul_left _ _).trans dprod))
    exact ⟨hp', hq', (Nat.pow_le_pow_left (by omega) 2).trans hqbound,
      hpbound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))⟩
  · rw [List.prod_toFinset _ hn, List.map_id']
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hprod

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band0 :
    let ps : List ℕ := [179, 167]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (8 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 7 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 7)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (8 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band1 :
    let ps : List ℕ := [263, 227]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (9 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 9 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 9)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (9 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band2 :
    let ps : List ℕ := [383, 359, 347]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (12 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 10 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 10)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (12 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band3 :
    let ps : List ℕ := [587, 563, 503]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (14 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 13 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 13)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (14 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band4 :
    let ps : List ℕ := [887, 863, 839]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (18 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 15 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 15)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (18 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band5 :
    let ps : List ℕ := [1439, 1367, 1319, 1307]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (24 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 19 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 19)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (24 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band6 :
    let ps : List ℕ := [2459, 2447, 2207, 2099, 2063]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (31 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 25 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 25)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (31 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band7 :
    let ps : List ℕ := [4079, 4007, 3947, 3863, 3803, 3779]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (42 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 32 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 32)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (42 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band8 :
    let ps : List ℕ := [7247, 7187, 7079, 6983, 6899, 6827, 6779]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (57 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 43 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 43)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (57 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band9 :
    let ps : List ℕ := [13163, 13127, 13103, 13043, 12983, 12899, 12659, 12647, 12539]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (78 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 58 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 58)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (78 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band10 :
    let ps : List ℕ := [24659, 24527, 24407, 24239, 24203, 24083, 24023, 23879, 23819, 23663, 23627, 23603]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (107 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 79 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 79)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (107 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band11 :
    let ps : List ℕ := [46643, 46559, 46199, 45887, 45707, 45503, 45083, 44963, 44939, 44867, 44819, 44699,
     44687, 44543, 44519]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (148 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 108 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 108)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (148 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band12 :
    let ps : List ℕ := [88547, 88499, 88379, 88259, 88223, 87887, 87587, 87443, 87383, 87323, 87299, 87083,
     86783, 86627, 86027, 85847, 85643, 85487, 85439]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (205 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 149 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 149)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (205 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band13 :
    let ps : List ℕ := [169523, 169427, 169319, 169307, 169259, 169067, 169019, 169007, 168899, 168887, 168863, 168803,
     168599, 168527, 168263, 168023, 167879, 167747, 167627, 167159, 166919, 166847, 166799, 166679,
     166487]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (287 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 206 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 206)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (287 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band14 :
    let ps : List ℕ := [331307, 330899, 330887, 330767, 330623, 330587, 330347, 330167, 329999, 329663, 329243, 329027,
     328619, 328103, 327983, 327707, 327347, 327203, 326939, 326867, 326219, 325943, 325643, 325463,
     325343, 325187, 324839, 324587, 324503, 324419, 324239, 324119, 323759]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (401 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 288 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 288)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (401 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band15 :
    let ps : List ℕ := [646403, 645839, 645803, 645419, 645179, 644867, 644159, 643703, 643187, 642899, 642683, 642623,
     642407, 641519, 641387, 640967, 640943, 640583, 640307, 640163, 640127, 640019, 639839, 639083,
     638999, 638423, 638123, 638063, 637727, 637499, 637283, 637163, 637139, 636947, 636863, 636563,
     636407, 636359, 635939, 635567, 635483, 635423, 635387, 634979]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (562 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 402 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 402)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (562 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band16 :
    let ps : List ℕ := [1267307, 1267199, 1266899, 1266767, 1266719, 1266527, 1266323, 1266107, 1265987, 1264787, 1264763, 1264643,
     1263863, 1263803, 1263503, 1263239, 1262939, 1262819, 1262783, 1262543, 1262519, 1262363, 1261823, 1261427,
     1260599, 1260059, 1260047, 1259927, 1259639, 1258967, 1258487, 1258343, 1258163, 1257827, 1257563, 1257359,
     1256747, 1256579, 1256279, 1255907, 1255187, 1254983, 1254959, 1254899, 1254767, 1254503, 1254203, 1254179,
     1254119, 1253723, 1253327, 1252523, 1252403, 1252103, 1251827, 1251743, 1251527, 1251323, 1251287]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (789 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 563 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 563)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (789 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band17 :
    let ps : List ℕ := [2496227, 2496083, 2495723, 2495387, 2494607, 2494463, 2494379, 2493923, 2493563, 2493347, 2492747, 2492123,
     2490899, 2490707, 2490227, 2489759, 2489639, 2489483, 2489219, 2489183, 2488727, 2488667, 2488559, 2488043,
     2487923, 2487623, 2487587, 2487383, 2487047, 2486963, 2486843, 2486747, 2486699, 2486423, 2486027, 2485739,
     2485607, 2485283, 2484827, 2484179, 2484059, 2483543, 2483483, 2483147, 2483099, 2482967, 2482703, 2482583,
     2482499, 2481959, 2481863, 2481719, 2481503, 2481107, 2481047, 2480783, 2480483, 2479847, 2479787, 2479679,
     2479523, 2479019, 2478899, 2478479, 2478083, 2477807, 2476667, 2476583, 2476547, 2475839, 2475647, 2474999,
     2474183, 2473907, 2473607, 2473067, 2472959, 2472347, 2471663]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (1110 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 790 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 790)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (1110 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band18 :
    let ps : List ℕ := [4937267, 4936727, 4936703, 4935719, 4935419, 4935299, 4934807, 4934747, 4934507, 4934123, 4934087, 4933499,
     4932947, 4932779, 4932479, 4932107, 4931903, 4931783, 4931687, 4931639, 4931159, 4930403, 4929719, 4929707,
     4929647, 4929599, 4929539, 4929467, 4928723, 4928219, 4928123, 4927787, 4927523, 4927283, 4927067, 4926743,
     4926539, 4926287, 4926059, 4925759, 4925399, 4924643, 4924523, 4923839, 4923539, 4923467, 4923419, 4923287,
     4922627, 4922447, 4922327, 4921919, 4921607, 4921583, 4921487, 4921283, 4921187, 4921079, 4919507, 4918787,
     4918547, 4918259, 4918007, 4917359, 4917203, 4916867, 4916447, 4916279, 4916123, 4916063, 4915139, 4914947,
     4913999, 4913603, 4913387, 4913303, 4912283, 4912247, 4912067, 4911107, 4909859, 4909823, 4909739, 4909523,
     4909343, 4909007, 4908719, 4908503, 4907087, 4907039, 4906919, 4906907, 4906547, 4906103, 4906079, 4905899,
     4905179, 4904363, 4904099, 4903079, 4903043, 4902923, 4902839, 4902803, 4902539, 4902467]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (1564 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 1111 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 1111)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (1564 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band19 :
    let ps : List ℕ := [9796247, 9795623, 9795419, 9795167, 9794207, 9794003, 9793943, 9793727, 9793439, 9793319, 9792983, 9792899,
     9792767, 9792479, 9791687, 9791543, 9790919, 9790559, 9789947, 9789887, 9789779, 9789203, 9789083, 9788543,
     9787487, 9786923, 9786839, 9786419, 9786383, 9785159, 9784007, 9783923, 9783779, 9783647, 9782699, 9781943,
     9781823, 9781319, 9781259, 9781127, 9780647, 9780587, 9780539, 9780227, 9779843, 9779579, 9779423, 9779087,
     9778943, 9778739, 9778487, 9778127, 9777239, 9777179, 9776783, 9776639, 9775163, 9774599, 9774299, 9773003,
     9772979, 9772667, 9772319, 9772163, 9771767, 9771383, 9771143, 9770963, 9770939, 9770039, 9769979, 9769559,
     9769547, 9768839, 9768119, 9767999, 9767987, 9767183, 9766847, 9765467, 9765443, 9765047, 9764663, 9764267,
     9764219, 9763319, 9762227, 9761483, 9761447, 9760979, 9760523, 9760403, 9760307, 9759467, 9759419, 9759263,
     9759143, 9758999, 9758699, 9758627, 9758447, 9758219, 9758207, 9757739, 9757703, 9757403, 9757103, 9757019,
     9756179, 9756023, 9755567, 9755147, 9754919, 9754859, 9753827, 9753383, 9753287, 9751667, 9751619, 9750659,
     9750563, 9750407, 9750239, 9749339, 9748799, 9748547, 9748247, 9748163, 9747203, 9747119, 9746567, 9746327,
     9746267, 9746063, 9745019, 9744863, 9744167, 9743963, 9743807, 9743663, 9743639, 9742427, 9742163]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (2206 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 1565 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 1565)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (2206 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem band20 :
    let ps : List ℕ := [19483307, 19482899, 19482767, 19481543, 19481339, 19480367, 19480067, 19479623, 19479287, 19478903, 19478483, 19477307,
     19476803, 19476383, 19476299, 19476047, 19475759, 19475243, 19475147, 19475003, 19474223, 19474187, 19472903, 19472819,
     19472339, 19471787, 19471043, 19470623, 19470527, 19470323, 19469459, 19469279, 19469159, 19468907, 19468487, 19468139,
     19467467, 19467359, 19467263, 19466243, 19465847, 19465739, 19465319, 19464659, 19464623, 19464527, 19464359, 19464143,
     19464023, 19463399, 19462523, 19461683, 19461419, 19461383, 19460999, 19460459, 19460327, 19459967, 19459907, 19459487,
     19459283, 19458287, 19458203, 19458107, 19457807, 19457687, 19457279, 19456583, 19456259, 19456103, 19455743, 19455419,
     19455299, 19454927, 19454507, 19454399, 19454363, 19454327, 19453979, 19453943, 19453367, 19453103, 19452443, 19452347,
     19451903, 19451759, 19451063, 19450799, 19450463, 19450427, 19449203, 19449107, 19448519, 19448483, 19448123, 19447787,
     19447619, 19447523, 19447427, 19446803, 19446563, 19446359, 19446143, 19445243, 19445099, 19444883, 19443959, 19443839,
     19443647, 19443587, 19443443, 19443407, 19442603, 19442483, 19442327, 19442183, 19441823, 19441679, 19441607, 19441343,
     19441307, 19441043, 19440959, 19440887, 19440599, 19440167, 19439963, 19439747, 19439159, 19438943, 19438883, 19438619,
     19438163, 19438127, 19437959, 19437863, 19437827, 19437059, 19436399, 19436303, 19435979, 19435919, 19435799, 19435223,
     19435103, 19434887, 19434827, 19434599, 19432223, 19431059, 19430903, 19429967, 19429727, 19429259, 19428743, 19428083,
     19427459, 19426763, 19426679, 19426619, 19426439, 19425599, 19425347, 19425167, 19424843, 19423787, 19423619, 19423043,
     19422947, 19422863, 19422839, 19422587, 19422119, 19421807, 19420979, 19420439, 19420007, 19419923, 19419563, 19419119,
     19418783, 19418759, 19418507, 19418123, 19417787, 19417547]
  ps.Nodup ∧
    ps.all (fun p => decide (1 < p ∧ 1 < (p - 1) / 2 ∧
      (3000 + 1) ^ 2 ≤ (p - 1) / 2 ∧ p < 4 * 2207 ^ 2)) = true ∧
    (Nat.factorialBinarySplitting (2 * 2207)).Coprime ((ps.map (fun p => p * ((p - 1) / 2))).prod) ∧
    (2 : ℕ) ^ (3 * (3000 + 1)) ≤ ps.prod ^ 2 := by decide +kernel +kernel

theorem square_dyadic_7_to_3000 {b k : ℕ} (hb : 1 < b)
    (hlo : 2 ^ k ≤ b ^ 2) (hhi : b ^ 2 < 2 ^ (k + 1)) (h7 : 7 ≤ k) (h3000 : k ≤ 3000) :
    ∃ r p e : ℕ, IsTerm (b ^ 2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e := by
  by_cases h0 : k ≤ 8
  · exact square_of_data hb hlo hhi (by omega) h0 _ band0
  by_cases h1 : k ≤ 9
  · exact square_of_data hb hlo hhi (by omega) h1 _ band1
  by_cases h2 : k ≤ 12
  · exact square_of_data hb hlo hhi (by omega) h2 _ band2
  by_cases h3 : k ≤ 14
  · exact square_of_data hb hlo hhi (by omega) h3 _ band3
  by_cases h4 : k ≤ 18
  · exact square_of_data hb hlo hhi (by omega) h4 _ band4
  by_cases h5 : k ≤ 24
  · exact square_of_data hb hlo hhi (by omega) h5 _ band5
  by_cases h6 : k ≤ 31
  · exact square_of_data hb hlo hhi (by omega) h6 _ band6
  by_cases h7 : k ≤ 42
  · exact square_of_data hb hlo hhi (by omega) h7 _ band7
  by_cases h8 : k ≤ 57
  · exact square_of_data hb hlo hhi (by omega) h8 _ band8
  by_cases h9 : k ≤ 78
  · exact square_of_data hb hlo hhi (by omega) h9 _ band9
  by_cases h10 : k ≤ 107
  · exact square_of_data hb hlo hhi (by omega) h10 _ band10
  by_cases h11 : k ≤ 148
  · exact square_of_data hb hlo hhi (by omega) h11 _ band11
  by_cases h12 : k ≤ 205
  · exact square_of_data hb hlo hhi (by omega) h12 _ band12
  by_cases h13 : k ≤ 287
  · exact square_of_data hb hlo hhi (by omega) h13 _ band13
  by_cases h14 : k ≤ 401
  · exact square_of_data hb hlo hhi (by omega) h14 _ band14
  by_cases h15 : k ≤ 562
  · exact square_of_data hb hlo hhi (by omega) h15 _ band15
  by_cases h16 : k ≤ 789
  · exact square_of_data hb hlo hhi (by omega) h16 _ band16
  by_cases h17 : k ≤ 1110
  · exact square_of_data hb hlo hhi (by omega) h17 _ band17
  by_cases h18 : k ≤ 1564
  · exact square_of_data hb hlo hhi (by omega) h18 _ band18
  by_cases h19 : k ≤ 2206
  · exact square_of_data hb hlo hhi (by omega) h19 _ band19
  exact square_of_data hb hlo hhi (by omega) h3000 _ band20

private theorem tenth_log_witness {b j p d : ℕ} (hb : 1 < b)
    (ha : 2^j ≤ (b^2)^10) (hz : (b^2)^10 < 2^(j+1))
    (hp : 0 < p) (hc : (b^2).Coprime p) (hpj : 100*p < 4*j^2)
    (hd : (j+1)^2 ≤ 100*d) (hdpos : 0 < d)
    (hdperiod : ((b^2 : ℕ) : ZMod p)^d = 1)
    (hdmin : ∀ i : Fin d, i.val = 0 ∨ ((b^2 : ℕ) : ZMod p)^i.val ≠ 1) :
    ∃ r q e : ℕ, IsTerm (b^2) r ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ r = q^e := by
  have hor : orderOf ((b^2 : ℕ) : ZMod p) = d := by
    apply (orderOf_eq_iff hdpos).mpr
    refine ⟨hdperiod, fun i hi hpos => ?_⟩
    exact (hdmin ⟨i,hi⟩).resolve_left hpos.ne'
  have hcast1 : (2 : ℝ)^j ≤ ((b^2 : ℕ) : ℝ)^10 := by exact_mod_cast ha
  have hcast2 : ((b^2 : ℕ) : ℝ)^10 < (2 : ℝ)^(j+1) := by exact_mod_cast hz
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<(2:ℝ)^j) hcast1
  have hbpos : (0:ℝ) < (b^2 : ℕ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < b)
  have hu := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (pow_pos hbpos 10) hcast2
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at hl hu
  push_cast at hl hu
  have cast_sq : ((b ^ 2 : ℕ) : ℝ) = (b : ℝ)^2 := by exact_mod_cast Nat.cast_pow (α := ℝ) b 2
  rw [← cast_sq] at hl hu
  have hlow : (j : ℝ) / 10 ≤ Real.logb 2 (b^2 : ℕ) := by linarith
  have hhigh : Real.logb 2 (b^2 : ℕ) ≤ ((j : ℝ) + 1) / 10 := by linarith
  have hfs : ((j : ℝ) / 10)^2 ≤ threshold (b^2) :=
    pow_le_pow_left₀ (by positivity) hlow _
  have hcs : threshold (b^2) ≤ (((j : ℝ) + 1) / 10)^2 :=
    pow_le_pow_left₀ ((by positivity : (0:ℝ) ≤ (j:ℝ)/10).trans hlow) hhigh _
  have hpj' : (100:ℝ)*p < 4*(j:ℝ)^2 := by exact_mod_cast hpj
  have hd' : ((j:ℝ)+1)^2 ≤ (100:ℝ)*d := by exact_mod_cast hd
  have hmerit : threshold (b^2) ≤ (orderOf ((b^2 : ℕ) : ZMod p) : ℝ) := by
    rw [hor]
    nlinarith
  have hgood : ∃ r : ℕ, 0 < r ∧ (b^2).Coprime r ∧
      threshold (b^2) ≤ (orderOf ((b^2 : ℕ) : ZMod r) : ℝ) := ⟨p,hp,hc,hmerit⟩
  let r := Nat.find hgood
  have hr : IsTerm (b^2) r := ⟨Nat.find_spec hgood,fun _ => Nat.find_min' hgood⟩
  have hpp : (p : ℝ) < 4 * threshold (b^2) := by nlinarith
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast hr.2 ⟨hp,hc,hmerit⟩
  obtain ⟨q,e,hq,hodd,he,hr'⟩ := square_minimum_odd_prime_power hb hr (hrp.trans_lt hpp)
  exact ⟨r,q,e,hr,hq,hodd,he,hr'⟩

theorem small_square {b : ℕ} (hb : 1 < b) (hn : b^2 < 128) :
    ∃ r p e : ℕ, IsTerm (b^2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p^e := by
  have h : b < 12 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    norm_num at hp
    omega
  interval_cases b
  · exact tenth_log_witness (b := 2) (j := 20) (p := 11) (d := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 3) (j := 31) (p := 23) (d := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 4) (j := 40) (p := 47) (d := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 5) (j := 46) (p := 47) (d := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 6) (j := 51) (p := 59) (d := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 7) (j := 56) (p := 67) (d := 33) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 8) (j := 60) (p := 83) (d := 41) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 9) (j := 63) (p := 83) (d := 41) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 10) (j := 66) (p := 97) (d := 48) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact tenth_log_witness (b := 11) (j := 69) (p := 101) (d := 50) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bounded_squares {b : ℕ} (hb : 1 < b) (hbound : b ^ 2 < 2 ^ 3001) :
    ∃ r p e : ℕ, IsTerm (b ^ 2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e := by
  by_cases hs : b ^ 2 < 128
  · exact small_square hb hs
  · let k := (b ^ 2).log2
    have hbne : b ^ 2 ≠ 0 := by positivity
    have hlow : 2 ^ k ≤ b ^ 2 := Nat.log2_self_le hbne
    have hhigh : b ^ 2 < 2 ^ (k + 1) := Nat.lt_log2_self
    have hk7 : 7 ≤ k := (Nat.le_log2 hbne).mpr (show 128 ≤ b ^ 2 by omega)
    have hk' : k < 3001 := by
      by_contra! h
      exact (not_le_of_gt hbound) ((Nat.pow_le_pow_right (by decide) h).trans hlow)
    exact square_dyadic_7_to_3000 hb hlow hhigh hk7 (by omega)

/-- Nonsquare inputs. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ¬ IsSquare n →
  ∃ r p e : ℕ, IsTerm n r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e

/-- Square inputs beyond the certified range. -/
def H2 : Prop := ∀ b : ℕ, 2 ^ 3001 ≤ b ^ 2 →
  ∃ r p e : ℕ, IsTerm (b ^ 2) r ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ r = p ^ e

theorem main : H1 → H2 → OMA.R_oeis_a394432_R1.H1 := by
  intro nonsquares largeSquares
  refine ⟨two_base, ?_⟩
  intro n hn
  by_cases h : IsSquare n
  · obtain ⟨b, rfl⟩ := h
    rw [← pow_two] at hn ⊢
    by_cases hr : b ^ 2 < 2 ^ 3001
    · have hb : 1 < b := by
        by_contra! h
        have z := Nat.pow_le_pow_left h 2
        exact (by decide : ¬ (3 ≤ 1 ^ 2)) (hn.trans z)
      exact bounded_squares hb hr
    · exact largeSquares b (le_of_not_gt hr)
  · exact nonsquares n hn h


end OMA.R_oeis_a394432_R1_H1_R2
