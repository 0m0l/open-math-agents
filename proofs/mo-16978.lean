import OMAStatements.S_mo_16978
import Mathlib

private lemma pow_prime_mod_succ {p r : ℕ} (hr : 1 ≤ r) {x y : ℤ}
    (h : ((p : ℤ) ^ r) ∣ (x - y)) : ((p : ℤ) ^ (r + 1)) ∣ (x ^ p - y ^ p) := by
  obtain ⟨q, hq⟩ := h
  have hx : x = (p : ℤ) ^ r * q + y := by linarith
  rw [hx, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun i _ => ?_
  cases i with
  | zero =>
    simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨q * y ^ (p - 1), by ring⟩
  | succ j =>
    rw [mul_pow, ← pow_mul]
    have hle : r + 1 ≤ r * (j + 1 + 1) := by nlinarith
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle) _) _) _

private lemma pow_prime_pow_mod {p : ℕ} (s : ℕ) {x y : ℤ} (h : (p : ℤ) ∣ (x - y)) :
    ((p : ℤ) ^ (s + 1)) ∣ (x ^ (p ^ s) - y ^ (p ^ s)) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ p s, pow_mul, pow_mul]
    exact pow_prime_mod_succ (Nat.succ_le_succ (Nat.zero_le s)) ih

private lemma prime_dvd_pow_prime_pow_sub_self {p : ℕ} (hp : p.Prime) (r : ℕ) (a : ℤ) :
    (p : ℤ) ∣ (a ^ (p ^ r) - a) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

private lemma pow_prime_pow_sub {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 1 ≤ t) (a : ℤ) :
    ((p : ℤ) ^ t) ∣ (a ^ (p ^ t) - a ^ (p ^ (t - 1))) := by
  cases t with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel]
    have h1 : (p : ℤ) ∣ (a ^ p - a) := by
      simpa using prime_dvd_pow_prime_pow_sub_self hp 1 a
    have h2 := pow_prime_pow_mod s h1
    rw [← pow_mul, ← pow_succ'] at h2
    exact h2

private lemma totient_mul_pow_sub_dvd {p k j a : ℕ} (hp : p.Prime) (hjk : j ≤ k) {x y : ℤ}
    (h : (p : ℤ) ∣ (x - y)) :
    ((p : ℤ) ^ k) ∣ ((Nat.totient (p ^ j) : ℤ) * (x ^ (p ^ (k - j) * a) - y ^ (p ^ (k - j) * a))) := by
  have h1 : ((p : ℤ) ^ (k - j + 1)) ∣ (x ^ (p ^ (k - j)) - y ^ (p ^ (k - j))) :=
    pow_prime_pow_mod (k - j) h
  have h2 : ((p : ℤ) ^ (k - j + 1)) ∣ (x ^ (p ^ (k - j) * a) - y ^ (p ^ (k - j) * a)) := by
    rw [pow_mul, pow_mul]
    exact h1.trans (sub_dvd_pow_sub_pow _ _ a)
  cases j with
  | zero =>
    simp only [pow_zero, Nat.totient_one, Nat.cast_one, one_mul, Nat.sub_zero] at h2 ⊢
    exact (pow_dvd_pow (p : ℤ) (Nat.le_succ k)).trans h2
  | succ j' =>
    rw [Nat.totient_prime_pow_succ hp j', Nat.cast_mul, Nat.cast_pow]
    have hpk : ((p : ℤ) ^ k) = (p : ℤ) ^ j' * (p : ℤ) ^ (k - (j' + 1) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpk]
    exact mul_dvd_mul (dvd_mul_right _ _) h2

private lemma prime_pow_burnside_const_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ℤ) :
    ((p : ℤ) ^ k) ∣ ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * x ^ (p ^ (k - j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq :
        (∑ j ∈ Finset.range (k + 1 + 1), ((p ^ j).totient : ℤ) * x ^ (p ^ (k + 1 - j))) =
        (x ^ (p ^ (k + 1)) - x ^ (p ^ k)) +
          (p : ℤ) * ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * x ^ (p ^ (k - j)) := by
      rw [Finset.sum_range_succ' (fun j => ((p ^ j).totient : ℤ) * x ^ (p ^ (k + 1 - j))) (k + 1)]
      simp only [pow_zero, Nat.totient_one, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.add_sub_add_right]
      rw [Finset.sum_range_succ' (fun j => ((p ^ (j + 1)).totient : ℤ) * x ^ (p ^ (k - j))) k]
      rw [Finset.sum_range_succ' (fun j => ((p ^ j).totient : ℤ) * x ^ (p ^ (k - j))) k]
      simp only [zero_add, pow_zero, pow_one, Nat.totient_one, Nat.cast_one, one_mul, Nat.sub_zero]
      have htot1 : (p.totient : ℤ) = (p : ℤ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      have hsum_eq :
          (∑ j ∈ Finset.range k, ((p ^ (j + 1 + 1)).totient : ℤ) * x ^ (p ^ (k - (j + 1)))) =
          (p : ℤ) * ∑ j ∈ Finset.range k,
            ((p ^ (j + 1)).totient : ℤ) * x ^ (p ^ (k - (j + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htot : (p ^ (j + 1 + 1)).totient = p * (p ^ (j + 1)).totient := by
          rw [Nat.totient_prime_pow_succ hp (j + 1), Nat.totient_prime_pow_succ hp j,
            pow_succ', mul_assoc]
        rw [htot, Nat.cast_mul, mul_assoc]
      rw [htot1, hsum_eq]
      ring
    rw [hEq]
    refine dvd_add (pow_prime_pow_sub hp (Nat.succ_pos k) x) ?_
    rw [pow_succ']
    exact mul_dvd_mul_left (p : ℤ) ih

private lemma prime_pow_burnside_dvd {p : ℕ} (hp : p.Prime) (k a : ℕ) (c : ℕ → ℤ) (u : ℤ)
    (hc : ∀ j ≤ k, (p : ℤ) ∣ (c j - u)) :
    ((p : ℤ) ^ k) ∣
      ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * (c j) ^ (p ^ (k - j) * a) := by
  have hconst : ((p : ℤ) ^ k) ∣
      ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * u ^ (p ^ (k - j) * a) := by
    have h := prime_pow_burnside_const_dvd hp k (u ^ a)
    have heq :
        (∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * u ^ (p ^ (k - j) * a)) =
        ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * (u ^ a) ^ (p ^ (k - j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm a]
    rw [heq]
    exact h
  have hdiff : ((p : ℤ) ^ k) ∣
      (∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * (c j) ^ (p ^ (k - j) * a)) -
      (∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * u ^ (p ^ (k - j) * a)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← mul_sub]
    exact totient_mul_pow_sub_dvd hp hjk (hc j hjk)
  have hsum := dvd_add hdiff hconst
  rwa [sub_add_cancel] at hsum

private lemma sum_divisors_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (b : ℕ → ℤ) :
    (∑ d ∈ (p ^ k * m).divisors, (d.totient : ℤ) * b d ^ (p ^ k * m / d)) =
    ∑ e ∈ m.divisors, (e.totient : ℤ) *
      ∑ j ∈ Finset.range (k + 1),
        ((p ^ j).totient : ℤ) * b (p ^ j * e) ^ (p ^ (k - j) * (m / e)) := by
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
  have hdiv_eq : (p ^ k * m).divisors =
      ((p ^ k).divisors ×ˢ m.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
    rw [Nat.divisors_mul]
    rfl
  rw [hdiv_eq, Finset.sum_image hcop.mul_injOn_divisors, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.Embedding.coeFn_mk]
  have he_dvd : e ∣ m := Nat.dvd_of_mem_divisors he
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpe : ¬ p ∣ e := fun h => hpm (h.trans he_dvd)
  have hcop_je : Nat.Coprime (p ^ j) e := (hp.coprime_iff_not_dvd.mpr hpe).pow_left j
  have htot : (p ^ j * e).totient = (p ^ j).totient * e.totient := Nat.totient_mul hcop_je
  have hdiv : p ^ k * m / (p ^ j * e) = p ^ (k - j) * (m / e) := by
    rw [← Nat.div_mul_div_comm (pow_dvd_pow p hjk) he_dvd, Nat.pow_div hjk hp.pos]
  rw [htot, hdiv, Nat.cast_mul]
  ring

private lemma isGhostBurnside_of_dvd_sub {b : ℕ → ℤ}
    (hb : ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n → (p : ℤ) ∣ (b n - b (n / p))) :
    OMA.S_mo_16978.IsGhostBurnside b := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hprodZ : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [hprodZ]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hcop : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
      ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    change IsCoprime ((p : ℤ) ^ n.factorization p) ((q : ℤ) ^ n.factorization q)
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hcop)
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    set k := n.factorization p
    set m := n / p ^ k
    have hnm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp' hn0
    rw [← hnm, sum_divisors_prime_pow_mul hp' hpm b]
    refine Finset.dvd_sum fun e he => ?_
    refine dvd_mul_of_dvd_right ?_ _
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have hcong : ∀ j : ℕ, (p : ℤ) ∣ (b (p ^ j * e) - b e) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hpos : 0 < p ^ (j + 1) * e := Nat.mul_pos (pow_pos hp'.pos _) he0
        have hdvd : p ∣ p ^ (j + 1) * e :=
          dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) e
        have hstep := hb (p ^ (j + 1) * e) p hpos hp' hdvd
        have hdiv : p ^ (j + 1) * e / p = p ^ j * e := by
          rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp'.pos]
        rw [hdiv] at hstep
        have hadd := dvd_add hstep ih
        rwa [sub_add_sub_cancel] at hadd
    exact prime_pow_burnside_dvd hp' k (m / e) (fun j => b (p ^ j * e)) (b e) fun j _ => hcong j

private lemma dvd_sub_of_isGhostBurnside_aux {b : ℕ → ℤ}
    (hb : OMA.S_mo_16978.IsGhostBurnside b) {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ k : ℕ, (p : ℤ) ∣ (b (p ^ k * m) - b m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro hm hpm k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      cases k with
      | zero => simp
      | succ k' =>
        set r := m.totient.factorization p
        have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm
        have htot_ne : m.totient ≠ 0 := Nat.ne_of_gt htot_pos
        set u := m.totient / p ^ r
        have htot_eq : p ^ r * u = m.totient := Nat.ordProj_mul_ordCompl_eq_self m.totient p
        have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp htot_ne
        set N := p ^ (k' + 1 + r) * m
        have hN_pos : 0 < N := Nat.mul_pos (pow_pos hp.pos _) hm
        have hN_dvd : (N : ℤ) ∣ ∑ d ∈ N.divisors, (d.totient : ℤ) * b d ^ (N / d) := hb N hN_pos
        have hpk_dvd_N : ((p : ℤ) ^ (k' + 1 + r)) ∣ (N : ℤ) := by
          change ((p : ℤ) ^ (k' + 1 + r)) ∣ ((p ^ (k' + 1 + r) * m : ℕ) : ℤ)
          rw [Nat.cast_mul, Nat.cast_pow]
          exact dvd_mul_right _ _
        have hsum_dvd :
            ((p : ℤ) ^ (k' + 1 + r)) ∣ ∑ d ∈ N.divisors, (d.totient : ℤ) * b d ^ (N / d) :=
          hpk_dvd_N.trans hN_dvd
        rw [show N = p ^ (k' + 1 + r) * m from rfl, sum_divisors_prime_pow_mul hp hpm b] at hsum_dvd
        have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hm⟩
        rw [← Finset.add_sum_erase _ _ hm_mem] at hsum_dvd
        have herase_dvd : ((p : ℤ) ^ (k' + 1 + r)) ∣
            ∑ e ∈ m.divisors.erase m, (e.totient : ℤ) *
              ∑ j ∈ Finset.range (k' + 1 + r + 1),
                ((p ^ j).totient : ℤ) * b (p ^ j * e) ^ (p ^ (k' + 1 + r - j) * (m / e)) := by
          refine Finset.dvd_sum fun e he => ?_
          have he_ne : e ≠ m := (Finset.mem_erase.mp he).1
          have he_mem : e ∈ m.divisors := (Finset.mem_erase.mp he).2
          have he_dvd : e ∣ m := Nat.dvd_of_mem_divisors he_mem
          have he_pos : 0 < e := Nat.pos_of_mem_divisors he_mem
          have he_lt : e < m := lt_of_le_of_ne (Nat.le_of_dvd hm he_dvd) he_ne
          have hpe : ¬ p ∣ e := fun h => hpm (h.trans he_dvd)
          refine dvd_mul_of_dvd_right ?_ _
          exact prime_pow_burnside_dvd hp (k' + 1 + r) (m / e)
            (fun j => b (p ^ j * e)) (b e) fun j _ => ihm e he_lt he_pos hpe j
        have hGm := (dvd_add_left herase_dvd).mp hsum_dvd
        simp only [Nat.div_self hm, mul_one] at hGm
        have hrange : k' + 1 + r + 1 = (k' + 1 + 1) + r := by omega
        rw [hrange, Finset.sum_range_add, mul_add] at hGm
        have hm_tot : (m.totient : ℤ) = (p : ℤ) ^ r * (u : ℤ) := by
          rw [← htot_eq, Nat.cast_mul, Nat.cast_pow]
        have htail_dvd : ((p : ℤ) ^ (k' + 1 + r)) ∣
            (m.totient : ℤ) * ∑ i ∈ Finset.range r,
              ((p ^ (k' + 1 + 1 + i)).totient : ℤ) *
                b (p ^ (k' + 1 + 1 + i) * m) ^ (p ^ (k' + 1 + r - (k' + 1 + 1 + i))) := by
          rw [Finset.mul_sum]
          refine Finset.dvd_sum fun i _ => ?_
          have htot_i : ((p ^ (k' + 1 + 1 + i)).totient : ℤ) =
              (p : ℤ) ^ (k' + 1 + i) * ((p - 1 : ℕ) : ℤ) := by
            have hidx : k' + 1 + 1 + i = (k' + 1 + i) + 1 := by omega
            rw [hidx, Nat.totient_prime_pow_succ hp (k' + 1 + i), Nat.cast_mul, Nat.cast_pow]
          rw [hm_tot, htot_i]
          have hd1 : ((p : ℤ) ^ r) ∣ ((p : ℤ) ^ r * (u : ℤ)) := dvd_mul_right _ _
          have hd2 : ((p : ℤ) ^ (k' + 1)) ∣
              ((p : ℤ) ^ (k' + 1 + i) * ((p - 1 : ℕ) : ℤ)) *
                b (p ^ (k' + 1 + 1 + i) * m) ^ (p ^ (k' + 1 + r - (k' + 1 + 1 + i))) := by
            refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
            exact pow_dvd_pow (p : ℤ) (Nat.le_add_right (k' + 1) i)
          rw [pow_add (p : ℤ) (k' + 1) r, mul_comm ((p : ℤ) ^ (k' + 1))]
          exact mul_dvd_mul hd1 hd2
        have hhead_dvd := (dvd_add_left htail_dvd).mp hGm
        rw [hm_tot, pow_add (p : ℤ) (k' + 1) r, mul_comm ((p : ℤ) ^ (k' + 1)), mul_assoc] at hhead_dvd
        have hpr_ne : ((p : ℤ) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hu_dvd := (mul_dvd_mul_iff_left hpr_ne).mp hhead_dvd
        have hcop_u : IsCoprime ((p : ℤ) ^ (k' + 1)) (u : ℤ) := by
          rw [← Nat.cast_pow]
          exact Int.isCoprime_iff_nat_coprime.mpr (by
            simpa only [Int.natAbs_natCast] using
              (hp.coprime_iff_not_dvd.mpr hpu).pow_left (k' + 1))
        have hS_dvd : ((p : ℤ) ^ (k' + 1)) ∣
            ∑ j ∈ Finset.range (k' + 1 + 1),
              ((p ^ j).totient : ℤ) * b (p ^ j * m) ^ (p ^ (k' + 1 + r - j)) :=
          hcop_u.dvd_of_dvd_mul_left hu_dvd
        have hS_eq :
            (∑ j ∈ Finset.range (k' + 1 + 1),
              ((p ^ j).totient : ℤ) * b (p ^ j * m) ^ (p ^ (k' + 1 + r - j))) =
            ∑ j ∈ Finset.range (k' + 1 + 1),
              ((p ^ j).totient : ℤ) * b (p ^ j * m) ^ (p ^ (k' + 1 - j) * p ^ r) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hexp : k' + 1 + r - j = (k' + 1 - j) + r := by omega
          rw [hexp, pow_add p (k' + 1 - j) r]
        rw [hS_eq] at hS_dvd
        have hconst_dvd : ((p : ℤ) ^ (k' + 1)) ∣
            ∑ j ∈ Finset.range (k' + 1 + 1),
              ((p ^ j).totient : ℤ) * (b m) ^ (p ^ (k' + 1 - j) * p ^ r) :=
          prime_pow_burnside_dvd hp (k' + 1) (p ^ r) (fun _ => b m) (b m) (fun _ _ => by simp)
        have hsub_dvd := dvd_sub hS_dvd hconst_dvd
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ] at hsub_dvd
        have hinit_dvd : ((p : ℤ) ^ (k' + 1)) ∣
            ∑ j ∈ Finset.range (k' + 1),
              (((p ^ j).totient : ℤ) * b (p ^ j * m) ^ (p ^ (k' + 1 - j) * p ^ r) -
               ((p ^ j).totient : ℤ) * (b m) ^ (p ^ (k' + 1 - j) * p ^ r)) := by
          refine Finset.dvd_sum fun j hj => ?_
          have hj_lt : j < k' + 1 := Finset.mem_range.mp hj
          rw [← mul_sub]
          exact totient_mul_pow_sub_dvd hp (le_of_lt hj_lt) (ihk j hj_lt)
        have hlast := (dvd_add_right hinit_dvd).mp hsub_dvd
        simp only [Nat.sub_self, pow_zero, one_mul, ← mul_sub] at hlast
        rw [Nat.totient_prime_pow_succ hp k', Nat.cast_mul, Nat.cast_pow, pow_succ (p : ℤ) k',
          mul_assoc] at hlast
        have hpk'_ne : ((p : ℤ) ^ k') ≠ 0 := pow_ne_zero k' (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hp_mul_dvd := (mul_dvd_mul_iff_left hpk'_ne).mp hlast
        have hcop_pm1 : IsCoprime (p : ℤ) ((p - 1 : ℕ) : ℤ) := by
          refine Int.isCoprime_iff_nat_coprime.mpr ?_
          simp only [Int.natAbs_natCast]
          refine hp.coprime_iff_not_dvd.mpr ?_
          intro hdvd
          have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
          have hle : p ≤ p - 1 := Nat.le_of_dvd hpos hdvd
          omega
        have hpow_dvd : (p : ℤ) ∣ (b (p ^ (k' + 1) * m) ^ (p ^ r) - (b m) ^ (p ^ r)) :=
          hcop_pm1.dvd_of_dvd_mul_left hp_mul_dvd
        have hflt1 := prime_dvd_pow_prime_pow_sub_self hp r (b (p ^ (k' + 1) * m))
        have hflt2 := prime_dvd_pow_prime_pow_sub_self hp r (b m)
        have hcomb := dvd_add (dvd_sub hpow_dvd hflt1) hflt2
        have heq :
            (b (p ^ (k' + 1) * m) ^ (p ^ r) - (b m) ^ (p ^ r) -
              (b (p ^ (k' + 1) * m) ^ (p ^ r) - b (p ^ (k' + 1) * m))) +
            ((b m) ^ (p ^ r) - b m) =
            b (p ^ (k' + 1) * m) - b m := by ring
        rwa [heq] at hcomb

private lemma dvd_sub_of_isGhostBurnside {b : ℕ → ℤ}
    (hb : OMA.S_mo_16978.IsGhostBurnside b) :
    ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n → (p : ℤ) ∣ (b n - b (n / p)) := by
  intro n p hn hp hpn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  set k := n.factorization p
  set m := n / p ^ k
  have hnm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn0 hpn
  have h1 : (p : ℤ) ∣ (b (p ^ k * m) - b m) :=
    dvd_sub_of_isGhostBurnside_aux hb hp m hm_pos hpm k
  have h2 : (p : ℤ) ∣ (b (p ^ (k - 1) * m) - b m) :=
    dvd_sub_of_isGhostBurnside_aux hb hp m hm_pos hpm (k - 1)
  have hdiv : n / p = p ^ (k - 1) * m := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    conv_lhs => rw [← hnm, hk_eq]
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv, ← hnm]
  have hsub := dvd_sub h1 h2
  have heq : (b (p ^ k * m) - b m) - (b (p ^ (k - 1) * m) - b m) =
      b (p ^ k * m) - b (p ^ (k - 1) * m) := by ring
  rwa [heq] at hsub

theorem OMA.solution : type_of% @OMA.S_mo_16978.main := by
  intro b c hb hc
  have hb' := dvd_sub_of_isGhostBurnside hb
  have hc' := dvd_sub_of_isGhostBurnside hc
  refine ⟨isGhostBurnside_of_dvd_sub fun n p hn hp hpn => ?_,
    isGhostBurnside_of_dvd_sub fun n p hn hp hpn => ?_⟩
  · have h1 := hb' n p hn hp hpn
    have h2 := hc' n p hn hp hpn
    show (p : ℤ) ∣ ((b n + c n) - (b (n / p) + c (n / p)))
    have heq : (b n + c n) - (b (n / p) + c (n / p)) =
        (b n - b (n / p)) + (c n - c (n / p)) := by ring
    rw [heq]
    exact dvd_add h1 h2
  · have h1 := hb' n p hn hp hpn
    have h2 := hc' n p hn hp hpn
    show (p : ℤ) ∣ (b n * c n - b (n / p) * c (n / p))
    have heq : b n * c n - b (n / p) * c (n / p) =
        (b n - b (n / p)) * c n + b (n / p) * (c n - c (n / p)) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
