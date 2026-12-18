import OMAReductions.R_erdos_374_R1
import Mathlib

/-!
# Proof of erdos-374.R1.H1

Yudin Lemma 7.1: `R = {a ≥ 2 : ∀ c t, 1 ≤ t → t < a → ¬ IsSquare (a * t * c!)}` has positive lower
density. Choosing `P₀ ≥ 5` so that the divisor tail sum `∑_{c > P₀} 2^{π(c)} / √(sf(c!)) < 1/4`,
every integer `a ∈ [2, Z]` coprime to `P₀#`, not divisible by `p^2` for any prime `p > P₀`, and not
divisible by any `d ∣ sf(c!)` with `sf(c!) < d^2` (`c > P₀`) belongs to `R`. Since
`sf(c!) ≥ ∏_{c/2 < p ≤ c} p ≥ 2^{c/5}` eventually (via the central binomial coefficient bound) and
`π(c) ≤ c/20` eventually (via Chebyshev), the tail series converges and the bad sets together
remove less than half of the coprime density `φ(P₀#) / P₀#`.
-/
-- Credit: @longvvy

open scoped Classical Topology
open Finset Filter

namespace OMA.R_erdos_374_R1

private noncomputable def sfFac (c : ℕ) : ℕ :=
  ∏ p ∈ (c.factorial).primeFactors.filter (fun p => Odd ((c.factorial).factorization p)), p

private lemma sfFac_pos (c : ℕ) : 0 < sfFac c := by
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma sfFac_ne_zero (c : ℕ) : sfFac c ≠ 0 := (sfFac_pos c).ne'

private lemma factorization_sfFac (c p : ℕ) :
    (sfFac c).factorization p =
      if p ∈ (c.factorial).primeFactors ∧ Odd ((c.factorial).factorization p) then 1 else 0 := by
  classical
  unfold sfFac
  have hne : ∀ q ∈ (c.factorial).primeFactors.filter (fun q => Odd ((c.factorial).factorization q)), q ≠ 0 :=
    fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ q ∈ (c.factorial).primeFactors.filter (fun q => Odd ((c.factorial).factorization q)),
      q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [hq_prime.factorization]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_filter]

private lemma squarefree_sfFac (c : ℕ) : Squarefree (sfFac c) := by
  rw [Nat.squarefree_iff_factorization_le_one (sfFac_ne_zero c)]
  intro p
  rw [factorization_sfFac]
  split_ifs <;> omega

private lemma primeFactors_sfFac_subset (c : ℕ) : (sfFac c).primeFactors ⊆ Nat.primesLE c := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfac_ne : (sfFac c).factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization (sfFac c) ▸ hp)
  rw [factorization_sfFac] at hfac_ne
  split_ifs at hfac_ne with hmem
  · exact Nat.mem_primesLE.mpr ⟨hp_prime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hmem.1), hp_prime⟩
  · contradiction

private lemma coprime_sfFac_of_le {a c P₀ : ℕ} (hc : c ≤ P₀)
    (hcop : Nat.Coprime a (primorial P₀)) : Nat.Coprime a (sfFac c) := by
  refine Nat.coprime_of_dvd' fun p hp hpa hps => ?_
  have hp_mem : p ∈ (sfFac c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hps, sfFac_ne_zero c⟩
  have hp_le : p ≤ c := (Nat.mem_primesLE.mp (primeFactors_sfFac_subset c hp_mem)).1
  have hp_prim : p ∣ primorial P₀ := hp.dvd_primorial_iff.mpr (hp_le.trans hc)
  exact (hp.not_dvd_one (by rw [← hcop.symm]; exact Nat.dvd_gcd hp_prim hpa)).elim

private lemma sfFac_lt_gcd_sq {a c t : ℕ} (ha2 : 2 ≤ a) (ha_sf : Squarefree a)
    (ht1 : 1 ≤ t) (ht_lt : t < a) (hsq : IsSquare (a * t * c.factorial)) :
    sfFac c < (Nat.gcd a (sfFac c)) ^ 2 := by
  set d := Nat.gcd a (sfFac c)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (sfFac_pos c)
  set a' := a / d
  set s' := sfFac c / d
  have ha_eq : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs_eq : d * s' = sfFac c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime a' s' := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha'_ne : a' ≠ 0 := fun h => by rw [h, mul_zero] at ha_eq; omega
  have hs'_ne : s' ≠ 0 := fun h => by rw [h, mul_zero] at hs_eq; exact sfFac_ne_zero c hs_eq.symm
  have ht_ne : t ≠ 0 := by omega
  rcases hsq with ⟨u, hu⟩
  have hprod_ne : a * t * c.factorial ≠ 0 := by positivity
  have hu_ne : u ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact hprod_ne hu
  have heven : ∀ p, Even ((a * t * c.factorial).factorization p) := by
    intro p
    rw [hu, Nat.factorization_mul hu_ne hu_ne]
    exact ⟨u.factorization p, rfl⟩
  have hadd : ∀ p, (a * t * c.factorial).factorization p =
      a.factorization p + t.factorization p + (c.factorial).factorization p := by
    intro p
    rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero c),
      Nat.factorization_mul (by omega) ht_ne]
    simp only [Finsupp.coe_add, Pi.add_apply]
  have ha_le1 : ∀ p, a.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (by omega)).mp ha_sf
  have hs_le1 : ∀ p, (sfFac c).factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (sfFac_ne_zero c)).mp (squarefree_sfFac c)
  have ha'_dvd_t : a' ∣ t := by
    rw [← Nat.factorization_le_iff_dvd ha'_ne ht_ne]
    intro p
    by_cases hp : a'.factorization p = 0
    · omega
    · have hp_prime : p.Prime :=
        Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hp)
      have ha_fac : a.factorization p = d.factorization p + a'.factorization p := by
        rw [← ha_eq, Nat.factorization_mul hd_pos.ne' ha'_ne]; rfl
      have ha_p := ha_le1 p
      have ha'_1 : a'.factorization p = 1 := by omega
      have hd_0 : d.factorization p = 0 := by omega
      have hs'_0 : s'.factorization p = 0 := by
        by_contra hne
        have hp_s' : p ∣ s' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        have hp_a' : p ∣ a' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hp)
        exact hp_prime.not_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd hp_a' hp_s')
      have hsf_0 : (sfFac c).factorization p = 0 := by
        rw [← hs_eq, Nat.factorization_mul hd_pos.ne' hs'_ne]
        simp [hd_0, hs'_0]
      have hc_even : Even ((c.factorial).factorization p) := by
        rw [factorization_sfFac] at hsf_0
        by_cases hodd : Odd ((c.factorial).factorization p)
        · have hp_mem : p ∈ (c.factorial).primeFactors := by
            refine Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, Nat.factorial_ne_zero c⟩
            exact Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by intro hz; simp [hz] at hodd))
          simp [hp_mem, hodd] at hsf_0
        · exact Nat.not_odd_iff_even.mp hodd
      have hev := heven p
      rw [hadd p] at hev
      have ha_odd : Odd (a.factorization p) := by rw [show a.factorization p = 1 by omega]; exact odd_one
      have ht_odd : Odd (t.factorization p) := by
        rcases hev with ⟨k, hk⟩
        rcases hc_even with ⟨m, hm⟩
        rcases ha_odd with ⟨r, hr⟩
        rw [hm, hr] at hk
        exact ⟨t.factorization p / 2, by omega⟩
      have ht_pos : 1 ≤ t.factorization p := Nat.pos_of_ne_zero fun h => by simp [h] at ht_odd
      omega
  have hs'_dvd_t : s' ∣ t := by
    rw [← Nat.factorization_le_iff_dvd hs'_ne ht_ne]
    intro p
    by_cases hp : s'.factorization p = 0
    · omega
    · have hp_prime : p.Prime :=
        Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hp)
      have hs_fac : (sfFac c).factorization p = d.factorization p + s'.factorization p := by
        rw [← hs_eq, Nat.factorization_mul hd_pos.ne' hs'_ne]; rfl
      have hs_p := hs_le1 p
      have hs'_1 : s'.factorization p = 1 := by omega
      have hd_0 : d.factorization p = 0 := by omega
      have ha'_0 : a'.factorization p = 0 := by
        by_contra hne
        have hp_a' : p ∣ a' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        have hp_s' : p ∣ s' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hp)
        exact hp_prime.not_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd hp_a' hp_s')
      have ha_0 : a.factorization p = 0 := by
        rw [← ha_eq, Nat.factorization_mul hd_pos.ne' ha'_ne]
        simp [hd_0, ha'_0]
      have hsf_1 : (sfFac c).factorization p = 1 := by omega
      rw [factorization_sfFac] at hsf_1
      have hc_odd : Odd ((c.factorial).factorization p) := by
        split_ifs at hsf_1 with hmem
        exact hmem.2
      have hev := heven p
      rw [hadd p, ha_0, zero_add] at hev
      have ht_odd : Odd (t.factorization p) := by
        rcases hev with ⟨k, hk⟩
        rcases hc_odd with ⟨m, hm⟩
        rw [hm] at hk
        exact ⟨t.factorization p / 2, by omega⟩
      have ht_pos : 1 ≤ t.factorization p := Nat.pos_of_ne_zero fun h => by simp [h] at ht_odd
      omega
  have hmul_dvd : a' * s' ∣ t := hcop.mul_dvd_of_dvd_of_dvd ha'_dvd_t hs'_dvd_t
  have hmul_lt : a' * s' < a := (Nat.le_of_dvd ht1 hmul_dvd).trans_lt ht_lt
  have hlt_sq : a * sfFac c < a * d ^ 2 := by
    calc a * sfFac c = (d * a') * (d * s') := by rw [ha_eq, hs_eq]
      _ = d ^ 2 * (a' * s') := by ring
      _ < d ^ 2 * a := Nat.mul_lt_mul_of_pos_left hmul_lt (pow_pos hd_pos 2)
      _ = a * d ^ 2 := mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hlt_sq

private noncomputable def midPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n)).filter Nat.Prime

private noncomputable def midProd (n : ℕ) : ℕ :=
  ∏ p ∈ midPrimes n, p

private lemma midProd_pos (n : ℕ) : 0 < midProd n :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ M) : (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p S)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr fun heq => hpS (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p S))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma midProd_dvd_sfFac {c : ℕ} (_hc : 2 ≤ c) : midProd (c / 2) ∣ sfFac c := by
  refine prod_primes_dvd_of_forall_dvd
    (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_prime⟩
  rcases Finset.mem_Ioc.mp hp_ioc with ⟨hlt, hle⟩
  have hpc : p ≤ c := hle.trans (Nat.mul_div_le c 2)
  have h2p : c < 2 * p := by omega
  have hfac1 : (c.factorial).factorization p = 1 := by
    have hfact_eq : c.factorial = ∏ k ∈ Finset.Ico 1 (c + 1), k :=
      (Finset.prod_Ico_id_eq_factorial c).symm
    have hp_mem : p ∈ Finset.Ico 1 (c + 1) := Finset.mem_Ico.mpr ⟨hp_prime.one_le, by omega⟩
    have hne0 : ∀ k ∈ Finset.Ico 1 (c + 1), k ≠ 0 := fun k hk => by
      have := (Finset.mem_Ico.mp hk).1; omega
    rw [hfact_eq, Nat.factorization_prod hne0]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ k ∈ Finset.Ico 1 (c + 1),
        k.factorization p = if k = p then 1 else 0 := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkc⟩
      split_ifs with hkp
      · subst hkp; exact hp_prime.factorization_self
      · refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
        rcases hdvd with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          rcases m with _ | m
          · simp at hk1
          · omega
        have hm2 : 2 ≤ m := by
          rcases eq_or_lt_of_le hm1 with rfl | hgt
          · simp at hkp
          · omega
        have hkm : 2 * p ≤ p * m := by nlinarith
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hp_mem]
  have h_pos : (sfFac c).factorization p = 1 := by
    rw [factorization_sfFac]
    have hp_mem : p ∈ (c.factorial).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_factorial.mpr hpc, Nat.factorial_ne_zero c⟩
    have hodd : Odd ((c.factorial).factorization p) := by rw [hfac1]; exact odd_one
    simp [hp_mem, hodd]
  exact Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega))

private lemma four_pow_le_two_mul_add_one_mul_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
  calc 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.centralBinom n :=
      Finset.sum_le_sum fun k _ => Nat.choose_le_centralBinom k n
    _ = (2 * n + 1) * Nat.centralBinom n := by simp

private lemma centralBinom_le_midProd_mul {n : ℕ} (hn : 2 < n) :
    Nat.centralBinom n ≤ midProd n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
  have hn_pos : 0 < n := by omega
  have hn2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom n).factorization p
  have hprod_all : Nat.centralBinom n = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    (Nat.prod_pow_factorization_centralBinom n).symm
  rw [hprod_all]
  let S_all := Finset.range (2 * n + 1)
  have hsplit1 : ∏ p ∈ S_all, f p =
      (∏ p ∈ S_all.filter (· ≤ 2 * n / 3), f p) *
        (∏ p ∈ S_all.filter (fun p => ¬ p ≤ 2 * n / 3), f p) :=
    (Finset.prod_filter_mul_prod_filter_not S_all (· ≤ 2 * n / 3) f).symm
  rw [hsplit1, mul_comm (midProd n)]
  refine Nat.mul_le_mul ?_ ?_
  · have h_sub : S_all.filter (· ≤ 2 * n / 3) = Finset.range (2 * n / 3 + 1) := by
      ext p; simp only [S_all, Finset.mem_filter, Finset.mem_range]; omega
    rw [h_sub]
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hS : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2 * n / 3 + 1), f p := by
      refine Finset.prod_filter_of_ne fun p _ hp => ?_
      contrapose! hp
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod' fun p _ =>
        Nat.pow_factorization_choose_le (mul_pos two_pos hn_pos)).trans ?_
      have hcard_Icc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right hn2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard_Icc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · calc ∏ p ∈ S with ¬ p ≤ Nat.sqrt (2 * n), f p
          ≤ ∏ p ∈ S with ¬ p ≤ Nat.sqrt (2 * n), p := by
            refine Finset.prod_le_prod' fun p hp => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
            refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
            exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
        _ ≤ primorial (2 * n / 3) := by
            rw [primorial_eq_prod_primesLE, Nat.primesLE_eq_filter_range]
            exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_lt.le
        _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  · have h_mid_eq : ∏ p ∈ S_all.filter (fun p => ¬ p ≤ 2 * n / 3), f p =
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, f p := by
      symm
      refine Finset.prod_subset (fun p hp => ?_) (fun p hp hp_not => ?_)
      · rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _⟩
        rcases Finset.mem_Ioc.mp hp_ioc with ⟨hnp, hp2n⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · dsimp only [f]
        rcases Finset.mem_filter.mp hp with ⟨hp_range, hp_gt⟩
        by_cases hp_prime : p.Prime
        · have hp_le_n : p ≤ n := by
            by_contra hlt
            exact hp_not (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hlt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_range)⟩,
                hp_prime⟩)
          have h2n_lt_3p : 2 * n < 3 * p := by omega
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp_le_n h2n_lt_3p, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp_prime, pow_zero]
    rw [h_mid_eq]
    refine Finset.prod_le_prod' fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _⟩
    have hnp : n < p := (Finset.mem_Ioc.mp hp_ioc).1
    have hsq : 2 * n < p ^ 2 := by nlinarith
    calc f p = p ^ (Nat.centralBinom n).factorization p := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) (Nat.factorization_choose_le_one hsq)
      _ = p := pow_one p

private lemma rpow_lt_isLittleO {a b : ℝ} (hab : a < b) :
    (fun x : ℝ => x ^ a) =o[atTop] (fun x : ℝ => x ^ b) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx b).ne'
  · refine Tendsto.congr' ?_ (tendsto_rpow_atTop (sub_pos.mpr hab)).inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Pi.inv_apply, Real.rpow_sub hx, inv_div]

private lemma const_isLittleO_rpow {c b : ℝ} (hb : 0 < b) :
    (fun _ : ℝ => c) =o[atTop] (fun x : ℝ => x ^ b) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx b).ne'
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul (tendsto_rpow_atTop hb).inv_tendsto_atTop

private lemma midProd_eventually_ge :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((5 : ℝ) / 12 * (n : ℝ)) ≤ (midProd n : ℝ) := by
  have hlog_o : Real.log =o[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hsqrt_log_o : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
    have h1 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop]
        (fun x : ℝ => Real.sqrt x * x ^ (1 / 4 : ℝ)) :=
      (Asymptotics.isBigO_refl Real.sqrt atTop).mul_isLittleO hlog_o
    have h2 : (fun x : ℝ => Real.sqrt x * x ^ (1 / 4 : ℝ)) =O[atTop]
        (fun x : ℝ => x ^ (3 / 4 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), one_mul]
      norm_num
    have h3 : (fun x : ℝ => x ^ (3 / 4 : ℝ)) =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
      rpow_lt_isLittleO (by norm_num)
    simpa using (h1.trans_isBigO h2).trans h3
  have hlog1_o : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
    have hcomp := (isLittleO_log_rpow_atTop one_pos).comp_tendsto
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    have hO : (fun x : ℝ => (x + 1) ^ (1 : ℝ)) =O[atTop] (fun x : ℝ => x) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ x + 1),
        Real.norm_of_nonneg (by linarith : 0 ≤ x)]
      linarith
    exact hcomp.trans_isBigO hO
  have heps : 0 < Real.log 2 / 16 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hbound1 := hsqrt_log_o.bound heps
  have hbound2 := hlog1_o.bound heps
  have htend : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [htend.eventually hbound1, htend.eventually hbound2,
    eventually_ge_atTop 3] with n hn1 hn2 hn3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < 2 * n := by linarith
  have hn1_le : Real.sqrt (2 * n) * Real.log (2 * n) ≤ (Real.log 2 / 16) * (2 * n) := by
    have := le_trans (le_abs_self _) hn1
    simpa [Real.norm_of_nonneg hn2_pos.le] using this
  have hn2_le : Real.log (2 * n + 1) ≤ (Real.log 2 / 16) * (2 * n) := by
    have := le_trans (le_abs_self _) hn2
    simpa [Real.norm_of_nonneg hn2_pos.le] using this
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * n) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hlog2n_nonneg : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have hlog_prod : Real.log ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ)) ≤
      (Real.log 2 / 4) * (n : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn2_pos]
    calc Real.log (2 * n + 1) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n)
        ≤ Real.log (2 * n + 1) + Real.sqrt (2 * n) * Real.log (2 * n) := by gcongr
      _ ≤ (Real.log 2 / 16) * (2 * n) + (Real.log 2 / 16) * (2 * n) := add_le_add hn2_le hn1_le
      _ = (Real.log 2 / 4) * n := by ring
  have hexp_prod : (2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 4) := by
    rw [← Real.exp_le_exp] at hlog_prod
    have hlhs : Real.exp (Real.log ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ))) =
        (2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ) :=
      Real.exp_log (by positivity)
    have hrhs : Real.exp ((Real.log 2 / 4) * (n : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    linarith
  have h4_le : (4 : ℝ) ^ (2 * n / 3 : ℕ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3 * (n : ℝ)) := by
    have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ (2 : ℝ) * (n : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (2 * n) 3
    calc (4 : ℝ) ^ (2 * n / 3 : ℕ) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((2 * n / 3 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
      _ = (2 : ℝ) ^ (2 * ((2 * n / 3 : ℕ) : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 3 * (n : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
  have h_nat : 4 ^ n ≤ midProd n * ((2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) := by
    calc 4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := four_pow_le_two_mul_add_one_mul_centralBinom n
      _ ≤ (2 * n + 1) * (midProd n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) :=
          Nat.mul_le_mul_left _ (centralBinom_le_midProd_mul hn3)
      _ = _ := by ring
  have h_real : (4 : ℝ) ^ (n : ℝ) ≤ (midProd n : ℝ) *
      ((2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ ((4 : ℝ) / 3 * (n : ℝ))) := by
    have h_nat_r : (4 : ℝ) ^ (n : ℝ) ≤ (midProd n : ℝ) *
        (((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ)) *
          (4 : ℝ) ^ (2 * n / 3 : ℕ)) := by
      have hcast : ((4 ^ n : ℕ) : ℝ) ≤
          ((midProd n * ((2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) : ℕ) : ℝ) := by
        exact_mod_cast h_nat
      push_cast at hcast
      rw [Real.rpow_natCast, Real.rpow_natCast]
      linarith
    have hmid_nn : (0 : ℝ) ≤ midProd n := Nat.cast_nonneg _
    have hmul := mul_le_mul hexp_prod h4_le (by positivity) (by positivity)
    exact h_nat_r.trans (mul_le_mul_of_nonneg_left hmul hmid_nn)
  have h4n : (4 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  have hprod_2 : (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ ((4 : ℝ) / 3 * (n : ℝ)) =
      (2 : ℝ) ^ ((19 : ℝ) / 12 * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [h4n, hprod_2] at h_real
  have h2_sum : (2 : ℝ) ^ ((5 : ℝ) / 12 * (n : ℝ)) * (2 : ℝ) ^ ((19 : ℝ) / 12 * (n : ℝ)) =
      (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [← h2_sum] at h_real
  exact le_of_mul_le_mul_right h_real (by positivity)

private lemma sfFac_eventually_ge :
    ∀ᶠ c : ℕ in atTop, (2 : ℝ) ^ ((c : ℝ) / 5) ≤ (sfFac c : ℝ) := by
  have htend : Tendsto (fun c : ℕ => c / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun c hc => by omega⟩
  filter_upwards [htend.eventually midProd_eventually_ge, eventually_ge_atTop 25] with c hc_mid hc25
  have hdvd : midProd (c / 2) ≤ sfFac c :=
    Nat.le_of_dvd (sfFac_pos c) (midProd_dvd_sfFac (by omega))
  have hcast : (midProd (c / 2) : ℝ) ≤ sfFac c := by exact_mod_cast hdvd
  have h5_le : (c : ℝ) / 5 ≤ (5 : ℝ) / 12 * ((c / 2 : ℕ) : ℝ) := by
    have hhalf : ((c : ℝ) - 1) / 2 ≤ ((c / 2 : ℕ) : ℝ) := by
      have : c - 1 ≤ 2 * (c / 2) := by omega
      have h1 : ((c - 1 : ℕ) : ℝ) ≤ 2 * ((c / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h1
      linarith
    have hc_real : (25 : ℝ) ≤ c := by exact_mod_cast hc25
    linarith
  have hpow : (2 : ℝ) ^ ((c : ℝ) / 5) ≤ (2 : ℝ) ^ ((5 : ℝ) / 12 * ((c / 2 : ℕ) : ℝ)) := by
    gcongr; norm_num
  exact hpow.trans (hc_mid.trans hcast)

private lemma primeCounting_eventually_le :
    ∀ᶠ c : ℕ in atTop, (Nat.primeCounting c : ℝ) ≤ (c : ℝ) / 20 := by
  have hcheb := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlog : ∀ᶠ c : ℕ in atTop, 20 * (Real.log 4 + 1) ≤ Real.log (c : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hcheb, hlog, eventually_ge_atTop 2] with c hc_pi hc_log hc2
  simp only [Nat.floor_natCast] at hc_pi
  have hlog_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  refine hc_pi.trans ?_
  rw [div_le_iff₀ hlog_pos]
  calc (Real.log 4 + 1) * (c : ℝ) = (20 * (Real.log 4 + 1)) * ((c : ℝ) / 20) := by ring
    _ ≤ Real.log (c : ℝ) * ((c : ℝ) / 20) := by
        refine mul_le_mul_of_nonneg_right hc_log (div_nonneg (Nat.cast_nonneg c) (by norm_num))
    _ = (c : ℝ) / 20 * Real.log (c : ℝ) := mul_comm _ _

private noncomputable def tailTerm (c : ℕ) : ℝ :=
  (2 : ℝ) ^ (Nat.primeCounting c : ℝ) / Real.sqrt (sfFac c : ℝ)

private lemma summable_tailTerm : Summable tailTerm := by
  have hev : ∀ᶠ c : ℕ in atTop, tailTerm c ≤ ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ c := by
    filter_upwards [sfFac_eventually_ge, primeCounting_eventually_le] with c hsf hpi
    unfold tailTerm
    have hsqrt : (2 : ℝ) ^ ((c : ℝ) / 10) ≤ Real.sqrt (sfFac c : ℝ) := by
      calc (2 : ℝ) ^ ((c : ℝ) / 10) = Real.sqrt ((2 : ℝ) ^ ((c : ℝ) / 5)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
        _ ≤ Real.sqrt (sfFac c : ℝ) := Real.sqrt_le_sqrt hsf
    have hnum : (2 : ℝ) ^ (Nat.primeCounting c : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) / 20) := by
      gcongr; norm_num
    calc (2 : ℝ) ^ (Nat.primeCounting c : ℝ) / Real.sqrt (sfFac c : ℝ)
        ≤ (2 : ℝ) ^ ((c : ℝ) / 20) / (2 : ℝ) ^ ((c : ℝ) / 10) := by
          gcongr
      _ = (2 : ℝ) ^ ((c : ℝ) / 20 - (c : ℝ) / 10) := (Real.rpow_sub (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((-1 / 20 : ℝ) * (c : ℝ)) := by congr 1; ring
      _ = ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ (c : ℝ) := by rw [← Real.rpow_mul (by norm_num)]
      _ = ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ c := Real.rpow_natCast _ c
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun c : ℕ => ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ (c + N)) := by
    rw [summable_nat_add_iff N]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  exact hgeom.of_nonneg_of_le
    (fun c => div_nonneg (by positivity) (Real.sqrt_nonneg _))
    (fun c => hN (c + N) (by omega))

private lemma card_divisors_sfFac_le (c : ℕ) :
    (sfFac c).divisors.card ≤ 2 ^ Nat.primeCounting c := by
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hsub : (sfFac c).divisors ⊆ (Nat.primesLE c).powerset.image f := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_ne : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; exact sfFac_ne_zero c hd.1
    have hd_sf : Squarefree d := (squarefree_sfFac c).squarefree_of_dvd hd.1
    have hd_le1 : ∀ p, d.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hd_ne).mp hd_sf
    have hfd : f d.primeFactors = d := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd_ne]
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos : 0 < d.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd_ne (Nat.dvd_of_mem_primeFactors hp)
      have h1 := hd_le1 p
      rw [show d.factorization p = 1 by omega, pow_one]
    refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, hfd⟩
    exact (Nat.primeFactors_mono hd.1 (sfFac_ne_zero c)).trans (primeFactors_sfFac_subset c)
  calc (sfFac c).divisors.card ≤ ((Nat.primesLE c).powerset.image f).card :=
        Finset.card_le_card hsub
    _ ≤ (Nat.primesLE c).powerset.card := Finset.card_image_le
    _ = 2 ^ (Nat.primesLE c).card := Finset.card_powerset _
    _ = 2 ^ Nat.primeCounting c := by rw [Nat.primesLE_card_eq_primeCounting]

private lemma card_Icc_coprime_eq_mul_totient {q M : ℕ} (hM : 0 < M) :
    ((Finset.Icc 1 (q * M)).filter (fun x => Nat.Coprime x M)).card = q * M.totient := by
  let g : ℕ × ℕ → ℕ := fun p => p.1 * M + p.2
  have hinj : Set.InjOn g (Finset.range q ×ˢ Finset.Icc 1 M : Finset (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.coe_product, Finset.coe_range, Finset.coe_Icc, Set.mem_prod,
      Set.mem_Iio, Set.mem_Icc] at hp1 hp2
    dsimp only [g] at heq
    have hq_eq : p1.1 = p2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p1.1 * M + p1.2 ≤ (p1.1 + 1) * M := by nlinarith
        have h2 : (p1.1 + 1) * M + 1 ≤ p2.1 * M + p2.2 := by nlinarith
        omega
      · have h1 : p2.1 * M + p2.2 ≤ (p2.1 + 1) * M := by nlinarith
        have h2 : (p2.1 + 1) * M + 1 ≤ p1.1 * M + p1.2 := by nlinarith
        omega
    have hr_eq : p1.2 = p2.2 := by rw [hq_eq] at heq; omega
    exact Prod.ext hq_eq hr_eq
  have him : (Finset.range q ×ˢ Finset.Icc 1 M).image g = Finset.Icc 1 (q * M) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, g]
    constructor
    · rintro ⟨⟨k, r⟩, ⟨hk, hr1, hrM⟩, rfl⟩
      have hkM : (k + 1) * M ≤ q * M := Nat.mul_le_mul_right M hk
      exact ⟨by omega, by nlinarith⟩
    · intro ⟨hx1, hxqM⟩
      have hsub_lt : x - 1 < q * M := by omega
      refine ⟨⟨(x - 1) / M, (x - 1) % M + 1⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsub_lt)
      · omega
      · exact Nat.mod_lt _ hM
      · have hdm := Nat.div_add_mod (x - 1) M
        have hcomm : (x - 1) / M * M = M * ((x - 1) / M) := mul_comm _ _
        dsimp only; omega
  have hfilt : ((Finset.range q ×ˢ Finset.Icc 1 M).filter
      (fun p : ℕ × ℕ => Nat.Coprime p.2 M)).image g =
      (Finset.Icc 1 (q * M)).filter (fun x => Nat.Coprime x M) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨k, r⟩, ⟨⟨hk, hr1, hrM⟩, hcop⟩, rfl⟩
      have hkM : (k + 1) * M ≤ q * M := Nat.mul_le_mul_right M hk
      have hkrM : k * M + r ≤ (k + 1) * M := by nlinarith
      refine ⟨⟨by dsimp only [g]; omega, ?_⟩, ?_⟩
      · dsimp only [g]; exact hkrM.trans hkM
      · dsimp only [g]
        simpa [Nat.coprime_mul_left_add_right] using hcop
    · intro ⟨⟨hx1, hxqM⟩, hcop⟩
      have hmem : x ∈ (Finset.range q ×ˢ Finset.Icc 1 M).image g :=
        him ▸ Finset.mem_Icc.mpr ⟨hx1, hxqM⟩
      rcases Finset.mem_image.mp hmem with ⟨⟨k, r⟩, hkr, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hkr
      refine ⟨⟨k, r⟩, ⟨hkr, ?_⟩, rfl⟩
      dsimp only [g] at hcop
      simpa [Nat.coprime_mul_left_add_right] using hcop
  rw [← hfilt, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hprod_filt : (Finset.range q ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => Nat.Coprime p.2 M) =
      Finset.range q ×ˢ (Finset.Icc 1 M).filter (fun r => Nat.Coprime r M) := by
    ext ⟨k, r⟩; simp [and_assoc]
  rw [hprod_filt, Finset.card_product, Finset.card_range]
  congr 1
  rw [Nat.totient_eq_card_coprime]
  by_cases hM1 : M = 1
  · subst hM1; decide
  · have hcop0 : ¬ Nat.Coprime M 0 := by simp [hM1]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨hr1, hrM⟩, hcop⟩
      rcases eq_or_lt_of_le hrM with rfl | hlt
      · simp only [Nat.coprime_self] at hcop; exact absurd hcop hM1
      · exact ⟨hlt, hcop⟩
    · rintro ⟨hrM, hcop⟩
      have hr0 : r ≠ 0 := fun h => by subst h; exact hcop0 hcop
      exact ⟨⟨by omega, hrM.le⟩, hcop⟩

private lemma card_Icc_coprime_ge (N M : ℕ) (hM : 0 < M) :
    (N / M) * M.totient ≤ ((Finset.Icc 1 N).filter (fun x => Nat.Coprime x M)).card := by
  rw [← card_Icc_coprime_eq_mul_totient hM]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.div_mul_le_self N M)

private lemma card_Icc_coprime_le (N M : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 N).filter (fun x => Nat.Coprime x M)).card ≤ (N / M + 1) * M.totient := by
  rw [← card_Icc_coprime_eq_mul_totient hM]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  refine Finset.Icc_subset_Icc_right ?_
  have hlt := Nat.lt_div_mul_add hM (a := N)
  nlinarith

private lemma card_coprime_multiples_le {Z d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    ((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card ≤
      (Z / d / M + 1) * M.totient := by
  let S1 := (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)
  let S2 := (Finset.Icc 1 (Z / d)).filter (fun b => Nat.Coprime b M)
  have hsub : S1 ⊆ S2.image (d * ·) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_icc, ha_cop, b, rfl⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haZ⟩
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · by_contra hb0
      have : b = 0 := by omega
      subst this; simp at ha1
    · exact Nat.le_div_iff_mul_le hd |>.mpr (by linarith)
    · exact ha_cop.coprime_dvd_left (dvd_mul_left b d)
  calc S1.card ≤ (S2.image (d * ·)).card := Finset.card_le_card hsub
    _ ≤ S2.card := Finset.card_image_le
    _ ≤ (Z / d / M + 1) * M.totient := card_Icc_coprime_le (Z / d) M hM

private lemma sum_Ioc_inv_sq_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · have hsub : ∀ k ∈ Finset.Ioc A B,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hkA, _⟩
      have hk2 : 2 ≤ k := by omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hkm1]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < k := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hkm_pos.ne' hk_pos.ne', div_le_div_iff₀ (pow_pos hk_pos 2) (mul_pos hkm_pos hk_pos)]
      nlinarith
    calc ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ioc A B, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hsub
      _ = ∑ i ∈ Finset.Ico A B, (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro k1 hk1 k2 hk2 heq
            rcases Finset.mem_Ioc.mp hk1 with ⟨h1, _⟩
            rcases Finset.mem_Ioc.mp hk2 with ⟨h2, _⟩
            omega
          · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
            exact ⟨i + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rcases Finset.mem_Ioc.mp hk with ⟨h1, _⟩
            rw [show k - 1 + 1 = k by omega]
      _ = 1 / (A : ℝ) - 1 / (B : ℝ) := by
          clear hsub
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top hm, ih]
            ring
      _ ≤ 1 / (A : ℝ) := by
          have hB_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
          linarith
  · have : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity

private lemma cast_div_div_le {Z d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    ((Z / d / M : ℕ) : ℝ) ≤ (Z : ℝ) / (d : ℝ) / (M : ℝ) := by
  have h1 : (Z / d / M : ℕ) * M * d ≤ Z := by
    calc (Z / d / M : ℕ) * M * d ≤ (Z / d) * d := Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)
      _ ≤ Z := Nat.div_mul_le_self _ _
  have h1_r : ((Z / d / M : ℕ) : ℝ) * (M : ℝ) * (d : ℝ) ≤ (Z : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ (Nat.cast_pos.mpr hM), le_div_iff₀ (Nat.cast_pos.mpr hd)]
  linarith

private lemma err_eventually_le (M C₂ C₃ : ℕ) {α : ℝ} (hα_pos : 0 < α) :
    ∀ᶠ Z : ℕ in atTop,
      ((M.totient : ℝ) * ((Nat.sqrt (Nat.sqrt Z) : ℝ) +
        ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) + 1 : ℝ) *
          (2 : ℝ) ^ (((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20))) +
        (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ) + (M.totient : ℝ) + 1) ≤ (α / 20) * (Z : ℝ) := by
  have hZ_log : (fun Z : ℕ => (Nat.log 2 Z : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) := by
    have hlogZ : (fun Z : ℕ => Real.log (Z : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
    have hO : (fun Z : ℕ => (Nat.log 2 Z : ℝ)) =O[atTop] (fun Z : ℕ => Real.log (Z : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_
      filter_upwards [eventually_ge_atTop 2] with Z hZ
      have h2pow : (2 : ℝ) ^ (Nat.log 2 Z : ℝ) ≤ Z := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hle : (Nat.log 2 Z : ℝ) * Real.log 2 ≤ Real.log Z := by
        have := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_rpow (by norm_num)] at this
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogZ_nn]
      have h1 : (Nat.log 2 Z : ℝ) ≤ Real.log (Z : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hle
      have hinv_le : 1 / Real.log 2 ≤ 2 / Real.log 2 :=
        div_le_div_of_nonneg_right (by norm_num) hlog2.le
      have h2 : Real.log (Z : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (Z : ℝ) := by
        rw [div_eq_mul_one_div, mul_comm (Real.log (Z : ℝ))]
        exact mul_le_mul_of_nonneg_right hinv_le hlogZ_nn
      exact h1.trans h2
    exact hO.trans_isLittleO hlogZ
  have hZ_sqrt4 : ∀ Z : ℕ, (Nat.sqrt (Nat.sqrt Z) : ℝ) ≤ (Z : ℝ) ^ (1 / 4 : ℝ) := by
    intro Z
    have h1 : (Nat.sqrt (Nat.sqrt Z) : ℕ) ^ 4 ≤ Z := by
      have a := Nat.sqrt_le (Nat.sqrt Z)
      have b := Nat.sqrt_le Z
      nlinarith
    have h2 : ((Nat.sqrt (Nat.sqrt Z) : ℝ) ^ (4 : ℝ)) ≤ (Z : ℝ) := by
      rw [Real.rpow_ofNat]; exact_mod_cast h1
    calc (Nat.sqrt (Nat.sqrt Z) : ℝ) = ((Nat.sqrt (Nat.sqrt Z) : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (Z : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hZ_sqrt4_ge : ∀ Z : ℕ, (Z : ℝ) ^ (1 / 4 : ℝ) - 2 ≤ (Nat.sqrt (Nat.sqrt Z) : ℝ) := by
    intro Z
    have h1 : Z < (Nat.sqrt Z + 1) ^ 2 := by nlinarith [Nat.lt_succ_sqrt Z]
    have h2 : Nat.sqrt Z < (Nat.sqrt (Nat.sqrt Z) + 1) ^ 2 := by nlinarith [Nat.lt_succ_sqrt (Nat.sqrt Z)]
    have h3 : (Z : ℝ) < (((Nat.sqrt (Nat.sqrt Z) : ℝ) + 2) ^ (4 : ℝ)) := by
      have hsq1 : Nat.sqrt Z + 1 ≤ (Nat.sqrt (Nat.sqrt Z) + 1) ^ 2 := h2
      have hsq : Nat.sqrt Z + 1 ≤ (Nat.sqrt (Nat.sqrt Z) + 2) ^ 2 :=
        hsq1.trans (Nat.pow_le_pow_left (by omega) 2)
      have hpow : (Nat.sqrt Z + 1) ^ 2 ≤ ((Nat.sqrt (Nat.sqrt Z) + 2) ^ 2) ^ 2 :=
        Nat.pow_le_pow_left hsq 2
      have : Z < (Nat.sqrt (Nat.sqrt Z) + 2) ^ 4 := by
        calc Z < (Nat.sqrt Z + 1) ^ 2 := h1
          _ ≤ ((Nat.sqrt (Nat.sqrt Z) + 2) ^ 2) ^ 2 := hpow
          _ = (Nat.sqrt (Nat.sqrt Z) + 2) ^ 4 := by ring
      rw [Real.rpow_ofNat]; exact_mod_cast this
    have h4 : (Z : ℝ) ^ (1 / 4 : ℝ) ≤ ((Nat.sqrt (Nat.sqrt Z) : ℝ) + 2) := by
      calc (Z : ℝ) ^ (1 / 4 : ℝ) ≤ (((Nat.sqrt (Nat.sqrt Z) : ℝ) + 2) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h3.le (by norm_num)
        _ = (Nat.sqrt (Nat.sqrt Z) : ℝ) + 2 := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have ho_big : (fun Z : ℕ =>
      (M.totient : ℝ) * ((Nat.sqrt (Nat.sqrt Z) : ℝ) +
        ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) + 1 : ℝ) *
          (2 : ℝ) ^ (((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20))) +
        (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ) + (M.totient : ℝ) + 1) =o[atTop]
      (fun Z : ℕ => (Z : ℝ)) := by
    have ho_sqrt4 : (fun Z : ℕ => (Nat.sqrt (Nat.sqrt Z) : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ)) := by
      have hO : (fun Z : ℕ => (Nat.sqrt (Nat.sqrt Z) : ℝ)) =O[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) :=
        Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun Z => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
          exact hZ_sqrt4 Z)
      have ho : (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 : ℝ)) :=
        (rpow_lt_isLittleO (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
      simpa using hO.trans_isLittleO ho
    have ho_cmax : (fun Z : ℕ => ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) + 1 : ℝ)) =o[atTop]
        (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) := by
      have hc1 : (fun Z : ℕ => ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) + 1 : ℝ)) =O[atTop]
          (fun Z : ℕ => (Nat.log 2 Z : ℝ) + 1) := by
        refine Asymptotics.IsBigO.of_bound (C₂ + 11) ?_
        filter_upwards [eventually_ge_atTop 2] with Z hZ
        have hlog1 : (1 : ℝ) ≤ Nat.log 2 Z := by exact_mod_cast Nat.log_pos (by norm_num) hZ
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have hmax_le : max C₂ (10 * Nat.log 2 Z + 10) ≤ C₂ + (10 * Nat.log 2 Z + 10) :=
          max_le (le_add_right le_rfl) (le_add_left le_rfl)
        have hmax_r : ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) ≤ C₂ + 10 * (Nat.log 2 Z : ℝ) + 10 := by
          exact_mod_cast hmax_le
        nlinarith
      have h1o : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ)) :=
        (const_isLittleO_rpow (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto tendsto_natCast_atTop_atTop
      exact hc1.trans_isLittleO (hZ_log.add h1o)
    have hO_2pow : (fun Z : ℕ =>
        (2 : ℝ) ^ (((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20))) =O[atTop]
        (fun Z : ℕ => (Z : ℝ) ^ (1 / 2 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ ((C₃ : ℝ) + (C₂ : ℝ) / 20 + 1 / 2)) ?_
      filter_upwards [eventually_ge_atTop 1] with Z hZ
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hmax_le : max C₂ (10 * Nat.log 2 Z + 10) ≤ C₂ + (10 * Nat.log 2 Z + 10) :=
        max_le (le_add_right le_rfl) (le_add_left le_rfl)
      have hmax : ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) ≤ C₂ + 10 * (Nat.log 2 Z : ℝ) + 10 := by
        exact_mod_cast hmax_le
      have hexp : (C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20 ≤
          ((C₃ : ℝ) + (C₂ : ℝ) / 20 + 1 / 2) + (Nat.log 2 Z : ℝ) / 2 := by linarith
      have h2powZ : (2 : ℝ) ^ ((Nat.log 2 Z : ℝ) / 2) ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := by
        have hlog_le : (2 : ℝ) ^ (Nat.log 2 Z : ℝ) ≤ (Z : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        calc (2 : ℝ) ^ ((Nat.log 2 Z : ℝ) / 2) = ((2 : ℝ) ^ (Nat.log 2 Z : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; ring_nf
          _ ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hlog_le (by norm_num)
      calc (2 : ℝ) ^ ((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20)
          ≤ (2 : ℝ) ^ (((C₃ : ℝ) + (C₂ : ℝ) / 20 + 1 / 2) + (Nat.log 2 Z : ℝ) / 2) := by
            gcongr; norm_num
        _ = (2 : ℝ) ^ ((C₃ : ℝ) + (C₂ : ℝ) / 20 + 1 / 2) * (2 : ℝ) ^ ((Nat.log 2 Z : ℝ) / 2) :=
            Real.rpow_add (by norm_num) _ _
        _ ≤ (2 : ℝ) ^ ((C₃ : ℝ) + (C₂ : ℝ) / 20 + 1 / 2) * (Z : ℝ) ^ (1 / 2 : ℝ) := by
            gcongr
    have ho_prod : (fun Z : ℕ =>
        ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) + 1 : ℝ) *
          (2 : ℝ) ^ (((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20))) =o[atTop]
        (fun Z : ℕ => (Z : ℝ)) := by
      have hmul := ho_cmax.mul_isBigO hO_2pow
      have ho_34 : (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ) * (Z : ℝ) ^ (1 / 2 : ℝ)) =o[atTop]
          (fun Z : ℕ => (Z : ℝ)) := by
        have hO : (fun Z : ℕ => (Z : ℝ) ^ (1 / 4 : ℝ) * (Z : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
            (fun Z : ℕ => (Z : ℝ) ^ (3 / 4 : ℝ)) := by
          refine Asymptotics.IsBigO.of_bound 1 ?_
          filter_upwards [eventually_ge_atTop 1] with Z hZ
          have hZp : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
          rw [← Real.rpow_add hZp, one_mul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
          norm_num
        have ho : (fun Z : ℕ => (Z : ℝ) ^ (3 / 4 : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 : ℝ)) :=
          (rpow_lt_isLittleO (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
        simpa using hO.trans_isLittleO ho
      exact hmul.trans ho_34
    have ho_div : (fun Z : ℕ => (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ)) := by
      have hO : (fun Z : ℕ => (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ)) =O[atTop]
          (fun Z : ℕ => (Z : ℝ) ^ (3 / 4 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop 256] with Z hZ
        have hZp : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
        have hZ_pow : (4 : ℝ) ≤ (Z : ℝ) ^ (1 / 4 : ℝ) := by
          have h256 : (4 : ℝ) ^ (4 : ℝ) ≤ Z := by
            rw [Real.rpow_ofNat]; norm_num; exact_mod_cast hZ
          calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (Z : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h256 (by norm_num)
        have hge := hZ_sqrt4_ge Z
        have hden : (Z : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (Nat.sqrt (Nat.sqrt Z) : ℝ) := by linarith
        have hden_pos : 0 < (Nat.sqrt (Nat.sqrt Z) : ℝ) := by linarith
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        calc (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ)
            ≤ (Z : ℝ) / ((Z : ℝ) ^ (1 / 4 : ℝ) / 2) := by gcongr
          _ = 2 * ((Z : ℝ) ^ (1 : ℝ) / (Z : ℝ) ^ (1 / 4 : ℝ)) := by
              simp [Real.rpow_one]; ring
          _ = 2 * (Z : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_sub hZp, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      have ho : (fun Z : ℕ => (Z : ℝ) ^ (3 / 4 : ℝ)) =o[atTop] (fun Z : ℕ => (Z : ℝ) ^ (1 : ℝ)) :=
        (rpow_lt_isLittleO (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
      simpa using hO.trans_isLittleO ho
    have ho_c : (fun _ : ℕ => (M.totient : ℝ) + 1) =o[atTop] (fun Z : ℕ => (Z : ℝ)) :=
      ((const_isLittleO_rpow (c := (M.totient : ℝ) + 1) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_natCast_atTop_atTop).congr_right fun Z => Real.rpow_one (Z : ℝ)
    have ho_part1 := (ho_sqrt4.add ho_prod).const_mul_left (M.totient : ℝ)
    have ho_all := (ho_part1.add ho_div).add ho_c
    simpa [add_assoc] using ho_all
  filter_upwards [ho_big.bound (by positivity : 0 < α / 20), eventually_ge_atTop 1] with Z hZ _
  have hZnn : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have := le_trans (le_abs_self _) hZ
  simpa [Real.norm_of_nonneg hZnn] using this

private lemma bad1_card_le {P₀ M Z : ℕ} (hP₀_ge5 : 5 ≤ P₀) (hM_pos : 0 < M) (hZ16 : 16 ≤ Z) :
    let K := Nat.sqrt (Nat.sqrt Z)
    let α : ℝ := (M.totient : ℝ) / (M : ℝ)
    (((Finset.Icc 1 Z).filter fun a =>
        Nat.Coprime a M ∧ ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ p ^ 2 ∣ a).card : ℝ) ≤
      α * (Z : ℝ) * (1 / 5) + (M.totient : ℝ) * (K : ℝ) + (Z : ℝ) / (K : ℝ) := by
  intro K α
  have hK_pos : 0 < K := by
    have : 2 ≤ Nat.sqrt Z := Nat.le_sqrt.mpr (by omega)
    exact Nat.sqrt_pos.mpr (by omega)
  let Bad1 := (Finset.Icc 1 Z).filter fun a =>
    Nat.Coprime a M ∧ ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ p ^ 2 ∣ a
  let Bad1a := (Finset.Ioc P₀ K).biUnion fun p =>
    if p.Prime then (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a) else ∅
  let Bad1b := (Finset.Ioc K (Nat.sqrt Z)).biUnion fun p =>
    (Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)
  have hBad1_sub : Bad1 ⊆ Bad1a ∪ Bad1b := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_icc, ha_cop, p, hpP, hp_prime, hp2⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haZ⟩
    have hp_sq_le : p ^ 2 ≤ Z := (Nat.le_of_dvd ha1 hp2).trans haZ
    have hp_sqrt : p ≤ Nat.sqrt Z := Nat.le_sqrt.mpr (by nlinarith)
    by_cases hpK : p ≤ K
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hpP, hpK⟩, ?_⟩)
      rw [if_pos hp_prime]
      exact Finset.mem_filter.mpr ⟨ha_icc, ha_cop, hp2⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨not_le.mp hpK, hp_sqrt⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨ha_icc, hp2⟩
  have hBad1a_le : (Bad1a.card : ℝ) ≤ α * (Z : ℝ) * (1 / 5) + (M.totient : ℝ) * (K : ℝ) := by
    have hcard_u : (Bad1a.card : ℝ) ≤
        ∑ p ∈ Finset.Ioc P₀ K,
          (if p.Prime then ((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a)).card else 0 : ℝ) := by
      have hnat : Bad1a.card ≤ ∑ p ∈ Finset.Ioc P₀ K,
          (if p.Prime then ((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a)).card else 0) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
        split_ifs <;> simp
      exact_mod_cast hnat
    have hterm : ∀ p ∈ Finset.Ioc P₀ K,
        (if p.Prime then (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a)).card : ℝ) else 0) ≤
          α * (Z : ℝ) / (p : ℝ) ^ 2 + (M.totient : ℝ) := by
      intro p _
      split_ifs with hp_prime
      · have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
        have hle := card_coprime_multiples_le (Z := Z) hp2_pos hM_pos
        have hle_r : (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a)).card : ℝ) ≤
            (((Z / p ^ 2 / M : ℕ) : ℝ) + 1) * (M.totient : ℝ) := by exact_mod_cast hle
        have hdiv_r : ((Z / p ^ 2 / M : ℕ) : ℝ) ≤ (Z : ℝ) / (p : ℝ) ^ 2 / (M : ℝ) := by
          have := cast_div_div_le (Z := Z) hp2_pos hM_pos
          simpa [Nat.cast_pow] using this
        have hmt_nn : (0 : ℝ) ≤ M.totient := Nat.cast_nonneg _
        calc (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ p ^ 2 ∣ a)).card : ℝ)
            ≤ (((Z / p ^ 2 / M : ℕ) : ℝ) + 1) * (M.totient : ℝ) := hle_r
          _ ≤ ((Z : ℝ) / (p : ℝ) ^ 2 / (M : ℝ) + 1) * (M.totient : ℝ) := by gcongr
          _ = α * (Z : ℝ) / (p : ℝ) ^ 2 + (M.totient : ℝ) := by dsimp only [α]; ring
      · positivity
    have hsum_inv : ∑ p ∈ Finset.Ioc P₀ K, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 5 := by
      refine (sum_Ioc_inv_sq_le P₀ K (by omega)).trans ?_
      have hP5 : (5 : ℝ) ≤ P₀ := by exact_mod_cast hP₀_ge5
      exact one_div_le_one_div_of_le (by norm_num) hP5
    have hcard_ioc : (Finset.Ioc P₀ K).card ≤ K := by rw [Nat.card_Ioc]; omega
    calc (Bad1a.card : ℝ)
        ≤ ∑ p ∈ Finset.Ioc P₀ K, (α * (Z : ℝ) / (p : ℝ) ^ 2 + (M.totient : ℝ)) := by
          refine hcard_u.trans (Finset.sum_le_sum fun p hp => ?_)
          simpa using hterm p hp
      _ = α * (Z : ℝ) * (∑ p ∈ Finset.Ioc P₀ K, (1 : ℝ) / (p : ℝ) ^ 2) +
            (M.totient : ℝ) * ((Finset.Ioc P₀ K).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun p _ => by ring
          · ring
      _ ≤ α * (Z : ℝ) * (1 / 5) + (M.totient : ℝ) * (K : ℝ) := by
          have hcard_r : ((Finset.Ioc P₀ K).card : ℝ) ≤ K := by exact_mod_cast hcard_ioc
          gcongr
  have hBad1b_le : (Bad1b.card : ℝ) ≤ (Z : ℝ) / (K : ℝ) := by
    have hnat : Bad1b.card ≤ ∑ p ∈ Finset.Ioc K (Nat.sqrt Z),
        ((Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)).card := Finset.card_biUnion_le
    have hterm : ∀ p ∈ Finset.Ioc K (Nat.sqrt Z),
        (((Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)).card : ℝ) ≤ (Z : ℝ) / (p : ℝ) ^ 2 := by
      intro p hp
      have hp_pos : 0 < p := by rcases Finset.mem_Ioc.mp hp with ⟨hK, _⟩; omega
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
      have hsub : (Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a) ⊆
          (Finset.Icc 1 (Z / p ^ 2)).image (p ^ 2 * ·) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_icc, b, rfl⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haZ⟩
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases b with _ | b
          · simp at ha1
          · omega
        · exact Nat.le_div_iff_mul_le hp2_pos |>.mpr (by linarith)
      have hcard_p : ((Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)).card ≤ Z / p ^ 2 := by
        calc ((Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)).card
            ≤ ((Finset.Icc 1 (Z / p ^ 2)).image (p ^ 2 * ·)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (Z / p ^ 2)).card := Finset.card_image_le
          _ = Z / p ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hcast : (((Finset.Icc 1 Z).filter (fun a => p ^ 2 ∣ a)).card : ℝ) ≤ (Z / p ^ 2 : ℕ) := by
        exact_mod_cast hcard_p
      refine hcast.trans ?_
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self Z (p ^ 2)
    have hcard_r : (Bad1b.card : ℝ) ≤ ∑ p ∈ Finset.Ioc K (Nat.sqrt Z), (Z : ℝ) / (p : ℝ) ^ 2 :=
      (by exact_mod_cast hnat : (Bad1b.card : ℝ) ≤ _).trans (Finset.sum_le_sum hterm)
    calc (Bad1b.card : ℝ)
        ≤ (Z : ℝ) * ∑ p ∈ Finset.Ioc K (Nat.sqrt Z), (1 : ℝ) / (p : ℝ) ^ 2 := by
          refine hcard_r.trans_eq ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (Z : ℝ) * (1 / (K : ℝ)) := by
          gcongr; exact sum_Ioc_inv_sq_le K (Nat.sqrt Z) hK_pos
      _ = (Z : ℝ) / (K : ℝ) := by ring
  have hcard_1 : (Bad1.card : ℝ) ≤ (Bad1a.card : ℝ) + (Bad1b.card : ℝ) := by
    have : Bad1.card ≤ Bad1a.card + Bad1b.card :=
      (Finset.card_le_card hBad1_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  linarith

private lemma bad2_card_le {P₀ M C₂ C₃ Z : ℕ} (hM_pos : 0 < M)
    (hC₂ : ∀ b : ℕ, C₂ ≤ b → (2 : ℝ) ^ ((b : ℝ) / 5) ≤ (sfFac b : ℝ))
    (hC₃ : ∀ b : ℕ, C₃ ≤ b → (Nat.primeCounting b : ℝ) ≤ (b : ℝ) / 20)
    (htail : ∀ B : ℕ, ∑ c ∈ Finset.Ioc P₀ B, tailTerm c ≤ 1 / 4) :
    let C_max := max C₂ (10 * Nat.log 2 Z + 10)
    let α : ℝ := (M.totient : ℝ) / (M : ℝ)
    (((Finset.Icc 1 Z).filter fun a =>
        Nat.Coprime a M ∧ ∃ c : ℕ, P₀ < c ∧ ∃ d ∈ (sfFac c).divisors, sfFac c < d ^ 2 ∧ d ∣ a).card : ℝ) ≤
      α * (Z : ℝ) * (1 / 4) +
        (M.totient : ℝ) * ((C_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) := by
  intro C_max α
  let Dset : ℕ → Finset ℕ := fun c =>
    (sfFac c).divisors.filter fun d => sfFac c < d ^ 2 ∧ Nat.Coprime d M
  let Bad2 := (Finset.Icc 1 Z).filter fun a =>
    Nat.Coprime a M ∧ ∃ c : ℕ, P₀ < c ∧ ∃ d ∈ (sfFac c).divisors, sfFac c < d ^ 2 ∧ d ∣ a
  let Bad2' := (Finset.Ioc P₀ C_max).biUnion fun c =>
    (Dset c).biUnion fun d =>
      (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)
  have hBad2_sub : Bad2 ⊆ Bad2' := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_icc, ha_cop, c, hcP, d, hd_div, hd_sq, hda⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haZ⟩
    have hd_le_Z : d ≤ Z := (Nat.le_of_dvd ha1 hda).trans haZ
    have hc_le_Cmax : c ≤ C_max := by
      by_contra hc_gt
      have hcC2 : C₂ ≤ c := le_trans (le_max_left _ _) (le_of_not_ge hc_gt)
      have hsf_ge : (2 : ℝ) ^ ((c : ℝ) / 5) ≤ (sfFac c : ℝ) := hC₂ c hcC2
      have hsf_lt : (sfFac c : ℝ) < (Z : ℝ) ^ (2 : ℝ) := by
        have hd2 : d ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hd_le_Z 2
        have : sfFac c < Z ^ 2 := hd2.trans_lt' hd_sq
        rw [Real.rpow_two]; exact_mod_cast this
      have hZ_lt : (Z : ℝ) < (2 : ℝ) ^ ((Nat.log 2 Z + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) Z
      have hc_lt : (2 : ℝ) ^ ((c : ℝ) / 5) < (2 : ℝ) ^ (2 * ((Nat.log 2 Z + 1 : ℕ) : ℝ)) := by
        calc (2 : ℝ) ^ ((c : ℝ) / 5) ≤ (sfFac c : ℝ) := hsf_ge
          _ < (Z : ℝ) ^ (2 : ℝ) := hsf_lt
          _ < ((2 : ℝ) ^ ((Nat.log 2 Z + 1 : ℕ) : ℝ)) ^ (2 : ℝ) :=
              Real.rpow_lt_rpow (Nat.cast_nonneg _) hZ_lt (by norm_num)
          _ = (2 : ℝ) ^ (2 * ((Nat.log 2 Z + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hexp_lt : (c : ℝ) / 5 < 2 * ((Nat.log 2 Z + 1 : ℕ) : ℝ) :=
        (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hc_lt
      push_cast at hexp_lt
      have hc_lt_nat : c < 10 * Nat.log 2 Z + 10 := by
        have : (c : ℝ) < (10 * Nat.log 2 Z + 10 : ℕ) := by push_cast; linarith
        exact_mod_cast this
      exact hc_gt (le_trans hc_lt_nat.le (le_max_right _ _))
    have hcop_d : Nat.Coprime d M := ha_cop.coprime_dvd_left hda
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_Ioc.mpr ⟨hcP, hc_le_Cmax⟩,
      Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_div, hd_sq, hcop_d⟩,
        Finset.mem_filter.mpr ⟨ha_icc, ha_cop, hda⟩⟩⟩
  have hcard_u : (Bad2'.card : ℝ) ≤
      ∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c,
        (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card : ℝ) := by
    have hnat1 : Bad2'.card ≤ ∑ c ∈ Finset.Ioc P₀ C_max,
        ((Dset c).biUnion fun d => (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card :=
      Finset.card_biUnion_le
    have hnat2 : ∀ c ∈ Finset.Ioc P₀ C_max,
        ((Dset c).biUnion fun d => (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card ≤
          ∑ d ∈ Dset c, ((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card :=
      fun _ _ => Finset.card_biUnion_le
    exact_mod_cast hnat1.trans (Finset.sum_le_sum hnat2)
  have hsum_term : ∀ c ∈ Finset.Ioc P₀ C_max, ∀ d ∈ Dset c,
      (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card : ℝ) ≤
        α * (Z : ℝ) / (d : ℝ) + (M.totient : ℝ) := by
    intro c _ d hd
    have hd_div : d ∈ (sfFac c).divisors := (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hle := card_coprime_multiples_le (Z := Z) hd_pos hM_pos
    have hle_r : (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card : ℝ) ≤
        (((Z / d / M : ℕ) : ℝ) + 1) * (M.totient : ℝ) := by exact_mod_cast hle
    have hdiv_r : ((Z / d / M : ℕ) : ℝ) ≤ (Z : ℝ) / (d : ℝ) / (M : ℝ) :=
      cast_div_div_le hd_pos hM_pos
    calc (((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M ∧ d ∣ a)).card : ℝ)
        ≤ (((Z / d / M : ℕ) : ℝ) + 1) * (M.totient : ℝ) := hle_r
      _ ≤ ((Z : ℝ) / (d : ℝ) / (M : ℝ) + 1) * (M.totient : ℝ) := by
          have : (0 : ℝ) ≤ M.totient := Nat.cast_nonneg _
          gcongr
      _ = α * (Z : ℝ) / (d : ℝ) + (M.totient : ℝ) := by dsimp only [α]; ring
  have hsum_inv_c : ∀ c ∈ Finset.Ioc P₀ C_max,
      ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ) ≤ tailTerm c := by
    intro c _
    have hsub_term : ∀ d ∈ Dset c, (1 : ℝ) / (d : ℝ) ≤ 1 / Real.sqrt (sfFac c : ℝ) := by
      intro d hd
      have hlt : sfFac c < d ^ 2 := (Finset.mem_filter.mp hd).2.1
      have hlt_r : (sfFac c : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hlt
      have hsqrt_lt : Real.sqrt (sfFac c : ℝ) < (d : ℝ) :=
        Real.sqrt_lt' (Nat.cast_pos.mpr (by
          have := sfFac_pos c; nlinarith [Nat.zero_le d])) |>.mpr (by simpa [sq] using hlt_r)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (sfFac_pos c))) hsqrt_lt.le
    calc ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Dset c, 1 / Real.sqrt (sfFac c : ℝ) := Finset.sum_le_sum hsub_term
      _ = ((Dset c).card : ℝ) / Real.sqrt (sfFac c : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((sfFac c).divisors.card : ℝ) / Real.sqrt (sfFac c : ℝ) := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (2 : ℝ) ^ (Nat.primeCounting c : ℝ) / Real.sqrt (sfFac c : ℝ) := by
          gcongr
          have hle_n : (sfFac c).divisors.card ≤ 2 ^ Nat.primeCounting c := card_divisors_sfFac_le c
          have hle_r : ((sfFac c).divisors.card : ℝ) ≤ (2 ^ Nat.primeCounting c : ℕ) := by
            exact_mod_cast hle_n
          simpa [Real.rpow_natCast] using hle_r
  have hsum_count_c : ∀ c ∈ Finset.Ioc P₀ C_max,
      ((Dset c).card : ℝ) ≤ (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) := by
    intro c hc
    have hc_le : c ≤ C_max := (Finset.mem_Ioc.mp hc).2
    have hcard_le : (Dset c).card ≤ 2 ^ Nat.primeCounting c :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_divisors_sfFac_le c)
    have hcard_r : ((Dset c).card : ℝ) ≤ (2 : ℝ) ^ (Nat.primeCounting c : ℝ) := by
      have : ((Dset c).card : ℝ) ≤ (2 ^ Nat.primeCounting c : ℕ) := by exact_mod_cast hcard_le
      simpa [Real.rpow_natCast] using this
    have hpi_le : (Nat.primeCounting c : ℝ) ≤ (C₃ : ℝ) + (C_max : ℝ) / 20 := by
      by_cases hc3 : C₃ ≤ c
      · have h1 := hC₃ c hc3
        have h2 : (c : ℝ) ≤ C_max := by exact_mod_cast hc_le
        linarith [Nat.cast_nonneg (α := ℝ) C₃]
      · have hmono : Nat.primeCounting c ≤ Nat.primeCounting C₃ :=
          Nat.monotone_primeCounting (by omega)
        have hle_C3 : Nat.primeCounting C₃ ≤ C₃ := by
          rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
          have hsub : (Finset.range (C₃ + 1)).filter Nat.Prime ⊆ Finset.Icc 1 C₃ := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_r, hp_p⟩
            exact Finset.mem_Icc.mpr ⟨hp_p.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_r)⟩
          calc ((Finset.range (C₃ + 1)).filter Nat.Prime).card ≤ (Finset.Icc 1 C₃).card :=
                Finset.card_le_card hsub
            _ = C₃ := by rw [Nat.card_Icc]; omega
        have h1 : (Nat.primeCounting c : ℝ) ≤ C₃ := by exact_mod_cast hmono.trans hle_C3
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) C_max) (by norm_num : (0 : ℝ) ≤ 20)]
    exact hcard_r.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpi_le)
  have hBad2_le_Pairs : (Bad2.card : ℝ) ≤ (Bad2'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hBad2_sub
  have hS1 : ∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (α * (Z : ℝ) / (d : ℝ) + (M.totient : ℝ)) =
      α * (Z : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ)) +
        (M.totient : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ((Dset c).card : ℝ)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    · refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hS_inv : α * (Z : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ)) ≤
      α * (Z : ℝ) * (1 / 4) := by
    have h1 : ∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ) ≤
        ∑ c ∈ Finset.Ioc P₀ C_max, tailTerm c := Finset.sum_le_sum hsum_inv_c
    have h2 : ∑ c ∈ Finset.Ioc P₀ C_max, tailTerm c ≤ 1 / 4 := htail C_max
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hα_nn (Nat.cast_nonneg Z))
  have hS_cnt : (M.totient : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ((Dset c).card : ℝ)) ≤
      (M.totient : ℝ) * ((C_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) := by
    have h1 : ∑ c ∈ Finset.Ioc P₀ C_max, ((Dset c).card : ℝ) ≤
        ∑ _c ∈ Finset.Ioc P₀ C_max, (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) :=
      Finset.sum_le_sum hsum_count_c
    have h2 : ∑ _c ∈ Finset.Ioc P₀ C_max, (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) ≤
        ((C_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_c : ((Finset.Ioc P₀ C_max).card : ℝ) ≤ (C_max + 1 : ℕ) := by
        exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Finset.Ioc P₀ C_max).card ≤ C_max + 1)
      exact mul_le_mul_of_nonneg_right hcard_c (by positivity)
    calc (M.totient : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ((Dset c).card : ℝ))
        ≤ (M.totient : ℝ) * (((C_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = _ := by ring
  calc (Bad2.card : ℝ)
      ≤ ∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (α * (Z : ℝ) / (d : ℝ) + (M.totient : ℝ)) :=
        hBad2_le_Pairs.trans (hcard_u.trans (Finset.sum_le_sum fun c hc =>
          Finset.sum_le_sum fun d hd => hsum_term c hc d hd))
    _ = α * (Z : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ∑ d ∈ Dset c, (1 : ℝ) / (d : ℝ)) +
          (M.totient : ℝ) * (∑ c ∈ Finset.Ioc P₀ C_max, ((Dset c).card : ℝ)) := hS1
    _ ≤ α * (Z : ℝ) * (1 / 4) +
          (M.totient : ℝ) * ((C_max + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C₃ : ℝ) + (C_max : ℝ) / 20) :=
        add_le_add hS_inv hS_cnt

private theorem h1_proof : H1 := by
  have htend_sum : Tendsto (fun N => ∑ c ∈ Finset.range N, tailTerm c) atTop
      (𝓝 (∑' c, tailTerm c)) := summable_tailTerm.hasSum.tendsto_sum_nat
  rcases (Metric.tendsto_atTop.mp htend_sum) (1 / 8) (by norm_num) with ⟨N₁, hN₁⟩
  have hN₁' : ∀ N : ℕ, N₁ ≤ N → |∑ c ∈ Finset.range N, tailTerm c - ∑' c, tailTerm c| < 1 / 8 := by
    intro N hN
    simpa [Real.dist_eq] using hN₁ N hN
  let P₀ : ℕ := max N₁ 5
  have hP₀_ge5 : 5 ≤ P₀ := le_max_right N₁ 5
  have hP₀_geN : N₁ ≤ P₀ + 1 := (le_max_left N₁ 5).trans (Nat.le_succ P₀)
  have htail_le : ∀ B : ℕ, ∑ c ∈ Finset.Ioc P₀ B, tailTerm c ≤ 1 / 4 := by
    intro B
    by_cases hPB : P₀ < B
    · have h1 := hN₁' (P₀ + 1) hP₀_geN
      have h2 := hN₁' (B + 1) (by omega)
      have hdiff : ∑ c ∈ Finset.Ioc P₀ B, tailTerm c =
          (∑ c ∈ Finset.range (B + 1), tailTerm c) -
            (∑ c ∈ Finset.range (P₀ + 1), tailTerm c) := by
        have hIoc : Finset.range (B + 1) = Finset.range (P₀ + 1) ∪ Finset.Ioc P₀ B := by
          ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
        rw [hIoc, Finset.sum_union (Finset.disjoint_left.mpr fun c hc1 hc2 => by
          rw [Finset.mem_range] at hc1; rw [Finset.mem_Ioc] at hc2; omega)]
        ring
      rw [hdiff]
      rcases abs_lt.mp h1 with ⟨_, h1u⟩
      rcases abs_lt.mp h2 with ⟨h2l, _⟩
      linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      norm_num
  let M := primorial P₀
  have hM_pos : 0 < M := primorial_pos P₀
  have hphi_pos : 0 < M.totient := Nat.totient_pos.mpr hM_pos
  let α : ℝ := (M.totient : ℝ) / (M : ℝ)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hphi_pos) (Nat.cast_pos.mpr hM_pos)
  refine ⟨α / 2, by linarith, ?_⟩
  have hsf_asymp := sfFac_eventually_ge
  rw [Filter.eventually_atTop] at hsf_asymp
  rcases hsf_asymp with ⟨C₂, hC₂⟩
  have hpi_asymp := primeCounting_eventually_le
  rw [Filter.eventually_atTop] at hpi_asymp
  rcases hpi_asymp with ⟨C₃, hC₃⟩
  filter_upwards [err_eventually_le M C₂ C₃ hα_pos, eventually_ge_atTop 16] with Z hZ_err hZ16
  let Target := (Finset.Icc 2 Z).filter fun a =>
    ∀ c t : ℕ, 1 ≤ t → t < a → ¬ IsSquare (a * t * c.factorial)
  let Base := (Finset.Icc 2 Z).filter fun a => Nat.Coprime a M
  let Bad1 := (Finset.Icc 1 Z).filter fun a =>
    Nat.Coprime a M ∧ ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ p ^ 2 ∣ a
  let Bad2 := (Finset.Icc 1 Z).filter fun a =>
    Nat.Coprime a M ∧ ∃ c : ℕ, P₀ < c ∧ ∃ d ∈ (sfFac c).divisors, sfFac c < d ^ 2 ∧ d ∣ a
  let Good := (Base \ Bad1) \ Bad2
  have hGood_sub : Good ⊆ Target := by
    intro a ha
    have ha_sdiff := Finset.mem_sdiff.mp ha
    have ha_sdiff1 := Finset.mem_sdiff.mp ha_sdiff.1
    rcases Finset.mem_filter.mp ha_sdiff1.1 with ⟨ha_icc, ha_cop⟩
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha_icc).1
    have haZ : a ≤ Z := (Finset.mem_Icc.mp ha_icc).2
    have hnot_bad1 : ¬ (∃ p : ℕ, P₀ < p ∧ p.Prime ∧ p ^ 2 ∣ a) := fun hex =>
      ha_sdiff1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, haZ⟩, ha_cop, hex⟩)
    have hnot_bad2 : ¬ (∃ c : ℕ, P₀ < c ∧ ∃ d ∈ (sfFac c).divisors, sfFac c < d ^ 2 ∧ d ∣ a) := fun hex =>
      ha_sdiff.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, haZ⟩, ha_cop, hex⟩)
    have ha_sf : Squarefree a := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hp2 : p ^ 2 ∣ a := by simpa [sq] using hdvd
      by_cases hpP : p ≤ P₀
      · have hpM : p ∣ M := hp.dvd_primorial_iff.mpr hpP
        have hp_a : p ∣ a := (dvd_pow_self p (by omega)).trans hp2
        exact (hp.not_dvd_one (by rw [← ha_cop]; exact Nat.dvd_gcd hp_a hpM)).elim
      · exact hnot_bad1 ⟨p, by omega, hp, hp2⟩
    refine Finset.mem_filter.mpr ⟨ha_icc, fun c t ht1 ht_lt hsq => ?_⟩
    set d := Nat.gcd a (sfFac c)
    have hlt_sq : sfFac c < d ^ 2 := sfFac_lt_gcd_sq ha2 ha_sf ht1 ht_lt hsq
    have hd_pos : 1 < d := by have := sfFac_pos c; nlinarith
    by_cases hcP : c ≤ P₀
    · have hcop_c : Nat.Coprime a (sfFac c) := coprime_sfFac_of_le hcP ha_cop
      change d = 1 at hcop_c
      omega
    · refine hnot_bad2 ⟨c, by omega, d, ?_, hlt_sq, Nat.gcd_dvd_left _ _⟩
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, sfFac_ne_zero c⟩
  have hBase_ge : α * (Z : ℝ) - (M.totient : ℝ) - 1 ≤ (Base.card : ℝ) := by
    have hsub_base : (Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M) ⊆ insert 1 Base := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_icc, ha_cop⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haZ⟩
      rcases eq_or_lt_of_le ha1 with rfl | h2
      · exact Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, haZ⟩, ha_cop⟩)
    have hcard_1 : ((Finset.Icc 1 Z).filter (fun a => Nat.Coprime a M)).card ≤ Base.card + 1 :=
      (Finset.card_le_card hsub_base).trans (Finset.card_insert_le _ _)
    have hdiv_ge := card_Icc_coprime_ge Z M hM_pos
    have h1 : ((Z / M : ℕ) : ℝ) * (M.totient : ℝ) ≤ (Base.card : ℝ) + 1 := by
      have hnat : Z / M * M.totient ≤ Base.card + 1 := hdiv_ge.trans hcard_1
      have hcast : ((Z / M * M.totient : ℕ) : ℝ) ≤ ((Base.card + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have h_div_bound : (Z : ℝ) / (M : ℝ) - 1 ≤ (Z / M : ℕ) := by
      have hrem : Z < (Z / M + 1) * M := by
        have := Nat.lt_div_mul_add hM_pos (a := Z); nlinarith
      have hrem_r : (Z : ℝ) < ((Z / M : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by
        have : ((Z : ℕ) : ℝ) < (((Z / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast hrem
        push_cast at this; linarith
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      linarith
    have hMtot_nn : (0 : ℝ) ≤ M.totient := Nat.cast_nonneg _
    calc α * (Z : ℝ) - (M.totient : ℝ) - 1
        = ((Z : ℝ) / (M : ℝ) - 1) * (M.totient : ℝ) - 1 := by dsimp only [α]; ring
      _ ≤ ((Z / M : ℕ) : ℝ) * (M.totient : ℝ) - 1 := by gcongr
      _ ≤ (Base.card : ℝ) := by linarith
  have hBad1_le : (Bad1.card : ℝ) ≤
      α * (Z : ℝ) * (1 / 5) + (M.totient : ℝ) * (Nat.sqrt (Nat.sqrt Z) : ℝ) +
        (Z : ℝ) / (Nat.sqrt (Nat.sqrt Z) : ℝ) :=
    bad1_card_le hP₀_ge5 hM_pos hZ16
  have hBad2_le : (Bad2.card : ℝ) ≤
      α * (Z : ℝ) * (1 / 4) +
        (M.totient : ℝ) * ((max C₂ (10 * Nat.log 2 Z + 10) + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((C₃ : ℝ) + ((max C₂ (10 * Nat.log 2 Z + 10) : ℕ) : ℝ) / 20) :=
    bad2_card_le (P₀ := P₀) hM_pos hC₂ hC₃ htail_le (Z := Z)
  have hGood_ge_base : Base.card ≤ Good.card + Bad1.card + Bad2.card := by
    have h1 : Base.card ≤ (Base \ Bad1).card + Bad1.card := Finset.card_le_card_sdiff_add_card
    have h2 : (Base \ Bad1).card ≤ Good.card + Bad2.card := Finset.card_le_card_sdiff_add_card
    omega
  have hTarget_ge : (Good.card : ℝ) ≤ (Target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hGood_sub
  have hGood_r : (Base.card : ℝ) - (Bad1.card : ℝ) - (Bad2.card : ℝ) ≤ (Good.card : ℝ) := by
    have : (Base.card : ℝ) ≤ (Good.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast hGood_ge_base
    linarith
  push_cast at hZ_err hBad2_le
  change (α / 2) * (Z : ℝ) ≤ (Target.card : ℝ)
  linarith

end OMA.R_erdos_374_R1

theorem OMA.solution : OMA.R_erdos_374_R1.H1 :=
  OMA.R_erdos_374_R1.h1_proof
