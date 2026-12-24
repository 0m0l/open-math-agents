import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2

-- Binary modular exponentiation
private def powMod (m b : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e + 1 =>
    let n := e + 1
    have : n / 2 < n := Nat.div_lt_self (Nat.succ_pos e) (by decide)
    let h := powMod m b (n / 2)
    if n % 2 = 0 then h * h % m else h * h % m * b % m
termination_by e => e

private theorem powMod_eq (m b : ℕ) : ∀ e : ℕ, powMod m b e = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [powMod]
    | succ e =>
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [powMod]
      simp only [ih ((e + 1) / 2) hlt]
      split_ifs with hev
      · have h2 : 2 * ((e + 1) / 2) = e + 1 := by omega
        rw [← Nat.mul_mod, ← pow_add, ← two_mul, h2]
      · have h2 : 2 * ((e + 1) / 2) + 1 = e + 1 := by omega
        rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← two_mul, ← pow_succ, h2]

private theorem powMod_eq_one_of_zmod {p a e : ℕ} (hp : 1 < p)
    (h : (a : ZMod p) ^ e = 1) : powMod p a e = 1 := by
  rw [powMod_eq]
  have h1 : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp h1
  simpa [Nat.mod_eq_of_lt hp] using h2

private theorem not_prime_of_fermat3 {p : ℕ} (hp3 : 3 < p)
    (h : powMod p 3 (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by decide) h0'
    omega
  exact h (powMod_eq_one_of_zmod hp.one_lt (ZMod.pow_card_sub_one_eq_one h3))

-- Check all odd primes 128 <= t < 700 except 521 and 607 fail base-3 Fermat test
private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false else
    (List.range n).all fun d => d < 2 || n % d != 0

private theorem isPrimeSmall_of_prime {n : ℕ} (hn : n.Prime) : isPrimeSmall n = true := by
  unfold isPrimeSmall
  rw [if_neg (by have := hn.two_le; omega), List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases hd2 : d < 2
  · exact Or.inl hd2
  · refine Or.inr fun hdiv => ?_
    have hlt : d < n := List.mem_range.mp hd
    rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdiv) with rfl | rfl <;> omega

private def checkMersenneRange : Bool :=
  (List.range 700).all fun t =>
    if t < 128 || t == 521 || t == 607 || !isPrimeSmall t then true
    else powMod (2 ^ t - 1) 3 (2 ^ t - 2) != 1

private theorem checkMersenneRange_true : checkMersenneRange = true := by
  decide +kernel

private theorem t_eq_521_or_607 {t : ℕ} (h1 : 128 ≤ t) (h2 : t < 700)
    (htp : t.Prime) (hmp : (2 ^ t - 1).Prime) : t = 521 ∨ t = 607 := by
  by_contra hne
  push Not at hne
  have hc := List.all_eq_true.mp checkMersenneRange_true t (List.mem_range.mpr h2)
  have hps := isPrimeSmall_of_prime htp
  have hcond : (t < 128 || t == 521 || t == 607 || !isPrimeSmall t) = false := by
    simp [Nat.not_lt.mpr h1, hne.1, hne.2, hps]
  rw [if_neg (by rw [hcond]; decide)] at hc
  simp only [bne_iff_ne, ne_eq] at hc
  have h2t : 4 < 2 ^ t := by
    calc (4 : ℕ) < 2 ^ 3 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : 2 ^ t - 1 - 1 = 2 ^ t - 2 := by omega
  exact not_prime_of_fermat3 (by omega) (by rwa [hsub]) hmp

-- Pocklington primality certificate
private theorem list_pow_dvd_of_pairwise {m : ℕ} : ∀ (qs : List (ℕ × ℕ)),
    qs.Pairwise (fun x y => x.1 ≠ y.1) →
    (∀ x ∈ qs, x.1.Prime) →
    (∀ x ∈ qs, x.1 ^ x.2 ∣ m) →
    (qs.map fun x => x.1 ^ x.2).prod ∣ m
  | [], _, _, _ => one_dvd m
  | x :: xs, hpw, hpr, hdvd => by
    simp only [List.map_cons, List.prod_cons]
    rw [List.pairwise_cons] at hpw
    have hcop : Nat.Coprime (x.1 ^ x.2) (xs.map fun y => y.1 ^ y.2).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_
      rw [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ((Nat.coprime_primes (hpr x (by simp)) (hpr z (by simp [hz]))).mpr (hpw.1 z hz)).pow x.2 z.2
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd x (by simp))
      (list_pow_dvd_of_pairwise xs hpw.2 (fun z hz => hpr z (by simp [hz])) (fun z hz => hdvd z (by simp [hz])))

private theorem pocklington_cert (p F R a : ℕ) (qs : List (ℕ × ℕ))
    (hp : 1 < p) (hFR : F * R + 1 = p) (hF2 : p < F * F)
    (hF_eq : F = (qs.map fun x => x.1 ^ x.2).prod)
    (hpw : qs.Pairwise (fun x y => x.1 ≠ y.1))
    (hqs_prime : ∀ x ∈ qs, x.1.Prime)
    (ha : powMod p a (p - 1) = 1)
    (hgcd : ∀ x ∈ qs, Nat.gcd (powMod p a ((p - 1) / x.1) - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have : Fact r.Prime := ⟨hr_prime⟩
  have ha_pow : a ^ (p - 1) % p = 1 := by rwa [← powMod_eq]
  have ha_r : (a : ZMod r) ^ (p - 1) = 1 := by
    have hmod : a ^ (p - 1) % r = 1 % r := by
      rw [← Nat.mod_mod_of_dvd (a ^ (p - 1)) hr_dvd, ha_pow]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 r).mpr hmod
    simpa using hcast
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    have : (0 : ZMod r) ^ (p - 1) = 1 := by rwa [h0] at ha_r
    rw [zero_pow (by omega)] at this
    exact zero_ne_one this
  set d := orderOf (a : ZMod r)
  have hd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_r
  have hd_r1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hF_dvd_r1 : F ∣ r - 1 := by
    rw [hF_eq]
    refine list_pow_dvd_of_pairwise qs hpw hqs_prime fun x hx => ?_
    have hxq : x.1.Prime := hqs_prime x hx
    have hx_dvd_F : x.1 ^ x.2 ∣ F := by
      rw [hF_eq]
      exact List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hx_dvd_p1 : x.1 ^ x.2 ∣ p - 1 := dvd_trans hx_dvd_F ⟨R, by omega⟩
    have ha_div_ne : (a : ZMod r) ^ ((p - 1) / x.1) ≠ 1 := by
      intro h1
      have hmod : a ^ ((p - 1) / x.1) % r = 1 := by
        have h1' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using h1
        have h2 := (ZMod.natCast_eq_natCast_iff' _ 1 r).mp h1'
        simpa [Nat.mod_eq_of_lt hr_prime.one_lt] using h2
      have hpos : 1 ≤ powMod p a ((p - 1) / x.1) := by
        rw [powMod_eq]
        by_contra h0
        have h0' : a ^ ((p - 1) / x.1) % p = 0 := by omega
        have : a ^ ((p - 1) / x.1) % r = 0 := by
          rw [← Nat.mod_mod_of_dvd _ hr_dvd, h0', Nat.zero_mod]
        omega
      have hrd1 : r ∣ powMod p a ((p - 1) / x.1) - 1 := by
        rw [powMod_eq]
        have hmr : (a ^ ((p - 1) / x.1) % p) % r = 1 := by
          rw [Nat.mod_mod_of_dvd _ hr_dvd]; exact hmod
        have hdm := Nat.div_add_mod (a ^ ((p - 1) / x.1) % p) r
        rw [hmr] at hdm
        exact ⟨a ^ ((p - 1) / x.1) % p / r, by omega⟩
      have hrdg : r ∣ Nat.gcd (powMod p a ((p - 1) / x.1) - 1) p := Nat.dvd_gcd hrd1 hr_dvd
      rw [hgcd x hx] at hrdg
      have := Nat.le_of_dvd (by decide) hrdg
      have := hr_prime.two_le; omega
    have hndvd : ¬ d ∣ (p - 1) / x.1 := fun h => ha_div_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    obtain ⟨k, hk⟩ := hd_p1
    have hnk : ¬ x.1 ∣ k := by
      intro ⟨m, hm⟩
      apply hndvd
      refine ⟨m, ?_⟩
      have h1 : p - 1 = (d * m) * x.1 := by rw [hk, hm]; ring
      rw [h1, Nat.mul_div_cancel _ hxq.pos]
    have hcop : Nat.Coprime (x.1 ^ x.2) k := (hxq.coprime_iff_not_dvd.mpr hnk).pow_left x.2
    have hxd : x.1 ^ x.2 ∣ d := hcop.dvd_of_dvd_mul_right (by rwa [← hk])
    exact dvd_trans hxd hd_r1
  have hFr : F ≤ r - 1 := Nat.le_of_dvd (by have := hr_prime.two_le; omega) hF_dvd_r1
  have hFr' : F < r := by have := hr_prime.two_le; omega
  nlinarith

-- Modular filter_false (computes everything mod 65536)
private def polyMod16 (p e : ℕ) : ℕ :=
  let pm := p % 65536
  let pm2 := pm * pm % 65536
  let b := (pm2 + 65535) % 65536
  let s := (List.range 5).foldl (fun acc j =>
    (acc + (e.descFactorial (j + 1) / (j + 1).factorial % 65536) * (b ^ j % 65536)) % 65536) 0
  (1 + (pm + pm2) * s) % 65536

private theorem poly_mod_eq_polyMod16 (p e : ℕ) (hp : 1 ≤ p) :
    (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5, e.choose (j + 1) * (p ^ 2 - 1) ^ j) % 65536 =
      polyMod16 p e := by
  have hmod_lt : polyMod16 p e < 65536 := Nat.mod_lt _ (by decide)
  rw [← Nat.mod_eq_of_lt hmod_lt, ← ZMod.natCast_eq_natCast_iff']
  unfold polyMod16
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hb : ((p ^ 2 - 1 : ℕ) : ZMod 65536) = ((p : ZMod 65536) ^ 2 - 1) := by
    rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.range_succ, List.range_zero, List.foldl_append, List.foldl_nil, List.foldl_cons,
    Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
    ZMod.natCast_mod, hb]
  have h65535 : ((65535 : ℕ) : ZMod 65536) = -1 := by decide
  rw [h65535]
  ring

private theorem filter_false_nodup (t : ℕ) (ht : 8 ≤ t) (l : List ℕ)
    (hnd : l.Nodup) (hprod : l.prod = 2 ^ (2 * t) - 1) (hp : ∀ p ∈ l, p.Prime)
    (hc : (l.foldl (fun acc p => acc * polyMod16 p t % 65536) 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hmin : 2 ^ min 16 (2 * t + 1) = 65536 := by
    rw [min_eq_left (by omega)]; decide
  rw [hmin]
  have hperm := Nat.primeFactorsList_unique hprod hp
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm]
  have hstep : ∀ (xs : List ℕ) (acc : ℕ), xs.Nodup → (∀ p ∈ xs, p.Prime) →
      (acc * ∏ p ∈ xs.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        t.choose (j + 1) * (p ^ 2 - 1) ^ j)) % 65536 =
      xs.foldl (fun a p => a * polyMod16 p t % 65536) (acc % 65536) := by
    intro xs
    induction xs with
    | nil => intro acc _ _; simp
    | cons x xs ih =>
      intro acc hnd' hp'
      rw [List.nodup_cons] at hnd'
      have hx_not : x ∉ xs.toFinset := by simpa using hnd'.1
      rw [List.toFinset_cons, Finset.prod_insert hx_not, List.foldl_cons]
      have hx1 : 1 ≤ x := (hp' x (by simp)).one_le
      rw [← mul_assoc, ih _ hnd'.2 (fun p hp'' => hp' p (by simp [hp'']))]
      have hacc : (acc * (1 + (x + x ^ 2) * ∑ j ∈ Finset.range 5,
          t.choose (j + 1) * (x ^ 2 - 1) ^ j)) % 65536 =
          acc % 65536 * polyMod16 x t % 65536 := by
        rw [Nat.mul_mod, poly_mod_eq_polyMod16 x t hx1, ← Nat.mod_mul_mod]
      rw [hacc]
  have hcnt : ∀ p ∈ l.toFinset, (2 ^ (2 * t) - 1).factorization p = 1 := by
    intro p hp'
    rw [← Nat.primeFactorsList_count_eq, ← hperm.count_eq]
    exact List.count_eq_one_of_mem hnd (List.mem_toFinset.mp hp')
  have hcongr : (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) =
      ∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        t.choose (j + 1) * (p ^ 2 - 1) ^ j) := by
    refine Finset.prod_congr rfl fun p hp' => ?_
    rw [hcnt p hp', one_mul]
  rw [hcongr]
  have h0 := hstep l 1 hnd hp
  simp only [one_mul, Nat.mod_eq_of_lt (by decide : 1 < 65536)] at h0
  rw [h0]
  exact hc

-- Small primes (< 10^6)
private theorem pr_3 : Nat.Prime 3 := by norm_num
private theorem pr_11 : Nat.Prime 11 := by norm_num
private theorem pr_13 : Nat.Prime 13 := by norm_num
private theorem pr_41 : Nat.Prime 41 := by norm_num
private theorem pr_103 : Nat.Prime 103 := by norm_num
private theorem pr_277 : Nat.Prime 277 := by norm_num
private theorem pr_521 : Nat.Prime 521 := by norm_num
private theorem pr_607 : Nat.Prime 607 := by norm_num
private theorem pr_887 : Nat.Prime 887 := by norm_num
private theorem pr_991 : Nat.Prime 991 := by norm_num
private theorem pr_1259 : Nat.Prime 1259 := by norm_num
private theorem pr_2237 : Nat.Prime 2237 := by norm_num
private theorem pr_2621 : Nat.Prime 2621 := by norm_num
private theorem pr_2741 : Nat.Prime 2741 := by norm_num
private theorem pr_3863 : Nat.Prime 3863 := by norm_num
private theorem pr_7121 : Nat.Prime 7121 := by norm_num
private theorem pr_11579 : Nat.Prime 11579 := by norm_num
private theorem pr_16607 : Nat.Prime 16607 := by norm_num
private theorem pr_24019 : Nat.Prime 24019 := by norm_num
private theorem pr_68219 : Nat.Prime 68219 := by norm_num
private theorem pr_115331 : Nat.Prime 115331 := by norm_num
private theorem pr_120283 : Nat.Prime 120283 := by norm_num
private theorem pr_160969 : Nat.Prime 160969 := by norm_num
private theorem pr_226937 : Nat.Prime 226937 := by norm_num
private theorem pr_501203 : Nat.Prime 501203 := by norm_num

-- Pocklington certificates (bottom-up)
private theorem pr_cert_0 : Nat.Prime 443418473521 := by
  refine pocklington_cert 443418473521 1365541 324720 3 [(2621, 1), (521, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2621
  · exact pr_521
private theorem pr_cert_1 : Nat.Prime 19828769 := by
  refine pocklington_cert 19828769 619649 32 2 [(2237, 1), (277, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2237
  · exact pr_277
private theorem pr_cert_2 : Nat.Prime 1943219363 := by
  refine pocklington_cert 1943219363 19828769 98 2 [(19828769, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_1
private theorem pr_cert_3 : Nat.Prime 88331359 := by
  refine pocklington_cert 88331359 397889 222 2 [(3863, 1), (103, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_3863
  · exact pr_103
private theorem pr_cert_4 : Nat.Prime 38697019 := by
  refine pocklington_cert 38697019 11579 3342 2 [(11579, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_11579
private theorem pr_cert_5 : Nat.Prime 90268296000189649868678102552775904610963 := by
  refine pocklington_cert 90268296000189649868678102552775904610963 6642235237112026564131023 13590048045247694 3 [(1943219363, 1), (88331359, 1), (38697019, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_cert_2
  · exact pr_cert_3
  · exact pr_cert_4
private theorem pr_cert_6 : Nat.Prime 19355807227 := by
  refine pocklington_cert 19355807227 65836079 294 2 [(24019, 1), (2741, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_24019
  · exact pr_2741
private theorem pr_cert_7 : Nat.Prime 2119577026199863 := by
  refine pocklington_cert 2119577026199863 19355807227 109506 2 [(19355807227, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_6
private theorem pr_cert_8 : Nat.Prime 56030110001568746849061809467 := by
  refine pocklington_cert 56030110001568746849061809467 2119577026199863 26434571288982 2 [(2119577026199863, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_7
private theorem pr_cert_9 : Nat.Prime 57738860459032876161837898413807600638569829293219 := by
  refine pocklington_cert 57738860459032876161837898413807600638569829293219 56030110001568746849061809467 1030497003440048346054 2 [(56030110001568746849061809467, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_8
private theorem pr_cert_10 : Nat.Prime 19357836046772440357518206014708639391561246586346244630448731827 := by
  refine pocklington_cert 19357836046772440357518206014708639391561246586346244630448731827 57738860459032876161837898413807600638569829293219 335265294342054 2 [(57738860459032876161837898413807600638569829293219, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_9
private theorem pr_cert_11 : Nat.Prime 114062739354387553292910924965889823099187127149057482935407583490192322022502109238664809064671779 := by
  refine pocklington_cert 114062739354387553292910924965889823099187127149057482935407583490192322022502109238664809064671779 19357836046772440357518206014708639391561246586346244630448731827 5892329032996712289028550200790614 3 [(19357836046772440357518206014708639391561246586346244630448731827, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_10
private theorem pr_cert_12 : Nat.Prime 202769117249 := by
  refine pocklington_cert 202769117249 137750759 1472 3 [(226937, 1), (607, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_226937
  · exact pr_607
private theorem pr_cert_13 : Nat.Prime 6218631101 := by
  refine pocklington_cert 6218631101 120283 51700 2 [(120283, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_120283
private theorem pr_cert_14 : Nat.Prime 16780869326776069043 := by
  refine pocklington_cert 16780869326776069043 6218631101 2698482842 3 [(6218631101, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_13
private theorem pr_cert_15 : Nat.Prime 5730397 := by
  refine pocklington_cert 5730397 68219 84 2 [(68219, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_68219
private theorem pr_cert_16 : Nat.Prime 52971789869 := by
  refine pocklington_cert 52971789869 5730397 9244 2 [(5730397, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_15
private theorem pr_cert_17 : Nat.Prime 1622949422129340362249 := by
  refine pocklington_cert 1622949422129340362249 52971789869 30637994792 3 [(52971789869, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_16
private theorem pr_cert_18 : Nat.Prime 1039351 := by
  refine pocklington_cert 1039351 6929 150 2 [(13, 2), (41, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_13
  · exact pr_41
private theorem pr_cert_19 : Nat.Prime 1186851220231097191 := by
  refine pocklington_cert 1186851220231097191 167303291119 7094010 2 [(1039351, 1), (160969, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_18
  · exact pr_160969
private theorem pr_cert_20 : Nat.Prime 1956783675173062584155810896697 := by
  refine pocklington_cert 1956783675173062584155810896697 1186851220231097191 1648718594056 3 [(1186851220231097191, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_19
private theorem pr_cert_21 : Nat.Prime 6909073621 := by
  refine pocklington_cert 6909073621 879017 7860 2 [(991, 1), (887, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_991
  · exact pr_887
private theorem pr_cert_22 : Nat.Prime 42739529419507 := by
  refine pocklington_cert 42739529419507 6909073621 6186 2 [(6909073621, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_21
private theorem pr_cert_23 : Nat.Prime 2492821 := by
  refine pocklington_cert 2492821 13849 180 2 [(1259, 1), (11, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1259
  · exact pr_11
private theorem pr_cert_24 : Nat.Prime 45658509437 := by
  refine pocklington_cert 45658509437 2492821 18316 2 [(2492821, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_23
private theorem pr_cert_25 : Nat.Prime 913170188741 := by
  refine pocklington_cert 913170188741 45658509437 20 2 [(45658509437, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_24
private theorem pr_cert_26 : Nat.Prime 115420244273 := by
  refine pocklington_cert 115420244273 118258447 976 2 [(16607, 1), (7121, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_16607
  · exact pr_7121
private theorem pr_cert_27 : Nat.Prime 32614126644267235032555202504282330644771319330698120371 := by
  refine pocklington_cert 32614126644267235032555202504282330644771319330698120371 4504674865413605732363178957695225551 7240062294989341870 2 [(42739529419507, 1), (913170188741, 1), (115420244273, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_cert_22
  · exact pr_cert_25
  · exact pr_cert_26
private theorem pr_cert_28 : Nat.Prime 11999175509282017760875953724063975390185244395204032434580386085325170161276584329 := by
  refine pocklington_cert 11999175509282017760875953724063975390185244395204032434580386085325170161276584329 32614126644267235032555202504282330644771319330698120371 367913439478569604370222168 2 [(32614126644267235032555202504282330644771319330698120371, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_27
private theorem pr_cert_29 : Nat.Prime 142061366373466838976870126736192084529788567581972935261638677786736545303496932385392586871843 := by
  refine pocklington_cert 142061366373466838976870126736192084529788567581972935261638677786736545303496932385392586871843 11999175509282017760875953724063975390185244395204032434580386085325170161276584329 11839260644498 3 [(11999175509282017760875953724063975390185244395204032434580386085325170161276584329, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_28

private theorem case_521 (hmp : (2 ^ 521 - 1).Prime) :
    (∏ p ∈ (2 ^ (2 * 521) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 521) - 1).factorization p * 521).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 521 + 1) ≠ 1 := by
  refine filter_false_nodup 521 (by decide) [6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151, 3, 501203, 443418473521, 90268296000189649868678102552775904610963, 114062739354387553292910924965889823099187127149057482935407583490192322022502109238664809064671779] (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · convert hmp using 1; decide +kernel
  · exact pr_3
  · exact pr_501203
  · exact pr_cert_0
  · exact pr_cert_5
  · exact pr_cert_11

private theorem case_607 (hmp : (2 ^ 607 - 1).Prime) :
    (∏ p ∈ (2 ^ (2 * 607) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 607) - 1).factorization p * 607).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 607 + 1) ≠ 1 := by
  refine filter_false_nodup 607 (by decide) [531137992816767098689588206552468627329593117727031923199444138200403559860852242739162502265229285668889329486246501015346579337652707239409519978766587351943831270835393219031728127, 3, 115331, 202769117249, 16780869326776069043, 1622949422129340362249, 1956783675173062584155810896697, 142061366373466838976870126736192084529788567581972935261638677786736545303496932385392586871843] (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · convert hmp using 1; decide +kernel
  · exact pr_3
  · exact pr_115331
  · exact pr_cert_12
  · exact pr_cert_14
  · exact pr_cert_17
  · exact pr_cert_20
  · exact pr_cert_29

theorem h2_proof : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro t h1 h2 _ htp hmp _
  dsimp only
  intro hfilt
  rcases t_eq_521_or_607 h1 h2 htp hmp with rfl | rfl
  · exact (case_521 hmp hfilt).elim
  · exact (case_607 hmp hfilt).elim

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2.h2_proof
