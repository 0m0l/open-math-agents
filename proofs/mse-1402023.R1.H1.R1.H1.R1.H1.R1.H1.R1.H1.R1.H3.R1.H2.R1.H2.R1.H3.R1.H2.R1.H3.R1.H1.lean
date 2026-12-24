import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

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
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := (ZMod.natCast_eq_natCast_iff' _ 1 r).mpr hmod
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

-- General filter_false allowing prime multiplicities via List (p, mult)
private theorem filter_false_pairs (t : ℕ) (ht : 8 ≤ t) (l : List (ℕ × ℕ))
    (hpw : l.Pairwise (fun x y => x.1 ≠ y.1))
    (hpos : ∀ x ∈ l, 0 < x.2)
    (hprod : (l.map fun x => x.1 ^ x.2).prod = 2 ^ (2 * t) - 1)
    (hp : ∀ x ∈ l, x.1.Prime)
    (hc : (l.foldl (fun acc x => acc * polyMod16 x.1 (x.2 * t) % 65536) 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hmin : 2 ^ min 16 (2 * t + 1) = 65536 := by
    rw [min_eq_left (by omega)]; decide
  rw [hmin]
  -- Expand l into flat list of prime factors
  let flat := l.flatMap fun x => List.replicate x.2 x.1
  have hflat_prod : flat.prod = 2 ^ (2 * t) - 1 := by
    rw [← hprod]
    have hfp : ∀ xs : List (ℕ × ℕ),
        (xs.flatMap fun x => List.replicate x.2 x.1).prod = (xs.map fun x => x.1 ^ x.2).prod := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.prod_append, List.prod_replicate, ih]
    exact hfp l
  have hflat_pr : ∀ p ∈ flat, p.Prime := by
    intro p hp'
    rw [List.mem_flatMap] at hp'
    obtain ⟨x, hx, hpx⟩ := hp'
    rw [List.mem_replicate] at hpx
    exact hpx.2 ▸ hp x hx
  have hperm := Nat.primeFactorsList_unique hflat_prod hflat_pr
  have hflat_count : ∀ (xs : List (ℕ × ℕ)), xs.Pairwise (fun a b => a.1 ≠ b.1) →
      ∀ x ∈ xs, (xs.flatMap fun y => List.replicate y.2 y.1).count x.1 = x.2 := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
      intro hpw' x hx
      rw [List.pairwise_cons] at hpw'
      simp only [List.flatMap_cons, List.count_append, List.count_replicate]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h0 : (ys.flatMap fun z => List.replicate z.2 z.1).count x.1 = 0 := by
          rw [List.count_eq_zero, List.mem_flatMap]
          rintro ⟨z, hz, hxz⟩
          rw [List.mem_replicate] at hxz
          exact hpw'.1 z hz hxz.2
        simp [h0]
      · have hne : y.1 ≠ x.1 := hpw'.1 x hx'
        simp [hne, ih hpw'.2 x hx']
  have htoFinset : flat.toFinset = (l.map Prod.fst).toFinset := by
    ext p
    simp only [flat, List.mem_toFinset, List.mem_flatMap, List.mem_replicate, List.mem_map]
    constructor
    · rintro ⟨x, hx, _, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, Nat.ne_of_gt (hpos x hx), rfl⟩
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm, htoFinset]
  have hstep : ∀ (xs : List (ℕ × ℕ)) (acc : ℕ),
      xs.Pairwise (fun a b => a.1 ≠ b.1) →
      (∀ x ∈ xs, x.1.Prime) →
      (∀ x ∈ xs, (2 ^ (2 * t) - 1).factorization x.1 = x.2) →
      (acc * ∏ p ∈ (xs.map Prod.fst).toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) % 65536 =
      xs.foldl (fun a x => a * polyMod16 x.1 (x.2 * t) % 65536) (acc % 65536) := by
    intro xs
    induction xs with
    | nil => intro acc _ _ _; simp
    | cons x xs ih =>
      intro acc hpw' hp' hfac'
      rw [List.pairwise_cons] at hpw'
      have hx_not : x.1 ∉ (xs.map Prod.fst).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro y hy hEq; exact hpw'.1 y hy hEq.symm
      simp only [List.map_cons, List.toFinset_cons, List.foldl_cons]
      rw [Finset.prod_insert hx_not, ← mul_assoc,
        ih _ hpw'.2 (fun y hy => hp' y (by simp [hy])) (fun y hy => hfac' y (by simp [hy]))]
      have hx1 : 1 ≤ x.1 := (hp' x (by simp)).one_le
      have hfx : (2 ^ (2 * t) - 1).factorization x.1 = x.2 := hfac' x (by simp)
      have hacc : (acc * (1 + (x.1 + x.1 ^ 2) * ∑ j ∈ Finset.range 5,
          ((2 ^ (2 * t) - 1).factorization x.1 * t).choose (j + 1) * (x.1 ^ 2 - 1) ^ j)) % 65536 =
          acc % 65536 * polyMod16 x.1 (x.2 * t) % 65536 := by
        rw [hfx, Nat.mul_mod, poly_mod_eq_polyMod16 x.1 (x.2 * t) hx1, ← Nat.mod_mul_mod]
      rw [hacc]
  have hfac_all : ∀ x ∈ l, (2 ^ (2 * t) - 1).factorization x.1 = x.2 := by
    intro x hx
    rw [← Nat.primeFactorsList_count_eq, ← hperm.count_eq]
    exact hflat_count l hpw x hx
  have h0 := hstep l 1 hpw hp hfac_all
  simp only [one_mul, Nat.mod_eq_of_lt (by decide : 1 < 65536)] at h0
  rw [h0]
  exact hc

-- Small primes (< 10^6)
private theorem pr_2 : Nat.Prime 2 := by norm_num
private theorem pr_3 : Nat.Prime 3 := by norm_num
private theorem pr_5 : Nat.Prime 5 := by norm_num
private theorem pr_7 : Nat.Prime 7 := by norm_num
private theorem pr_11 : Nat.Prime 11 := by norm_num
private theorem pr_13 : Nat.Prime 13 := by norm_num
private theorem pr_19 : Nat.Prime 19 := by norm_num
private theorem pr_23 : Nat.Prime 23 := by norm_num
private theorem pr_31 : Nat.Prime 31 := by norm_num
private theorem pr_37 : Nat.Prime 37 := by norm_num
private theorem pr_41 : Nat.Prime 41 := by norm_num
private theorem pr_43 : Nat.Prime 43 := by norm_num
private theorem pr_47 : Nat.Prime 47 := by norm_num
private theorem pr_53 : Nat.Prime 53 := by norm_num
private theorem pr_59 : Nat.Prime 59 := by norm_num
private theorem pr_67 : Nat.Prime 67 := by norm_num
private theorem pr_71 : Nat.Prime 71 := by norm_num
private theorem pr_73 : Nat.Prime 73 := by norm_num
private theorem pr_79 : Nat.Prime 79 := by norm_num
private theorem pr_83 : Nat.Prime 83 := by norm_num
private theorem pr_89 : Nat.Prime 89 := by norm_num
private theorem pr_101 : Nat.Prime 101 := by norm_num
private theorem pr_103 : Nat.Prime 103 := by norm_num
private theorem pr_107 : Nat.Prime 107 := by norm_num
private theorem pr_109 : Nat.Prime 109 := by norm_num
private theorem pr_127 : Nat.Prime 127 := by norm_num
private theorem pr_131 : Nat.Prime 131 := by norm_num
private theorem pr_157 : Nat.Prime 157 := by norm_num
private theorem pr_163 : Nat.Prime 163 := by norm_num
private theorem pr_167 : Nat.Prime 167 := by norm_num
private theorem pr_173 : Nat.Prime 173 := by norm_num
private theorem pr_179 : Nat.Prime 179 := by norm_num
private theorem pr_193 : Nat.Prime 193 := by norm_num
private theorem pr_199 : Nat.Prime 199 := by norm_num
private theorem pr_229 : Nat.Prime 229 := by norm_num
private theorem pr_239 : Nat.Prime 239 := by norm_num
private theorem pr_263 : Nat.Prime 263 := by norm_num
private theorem pr_281 : Nat.Prime 281 := by norm_num
private theorem pr_293 : Nat.Prime 293 := by norm_num
private theorem pr_307 : Nat.Prime 307 := by norm_num
private theorem pr_331 : Nat.Prime 331 := by norm_num
private theorem pr_337 : Nat.Prime 337 := by norm_num
private theorem pr_347 : Nat.Prime 347 := by norm_num
private theorem pr_359 : Nat.Prime 359 := by norm_num
private theorem pr_379 : Nat.Prime 379 := by norm_num
private theorem pr_383 : Nat.Prime 383 := by norm_num
private theorem pr_439 : Nat.Prime 439 := by norm_num
private theorem pr_479 : Nat.Prime 479 := by norm_num
private theorem pr_523 : Nat.Prime 523 := by norm_num
private theorem pr_593 : Nat.Prime 593 := by norm_num
private theorem pr_643 : Nat.Prime 643 := by norm_num
private theorem pr_659 : Nat.Prime 659 := by norm_num
private theorem pr_683 : Nat.Prime 683 := by norm_num
private theorem pr_727 : Nat.Prime 727 := by norm_num
private theorem pr_739 : Nat.Prime 739 := by norm_num
private theorem pr_743 : Nat.Prime 743 := by norm_num
private theorem pr_773 : Nat.Prime 773 := by norm_num
private theorem pr_787 : Nat.Prime 787 := by norm_num
private theorem pr_797 : Nat.Prime 797 := by norm_num
private theorem pr_811 : Nat.Prime 811 := by norm_num
private theorem pr_863 : Nat.Prime 863 := by norm_num
private theorem pr_883 : Nat.Prime 883 := by norm_num
private theorem pr_937 : Nat.Prime 937 := by norm_num
private theorem pr_1051 : Nat.Prime 1051 := by norm_num
private theorem pr_1093 : Nat.Prime 1093 := by norm_num
private theorem pr_1097 : Nat.Prime 1097 := by norm_num
private theorem pr_1123 : Nat.Prime 1123 := by norm_num
private theorem pr_1151 : Nat.Prime 1151 := by norm_num
private theorem pr_1277 : Nat.Prime 1277 := by norm_num
private theorem pr_1283 : Nat.Prime 1283 := by norm_num
private theorem pr_1451 : Nat.Prime 1451 := by norm_num
private theorem pr_1493 : Nat.Prime 1493 := by norm_num
private theorem pr_1579 : Nat.Prime 1579 := by norm_num
private theorem pr_1753 : Nat.Prime 1753 := by norm_num
private theorem pr_1871 : Nat.Prime 1871 := by norm_num
private theorem pr_2137 : Nat.Prime 2137 := by norm_num
private theorem pr_2143 : Nat.Prime 2143 := by norm_num
private theorem pr_2179 : Nat.Prime 2179 := by norm_num
private theorem pr_2377 : Nat.Prime 2377 := by norm_num
private theorem pr_2647 : Nat.Prime 2647 := by norm_num
private theorem pr_2731 : Nat.Prime 2731 := by norm_num
private theorem pr_2857 : Nat.Prime 2857 := by norm_num
private theorem pr_2969 : Nat.Prime 2969 := by norm_num
private theorem pr_3301 : Nat.Prime 3301 := by norm_num
private theorem pr_3457 : Nat.Prime 3457 := by norm_num
private theorem pr_3701 : Nat.Prime 3701 := by norm_num
private theorem pr_4327 : Nat.Prime 4327 := by norm_num
private theorem pr_4339 : Nat.Prime 4339 := by norm_num
private theorem pr_4999 : Nat.Prime 4999 := by norm_num
private theorem pr_5077 : Nat.Prime 5077 := by norm_num
private theorem pr_5419 : Nat.Prime 5419 := by norm_num
private theorem pr_5749 : Nat.Prime 5749 := by norm_num
private theorem pr_6113 : Nat.Prime 6113 := by norm_num
private theorem pr_6299 : Nat.Prime 6299 := by norm_num
private theorem pr_6361 : Nat.Prime 6361 := by norm_num
private theorem pr_6529 : Nat.Prime 6529 := by norm_num
private theorem pr_6553 : Nat.Prime 6553 := by norm_num
private theorem pr_6709 : Nat.Prime 6709 := by norm_num
private theorem pr_6793 : Nat.Prime 6793 := by norm_num
private theorem pr_6977 : Nat.Prime 6977 := by norm_num
private theorem pr_7349 : Nat.Prime 7349 := by norm_num
private theorem pr_7457 : Nat.Prime 7457 := by norm_num
private theorem pr_8191 : Nat.Prime 8191 := by norm_num
private theorem pr_8443 : Nat.Prime 8443 := by norm_num
private theorem pr_8501 : Nat.Prime 8501 := by norm_num
private theorem pr_8713 : Nat.Prime 8713 := by norm_num
private theorem pr_8761 : Nat.Prime 8761 := by norm_num
private theorem pr_11119 : Nat.Prime 11119 := by norm_num
private theorem pr_12377 : Nat.Prime 12377 := by norm_num
private theorem pr_13367 : Nat.Prime 13367 := by norm_num
private theorem pr_14197 : Nat.Prime 14197 := by norm_num
private theorem pr_14713 : Nat.Prime 14713 := by norm_num
private theorem pr_16619 : Nat.Prime 16619 := by norm_num
private theorem pr_17077 : Nat.Prime 17077 := by norm_num
private theorem pr_17093 : Nat.Prime 17093 := by norm_num
private theorem pr_17117 : Nat.Prime 17117 := by norm_num
private theorem pr_18451 : Nat.Prime 18451 := by norm_num
private theorem pr_19457 : Nat.Prime 19457 := by norm_num
private theorem pr_20231 : Nat.Prime 20231 := by norm_num
private theorem pr_20857 : Nat.Prime 20857 := by norm_num
private theorem pr_22993 : Nat.Prime 22993 := by norm_num
private theorem pr_25469 : Nat.Prime 25469 := by norm_num
private theorem pr_28403 : Nat.Prime 28403 := by norm_num
private theorem pr_28687 : Nat.Prime 28687 := by norm_num
private theorem pr_34061 : Nat.Prime 34061 := by norm_num
private theorem pr_38039 : Nat.Prime 38039 := by norm_num
private theorem pr_38561 : Nat.Prime 38561 := by norm_num
private theorem pr_38767 : Nat.Prime 38767 := by norm_num
private theorem pr_42793 : Nat.Prime 42793 := by norm_num
private theorem pr_43691 : Nat.Prime 43691 := by norm_num
private theorem pr_45887 : Nat.Prime 45887 := by norm_num
private theorem pr_47431 : Nat.Prime 47431 := by norm_num
private theorem pr_51517 : Nat.Prime 51517 := by norm_num
private theorem pr_52051 : Nat.Prime 52051 := by norm_num
private theorem pr_69431 : Nat.Prime 69431 := by norm_num
private theorem pr_74779 : Nat.Prime 74779 := by norm_num
private theorem pr_75983 : Nat.Prime 75983 := by norm_num
private theorem pr_78577 : Nat.Prime 78577 := by norm_num
private theorem pr_86113 : Nat.Prime 86113 := by norm_num
private theorem pr_87211 : Nat.Prime 87211 := by norm_num
private theorem pr_88799 : Nat.Prime 88799 := by norm_num
private theorem pr_101693 : Nat.Prime 101693 := by norm_num
private theorem pr_108643 : Nat.Prime 108643 := by norm_num
private theorem pr_111031 : Nat.Prime 111031 := by norm_num
private theorem pr_117371 : Nat.Prime 117371 := by norm_num
private theorem pr_121369 : Nat.Prime 121369 := by norm_num
private theorem pr_126491 : Nat.Prime 126491 := by norm_num
private theorem pr_131071 : Nat.Prime 131071 := by norm_num
private theorem pr_155501 : Nat.Prime 155501 := by norm_num
private theorem pr_155539 : Nat.Prime 155539 := by norm_num
private theorem pr_165313 : Nat.Prime 165313 := by norm_num
private theorem pr_174763 : Nat.Prime 174763 := by norm_num
private theorem pr_174907 : Nat.Prime 174907 := by norm_num
private theorem pr_178853 : Nat.Prime 178853 := by norm_num
private theorem pr_190699 : Nat.Prime 190699 := by norm_num
private theorem pr_206021 : Nat.Prime 206021 := by norm_num
private theorem pr_206551 : Nat.Prime 206551 := by norm_num
private theorem pr_217421 : Nat.Prime 217421 := by norm_num
private theorem pr_228479 : Nat.Prime 228479 := by norm_num
private theorem pr_262657 : Nat.Prime 262657 := by norm_num
private theorem pr_264331 : Nat.Prime 264331 := by norm_num
private theorem pr_266701 : Nat.Prime 266701 := by norm_num
private theorem pr_288403 : Nat.Prime 288403 := by norm_num
private theorem pr_292801 : Nat.Prime 292801 := by norm_num
private theorem pr_358711 : Nat.Prime 358711 := by norm_num
private theorem pr_428401 : Nat.Prime 428401 := by norm_num
private theorem pr_446473 : Nat.Prime 446473 := by norm_num
private theorem pr_524287 : Nat.Prime 524287 := by norm_num
private theorem pr_599479 : Nat.Prime 599479 := by norm_num
private theorem pr_765577 : Nat.Prime 765577 := by norm_num
private theorem pr_776749 : Nat.Prime 776749 := by norm_num
private theorem pr_817013 : Nat.Prime 817013 := by norm_num
private theorem pr_822049 : Nat.Prime 822049 := by norm_num
private theorem pr_878099 : Nat.Prime 878099 := by norm_num

-- Pocklington certificates (bottom-up)
private theorem pr_cert_0 : Nat.Prime 22366891 := by
  refine pocklington_cert 22366891 35503 630 3 [(2731, 1), (13, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2731
  · exact pr_13
private theorem pr_cert_1 : Nat.Prime 29121769 := by
  refine pocklington_cert 29121769 280017 104 11 [(3457, 1), (3, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_3457
  · exact pr_3
private theorem pr_cert_2 : Nat.Prime 7830118297 := by
  refine pocklington_cert 7830118297 108643 72072 3 [(108643, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_108643
private theorem pr_cert_3 : Nat.Prime 571890896913727 := by
  refine pocklington_cert 571890896913727 50154491 11402586 3 [(45887, 1), (1093, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_45887
  · exact pr_1093
private theorem pr_cert_4 : Nat.Prime 3200413 := by
  refine pocklington_cert 3200413 266701 12 2 [(266701, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_266701
private theorem pr_cert_5 : Nat.Prime 460859473 := by
  refine pocklington_cert 460859473 3200413 144 2 [(3200413, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_4
private theorem pr_cert_6 : Nat.Prime 1608399560771 := by
  refine pocklington_cert 1608399560771 460859473 3490 2 [(460859473, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_5
private theorem pr_cert_7 : Nat.Prime 93715008807883087 := by
  refine pocklington_cert 93715008807883087 1608399560771 58266 3 [(1608399560771, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_6
private theorem pr_cert_8 : Nat.Prime 24460497135457 := by
  refine pocklington_cert 24460497135457 204327863 119712 2 [(264331, 1), (773, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_264331
  · exact pr_773
private theorem pr_cert_9 : Nat.Prime 150832426800173710177 := by
  refine pocklington_cert 150832426800173710177 24460497135457 6166368 3 [(24460497135457, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_8
private theorem pr_cert_10 : Nat.Prime 36650387593 := by
  refine pocklington_cert 36650387593 294409 124488 2 [(109, 1), (73, 1), (37, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_109
  · exact pr_73
  · exact pr_37
private theorem pr_cert_11 : Nat.Prime 5302306226370307681801 := by
  refine pocklington_cert 5302306226370307681801 3994892247637 1327271400 3 [(36650387593, 1), (109, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_10
  · exact pr_109
private theorem pr_cert_12 : Nat.Prime 149126183923399 := by
  refine pocklington_cert 149126183923399 8399582287 17754 2 [(292801, 1), (28687, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_292801
  · exact pr_28687
private theorem pr_cert_13 : Nat.Prime 504239470943085498307 := by
  refine pocklington_cert 504239470943085498307 149126183923399 3381294 2 [(149126183923399, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_12
private theorem pr_cert_14 : Nat.Prime 4247713303224552237738169 := by
  refine pocklington_cert 4247713303224552237738169 504239470943085498307 8424 3 [(504239470943085498307, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_13
private theorem pr_cert_15 : Nat.Prime 175454261 := by
  refine pocklington_cert 175454261 111047 1580 2 [(379, 1), (293, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_379
  · exact pr_293
private theorem pr_cert_16 : Nat.Prime 2896427 := by
  refine pocklington_cert 2896427 6553 442 2 [(6553, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_6553
private theorem pr_cert_17 : Nat.Prime 320159989060031611 := by
  refine pocklington_cert 320159989060031611 508190458825447 630 2 [(175454261, 1), (2896427, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_15
  · exact pr_cert_16
private theorem pr_cert_18 : Nat.Prime 90822123185539239683319967 := by
  refine pocklington_cert 90822123185539239683319967 320159989060031611 283677306 2 [(320159989060031611, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_17
private theorem pr_cert_19 : Nat.Prime 24841125429051585062538961751269988364169 := by
  refine pocklington_cert 24841125429051585062538961751269988364169 90822123185539239683319967 273514035542904 3 [(90822123185539239683319967, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_18
private theorem pr_cert_20 : Nat.Prime 48544121 := by
  refine pocklington_cert 48544121 17093 2840 3 [(17093, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_17093
private theorem pr_cert_21 : Nat.Prime 56409643 := by
  refine pocklington_cert 56409643 14713 3834 3 [(14713, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_14713
private theorem pr_cert_22 : Nat.Prime 212885833 := by
  refine pocklington_cert 212885833 521779 408 3 [(7349, 1), (71, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_7349
  · exact pr_71
private theorem pr_cert_23 : Nat.Prime 171736181 := by
  refine pocklington_cert 171736181 15931 10780 2 [(179, 1), (89, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_179
  · exact pr_89
private theorem pr_cert_24 : Nat.Prime 121932688511 := by
  refine pocklington_cert 121932688511 171736181 710 3 [(171736181, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_23
private theorem pr_cert_25 : Nat.Prime 38381927 := by
  refine pocklington_cert 38381927 158603 242 2 [(797, 1), (199, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_797
  · exact pr_199
private theorem pr_cert_26 : Nat.Prime 307055417 := by
  refine pocklington_cert 307055417 38381927 8 2 [(38381927, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_25
private theorem pr_cert_27 : Nat.Prime 13952598148481 := by
  refine pocklington_cert 13952598148481 307055417 45440 3 [(307055417, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_26
private theorem pr_cert_28 : Nat.Prime 240899053 := by
  refine pocklington_cert 240899053 100879 2388 2 [(359, 1), (281, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_359
  · exact pr_281
private theorem pr_cert_29 : Nat.Prime 15524635883992211 := by
  refine pocklington_cert 15524635883992211 240899053 64444570 3 [(240899053, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_28
private theorem pr_cert_30 : Nat.Prime 1585605061 := by
  refine pocklington_cert 1585605061 677609 2340 2 [(6709, 1), (101, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_6709
  · exact pr_101
private theorem pr_cert_31 : Nat.Prime 4376269968361 := by
  refine pocklington_cert 4376269968361 1585605061 2760 2 [(1585605061, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_30
private theorem pr_cert_32 : Nat.Prime 494759770188148741931 := by
  refine pocklington_cert 494759770188148741931 4376269968361 113055130 2 [(4376269968361, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_31
private theorem pr_cert_33 : Nat.Prime 222268187453619875640733914738520122510113 := by
  refine pocklington_cert 222268187453619875640733914738520122510113 494759770188148741931 449244665485019238752 2 [(494759770188148741931, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_32
private theorem pr_cert_34 : Nat.Prime 182013944029916253984850599290949064721089587458906809918552581277361 := by
  refine pocklington_cert 182013944029916253984850599290949064721089587458906809918552581277361 222268187453619875640733914738520122510113 818893365330999651517292720 3 [(222268187453619875640733914738520122510113, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_33
private theorem pr_cert_35 : Nat.Prime 85302432863597879 := by
  refine pocklington_cert 85302432863597879 2227418443 38296546 2 [(52051, 1), (42793, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_52051
  · exact pr_42793
private theorem pr_cert_36 : Nat.Prime 2466896049526913628624843972851 := by
  refine pocklington_cert 2466896049526913628624843972851 85302432863597879 28919410229150 2 [(85302432863597879, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_35
private theorem pr_cert_37 : Nat.Prime 458758790746322019860847734255209067 := by
  refine pocklington_cert 458758790746322019860847734255209067 2466896049526913628624843972851 185966 2 [(2466896049526913628624843972851, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_36
private theorem pr_cert_38 : Nat.Prime 221460905808084906135713851725072681691413031361 := by
  refine pocklington_cert 221460905808084906135713851725072681691413031361 458758790746322019860847734255209067 482739318080 2 [(458758790746322019860847734255209067, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_37
private theorem pr_cert_39 : Nat.Prime 8223125624363292839815514592697905768406610797334099385507174111379292321 := by
  refine pocklington_cert 8223125624363292839815514592697905768406610797334099385507174111379292321 221460905808084906135713851725072681691413031361 37131274228099404680489120 3 [(221460905808084906135713851725072681691413031361, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_38
private theorem pr_cert_40 : Nat.Prime 1153613 := by
  refine pocklington_cert 1153613 288403 4 2 [(288403, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_288403
private theorem pr_cert_41 : Nat.Prime 823679683 := by
  refine pocklington_cert 823679683 1153613 714 3 [(1153613, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_40
private theorem pr_cert_42 : Nat.Prime 62983048367 := by
  refine pocklington_cert 62983048367 1303619 48314 3 [(19457, 1), (67, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_19457
  · exact pr_67
private theorem pr_cert_43 : Nat.Prime 131105292137 := by
  refine pocklington_cert 131105292137 10593511 12376 3 [(6709, 1), (1579, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_6709
  · exact pr_1579
private theorem pr_cert_44 : Nat.Prime 143162553165560959297 := by
  refine pocklington_cert 143162553165560959297 190980159353 749620032 3 [(38767, 1), (14197, 1), (347, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_38767
  · exact pr_14197
  · exact pr_347
private theorem pr_cert_45 : Nat.Prime 192981163 := by
  refine pocklington_cert 192981163 67999 2838 2 [(1283, 1), (53, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1283
  · exact pr_53
private theorem pr_cert_46 : Nat.Prime 245262248913715001137177 := by
  refine pocklington_cert 245262248913715001137177 3303258567071 74248577256 3 [(192981163, 1), (17117, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_45
  · exact pr_17117
private theorem pr_cert_47 : Nat.Prime 2878787143801 := by
  refine pocklington_cert 2878787143801 55149179 52200 2 [(776749, 1), (71, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_776749
  · exact pr_71
private theorem pr_cert_48 : Nat.Prime 19473427 := by
  refine pocklington_cert 19473427 51517 378 2 [(51517, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_51517
private theorem pr_cert_49 : Nat.Prime 8889432124593512497963252165417 := by
  refine pocklington_cert 8889432124593512497963252165417 56059851293347276027 158570383608 3 [(2878787143801, 1), (19473427, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_47
  · exact pr_cert_48
private theorem pr_cert_50 : Nat.Prime 106819238839 := by
  refine pocklington_cert 106819238839 30226157 3534 2 [(178853, 1), (13, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_178853
  · exact pr_13
private theorem pr_cert_51 : Nat.Prime 119483009 := by
  refine pocklington_cert 119483009 933461 128 2 [(1151, 1), (811, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1151
  · exact pr_811
private theorem pr_cert_52 : Nat.Prime 104886621621366608159532115744039 := by
  refine pocklington_cert 104886621621366608159532115744039 12763084075573386551 8217968400138 2 [(106819238839, 1), (119483009, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_50
  · exact pr_cert_51
private theorem pr_cert_53 : Nat.Prime 11075231221618592513745760466207434363249588723425331 := by
  refine pocklington_cert 11075231221618592513745760466207434363249588723425331 104886621621366608159532115744039 105592410646987993470 3 [(104886621621366608159532115744039, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_52
private theorem pr_cert_54 : Nat.Prime 9522401530937 := by
  refine pocklington_cert 9522401530937 471032921 20216 3 [(74779, 1), (6299, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_74779
  · exact pr_6299
private theorem pr_cert_55 : Nat.Prime 1527703 := by
  refine pocklington_cert 1527703 23147 66 2 [(293, 1), (79, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_293
  · exact pr_79
private theorem pr_cert_56 : Nat.Prime 9166219 := by
  refine pocklington_cert 9166219 1527703 6 2 [(1527703, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_55
private theorem pr_cert_57 : Nat.Prime 6489488453170631 := by
  refine pocklington_cert 6489488453170631 720253990363 9010 2 [(9166219, 1), (78577, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_56
  · exact pr_78577
private theorem pr_cert_58 : Nat.Prime 36450568206770608791178096385783 := by
  refine pocklington_cert 36450568206770608791178096385783 6489488453170631 5616863096344922 3 [(6489488453170631, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_57
private theorem pr_cert_59 : Nat.Prime 5494301 := by
  refine pocklington_cert 5494301 7849 700 2 [(167, 1), (47, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_167
  · exact pr_47
private theorem pr_cert_60 : Nat.Prime 472509887 := by
  refine pocklington_cert 472509887 5494301 86 2 [(5494301, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_59
private theorem pr_cert_61 : Nat.Prime 32039950417697 := by
  refine pocklington_cert 32039950417697 472509887 67808 2 [(472509887, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_60
private theorem pr_cert_62 : Nat.Prime 3411165361170528803 := by
  refine pocklington_cert 3411165361170528803 32039950417697 106466 2 [(32039950417697, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_61
private theorem pr_cert_63 : Nat.Prime 4304533 := by
  refine pocklington_cert 4304533 358711 12 2 [(358711, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_358711
private theorem pr_cert_64 : Nat.Prime 17218133 := by
  refine pocklington_cert 17218133 4304533 4 2 [(4304533, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_63
private theorem pr_cert_65 : Nat.Prime 19419815666711 := by
  refine pocklington_cert 19419815666711 17218133 1127870 2 [(17218133, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_64
private theorem pr_cert_66 : Nat.Prime 3091013220039056449 := by
  refine pocklington_cert 3091013220039056449 19419815666711 159168 2 [(19419815666711, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_65
private theorem pr_cert_67 : Nat.Prime 6874301617534827509350575768454356245025403 := by
  refine pocklington_cert 6874301617534827509350575768454356245025403 10543957227117407210422898998497400547 651966 3 [(3411165361170528803, 1), (3091013220039056449, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_62
  · exact pr_cert_66
private theorem pr_cert_68 : Nat.Prime 552961433 := by
  refine pocklington_cert 552961433 611683 904 2 [(1277, 1), (479, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1277
  · exact pr_479
private theorem pr_cert_69 : Nat.Prime 7097723 := by
  refine pocklington_cert 7097723 3548861 2 2 [(2377, 1), (1493, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2377
  · exact pr_1493
private theorem pr_cert_70 : Nat.Prime 24603082194092131329416447 := by
  refine pocklington_cert 24603082194092131329416447 3924767081117059 6268673194 2 [(552961433, 1), (7097723, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_68
  · exact pr_cert_69
private theorem pr_cert_71 : Nat.Prime 5363471918312084629812785447 := by
  refine pocklington_cert 5363471918312084629812785447 24603082194092131329416447 218 2 [(24603082194092131329416447, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_70
private theorem pr_cert_72 : Nat.Prime 29061797 := by
  refine pocklington_cert 29061797 38039 764 2 [(38039, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_38039
private theorem pr_cert_73 : Nat.Prime 17088336637 := by
  refine pocklington_cert 17088336637 29061797 588 2 [(29061797, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_72
private theorem pr_cert_74 : Nat.Prime 12249233 := by
  refine pocklington_cert 12249233 765577 16 2 [(765577, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_765577
private theorem pr_cert_75 : Nat.Prime 645958486613366513207 := by
  refine pocklington_cert 645958486613366513207 209319017049049421 3086 2 [(17088336637, 1), (12249233, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_73
  · exact pr_cert_74
private theorem pr_cert_76 : Nat.Prime 25811221179243952186920238827413131290368483933428434308863 := by
  refine pocklington_cert 25811221179243952186920238827413131290368483933428434308863 3464580203346163932196480233026718812814782898529 7450028478 3 [(5363471918312084629812785447, 1), (645958486613366513207, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_71
  · exact pr_cert_75
private theorem pr_cert_77 : Nat.Prime 74684021 := by
  refine pocklington_cert 74684021 3734201 20 2 [(4327, 1), (863, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_4327
  · exact pr_863
private theorem pr_cert_78 : Nat.Prime 192605609117741 := by
  refine pocklington_cert 192605609117741 74684021 2578940 2 [(74684021, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_77
private theorem pr_cert_79 : Nat.Prime 1998559 := by
  refine pocklington_cert 1998559 111031 18 2 [(111031, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_111031
private theorem pr_cert_80 : Nat.Prime 415629265040157301061355035794457 := by
  refine pocklington_cert 415629265040157301061355035794457 384933673552743335219 1079742546824 2 [(192605609117741, 1), (1998559, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_78
  · exact pr_cert_79
private theorem pr_cert_81 : Nat.Prime 1303254116461108697268759335821585860897008415946720083246259 := by
  refine pocklington_cert 1303254116461108697268759335821585860897008415946720083246259 415629265040157301061355035794457 3135616825093369660604708994 3 [(415629265040157301061355035794457, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_80
private theorem pr_cert_82 : Nat.Prime 7593961 := by
  refine pocklington_cert 7593961 63283 120 3 [(523, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_523
  · exact pr_11
private theorem pr_cert_83 : Nat.Prime 75824014993 := by
  refine pocklington_cert 75824014993 4040069 18768 3 [(193, 1), (173, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_193
  · exact pr_173
  · exact pr_11
private theorem pr_cert_84 : Nat.Prime 1251841 := by
  refine pocklington_cert 1251841 83456 15 7 [(2, 9), (163, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2
  · exact pr_163
private theorem pr_cert_85 : Nat.Prime 19488182484739 := by
  refine pocklington_cert 19488182484739 654712843 29766 3 [(1251841, 1), (523, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_84
  · exact pr_523
private theorem pr_cert_86 : Nat.Prime 1280789 := by
  refine pocklington_cert 1280789 3301 388 2 [(3301, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_3301
private theorem pr_cert_87 : Nat.Prime 192118351 := by
  refine pocklington_cert 192118351 1280789 150 2 [(1280789, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_86
private theorem pr_cert_88 : Nat.Prime 521024967913 := by
  refine pocklington_cert 521024967913 192118351 2712 2 [(192118351, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_87
private theorem pr_cert_89 : Nat.Prime 2175164223297481396248733 := by
  refine pocklington_cert 2175164223297481396248733 17746631432084693 122567724 2 [(521024967913, 1), (34061, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_88
  · exact pr_34061
private theorem pr_cert_90 : Nat.Prime 11054184582797800455736061107 := by
  refine pocklington_cert 11054184582797800455736061107 2175164223297481396248733 5082 3 [(2175164223297481396248733, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_89
private theorem pr_cert_91 : Nat.Prime 154826229713 := by
  refine pocklington_cert 154826229713 125670641 1232 2 [(190699, 1), (659, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_190699
  · exact pr_659
private theorem pr_cert_92 : Nat.Prime 309652459427 := by
  refine pocklington_cert 309652459427 154826229713 2 2 [(154826229713, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_91
private theorem pr_cert_93 : Nat.Prime 273399736511044418098908817 := by
  refine pocklington_cert 273399736511044418098908817 23528322824641741 11620026576 2 [(309652459427, 1), (75983, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_92
  · exact pr_75983
private theorem pr_cert_94 : Nat.Prime 1786393878363164227858270210279 := by
  refine pocklington_cert 1786393878363164227858270210279 273399736511044418098908817 6534 3 [(273399736511044418098908817, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_93
private theorem pr_cert_95 : Nat.Prime 1168967123 := by
  refine pocklington_cert 1168967123 15796853 74 2 [(8443, 1), (1871, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_8443
  · exact pr_1871
private theorem pr_cert_96 : Nat.Prime 58448356151 := by
  refine pocklington_cert 58448356151 1168967123 50 2 [(1168967123, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_95
private theorem pr_cert_97 : Nat.Prime 1697499826637332231 := by
  refine pocklington_cert 1697499826637332231 58448356151 29042730 2 [(58448356151, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_96
private theorem pr_cert_98 : Nat.Prime 335969960117979661431004109 := by
  refine pocklington_cert 335969960117979661431004109 1697499826637332231 197920468 2 [(1697499826637332231, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_97
private theorem pr_cert_99 : Nat.Prime 335694389427634954071771421573041823051433281 := by
  refine pocklington_cert 335694389427634954071771421573041823051433281 335969960117979661431004109 999179775804217920 3 [(335969960117979661431004109, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_98
private theorem pr_cert_100 : Nat.Prime 5909039 := by
  refine pocklington_cert 5909039 155501 38 2 [(155501, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_155501
private theorem pr_cert_101 : Nat.Prime 709084681 := by
  refine pocklington_cert 709084681 5909039 120 2 [(5909039, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_100
private theorem pr_cert_102 : Nat.Prime 458068703927 := by
  refine pocklington_cert 458068703927 709084681 646 2 [(709084681, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_101
private theorem pr_cert_103 : Nat.Prime 264763710869807 := by
  refine pocklington_cert 264763710869807 458068703927 578 2 [(458068703927, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_102
private theorem pr_cert_104 : Nat.Prime 523173092678738633 := by
  refine pocklington_cert 523173092678738633 264763710869807 1976 2 [(264763710869807, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_103
private theorem pr_cert_105 : Nat.Prime 36539897743304869818869519 := by
  refine pocklington_cert 36539897743304869818869519 523173092678738633 69842846 2 [(523173092678738633, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_104
private theorem pr_cert_106 : Nat.Prime 39699266645852731908271396177298928124355765422009 := by
  refine pocklington_cert 39699266645852731908271396177298928124355765422009 36539897743304869818869519 1086463539792657102994632 3 [(36539897743304869818869519, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_105
private theorem pr_cert_107 : Nat.Prime 2298041 := by
  refine pocklington_cert 2298041 57451 40 3 [(787, 1), (73, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_787
  · exact pr_73
private theorem pr_cert_108 : Nat.Prime 581874971 := by
  refine pocklington_cert 581874971 797089 730 5 [(5077, 1), (157, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_5077
  · exact pr_157
private theorem pr_cert_109 : Nat.Prime 105465631 := by
  refine pocklington_cert 105465631 13367 7890 2 [(13367, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_13367
private theorem pr_cert_110 : Nat.Prime 9361973132609 := by
  refine pocklington_cert 9361973132609 105465631 88768 3 [(105465631, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_109
private theorem pr_cert_111 : Nat.Prime 30357841 := by
  refine pocklington_cert 30357841 126491 240 2 [(126491, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_126491
private theorem pr_cert_112 : Nat.Prime 1578607733 := by
  refine pocklington_cert 1578607733 30357841 52 2 [(30357841, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_111
private theorem pr_cert_113 : Nat.Prime 13828603741081 := by
  refine pocklington_cert 13828603741081 1578607733 8760 3 [(1578607733, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_112
private theorem pr_cert_114 : Nat.Prime 8227451 := by
  refine pocklington_cert 8227451 53425 154 2 [(2137, 1), (5, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2137
  · exact pr_5
private theorem pr_cert_115 : Nat.Prime 65819609 := by
  refine pocklington_cert 65819609 8227451 8 2 [(8227451, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_114
private theorem pr_cert_116 : Nat.Prime 82595052745831 := by
  refine pocklington_cert 82595052745831 65819609 1254870 3 [(65819609, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_115
private theorem pr_cert_117 : Nat.Prime 408485041 := by
  refine pocklington_cert 408485041 1702021 240 2 [(2647, 1), (643, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2647
  · exact pr_643
private theorem pr_cert_118 : Nat.Prime 1795918038741070627 := by
  refine pocklington_cert 1795918038741070627 5055819352457 355218 3 [(408485041, 1), (12377, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_117
  · exact pr_12377
private theorem pr_cert_119 : Nat.Prime 6276733 := by
  refine pocklington_cert 6276733 6793 924 2 [(6793, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_6793
private theorem pr_cert_120 : Nat.Prime 25106933 := by
  refine pocklington_cert 25106933 6276733 4 2 [(6276733, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_119
private theorem pr_cert_121 : Nat.Prime 4251671312269637715505853 := by
  refine pocklington_cert 4251671312269637715505853 20336093179403471 209070212 2 [(25106933, 1), (47431, 1), (17077, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_cert_120
  · exact pr_47431
  · exact pr_17077
private theorem pr_cert_122 : Nat.Prime 498386055746534779273231850742131 := by
  refine pocklington_cert 498386055746534779273231850742131 4251671312269637715505853 117221210 3 [(4251671312269637715505853, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_121
private theorem pr_cert_123 : Nat.Prime 31813549 := by
  refine pocklington_cert 31813549 203933 156 2 [(4339, 1), (47, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_4339
  · exact pr_47
private theorem pr_cert_124 : Nat.Prime 514204685098595137 := by
  refine pocklington_cert 514204685098595137 46161459599 11139264 2 [(31813549, 1), (1451, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_123
  · exact pr_1451
private theorem pr_cert_125 : Nat.Prime 51512957 := by
  refine pocklington_cert 51512957 7457 6908 2 [(7457, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_7457
private theorem pr_cert_126 : Nat.Prime 37549619152288769 := by
  refine pocklington_cert 37549619152288769 5238507136201 7168 2 [(51512957, 1), (101693, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_125
  · exact pr_101693
private theorem pr_cert_127 : Nat.Prime 2494425222574733214339278396950946967011483971 := by
  refine pocklington_cert 2494425222574733214339278396950946967011483971 19308190091774823337300500043116353 129190007490 3 [(514204685098595137, 1), (37549619152288769, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_124
  · exact pr_cert_126
private theorem pr_cert_128 : Nat.Prime 27428947519 := by
  refine pocklington_cert 27428947519 653070179 42 2 [(28403, 1), (22993, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_28403
  · exact pr_22993
private theorem pr_cert_129 : Nat.Prime 4608063183193 := by
  refine pocklington_cert 4608063183193 27428947519 168 2 [(27428947519, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_128
private theorem pr_cert_130 : Nat.Prime 433157939220143 := by
  refine pocklington_cert 433157939220143 4608063183193 94 2 [(4608063183193, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_129
private theorem pr_cert_131 : Nat.Prime 28922629 := by
  refine pocklington_cert 28922629 11873 2436 2 [(383, 1), (31, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_383
  · exact pr_31
private theorem pr_cert_132 : Nat.Prime 4596615581713 := by
  refine pocklington_cert 4596615581713 28922629 158928 2 [(28922629, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_131
private theorem pr_cert_133 : Nat.Prime 503225129305910332749845610609547896473 := by
  refine pocklington_cert 503225129305910332749845610609547896473 1991060532762001913512044959 252742255208 2 [(433157939220143, 1), (4596615581713, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_130
  · exact pr_cert_132
private theorem pr_cert_134 : Nat.Prime 25651395262318407934919734781737797067431285390452848441 := by
  refine pocklington_cert 25651395262318407934919734781737797067431285390452848441 503225129305910332749845610609547896473 50973995073932280 3 [(503225129305910332749845610609547896473, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_133
private theorem pr_cert_135 : Nat.Prime 3887047 := by
  refine pocklington_cert 3887047 9389 414 3 [(229, 1), (41, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_229
  · exact pr_41
private theorem pr_cert_136 : Nat.Prime 164511353 := by
  refine pocklington_cert 164511353 501559 328 3 [(8501, 1), (59, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_8501
  · exact pr_59
private theorem pr_cert_137 : Nat.Prime 2991673 := by
  refine pocklington_cert 2991673 41551 72 2 [(1123, 1), (37, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1123
  · exact pr_37
private theorem pr_cert_138 : Nat.Prime 8831418697 := by
  refine pocklington_cert 8831418697 2991673 2952 3 [(2991673, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_137
private theorem pr_cert_139 : Nat.Prime 18684251 := by
  refine pocklington_cert 18684251 5749 3250 2 [(5749, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_5749
private theorem pr_cert_140 : Nat.Prime 112105507 := by
  refine pocklington_cert 112105507 18684251 6 2 [(18684251, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_139
private theorem pr_cert_141 : Nat.Prime 11883183743 := by
  refine pocklington_cert 11883183743 112105507 106 2 [(112105507, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_140
private theorem pr_cert_142 : Nat.Prime 26309368807003 := by
  refine pocklington_cert 26309368807003 11883183743 2214 3 [(11883183743, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_141
private theorem pr_cert_143 : Nat.Prime 1031529431 := by
  refine pocklington_cert 1031529431 523619 1970 2 [(883, 1), (593, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_883
  · exact pr_593
private theorem pr_cert_144 : Nat.Prime 2063058863 := by
  refine pocklington_cert 2063058863 1031529431 2 2 [(1031529431, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_143
private theorem pr_cert_145 : Nat.Prime 6376386802464073 := by
  refine pocklington_cert 6376386802464073 2063058863 3090744 3 [(2063058863, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_144
private theorem pr_cert_146 : Nat.Prime 252997352221 := by
  refine pocklington_cert 252997352221 12082013 20940 2 [(16619, 1), (727, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_16619
  · exact pr_727
private theorem pr_cert_147 : Nat.Prime 13194317913029593 := by
  refine pocklington_cert 13194317913029593 252997352221 52152 3 [(252997352221, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_146
private theorem pr_cert_148 : Nat.Prime 24721057583 := by
  refine pocklington_cert 24721057583 950809907 26 2 [(155539, 1), (6113, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_155539
  · exact pr_6113
private theorem pr_cert_149 : Nat.Prime 177722253954175633 := by
  refine pocklington_cert 177722253954175633 24721057583 7189104 3 [(24721057583, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_148
private theorem pr_cert_150 : Nat.Prime 22176943 := by
  refine pocklington_cert 22176943 217421 102 2 [(217421, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_217421
private theorem pr_cert_151 : Nat.Prime 521336009647589537 := by
  refine pocklington_cert 521336009647589537 855165099023 609632 2 [(22176943, 1), (38561, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_150
  · exact pr_38561
private theorem pr_cert_152 : Nat.Prime 608155799603643564302397815759177 := by
  refine pocklington_cert 608155799603643564302397815759177 521336009647589537 1166533269042248 2 [(521336009647589537, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_151
private theorem pr_cert_153 : Nat.Prime 52210106066211645179994522009574348903823 := by
  refine pocklington_cert 52210106066211645179994522009574348903823 608155799603643564302397815759177 85849886 2 [(608155799603643564302397815759177, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_152
private theorem pr_cert_154 : Nat.Prime 23365041083799063007245010292408927930007906086731 := by
  refine pocklington_cert 23365041083799063007245010292408927930007906086731 52210106066211645179994522009574348903823 447519510 3 [(52210106066211645179994522009574348903823, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_153
private theorem pr_cert_155 : Nat.Prime 1208651 := by
  refine pocklington_cert 1208651 26275 46 5 [(1051, 1), (5, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1051
  · exact pr_5
private theorem pr_cert_156 : Nat.Prime 16181419589 := by
  refine pocklington_cert 16181419589 1208651 13388 2 [(1208651, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_155
private theorem pr_cert_157 : Nat.Prime 1165062210409 := by
  refine pocklington_cert 1165062210409 16181419589 72 2 [(16181419589, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_156
private theorem pr_cert_158 : Nat.Prime 228304117 := by
  refine pocklington_cert 228304117 25469 8964 2 [(25469, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_25469
private theorem pr_cert_159 : Nat.Prime 16985183203497758195048152288243 := by
  refine pocklington_cert 16985183203497758195048152288243 265988499197494953853 63856833114 2 [(1165062210409, 1), (228304117, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_157
  · exact pr_cert_158
private theorem pr_cert_160 : Nat.Prime 41146705685904763761744827993804412128318493287719459 := by
  refine pocklington_cert 41146705685904763761744827993804412128318493287719459 16985183203497758195048152288243 2422505850712956930006 2 [(16985183203497758195048152288243, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_159
private theorem pr_cert_161 : Nat.Prime 242930150369581725249341464475421249205592384370695685937 := by
  refine pocklington_cert 242930150369581725249341464475421249205592384370695685937 41146705685904763761744827993804412128318493287719459 5904 3 [(41146705685904763761744827993804412128318493287719459, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_160
private theorem pr_cert_162 : Nat.Prime 20394401 := by
  refine pocklington_cert 20394401 62752 325 3 [(53, 1), (37, 1), (2, 5)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_53
  · exact pr_37
  · exact pr_2
private theorem pr_cert_163 : Nat.Prime 12279919 := by
  refine pocklington_cert 12279919 3701 3318 2 [(3701, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_3701
private theorem pr_cert_164 : Nat.Prime 63781899287 := by
  refine pocklington_cert 63781899287 12279919 5194 3 [(12279919, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_163
private theorem pr_cert_165 : Nat.Prime 67254877 := by
  refine pocklington_cert 67254877 143707 468 2 [(1097, 1), (131, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_1097
  · exact pr_131
private theorem pr_cert_166 : Nat.Prime 28059810762433 := by
  refine pocklington_cert 28059810762433 67254877 417216 3 [(67254877, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_165
private theorem pr_cert_167 : Nat.Prime 18351945672220987 := by
  refine pocklington_cert 18351945672220987 619550623 29621382 3 [(88799, 1), (6977, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_88799
  · exact pr_6977
private theorem pr_cert_168 : Nat.Prime 3640032973 := by
  refine pocklington_cert 3640032973 822049 4428 2 [(822049, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_822049
private theorem pr_cert_169 : Nat.Prime 2165543 := by
  refine pocklington_cert 2165543 47077 46 2 [(263, 1), (179, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_263
  · exact pr_179
private theorem pr_cert_170 : Nat.Prime 204712366597949333831 := by
  refine pocklington_cert 204712366597949333831 7882647924449339 25970 3 [(3640032973, 1), (2165543, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_168
  · exact pr_cert_169
private theorem pr_cert_171 : Nat.Prime 36241921 := by
  refine pocklington_cert 36241921 61952 585 19 [(2, 9), (11, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_2
  · exact pr_11
private theorem pr_cert_172 : Nat.Prime 111552632839 := by
  refine pocklington_cert 111552632839 36241921 3078 2 [(36241921, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_171
private theorem pr_cert_173 : Nat.Prime 1085615419531664999023 := by
  refine pocklington_cert 1085615419531664999023 111552632839 9731867298 2 [(111552632839, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_172
private theorem pr_cert_174 : Nat.Prime 10471846336802440580575859 := by
  refine pocklington_cert 10471846336802440580575859 1085615419531664999023 9646 3 [(1085615419531664999023, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_173
private theorem pr_cert_175 : Nat.Prime 1634027 := by
  refine pocklington_cert 1634027 817013 2 2 [(817013, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_817013
private theorem pr_cert_176 : Nat.Prime 1058849497 := by
  refine pocklington_cert 1058849497 1634027 648 2 [(1634027, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_175
private theorem pr_cert_177 : Nat.Prime 2237561 := by
  refine pocklington_cert 2237561 55939 40 2 [(331, 1), (13, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_331
  · exact pr_13
private theorem pr_cert_178 : Nat.Prime 8974682405483622797 := by
  refine pocklington_cert 8974682405483622797 2369240339356817 3788 2 [(1058849497, 1), (2237561, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_176
  · exact pr_cert_177
private theorem pr_cert_179 : Nat.Prime 125645553676770719159 := by
  refine pocklington_cert 125645553676770719159 8974682405483622797 14 2 [(8974682405483622797, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_178
private theorem pr_cert_180 : Nat.Prime 90338901802490793533882683 := by
  refine pocklington_cert 90338901802490793533882683 125645553676770719159 718998 3 [(125645553676770719159, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_179
private theorem pr_cert_181 : Nat.Prime 20655101 := by
  refine pocklington_cert 20655101 206551 100 2 [(206551, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_206551
private theorem pr_cert_182 : Nat.Prime 2272061111 := by
  refine pocklington_cert 2272061111 20655101 110 2 [(20655101, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_181
private theorem pr_cert_183 : Nat.Prime 7024793 := by
  refine pocklington_cert 7024793 878099 8 2 [(878099, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_878099
private theorem pr_cert_184 : Nat.Prime 715302895574501987260955609 := by
  refine pocklington_cert 715302895574501987260955609 15960758988125023 44816345896 3 [(2272061111, 1), (7024793, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_182
  · exact pr_cert_183
private theorem pr_cert_185 : Nat.Prime 3375036023 := by
  refine pocklington_cert 3375036023 206021 16382 2 [(206021, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_206021
private theorem pr_cert_186 : Nat.Prime 6122315345723 := by
  refine pocklington_cert 6122315345723 3375036023 1814 2 [(3375036023, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_185
private theorem pr_cert_187 : Nat.Prime 136543543 := by
  refine pocklington_cert 136543543 21209 6438 2 [(167, 1), (127, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_167
  · exact pr_127
private theorem pr_cert_188 : Nat.Prime 546174173 := by
  refine pocklington_cert 546174173 136543543 4 2 [(136543543, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_187
private theorem pr_cert_189 : Nat.Prime 228993573237671573137856500764241 := by
  refine pocklington_cert 228993573237671573137856500764241 3343850520795468612079 68482000560 2 [(6122315345723, 1), (546174173, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pr_cert_186
  · exact pr_cert_188
private theorem pr_cert_190 : Nat.Prime 145980337155634444285232523876979318451464756266456641329 := by
  refine pocklington_cert 145980337155634444285232523876979318451464756266456641329 228993573237671573137856500764241 637486611923916302991408 3 [(228993573237671573137856500764241, 1)]
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact pr_cert_189

private theorem case_351 :
    (∏ p ∈ (2 ^ (2 * 351) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 351) - 1).factorization p * 351).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 351 + 1) ≠ 1 := by
  refine filter_false_pairs 351 (by decide) [(3, 4), (7, 1), (19, 1), (73, 1), (79, 1), (937, 1), (2731, 1), (6553, 1), (8191, 1), (86113, 1), (87211, 1), (121369, 1), (262657, 1), (446473, 1), (22366891, 1), (29121769, 1), (7830118297, 1), (571890896913727, 1), (93715008807883087, 1), (150832426800173710177, 1), (5302306226370307681801, 1), (4247713303224552237738169, 1), (24841125429051585062538961751269988364169, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_7
  · exact pr_19
  · exact pr_73
  · exact pr_79
  · exact pr_937
  · exact pr_2731
  · exact pr_6553
  · exact pr_8191
  · exact pr_86113
  · exact pr_87211
  · exact pr_121369
  · exact pr_262657
  · exact pr_446473
  · exact pr_cert_0
  · exact pr_cert_1
  · exact pr_cert_2
  · exact pr_cert_3
  · exact pr_cert_7
  · exact pr_cert_9
  · exact pr_cert_11
  · exact pr_cert_14
  · exact pr_cert_19

private theorem case_355 :
    (∏ p ∈ (2 ^ (2 * 355) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 355) - 1).factorization p * 355).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 355 + 1) ≠ 1 := by
  refine filter_false_pairs 355 (by decide) [(3, 1), (11, 1), (31, 1), (228479, 1), (48544121, 1), (56409643, 1), (212885833, 1), (121932688511, 1), (13952598148481, 1), (15524635883992211, 1), (182013944029916253984850599290949064721089587458906809918552581277361, 1), (8223125624363292839815514592697905768406610797334099385507174111379292321, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_11
  · exact pr_31
  · exact pr_228479
  · exact pr_cert_20
  · exact pr_cert_21
  · exact pr_cert_22
  · exact pr_cert_24
  · exact pr_cert_27
  · exact pr_cert_29
  · exact pr_cert_34
  · exact pr_cert_39

private theorem case_357 :
    (∏ p ∈ (2 ^ (2 * 357) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 357) - 1).factorization p * 357).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 357 + 1) ≠ 1 := by
  refine filter_false_pairs 357 (by decide) [(3, 2), (7, 2), (43, 1), (103, 1), (127, 1), (239, 1), (307, 1), (337, 1), (2143, 1), (2857, 1), (4999, 1), (5419, 1), (6529, 1), (11119, 1), (20231, 1), (43691, 1), (131071, 1), (428401, 1), (823679683, 1), (62983048367, 1), (131105292137, 1), (143162553165560959297, 1), (245262248913715001137177, 1), (8889432124593512497963252165417, 1), (11075231221618592513745760466207434363249588723425331, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_7
  · exact pr_43
  · exact pr_103
  · exact pr_127
  · exact pr_239
  · exact pr_307
  · exact pr_337
  · exact pr_2143
  · exact pr_2857
  · exact pr_4999
  · exact pr_5419
  · exact pr_6529
  · exact pr_11119
  · exact pr_20231
  · exact pr_43691
  · exact pr_131071
  · exact pr_428401
  · exact pr_cert_41
  · exact pr_cert_42
  · exact pr_cert_43
  · exact pr_cert_44
  · exact pr_cert_46
  · exact pr_cert_49
  · exact pr_cert_53

private theorem case_361 :
    (∏ p ∈ (2 ^ (2 * 361) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 361) - 1).factorization p * 361).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 361 + 1) ≠ 1 := by
  refine filter_false_pairs 361 (by decide) [(3, 1), (174763, 1), (524287, 1), (9522401530937, 1), (36450568206770608791178096385783, 1), (6874301617534827509350575768454356245025403, 1), (25811221179243952186920238827413131290368483933428434308863, 1), (1303254116461108697268759335821585860897008415946720083246259, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_174763
  · exact pr_524287
  · exact pr_cert_54
  · exact pr_cert_58
  · exact pr_cert_67
  · exact pr_cert_76
  · exact pr_cert_81

private theorem case_363 :
    (∏ p ∈ (2 ^ (2 * 363) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 363) - 1).factorization p * 363).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 363 + 1) ≠ 1 := by
  refine filter_false_pairs 363 (by decide) [(3, 2), (7, 1), (23, 1), (67, 1), (89, 1), (683, 1), (727, 1), (2179, 1), (8713, 1), (20857, 1), (117371, 1), (599479, 1), (7593961, 1), (75824014993, 1), (19488182484739, 1), (11054184582797800455736061107, 1), (1786393878363164227858270210279, 1), (335694389427634954071771421573041823051433281, 1), (39699266645852731908271396177298928124355765422009, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_7
  · exact pr_23
  · exact pr_67
  · exact pr_89
  · exact pr_683
  · exact pr_727
  · exact pr_2179
  · exact pr_8713
  · exact pr_20857
  · exact pr_117371
  · exact pr_599479
  · exact pr_cert_82
  · exact pr_cert_83
  · exact pr_cert_85
  · exact pr_cert_90
  · exact pr_cert_94
  · exact pr_cert_99
  · exact pr_cert_106

private theorem case_365 :
    (∏ p ∈ (2 ^ (2 * 365) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 365) - 1).factorization p * 365).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 365 + 1) ≠ 1 := by
  refine filter_false_pairs 365 (by decide) [(3, 1), (11, 1), (31, 1), (439, 1), (1753, 1), (8761, 1), (2298041, 1), (581874971, 1), (9361973132609, 1), (13828603741081, 1), (82595052745831, 1), (1795918038741070627, 1), (498386055746534779273231850742131, 1), (2494425222574733214339278396950946967011483971, 1), (25651395262318407934919734781737797067431285390452848441, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_11
  · exact pr_31
  · exact pr_439
  · exact pr_1753
  · exact pr_8761
  · exact pr_cert_107
  · exact pr_cert_108
  · exact pr_cert_110
  · exact pr_cert_113
  · exact pr_cert_116
  · exact pr_cert_118
  · exact pr_cert_122
  · exact pr_cert_127
  · exact pr_cert_134

private theorem case_369 :
    (∏ p ∈ (2 ^ (2 * 369) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 369) - 1).factorization p * 369).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 369 + 1) ≠ 1 := by
  refine filter_false_pairs 369 (by decide) [(3, 3), (7, 1), (19, 1), (73, 1), (83, 1), (739, 1), (13367, 1), (18451, 1), (165313, 1), (174907, 1), (3887047, 1), (164511353, 1), (8831418697, 1), (26309368807003, 1), (6376386802464073, 1), (13194317913029593, 1), (177722253954175633, 1), (23365041083799063007245010292408927930007906086731, 1), (242930150369581725249341464475421249205592384370695685937, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_7
  · exact pr_19
  · exact pr_73
  · exact pr_83
  · exact pr_739
  · exact pr_13367
  · exact pr_18451
  · exact pr_165313
  · exact pr_174907
  · exact pr_cert_135
  · exact pr_cert_136
  · exact pr_cert_138
  · exact pr_cert_142
  · exact pr_cert_145
  · exact pr_cert_147
  · exact pr_cert_149
  · exact pr_cert_154
  · exact pr_cert_161

private theorem case_371 :
    (∏ p ∈ (2 ^ (2 * 371) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * 371) - 1).factorization p * 371).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * 371 + 1) ≠ 1 := by
  refine filter_false_pairs 371 (by decide) [(3, 1), (43, 1), (107, 1), (127, 1), (743, 1), (2969, 1), (6361, 1), (69431, 1), (20394401, 1), (63781899287, 1), (28059810762433, 1), (18351945672220987, 1), (204712366597949333831, 1), (10471846336802440580575859, 1), (90338901802490793533882683, 1), (715302895574501987260955609, 1), (145980337155634444285232523876979318451464756266456641329, 1)] (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_3
  · exact pr_43
  · exact pr_107
  · exact pr_127
  · exact pr_743
  · exact pr_2969
  · exact pr_6361
  · exact pr_69431
  · exact pr_cert_162
  · exact pr_cert_164
  · exact pr_cert_166
  · exact pr_cert_167
  · exact pr_cert_170
  · exact pr_cert_174
  · exact pr_cert_180
  · exact pr_cert_184
  · exact pr_cert_190

theorem h1_proof :
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro t h1 h2 hodd hnp
  dsimp only
  intro hfilt
  have ht : t = 351 ∨ t = 355 ∨ t = 357 ∨ t = 361 ∨ t = 363 ∨ t = 365 ∨ t = 369 ∨ t = 371 := by
    rcases hodd with ⟨k, rfl⟩
    have hk1 : 175 ≤ k := by omega
    have hk2 : k ≤ 186 := by omega
    interval_cases k
    all_goals first | omega | (exfalso; apply hnp; norm_num)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (case_351 hfilt).elim
  · exact (case_355 hfilt).elim
  · exact (case_357 hfilt).elim
  · exact (case_361 hfilt).elim
  · exact (case_363 hfilt).elim
  · exact (case_365 hfilt).elim
  · exact (case_369 hfilt).elim
  · exact (case_371 hfilt).elim

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1.h1_proof
