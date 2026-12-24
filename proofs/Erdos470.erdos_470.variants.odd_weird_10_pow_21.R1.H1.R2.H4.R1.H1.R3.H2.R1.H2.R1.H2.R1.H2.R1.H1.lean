import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of connective hypothesis H1 for `3^1 * 7 * 13` with 10 distinct odd prime factors and `n < 10^21`.

1. Unpack the 10 sorted prime factors of `n` as `3, 7, 13, p4 < p5 < p6 < p7 < p8 < p9 < p10`
   with `v_3(n) = 1` (since `3 | n` and `9 nmid n`).
2. Dispatch all cases except `(p4, p5, p6, p7) = (17, 23, 29, 31)` with `(e3 = 1) ∨ (e3 = 2 ∧ p8 < 45) ∨ (3 ≤ e3)`
   directly to the six `closes` hypotheses `h1..h6`.
3. For all remaining cases `(3^1, 7, 13, 17, 23, 29, 31, p8, p9, p10)`:
   - Bitmask DP + greedy extension proves `Covers 106743 20 86773`, lifted via `mul_lift_iter`
     (`7, 13, 17, 23`) and `lift_prime_pow` (`29, 31, p8, p9, p10`, using AM-GM `3676 ≤ p8 * p9`
     from `sigma(d9) < 2 * d9`) to cover all excesses `E = sigma(n) - 2 * n ≥ 20`.
   - For `E < 20`: `4 | sigma(3) | sigma(n)` and `Odd n` give `E % 4 = 2`, so `E ∈ {2, 6, 10, 14, 18}`.
     - `E ∈ {10, 14, 18}` are 2-divisor sums (`3 + 7`, `1 + 13`, `1 + 17`).
     - If `e3 = 1`, then `7 | sigma(13) = 14` forces `7 | E`, leaving only `E = 14`.
     - `E = 2` is impossible (for `e3 = 2`, `3 | 183`; for `e3 ≥ 3`, `3, 7 nmid sigma(n)` forces
       `e3 ≥ 4, e4 ≥ 2, e5 ≥ 4, e6 ≥ 2`, giving `n > 10^21`).
     - `E = 6` splits into Case A (`e3 = 2, p8 ∈ {37, 41, 43}`) and Case B (`e3 ≥ 4`, since
       `7 | powSum 13 3 = 2380`), both ruled out by tiny certified `decide +kernel` scans with
       O(1) unique `p10 = B / k + 1` elimination for `e10 ≥ 2`.
-/

namespace Erdos470Conn3_7_13

open ArithmeticFunction Finset

private abbrev LIM : ℕ := 1000000000000000000000
private abbrev M5 : ℕ := 106743

/- ### Part 1: Basic powSum, sigma, deficiency, and pseudoperfectness -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_ge_one_add (p e : ℕ) (he : 1 ≤ e) : p + 1 ≤ powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range]
    have h0 : 0 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    simp at hle
    omega

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma powSum_mono_ratio (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    powSum p a * p ^ b ≤ powSum p b * p ^ a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 := ih hak
      calc powSum p a * p ^ (k + 1) = (powSum p a * p ^ k) * p := by ring
        _ ≤ (powSum p k * p ^ a) * p := Nat.mul_le_mul_right p h1
        _ = (powSum p k * p) * p ^ a := by ring
        _ ≤ (powSum p k * p + 1) * p ^ a := Nat.mul_le_mul_right (p ^ a) (Nat.le_succ _)
        _ = powSum p (k + 1) * p ^ a := by rw [powSum]

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) : sigma 1 d < 2 * d := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hd0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

/- ### Part 2: Bitmask DP + greedy extension for M5 = 106743 on [20, 86773] -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def CoversList (ds : List ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ ds.toFinset, T.sum id = t

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def greedyCheck (L : ℕ) : ℕ → List ℕ → ℕ → Bool
  | U, [], target => U == target
  | U, d :: ds, target =>
    decide (d ≤ U - L + 1) && greedyCheck L (U + d) ds target

private lemma greedyCheck_sound {L : ℕ} :
    ∀ (rest acc : List ℕ) (U target : ℕ),
      L ≤ U →
      (∀ d ∈ rest, d ∉ acc) → rest.Nodup →
      CoversList acc L U →
      greedyCheck L U rest target = true →
      CoversList (acc ++ rest) L target
  | [], acc, U, target, _, _, _, hcov, hchk => by
    simp only [greedyCheck, beq_iff_eq] at hchk
    subst hchk
    simpa using hcov
  | d :: ds, acc, U, target, hLU, hdisj, hnd, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [greedyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ acc := hdisj d (by simp)
    have hcov' : CoversList (d :: acc) L (U + d) := by
      intro t hL hU
      by_cases hle : t ≤ U
      · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
        exact ⟨T, hTsub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hTsum⟩
      · rcases hcov (t - d) (by omega) (by omega) with ⟨T, hTsub, hTsum⟩
        have hd_not_T : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hTsub hm))
        refine ⟨insert d T, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
        · rw [Finset.sum_insert hd_not_T, id_eq, hTsum]; omega
    have hdisj' : ∀ x ∈ ds, x ∉ d :: acc := by
      intro x hx hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hm
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hm
    have hres := greedyCheck_sound ds (d :: acc) (U + d) target (by omega) hdisj' hnd.2 hcov' hchk.2
    intro t hL hU
    rcases hres t hL hU with ⟨T, hTsub, hTsum⟩
    refine ⟨T, hTsub.trans ?_, hTsum⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (rfl | hx1) | hx2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx1
    · exact Or.inr (Or.inr hx2)

private def divs8 : List ℕ :=
  [1, 3, 7, 13, 17, 21, 23, 39]

private def divs23 : List ℕ :=
  [51, 69, 91, 119, 161, 221, 273, 299, 357, 391, 483, 663, 897, 1173, 1547,
   2093, 2737, 4641, 5083, 6279, 8211, 15249, 35581]

private def checkDivs8 : Bool :=
  let b := ssBits divs8
  (List.range 105).all fun t =>
    if 20 ≤ t then b.testBit t else true

private lemma checkDivs8_ok : checkDivs8 = true := by decide +kernel
private lemma divs8_nodup : divs8.Nodup := by decide
private lemma divs23_nodup : divs23.Nodup := by decide
private lemma divs23_disj : ∀ d ∈ divs23, d ∉ divs8 := by decide
private lemma all_divs_dvd_M5 : ∀ d ∈ divs8 ++ divs23, d ∣ M5 := by decide
private lemma greedy23_ok : greedyCheck 20 104 divs23 86773 = true := by decide +kernel

private lemma base_covers_M5 : Covers M5 20 86773 := by
  have hcov8 : CoversList divs8 20 104 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp checkDivs8_ok t (List.mem_range.mpr (by omega))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound divs8 divs8_nodup t h1
  have hcovAll := greedyCheck_sound divs23 divs8 104 86773 (by decide) divs23_disj divs23_nodup hcov8 greedy23_ok
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M5 d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: ResCovers, mul_lift_iter, lift_prime_pow, and covers_n_ge20 -/

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R + 1)).any fun c => c % p == r && b.testBit c

private lemma resCovers_of_check {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hchk : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨c, hc_mem, hc_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
  have hc_le : c ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
  rcases ssBits_sound ds hnd c hc_ok.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨c, hc_le, hc_ok.1, T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma rc_7 : ResCovers (3 * 13 * 17 * 23) 7 42 :=
  resCovers_of_check (ds := [1, 3, 13, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_13 : ResCovers (3 * 7 * 17 * 23) 13 42 :=
  resCovers_of_check (ds := [1, 3, 7, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers (3 * 7 * 13 * 23) 17 42 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 21, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_23 : ResCovers (3 * 7 * 13 * 17) 23 42 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

private lemma p8_mul_p9_ge_3676 {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (he8 : 1 ≤ e8) (hp9 : p9.Prime) (he9 : 1 ≤ e9)
    (hdef9 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
      powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9)) :
    3676 ≤ p8 * p9 := by
  have r2 := powSum_mono_ratio 7 he2
  have r3 := powSum_mono_ratio 13 he3
  have r4 := powSum_mono_ratio 17 he4
  have r5 := powSum_mono_ratio 23 he5
  have r6 := powSum_mono_ratio 29 he6
  have r7 := powSum_mono_ratio 31 he7
  have r8 := powSum_mono_ratio p8 he8
  have r9 := powSum_mono_ratio p9 he9
  simp only [pow_one, powSum, one_mul] at r2 r3 r4 r5 r6 r7 r8 r9
  set P := 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9
  have hPpos : 0 < P := by
    dsimp [P]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e2) (pow_pos (by decide) e3)) (pow_pos (by decide) e4))
      (pow_pos (by decide) e5)) (pow_pos (by decide) e6)) (pow_pos (by decide) e7))
      (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
  have hmul_lo : 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) * P ≤
      (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
       powSum 31 e7 * powSum p8 e8 * powSum p9 e9) * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) := by
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) (Nat.mul_le_mul r4 r5))
      (Nat.mul_le_mul r6 r7)) (Nat.mul_le_mul r8 r9)
    have h4 := Nat.mul_le_mul_left 4 hc
    calc 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) * P
        = 4 * (((((7 + 1) * 7 ^ e2) * ((13 + 1) * 13 ^ e3)) * (((17 + 1) * 17 ^ e4) * ((23 + 1) * 23 ^ e5))) *
            (((29 + 1) * 29 ^ e6) * ((31 + 1) * 31 ^ e7)) *
            (((p8 + 1) * p8 ^ e8) * ((p9 + 1) * p9 ^ e9))) := by dsimp [P]; ring
      _ ≤ 4 * ((((powSum 7 e2 * 7) * (powSum 13 e3 * 13)) * ((powSum 17 e4 * 17) * (powSum 23 e5 * 23))) *
            ((powSum 29 e6 * 29) * (powSum 31 e7 * 31)) *
            ((powSum p8 e8 * p8) * (powSum p9 e9 * p9))) := h4
      _ = (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
           powSum 31 e7 * powSum p8 e8 * powSum p9 e9) * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) := by ring
  have hltP : 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) * P <
      (2 * 3 * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9)) * P := by
    have hdef' : (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
        powSum 31 e7 * powSum p8 e8 * powSum p9 e9) * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) <
        (2 * (3 * P)) * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) :=
      Nat.mul_lt_mul_of_pos_right (by dsimp [P]; linarith)
        (Nat.mul_pos (Nat.mul_pos (by decide) hp8.pos) hp9.pos)
    calc 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) * P
        < (2 * (3 * P)) * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) := lt_of_le_of_lt hmul_lo hdef'
      _ = (2 * 3 * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9)) * P := by ring
  have hlt1 : 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) <
      2 * 3 * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) := Nat.lt_of_mul_lt_mul_right hltP
  have hlin : 8847360 * (p8 + p9) < 291874 * (p8 * p9) := by
    have h1 : 8847360 * (p8 + 1) * (p9 + 1) < 9139234 * (p8 * p9) := by
      have hL : 4 * (8 * 14 * 18 * 24 * 30 * 32 * (p8 + 1) * (p9 + 1)) = 8847360 * (p8 + 1) * (p9 + 1) * 21 := by ring
      have hR : 2 * 3 * (7 * 13 * 17 * 23 * 29 * 31 * p8 * p9) = 9139234 * (p8 * p9) * 21 := by ring
      rw [hL, hR] at hlt1
      exact Nat.lt_of_mul_lt_mul_right hlt1
    have h2 : 8847360 * (p8 * p9) + 8847360 * (p8 + p9) + 8847360 = 8847360 * (p8 + 1) * (p9 + 1) := by ring
    have h3 : 9139234 * (p8 * p9) = 8847360 * (p8 * p9) + 291874 * (p8 * p9) := by ring
    have h1' : 8847360 * (p8 * p9) + 8847360 * (p8 + p9) < 8847360 * (p8 * p9) + 291874 * (p8 * p9) := by
      rw [← h3]
      exact lt_of_le_of_lt (by rw [← h2]; exact Nat.le_add_right _ 8847360) h1
    exact Nat.lt_of_add_lt_add_left h1'
  have hamgm : 4 * (p8 * p9) ≤ (p8 + p9) ^ 2 := by
    have hsq0 : 0 ≤ ((p8 : ℤ) - p9) ^ 2 := sq_nonneg _
    have hid : ((p8 : ℤ) + p9) ^ 2 - 4 * (p8 * p9) = ((p8 : ℤ) - p9) ^ 2 := by ring
    zify; linarith
  have hsq : 4 * 8847360 ^ 2 * (p8 * p9) < 291874 ^ 2 * (p8 * p9) * (p8 * p9) := by
    have h1 : (8847360 * (p8 + p9)) ^ 2 < (291874 * (p8 * p9)) ^ 2 :=
      Nat.pow_lt_pow_left hlin (by decide)
    calc 4 * 8847360 ^ 2 * (p8 * p9) = 8847360 ^ 2 * (4 * (p8 * p9)) := by ring
      _ ≤ 8847360 ^ 2 * (p8 + p9) ^ 2 := Nat.mul_le_mul_left _ hamgm
      _ = (8847360 * (p8 + p9)) ^ 2 := by ring
      _ < (291874 * (p8 * p9)) ^ 2 := h1
      _ = 291874 ^ 2 * (p8 * p9) * (p8 * p9) := by ring
  have hlt_prod : 4 * 8847360 ^ 2 < 291874 ^ 2 * (p8 * p9) := Nat.lt_of_mul_lt_mul_right hsq
  have hnum : 291874 ^ 2 * 3675 < 4 * 8847360 ^ 2 := by norm_num
  have hgt : 291874 ^ 2 * 3675 < 291874 ^ 2 * (p8 * p9) := lt_trans hnum hlt_prod
  have := Nat.lt_of_mul_lt_mul_left hgt
  omega

private lemma covers_n_ge20 {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h37_8 : 37 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h41_9 : 41 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (h89_prod : 3676 ≤ p8 * p9)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM) :
    ∃ SA, 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 ≤ 2 * SA ∧
      Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) 20 SA := by
  set d5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
  set d6 := d5 * 29 ^ e6
  set d7 := d6 * 31 ^ e7
  set d8 := d7 * p8 ^ e8
  set d9 := d8 * p9 ^ e9
  set n := d9 * p10 ^ e10
  have hd6_pos : 0 < d6 := by dsimp [d6, d5]; positivity
  have hd7_pos : 0 < d7 := by dsimp [d7, d6, d5]; positivity
  have hd8_pos : 0 < d8 := Nat.mul_pos hd7_pos (pow_pos hp8.pos e8)
  have hd9_pos : 0 < d9 := Nat.mul_pos hd8_pos (pow_pos hp9.pos e9)
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_base : ∀ p : ℕ, p.Prime → 32 < p → d7.Coprime p := by
    intro p hp h32
    dsimp [d7, d6, d5]
    exact ((((((cop_p 3 p (by decide) hp (by omega)).mul_left
      ((cop_p 7 p (by decide) hp (by omega)).pow_left e2)).mul_left
      ((cop_p 13 p (by decide) hp (by omega)).pow_left e3)).mul_left
      ((cop_p 17 p (by decide) hp (by omega)).pow_left e4)).mul_left
      ((cop_p 23 p (by decide) hp (by omega)).pow_left e5)).mul_left
      ((cop_p 29 p (by decide) hp (by omega)).pow_left e6)).mul_left
      ((cop_p 31 p (by decide) hp (by omega)).pow_left e7)
  have hpow_split : ∀ p e : ℕ, 1 ≤ e → p ^ e = p * p ^ (e - 1) := by
    intro p e he
    calc p ^ e = p ^ (1 + (e - 1)) := by congr 1; omega
      _ = p * p ^ (e - 1) := by ring
  have hcov7 : Covers (3 * 13 * 17 * 23 * 7 ^ e2) 20 (7 ^ (e2 - 1) * 86773) := by
    have hbase : Covers (3 * 13 * 17 * 23 * 7 ^ 1) 20 86773 := by
      have : 3 * 13 * 17 * 23 * 7 ^ 1 = M5 := by decide
      rw [this]; exact base_covers_M5
    have h := mul_lift_iter (by decide : 3 * 13 * 17 * 23 ≠ 0) (by decide : Nat.Prime 7)
      (by decide) rc_7 (by decide) hbase (e2 - 1)
    have h1e : 1 + (e2 - 1) = e2 := by omega
    rwa [h1e] at h
  set U7 := 7 ^ (e2 - 1) * 86773
  have hU7_ge : 86773 ≤ U7 := Nat.le_mul_of_pos_left 86773 (pow_pos (by decide) _)
  have hne13 : 3 * 7 ^ e2 * 17 * 23 ≠ 0 := by positivity
  have hdvd13 : 3 * 7 * 17 * 23 ∣ 3 * 7 ^ e2 * 17 * 23 :=
    ⟨7 ^ (e2 - 1), by rw [hpow_split 7 e2 he2]; ring⟩
  have hcop13 : (3 * 7 ^ e2 * 17 * 23).Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).mul_left
      (by decide)).mul_left (by decide)
  have hcov13 : Covers (3 * 7 ^ e2 * 17 * 23 * 13 ^ e3) 20 (13 ^ (e3 - 1) * U7) := by
    have hbase : Covers (3 * 7 ^ e2 * 17 * 23 * 13 ^ 1) 20 U7 := by
      have : 3 * 7 ^ e2 * 17 * 23 * 13 ^ 1 = 3 * 13 * 17 * 23 * 7 ^ e2 := by ring
      rw [this]; exact hcov7
    have h := mul_lift_iter hne13 (by decide : Nat.Prime 13) hcop13
      (resCovers_mono_dvd hne13 hdvd13 rc_13) (by omega) hbase (e3 - 1)
    have h1e : 1 + (e3 - 1) = e3 := by omega
    rwa [h1e] at h
  set U13 := 13 ^ (e3 - 1) * U7
  have hU13_ge : 86773 ≤ U13 := le_trans hU7_ge (Nat.le_mul_of_pos_left U7 (pow_pos (by decide) _))
  have hne17 : 3 * 7 ^ e2 * 13 ^ e3 * 23 ≠ 0 := by positivity
  have hdvd17 : 3 * 7 * 13 * 23 ∣ 3 * 7 ^ e2 * 13 ^ e3 * 23 :=
    ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1), by rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3]; ring⟩
  have hcop17 : (3 * 7 ^ e2 * 13 ^ e3 * 23).Coprime 17 :=
    (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 17).pow_left e3)).mul_left (by decide)
  have hcov17 : Covers (3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ e4) 20 (17 ^ (e4 - 1) * U13) := by
    have hbase : Covers (3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ 1) 20 U13 := by
      have : 3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ 1 = 3 * 7 ^ e2 * 17 * 23 * 13 ^ e3 := by ring
      rw [this]; exact hcov13
    have h := mul_lift_iter hne17 (by decide : Nat.Prime 17) hcop17
      (resCovers_mono_dvd hne17 hdvd17 rc_17) (by omega) hbase (e4 - 1)
    have h1e : 1 + (e4 - 1) = e4 := by omega
    rwa [h1e] at h
  set U17 := 17 ^ (e4 - 1) * U13
  have hU17_ge : 86773 ≤ U17 := le_trans hU13_ge (Nat.le_mul_of_pos_left U13 (pow_pos (by decide) _))
  have hne23 : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 ≠ 0 := by positivity
  have hdvd23 : 3 * 7 * 13 * 17 ∣ 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 :=
    ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1),
      by rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3, hpow_split 17 e4 he4]; ring⟩
  have hcop23 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime 23 :=
    (((by decide : Nat.Coprime 3 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 23).pow_left e3)).mul_left ((by decide : Nat.Coprime 17 23).pow_left e4)
  have hcov_d5 : Covers d5 20 (23 ^ (e5 - 1) * U17) := by
    have hbase : Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ 1) 20 U17 := by
      have : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ 1 = 3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ e4 := by ring
      rw [this]; exact hcov17
    have h := mul_lift_iter hne23 (by decide : Nat.Prime 23) hcop23
      (resCovers_mono_dvd hne23 hdvd23 rc_23) (by omega) hbase (e5 - 1)
    have h1e : 1 + (e5 - 1) = e5 := by omega
    rwa [h1e] at h
  set SA5 := 23 ^ (e5 - 1) * U17
  have hSA5_ge : 86773 ≤ SA5 := le_trans hU17_ge (Nat.le_mul_of_pos_left U17 (pow_pos (by decide) _))
  have hd5_ne : d5 ≠ 0 := by dsimp [d5]; positivity
  have hcop29 : d5.Coprime 29 :=
    ((((by decide : Nat.Coprime 3 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 29).pow_left e3)).mul_left
      ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e5)
  have hcov6 := lift_prime_pow hd5_ne (by decide : Nat.Prime 29) hcop29 (by decide) (by omega) (by omega) hcov_d5 e6
  set SA6 := SA5 * powSum 29 e6
  have hSA6_ge : 2603190 ≤ SA6 := by
    calc 2603190 = 86773 * 30 := by decide
      _ ≤ SA5 * powSum 29 e6 := Nat.mul_le_mul hSA5_ge (powSum_ge_one_add 29 e6 he6)
  have hcop31 : d6.Coprime 31 :=
    (((((by decide : Nat.Coprime 3 31).mul_left ((by decide : Nat.Coprime 7 31).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 31).pow_left e3)).mul_left
      ((by decide : Nat.Coprime 17 31).pow_left e4)).mul_left
      ((by decide : Nat.Coprime 23 31).pow_left e5)).mul_left ((by decide : Nat.Coprime 29 31).pow_left e6)
  have hcov7' := lift_prime_pow (Nat.ne_of_gt hd6_pos) (by decide : Nat.Prime 31) hcop31
    (by decide) (by omega) (by omega) hcov6 e7
  set SA7 := SA6 * powSum 31 e7
  have hSA7_ge : 83302080 ≤ SA7 := by
    calc 83302080 = 2603190 * 32 := by decide
      _ ≤ SA6 * powSum 31 e7 := Nat.mul_le_mul hSA6_ge (powSum_ge_one_add 31 e7 he7)
  have hd7_ge : 95961957 ≤ d7 := by
    have h1 : 7 * 13 * 17 * 23 * 29 * 31 ≤ 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_self_pow (by omega) 7) (Nat.le_self_pow (by omega) 13))
        (Nat.le_self_pow (by omega) 17)) (Nat.le_self_pow (by omega) 23))
        (Nat.le_self_pow (by omega) 29)) (Nat.le_self_pow (by omega) 31)
    have h2 : 95961957 = 3 * (7 * 13 * 17 * 23 * 29 * 31) := by decide
    have h3 : d7 = 3 * (7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) := by dsimp [d7, d6, d5]; ring
    rw [h2, h3]; exact Nat.mul_le_mul_left 3 h1
  have hn_split : n = d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, d9, d8]; ring
  have hp8_ub : p8 ≤ 21842 := by
    by_contra hgt; push Not at hgt
    have h1 : p8 * p8 * p8 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) p8)
        (le_trans (by omega) (Nat.le_self_pow (by omega) p9)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
    have h2 : 95961957 * (21843 * 21843 * 21843) ≤ d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd7_ge (le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) h1)
    have h4 : LIM < 95961957 * (21843 * 21843 * 21843) := by norm_num
    omega
  have hcov8 := lift_prime_pow (Nat.ne_of_gt hd7_pos) hp8 (hcop_base p8 hp8 (by omega))
    (by decide) (by omega) (by omega) hcov7' e8
  set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : 3165479040 ≤ SA8 := by
    calc 3165479040 = 83302080 * 38 := by decide
      _ ≤ SA7 * powSum p8 e8 := Nat.mul_le_mul hSA7_ge (le_trans (by omega) (powSum_ge_one_add p8 e8 he8))
  have hp9_ub : p9 ≤ 530700 := by
    by_contra hgt; push Not at hgt
    have h1 : 37 * p9 * p9 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_trans h37_8 (Nat.le_self_pow (by omega) p8))
        (Nat.le_self_pow (by omega) p9))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
    have h2 : 95961957 * (37 * 530701 * 530701) ≤ d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd7_ge (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 37 (by omega)) (by omega)) h1)
    have h4 : LIM < 95961957 * (37 * 530701 * 530701) := by norm_num
    omega
  have hcop9_1 : d8.Coprime p9 :=
    (hcop_base p9 hp9 (by omega)).mul_left ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
  have hcov9 := lift_prime_pow (Nat.ne_of_gt hd8_pos) hp9 hcop9_1
    (by decide) (by omega) (by omega) hcov8 e9
  set SA9 := SA8 * powSum p9 e9
  have hSA9_ge : 132950119680 ≤ SA9 := by
    calc 132950119680 = 3165479040 * 42 := by decide
      _ ≤ SA8 * powSum p9 e9 := Nat.mul_le_mul hSA8_ge (le_trans (by omega) (powSum_ge_one_add p9 e9 he9))
  have hp10_ub : p10 ≤ 2834819432 := by
    by_contra hgt; push Not at hgt
    have h1 : 3676 * p10 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul
        (le_trans h89_prod (Nat.mul_le_mul (Nat.le_self_pow (by omega) p8) (Nat.le_self_pow (by omega) p9)))
        (Nat.le_self_pow (by omega) p10)
    have h2 : 95961957 * (3676 * 2834819433) ≤ d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd7_ge (le_trans (Nat.mul_le_mul_left 3676 (by omega)) h1)
    have h4 : LIM < 95961957 * (3676 * 2834819433) := by norm_num
    omega
  have hcop10_1 : d9.Coprime p10 :=
    ((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)
  have hcov10 := lift_prime_pow (Nat.ne_of_gt hd9_pos) hp10 hcop10_1
    (by decide) (by omega) (by omega) hcov9 e10
  have hn_le : n ≤ 2 * (SA9 * powSum p10 e10) := by
    have hcoeff : 3 * 7 * 13 * 17 * 23 ≤ 2 * 86773 := by decide
    have hprod_le : 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 ≤
        powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (pow_le_powSum 29 e6) (pow_le_powSum 31 e7)) (pow_le_powSum p8 e8))
        (pow_le_powSum p9 e9)) (pow_le_powSum p10 e10)
    calc n = (3 * 7 * 13 * 17 * 23) * (7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * 23 ^ (e5 - 1)) *
          (29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
          dsimp [n, d9, d8, d7, d6, d5]
          rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3, hpow_split 17 e4 he4, hpow_split 23 e5 he5]
          ring
      _ ≤ (2 * 86773) * (7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * 23 ^ (e5 - 1)) *
          (powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) hprod_le
      _ = 2 * (SA9 * powSum p10 e10) := by dsimp [SA9, SA8, SA7, SA6, SA5, U17, U13, U7]; ring
  exact ⟨SA9 * powSum p10 e10, hn_le, hcov10⟩

/- ### Part 4: Certified E = 6 scanners for Case A (e3 = 2, p8 in {37,41,43}) and Case B (e3 >= 4) -/

private def spBad (sp : ℕ) : Bool :=
  sp % 7 == 0 || sp % 13 == 0 || sp % 17 == 0 || sp % 23 == 0 || sp % 29 == 0 || sp % 31 == 0

private def checkE10Pow (A B p10 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if A * pe ≥ LIM then true
    else if B * sp == 2 * A * pe + 6 then false
    else checkE10Pow A B p10 fuel (pe * p10) (sp * p10 + 1)

private def checkA (A B p9 : ℕ) : Bool :=
  if B ≥ 2 * A then true
  else if B * (p9 + 2) ≤ 2 * A * (p9 + 1) then true
  else
    let k := 2 * A - B
    let ok1 :=
      if (B - 6) % k != 0 then true
      else
        let p10 := (B - 6) / k
        !(p9 + 2 ≤ p10 && A * p10 < LIM)
    if !ok1 then false
    else if B % k == 0 then true
    else
      let p10 := B / k + 1
      if p10 < p9 + 2 || A * p10 * p10 ≥ LIM || (B - 6) % p10 != 0 then true
      else checkE10Pow A B p10 8 (p10 * p10) (p10 * p10 + p10 + 1)

private def checkE9 (d8 s8 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let A := d8 * pe
    if A * (p9 + 2) ≥ LIM then true
    else
      let B := s8 * sp
      if B ≥ 2 * A then true
      else
        let ok :=
          if spBad sp || sp % p8 == 0 then true
          else checkA A B p9
        if ok then checkE9 d8 s8 p8 p9 fuel (pe * p9) (sp * p9 + 1) else false

private def checkP9Odd (d8 s8 p8 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p9 =>
    if d8 * p9 * (p9 + 2) ≥ LIM || s8 * p9 * (p9 + 2) ≤ 2 * d8 * (p9 - 1) * (p9 + 1) then true
    else
      let ok :=
        if p9 % 3 == 0 || p9 % 5 == 0 || p9 % 7 == 0 || p9 % 11 == 0 || p9 % 13 == 0 then true
        else checkE9 d8 s8 p8 p9 6 p9 (p9 + 1)
      if ok then checkP9Odd d8 s8 p8 fuel (p9 + 2) else false

private def checkE8 (d7 s7 p8 p9Fuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d8 := d7 * pe
    if d8 * (p8 + 2) * (p8 + 4) ≥ LIM then true
    else
      let s8 := s7 * sp
      if s8 ≥ 2 * d8 then true
      else
        let ok :=
          if spBad sp then true
          else
            let lo := max (p8 + 2) (s8 / (2 * d8 - s8) + 1)
            let loOdd := if lo % 2 == 0 then lo + 1 else lo
            checkP9Odd d8 s8 p8 p9Fuel loOdd
        if ok then checkE8 d7 s7 p8 p9Fuel fuel (pe * p8) (sp * p8 + 1) else false

private def checkP8Small (d7 s7 : ℕ) : Bool :=
  if s7 ≥ 2 * d7 then true
  else
    checkE8 d7 s7 37 1700 6 37 38 &&
    checkE8 d7 s7 41 1700 6 41 42 &&
    checkE8 d7 s7 43 1700 6 43 44

private def checkP8Odd (d7 s7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p8 =>
    if d7 * p8 * (p8 + 2) * (p8 + 4) ≥ LIM ||
       s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * d7 * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else
      let ok :=
        if p8 % 3 == 0 || p8 % 5 == 0 || p8 % 7 == 0 || p8 % 11 == 0 || p8 % 13 == 0 then true
        else checkE8 d7 s7 p8 600 6 p8 (p8 + 1)
      if ok then checkP8Odd d7 s7 fuel (p8 + 2) else false

private def checkP8AllB (d7 s7 : ℕ) : Bool :=
  if s7 ≥ 2 * d7 then true
  else
    let lo := max 37 (s7 / (2 * d7 - s7) + 1)
    let loOdd := if lo % 2 == 0 then lo + 1 else lo
    checkP8Odd d7 s7 180 loOdd

private def checkPowFixed (p remMin curD curS : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d := curD * pe
    if d * remMin ≥ LIM then true
    else
      let s := curS * sp
      let ok := if spBad sp then true else f d s
      if ok then checkPowFixed p remMin curD curS f fuel (pe * p) (sp * p + 1) else false

private def checkAllA : Bool :=
  checkPowFixed 7 (17 * 23 * 29 * 31 * 37 * 41 * 43) (3 * 169) (4 * 183) (fun d2 s2 =>
    checkPowFixed 17 (23 * 29 * 31 * 37 * 41 * 43) d2 s2 (fun d4 s4 =>
      checkPowFixed 23 (29 * 31 * 37 * 41 * 43) d4 s4 (fun d5 s5 =>
        checkPowFixed 29 (31 * 37 * 41 * 43) d5 s5 (fun d6 s6 =>
          checkPowFixed 31 (37 * 41 * 43) d6 s6 checkP8Small 8 31 32)
        8 29 30)
      8 23 24)
    8 17 18)
  12 7 8

private def checkAllB : Bool :=
  checkPowFixed 7 (13 ^ 4 * 17 * 23 * 29 * 31 * 37 * 41 * 43) 3 4 (fun d2 s2 =>
    checkPowFixed 13 (17 * 23 * 29 * 31 * 37 * 41 * 43) d2 s2 (fun d3 s3 =>
      checkPowFixed 17 (23 * 29 * 31 * 37 * 41 * 43) d3 s3 (fun d4 s4 =>
        checkPowFixed 23 (29 * 31 * 37 * 41 * 43) d4 s4 (fun d5 s5 =>
          checkPowFixed 29 (31 * 37 * 41 * 43) d5 s5 (fun d6 s6 =>
            checkPowFixed 31 (37 * 41 * 43) d6 s6 checkP8AllB 8 31 32)
          8 29 30)
        8 23 24)
      8 17 18)
    8 (13 ^ 4) (powSum 13 4))
  10 7 8

private lemma checkAllA_ok : checkAllA = true := by decide +kernel
private lemma checkAllB_ok : checkAllB = true := by decide +kernel

private lemma eq_true_of_if_then_else_false {c : Prop} [Decidable c] {r : Bool}
    (h : (if c then r else false) = true) : r = true := by
  by_cases hc : c <;> simp_all

private structure DivBase (d : ℕ) : Prop where
  d7 : 7 ∣ d
  d13 : 13 ∣ d
  d17 : 17 ∣ d
  d23 : 23 ∣ d
  d29 : 29 ∣ d
  d31 : 31 ∣ d

private lemma divBase_mul_right {d m : ℕ} (h : DivBase d) : DivBase (d * m) :=
  ⟨dvd_mul_of_dvd_left h.d7 m, dvd_mul_of_dvd_left h.d13 m, dvd_mul_of_dvd_left h.d17 m,
   dvd_mul_of_dvd_left h.d23 m, dvd_mul_of_dvd_left h.d29 m, dvd_mul_of_dvd_left h.d31 m⟩

private lemma not_dvd_sp_of_E6 {n S sp q : ℕ} (hE6 : S = 2 * n + 6)
    (hsp_dvd : sp ∣ S) (hq7 : 7 ≤ q) (hqn : q ∣ n) : sp % q ≠ 0 := by
  intro hmod
  have hqS : q ∣ S := dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hsp_dvd
  have hq6 : q ∣ 6 := by
    have hsub : q ∣ S - 2 * n := Nat.dvd_sub hqS (dvd_mul_of_dvd_right hqn 2)
    have : S - 2 * n = 6 := by rw [hE6]; exact Nat.add_sub_cancel_left (2 * n) 6
    rwa [this] at hsub
  have hle := Nat.le_of_dvd (by decide) hq6
  omega

private lemma spBad_false_of_E6 {n S sp : ℕ} (hE6 : S = 2 * n + 6)
    (hsp_dvd : sp ∣ S) (hD : DivBase n) : spBad sp = false := by
  unfold spBad
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d7,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d13⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d17⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d23⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d29⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d31⟩

private lemma prime_ge37_not_small {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) :
    (p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0) = false := by
  have hno : ∀ q, q.Prime → q < 37 → p % q ≠ 0 := fun q hq hlt h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hno 3 (by decide) (by decide), hno 5 (by decide) (by decide)⟩,
    hno 7 (by decide) (by decide)⟩, hno 11 (by decide) (by decide)⟩,
    hno 13 (by decide) (by decide)⟩

private lemma def_next_prime_lb {d s p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hdef : s < 2 * d) (hdef_next : s * powSum p e < 2 * (d * p ^ e)) :
    s / (2 * d - s) + 1 ≤ p := by
  have hm := powSum_mono_ratio p he
  simp only [pow_one, powSum, one_mul] at hm
  have hmul : s * (p + 1) * p ^ e < 2 * d * p * p ^ e := by
    calc s * (p + 1) * p ^ e = s * ((p + 1) * p ^ e) := by ring
      _ ≤ s * (powSum p e * p) := Nat.mul_le_mul_left s hm
      _ = (s * powSum p e) * p := by ring
      _ < (2 * (d * p ^ e)) * p := Nat.mul_lt_mul_of_pos_right hdef_next hp.pos
      _ = 2 * d * p * p ^ e := by ring
  have hlt1 : s * (p + 1) < 2 * d * p := Nat.lt_of_mul_lt_mul_right hmul
  set k := 2 * d - s
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hkp : s < k * p := by
    have : 2 * d = s + k := by dsimp [k]; omega
    nlinarith
  have hdiv : s / k < p := (Nat.div_lt_iff_lt_mul hk_pos).mpr (by rw [mul_comm]; exact hkp)
  omega

private lemma checkE10Pow_sound {A B p10 : ℕ} (hp10_pos : 0 < p10) :
    ∀ fuel k, checkE10Pow A B p10 fuel (p10 ^ k) (powSum p10 k) = true →
      ∀ e10, k ≤ e10 → A * p10 ^ e10 < LIM → B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6 → False
  | 0, _, h, _, _, _, _ => by simp [checkE10Pow] at h
  | fuel + 1, k, h, e10, hke, hlt, heq => by
    have hpow_le : p10 ^ k ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10_pos hke
    have hlt_k : A * p10 ^ k < LIM := lt_of_le_of_lt (Nat.mul_le_mul_left A hpow_le) hlt
    rw [checkE10Pow] at h
    have hnotlim : ¬ A * p10 ^ k ≥ LIM := Nat.not_le.mpr hlt_k
    simp only [hnotlim, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · simp only [heq, beq_self_eq_true, ↓reduceIte] at h
      exact Bool.false_ne_true h
    · split at h
      · exact Bool.false_ne_true h
      · have hpe : p10 ^ k * p10 = p10 ^ (k + 1) := by ring
        have hsp : powSum p10 k * p10 + 1 = powSum p10 (k + 1) := rfl
        rw [hpe, hsp] at h
        exact checkE10Pow_sound hp10_pos fuel (k + 1) h e10 hlt_ke hlt heq

private lemma checkA_sound {A B p9 p10 e10 : ℕ}
    (hp10 : p10.Prime) (h43 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hBgt6 : 6 < B) (hdefA : B < 2 * A) (hlt : A * p10 ^ e10 < LIM)
    (heq : B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6)
    (h : checkA A B p9 = true) : False := by
  have hab : 2 * A * p10 ^ e10 < B * powSum p10 e10 := by clear h; omega
  have hr10 := powSum_ratio_le (e := e10) hp10 (by clear h; omega : 2 ≤ p9 + 2) h910
  have hBgt : 2 * A * (p9 + 1) < B * (p9 + 2) := by
    clear h
    have h1 : 2 * A * (p9 + 1) * p10 ^ e10 < B * (p9 + 2) * p10 ^ e10 := by
      calc 2 * A * (p9 + 1) * p10 ^ e10 = (2 * A * p10 ^ e10) * (p9 + 1) := by ring
        _ < (B * powSum p10 e10) * (p9 + 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = B * (powSum p10 e10 * (p9 + 2 - 1)) := by
          have hsub : p9 + 2 - 1 = p9 + 1 := by omega
          rw [hsub]; ring
        _ ≤ B * (p10 ^ e10 * (p9 + 2)) := Nat.mul_le_mul_left B hr10
        _ = B * (p9 + 2) * p10 ^ e10 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have h1 : ¬ B ≥ 2 * A := Nat.not_le.mpr hdefA
  have h2 : ¬ B * (p9 + 2) ≤ 2 * A * (p9 + 1) := Nat.not_le.mpr hBgt
  rw [checkA] at h
  simp only [h1, h2, ↓reduceIte] at h
  set k := 2 * A - B
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hdefA
  rcases Nat.eq_or_lt_of_le he10 with rfl | he2
  · simp only [pow_one, powSum, one_mul] at hlt heq
    have hkp : k * p10 = B - 6 := by
      clear h; dsimp [k]; zify [le_of_lt hdefA, le_of_lt hBgt6]; linarith
    have hmod : (B - 6) % k = 0 := by rw [← hkp, Nat.mul_mod_right]
    have hdiv : (B - 6) / k = p10 := by rw [← hkp, Nat.mul_div_cancel_left p10 hk_pos]
    simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at h
    have hcond : (decide (p9 + 2 ≤ p10) && decide (A * p10 < LIM)) = true := by
      clear h; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h910, hlt⟩
    simp only [hcond, Bool.not_true, Bool.not_false, ↓reduceIte] at h
    exact Bool.false_ne_true h
  · have hok1_eq : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM)) = true := by
      by_contra hne
      have hf : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM)) = false := by
        cases hval : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM))
        · rfl
        · exact absurd hval hne
      simp only [hf, Bool.not_false, ↓reduceIte] at h
      exact Bool.false_ne_true h
    simp only [hok1_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hlo_hi : B < k * p10 ∧ k * (p10 - 1) < B := by
      clear h hok1_eq
      set m := e10 - 1
      have hm1 : 1 ≤ m := by omega
      have he_eq : e10 = m + 1 := by omega
      have hps_split : powSum p10 e10 = powSum p10 m + p10 ^ e10 := by rw [he_eq, powSum_add_pow]
      have h2A_eq : 2 * A = B + k := by dsimp [k]; omega
      have hcancel : B * powSum p10 m = k * p10 ^ e10 + 6 := by rw [hps_split, h2A_eq] at heq; linarith
      have hps_ge : p10 ^ m + 1 ≤ powSum p10 m := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', hm'⟩
        rw [hm', Nat.succ_eq_add_one, powSum_add_pow]
        have := powSum_pos p10 m'
        omega
      have hlo : B < k * p10 := by
        have hmul : B * p10 ^ m < k * p10 * p10 ^ m := by
          have h1 : B * p10 ^ m + B ≤ B * powSum p10 m := by
            calc B * p10 ^ m + B = B * (p10 ^ m + 1) := by ring
              _ ≤ B * powSum p10 m := Nat.mul_le_mul_left B hps_ge
          have h2 : p10 ^ e10 = p10 * p10 ^ m := by rw [he_eq]; ring
          rw [h2] at hcancel
          have h3 : k * (p10 * p10 ^ m) = k * p10 * p10 ^ m := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hhi : k * (p10 - 1) < B := by
        have hlt_ps := powSum_mul_pred_lt p10 m hp10.two_le
        have hp_e : p10 * p10 ^ m = p10 ^ e10 := by rw [he_eq]; ring
        have hmul : k * (p10 - 1) * p10 ^ e10 < B * p10 ^ e10 := by
          calc k * (p10 - 1) * p10 ^ e10 = (k * p10 ^ e10) * (p10 - 1) := by ring
            _ < (B * powSum p10 m) * (p10 - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = B * (powSum p10 m * (p10 - 1)) := by ring
            _ < B * (p10 * p10 ^ m) := Nat.mul_lt_mul_of_pos_left hlt_ps (by omega)
            _ = B * p10 ^ e10 := by rw [hp_e]
        exact Nat.lt_of_mul_lt_mul_right hmul
      exact ⟨hlo, hhi⟩
    have hdivmod := Nat.div_add_mod B k
    have hmodlt := Nat.mod_lt B hk_pos
    have hB_mod_ne : B % k ≠ 0 := by
      clear h hok1_eq
      intro h0
      have hB_eq : B = k * (B / k) := by omega
      have h1 : B / k < p10 := Nat.lt_of_mul_lt_mul_left (by rw [← hB_eq]; exact hlo_hi.1)
      have h2 : p10 - 1 < B / k := Nat.lt_of_mul_lt_mul_left (by rw [← hB_eq]; exact hlo_hi.2)
      omega
    have hp10_eq : B / k + 1 = p10 := by
      clear h hok1_eq
      have h1 : B / k < p10 := by
        by_contra hle; push Not at hle
        have : k * p10 ≤ k * (B / k) := Nat.mul_le_mul_left k hle
        omega
      have h2 : p10 - 1 < B / k + 1 := by
        have hlt' : k * (p10 - 1) < k * (B / k + 1) := by
          have : k * (B / k + 1) = k * (B / k) + k := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hlt'
      omega
    have hBk_false : (B % k == 0) = false := beq_false_of_ne hB_mod_ne
    simp only [hBk_false, Bool.false_eq_true, ↓reduceIte, hp10_eq] at h
    have hdvd_B6 : p10 ∣ (B - 6) := by
      clear h hok1_eq
      have hps_mod : powSum p10 e10 % p10 = 1 := by
        cases e10 with
        | zero => omega
        | succ m =>
          rw [powSum, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod_eq : (B * powSum p10 e10) % p10 = (2 * A * p10 ^ e10 + 6) % p10 := congrArg (· % p10) heq
      rw [Nat.mul_mod, hps_mod, mul_one, Nat.mod_mod] at hmod_eq
      have hpow_dvd : p10 ∣ p10 ^ e10 := dvd_pow_self p10 (by omega)
      rcases dvd_mul_of_dvd_right hpow_dvd (2 * A) with ⟨q, hq⟩
      rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod_eq
      rw [Nat.mod_eq_of_lt (by omega : 6 < p10)] at hmod_eq
      have hBdiv := Nat.div_add_mod B p10
      exact ⟨B / p10, by omega⟩
    have hsq_lt : A * p10 * p10 < LIM := by
      clear h hok1_eq
      have h1 : A * p10 * p10 = A * p10 ^ 2 := by ring
      have h2 : p10 ^ 2 ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he2
      have h4 : A * p10 ^ 2 ≤ A * p10 ^ e10 := Nat.mul_le_mul_left A h2
      rw [h1]; exact lt_of_le_of_lt h4 hlt
    have hguard : (decide (p10 < p9 + 2) || decide (A * p10 * p10 ≥ LIM) || (B - 6) % p10 != 0) = false := by
      clear h hok1_eq
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨⟨by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd_B6⟩
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
    have hpe2 : p10 * p10 = p10 ^ 2 := by ring
    have hsp2 : p10 ^ 2 + p10 + 1 = powSum p10 2 := by simp [powSum]; ring
    rw [hpe2, hsp2] at h
    exact checkE10Pow_sound hp10.pos 8 2 h e10 he2 hlt heq

private lemma checkE9_sound {d8 s8 p8 p9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs8_gt6 : 6 < s8) (hD : DivBase d8) (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8) :
    ∀ fuel k, checkE9 d8 s8 p8 p9 fuel (p9 ^ k) (powSum p9 k) = true →
      ∀ e9, k ≤ e9 → s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9) →
        d8 * p9 ^ e9 * p10 ^ e10 < LIM →
        s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6 → False
  | 0, _, h, _, _, _, _, _ => by simp [checkE9] at h
  | fuel + 1, k, h, e9, hke, hdef, hlt, heq => by
    have hpow_le : p9 ^ k ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos hke
    have hlt_k : d8 * p9 ^ k * (p9 + 2) < LIM := by
      clear h
      have h1 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h2 : d8 * p9 ^ k * (p9 + 2) ≤ d8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d8 hpow_le) h1
      exact lt_of_le_of_lt h2 hlt
    have hdef_k : s8 * powSum p9 k < 2 * (d8 * p9 ^ k) := by
      have hm := powSum_mono_ratio p9 hke
      have h1 : s8 * powSum p9 k * p9 ^ e9 < 2 * (d8 * p9 ^ k) * p9 ^ e9 := by
        calc s8 * powSum p9 k * p9 ^ e9 = s8 * (powSum p9 k * p9 ^ e9) := by ring
          _ ≤ s8 * (powSum p9 e9 * p9 ^ k) := Nat.mul_le_mul_left s8 hm
          _ = (s8 * powSum p9 e9) * p9 ^ k := by ring
          _ < (2 * (d8 * p9 ^ e9)) * p9 ^ k := Nat.mul_lt_mul_of_pos_right hdef (pow_pos hp9.pos k)
          _ = 2 * (d8 * p9 ^ k) * p9 ^ e9 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hnotlim : ¬ d8 * p9 ^ k * (p9 + 2) ≥ LIM := Nat.not_le.mpr hlt_k
    have hnotdef : ¬ s8 * powSum p9 k ≥ 2 * (d8 * p9 ^ k) := Nat.not_le.mpr hdef_k
    rw [checkE9] at h
    simp only [hnotlim, hnotdef, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · have hsp_dvd : powSum p9 k ∣ s8 * powSum p9 k * powSum p10 e10 := ⟨s8 * powSum p10 e10, by ring⟩
      have hbad := spBad_false_of_E6 heq hsp_dvd (divBase_mul_right (divBase_mul_right hD))
      have hp8_mod : powSum p9 k % p8 ≠ 0 :=
        not_dvd_sp_of_E6 heq hsp_dvd hp8_ge7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp8_dvd _) _)
      have hskip : (spBad (powSum p9 k) || (powSum p9 k % p8 == 0)) = false := by simp [hbad, hp8_mod]
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      have hA_true : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9 = true := by
        cases hc : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9
        · simp [hc] at h
        · rfl
      have hBgt6 : 6 < s8 * powSum p9 k := lt_of_lt_of_le hs8_gt6 (Nat.le_mul_of_pos_right s8 (powSum_pos p9 k))
      exact checkA_sound hp10 h43_10 h910 he10 hBgt6 hdef hlt (by clear h hA_true; linarith) hA_true
    · have hrec : checkE9 d8 s8 p8 p9 fuel (p9 ^ k * p9) (powSum p9 k * p9 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p9 ^ k * p9 = p9 ^ (k + 1) := by ring
      have hsp : powSum p9 k * p9 + 1 = powSum p9 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE9_sound hp9 hp10 h43_10 h910 he10 hs8_gt6 hD hp8_dvd hp8_ge7
        fuel (k + 1) hrec e9 hlt_ke hdef hlt heq

private lemma checkP9Odd_sound {d8 s8 p8 p9 e9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h37_9 : 37 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs8_gt6 : 6 < s8) (hD : DivBase d8) (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8)
    (hdef9 : s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9))
    (hlt : d8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ fuel p0, Odd p0 → 2 ≤ p0 → p0 ≤ p9 → checkP9Odd d8 s8 p8 fuel p0 = true → False
  | 0, _, _, _, _, h => by simp [checkP9Odd] at h
  | fuel + 1, p0, hp0_odd, hp0_2, hp0_le, h => by
    have hab : 2 * (d8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10 := by clear h; omega
    have hnot1 : ¬ d8 * p0 * (p0 + 2) ≥ LIM := by
      clear h
      have h1 : p0 ≤ p9 ^ e9 := le_trans hp0_le (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h2 : p0 + 2 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d8 * p0 * (p0 + 2) ≤ d8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d8 h1) h2
      omega
    have hnot2 : ¬ s8 * p0 * (p0 + 2) ≤ 2 * d8 * (p0 - 1) * (p0 + 1) := by
      clear h
      intro hrat
      have hr9 := powSum_ratio_le (e := e9) hp9 hp0_2 hp0_le
      have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p0 + 2) (by omega)
      have hsub1 : p0 + 2 - 1 = p0 + 1 := by omega
      rw [hsub1] at hr10
      have hcontra : s8 * powSum p9 e9 * powSum p10 e10 * ((p0 - 1) * (p0 + 1)) ≤
          2 * (d8 * p9 ^ e9 * p10 ^ e10) * ((p0 - 1) * (p0 + 1)) := by
        calc s8 * powSum p9 e9 * powSum p10 e10 * ((p0 - 1) * (p0 + 1))
            = s8 * ((powSum p9 e9 * (p0 - 1)) * (powSum p10 e10 * (p0 + 1))) := by ring
          _ ≤ s8 * ((p9 ^ e9 * p0) * (p10 ^ e10 * (p0 + 2))) := Nat.mul_le_mul_left s8 (Nat.mul_le_mul hr9 hr10)
          _ = (s8 * p0 * (p0 + 2)) * (p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * d8 * (p0 - 1) * (p0 + 1)) * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
          _ = 2 * (d8 * p9 ^ e9 * p10 ^ e10) * ((p0 - 1) * (p0 + 1)) := by ring
      have hpos : 0 < (p0 - 1) * (p0 + 1) := Nat.mul_pos (by omega) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
    have hcond : (decide (d8 * p0 * (p0 + 2) ≥ LIM) ||
        decide (s8 * p0 * (p0 + 2) ≤ 2 * d8 * (p0 - 1) * (p0 + 1))) = false := by
      clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hnot1, hnot2⟩
    rw [checkP9Odd] at h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hp0_le with rfl | hlt_p0
    · have hsmall := prime_ge37_not_small hp9 h37_9
      simp only [hsmall, Bool.false_eq_true, ↓reduceIte] at h
      have he9_true : checkE9 d8 s8 p8 p0 6 p0 (p0 + 1) = true := by
        cases hc : checkE9 d8 s8 p8 p0 6 p0 (p0 + 1)
        · simp [hc] at h
        · rfl
      exact checkE9_sound hp9 hp10 h43_10 h910 he10 hs8_gt6 hD hp8_dvd hp8_ge7
        6 1 (by simpa [pow_one, powSum] using he9_true) e9 he9 hdef9 hlt heq
    · have hrec : checkP9Odd d8 s8 p8 fuel (p0 + 2) = true := eq_true_of_if_then_else_false h
      have hp02_le : p0 + 2 ≤ p9 := by
        rcases hp0_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩; omega
      have hp02_odd : Odd (p0 + 2) := by rcases hp0_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
      exact checkP9Odd_sound hp9 hp9_odd h37_9 he9 hp10 h43_10 h910 he10 hs8_gt6 hD hp8_dvd hp8_ge7
        hdef9 hlt heq fuel (p0 + 2) hp02_odd (by omega) hp02_le hrec

private lemma checkE8_sound {d7 s7 p8 p9Fuel p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h37_8 : 37 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs7_gt6 : 6 < s7) (hD : DivBase d7) :
    ∀ fuel k, 1 ≤ k → checkE8 d7 s7 p8 p9Fuel fuel (p8 ^ k) (powSum p8 k) = true →
      ∀ e8, k ≤ e8 →
        s7 * powSum p8 e8 < 2 * (d7 * p8 ^ e8) →
        s7 * powSum p8 e8 * powSum p9 e9 < 2 * (d7 * p8 ^ e8 * p9 ^ e9) →
        d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM →
        s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6 → False
  | 0, _, _, h, _, _, _, _, _, _ => by simp [checkE8] at h
  | fuel + 1, k, hk1, h, e8, hke, hdef8, hdef9, hlt, heq => by
    have hpow_le : p8 ^ k ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos hke
    have hlt_k : d7 * p8 ^ k * (p8 + 2) * (p8 + 4) < LIM := by
      clear h
      have h1 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h2 : p8 + 4 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d7 * p8 ^ k * (p8 + 2) * (p8 + 4) ≤ d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d7 hpow_le) h1) h2
      exact lt_of_le_of_lt h3 hlt
    have hdef_k : s7 * powSum p8 k < 2 * (d7 * p8 ^ k) := by
      have hm := powSum_mono_ratio p8 hke
      have h1 : s7 * powSum p8 k * p8 ^ e8 < 2 * (d7 * p8 ^ k) * p8 ^ e8 := by
        calc s7 * powSum p8 k * p8 ^ e8 = s7 * (powSum p8 k * p8 ^ e8) := by ring
          _ ≤ s7 * (powSum p8 e8 * p8 ^ k) := Nat.mul_le_mul_left s7 hm
          _ = (s7 * powSum p8 e8) * p8 ^ k := by ring
          _ < (2 * (d7 * p8 ^ e8)) * p8 ^ k := Nat.mul_lt_mul_of_pos_right hdef8 (pow_pos hp8.pos k)
          _ = 2 * (d7 * p8 ^ k) * p8 ^ e8 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hnotlim : ¬ d7 * p8 ^ k * (p8 + 2) * (p8 + 4) ≥ LIM := Nat.not_le.mpr hlt_k
    have hnotdef : ¬ s7 * powSum p8 k ≥ 2 * (d7 * p8 ^ k) := Nat.not_le.mpr hdef_k
    rw [checkE8] at h
    simp only [hnotlim, hnotdef, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · have hsp_dvd : powSum p8 k ∣ s7 * powSum p8 k * powSum p9 e9 * powSum p10 e10 :=
        ⟨s7 * powSum p9 e9 * powSum p10 e10, by ring⟩
      have hbad := spBad_false_of_E6 heq hsp_dvd (divBase_mul_right (divBase_mul_right (divBase_mul_right hD)))
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      set lo := max (p8 + 2) (s7 * powSum p8 k / (2 * (d7 * p8 ^ k) - s7 * powSum p8 k) + 1)
      set loOdd := if lo % 2 == 0 then lo + 1 else lo
      have hp9_true : checkP9Odd (d7 * p8 ^ k) (s7 * powSum p8 k) p8 p9Fuel loOdd = true := by
        cases hc : checkP9Odd (d7 * p8 ^ k) (s7 * powSum p8 k) p8 p9Fuel loOdd
        · simp [hc] at h
        · rfl
      have hlo_le : lo ≤ p9 := max_le h89 (def_next_prime_lb hp9 he9 hdef8 hdef9)
      have hloOdd_le : loOdd ≤ p9 := by
        dsimp [loOdd]
        split_ifs with hev
        · have h0 : lo % 2 = 0 := beq_iff_eq.mp hev
          rcases hp9_odd with ⟨m, hm⟩; omega
        · exact hlo_le
      have hloOdd_odd : Odd loOdd := by
        dsimp [loOdd]
        split_ifs with hev
        · have h0 : lo % 2 = 0 := beq_iff_eq.mp hev
          exact ⟨lo / 2, by omega⟩
        · have h1 : lo % 2 = 1 := by
            have hne : lo % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.mpr h0)
            omega
          exact ⟨lo / 2, by omega⟩
      have hloOdd_2 : 2 ≤ loOdd := by
        have : p8 + 2 ≤ lo := le_max_left _ _
        dsimp [loOdd]; split_ifs <;> omega
      have hs8_gt6 : 6 < s7 * powSum p8 k :=
        lt_of_lt_of_le hs7_gt6 (Nat.le_mul_of_pos_right s7 (powSum_pos p8 k))
      exact checkP9Odd_sound hp9 hp9_odd (by omega) he9 hp10 h43_10 h910 he10 hs8_gt6
        (divBase_mul_right hD) (dvd_mul_of_dvd_right (dvd_pow_self p8 (Nat.ne_of_gt hk1)) d7) (by omega)
        hdef9 hlt heq p9Fuel loOdd hloOdd_odd hloOdd_2 hloOdd_le hp9_true
    · have hrec : checkE8 d7 s7 p8 p9Fuel fuel (p8 ^ k * p8) (powSum p8 k * p8 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p8 ^ k * p8 = p8 ^ (k + 1) := by ring
      have hsp : powSum p8 k * p8 + 1 = powSum p8 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE8_sound hp8 h37_8 hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10 hs7_gt6 hD
        fuel (k + 1) (by omega) hrec e8 hlt_ke hdef8 hdef9 hlt heq

private lemma checkP8Odd_sound {d7 s7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h37_8 : 37 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs7_gt6 : 6 < s7) (hD : DivBase d7)
    (hdef8 : s7 * powSum p8 e8 < 2 * (d7 * p8 ^ e8))
    (hdef9 : s7 * powSum p8 e8 * powSum p9 e9 < 2 * (d7 * p8 ^ e8 * p9 ^ e9))
    (hlt : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ fuel p0, Odd p0 → 2 ≤ p0 → p0 ≤ p8 → checkP8Odd d7 s7 fuel p0 = true → False
  | 0, _, _, _, _, h => by simp [checkP8Odd] at h
  | fuel + 1, p0, hp0_odd, hp0_2, hp0_le, h => by
    have hab : 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
      clear h; omega
    have hnot1 : ¬ d7 * p0 * (p0 + 2) * (p0 + 4) ≥ LIM := by
      clear h
      have h1 : p0 ≤ p8 ^ e8 := le_trans hp0_le (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h2 : p0 + 2 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h3 : p0 + 4 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h4 : d7 * p0 * (p0 + 2) * (p0 + 4) ≤ d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d7 h1) h2) h3
      omega
    have hnot2 : ¬ s7 * p0 * (p0 + 2) * (p0 + 4) ≤ 2 * d7 * (p0 - 1) * (p0 + 1) * (p0 + 3) := by
      clear h
      intro hrat
      have hr8 := powSum_ratio_le (e := e8) hp8 hp0_2 hp0_le
      have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p0 + 2) (by omega)
      have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p0 + 4) (by omega)
      have hsub1 : p0 + 2 - 1 = p0 + 1 := by omega
      have hsub2 : p0 + 4 - 1 = p0 + 3 := by omega
      rw [hsub1] at hr9; rw [hsub2] at hr10
      have hcontra : s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * ((p0 - 1) * (p0 + 1) * (p0 + 3)) ≤
          2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * ((p0 - 1) * (p0 + 1) * (p0 + 3)) := by
        calc s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * ((p0 - 1) * (p0 + 1) * (p0 + 3))
            = s7 * ((powSum p8 e8 * (p0 - 1)) * ((powSum p9 e9 * (p0 + 1)) * (powSum p10 e10 * (p0 + 3)))) := by ring
          _ ≤ s7 * ((p8 ^ e8 * p0) * ((p9 ^ e9 * (p0 + 2)) * (p10 ^ e10 * (p0 + 4)))) :=
              Nat.mul_le_mul_left s7 (Nat.mul_le_mul hr8 (Nat.mul_le_mul hr9 hr10))
          _ = (s7 * p0 * (p0 + 2) * (p0 + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * d7 * (p0 - 1) * (p0 + 1) * (p0 + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
              Nat.mul_le_mul_right _ hrat
          _ = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * ((p0 - 1) * (p0 + 1) * (p0 + 3)) := by ring
      have hpos : 0 < (p0 - 1) * (p0 + 1) * (p0 + 3) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
    have hcond : (decide (d7 * p0 * (p0 + 2) * (p0 + 4) ≥ LIM) ||
        decide (s7 * p0 * (p0 + 2) * (p0 + 4) ≤ 2 * d7 * (p0 - 1) * (p0 + 1) * (p0 + 3))) = false := by
      clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hnot1, hnot2⟩
    rw [checkP8Odd] at h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hp0_le with rfl | hlt_p0
    · have hsmall := prime_ge37_not_small hp8 h37_8
      simp only [hsmall, Bool.false_eq_true, ↓reduceIte] at h
      have he8_true : checkE8 d7 s7 p0 600 6 p0 (p0 + 1) = true := by
        cases hc : checkE8 d7 s7 p0 600 6 p0 (p0 + 1)
        · simp [hc] at h
        · rfl
      exact checkE8_sound hp8 h37_8 hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10 hs7_gt6 hD
        6 1 (le_refl 1) (by simpa [pow_one, powSum] using he8_true) e8 he8 hdef8 hdef9 hlt heq
    · have hrec : checkP8Odd d7 s7 fuel (p0 + 2) = true := eq_true_of_if_then_else_false h
      have hp02_le : p0 + 2 ≤ p8 := by
        rcases hp0_odd with ⟨a, rfl⟩; rcases hp8_odd with ⟨b, rfl⟩; omega
      have hp02_odd : Odd (p0 + 2) := by rcases hp0_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
      exact checkP8Odd_sound hp8 hp8_odd h37_8 he8 hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10
        hs7_gt6 hD hdef8 hdef9 hlt heq fuel (p0 + 2) hp02_odd (by omega) hp02_le hrec

private lemma checkPowFixed_sound {p remMin curD curS : ℕ} {f : ℕ → ℕ → Bool}
    (hp_pos : 0 < p) {e : ℕ} (hlt : curD * p ^ e * remMin < LIM)
    (hbad : spBad (powSum p e) = false) :
    ∀ fuel k, k ≤ e → checkPowFixed p remMin curD curS f fuel (p ^ k) (powSum p k) = true →
      f (curD * p ^ e) (curS * powSum p e) = true
  | 0, _, _, h => by simp [checkPowFixed] at h
  | fuel + 1, k, hke, h => by
    have hpow_le : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp_pos hke
    have hlt_k : curD * p ^ k * remMin < LIM :=
      lt_of_le_of_lt (Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curD hpow_le)) hlt
    have hnotlim : ¬ curD * p ^ k * remMin ≥ LIM := Nat.not_le.mpr hlt_k
    rw [checkPowFixed] at h
    simp only [hnotlim, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : f (curD * p ^ k) (curS * powSum p k)
      · simp [hc] at h
      · rfl
    · have hrec : checkPowFixed p remMin curD curS f fuel (p ^ k * p) (powSum p k * p + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p ^ k * p = p ^ (k + 1) := by ring
      have hsp : powSum p k * p + 1 = powSum p (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkPowFixed_sound hp_pos hlt hbad fuel (k + 1) hlt_ke hrec

private lemma no_E6_caseA {e2 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_cases : p8 = 37 ∨ p8 = 41 ∨ p8 = 43) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h41_9 : 41 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdef7 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 <
      2 * (3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7))
    (hdef8 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 <
      2 * (3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8))
    (hdef9 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : 3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
      powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) : False := by
  set d2 := 3 * 169 * 7 ^ e2
  set s2 := 4 * 183 * powSum 7 e2
  set d4 := d2 * 17 ^ e4
  set s4 := s2 * powSum 17 e4
  set d5 := d4 * 23 ^ e5
  set s5 := s4 * powSum 23 e5
  set d6 := d5 * 29 ^ e6
  set s6 := s5 * powSum 29 e6
  set d7 := d6 * 31 ^ e7
  set s7 := s6 * powSum 31 e7
  have hd7_eq : 3 * 7 ^ e2 * 169 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 = d7 := by
    dsimp [d7, d6, d5, d4, d2]; ring
  have hs7_eq : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 = s7 := by
    dsimp [s7, s6, s5, s4, s2]; ring
  rw [hd7_eq] at hdef7 hdef8 hdef9 hlt heq
  rw [hs7_eq] at hdef7 hdef8 hdef9 heq
  have hD7 : DivBase d7 :=
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _) _) _) _) _,
     ⟨3 * 13 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7, by dsimp [d7, d6, d5, d4, d2]; ring⟩,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 17 (by omega)) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _) _,
     dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega)) _⟩
  have hDn : DivBase (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
    divBase_mul_right (divBase_mul_right (divBase_mul_right hD7))
  have hbad_of : ∀ sp, sp ∣ s7 → spBad sp = false := fun sp hsp =>
    spBad_false_of_E6 heq
      (dvd_trans hsp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl s7) _) _) _)) hDn
  have h37_8 : 37 ≤ p8 := by rcases hp8_cases with rfl | rfl | rfl <;> decide
  have htail : 37 * 41 * 43 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_trans h37_8 (Nat.le_self_pow (by omega) p8))
      (le_trans h41_9 (Nat.le_self_pow (by omega) p9)))
      (le_trans h43_10 (Nat.le_self_pow (by omega) p10))
  have h17_ge : 17 ≤ 17 ^ e4 := Nat.le_self_pow (by omega) 17
  have h23_ge : 23 ≤ 23 ^ e5 := Nat.le_self_pow (by omega) 23
  have h29_ge : 29 ≤ 29 ^ e6 := Nat.le_self_pow (by omega) 29
  have h31_ge : 31 ≤ 31 ^ e7 := Nat.le_self_pow (by omega) 31
  have hlt2 : d2 * (17 * 23 * 29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 17 * 23 * 29 * 31 * 37 * 41 * 43 ≤ 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 17 * 23 * 29 * 31 * 37 * 41 * 43 = (17 * 23 * 29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h17_ge h23_ge) h29_ge) h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d2 * (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6, d5, d4]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d2 h1) hlt
  have hlt4 : d4 * (23 * 29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 23 * 29 * 31 * 37 * 41 * 43 ≤ 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 23 * 29 * 31 * 37 * 41 * 43 = (23 * 29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_ge h29_ge) h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d4 * (23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6, d5]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d4 h1) hlt
  have hlt5 : d5 * (29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 29 * 31 * 37 * 41 * 43 ≤ 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 29 * 31 * 37 * 41 * 43 = (29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul h29_ge h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d5 * (29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d5 h1) hlt
  have hlt6 : d6 * (31 * 37 * 41 * 43) < LIM := by
    have h1 : 31 * 37 * 41 * 43 ≤ 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 31 * 37 * 41 * 43 = 31 * (37 * 41 * 43) := by ring
        _ ≤ 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul h31_ge htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d6 * (31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d6 h1) hlt
  have hlt7 : d7 * (37 * 41 * 43) < LIM := by
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d7 htail) hlt
  have hbad2 := hbad_of (powSum 7 e2) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hbad4 := hbad_of (powSum 17 e4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hbad5 := hbad_of (powSum 23 e5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hbad6 := hbad_of (powSum 29 e6) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hbad7 := hbad_of (powSum 31 e7) (dvd_mul_left _ _)
  have h2 := checkPowFixed_sound (by decide : 0 < 7) hlt2 hbad2 12 1 he2 (by simpa [checkAllA, powSum] using checkAllA_ok)
  have h4 := checkPowFixed_sound (by decide : 0 < 17) hlt4 hbad4 8 1 he4 (by simpa [powSum] using h2)
  have h5 := checkPowFixed_sound (by decide : 0 < 23) hlt5 hbad5 8 1 he5 (by simpa [powSum] using h4)
  have h6 := checkPowFixed_sound (by decide : 0 < 29) hlt6 hbad6 8 1 he6 (by simpa [powSum] using h5)
  have h7 := checkPowFixed_sound (by decide : 0 < 31) hlt7 hbad7 8 1 he7 (by simpa [powSum] using h6)
  change checkP8Small d7 s7 = true at h7
  rw [checkP8Small] at h7
  have hnotdef : ¬ s7 ≥ 2 * d7 := Nat.not_le.mpr hdef7
  simp only [hnotdef, ↓reduceIte, Bool.and_eq_true] at h7
  have hs7_gt6 : 6 < s7 := by
    have : 4 * 183 * 1 * 1 * 1 * 1 * 1 ≤ s7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (4 * 183)
        (powSum_pos 7 e2)) (powSum_pos 17 e4)) (powSum_pos 23 e5)) (powSum_pos 29 e6)) (powSum_pos 31 e7)
    omega
  rcases hp8_cases with rfl | rfl | rfl
  · exact checkE8_sound hp8 (by decide) hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10 hs7_gt6 hD7
      6 1 (le_refl 1) (by simpa [pow_one, powSum] using h7.1.1) e8 he8 hdef8 hdef9 hlt heq
  · exact checkE8_sound hp8 (by decide) hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10 hs7_gt6 hD7
      6 1 (le_refl 1) (by simpa [pow_one, powSum] using h7.1.2) e8 he8 hdef8 hdef9 hlt heq
  · exact checkE8_sound hp8 (by decide) hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10 hs7_gt6 hD7
      6 1 (le_refl 1) (by simpa [pow_one, powSum] using h7.2) e8 he8 hdef8 hdef9 hlt heq

private lemma no_E6_caseB {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 4 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h37_8 : 37 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h41_9 : 41 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdef7 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7))
    (hdef8 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8))
    (hdef9 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
      powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) : False := by
  set d2 := 3 * 7 ^ e2
  set s2 := 4 * powSum 7 e2
  set d3 := d2 * 13 ^ e3
  set s3 := s2 * powSum 13 e3
  set d4 := d3 * 17 ^ e4
  set s4 := s3 * powSum 17 e4
  set d5 := d4 * 23 ^ e5
  set s5 := s4 * powSum 23 e5
  set d6 := d5 * 29 ^ e6
  set s6 := s5 * powSum 29 e6
  set d7 := d6 * 31 ^ e7
  set s7 := s6 * powSum 31 e7
  have hD7 : DivBase d7 :=
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 3) _) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 17 (by omega)) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _) _,
     dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega)) _⟩
  have hDn : DivBase (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
    divBase_mul_right (divBase_mul_right (divBase_mul_right hD7))
  have hbad_of : ∀ sp, sp ∣ s7 → spBad sp = false := fun sp hsp =>
    spBad_false_of_E6 heq
      (dvd_trans hsp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl s7) _) _) _)) hDn
  have htail : 37 * 41 * 43 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_trans h37_8 (Nat.le_self_pow (by omega) p8))
      (le_trans h41_9 (Nat.le_self_pow (by omega) p9)))
      (le_trans h43_10 (Nat.le_self_pow (by omega) p10))
  have h13_ge : 13 ^ 4 ≤ 13 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have h17_ge : 17 ≤ 17 ^ e4 := Nat.le_self_pow (by omega) 17
  have h23_ge : 23 ≤ 23 ^ e5 := Nat.le_self_pow (by omega) 23
  have h29_ge : 29 ≤ 29 ^ e6 := Nat.le_self_pow (by omega) 29
  have h31_ge : 31 ≤ 31 ^ e7 := Nat.le_self_pow (by omega) 31
  have hlt2 : d2 * (13 ^ 4 * 17 * 23 * 29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 13 ^ 4 * 17 * 23 * 29 * 31 * 37 * 41 * 43 ≤
        13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 13 ^ 4 * 17 * 23 * 29 * 31 * 37 * 41 * 43 = (13 ^ 4 * 17 * 23 * 29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h13_ge h17_ge) h23_ge) h29_ge) h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d2 * (13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6, d5, d4, d3]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d2 h1) hlt
  have hlt3 : d3 * (17 * 23 * 29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 17 * 23 * 29 * 31 * 37 * 41 * 43 ≤ 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 17 * 23 * 29 * 31 * 37 * 41 * 43 = (17 * 23 * 29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h17_ge h23_ge) h29_ge) h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d3 * (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6, d5, d4]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d3 h1) hlt
  have hlt4 : d4 * (23 * 29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 23 * 29 * 31 * 37 * 41 * 43 ≤ 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 23 * 29 * 31 * 37 * 41 * 43 = (23 * 29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_ge h29_ge) h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d4 * (23 ^ e5 * 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6, d5]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d4 h1) hlt
  have hlt5 : d5 * (29 * 31 * 37 * 41 * 43) < LIM := by
    have h1 : 29 * 31 * 37 * 41 * 43 ≤ 29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 29 * 31 * 37 * 41 * 43 = (29 * 31) * (37 * 41 * 43) := by ring
        _ ≤ (29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul h29_ge h31_ge) htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d5 * (29 ^ e6 * 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7, d6]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d5 h1) hlt
  have hlt6 : d6 * (31 * 37 * 41 * 43) < LIM := by
    have h1 : 31 * 37 * 41 * 43 ≤ 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 31 * 37 * 41 * 43 = 31 * (37 * 41 * 43) := by ring
        _ ≤ 31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul h31_ge htail
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d6 * (31 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d7]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d6 h1) hlt
  have hlt7 : d7 * (37 * 41 * 43) < LIM := by
    have h2 : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d7 htail) hlt
  have hbad2 := hbad_of (powSum 7 e2) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hbad3 := hbad_of (powSum 13 e3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hbad4 := hbad_of (powSum 17 e4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hbad5 := hbad_of (powSum 23 e5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hbad6 := hbad_of (powSum 29 e6) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hbad7 := hbad_of (powSum 31 e7) (dvd_mul_left _ _)
  have h2 := checkPowFixed_sound (by decide : 0 < 7) hlt2 hbad2 10 1 he2 (by simpa [checkAllB, powSum] using checkAllB_ok)
  have h3 := checkPowFixed_sound (by decide : 0 < 13) hlt3 hbad3 8 4 he3 h2
  have h4 := checkPowFixed_sound (by decide : 0 < 17) hlt4 hbad4 8 1 he4 (by simpa [powSum] using h3)
  have h5 := checkPowFixed_sound (by decide : 0 < 23) hlt5 hbad5 8 1 he5 (by simpa [powSum] using h4)
  have h6 := checkPowFixed_sound (by decide : 0 < 29) hlt6 hbad6 8 1 he6 (by simpa [powSum] using h5)
  have h7 := checkPowFixed_sound (by decide : 0 < 31) hlt7 hbad7 8 1 he7 (by simpa [powSum] using h6)
  change checkP8AllB d7 s7 = true at h7
  rw [checkP8AllB] at h7
  have hnotdef : ¬ s7 ≥ 2 * d7 := Nat.not_le.mpr hdef7
  simp only [hnotdef, ↓reduceIte] at h7
  set lo := max 37 (s7 / (2 * d7 - s7) + 1)
  set loOdd := if lo % 2 == 0 then lo + 1 else lo
  have hlo_le : lo ≤ p8 := max_le h37_8 (def_next_prime_lb hp8 he8 hdef7 hdef8)
  have hloOdd_le : loOdd ≤ p8 := by
    dsimp [loOdd]
    split_ifs with hev
    · have h0 : lo % 2 = 0 := beq_iff_eq.mp hev
      rcases hp8_odd with ⟨m, hm⟩; omega
    · exact hlo_le
  have hloOdd_odd : Odd loOdd := by
    dsimp [loOdd]
    split_ifs with hev
    · have h0 : lo % 2 = 0 := beq_iff_eq.mp hev
      exact ⟨lo / 2, by omega⟩
    · have h1 : lo % 2 = 1 := by
        have hne : lo % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.mpr h0)
        omega
      exact ⟨lo / 2, by omega⟩
  have hloOdd_2 : 2 ≤ loOdd := by
    have : 37 ≤ lo := le_max_left _ _
    dsimp [loOdd]; split_ifs <;> omega
  have hs7_gt6 : 6 < s7 := by
    have : 4 * 8 * 1 * 1 * 1 * 1 * 1 ≤ s7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4
        (powSum_ge_one_add 7 e2 he2)) (powSum_pos 13 e3)) (powSum_pos 17 e4)) (powSum_pos 23 e5))
        (powSum_pos 29 e6)) (powSum_pos 31 e7)
    omega
  exact checkP8Odd_sound hp8 hp8_odd h37_8 he8 hp9 hp9_odd h89 he9 hp10 h43_10 h910 he10
    hs7_gt6 hD7 hdef8 hdef9 hlt heq 180 loOdd hloOdd_odd hloOdd_2 hloOdd_le h7

/- ### Part 5: Sigma decomposition, E = 2 elimination, and remaining-case solver -/

private lemma sigma_decomp {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h37_8 : 37 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) :
    let d7 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7
    let d8 := d7 * p8 ^ e8
    let d9 := d8 * p9 ^ e9
    let n := d9 * p10 ^ e10
    sigma 1 d7 = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 ∧
    sigma 1 d8 = sigma 1 d7 * powSum p8 e8 ∧
    sigma 1 d9 = sigma 1 d8 * powSum p9 e9 ∧
    sigma 1 n = sigma 1 d9 * powSum p10 e10 := by
  intro d7 d8 d9 n
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_base : ∀ p : ℕ, p.Prime → 32 < p → d7.Coprime p := by
    intro p hp h32
    dsimp [d7]
    exact ((((((cop_p 3 p (by decide) hp (by omega)).mul_left
      ((cop_p 7 p (by decide) hp (by omega)).pow_left e2)).mul_left
      ((cop_p 13 p (by decide) hp (by omega)).pow_left e3)).mul_left
      ((cop_p 17 p (by decide) hp (by omega)).pow_left e4)).mul_left
      ((cop_p 23 p (by decide) hp (by omega)).pow_left e5)).mul_left
      ((cop_p 29 p (by decide) hp (by omega)).pow_left e6)).mul_left
      ((cop_p 31 p (by decide) hp (by omega)).pow_left e7)
  have hsig_d7 : sigma 1 d7 = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 := by
    dsimp [d7]
    have c1 : (3 : ℕ).Coprime (7 ^ e2) := (by decide : Nat.Coprime 3 7).pow_right e2
    have c2 : (3 * 7 ^ e2).Coprime (13 ^ e3) :=
      ((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).pow_right e3
    have c3 : (3 * 7 ^ e2 * 13 ^ e3).Coprime (17 ^ e4) :=
      (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 17).pow_left e3)).pow_right e4
    have c4 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime (23 ^ e5) :=
      ((((by decide : Nat.Coprime 3 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 23).pow_left e3)).mul_left
        ((by decide : Nat.Coprime 17 23).pow_left e4)).pow_right e5
    have c5 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5).Coprime (29 ^ e6) :=
      (((((by decide : Nat.Coprime 3 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 29).pow_left e3)).mul_left
        ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left
        ((by decide : Nat.Coprime 23 29).pow_left e5)).pow_right e6
    have c6 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6).Coprime (31 ^ e7) :=
      ((((((by decide : Nat.Coprime 3 31).mul_left ((by decide : Nat.Coprime 7 31).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 31).pow_left e3)).mul_left
        ((by decide : Nat.Coprime 17 31).pow_left e4)).mul_left
        ((by decide : Nat.Coprime 23 31).pow_left e5)).mul_left
        ((by decide : Nat.Coprime 29 31).pow_left e6)).pow_right e7
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime c6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c5,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c4,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c3,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c2,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c1,
      (by decide : sigma 1 3 = 4),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  have hcop8 : d7.Coprime (p8 ^ e8) := (hcop_base p8 hp8 (by omega)).pow_right e8
  have hcop9 : d8.Coprime (p9 ^ e9) :=
    ((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)).pow_right e9
  have hcop10 : d9.Coprime (p10 ^ e10) :=
    (((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)).pow_right e10
  refine ⟨hsig_d7, ?_, ?_, ?_⟩
  · dsimp [d8]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8, sigma_one_apply_prime_pow hp8]
  · dsimp [d9]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9, sigma_one_apply_prime_pow hp9]
  · dsimp [n]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop10, sigma_one_apply_prime_pow hp10]

private lemma no_E2_case {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (h37_8 : 37 ≤ p8) (he8 : 1 ≤ e8) (h41_9 : 41 ≤ p9) (he9 : 1 ≤ e9) (h43_10 : 43 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
      powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 2) : False := by
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
    powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have h3n : 3 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_right 3 _) _) _) _) _) _) _) _) _
  have h7n : 7 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he2)) 3) _) _) _) _) _) _) _) _
  have hnot3 : ¬ 3 ∣ S := by
    intro h3s
    have h32 : 3 ∣ 2 := by
      have := Nat.dvd_sub h3s (dvd_mul_of_dvd_right h3n 2)
      have heq2 : S - 2 * n = 2 := by rw [heq]; exact Nat.add_sub_cancel_left _ 2
      rwa [heq2] at this
    exact absurd (Nat.le_of_dvd (by decide) h32) (by decide)
  have hnot7 : ¬ 7 ∣ S := by
    intro h7s
    have h72 : 7 ∣ 2 := by
      have := Nat.dvd_sub h7s (dvd_mul_of_dvd_right h7n 2)
      have heq2 : S - 2 * n = 2 := by rw [heq]; exact Nat.add_sub_cancel_left _ 2
      rwa [heq2] at this
    exact absurd (Nat.le_of_dvd (by decide) h72) (by decide)
  have hps13_dvd : powSum 13 e3 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _
  have hps17_dvd : powSum 17 e4 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _
  have hps23_dvd : powSum 23 e5 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
  have hps29_dvd : powSum 29 e6 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _) _
  have he3_4 : 4 ≤ e3 := by
    by_contra hlt4
    have hc : e3 = 1 ∨ e3 = 2 ∨ e3 = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact hnot7 (dvd_trans ⟨2, by decide⟩ hps13_dvd)
    · exact hnot3 (dvd_trans ⟨61, by decide⟩ hps13_dvd)
    · exact hnot7 (dvd_trans ⟨340, by decide⟩ hps13_dvd)
  have he4_2 : 2 ≤ e4 := by
    by_contra hlt2; have : e4 = 1 := by omega
    subst this; exact hnot3 (dvd_trans ⟨6, by decide⟩ hps17_dvd)
  have he5_4 : 4 ≤ e5 := by
    by_contra hlt4
    have hc : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact hnot3 (dvd_trans ⟨8, by decide⟩ hps23_dvd)
    · exact hnot7 (dvd_trans ⟨79, by decide⟩ hps23_dvd)
    · exact hnot3 (dvd_trans ⟨4240, by decide⟩ hps23_dvd)
  have he6_2 : 2 ≤ e6 := by
    by_contra hlt2; have : e6 = 1 := by omega
    subst this; exact hnot3 (dvd_trans ⟨10, by decide⟩ hps29_dvd)
  have hmin : 3 * 7 * 13 ^ 4 * 17 ^ 2 * 23 ^ 4 * 29 ^ 2 * 31 * 37 * 41 * 43 ≤ n := by
    dsimp [n]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 3 (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        (Nat.pow_le_pow_right (by decide : 0 < 13) he3_4))
        (Nat.pow_le_pow_right (by decide : 0 < 17) he4_2))
        (Nat.pow_le_pow_right (by decide : 0 < 23) he5_4))
        (Nat.pow_le_pow_right (by decide : 0 < 29) he6_2))
        (Nat.le_self_pow (Nat.ne_of_gt he7) 31))
        (le_trans h37_8 (Nat.le_self_pow (Nat.ne_of_gt he8) p8)))
        (le_trans h41_9 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)))
        (le_trans h43_10 (Nat.le_self_pow (Nat.ne_of_gt he10) p10))
  have hbig : LIM < 3 * 7 * 13 ^ 4 * 17 ^ 2 * 23 ^ 4 * 29 ^ 2 * 31 * 37 * 41 * 43 := by norm_num
  omega

private lemma solve_remaining {e2 e3 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h37_8 : 37 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h41_9 : 41 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h43_10 : 43 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hrem : e3 = 1 ∨ (e3 = 2 ∧ (p8 = 37 ∨ p8 = 41 ∨ p8 = 43)) ∨ 3 ≤ e3)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (ha : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Abundant)
    (hdef_all : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Pseudoperfect := by
  by_contra hnot_pp
  set d5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
  set d6 := d5 * 29 ^ e6
  set d7 := d6 * 31 ^ e7
  set d8 := d7 * p8 ^ e8
  set d9 := d8 * p9 ^ e9
  set n := d9 * p10 ^ e10
  obtain ⟨hsig_d7, hsig_d8, hsig_d9, hsig_n⟩ :=
    sigma_decomp (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7)
      (e8 := e8) (e9 := e9) (e10 := e10) hp8 h37_8 hp9 h89 hp10 h910
  have hd7_pos : 0 < d7 := by dsimp [d7, d6, d5]; positivity
  have hd8_pos : 0 < d8 := Nat.mul_pos hd7_pos (pow_pos hp8.pos e8)
  have hd9_pos : 0 < d9 := Nat.mul_pos hd8_pos (pow_pos hp9.pos e9)
  have hn_pos : 0 < n := Nat.mul_pos hd9_pos (pow_pos hp10.pos e10)
  have hdef_sub : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha' hb hnab
    apply deficient_sigma (Nat.ne_of_gt ha')
    apply hdef_all a
    rw [Nat.mem_properDivisors]
    refine ⟨⟨b, hnab⟩, ?_⟩
    have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb ha'
    omega
  have hp8_gt1 : 1 < p8 ^ e8 := lt_of_lt_of_le (by decide : 1 < 37) (le_trans h37_8 (Nat.le_self_pow (by omega) p8))
  have hp9_gt1 : 1 < p9 ^ e9 := lt_of_lt_of_le (by decide : 1 < 41) (le_trans h41_9 (Nat.le_self_pow (by omega) p9))
  have hp10_gt1 : 1 < p10 ^ e10 := lt_of_lt_of_le (by decide : 1 < 43) (le_trans h43_10 (Nat.le_self_pow (by omega) p10))
  have hdef_d7 : sigma 1 d7 < 2 * d7 :=
    hdef_sub hd7_pos (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hp8_gt1 (le_of_lt hp9_gt1)) (le_of_lt hp10_gt1))
      (by dsimp [n, d9, d8]; ring)
  have hdef_d8 : sigma 1 d8 < 2 * d8 :=
    hdef_sub hd8_pos (one_lt_mul_of_lt_of_le hp9_gt1 (le_of_lt hp10_gt1)) (by dsimp [n, d9]; ring)
  have hdef_d9 : sigma 1 d9 < 2 * d9 := hdef_sub hd9_pos hp10_gt1 rfl
  have hab_s : 2 * n < sigma 1 n := abundant_sigma ha
  set E := sigma 1 n - 2 * n
  have hE_lt_n : 21 * E < n := by
    have hr10 := powSum_ratio_le (e := e10) hp10 (by decide : 2 ≤ 43) h43_10
    have h42 : sigma 1 n * 42 < 2 * n * 43 := by
      calc sigma 1 n * 42 = sigma 1 d9 * (powSum p10 e10 * (43 - 1)) := by rw [hsig_n]; ring
        _ ≤ sigma 1 d9 * (p10 ^ e10 * 43) := Nat.mul_le_mul_left _ hr10
        _ < (2 * d9) * (p10 ^ e10 * 43) := Nat.mul_lt_mul_of_pos_right hdef_d9 (Nat.mul_pos (pow_pos hp10.pos e10) (by decide))
        _ = 2 * n * 43 := by dsimp [n]; ring
    dsimp [E]; omega
  have hE_mod4 : E % 4 = 2 := by
    have hn_odd : Odd n := by
      have hd7_odd : Odd d7 := by
        dsimp [d7, d6, d5]
        exact ((((((by decide : Odd 3).mul ((by decide : Odd 7).pow)).mul
          ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul
          ((by decide : Odd 23).pow)).mul ((by decide : Odd 29).pow)).mul ((by decide : Odd 31).pow)
      exact ((hd7_odd.mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
    have h4_sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right 4 _) _) _) _) _) _) _) _) _
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_sig with ⟨q, hq⟩
    dsimp [E]; omega
  have h89_prod : 3676 ≤ p8 * p9 := by
    have hd9_exp : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
        powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
        2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      rw [hsig_d9, hsig_d8, hsig_d7] at hdef_d9
      exact hdef_d9
    exact p8_mul_p9_ge_3676 he2 he3 he4 he5 he6 he7 hp8 he8 hp9 he9 hd9_exp
  by_cases hE_big : 20 ≤ E
  · apply hnot_pp
    rcases covers_n_ge20 he2 he3 he4 he5 he6 he7 hp8 h37_8 he8 hp9 h41_9 h89 he9 hp10 h43_10 h910 he10 h89_prod hlt with
      ⟨SA, hn_le, hcov_n⟩
    change n ≤ 2 * SA at hn_le
    change Covers n 20 SA at hcov_n
    have hE_le_SA : E ≤ SA := by omega
    rcases hcov_n E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum ha (by omega) T hTsub hTsum
  · have hE_cases : E = 2 ∨ E = 6 ∨ E = 10 ∨ E = 14 ∨ E = 18 := by omega
    have hElt_n : sigma 1 n - 2 * n < n := by dsimp [E] at hE_lt_n; omega
    have hsig_add : sigma 1 n = 2 * n + E := by dsimp [E]; omega
    have hd5_dvd_n : d5 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right d5 _) _) _) _) _
    have h3n : 3 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _) hd5_dvd_n
    have h7n : 7 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he2)) _) _) _) _) hd5_dvd_n
    have h13n : 13 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 13 (Nat.ne_of_gt he3)) _) _) _) hd5_dvd_n
    have h17n : 17 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 17 (Nat.ne_of_gt he4)) _) _) hd5_dvd_n
    rcases hE_cases with hE2 | hE6 | hE10 | hE14 | hE18
    · have hsig_eq : sigma 1 n = 2 * n + 2 := by rw [hsig_add, hE2]
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7] at hsig_eq
      exact no_E2_case he2 he3 he4 he5 he6 he7 h37_8 he8 h41_9 he9 h43_10 he10 hlt hsig_eq
    · have hsig_eq : sigma 1 n = 2 * n + 6 := by rw [hsig_add, hE6]
      have hnot7_sig : ¬ 7 ∣ sigma 1 n := by
        intro h7s
        have h76 : 7 ∣ 6 := by
          have := Nat.dvd_sub h7s (dvd_mul_of_dvd_right h7n 2)
          have heq6 : sigma 1 n - 2 * n = 6 := by rw [hsig_eq]; exact Nat.add_sub_cancel_left _ 6
          rwa [heq6] at this
        exact absurd (Nat.le_of_dvd (by decide) h76) (by decide)
      have hps13_dvd : powSum 13 e3 ∣ sigma 1 n := by
        rw [hsig_n, hsig_d9, hsig_d8, hsig_d7]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7] at hsig_eq
      rw [hsig_d7] at hdef_d7
      rw [hsig_d8, hsig_d7] at hdef_d8
      rw [hsig_d9, hsig_d8, hsig_d7] at hdef_d9
      rcases hrem with he3_1 | ⟨he3_2, hp8_c⟩ | he3_3
      · exact hnot7_sig (dvd_trans (by rw [he3_1]; exact ⟨2, by decide⟩) hps13_dvd)
      · subst he3_2
        dsimp only [n, d9, d8, d7, d6, d5] at hdef_d7 hdef_d8 hdef_d9 hlt hsig_eq
        have h13sq : (13 : ℕ) ^ 2 = 169 := by decide
        have hps13sq : powSum 13 2 = 183 := by decide
        rw [h13sq] at hdef_d7 hdef_d8 hdef_d9 hlt hsig_eq
        rw [hps13sq] at hdef_d7 hdef_d8 hdef_d9 hsig_eq
        exact no_E6_caseA he2 he4 he5 he6 he7 hp8 hp8_c he8 hp9 hp9_odd h41_9 h89 he9 hp10 h43_10 h910 he10
          hdef_d7 hdef_d8 hdef_d9 hlt hsig_eq
      · have he3_4 : 4 ≤ e3 := by
          by_contra hlt4
          have he3_eq3 : e3 = 3 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt4)) he3_3
          exact hnot7_sig (dvd_trans (by rw [he3_eq3]; exact ⟨340, by decide⟩) hps13_dvd)
        exact no_E6_caseB he2 he3_4 he4 he5 he6 he7 hp8 hp8_odd h37_8 he8 hp9 hp9_odd h41_9 h89 he9
          hp10 h43_10 h910 he10 hdef_d7 hdef_d8 hdef_d9 hlt hsig_eq
    · apply hnot_pp
      refine pseudoperfect_of_divisor_sum ha hElt_n ({3, 7} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨h3n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h7n, Nat.ne_of_gt hn_pos⟩
      · change ({3, 7} : Finset ℕ).sum id = E
        rw [hE10]; decide
    · apply hnot_pp
      refine pseudoperfect_of_divisor_sum ha hElt_n ({1, 13} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h13n, Nat.ne_of_gt hn_pos⟩
      · change ({1, 13} : Finset ℕ).sum id = E
        rw [hE14]; decide
    · apply hnot_pp
      refine pseudoperfect_of_divisor_sum ha hElt_n ({1, 17} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h17n, Nat.ne_of_gt hn_pos⟩
      · change ({1, 17} : Finset ℕ).sum id = E
        rw [hE18]; decide

/- ### Part 6: Generic closes dispatcher and main connective assembly -/

private lemma odd_lt_add2 {a b : ℕ} (ha : Odd a) (hb : Odd b) (hlt : a < b) : a + 2 ≤ b := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; omega

private lemma prime_ge_of_gt_13 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h13 : 13 < p) : 17 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, hk⟩
  have : p = 15 := by omega
  rw [this] at hp; rcases hp.eq_one_or_self_of_dvd 3 ⟨5, rfl⟩ with h | h <;> omega

private lemma prime_ge_of_gt_17 {p : ℕ} (ho : Odd p) (h17 : 17 < p) : 19 ≤ p := by
  rcases ho with ⟨k, hk⟩; omega

private lemma prime_ge_of_gt_19 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h19 : 19 < p) : 23 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, hk⟩
  have : p = 21 := by omega
  rw [this] at hp; rcases hp.eq_one_or_self_of_dvd 3 ⟨7, rfl⟩ with h | h <;> omega

private lemma prime_ge_of_gt_23 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h23 : 23 < p) : 29 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, hk⟩
  have hc : p = 25 ∨ p = 27 := by omega
  rcases hc with h | h
  · rw [h] at hp; rcases hp.eq_one_or_self_of_dvd 5 ⟨5, rfl⟩ with h1 | h1 <;> omega
  · rw [h] at hp; rcases hp.eq_one_or_self_of_dvd 3 ⟨9, rfl⟩ with h1 | h1 <;> omega

private lemma prime_ge_of_gt_29 {p : ℕ} (ho : Odd p) (h29 : 29 < p) : 31 ≤ p := by
  rcases ho with ⟨k, hk⟩; omega

private lemma prime_ge_of_gt_31 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h31 : 31 < p) : 37 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, hk⟩
  have hc : p = 33 ∨ p = 35 := by omega
  rcases hc with h | h
  · rw [h] at hp; rcases hp.eq_one_or_self_of_dvd 3 ⟨11, rfl⟩ with h1 | h1 <;> omega
  · rw [h] at hp; rcases hp.eq_one_or_self_of_dvd 5 ⟨7, rfl⟩ with h1 | h1 <;> omega

private lemma prime_ge_of_gt_37 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h37 : 37 < p) : 41 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, hk⟩
  have : p = 39 := by omega
  rw [this] at hp; rcases hp.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h | h <;> omega

private lemma foldr_ys_ok : ∀ (ys : List (ℕ × ℕ)) (cutoff : ℕ),
    (∀ x ∈ ys, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    (∀ x ∈ ys, cutoff ≤ x.1) →
    ys.foldr (fun x rest c => c ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) cutoff
  | [], _, _, _, _ => trivial
  | x :: rest, cutoff, hall, hpw, hcut => by
    simp only [List.foldr_cons]
    have hx := hall x List.mem_cons_self
    have hx_cut : cutoff ≤ x.1 := hcut x List.mem_cons_self
    have hx_gt2 : 2 < x.1 := by
      have h2 := hx.1.two_le
      rcases hx.2.1 with ⟨k, hk⟩; omega
    have hpw' := List.pairwise_cons.mp hpw
    refine ⟨hx_cut, hx_gt2, hx.1, hx.2.1, hx.2.2, foldr_ys_ok rest (x.1 + 2)
      (fun y hy => hall y (List.mem_cons_of_mem x hy)) hpw'.2 ?_⟩
    intro y hy
    exact odd_lt_add2 hx.2.1 (hall y (List.mem_cons_of_mem x hy)).2.1 (hpw'.1 y hy)

private lemma cut_of_pairwise {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} {c : ℕ}
    (hxc : c ≤ x.1) (hpw : (x :: xs).Pairwise (fun a b => a.1 < b.1)) :
    ∀ y ∈ x :: xs, c ≤ y.1 := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hxc
  · exact le_trans hxc (le_of_lt ((List.pairwise_cons.mp hpw).1 y hy'))

private lemma closes_dispatch
    {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (hclose : ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False)
    {xs ys : List (ℕ × ℕ)} {n : ℕ}
    (hxs : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
    (hlen : ys.length = remaining)
    (hall : ∀ x ∈ xs ++ ys, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (hpw : (xs ++ ys).Pairwise (fun x y => x.1 < y.1))
    (hcut : ∀ y, ys.head? = some y → next ≤ y.1)
    (hprod : ((xs ++ ys).map fun (p, e) => p ^ e).prod = n)
    (hbound : n < bound) (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    n.Pseudoperfect := by
  by_contra hnot_pp
  have hys_all : ∀ x ∈ ys, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := fun x hx => hall x (List.mem_append_right xs hx)
  have hys_pw : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).2.1
  have hcut' : ∀ x ∈ ys, next ≤ x.1 := by
    cases ys with
    | nil => intro x hx; cases hx
    | cons y rest => exact cut_of_pairwise (hcut y rfl) hys_pw
  have hys_fold := foldr_ys_ok ys next hys_all hys_pw hcut'
  have hpr : ∀ x ∈ xs ++ ys, x.1.Prime := fun x hx => (hall x hx).1
  exact hclose xs ys ⟨hxs, hys_fold, hlen⟩ ⟨hpr, hpw⟩
    (hprod.symm ▸ hbound) (hprod.symm ▸ ⟨ha, hnot_pp⟩) (hprod.symm ▸ hprim)

private lemma odd_prime_of_dvd_odd {p n : ℕ} (hp : p.Prime) (hodd : Odd n) (hdvd : p ∣ n) : Odd p := by
  apply hp.odd_of_ne_two
  rintro rfl
  rcases hodd with ⟨k, hk⟩; rcases hdvd with ⟨m, hm⟩; omega

private lemma prime_ge_17_of_odd_ne {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) : 17 ≤ p := by
  have hne2 : p ≠ 2 := by rintro rfl; rcases ho with ⟨k, hk⟩; omega
  by_contra hlt; push Not at hlt
  interval_cases p <;> norm_num at hp <;> contradiction

private lemma finset_prod_10 {f : ℕ → ℕ} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ}
    (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5) (h56 : a5 < a6)
    (h67 : a6 < a7) (h78 : a7 < a8) (h89 : a8 < a9) (h910 : a9 < a10) :
    ({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} : Finset ℕ).prod f =
      f a1 * (f a2 * (f a3 * (f a4 * (f a5 * (f a6 * (f a7 * (f a8 * (f a9 * f a10)))))))) := by
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_singleton]

private lemma list10_pairwise {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ}
    (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5) (h56 : a5 < a6)
    (h67 : a6 < a7) (h78 : a7 < a8) (h89 : a8 < a9) (h910 : a9 < a10) :
    ([(a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5),
      (a6, b6), (a7, b7), (a8, b8), (a9, b9), (a10, b10)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro a ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma rem_case_of {e3 p8 : ℕ} (he3 : 1 ≤ e3) (hp8 : p8.Prime) (ho8 : Odd p8)
    (hp8_ge37 : 37 ≤ p8) (hnot6 : ¬ (e3 = 2 ∧ 45 ≤ p8)) :
    e3 = 1 ∨ (e3 = 2 ∧ (p8 = 37 ∨ p8 = 41 ∨ p8 = 43)) ∨ 3 ≤ e3 := by
  by_cases he3_1 : e3 = 1
  · exact Or.inl he3_1
  · by_cases he3_2 : e3 = 2
    · right; left
      have hp8_lt45 : p8 < 45 := by omega
      have hp8_c : p8 = 37 ∨ p8 = 41 ∨ p8 = 43 := by
        rcases ho8 with ⟨k, hk⟩
        have hc : p8 = 37 ∨ p8 = 39 ∨ p8 = 41 ∨ p8 = 43 := by omega
        rcases hc with h | h | h | h
        · exact Or.inl h
        · exfalso; rw [h] at hp8; rcases hp8.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h1' | h1' <;> omega
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact ⟨he3_2, hp8_c⟩
    · exact Or.inr (Or.inr (by omega))

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ⟨h1, h2, h3, h4, h5, h6⟩ n hbound hodd ha hprim h3_dvd hcard hn9 hn5 h7_dvd hn11 h13_dvd
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hsub : ({3, 7, 13} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp3, h3_dvd, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp7, h7_dvd, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp13, h13_dvd, hn0⟩
  set rem := n.primeFactors \ {3, 7, 13}
  have hrem_card : rem.card = 7 := by
    have h1' : rem.card = n.primeFactors.card - ({3, 7, 13} : Finset ℕ).card := by
      dsimp [rem]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h2' : ({3, 7, 13} : Finset ℕ).card = 3 := by decide
    rw [h1', h2', hcard]
  set ps := rem.sort (· ≤ ·)
  have hps_len : ps.length = 7 := by simpa [ps, Finset.length_sort] using hrem_card
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort rem)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 13 := by
    intro p hp
    have hrm : p ∈ rem := (Finset.mem_sort (· ≤ ·)).mp hp
    rw [Finset.mem_sdiff] at hrm
    have hnot : p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 13 := by
      have h := hrm.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h
    exact ⟨Nat.prime_of_mem_primeFactors hrm.1, Nat.dvd_of_mem_primeFactors hrm.1, hnot.1, hnot.2.1, hnot.2.2⟩
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, hps_eq⟩ :
      ∃ p4 p5 p6 p7 p8 p9 p10, ps = [p4, p5, p6, p7, p8, p9, p10] := by
    rcases ps with _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p4, p5, p6, p7, p8, p9, p10, rfl⟩
  rw [hps_eq] at hps_pw hps_mem
  have hm4 := hps_mem p4 (by simp)
  have hm5 := hps_mem p5 (by simp)
  have hm6 := hps_mem p6 (by simp)
  have hm7 := hps_mem p7 (by simp)
  have hm8 := hps_mem p8 (by simp)
  have hm9 := hps_mem p9 (by simp)
  have hm10 := hps_mem p10 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp hps_pw).1 p5 (by simp)
  have hpw5 := (List.pairwise_cons.mp hps_pw).2
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp hpw5).1 p6 (by simp)
  have hpw6 := (List.pairwise_cons.mp hpw5).2
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp hpw6).1 p7 (by simp)
  have hpw7 := (List.pairwise_cons.mp hpw6).2
  have hlt78 : p7 < p8 := (List.pairwise_cons.mp hpw7).1 p8 (by simp)
  have hpw8 := (List.pairwise_cons.mp hpw7).2
  have hlt89 : p8 < p9 := (List.pairwise_cons.mp hpw8).1 p9 (by simp)
  have hpw9 := (List.pairwise_cons.mp hpw8).2
  have hlt910 : p9 < p10 := (List.pairwise_cons.mp hpw9).1 p10 (by simp)
  have ho4 := odd_prime_of_dvd_odd hm4.1 hodd hm4.2.1
  have ho5 := odd_prime_of_dvd_odd hm5.1 hodd hm5.2.1
  have ho6 := odd_prime_of_dvd_odd hm6.1 hodd hm6.2.1
  have ho7 := odd_prime_of_dvd_odd hm7.1 hodd hm7.2.1
  have ho8 := odd_prime_of_dvd_odd hm8.1 hodd hm8.2.1
  have ho9 := odd_prime_of_dvd_odd hm9.1 hodd hm9.2.1
  have ho10 := odd_prime_of_dvd_odd hm10.1 hodd hm10.2.1
  have hp4_ge17 : 17 ≤ p4 :=
    prime_ge_17_of_odd_ne hm4.1 ho4 hm4.2.2.1 (by rintro rfl; exact hn5 hm4.2.1)
      hm4.2.2.2.1 (by rintro rfl; exact hn11 hm4.2.1) hm4.2.2.2.2
  set e1 := n.factorization 3
  set e2 := n.factorization 7
  set e3 := n.factorization 13
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  set e9 := n.factorization p9
  set e10 := n.factorization p10
  have he1 : e1 = 1 := by
    have hpos : 1 ≤ e1 := hp3.factorization_pos_of_dvd hn0 h3_dvd
    have hle1 : e1 < 2 := by
      by_contra hge; push Not at hge
      have h9dvd : 3 ^ 2 ∣ n := (hp3.pow_dvd_iff_le_factorization hn0).mpr hge
      exact hn9 h9dvd
    exact Nat.eq_of_le_of_lt_succ hpos hle1
  have he2 : 1 ≤ e2 := hp7.factorization_pos_of_dvd hn0 h7_dvd
  have he3 : 1 ≤ e3 := hp13.factorization_pos_of_dvd hn0 h13_dvd
  have he4 : 1 ≤ e4 := hm4.1.factorization_pos_of_dvd hn0 hm4.2.1
  have he5 : 1 ≤ e5 := hm5.1.factorization_pos_of_dvd hn0 hm5.2.1
  have he6 : 1 ≤ e6 := hm6.1.factorization_pos_of_dvd hn0 hm6.2.1
  have he7 : 1 ≤ e7 := hm7.1.factorization_pos_of_dvd hn0 hm7.2.1
  have he8 : 1 ≤ e8 := hm8.1.factorization_pos_of_dvd hn0 hm8.2.1
  have he9 : 1 ≤ e9 := hm9.1.factorization_pos_of_dvd hn0 hm9.2.1
  have he10 : 1 ≤ e10 := hm10.1.factorization_pos_of_dvd hn0 hm10.2.1
  have hpf_eq : n.primeFactors = {3, 7, 13, p4, p5, p6, p7, p8, p9, p10} := by
    ext q
    have hrem_mem : q ∈ rem ↔ q ∈ ps := (Finset.mem_sort (· ≤ ·)).symm
    rw [hps_eq] at hrem_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      by_cases hq3 : q = 3
      · exact Or.inl hq3
      · by_cases hq7 : q = 7
        · exact Or.inr (Or.inl hq7)
        · by_cases hq13 : q = 13
          · exact Or.inr (Or.inr (Or.inl hq13))
          · have hqr : q ∈ rem := Finset.mem_sdiff.mpr ⟨hq, by simp [hq3, hq7, hq13]⟩
            have hqp := hrem_mem.mp hqr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
            rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · intro hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact Nat.mem_primeFactors.mpr ⟨hm4.1, hm4.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm5.1, hm5.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm6.1, hm6.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm7.1, hm7.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm8.1, hm8.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm9.1, hm9.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm10.1, hm10.2.1, hn0⟩
  set L10 : List (ℕ × ℕ) := [(3, 1), (7, e2), (13, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
  have hprod_L10 : (L10.map fun (p, e) => p ^ e).prod = n := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hprod
    rw [finset_prod_10 (by decide) (by decide) (lt_of_lt_of_le (by decide) hp4_ge17)
      hlt45 hlt56 hlt67 hlt78 hlt89 hlt910] at hprod
    dsimp [L10]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have he1' : n.factorization 3 = 1 := he1
    rw [he1'] at hprod
    exact hprod
  have hall_L10 : ∀ x ∈ L10, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    intro x hx
    dsimp [L10] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hp3, ⟨1, rfl⟩, by decide⟩
    · exact ⟨hp7, ⟨3, rfl⟩, he2⟩
    · exact ⟨hp13, ⟨6, rfl⟩, he3⟩
    · exact ⟨hm4.1, ho4, he4⟩
    · exact ⟨hm5.1, ho5, he5⟩
    · exact ⟨hm6.1, ho6, he6⟩
    · exact ⟨hm7.1, ho7, he7⟩
    · exact ⟨hm8.1, ho8, he8⟩
    · exact ⟨hm9.1, ho9, he9⟩
    · exact ⟨hm10.1, ho10, he10⟩
  have hpw_L10 : L10.Pairwise (fun x y => x.1 < y.1) :=
    list10_pairwise (by decide) (by decide) (lt_of_lt_of_le (by decide) hp4_ge17)
      hlt45 hlt56 hlt67 hlt78 hlt89 hlt910
  -- Case split to dispatch h1..h6 and solve remaining cases
  by_cases hp4_17 : p4 = 17
  · subst hp4_17
    have hp5_ge19 : 19 ≤ p5 := prime_ge_of_gt_17 ho5 hlt45
    by_cases hp5_19 : p5 = 19
    · subst hp5_19
      have hp6_ge21 : 21 ≤ p6 := odd_lt_add2 ho5 ho6 hlt56
      exact closes_dispatch h2
        (xs := [(3, 1), (7, e2), (13, e3), (17, e4), (19, e5)])
        (ys := [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])
        (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
          (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
            (List.Forall₂.cons ⟨hp13, rfl, he3, by simp⟩
              (List.Forall₂.cons ⟨hm4.1, rfl, he4, by simp⟩
                (List.Forall₂.cons ⟨hm5.1, rfl, he5, by simp⟩ List.Forall₂.nil)))))
        rfl hall_L10 hpw_L10
        (by rintro _ ⟨⟩; exact hp6_ge21)
        hprod_L10 hbound ha hprim
    · have hp5_ge23 : 23 ≤ p5 := prime_ge_of_gt_19 hm5.1 ho5 (Nat.lt_of_le_of_ne hp5_ge19 (Ne.symm hp5_19))
      by_cases hp5_23 : p5 = 23
      · subst hp5_23
        have hp6_ge29 : 29 ≤ p6 := prime_ge_of_gt_23 hm6.1 ho6 hlt56
        by_cases hp6_29 : p6 = 29
        · subst hp6_29
          have hp7_ge31 : 31 ≤ p7 := prime_ge_of_gt_29 ho7 hlt67
          by_cases hp7_31 : p7 = 31
          · subst hp7_31
            have hp8_ge37 : 37 ≤ p8 := prime_ge_of_gt_31 hm8.1 ho8 hlt78
            have hp9_ge41 : 41 ≤ p9 := prime_ge_of_gt_37 hm9.1 ho9 (lt_of_le_of_lt hp8_ge37 hlt89)
            have hp10_ge43 : 43 ≤ p10 := le_trans (Nat.add_le_add_right hp9_ge41 2) (odd_lt_add2 ho9 ho10 hlt910)
            by_cases h6_case : e3 = 2 ∧ 45 ≤ p8
            · exact closes_dispatch h6
                (xs := [(3, 1), (7, e2), (13, e3), (17, e4), (23, e5), (29, e6), (31, e7)])
                (ys := [(p8, e8), (p9, e9), (p10, e10)])
                (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
                  (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
                    (List.Forall₂.cons ⟨hp13, rfl, le_of_eq h6_case.1.symm, fun _ => h6_case.1.symm⟩
                      (List.Forall₂.cons ⟨hm4.1, rfl, he4, by simp⟩
                        (List.Forall₂.cons ⟨hm5.1, rfl, he5, by simp⟩
                          (List.Forall₂.cons ⟨hm6.1, rfl, he6, by simp⟩
                            (List.Forall₂.cons ⟨hm7.1, rfl, he7, by simp⟩ List.Forall₂.nil)))))))
                rfl hall_L10 hpw_L10
                (by rintro _ ⟨⟩; exact h6_case.2)
                hprod_L10 hbound ha hprim
            · have hrem_case := rem_case_of he3 hm8.1 ho8 hp8_ge37 h6_case
              have hn_eq : n = 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 *
                  p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
                rw [← hprod_L10]; dsimp [L10]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one]; ring
              rw [hn_eq] at hbound ha hprim ⊢
              exact solve_remaining he2 he3 he4 he5 he6 he7 hm8.1 ho8 hp8_ge37 he8
                hm9.1 ho9 hp9_ge41 (odd_lt_add2 ho8 ho9 hlt89) he9
                hm10.1 ho10 hp10_ge43 (odd_lt_add2 ho9 ho10 hlt910) he10
                hrem_case hbound ha hprim
          · have hp7_ge33 : 33 ≤ p7 := odd_lt_add2 (by decide) ho7 (Nat.lt_of_le_of_ne hp7_ge31 (Ne.symm hp7_31))
            exact closes_dispatch h5
              (xs := [(3, 1), (7, e2), (13, e3), (17, e4), (23, e5), (29, e6)])
              (ys := [(p7, e7), (p8, e8), (p9, e9), (p10, e10)])
              (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
                (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
                  (List.Forall₂.cons ⟨hp13, rfl, he3, by simp⟩
                    (List.Forall₂.cons ⟨hm4.1, rfl, he4, by simp⟩
                      (List.Forall₂.cons ⟨hm5.1, rfl, he5, by simp⟩
                        (List.Forall₂.cons ⟨hm6.1, rfl, he6, by simp⟩ List.Forall₂.nil))))))
              rfl hall_L10 hpw_L10
              (by rintro _ ⟨⟩; exact hp7_ge33)
              hprod_L10 hbound ha hprim
        · have hp6_ge31 : 31 ≤ p6 := prime_ge_of_gt_29 ho6 (Nat.lt_of_le_of_ne hp6_ge29 (Ne.symm hp6_29))
          exact closes_dispatch h4
            (xs := [(3, 1), (7, e2), (13, e3), (17, e4), (23, e5)])
            (ys := [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])
            (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
              (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
                (List.Forall₂.cons ⟨hp13, rfl, he3, by simp⟩
                  (List.Forall₂.cons ⟨hm4.1, rfl, he4, by simp⟩
                    (List.Forall₂.cons ⟨hm5.1, rfl, he5, by simp⟩ List.Forall₂.nil)))))
            rfl hall_L10 hpw_L10
            (by rintro _ ⟨⟩; exact hp6_ge31)
            hprod_L10 hbound ha hprim
      · have hp5_ge25 : 25 ≤ p5 := odd_lt_add2 (by decide) ho5 (Nat.lt_of_le_of_ne hp5_ge23 (Ne.symm hp5_23))
        exact closes_dispatch h3
          (xs := [(3, 1), (7, e2), (13, e3), (17, e4)])
          (ys := [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])
          (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
            (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
              (List.Forall₂.cons ⟨hp13, rfl, he3, by simp⟩
                (List.Forall₂.cons ⟨hm4.1, rfl, he4, by simp⟩ List.Forall₂.nil))))
          rfl hall_L10 hpw_L10
          (by rintro _ ⟨⟩; exact hp5_ge25)
          hprod_L10 hbound ha hprim
  · have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt_17 ho4 (Nat.lt_of_le_of_ne hp4_ge17 (Ne.symm hp4_17))
    exact closes_dispatch h1
      (xs := [(3, 1), (7, e2), (13, e3)])
      (ys := [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])
      (List.Forall₂.cons ⟨hp3, rfl, le_refl 1, fun _ => rfl⟩
        (List.Forall₂.cons ⟨hp7, rfl, he2, by simp⟩
          (List.Forall₂.cons ⟨hp13, rfl, he3, by simp⟩ List.Forall₂.nil)))
      rfl hall_L10 hpw_L10
      (by rintro _ ⟨⟩; exact hp4_ge19)
      hprod_L10 hbound ha hprim

end Erdos470Conn3_7_13

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos470Conn3_7_13.main_solution
