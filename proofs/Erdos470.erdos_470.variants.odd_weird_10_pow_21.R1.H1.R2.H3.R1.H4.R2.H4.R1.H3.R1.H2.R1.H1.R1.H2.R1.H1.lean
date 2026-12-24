import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of `closes [(3, 2, false), (13, 1, false), (17, 1, false), (19, 1, false)] 21 5 (10 ^ 21)`.

1. The first 10 divisors of `M0 = 3^2 * 13 * 17 * 19 = 37791` cover `[48, 278]`, and greedy
   extension over the remaining 13 proper divisors yields `Covers M0 48 27681`.
2. `mul_lift_iter` lifts `3^(e1-2), 13^(e2-1), 17^(e3-1), 19^(e4-1)` via tiny residue-covering
   divisor subsets (`R <= 43`).
3. Abundancy and `n < 10^21` force `23 <= p5 <= 50`, `29 <= p6 <= 80`, `31 <= p7 <= 222`,
   `37 <= p8 <= 1131260`, and `2 * sigma(n) < 5 * n`, so `lift_prime_pow` lifts `p5^e5`,
   `p6^e6`, `p7^e7`, `p8^e8`, and (via a certified `V8_MAX = 256 * 10^9` check) `p9^e9`,
   covering every excess `E >= 48`.
4. For `E < 48`: `n < 10^21` forces `4 | sigma(n)` and hence `E % 4 = 2`, leaving only
   `E in {2, 6, 38}` not already covered by the first 10 divisors of `M0`. Since `9 | n`,
   `13 | n`, `17 | n`, and `p5, p6, p7 | n`, this forces `9, 13, 17, p5, p6, p7 nmid sigma(n)`
   (in particular `e1 >= 3` and `e3 >= 2`). A certified flat bounded check (using the unique
   candidate `p9 = sM / delta + 1` for `e9 >= 2`) rules out all `E < 48`.
-/

namespace OMA.Erdos470M37791

open ArithmeticFunction Finset

private abbrev M0 : ℕ := 37791
private abbrev L0 : ℕ := 48
private abbrev SA0 : ℕ := 27681
private abbrev LIM : ℕ := 1000000000000000000000
private abbrev V8_MAX : ℕ := 256000000000

/- ### Part 1: Basic powSum, sigma, deficient/abundant/pseudoperfect lemmas -/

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

private lemma powSum_add_two (p k : ℕ) :
    powSum p (k + 2) = p ^ (k + 2) + p ^ (k + 1) + powSum p k := by
  rw [powSum_add_pow, powSum_add_pow]; ring

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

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
    have h1 : (q - 1) * p + p = q * p := by
      cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by
      cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma even_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) : 2 ∣ powSum p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    change 2 ∣ (1 * p + 1)
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have heq : powSum p (2 * (k + 1) + 1) = powSum p (2 * k + 1) * (p * p) + (p + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

private lemma two_pow_mod_dvd_powSum {p e : ℕ} (hp : Odd p) : 2 ^ (e % 2) ∣ powSum p e := by
  by_cases h : e % 2 = 0
  · rw [h, pow_zero]; exact one_dvd _
  · have h1 : e % 2 = 1 := by omega
    rw [h1, pow_one]
    exact even_powSum_of_odd hp (Nat.odd_iff.mpr h1)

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

private lemma deficient_sigma {n : ℕ} (hn0 : n ≠ 0) (hd : n.Deficient) : sigma 1 n < 2 * n := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hn0]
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

/- ### Part 2: Bitmask DP + greedy extension for M0 = 37791 -/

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

private def divs10 : List ℕ :=
  [1, 3, 9, 13, 17, 19, 39, 51, 57, 117]

private def divs13 : List ℕ :=
  [153, 171, 221, 247, 323, 663, 741, 969, 1989, 2223, 2907, 4199, 12597]

private def checkDivs10 : Bool :=
  let b := ssBits divs10
  (List.range 279).all fun t =>
    if 48 ≤ t then b.testBit t else true

private lemma checkDivs10_ok : checkDivs10 = true := by decide +kernel
private lemma divs10_nodup : divs10.Nodup := by decide +kernel
private lemma divs13_nodup : divs13.Nodup := by decide +kernel
private lemma divs13_disj : ∀ d ∈ divs13, d ∉ divs10 := by decide +kernel
private lemma all_divs_dvd_M0 : ∀ d ∈ divs10 ++ divs13, d ∣ M0 := by decide +kernel
private lemma greedy13_ok : greedyCheck 48 278 divs13 SA0 = true := by decide +kernel

private lemma base_covers_M0 : Covers M0 L0 SA0 := by
  have hcov10 : CoversList divs10 48 278 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp checkDivs10_ok t (List.mem_range.mpr (by omega))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound divs10 divs10_nodup t h1
  have hcovAll := greedyCheck_sound divs13 divs10 278 SA0 (by decide) divs13_disj divs13_nodup hcov10 greedy13_ok
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M0 d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private def checkSmallGood : Bool :=
  let b := ssBits divs10
  (List.range 48).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6 || t == 38) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma checkSmallGood_ok : checkSmallGood = true := by decide +kernel

private lemma small_mod4_subset_sum {t : ℕ} (ht : t < 48) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne38 : t ≠ 38) :
    ∃ T ⊆ M0.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp checkSmallGood_ok t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6 || t == 38)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨⟨hne2, hne6⟩, hne38⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound divs10 divs10_nodup t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M0 d (List.mem_append_left divs13 (List.mem_toFinset.mp (hTsub hd))), by decide⟩

/- ### Part 3: ResCovers, mul_lift_iter, and lift_prime_pow -/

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

private lemma rc_3 : ResCovers (13 * 17 * 19) 3 14 :=
  resCovers_of_check (ds := [1, 13]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_13 : ResCovers (9 * 17 * 19) 13 37 :=
  resCovers_of_check (ds := [1, 3, 9, 17, 19]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers (9 * 13 * 19) 17 41 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 19]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_19 : ResCovers (9 * 13 * 17) 19 43 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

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

/- ### Part 4: Abundancy bounds, prime lists, and certified p9 gap check -/

private lemma mul8_le {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8

private lemma mul9_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8 * b9 :=
  Nat.mul_le_mul (mul8_le h1 h2 h3 h4 h5 h6 h7 h8) h9

private lemma aux_bounds {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp5_ge : 23 ≤ p5) (hp6_ge : 29 ≤ p6) (hp7_ge : 31 ≤ p7) (hp8_ge : 37 ≤ p8) (hp9_ge : 41 ≤ p9)
    (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7) (h78 : p7 + 2 ≤ p8) (h89 : p8 + 2 ≤ p9)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
           powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    p5 ≤ 50 ∧ p6 ≤ 80 ∧ p7 ≤ 222 ∧ p8 ≤ 1131260 ∧
      2 * (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
           powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) <
      5 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 17) (by decide) (le_refl 17)
  have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 19) (by decide) (le_refl 19)
  have hc14 := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
  set P := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set S := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hmul_gen : ∀ q5 q6 q7 q8 q9,
      2 ≤ q5 → q5 ≤ p5 → 2 ≤ q6 → q6 ≤ p6 → 2 ≤ q7 → q7 ≤ p7 →
      2 ≤ q8 → q8 ≤ p8 → 2 ≤ q9 → q9 ≤ p9 →
      S * (6912 * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)) ≤
      P * (12597 * q5 * q6 * q7 * q8 * q9) := by
    intro q5 q6 q7 q8 q9 hq5_2 hq5 hq6_2 hq6 hq7_2 hq7 hq8_2 hq8 hq9_2 hq9
    have r5 := powSum_ratio_le (e := e5) hp5 hq5_2 hq5
    have r6 := powSum_ratio_le (e := e6) hp6 hq6_2 hq6
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
    have hc := Nat.mul_le_mul hc14
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)) r9)
    calc S * (6912 * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1))
        = (((powSum 3 e1 * (3 - 1)) * (powSum 13 e2 * (13 - 1))) *
           ((powSum 17 e3 * (17 - 1)) * (powSum 19 e4 * (19 - 1)))) *
          ((((powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1))) *
            ((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)))) *
           (powSum p9 e9 * (q9 - 1))) := by dsimp [S]; ring
      _ ≤ (((3 ^ e1 * 3) * (13 ^ e2 * 13)) * ((17 ^ e3 * 17) * (19 ^ e4 * 19))) *
          ((((p5 ^ e5 * q5) * (p6 ^ e6 * q6)) * ((p7 ^ e7 * q7) * (p8 ^ e8 * q8))) *
           (p9 ^ e9 * q9)) := hc
      _ = P * (12597 * q5 * q6 * q7 * q8 * q9) := by dsimp [P]; ring
  have hp5_le : p5 ≤ 50 := by
    by_contra! hgt
    have hle := hmul_gen 51 53 55 57 59 (by decide) (by omega) (by decide) (by omega)
      (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 12597 * 51 * 53 * 55 * 57 * 59 ≤
        2 * (6912 * (51 - 1) * (53 - 1) * (55 - 1) * (57 - 1) * (59 - 1)) := by decide
    have hcontra : S * (6912 * (51 - 1) * (53 - 1) * (55 - 1) * (57 - 1) * (59 - 1)) ≤
        (2 * P) * (6912 * (51 - 1) * (53 - 1) * (55 - 1) * (57 - 1) * (59 - 1)) := by
      calc _ ≤ P * (12597 * 51 * 53 * 55 * 57 * 59) := hle
        _ ≤ P * (2 * (6912 * (51 - 1) * (53 - 1) * (55 - 1) * (57 - 1) * (59 - 1))) :=
            Nat.mul_le_mul_left P hnum
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp6_le : p6 ≤ 80 := by
    by_contra! hgt
    have hle := hmul_gen 23 81 83 85 87 (by decide) hp5_ge (by decide) (by omega)
      (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 12597 * 23 * 81 * 83 * 85 * 87 ≤
        2 * (6912 * (23 - 1) * (81 - 1) * (83 - 1) * (85 - 1) * (87 - 1)) := by decide
    have hcontra : S * (6912 * (23 - 1) * (81 - 1) * (83 - 1) * (85 - 1) * (87 - 1)) ≤
        (2 * P) * (6912 * (23 - 1) * (81 - 1) * (83 - 1) * (85 - 1) * (87 - 1)) := by
      calc _ ≤ P * (12597 * 23 * 81 * 83 * 85 * 87) := hle
        _ ≤ P * (2 * (6912 * (23 - 1) * (81 - 1) * (83 - 1) * (85 - 1) * (87 - 1))) :=
            Nat.mul_le_mul_left P hnum
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp7_le : p7 ≤ 222 := by
    by_contra! hgt
    have hle := hmul_gen 23 29 223 225 227 (by decide) hp5_ge (by decide) hp6_ge
      (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 12597 * 23 * 29 * 223 * 225 * 227 ≤
        2 * (6912 * (23 - 1) * (29 - 1) * (223 - 1) * (225 - 1) * (227 - 1)) := by decide
    have hcontra : S * (6912 * (23 - 1) * (29 - 1) * (223 - 1) * (225 - 1) * (227 - 1)) ≤
        (2 * P) * (6912 * (23 - 1) * (29 - 1) * (223 - 1) * (225 - 1) * (227 - 1)) := by
      calc _ ≤ P * (12597 * 23 * 29 * 223 * 225 * 227) := hle
        _ ≤ P * (2 * (6912 * (23 - 1) * (29 - 1) * (223 - 1) * (225 - 1) * (227 - 1))) :=
            Nat.mul_le_mul_left P hnum
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 1131260 := by
    by_contra! hgt
    have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
      calc a ≤ q := ha
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have h3 : 9 ≤ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    have h13 : 13 ≤ 13 ^ e2 := hpow 13 e2 13 (by decide) (le_refl _) he2
    have h17 : 17 ≤ 17 ^ e3 := hpow 17 e3 17 (by decide) (le_refl _) he3
    have h19 : 19 ≤ 19 ^ e4 := hpow 19 e4 19 (by decide) (le_refl _) he4
    have h5 : 23 ≤ p5 ^ e5 := hpow p5 e5 23 (by decide) hp5_ge he5
    have h6 : 29 ≤ p6 ^ e6 := hpow p6 e6 29 (by decide) hp6_ge he6
    have h7 : 31 ≤ p7 ^ e7 := hpow p7 e7 31 (by decide) hp7_ge he7
    have h8 : 1131261 ≤ p8 ^ e8 := hpow p8 e8 1131261 (by decide) (by omega) he8
    have h9 : 1131263 ≤ p9 ^ e9 := hpow p9 e9 1131263 (by decide) (by omega) he9
    have hmul : 9 * 13 * 17 * 19 * 23 * 29 * 31 * 1131261 * 1131263 ≤ P :=
      mul9_le h3 h13 h17 h19 h5 h6 h7 h8 h9
    have hbig : LIM ≤ 9 * 13 * 17 * 19 * 23 * 29 * 31 * 1131261 * 1131263 := by decide
    omega
  have h25 : 2 * S < 5 * P := by
    have hle := hmul_gen 23 29 31 37 41 (by decide) hp5_ge (by decide) hp6_ge
      (by decide) hp7_ge (by decide) hp8_ge (by decide) hp9_ge
    have hnum : 2 * (12597 * 23 * 29 * 31 * 37 * 41) <
        5 * (6912 * (23 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2))
        (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos hp5.pos e5))
        (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
    have hlt : 2 * S * (6912 * (23 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1)) <
        5 * P * (6912 * (23 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1)) := by
      calc _ = 2 * (S * (6912 * (23 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1))) := by ring
        _ ≤ 2 * (P * (12597 * 23 * 29 * 31 * 37 * 41)) := Nat.mul_le_mul_left 2 hle
        _ = P * (2 * (12597 * 23 * 29 * 31 * 37 * 41)) := by ring
        _ < P * (5 * (6912 * (23 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1))) :=
            Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp5_le, hp6_le, hp7_le, hp8_le, h25⟩

private def smallPrimes59 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def checkPrimeListFast (ps : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun p =>
    if lo ≤ p then
      smallPrimes59.any (fun d => d < p && p % d == 0) || ps.contains p
    else true

private lemma mem_of_checkPrimeListFast {ps : List ℕ} {lo hi p : ℕ}
    (hchk : checkPrimeListFast ps lo hi = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) : p ∈ ps := by
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (Nat.lt_succ_of_le hhi))
  simp only [hlo, ↓reduceIte, Bool.or_eq_true] at h1
  rcases h1 with hcomp | hmem
  · rcases List.any_eq_true.mp hcomp with ⟨d, hd_mem, hd_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hd2 : 2 ≤ d := by
      have hall : smallPrimes59.all (fun x => decide (2 ≤ x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_ok.2
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h | h <;> omega
  · exact List.mem_of_elem_eq_true hmem

private def primes23_50 : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47]

private def primes29_80 : List ℕ :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def primes31_222 : List ℕ :=
  [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def primes37_330 : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

private def primesAll : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
   461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
   599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
   859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123,
   1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
   1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
   1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
   1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
   2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
   2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
   2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677,
   2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969,
   2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
   3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
   3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491,
   3499, 3511, 3517, 3527, 3529]

private lemma checkP23_50_ok : checkPrimeListFast primes23_50 23 50 = true := by decide +kernel
private lemma checkP29_80_ok : checkPrimeListFast primes29_80 29 80 = true := by decide +kernel
private lemma checkP31_222_ok : checkPrimeListFast primes31_222 31 222 = true := by decide +kernel
private lemma checkP37_330_ok : checkPrimeListFast primes37_330 37 330 = true := by decide +kernel
private lemma checkPAll_ok : checkPrimeListFast primesAll 23 3530 = true := by decide +kernel

private def checkP9GapFor (c3 s3 : ℕ) : Bool :=
  let m4 := 9 * c3 * 13 * 17 * 19
  let s4 := s3 * 14 * 18 * 20
  let sa4 := SA0 * c3
  primes23_50.all fun p5 =>
    let m5 := m4 * p5; let s5 := s4 * (p5 + 1); let sa5 := sa4 * p5
    if V8_MAX ≤ m5 * (p5 + 2) * (p5 + 4) * (p5 + 6) then true
    else primes29_80.all fun p6 =>
      if p6 < p5 + 2 then true
      else
        let m6 := m5 * p6; let s6 := s5 * (p6 + 1); let sa6 := sa5 * p6
        if V8_MAX ≤ m6 * (p6 + 2) * (p6 + 4) then true
        else primes31_222.all fun p7 =>
          if p7 < p6 + 2 then true
          else
            let m7 := m6 * p7; let s7 := s6 * (p7 + 1); let sa7 := sa6 * p7
            if V8_MAX ≤ m7 * (p7 + 2) then true
            else primes37_330.all fun p8 =>
              if p8 < p7 + 2 then true
              else
                let m8 := m7 * p8
                if V8_MAX ≤ m8 then true
                else
                  let s8 := s7 * (p8 + 1)
                  let sa8 := sa7 * p8
                  if 2 * m8 ≤ s8 then true
                  else
                    let delta := 2 * m8 - s8
                    decide (48 * (s8 + 2 * delta) ≤ delta * (sa8 + 1))

private lemma checkP9Gap_ok : checkP9GapFor 1 13 = true ∧ checkP9GapFor 3 40 = true := by
  decide +kernel

private lemma p9_gap_holds
    {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_lo : 23 ≤ p5) (hp5_hi : p5 ≤ 50) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : 29 ≤ p6) (hp6_hi : p6 ≤ 80) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 31 ≤ p7) (hp7_hi : p7 ≤ 222) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_lo : 37 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (he9 : 1 ≤ e9)
    (hM_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
              powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
              2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
           powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    48 * (p9 + 1) ≤
      (SA0 * 3 ^ (e1 - 2) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1)) *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 + 1 := by
  set m8 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set s8 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8
  set sa4 := SA0 * 3 ^ (e1 - 2) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1)
  set sa8 := sa4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8
  have hsa8_ge : sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 ≤ sa8 := by
    dsimp [sa8]
    have h5 := pow_le_powSum p5 e5
    have h6 := pow_le_powSum p6 e6
    have h7 := pow_le_powSum p7 e7
    have h8 := pow_le_powSum p8 e8
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl sa4) h5) h6) h7) h8
  have hM0_sa4 : M0 * sa4 = SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4) := by
    have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
    have h3 : 9 * 3 ^ (e1 - 2) = 3 ^ e1 := by
      calc 9 * 3 ^ (e1 - 2) = 3 ^ 2 * 3 ^ (e1 - 2) := by rw [h9eq]
        _ = 3 ^ (2 + (e1 - 2)) := (pow_add 3 2 (e1 - 2)).symm
        _ = 3 ^ e1 := by rw [Nat.add_sub_of_le he1]
    have h13 : 13 * 13 ^ (e2 - 1) = 13 ^ e2 := by
      calc 13 * 13 ^ (e2 - 1) = 13 ^ 1 * 13 ^ (e2 - 1) := by ring
        _ = 13 ^ (1 + (e2 - 1)) := (pow_add 13 1 (e2 - 1)).symm
        _ = 13 ^ e2 := by rw [Nat.add_sub_of_le he2]
    have h17 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by
      calc 17 * 17 ^ (e3 - 1) = 17 ^ 1 * 17 ^ (e3 - 1) := by ring
        _ = 17 ^ (1 + (e3 - 1)) := (pow_add 17 1 (e3 - 1)).symm
        _ = 17 ^ e3 := by rw [Nat.add_sub_of_le he3]
    have h19 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by
      calc 19 * 19 ^ (e4 - 1) = 19 ^ 1 * 19 ^ (e4 - 1) := by ring
        _ = 19 ^ (1 + (e4 - 1)) := (pow_add 19 1 (e4 - 1)).symm
        _ = 19 ^ e4 := by rw [Nat.add_sub_of_le he4]
    calc M0 * sa4 = SA0 * ((9 * 3 ^ (e1 - 2)) * (13 * 13 ^ (e2 - 1)) *
            (17 * 17 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1))) := by dsimp [M0, sa4]; ring
      _ = SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4) := by rw [h3, h13, h17, h19]
  by_cases hbig : V8_MAX ≤ m8
  · by_contra! hlt
    have hm8_sa : SA0 * m8 ≤ M0 * sa8 := by
      calc SA0 * m8 = (SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4)) *
              (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by dsimp [m8]; ring
        _ = (M0 * sa4) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by rw [← hM0_sa4]
        _ = M0 * (sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
        _ ≤ M0 * sa8 := Nat.mul_le_mul_left M0 hsa8_ge
    have hp9_le : m8 * p9 < LIM := by
      have hp9_pow : p9 ≤ p9 ^ e9 := by
        calc p9 = p9 ^ 1 := (pow_one p9).symm
          _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
      calc m8 * p9 ≤ m8 * p9 ^ e9 := Nat.mul_le_mul_left m8 hp9_pow
        _ < LIM := hn_lt
    have h1 : SA0 * m8 * m8 < M0 * 48 * LIM + M0 * 48 * m8 := by
      have hsa_lt : sa8 < 48 * (p9 + 1) := by omega
      calc SA0 * m8 * m8 ≤ M0 * sa8 * m8 := Nat.mul_le_mul_right m8 hm8_sa
        _ < M0 * (48 * (p9 + 1)) * m8 := by
            have hm8_pos : 0 < m8 := by omega
            have hM0_pos : 0 < M0 := by decide
            exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsa_lt hM0_pos) hm8_pos
        _ = M0 * 48 * (m8 * p9 + m8) := by ring
        _ < M0 * 48 * (LIM + m8) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        _ = M0 * 48 * LIM + M0 * 48 * m8 := by ring
    have h2 : M0 * 48 * LIM + M0 * 48 * m8 ≤ SA0 * m8 * m8 := by
      have hnum : M0 * 48 * LIM ≤ (SA0 * V8_MAX - M0 * 48) * V8_MAX := by decide
      have hSV : SA0 * V8_MAX ≤ SA0 * m8 := Nat.mul_le_mul_left SA0 hbig
      have hle1 : SA0 * V8_MAX - M0 * 48 ≤ SA0 * m8 - M0 * 48 := Nat.sub_le_sub_right hSV _
      have hle2 : (SA0 * V8_MAX - M0 * 48) * V8_MAX ≤ (SA0 * m8 - M0 * 48) * m8 :=
        Nat.mul_le_mul hle1 hbig
      have hsub : M0 * 48 ≤ SA0 * m8 := le_trans (by decide : M0 * 48 ≤ SA0 * V8_MAX) hSV
      have heq : (SA0 * m8 - M0 * 48) * m8 + M0 * 48 * m8 = SA0 * m8 * m8 := by
        rw [← add_mul, Nat.sub_add_cancel hsub]
      omega
    omega
  · push Not at hbig
    have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
      calc a ≤ q := ha
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have h3_lb : 9 ≤ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    have h13_lb : 13 ≤ 13 ^ e2 := hpow 13 e2 13 (by decide) (le_refl _) he2
    have h17_lb : 17 ≤ 17 ^ e3 := hpow 17 e3 17 (by decide) (le_refl _) he3
    have h19_lb : 19 ≤ 19 ^ e4 := hpow 19 e4 19 (by decide) (le_refl _) he4
    have h5_lb : 23 ≤ p5 ^ e5 := hpow p5 e5 23 (by decide) hp5_lo he5
    have h6_lb : 29 ≤ p6 ^ e6 := hpow p6 e6 29 (by decide) hp6_lo he6
    have h7_lb : 31 ≤ p7 ^ e7 := hpow p7 e7 31 (by decide) hp7_lo he7
    have h8_lb : 37 ≤ p8 ^ e8 := hpow p8 e8 37 (by decide) hp8_lo he8
    have he1_le : e1 ≤ 3 := by
      by_contra! hgt
      have h81 : 81 ≤ 3 ^ e1 := calc 81 = 3 ^ 4 := by decide
        _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) hgt
      have hmul : 81 * 13 * 17 * 19 * 23 * 29 * 31 * 37 ≤ m8 :=
        mul8_le h81 h13_lb h17_lb h19_lb h5_lb h6_lb h7_lb h8_lb
      have hV : V8_MAX ≤ 81 * 13 * 17 * 19 * 23 * 29 * 31 * 37 := by decide
      omega
    have he2_eq : e2 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e2 := by omega
      have hsq : 169 ≤ 13 ^ e2 := calc 169 = 13 ^ 2 := by decide
        _ ≤ 13 ^ e2 := Nat.pow_le_pow_right (by decide) h2
      have hmul : 9 * 169 * 17 * 19 * 23 * 29 * 31 * 37 ≤ m8 :=
        mul8_le h3_lb hsq h17_lb h19_lb h5_lb h6_lb h7_lb h8_lb
      have hV : V8_MAX ≤ 9 * 169 * 17 * 19 * 23 * 29 * 31 * 37 := by decide
      omega
    have he3_eq : e3 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e3 := by omega
      have hsq : 289 ≤ 17 ^ e3 := calc 289 = 17 ^ 2 := by decide
        _ ≤ 17 ^ e3 := Nat.pow_le_pow_right (by decide) h2
      have hmul : 9 * 13 * 289 * 19 * 23 * 29 * 31 * 37 ≤ m8 :=
        mul8_le h3_lb h13_lb hsq h19_lb h5_lb h6_lb h7_lb h8_lb
      have hV : V8_MAX ≤ 9 * 13 * 289 * 19 * 23 * 29 * 31 * 37 := by decide
      omega
    have he4_eq : e4 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e4 := by omega
      have hsq : 361 ≤ 19 ^ e4 := calc 361 = 19 ^ 2 := by decide
        _ ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) h2
      have hmul : 9 * 13 * 17 * 361 * 23 * 29 * 31 * 37 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb hsq h5_lb h6_lb h7_lb h8_lb
      have hV : V8_MAX ≤ 9 * 13 * 17 * 361 * 23 * 29 * 31 * 37 := by decide
      omega
    have he5_eq : e5 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e5 := by omega
      have hsq : 529 ≤ p5 ^ e5 := calc 529 = 23 ^ 2 := by decide
        _ ≤ p5 ^ 2 := Nat.pow_le_pow_left hp5_lo 2
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos h2
      have hmul : 9 * 13 * 17 * 19 * 529 * 29 * 31 * 37 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb h19_lb hsq h6_lb h7_lb h8_lb
      have hV : V8_MAX ≤ 9 * 13 * 17 * 19 * 529 * 29 * 31 * 37 := by decide
      omega
    have he6_eq : e6 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e6 := by omega
      have hsq : 841 ≤ p6 ^ e6 := calc 841 = 29 ^ 2 := by decide
        _ ≤ p6 ^ 2 := Nat.pow_le_pow_left hp6_lo 2
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos h2
      have hmul : 9 * 13 * 17 * 19 * 23 * 841 * 31 * 37 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb h19_lb h5_lb hsq h7_lb h8_lb
      have hV : V8_MAX ≤ 9 * 13 * 17 * 19 * 23 * 841 * 31 * 37 := by decide
      omega
    have he7_eq : e7 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e7 := by omega
      have hsq : 961 ≤ p7 ^ e7 := calc 961 = 31 ^ 2 := by decide
        _ ≤ p7 ^ 2 := Nat.pow_le_pow_left hp7_lo 2
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos h2
      have hmul : 9 * 13 * 17 * 19 * 23 * 29 * 961 * 37 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb h19_lb h5_lb h6_lb hsq h8_lb
      have hV : V8_MAX ≤ 9 * 13 * 17 * 19 * 23 * 29 * 961 * 37 := by decide
      omega
    have he8_eq : e8 = 1 := by
      by_contra hne
      have h2 : 2 ≤ e8 := by omega
      have hsq : 1369 ≤ p8 ^ e8 := calc 1369 = 37 ^ 2 := by decide
        _ ≤ p8 ^ 2 := Nat.pow_le_pow_left hp8_lo 2
        _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos h2
      have hmul : 9 * 13 * 17 * 19 * 23 * 29 * 31 * 1369 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb h19_lb h5_lb h6_lb h7_lb hsq
      have hV : V8_MAX ≤ 9 * 13 * 17 * 19 * 23 * 29 * 31 * 1369 := by decide
      omega
    have hp8_hi : p8 ≤ 330 := by
      by_contra! hgt
      have h8_big : 331 ≤ p8 ^ e8 := hpow p8 e8 331 (by decide) hgt he8
      have hmul : 9 * 13 * 17 * 19 * 23 * 29 * 31 * 331 ≤ m8 :=
        mul8_le h3_lb h13_lb h17_lb h19_lb h5_lb h6_lb h7_lb h8_big
      have hV : V8_MAX ≤ 9 * 13 * 17 * 19 * 23 * 29 * 31 * 331 := by decide
      omega
    have hp5_mem : p5 ∈ primes23_50 := mem_of_checkPrimeListFast checkP23_50_ok hp5 hp5_lo hp5_hi
    have hp6_mem : p6 ∈ primes29_80 := mem_of_checkPrimeListFast checkP29_80_ok hp6 hp6_lo hp6_hi
    have hp7_mem : p7 ∈ primes31_222 := mem_of_checkPrimeListFast checkP31_222_ok hp7 hp7_lo hp7_hi
    have hp8_mem : p8 ∈ primes37_330 := mem_of_checkPrimeListFast checkP37_330_ok hp8 hp8_lo hp8_hi
    set delta := 2 * m8 - s8
    have hdelta_pos : 0 < delta := by omega
    have hr9 := powSum_mul_pred_lt p9 e9 hp9.two_le
    have hdp9 : delta * (p9 - 1) < s8 := by
      have hmul : 2 * (m8 * p9 ^ e9) * (p9 - 1) < s8 * (p9 * p9 ^ e9) := by
        calc 2 * (m8 * p9 ^ e9) * (p9 - 1)
            < s8 * powSum p9 e9 * (p9 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp9.two_le; omega)
          _ = s8 * (powSum p9 e9 * (p9 - 1)) := by ring
          _ < s8 * (p9 * p9 ^ e9) := by
              have hs8_pos : 0 < s8 := by
                dsimp [s8]
                exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                  (Nat.mul_pos (powSum_pos 3 e1) (powSum_pos 13 e2)) (powSum_pos 17 e3))
                  (powSum_pos 19 e4)) (powSum_pos p5 e5)) (powSum_pos p6 e6))
                  (powSum_pos p7 e7)) (powSum_pos p8 e8)
              exact Nat.mul_lt_mul_of_pos_left hr9 hs8_pos
      have hmul' : (2 * m8 * (p9 - 1)) * p9 ^ e9 < (s8 * p9) * p9 ^ e9 := by
        convert hmul using 1 <;> ring
      have hlt' : 2 * m8 * (p9 - 1) < s8 * p9 := Nat.lt_of_mul_lt_mul_right hmul'
      have h1 : s8 * (p9 - 1) + delta * (p9 - 1) = 2 * m8 * (p9 - 1) := by
        rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hM_def)]
      have h2 : s8 * (p9 - 1) + s8 = s8 * p9 := by
        cases p9 with | zero => have := hp9.two_le; omega | succ m => simp [Nat.mul_succ]
      omega
    have h48_check : 48 * (s8 + 2 * delta) ≤ delta * (sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 + 1) := by
      have extract_chk : ∀ c3 s3, checkP9GapFor c3 s3 = true →
          m8 = 9 * c3 * 13 * 17 * 19 * p5 * p6 * p7 * p8 →
          s8 = s3 * 14 * 18 * 20 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (p8 + 1) →
          sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 = SA0 * c3 * p5 * p6 * p7 * p8 →
          48 * (s8 + 2 * delta) ≤ delta * (sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 + 1) := by
        intro c3 s3 hchk hm8_eq hs8_eq hsa_eq
        have h5 := List.all_eq_true.mp hchk p5 hp5_mem
        dsimp only at h5
        have hnot5 : ¬ V8_MAX ≤ 9 * c3 * 13 * 17 * 19 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) := by
          have : 9 * c3 * 13 * 17 * 19 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) ≤ m8 := by
            rw [hm8_eq]; gcongr <;> omega
          omega
        rw [if_neg hnot5] at h5
        have h6 := List.all_eq_true.mp h5 p6 hp6_mem
        rw [if_neg (by omega : ¬ p6 < p5 + 2)] at h6
        have hnot6 : ¬ V8_MAX ≤ 9 * c3 * 13 * 17 * 19 * p5 * p6 * (p6 + 2) * (p6 + 4) := by
          have : 9 * c3 * 13 * 17 * 19 * p5 * p6 * (p6 + 2) * (p6 + 4) ≤ m8 := by
            rw [hm8_eq]; gcongr; omega
          omega
        rw [if_neg hnot6] at h6
        have h7 := List.all_eq_true.mp h6 p7 hp7_mem
        rw [if_neg (by omega : ¬ p7 < p6 + 2)] at h7
        have hnot7 : ¬ V8_MAX ≤ 9 * c3 * 13 * 17 * 19 * p5 * p6 * p7 * (p7 + 2) := by
          have : 9 * c3 * 13 * 17 * 19 * p5 * p6 * p7 * (p7 + 2) ≤ m8 := by
            rw [hm8_eq]; gcongr
          omega
        rw [if_neg hnot7] at h7
        have h8 := List.all_eq_true.mp h7 p8 hp8_mem
        rw [if_neg (by omega : ¬ p8 < p7 + 2)] at h8
        rw [← hm8_eq, if_neg (by omega : ¬ V8_MAX ≤ m8)] at h8
        rw [← hs8_eq, if_neg (by omega : ¬ 2 * m8 ≤ s8)] at h8
        rw [← hsa_eq] at h8
        exact of_decide_eq_true h8
      have he1_cases : e1 = 2 ∨ e1 = 3 := by omega
      rcases he1_cases with rfl | rfl
      · exact extract_chk 1 13 checkP9Gap_ok.1
          (by dsimp [m8]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; ring)
          (by dsimp [s8]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; simp [powSum])
          (by dsimp [sa4]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; ring)
      · exact extract_chk 3 40 checkP9Gap_ok.2
          (by dsimp [m8]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; ring)
          (by dsimp [s8]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; simp [powSum])
          (by dsimp [sa4]; rw [he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq]; ring)
    have hmul_goal : delta * (48 * (p9 + 1)) ≤ delta * (sa8 + 1) := by
      have hp9_eq : delta * (p9 + 1) = delta * (p9 - 1) + 2 * delta := by
        cases p9 with | zero => have := hp9.two_le; omega | succ m => simp; ring
      calc delta * (48 * (p9 + 1)) = 48 * (delta * (p9 + 1)) := by ring
        _ = 48 * (delta * (p9 - 1) + 2 * delta) := by rw [hp9_eq]
        _ ≤ 48 * (s8 + 2 * delta) := Nat.mul_le_mul_left 48 (by omega)
        _ ≤ delta * (sa4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 + 1) := h48_check
        _ ≤ delta * (sa8 + 1) := Nat.mul_le_mul_left delta (by omega)
    exact Nat.le_of_mul_le_mul_left hmul_goal hdelta_pos

/- ### Part 5: Flat certified checker for E < 48 with 9, 13, 17, p5, p6, p7 nmid sigma(n) -/

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma mem_gt_of_isStrictSorted : ∀ {a : ℕ} {xs : List ℕ},
    isStrictSorted (a :: xs) = true → ∀ x ∈ xs, a < x
  | _, [], _, _, h => by simp at h
  | a, b :: rest, hs, x, hx => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hs.1
    · exact lt_trans hs.1 (mem_gt_of_isStrictSorted hs.2 x hmem)

private lemma isStrictSorted_tail : ∀ {a : ℕ} {xs : List ℕ},
    isStrictSorted (a :: xs) = true → isStrictSorted xs = true
  | _, [], _ => rfl
  | _, _ :: _, hs => by
    simp only [isStrictSorted, Bool.and_eq_true] at hs
    exact hs.2

private def checkE9 (M sM p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, p9e, s9 =>
    if LIM ≤ M * p9e then true
    else
      let n := M * p9e
      let sn := sM * s9
      if sn ≤ 2 * n || 48 ≤ sn - 2 * n then
        checkE9 M sM p9 k (p9e * p9) (s9 * p9 + 1)
      else false

private def checkM (M sM p8 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else
    let delta := 2 * M - sM
    if sM ≤ delta * (p8 + 1) then true
    else if delta < 48 || sM % delta < 48 then false
    else
      let p9 := sM / delta + 1
      if p9 < p8 + 2 || LIM ≤ M * (p9 * p9) then true
      else checkE9 M sM p9 6 (p9 * p9) (p9 * p9 + p9 + 1)

private def loopE8 (m7 s7 lim8 p5 p6 p7 p8 : ℕ) (has3 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim8 < pe then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 13 == 0 || se % 17 == 0 ||
                 se % p5 == 0 || se % p6 == 0 || se % p7 == 0
      let ok := if bad then true else checkM (m7 * pe) (s7 * se) p8
      if ok then loopE8 m7 s7 lim8 p5 p6 p7 p8 has3 k (pe * p8) (se * p8 + 1) else false

private def loopP8 (m7 s7 d7 lim7 p5 p6 p7 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] => lim7 < 3531 * 3533 || s7 * (2 * 3531 + 1) ≤ d7 * (3531 * 3531 - 1)
  | p8 :: rest =>
    if lim7 < p8 * (p8 + 2) || s7 * (2 * p8 + 1) ≤ d7 * (p8 * p8 - 1) then true
    else
      let lim8 := (LIM - 1) / (m7 * (p8 + 2))
      let ok :=
        if has3 && p8 % 3 == 2 then
          if lim8 < p8 * p8 then true
          else loopE8 m7 s7 lim8 p5 p6 p7 p8 has3 6 (p8 * p8) (p8 * p8 + p8 + 1)
        else
          loopE8 m7 s7 lim8 p5 p6 p7 p8 has3 8 p8 (p8 + 1)
      if ok then loopP8 m7 s7 d7 lim7 p5 p6 p7 has3 rest else false

private def loopE7 (m6 s6 p5 p6 p7 : ℕ) (has3 : Bool) (rest7 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m6 * pe * ((p7 + 2) * (p7 + 4)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 13 == 0 || se % 17 == 0 || se % p5 == 0 || se % p6 == 0
      let ok :=
        if bad then true
        else
          let m7 := m6 * pe
          let s7 := s6 * se
          if 2 * m7 ≤ s7 then true
          else loopP8 m7 s7 (2 * m7 - s7) ((LIM - 1) / m7) p5 p6 p7 (has3 || se % 3 == 0) rest7
      if ok then loopE7 m6 s6 p5 p6 p7 has3 rest7 k (pe * p7) (se * p7 + 1) else false

private def loopP7 (m6 s6 p5 p6 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] => true
  | p7 :: rest =>
    if 222 < p7 then true
    else if s6 * (p7 * (p7 + 2) * (p7 + 4)) ≤ 2 * m6 * ((p7 - 1) * (p7 + 1) * (p7 + 3)) then true
    else if loopE7 m6 s6 p5 p6 p7 has3 rest 8 p7 (p7 + 1) then loopP7 m6 s6 p5 p6 has3 rest else false

private def loopE6 (m5 s5 p5 p6 : ℕ) (has3 : Bool) (rest6 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m5 * pe * ((p6 + 2) * (p6 + 4) * (p6 + 6)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 13 == 0 || se % 17 == 0 || se % p5 == 0
      let ok := if bad then true else loopP7 (m5 * pe) (s5 * se) p5 p6 (has3 || se % 3 == 0) rest6
      if ok then loopE6 m5 s5 p5 p6 has3 rest6 k (pe * p6) (se * p6 + 1) else false

private def loopP6 (m5 s5 p5 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] => true
  | p6 :: rest =>
    if 80 < p6 then true
    else if s5 * (p6 * (p6 + 2) * (p6 + 4) * (p6 + 6)) ≤
            2 * m5 * ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5)) then true
    else if loopE6 m5 s5 p5 p6 has3 rest 8 p6 (p6 + 1) then loopP6 m5 s5 p5 has3 rest else false

private def loopE5 (m4 s4 p5 : ℕ) (has3 : Bool) (rest5 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m4 * pe * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 13 == 0 || se % 17 == 0
      let ok := if bad then true else loopP6 (m4 * pe) (s4 * se) p5 (has3 || se % 3 == 0) rest5
      if ok then loopE5 m4 s4 p5 has3 rest5 k (pe * p5) (se * p5 + 1) else false

private def loopP5 (m4 s4 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] => true
  | p5 :: rest =>
    if 50 < p5 then true
    else if s4 * (p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) ≤
            2 * m4 * ((p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7)) then true
    else if loopE5 m4 s4 p5 has3 rest 8 p5 (p5 + 1) then loopP5 m4 s4 has3 rest else false

private def loopE4 (m3 s3 : ℕ) (has3 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m3 * pe * (23 * 29 * 31 * 37 * 41) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) || se % 13 == 0 || se % 17 == 0
      let ok := if bad then true else loopP5 (m3 * pe) (s3 * se) (has3 || se % 3 == 0) primesAll
      if ok then loopE4 m3 s3 has3 k (pe * 19) (se * 19 + 1) else false

private def loopE3 (m2 s2 : ℕ) (has3 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m2 * pe * (19 * 23 * 29 * 31 * 37 * 41) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) || se % 13 == 0 || se % 17 == 0
      let ok := if bad then true else loopE4 (m2 * pe) (s2 * se) (has3 || se % 3 == 0) 8 19 20
      if ok then loopE3 m2 s2 has3 k (pe * 17) (se * 17 + 1) else false

private def loopE2 (m1 s1 : ℕ) (has3 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ m1 * pe * (289 * 19 * 23 * 29 * 31 * 37 * 41) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) || se % 13 == 0 || se % 17 == 0
      let ok := if bad then true else loopE3 (m1 * pe) (s1 * se) (has3 || se % 3 == 0) 8 289 307
      if ok then loopE2 m1 s1 has3 k (pe * 13) (se * 13 + 1) else false

private def loopE1 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ pe * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41) then true
    else
      let bad := se % 9 == 0 || se % 13 == 0 || se % 17 == 0
      let ok := if bad then true else loopE2 pe se (se % 3 == 0) 8 13 14
      if ok then loopE1 k (pe * 3) (se * 3 + 1) else false

private lemma primesAll_sorted : isStrictSorted primesAll = true := by decide +kernel
private lemma primesAll_le : primesAll.all (fun x => decide (x ≤ 3530)) = true := by decide +kernel
private lemma primesAll_ge23 : primesAll.all (fun x => decide (23 ≤ x)) = true := by decide +kernel
private lemma loopE1_ok : loopE1 20 27 40 = true := by decide +kernel

private lemma div_lim_lt_iff {A B : ℕ} (hA : 0 < A) : (LIM - 1) / A < B ↔ LIM ≤ A * B := by
  rw [Nat.div_lt_iff_lt_mul hA, mul_comm]
  have : 0 < LIM := by decide
  omega

private lemma bad3_false {curS se : ℕ} {has3 : Bool}
    (hhas3 : has3 = true ↔ 3 ∣ curS)
    (hnot9 : ¬ 9 ∣ curS * se) :
    (if has3 then se % 3 == 0 else se % 9 == 0) = false := by
  cases h : has3
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
    intro hmod
    exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) curS)
  · simp only [↓reduceIte, beq_eq_false_iff_ne]
    intro hmod
    have h3a : 3 ∣ curS := hhas3.mp h
    have h3b : 3 ∣ se := Nat.dvd_of_mod_eq_zero hmod
    rcases h3a with ⟨x, hx⟩; rcases h3b with ⟨y, hy⟩
    exact hnot9 ⟨x * y, by rw [hx, hy]; ring⟩

private lemma has3_step {curS se : ℕ} {has3 : Bool} (hhas3 : has3 = true ↔ 3 ∣ curS) :
    (has3 || se % 3 == 0) = true ↔ 3 ∣ curS * se := by
  rw [Bool.or_eq_true, beq_iff_eq, hhas3, Nat.Prime.dvd_mul (by decide : Nat.Prime 3)]
  simp only [Nat.dvd_iff_mod_eq_zero]

private lemma checkE9_sound {M sM p9 : ℕ} (hp9 : 1 ≤ p9) :
    ∀ k e0,
      checkE9 M sM p9 k (p9 ^ e0) (powSum p9 e0) = true →
      ∀ e, e0 ≤ e → M * p9 ^ e < LIM → 2 * (M * p9 ^ e) < sM * powSum p9 e →
        48 ≤ sM * powSum p9 e - 2 * (M * p9 ^ e)
  | 0, _, h => by simp [checkE9] at h
  | k + 1, e0, h => by
    intro e he hlt hab
    simp only [checkE9] at h
    by_cases hstop : LIM ≤ M * p9 ^ e0
    · have hpow : p9 ^ e0 ≤ p9 ^ e := Nat.pow_le_pow_right hp9 he
      have : M * p9 ^ e0 ≤ M * p9 ^ e := Nat.mul_le_mul_left M hpow
      omega
    · rw [if_neg hstop] at h
      by_cases hcond : (sM * powSum p9 e0 ≤ 2 * (M * p9 ^ e0) ||
          48 ≤ sM * powSum p9 e0 - 2 * (M * p9 ^ e0)) = true
      · rw [if_pos hcond] at h
        by_cases heq : e = e0
        · subst heq
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with hle | h48
          · omega
          · exact h48
        · have h2 : checkE9 M sM p9 k (p9 ^ (e0 + 1)) (powSum p9 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact checkE9_sound hp9 k (e0 + 1) h2 e (by omega) hlt hab
      · rw [if_neg hcond] at h; simp at h

private lemma checkM_sound {M sM p8 p9 e9 : ℕ}
    (hchk : checkM M sM p8 = true)
    (hsM48 : 48 ≤ sM) (hdef : sM < 2 * M) (hp9 : p9.Prime)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hlt : M * p9 ^ e9 < LIM) (hab : 2 * (M * p9 ^ e9) < sM * powSum p9 e9) :
    48 ≤ sM * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  simp only [checkM] at hchk
  have hnot1 : ¬ 2 * M ≤ sM := by omega
  rw [if_neg hnot1] at hchk
  set delta := 2 * M - sM
  by_cases hsmall : sM ≤ delta * (p8 + 1)
  · have hsp : sM * (p8 + 2) ≤ 2 * M * (p8 + 1) := by
      have : sM * (p8 + 1) + delta * (p8 + 1) = 2 * M * (p8 + 1) := by
        rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
      have : sM * (p8 + 1) + sM = sM * (p8 + 2) := by ring
      omega
    have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p8 + 2) h89
    have hcontra : sM * powSum p9 e9 * (p8 + 1) ≤ 2 * (M * p9 ^ e9) * (p8 + 1) := by
      calc sM * powSum p9 e9 * (p8 + 1) = sM * (powSum p9 e9 * ((p8 + 2) - 1)) := by simp; ring
        _ ≤ sM * (p9 ^ e9 * (p8 + 2)) := Nat.mul_le_mul_left sM hr9
        _ = (sM * (p8 + 2)) * p9 ^ e9 := by ring
        _ ≤ (2 * M * (p8 + 1)) * p9 ^ e9 := Nat.mul_le_mul_right _ hsp
        _ = 2 * (M * p9 ^ e9) * (p8 + 1) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by omega)
    omega
  · rw [if_neg hsmall] at hchk
    by_cases hbad : (delta < 48 || sM % delta < 48) = true
    · rw [if_pos hbad] at hchk; simp at hchk
    · rw [if_neg hbad] at hchk
      have hgood : 48 ≤ delta ∧ 48 ≤ sM % delta := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        omega
      by_cases he1 : e9 = 1
      · subst he1
        have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
        rw [hps1, pow_one] at hab ⊢
        set E := sM * (p9 + 1) - 2 * (M * p9)
        have hEq : sM = E + delta * p9 := by
          have h1 : delta * p9 + sM * p9 = 2 * (M * p9) := by
            have : (delta + sM) * p9 = (2 * M) * p9 := by
              dsimp [delta]; rw [Nat.sub_add_cancel (le_of_lt hdef)]
            linarith
          have h2 : sM * (p9 + 1) = sM * p9 + sM := by ring
          omega
        by_contra! hlt48
        have hmod : sM % delta = E := by
          rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have he9_ge2 : 2 ≤ e9 := by omega
        by_cases hdp : delta * p9 ≤ sM
        · obtain ⟨k, rfl⟩ : ∃ k, e9 = k + 2 := ⟨e9 - 2, by omega⟩
          rw [powSum_add_two]
          have h2M : 2 * M = sM + delta := by dsimp [delta]; omega
          have h1 : 2 * (M * p9 ^ (k + 2)) = sM * p9 ^ (k + 2) + (delta * p9) * p9 ^ (k + 1) := by
            calc 2 * (M * p9 ^ (k + 2)) = (2 * M) * p9 ^ (k + 2) := by ring
              _ = (sM + delta) * p9 ^ (k + 2) := by rw [h2M]
              _ = sM * p9 ^ (k + 2) + (delta * p9) * p9 ^ (k + 1) := by ring
          have h2 : (delta * p9) * p9 ^ (k + 1) ≤ sM * p9 ^ (k + 1) :=
            Nat.mul_le_mul_right _ hdp
          have h3 : sM ≤ sM * powSum p9 k := Nat.le_mul_of_pos_right sM (powSum_pos p9 k)
          have h4 : sM * (p9 ^ (k + 2) + p9 ^ (k + 1) + powSum p9 k) =
              sM * p9 ^ (k + 2) + sM * p9 ^ (k + 1) + sM * powSum p9 k := by ring
          omega
        · push Not at hdp
          have hr9 := powSum_mul_pred_lt p9 e9 hp9.two_le
          have hdp_lo : delta * (p9 - 1) < sM := by
            have hsM_pos : 0 < sM := by omega
            have hmul : 2 * (M * p9 ^ e9) * (p9 - 1) < sM * (p9 * p9 ^ e9) := by
              calc 2 * (M * p9 ^ e9) * (p9 - 1)
                  < sM * powSum p9 e9 * (p9 - 1) :=
                      Nat.mul_lt_mul_of_pos_right hab (by have := hp9.two_le; omega)
                _ = sM * (powSum p9 e9 * (p9 - 1)) := by ring
                _ < sM * (p9 * p9 ^ e9) := Nat.mul_lt_mul_of_pos_left hr9 hsM_pos
            have hmul' : (2 * M * (p9 - 1)) * p9 ^ e9 < (sM * p9) * p9 ^ e9 := by
              convert hmul using 1 <;> ring
            have hlt' : 2 * M * (p9 - 1) < sM * p9 := Nat.lt_of_mul_lt_mul_right hmul'
            have h1 : sM * (p9 - 1) + delta * (p9 - 1) = 2 * M * (p9 - 1) := by
              rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
            have h2 : sM * (p9 - 1) + sM = sM * p9 := by
              cases p9 with | zero => have := hp9.two_le; omega | succ m => simp [Nat.mul_succ]
            omega
          have hp9_eq : p9 = sM / delta + 1 := by
            have hdelta_pos : 0 < delta := by omega
            have hlo : p9 - 1 ≤ sM / delta := (Nat.le_div_iff_mul_le hdelta_pos).mpr (by rw [mul_comm]; omega)
            have hhi : sM / delta < p9 := (Nat.div_lt_iff_lt_mul hdelta_pos).mpr (by rw [mul_comm]; exact hdp)
            have := hp9.two_le
            omega
          rw [← hp9_eq] at hchk
          by_cases hstop : (p9 < p8 + 2 || LIM ≤ M * (p9 * p9)) = true
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
            rcases hstop with hlt89 | hbig
            · omega
            · have hsq : p9 * p9 ≤ p9 ^ e9 := by
                calc p9 * p9 = p9 ^ 2 := (sq p9).symm
                  _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9_ge2
              have : M * (p9 * p9) ≤ M * p9 ^ e9 := Nat.mul_le_mul_left M hsq
              omega
          · rw [if_neg hstop] at hchk
            have he9_chk : checkE9 M sM p9 6 (p9 ^ 2) (powSum p9 2) = true := by
              have hps2 : powSum p9 2 = p9 * p9 + p9 + 1 := by simp [powSum]; ring
              simpa [sq, hps2] using hchk
            exact checkE9_sound hp9.pos 6 2 he9_chk e9 he9_ge2 hlt hab

private lemma loopE8_sound {m7 s7 lim8 p5 p6 p7 p8 : ℕ} {has3 : Bool}
    (hp8 : 1 ≤ p8) (hhas3 : has3 = true ↔ 3 ∣ s7) :
    ∀ k e0,
      loopE8 m7 s7 lim8 p5 p6 p7 p8 has3 k (p8 ^ e0) (powSum p8 e0) = true →
      ∀ e8, e0 ≤ e8 → p8 ^ e8 ≤ lim8 →
        ¬ 9 ∣ s7 * powSum p8 e8 → ¬ 13 ∣ powSum p8 e8 → ¬ 17 ∣ powSum p8 e8 →
        ¬ p5 ∣ powSum p8 e8 → ¬ p6 ∣ powSum p8 e8 → ¬ p7 ∣ powSum p8 e8 →
        checkM (m7 * p8 ^ e8) (s7 * powSum p8 e8) p8 = true
  | 0, _, h => by simp [loopE8] at h
  | k + 1, e0, h => by
    intro e8 he hle h9 h13 h17 hp5d hp6d hp7d
    simp only [loopE8] at h
    by_cases hstop : lim8 < p8 ^ e0
    · have hpow : p8 ^ e0 ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8 he
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p8 e0 % 3 == 0 else powSum p8 e0 % 9 == 0) ||
          powSum p8 e0 % 13 == 0 || powSum p8 e0 % 17 == 0 ||
          powSum p8 e0 % p5 == 0 || powSum p8 e0 % p6 == 0 || powSum p8 e0 % p7 == 0) = true
        then true else checkM (m7 * p8 ^ e0) (s7 * powSum p8 e0) p8) = true
      · rw [if_pos hok] at h
        by_cases heq : e8 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p8 e8 % 3 == 0 else powSum p8 e8 % 9 == 0) ||
              powSum p8 e8 % 13 == 0 || powSum p8 e8 % 17 == 0 ||
              powSum p8 e8 % p5 == 0 || powSum p8 e8 % p6 == 0 || powSum p8 e8 % p7 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm),
                      fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => hp6d (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => hp7d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok
          simpa using hok
        · have h2 : loopE8 m7 s7 lim8 p5 p6 p7 p8 has3 k (p8 ^ (e0 + 1)) (powSum p8 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE8_sound hp8 hhas3 k (e0 + 1) h2 e8 (by omega) hle h9 h13 h17 hp5d hp6d hp7d
      · rw [if_neg hok] at h; simp at h

private lemma loopP8_sound {m7 s7 p5 p6 p7 p8 e8 p9 e9 : ℕ} {has3 : Bool}
    (hm7_pos : 0 < m7) (hs7_48 : 48 ≤ s7) (hdef7 : s7 < 2 * m7)
    (hhas3 : has3 = true ↔ 3 ∣ s7)
    (hp8 : p8.Prime) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hM_def : s7 * powSum p8 e8 < 2 * (m7 * p8 ^ e8))
    (hlt : m7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hab : 2 * (m7 * p8 ^ e8 * p9 ^ e9) < s7 * powSum p8 e8 * powSum p9 e9)
    (hnot9 : ¬ 9 ∣ s7 * powSum p8 e8)
    (hnot13 : ¬ 13 ∣ powSum p8 e8) (hnot17 : ¬ 17 ∣ powSum p8 e8)
    (hnot5 : ¬ p5 ∣ powSum p8 e8) (hnot6 : ¬ p6 ∣ powSum p8 e8) (hnot7 : ¬ p7 ∣ powSum p8 e8) :
    ∀ ps : List ℕ, isStrictSorted ps = true →
      ps.all (fun x => decide (x ≤ 3530)) = true →
      ps.all (fun x => decide (23 ≤ x)) = true →
      (p8 ∈ ps ∨ 3531 ≤ p8) →
      loopP8 m7 s7 (2 * m7 - s7) ((LIM - 1) / m7) p5 p6 p7 has3 ps = true →
      48 ≤ s7 * powSum p8 e8 * powSum p9 e9 - 2 * (m7 * p8 ^ e8 * p9 ^ e9) := by
  set d7 := 2 * m7 - s7
  have kill_bound : ∀ q, 2 ≤ q → q ≤ p8 →
      ¬ ((LIM - 1) / m7 < q * (q + 2) ∨ s7 * (2 * q + 1) ≤ d7 * (q * q - 1)) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hab_cut
    · rw [div_lim_lt_iff hm7_pos] at hbig
      have hq8 : q ≤ p8 ^ e8 := calc q ≤ p8 := hqp
        _ = p8 ^ 1 := (pow_one p8).symm
        _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he8
      have hq9 : q + 2 ≤ p9 ^ e9 := calc q + 2 ≤ p9 := by omega
        _ = p9 ^ 1 := (pow_one p9).symm
        _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
      have : m7 * (q * (q + 2)) ≤ m7 * p8 ^ e8 * p9 ^ e9 := by
        calc m7 * (q * (q + 2)) = m7 * q * (q + 2) := by ring
          _ ≤ m7 * p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul (Nat.mul_le_mul_left m7 hq8) hq9
      omega
    · have hqq : (q - 1) * (q + 1) = q * q - 1 := by
        cases q with
        | zero => omega
        | succ m =>
          have h1 : (m + 1) * (m + 1) = m * (m + 2) + 1 := by ring
          rw [Nat.add_sub_cancel, h1, Nat.add_sub_cancel]
      have hcut : s7 * q * (q + 2) ≤ 2 * m7 * (q - 1) * (q + 1) := by
        have h2m : 2 * m7 = s7 + d7 := by dsimp [d7]; omega
        have h1 : 2 * m7 * (q - 1) * (q + 1) = s7 * (q * q - 1) + d7 * (q * q - 1) := by
          calc 2 * m7 * (q - 1) * (q + 1) = (s7 + d7) * ((q - 1) * (q + 1)) := by rw [h2m]; ring
            _ = (s7 + d7) * (q * q - 1) := by rw [hqq]
            _ = _ := by ring
        have h2 : s7 * q * (q + 2) = s7 * (q * q - 1) + s7 * (2 * q + 1) := by
          have hqeq : q * (q + 2) = (q * q - 1) + (2 * q + 1) := by
            cases q with
            | zero => omega
            | succ m =>
              have hm : (m + 1) * (m + 1) = m * (m + 2) + 1 := by ring
              rw [hm, Nat.add_sub_cancel]; ring
          calc s7 * q * (q + 2) = s7 * (q * (q + 2)) := by ring
            _ = s7 * ((q * q - 1) + (2 * q + 1)) := by rw [hqeq]
            _ = _ := by ring
        omega
      have r8 := powSum_ratio_le (e := e8) hp8 hq2 hqp
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 2) (by omega)
      have hc := Nat.mul_le_mul r8 r9
      have hcontra : (s7 * powSum p8 e8 * powSum p9 e9) * ((q - 1) * (q + 1)) ≤
          (2 * (m7 * p8 ^ e8 * p9 ^ e9)) * ((q - 1) * (q + 1)) := by
        calc (s7 * powSum p8 e8 * powSum p9 e9) * ((q - 1) * (q + 1))
            = s7 * ((powSum p8 e8 * (q - 1)) * (powSum p9 e9 * ((q + 2) - 1))) := by simp; ring
          _ ≤ s7 * ((p8 ^ e8 * q) * (p9 ^ e9 * (q + 2))) := Nat.mul_le_mul_left s7 hc
          _ = (s7 * q * (q + 2)) * (p8 ^ e8 * p9 ^ e9) := by ring
          _ ≤ (2 * m7 * (q - 1) * (q + 1)) * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_right _ hcut
          _ = (2 * (m7 * p8 ^ e8 * p9 ^ e9)) * ((q - 1) * (q + 1)) := by ring
      have hpos : 0 < (q - 1) * (q + 1) := Nat.mul_pos (by omega) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem hchk
    rcases hmem with hnil | hge
    · simp at hnil
    · simp only [loopP8, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_bound 3531 (by decide) hge)
  | cons q rest ih =>
    intro hsort hle3530 hge23 hmem hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle3530 hge23
    simp only [loopP8] at hchk
    have hq_le_p8 : q ≤ p8 := by
      rcases hmem with h | h
      · simp only [List.mem_cons] at h
        rcases h with rfl | hrest
        · exact le_refl _
        · exact le_of_lt (mem_gt_of_isStrictSorted hsort p8 hrest)
      · omega
    by_cases hcut : ((LIM - 1) / m7 < q * (q + 2) || s7 * (2 * q + 1) ≤ d7 * (q * q - 1)) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
      exact absurd hcut (kill_bound q (by omega) hq_le_p8)
    · rw [if_neg (by simpa using hcut)] at hchk
      set lim8 := (LIM - 1) / (m7 * (q + 2))
      by_cases hok : (if (has3 && q % 3 == 2) = true then
          if lim8 < q * q then true else loopE8 m7 s7 lim8 p5 p6 p7 q has3 6 (q * q) (q * q + q + 1)
        else loopE8 m7 s7 lim8 p5 p6 p7 q has3 8 q (q + 1)) = true
      · rw [if_pos hok] at hchk
        by_cases heq : p8 = q
        · subst heq
          have hp9_le : p8 + 2 ≤ p9 ^ e9 := calc p8 + 2 ≤ p9 := h89
            _ = p9 ^ 1 := (pow_one p9).symm
            _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
          have hlim8_le : p8 ^ e8 ≤ lim8 := by
            have hlt' : m7 * (p8 + 2) * p8 ^ e8 < LIM := by
              calc m7 * (p8 + 2) * p8 ^ e8 = m7 * p8 ^ e8 * (p8 + 2) := by ring
                _ ≤ m7 * p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul_left _ hp9_le
                _ < LIM := hlt
            have hpos : 0 < m7 * (p8 + 2) := Nat.mul_pos hm7_pos (by omega)
            have : ¬ lim8 < p8 ^ e8 := by
              rw [div_lim_lt_iff hpos]; omega
            omega
          have hM_chk : checkM (m7 * p8 ^ e8) (s7 * powSum p8 e8) p8 = true := by
            by_cases h32 : (has3 && p8 % 3 == 2) = true
            · rw [if_pos h32] at hok
              simp only [Bool.and_eq_true, beq_iff_eq] at h32
              have he8_ge2 : 2 ≤ e8 := by
                by_contra! hlt2
                have he1 : e8 = 1 := by omega
                subst he1
                have h3s7 : 3 ∣ s7 := hhas3.mp h32.1
                have h3ps : 3 ∣ powSum p8 1 := by
                  have : powSum p8 1 = p8 + 1 := by simp [powSum]
                  rw [this]; omega
                rcases h3s7 with ⟨x, hx⟩; rcases h3ps with ⟨y, hy⟩
                exact hnot9 ⟨x * y, by rw [hx, hy]; ring⟩
              have hnot_lim : ¬ lim8 < p8 * p8 := by
                have hsq : p8 * p8 ≤ p8 ^ e8 := calc p8 * p8 = p8 ^ 2 := (sq p8).symm
                  _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he8_ge2
                omega
              rw [if_neg hnot_lim] at hok
              have hps2 : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
              exact loopE8_sound hp8.pos hhas3 6 2 (by simpa [sq, hps2] using hok) e8 he8_ge2
                hlim8_le hnot9 hnot13 hnot17 hnot5 hnot6 hnot7
            · rw [if_neg h32] at hok
              exact loopE8_sound hp8.pos hhas3 8 1 (by simpa [powSum] using hok) e8 he8
                hlim8_le hnot9 hnot13 hnot17 hnot5 hnot6 hnot7
          have hs8_48 : 48 ≤ s7 * powSum p8 e8 :=
            le_trans hs7_48 (Nat.le_mul_of_pos_right s7 (powSum_pos p8 e8))
          exact checkM_sound hM_chk hs8_48 hM_def hp9 h89 he9 hlt hab
        · have hmem' : p8 ∈ rest ∨ 3531 ≤ p8 := by
            rcases hmem with h | h
            · simp only [List.mem_cons] at h
              rcases h with rfl | hrest
              · exact absurd rfl heq
              · exact Or.inl hrest
            · exact Or.inr h
          exact ih (isStrictSorted_tail hsort) hle3530.2 hge23.2 hmem' hchk
      · rw [if_neg hok] at hchk; simp at hchk

private lemma loopE7_sound {m6 s6 p5 p6 p7 : ℕ} {has3 : Bool} {rest7 : List ℕ}
    (hp7 : 1 ≤ p7) (hhas3 : has3 = true ↔ 3 ∣ s6) :
    ∀ k e0,
      loopE7 m6 s6 p5 p6 p7 has3 rest7 k (p7 ^ e0) (powSum p7 e0) = true →
      ∀ e7, e0 ≤ e7 → m6 * p7 ^ e7 * ((p7 + 2) * (p7 + 4)) < LIM →
        s6 * powSum p7 e7 < 2 * (m6 * p7 ^ e7) →
        ¬ 9 ∣ s6 * powSum p7 e7 → ¬ 13 ∣ powSum p7 e7 → ¬ 17 ∣ powSum p7 e7 →
        ¬ p5 ∣ powSum p7 e7 → ¬ p6 ∣ powSum p7 e7 →
        loopP8 (m6 * p7 ^ e7) (s6 * powSum p7 e7) (2 * (m6 * p7 ^ e7) - s6 * powSum p7 e7)
          ((LIM - 1) / (m6 * p7 ^ e7)) p5 p6 p7 (has3 || powSum p7 e7 % 3 == 0) rest7 = true
  | 0, _, h => by simp [loopE7] at h
  | k + 1, e0, h => by
    intro e7 he hlt hdef7 h9 h13 h17 hp5d hp6d
    simp only [loopE7] at h
    by_cases hstop : LIM ≤ m6 * p7 ^ e0 * ((p7 + 2) * (p7 + 4))
    · have hpow : p7 ^ e0 ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7 he
      have : m6 * p7 ^ e0 * ((p7 + 2) * (p7 + 4)) ≤ m6 * p7 ^ e7 * ((p7 + 2) * (p7 + 4)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m6 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p7 e0 % 3 == 0 else powSum p7 e0 % 9 == 0) ||
          powSum p7 e0 % 13 == 0 || powSum p7 e0 % 17 == 0 ||
          powSum p7 e0 % p5 == 0 || powSum p7 e0 % p6 == 0) = true then true
        else if 2 * (m6 * p7 ^ e0) ≤ s6 * powSum p7 e0 then true
        else loopP8 (m6 * p7 ^ e0) (s6 * powSum p7 e0) (2 * (m6 * p7 ^ e0) - s6 * powSum p7 e0)
          ((LIM - 1) / (m6 * p7 ^ e0)) p5 p6 p7 (has3 || powSum p7 e0 % 3 == 0) rest7) = true
      · rw [if_pos hok] at h
        by_cases heq : e7 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p7 e7 % 3 == 0 else powSum p7 e7 % 9 == 0) ||
              powSum p7 e7 % 13 == 0 || powSum p7 e7 % 17 == 0 ||
              powSum p7 e7 % p5 == 0 || powSum p7 e7 % p6 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm),
                     fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                     fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩,
                     fun hm => hp6d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          rw [if_neg (by omega : ¬ 2 * (m6 * p7 ^ e7) ≤ s6 * powSum p7 e7)] at hok
          exact hok
        · have h2 : loopE7 m6 s6 p5 p6 p7 has3 rest7 k (p7 ^ (e0 + 1)) (powSum p7 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE7_sound hp7 hhas3 k (e0 + 1) h2 e7 (by omega) hlt hdef7 h9 h13 h17 hp5d hp6d
      · rw [if_neg hok] at h; simp at h

private lemma loopP7_sound {m6 s6 p5 p6 p7 e7 p8 e8 p9 e9 : ℕ} {has3 : Bool}
    (hp7 : p7.Prime) (hp7_hi : p7 ≤ 222)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    ∀ ps : List ℕ, isStrictSorted ps = true →
      ps.all (fun x => decide (x ≤ 3530)) = true →
      ps.all (fun x => decide (23 ≤ x)) = true →
      p7 ∈ ps → (p8 ∈ ps ∨ 3531 ≤ p8) →
      loopP7 m6 s6 p5 p6 has3 ps = true →
      ∃ rest7 : List ℕ, isStrictSorted rest7 = true ∧
        rest7.all (fun x => decide (x ≤ 3530)) = true ∧
        rest7.all (fun x => decide (23 ≤ x)) = true ∧
        (p8 ∈ rest7 ∨ 3531 ≤ p8) ∧
        loopE7 m6 s6 p5 p6 p7 has3 rest7 8 p7 (p7 + 1) = true := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons q rest ih =>
    intro hsort hle hge hmem7 hmem8 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP7] at hchk
    have hq_le_p7 : q ≤ p7 := by
      simp only [List.mem_cons] at hmem7
      rcases hmem7 with rfl | hrest
      · exact le_refl _
      · exact le_of_lt (mem_gt_of_isStrictSorted hsort p7 hrest)
    rw [if_neg (by omega : ¬ 222 < q)] at hchk
    have hnot_cut : ¬ s6 * (q * (q + 2) * (q + 4)) ≤ 2 * m6 * ((q - 1) * (q + 1) * (q + 3)) := by
      intro hcut
      have r7 := powSum_ratio_le (e := e7) hp7 (by omega) hq_le_p7
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 2) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 4) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9
      have hcontra : (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * ((q - 1) * (q + 1) * (q + 3)) ≤
          (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * ((q - 1) * (q + 1) * (q + 3)) := by
        calc _ = s6 * (((powSum p7 e7 * (q - 1)) * (powSum p8 e8 * ((q + 2) - 1))) *
                (powSum p9 e9 * ((q + 4) - 1))) := by simp; ring
          _ ≤ s6 * (((p7 ^ e7 * q) * (p8 ^ e8 * (q + 2))) * (p9 ^ e9 * (q + 4))) := Nat.mul_le_mul_left s6 hc
          _ = (s6 * (q * (q + 2) * (q + 4))) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
          _ ≤ (2 * m6 * ((q - 1) * (q + 1) * (q + 3))) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
              Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
    rw [if_neg hnot_cut] at hchk
    by_cases hok : loopE7 m6 s6 p5 p6 q has3 rest 8 q (q + 1) = true
    · rw [if_pos hok] at hchk
      have hmem8' : p8 ∈ rest ∨ 3531 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr h
      by_cases heq : p7 = q
      · subst heq
        exact ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem8', hok⟩
      · have hmem7' : p7 ∈ rest := by
          simp only [List.mem_cons] at hmem7
          exact hmem7.resolve_left heq
        exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem7' hmem8' hchk
    · rw [if_neg hok] at hchk; simp at hchk

private lemma loopE6_sound {m5 s5 p5 p6 : ℕ} {has3 : Bool} {rest6 : List ℕ}
    (hp6 : 1 ≤ p6) (hhas3 : has3 = true ↔ 3 ∣ s5) :
    ∀ k e0,
      loopE6 m5 s5 p5 p6 has3 rest6 k (p6 ^ e0) (powSum p6 e0) = true →
      ∀ e6, e0 ≤ e6 → m5 * p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6)) < LIM →
        ¬ 9 ∣ s5 * powSum p6 e6 → ¬ 13 ∣ powSum p6 e6 → ¬ 17 ∣ powSum p6 e6 →
        ¬ p5 ∣ powSum p6 e6 →
        loopP7 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p5 p6 (has3 || powSum p6 e6 % 3 == 0) rest6 = true
  | 0, _, h => by simp [loopE6] at h
  | k + 1, e0, h => by
    intro e6 he hlt h9 h13 h17 hp5d
    simp only [loopE6] at h
    by_cases hstop : LIM ≤ m5 * p6 ^ e0 * ((p6 + 2) * (p6 + 4) * (p6 + 6))
    · have hpow : p6 ^ e0 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6 he
      have : m5 * p6 ^ e0 * ((p6 + 2) * (p6 + 4) * (p6 + 6)) ≤
          m5 * p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m5 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p6 e0 % 3 == 0 else powSum p6 e0 % 9 == 0) ||
          powSum p6 e0 % 13 == 0 || powSum p6 e0 % 17 == 0 || powSum p6 e0 % p5 == 0) = true then true
        else loopP7 (m5 * p6 ^ e0) (s5 * powSum p6 e0) p5 p6 (has3 || powSum p6 e0 % 3 == 0) rest6) = true
      · rw [if_pos hok] at h
        by_cases heq : e6 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p6 e6 % 3 == 0 else powSum p6 e6 % 9 == 0) ||
              powSum p6 e6 % 13 == 0 || powSum p6 e6 % 17 == 0 || powSum p6 e6 % p5 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm),
                    fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                    fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE6 m5 s5 p5 p6 has3 rest6 k (p6 ^ (e0 + 1)) (powSum p6 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE6_sound hp6 hhas3 k (e0 + 1) h2 e6 (by omega) hlt h9 h13 h17 hp5d
      · rw [if_neg hok] at h; simp at h

private lemma loopP6_sound {m5 s5 p5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ} {has3 : Bool}
    (hp6 : p6.Prime) (hp6_hi : p6 ≤ 80)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    ∀ ps : List ℕ, isStrictSorted ps = true →
      ps.all (fun x => decide (x ≤ 3530)) = true →
      ps.all (fun x => decide (23 ≤ x)) = true →
      p6 ∈ ps → p7 ∈ ps → (p8 ∈ ps ∨ 3531 ≤ p8) →
      loopP6 m5 s5 p5 has3 ps = true →
      ∃ rest6 : List ℕ, isStrictSorted rest6 = true ∧
        rest6.all (fun x => decide (x ≤ 3530)) = true ∧
        rest6.all (fun x => decide (23 ≤ x)) = true ∧
        p7 ∈ rest6 ∧ (p8 ∈ rest6 ∨ 3531 ≤ p8) ∧
        loopE6 m5 s5 p5 p6 has3 rest6 8 p6 (p6 + 1) = true := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons q rest ih =>
    intro hsort hle hge hmem6 hmem7 hmem8 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP6] at hchk
    have hq_le_p6 : q ≤ p6 := by
      simp only [List.mem_cons] at hmem6
      rcases hmem6 with rfl | hrest
      · exact le_refl _
      · exact le_of_lt (mem_gt_of_isStrictSorted hsort p6 hrest)
    rw [if_neg (by omega : ¬ 80 < q)] at hchk
    have hnot_cut : ¬ s5 * (q * (q + 2) * (q + 4) * (q + 6)) ≤
        2 * m5 * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) := by
      intro hcut
      have r6 := powSum_ratio_le (e := e6) hp6 (by omega) hq_le_p6
      have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ q + 2) (by omega)
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 4) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 6) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul r6 r7) (Nat.mul_le_mul r8 r9)
      have hcontra : (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5)) ≤
          (2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) := by
        calc _ = s5 * (((powSum p6 e6 * (q - 1)) * (powSum p7 e7 * ((q + 2) - 1))) *
                ((powSum p8 e8 * ((q + 4) - 1)) * (powSum p9 e9 * ((q + 6) - 1)))) := by simp; ring
          _ ≤ s5 * (((p6 ^ e6 * q) * (p7 ^ e7 * (q + 2))) *
                ((p8 ^ e8 * (q + 4)) * (p9 ^ e9 * (q + 6)))) := Nat.mul_le_mul_left s5 hc
          _ = (s5 * (q * (q + 2) * (q + 4) * (q + 6))) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
          _ ≤ (2 * m5 * ((q - 1) * (q + 1) * (q + 3) * (q + 5))) *
              (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) * (q + 5) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
    rw [if_neg hnot_cut] at hchk
    by_cases hok : loopE6 m5 s5 p5 q has3 rest 8 q (q + 1) = true
    · rw [if_pos hok] at hchk
      have hmem7' : p7 ∈ rest := by
        simp only [List.mem_cons] at hmem7
        exact hmem7.resolve_left (by omega)
      have hmem8' : p8 ∈ rest ∨ 3531 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h
          exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      by_cases heq : p6 = q
      · subst heq
        exact ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem7', hmem8', hok⟩
      · have hmem6' : p6 ∈ rest := by
          simp only [List.mem_cons] at hmem6
          exact hmem6.resolve_left heq
        exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem6' hmem7' hmem8' hchk
    · rw [if_neg hok] at hchk; simp at hchk

private lemma loopE5_sound {m4 s4 p5 : ℕ} {has3 : Bool} {rest5 : List ℕ}
    (hp5 : 1 ≤ p5) (hhas3 : has3 = true ↔ 3 ∣ s4) :
    ∀ k e0,
      loopE5 m4 s4 p5 has3 rest5 k (p5 ^ e0) (powSum p5 e0) = true →
      ∀ e5, e0 ≤ e5 → m4 * p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) < LIM →
        ¬ 9 ∣ s4 * powSum p5 e5 → ¬ 13 ∣ powSum p5 e5 → ¬ 17 ∣ powSum p5 e5 →
        loopP6 (m4 * p5 ^ e5) (s4 * powSum p5 e5) p5 (has3 || powSum p5 e5 % 3 == 0) rest5 = true
  | 0, _, h => by simp [loopE5] at h
  | k + 1, e0, h => by
    intro e5 he hlt h9 h13 h17
    simp only [loopE5] at h
    by_cases hstop : LIM ≤ m4 * p5 ^ e0 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8))
    · have hpow : p5 ^ e0 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5 he
      have : m4 * p5 ^ e0 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) ≤
          m4 * p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m4 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p5 e0 % 3 == 0 else powSum p5 e0 % 9 == 0) ||
          powSum p5 e0 % 13 == 0 || powSum p5 e0 % 17 == 0) = true then true
        else loopP6 (m4 * p5 ^ e0) (s4 * powSum p5 e0) p5 (has3 || powSum p5 e0 % 3 == 0) rest5) = true
      · rw [if_pos hok] at h
        by_cases heq : e5 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p5 e5 % 3 == 0 else powSum p5 e5 % 9 == 0) ||
              powSum p5 e5 % 13 == 0 || powSum p5 e5 % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm), fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE5 m4 s4 p5 has3 rest5 k (p5 ^ (e0 + 1)) (powSum p5 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE5_sound hp5 hhas3 k (e0 + 1) h2 e5 (by omega) hlt h9 h13 h17
      · rw [if_neg hok] at h; simp at h

private lemma loopP5_sound {m4 s4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ} {has3 : Bool}
    (hp5 : p5.Prime) (hp5_hi : p5 ≤ 50)
    (hp6 : p6.Prime) (h56 : p5 + 2 ≤ p6)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    ∀ ps : List ℕ, isStrictSorted ps = true →
      ps.all (fun x => decide (x ≤ 3530)) = true →
      ps.all (fun x => decide (23 ≤ x)) = true →
      p5 ∈ ps → p6 ∈ ps → p7 ∈ ps → (p8 ∈ ps ∨ 3531 ≤ p8) →
      loopP5 m4 s4 has3 ps = true →
      ∃ rest5 : List ℕ, isStrictSorted rest5 = true ∧
        rest5.all (fun x => decide (x ≤ 3530)) = true ∧
        rest5.all (fun x => decide (23 ≤ x)) = true ∧
        p6 ∈ rest5 ∧ p7 ∈ rest5 ∧ (p8 ∈ rest5 ∨ 3531 ≤ p8) ∧
        loopE5 m4 s4 p5 has3 rest5 8 p5 (p5 + 1) = true := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons q rest ih =>
    intro hsort hle hge hmem5 hmem6 hmem7 hmem8 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP5] at hchk
    have hq_le_p5 : q ≤ p5 := by
      simp only [List.mem_cons] at hmem5
      rcases hmem5 with rfl | hrest
      · exact le_refl _
      · exact le_of_lt (mem_gt_of_isStrictSorted hsort p5 hrest)
    rw [if_neg (by omega : ¬ 50 < q)] at hchk
    have hnot_cut : ¬ s4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ≤
        2 * m4 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)) := by
      intro hcut
      have r5 := powSum_ratio_le (e := e5) hp5 (by omega) hq_le_p5
      have r6 := powSum_ratio_le (e := e6) hp6 (by omega : 2 ≤ q + 2) (by omega)
      have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ q + 4) (by omega)
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 6) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 8) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)) r9
      have hcontra : (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)) ≤
          (2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)) := by
        calc _ = s4 * ((((powSum p5 e5 * (q - 1)) * (powSum p6 e6 * ((q + 2) - 1))) *
                ((powSum p7 e7 * ((q + 4) - 1)) * (powSum p8 e8 * ((q + 6) - 1)))) *
                (powSum p9 e9 * ((q + 8) - 1))) := by simp; ring
          _ ≤ s4 * ((((p5 ^ e5 * q) * (p6 ^ e6 * (q + 2))) *
                ((p7 ^ e7 * (q + 4)) * (p8 ^ e8 * (q + 6)))) * (p9 ^ e9 * (q + 8))) :=
              Nat.mul_le_mul_left s4 hc
          _ = (s4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8))) *
              (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
          _ ≤ (2 * m4 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) *
              (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
    rw [if_neg hnot_cut] at hchk
    by_cases hok : loopE5 m4 s4 q has3 rest 8 q (q + 1) = true
    · rw [if_pos hok] at hchk
      have hmem6' : p6 ∈ rest := by
        simp only [List.mem_cons] at hmem6
        exact hmem6.resolve_left (by omega)
      have hmem7' : p7 ∈ rest := by
        simp only [List.mem_cons] at hmem7
        exact hmem7.resolve_left (by omega)
      have hmem8' : p8 ∈ rest ∨ 3531 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h
          exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      by_cases heq : p5 = q
      · subst heq
        exact ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem6', hmem7', hmem8', hok⟩
      · have hmem5' : p5 ∈ rest := by
          simp only [List.mem_cons] at hmem5
          exact hmem5.resolve_left heq
        exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem5' hmem6' hmem7' hmem8' hchk
    · rw [if_neg hok] at hchk; simp at hchk

private lemma loopE4_sound {m3 s3 : ℕ} {has3 : Bool} (hhas3 : has3 = true ↔ 3 ∣ s3) :
    ∀ k e0,
      loopE4 m3 s3 has3 k (19 ^ e0) (powSum 19 e0) = true →
      ∀ e4, e0 ≤ e4 → m3 * 19 ^ e4 * (23 * 29 * 31 * 37 * 41) < LIM →
        ¬ 9 ∣ s3 * powSum 19 e4 → ¬ 13 ∣ powSum 19 e4 → ¬ 17 ∣ powSum 19 e4 →
        loopP5 (m3 * 19 ^ e4) (s3 * powSum 19 e4) (has3 || powSum 19 e4 % 3 == 0) primesAll = true
  | 0, _, h => by simp [loopE4] at h
  | k + 1, e0, h => by
    intro e4 he hlt h9 h13 h17
    simp only [loopE4] at h
    by_cases hstop : LIM ≤ m3 * 19 ^ e0 * (23 * 29 * 31 * 37 * 41)
    · have hpow : 19 ^ e0 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) he
      have : m3 * 19 ^ e0 * (23 * 29 * 31 * 37 * 41) ≤ m3 * 19 ^ e4 * (23 * 29 * 31 * 37 * 41) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m3 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum 19 e0 % 3 == 0 else powSum 19 e0 % 9 == 0) ||
          powSum 19 e0 % 13 == 0 || powSum 19 e0 % 17 == 0) = true then true
        else loopP5 (m3 * 19 ^ e0) (s3 * powSum 19 e0) (has3 || powSum 19 e0 % 3 == 0) primesAll) = true
      · rw [if_pos hok] at h
        by_cases heq : e4 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum 19 e4 % 3 == 0 else powSum 19 e4 % 9 == 0) ||
              powSum 19 e4 % 13 == 0 || powSum 19 e4 % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm), fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE4 m3 s3 has3 k (19 ^ (e0 + 1)) (powSum 19 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE4_sound hhas3 k (e0 + 1) h2 e4 (by omega) hlt h9 h13 h17
      · rw [if_neg hok] at h; simp at h

private lemma loopE3_sound {m2 s2 : ℕ} {has3 : Bool} (hhas3 : has3 = true ↔ 3 ∣ s2) :
    ∀ k e0,
      loopE3 m2 s2 has3 k (17 ^ e0) (powSum 17 e0) = true →
      ∀ e3, e0 ≤ e3 → m2 * 17 ^ e3 * (19 * 23 * 29 * 31 * 37 * 41) < LIM →
        ¬ 9 ∣ s2 * powSum 17 e3 → ¬ 13 ∣ powSum 17 e3 → ¬ 17 ∣ powSum 17 e3 →
        loopE4 (m2 * 17 ^ e3) (s2 * powSum 17 e3) (has3 || powSum 17 e3 % 3 == 0) 8 19 20 = true
  | 0, _, h => by simp [loopE3] at h
  | k + 1, e0, h => by
    intro e3 he hlt h9 h13 h17
    simp only [loopE3] at h
    by_cases hstop : LIM ≤ m2 * 17 ^ e0 * (19 * 23 * 29 * 31 * 37 * 41)
    · have hpow : 17 ^ e0 ≤ 17 ^ e3 := Nat.pow_le_pow_right (by decide) he
      have : m2 * 17 ^ e0 * (19 * 23 * 29 * 31 * 37 * 41) ≤
          m2 * 17 ^ e3 * (19 * 23 * 29 * 31 * 37 * 41) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m2 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum 17 e0 % 3 == 0 else powSum 17 e0 % 9 == 0) ||
          powSum 17 e0 % 13 == 0 || powSum 17 e0 % 17 == 0) = true then true
        else loopE4 (m2 * 17 ^ e0) (s2 * powSum 17 e0) (has3 || powSum 17 e0 % 3 == 0) 8 19 20) = true
      · rw [if_pos hok] at h
        by_cases heq : e3 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum 17 e3 % 3 == 0 else powSum 17 e3 % 9 == 0) ||
              powSum 17 e3 % 13 == 0 || powSum 17 e3 % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm), fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE3 m2 s2 has3 k (17 ^ (e0 + 1)) (powSum 17 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE3_sound hhas3 k (e0 + 1) h2 e3 (by omega) hlt h9 h13 h17
      · rw [if_neg hok] at h; simp at h

private lemma loopE2_sound {m1 s1 : ℕ} {has3 : Bool} (hhas3 : has3 = true ↔ 3 ∣ s1) :
    ∀ k e0,
      loopE2 m1 s1 has3 k (13 ^ e0) (powSum 13 e0) = true →
      ∀ e2, e0 ≤ e2 → m1 * 13 ^ e2 * (289 * 19 * 23 * 29 * 31 * 37 * 41) < LIM →
        ¬ 9 ∣ s1 * powSum 13 e2 → ¬ 13 ∣ powSum 13 e2 → ¬ 17 ∣ powSum 13 e2 →
        loopE3 (m1 * 13 ^ e2) (s1 * powSum 13 e2) (has3 || powSum 13 e2 % 3 == 0) 8 289 307 = true
  | 0, _, h => by simp [loopE2] at h
  | k + 1, e0, h => by
    intro e2 he hlt h9 h13 h17
    simp only [loopE2] at h
    by_cases hstop : LIM ≤ m1 * 13 ^ e0 * (289 * 19 * 23 * 29 * 31 * 37 * 41)
    · have hpow : 13 ^ e0 ≤ 13 ^ e2 := Nat.pow_le_pow_right (by decide) he
      have : m1 * 13 ^ e0 * (289 * 19 * 23 * 29 * 31 * 37 * 41) ≤
          m1 * 13 ^ e2 * (289 * 19 * 23 * 29 * 31 * 37 * 41) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m1 hpow)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum 13 e0 % 3 == 0 else powSum 13 e0 % 9 == 0) ||
          powSum 13 e0 % 13 == 0 || powSum 13 e0 % 17 == 0) = true then true
        else loopE3 (m1 * 13 ^ e0) (s1 * powSum 13 e0) (has3 || powSum 13 e0 % 3 == 0) 8 289 307) = true
      · rw [if_pos hok] at h
        by_cases heq : e2 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum 13 e2 % 3 == 0 else powSum 13 e2 % 9 == 0) ||
              powSum 13 e2 % 13 == 0 || powSum 13 e2 % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun hm => h13 (Nat.dvd_of_mod_eq_zero hm), fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE2 m1 s1 has3 k (13 ^ (e0 + 1)) (powSum 13 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE2_sound hhas3 k (e0 + 1) h2 e2 (by omega) hlt h9 h13 h17
      · rw [if_neg hok] at h; simp at h

private lemma loopE1_sound :
    ∀ k e0,
      loopE1 k (3 ^ e0) (powSum 3 e0) = true →
      ∀ e1, e0 ≤ e1 → 3 ^ e1 * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41) < LIM →
        ¬ 9 ∣ powSum 3 e1 → ¬ 13 ∣ powSum 3 e1 → ¬ 17 ∣ powSum 3 e1 →
        loopE2 (3 ^ e1) (powSum 3 e1) (powSum 3 e1 % 3 == 0) 8 13 14 = true
  | 0, _, h => by simp [loopE1] at h
  | k + 1, e0, h => by
    intro e1 he hlt h9 h13 h17
    simp only [loopE1] at h
    by_cases hstop : LIM ≤ 3 ^ e0 * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41)
    · have hpow : 3 ^ e0 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he
      have : 3 ^ e0 * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41) ≤
          3 ^ e1 * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41) :=
        Nat.mul_le_mul_right _ hpow
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if (powSum 3 e0 % 9 == 0 || powSum 3 e0 % 13 == 0 || powSum 3 e0 % 17 == 0) = true
        then true else loopE2 (3 ^ e0) (powSum 3 e0) (powSum 3 e0 % 3 == 0) 8 13 14) = true
      · rw [if_pos hok] at h
        by_cases heq : e1 = e0
        · subst heq
          have hbad_f : (powSum 3 e1 % 9 == 0 || powSum 3 e1 % 13 == 0 || powSum 3 e1 % 17 == 0) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨fun hm => h9 (Nat.dvd_of_mod_eq_zero hm),
                    fun hm => h13 (Nat.dvd_of_mod_eq_zero hm)⟩,
                    fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE1 k (3 ^ (e0 + 1)) (powSum 3 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE1_sound k (e0 + 1) h2 e1 (by omega) hlt h9 h13 h17
      · rw [if_neg hok] at h; simp at h

private lemma bad_div_implies_E_ge_48
    {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_lo : 23 ≤ p5) (hp5_hi : p5 ≤ 50) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : 29 ≤ p6) (hp6_hi : p6 ≤ 80) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 31 ≤ p7) (hp7_hi : p7 ≤ 222) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_lo : 37 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_lo : 41 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hM7_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
               powSum p5 e5 * powSum p6 e6 * powSum p7 e7 <
               2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hM8_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
               powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
               2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
           powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot9 : ¬ 9 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                   powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot13 : ¬ 13 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot17 : ¬ 17 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot5 : ¬ p5 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot6 : ¬ p6 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7 : ¬ p7 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
                    powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    48 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
         powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
         2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have he1_ge3 : 3 ≤ e1 := by
    by_contra! hlt
    have heq : e1 = 2 := by omega
    subst heq
    apply hnot13
    have : powSum 3 2 = 13 := by decide
    rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_refl 13) _) _) _) _) _) _) _) _
  have he3_ge2 : 2 ≤ e3 := by
    by_contra! hlt
    have heq : e3 = 1 := by omega
    subst heq
    apply hnot9
    have : 9 ∣ powSum 17 1 := by decide
    rcases this with ⟨k, hk⟩
    exact ⟨powSum 3 e1 * powSum 13 e2 * k * powSum 19 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9, by rw [hk]; ring⟩
  have ndvd_pref : ∀ d a b S : ℕ, S = a * b → ¬ d ∣ S → ¬ d ∣ a :=
    fun _ _ _ _ heq h ha => h (heq ▸ dvd_mul_of_dvd_left ha _)
  have ndvd_fac : ∀ d a b c S : ℕ, S = a * b * c → ¬ d ∣ S → ¬ d ∣ b :=
    fun _ _ _ _ _ heq h hb => h (heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have h13_le : 13 ≤ 13 ^ e2 := hpow 13 e2 13 (by decide) (le_refl _) he2
  have h289_le : 289 ≤ 17 ^ e3 := calc 289 = 17 ^ 2 := by decide
    _ ≤ 17 ^ e3 := Nat.pow_le_pow_right (by decide) he3_ge2
  have h19_le : 19 ≤ 19 ^ e4 := hpow 19 e4 19 (by decide) (le_refl _) he4
  have h5_le : 23 ≤ p5 ^ e5 := hpow p5 e5 23 (by decide) hp5_lo he5
  have h6_le : 29 ≤ p6 ^ e6 := hpow p6 e6 29 (by decide) hp6_lo he6
  have h7_le : 31 ≤ p7 ^ e7 := hpow p7 e7 31 (by decide) hp7_lo he7
  have h8_le : 37 ≤ p8 ^ e8 := hpow p8 e8 37 (by decide) hp8_lo he8
  have h9_le : 41 ≤ p9 ^ e9 := hpow p9 e9 41 (by decide) hp9_lo he9
  have h27 : (27 : ℕ) = 3 ^ 3 := by decide
  have h40 : (40 : ℕ) = powSum 3 3 := by decide
  have hstep1 := loopE1_sound 20 3 (by rw [← h27, ← h40]; exact loopE1_ok) e1 he1_ge3
    (by
      have hmul := mul8_le h13_le h289_le h19_le h5_le h6_le h7_le h8_le h9_le
      calc 3 ^ e1 * (13 * 289 * 19 * 23 * 29 * 31 * 37 * 41)
          ≤ 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (fun h => hnot9 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _))
    (fun h => hnot13 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _))
    (fun h => hnot17 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _))
  have hh1 : (powSum 3 e1 % 3 == 0) = true ↔ 3 ∣ powSum 3 e1 := by
    rw [beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  have hstep2 := loopE2_sound hh1 8 1 (by simpa [powSum] using hstep1) e2 he2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h289_le h19_le) h5_le) h6_le) h7_le) h8_le) h9_le
      calc 3 ^ e1 * 13 ^ e2 * (289 * 19 * 23 * 29 * 31 * 37 * 41)
          ≤ 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (ndvd_pref 9 _ (powSum 17 e3 * powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 (powSum 3 e1) (powSum 13 e2) (powSum 17 e3 * powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 (powSum 3 e1) (powSum 13 e2) (powSum 17 e3 * powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
  have hh2 := has3_step (se := powSum 13 e2) hh1
  have h289_eq : (289 : ℕ) = 17 ^ 2 := by decide
  have h307_eq : (307 : ℕ) = powSum 17 2 := by decide
  have hstep3 := loopE3_sound hh2 8 2 (by rw [← h289_eq, ← h307_eq]; exact hstep2) e3 he3_ge2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h19_le h5_le) h6_le) h7_le) h8_le) h9_le
      calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (19 * 23 * 29 * 31 * 37 * 41)
          ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (ndvd_pref 9 _ (powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 (powSum 3 e1 * powSum 13 e2) (powSum 17 e3) (powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 (powSum 3 e1 * powSum 13 e2) (powSum 17 e3) (powSum 19 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
  have hh3 := has3_step (se := powSum 17 e3) hh2
  set m4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4
  set s4 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4
  have hstep4 := loopE4_sound hh3 8 1 (by simpa [powSum] using hstep3) e4 he4
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5_le h6_le) h7_le) h8_le) h9_le
      calc m4 * (23 * 29 * 31 * 37 * 41) ≤ m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by dsimp [m4]; ring
        _ < LIM := hn_lt)
    (ndvd_pref 9 _ (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 (powSum 3 e1 * powSum 13 e2 * powSum 17 e3) (powSum 19 e4) (powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 (powSum 3 e1 * powSum 13 e2 * powSum 17 e3) (powSum 19 e4) (powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
  have hh4 := has3_step (se := powSum 19 e4) hh3
  have hp5_all : p5 ∈ primesAll := mem_of_checkPrimeListFast checkPAll_ok hp5 hp5_lo (by omega)
  have hp6_all : p6 ∈ primesAll := mem_of_checkPrimeListFast checkPAll_ok hp6 (by omega) (by omega)
  have hp7_all : p7 ∈ primesAll := mem_of_checkPrimeListFast checkPAll_ok hp7 (by omega) (by omega)
  have hp8_all : p8 ∈ primesAll ∨ 3531 ≤ p8 := by
    by_cases hle : p8 ≤ 3530
    · exact Or.inl (mem_of_checkPrimeListFast checkPAll_ok hp8 (by omega) hle)
    · exact Or.inr (by omega)
  obtain ⟨rest5, hsort5, hle5, hge5, hp6_5, hp7_5, hp8_5, hloopE5⟩ :=
    loopP5_sound hp5 hp5_hi hp6 h56 hp7 h67 hp8 h78 hp9 h89 hab
      primesAll primesAll_sorted primesAll_le primesAll_ge23 hp5_all hp6_all hp7_all hp8_all hstep4
  set m5 := m4 * p5 ^ e5
  set s5 := s4 * powSum p5 e5
  have hstep5 := loopE5_sound hp5.pos hh4 8 1 (by simpa [powSum] using hloopE5) e5 he5
    (by
      have h6' := hpow p6 e6 (p5 + 2) (by omega) h56 he6
      have h7' := hpow p7 e7 (p5 + 4) (by omega) (by omega) he7
      have h8' := hpow p8 e8 (p5 + 6) (by omega) (by omega) he8
      have h9' := hpow p9 e9 (p5 + 8) (by omega) (by omega) he9
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h6' h7') h8') h9'
      calc m5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8))
          ≤ m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ hmul
        _ = _ := by dsimp [m5, m4]; ring
        _ < LIM := hn_lt)
    (ndvd_pref 9 _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 s4 (powSum p5 e5) (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 s4 (powSum p5 e5) (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
  have hh5 := has3_step (se := powSum p5 e5) hh4
  obtain ⟨rest6, hsort6, hle6, hge6, hp7_6, hp8_6, hloopE6⟩ :=
    loopP6_sound hp6 hp6_hi hp7 h67 hp8 h78 hp9 h89 hab
      rest5 hsort5 hle5 hge5 hp6_5 hp7_5 hp8_5 hstep5
  set m6 := m5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hstep6 := loopE6_sound hp6.pos hh5 8 1 (by simpa [powSum] using hloopE6) e6 he6
    (by
      have h7' := hpow p7 e7 (p6 + 2) (by omega) h67 he7
      have h8' := hpow p8 e8 (p6 + 4) (by omega) (by omega) he8
      have h9' := hpow p9 e9 (p6 + 6) (by omega) (by omega) he9
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul h7' h8') h9'
      calc m6 * ((p6 + 2) * (p6 + 4) * (p6 + 6))
          ≤ m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ hmul
        _ = _ := by dsimp [m6, m5, m4]; ring
        _ < LIM := hn_lt)
    (ndvd_pref 9 _ (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
    (ndvd_fac p5 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) _ (by ring) hnot5)
  have hh6 := has3_step (se := powSum p6 e6) hh5
  obtain ⟨rest7, hsort7, hle7, hge7, hp8_7, hloopE7⟩ :=
    loopP7_sound hp7 hp7_hi hp8 h78 hp9 h89 hab
      rest6 hsort6 hle6 hge6 hp7_6 hp8_6 hstep6
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hstep7 := loopE7_sound hp7.pos hh6 8 1 (by simpa [powSum] using hloopE7) e7 he7
    (by
      have h8' := hpow p8 e8 (p7 + 2) (by omega) h78 he8
      have h9' := hpow p9 e9 (p7 + 4) (by omega) (by omega) he9
      have hmul := Nat.mul_le_mul h8' h9'
      calc m7 * ((p7 + 2) * (p7 + 4)) ≤ m7 * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ hmul
        _ = _ := by dsimp [m7, m6, m5, m4]; ring
        _ < LIM := hn_lt)
    hM7_def
    (ndvd_pref 9 _ (powSum p8 e8 * powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 s6 (powSum p7 e7) (powSum p8 e8 * powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 s6 (powSum p7 e7) (powSum p8 e8 * powSum p9 e9) _ (by ring) hnot17)
    (ndvd_fac p5 s6 (powSum p7 e7) (powSum p8 e8 * powSum p9 e9) _ (by ring) hnot5)
    (ndvd_fac p6 s6 (powSum p7 e7) (powSum p8 e8 * powSum p9 e9) _ (by ring) hnot6)
  have hh7 := has3_step (se := powSum p7 e7) hh6
  have hm7_pos : 0 < m7 := by
    dsimp [m7, m6, m5, m4]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)
  have hs7_48 : 48 ≤ s7 := by
    have h13_ge : 13 ≤ powSum 13 e2 := le_trans h13_le (pow_le_powSum 13 e2)
    have h17_ge : 289 ≤ powSum 17 e3 := le_trans h289_le (pow_le_powSum 17 e3)
    have h1 : 1 ≤ powSum 3 e1 := powSum_pos 3 e1
    have h4 : 1 ≤ powSum 19 e4 := powSum_pos 19 e4
    have h5 : 1 ≤ powSum p5 e5 := powSum_pos p5 e5
    have h6 : 1 ≤ powSum p6 e6 := powSum_pos p6 e6
    have h7 : 1 ≤ powSum p7 e7 := powSum_pos p7 e7
    have hmul : 1 * 13 * 289 * 1 * 1 * 1 * 1 ≤ s7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h13_ge) h17_ge) h4) h5) h6) h7
    have h48 : 48 ≤ 1 * 13 * 289 * 1 * 1 * 1 * 1 := by decide
    exact le_trans h48 hmul
  exact loopP8_sound hm7_pos hs7_48 hM7_def hh7 hp8 he8 hp9 h89 he9 hM8_def hn_lt hab
    (ndvd_pref 9 _ (powSum p9 e9) _ (by ring) hnot9)
    (ndvd_fac 13 s7 (powSum p8 e8) (powSum p9 e9) _ (by ring) hnot13)
    (ndvd_fac 17 s7 (powSum p8 e8) (powSum p9 e9) _ (by ring) hnot17)
    (ndvd_fac p5 s7 (powSum p8 e8) (powSum p9 e9) _ (by ring) hnot5)
    (ndvd_fac p6 s7 (powSum p8 e8) (powSum p9 e9) _ (by ring) hnot6)
    (ndvd_fac p7 s7 (powSum p8 e8) (powSum p9 e9) _ (by ring) hnot7)
    rest7 hsort7 hle7 hge7 hp8_7 hstep7

/- ### Part 6: 4 | sigma(n), small E exclusions, and main theorem -/

private lemma four_dvd_sigma
    {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5_odd : Odd p5) (hp5_ge : 23 ≤ p5) (he5 : 1 ≤ e5)
    (hp6_odd : Odd p6) (hp6_ge : 29 ≤ p6) (he6 : 1 ≤ e6)
    (hp7_odd : Odd p7) (hp7_ge : 31 ≤ p7) (he7 : 1 ≤ e7)
    (hp8_odd : Odd p8) (hp8_ge : 37 ≤ p8) (he8 : 1 ≤ e8)
    (hp9_odd : Odd p9) (hp9_ge : 41 ≤ p9) (he9 : 1 ≤ e9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM) :
    4 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
  set c := e2 % 2 + e3 % 2 + e4 % 2 + e5 % 2 + e6 % 2 + e7 % 2 + e8 % 2 + e9 % 2
  have hc2 : 2 ≤ c := by
    by_contra! hlt
    have hfactor : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → q ≤ 41 → 1 ≤ e → q * q ≤ p ^ e * 41 ^ (e % 2) := by
      intro p q e hq1 hqp hq41 he
      by_cases hmod : e % 2 = 0
      · have h2 : 2 ≤ e := by omega
        rw [hmod, pow_zero, mul_one]
        calc q * q = q ^ 2 := (sq q).symm
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) h2
      · have h1 : e % 2 = 1 := by omega
        rw [h1, pow_one]
        have hp1 : q ≤ p ^ e := calc q ≤ p := hqp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
        exact Nat.mul_le_mul hp1 hq41
    have h3 : 9 ≤ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    have f2 := hfactor 13 13 e2 (by decide) (le_refl _) (by decide) he2
    have f3 := hfactor 17 17 e3 (by decide) (le_refl _) (by decide) he3
    have f4 := hfactor 19 19 e4 (by decide) (le_refl _) (by decide) he4
    have f5 := hfactor p5 23 e5 (by decide) hp5_ge (by decide) he5
    have f6 := hfactor p6 29 e6 (by decide) hp6_ge (by decide) he6
    have f7 := hfactor p7 31 e7 (by decide) hp7_ge (by decide) he7
    have f8 := hfactor p8 37 e8 (by decide) hp8_ge (by decide) he8
    have f9 := hfactor p9 41 e9 (by decide) hp9_ge (by decide) he9
    have hprod : 9 * (13 * 13) * (17 * 17) * (19 * 19) * (23 * 23) * (29 * 29) *
        (31 * 31) * (37 * 37) * (41 * 41) ≤
        (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
        41 ^ c := by
      have hmul := mul9_le h3 f2 f3 f4 f5 f6 f7 f8 f9
      calc _ ≤ _ := hmul
        _ = (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
            (41 ^ (e2 % 2) * 41 ^ (e3 % 2) * 41 ^ (e4 % 2) * 41 ^ (e5 % 2) *
             41 ^ (e6 % 2) * 41 ^ (e7 % 2) * 41 ^ (e8 % 2) * 41 ^ (e9 % 2)) := by ring
        _ = _ := by
            dsimp [c]
            simp only [pow_add]
    have h41c : 41 ^ c ≤ 41 := by
      calc 41 ^ c ≤ 41 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 41 := pow_one 41
    have hlt41 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
        41 ^ c < LIM * 41 := by
      calc _ ≤ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 41 :=
            Nat.mul_le_mul_left _ h41c
        _ < LIM * 41 := Nat.mul_lt_mul_of_pos_right hn_lt (by decide)
    have hbig : LIM * 41 ≤ 9 * (13 * 13) * (17 * 17) * (19 * 19) * (23 * 23) * (29 * 29) *
        (31 * 31) * (37 * 37) * (41 * 41) := by decide
    omega
  have d2 := two_pow_mod_dvd_powSum (p := 13) (e := e2) (by decide)
  have d3 := two_pow_mod_dvd_powSum (p := 17) (e := e3) (by decide)
  have d4 := two_pow_mod_dvd_powSum (p := 19) (e := e4) (by decide)
  have d5 := two_pow_mod_dvd_powSum (p := p5) (e := e5) hp5_odd
  have d6 := two_pow_mod_dvd_powSum (p := p6) (e := e6) hp6_odd
  have d7 := two_pow_mod_dvd_powSum (p := p7) (e := e7) hp7_odd
  have d8 := two_pow_mod_dvd_powSum (p := p8) (e := e8) hp8_odd
  have d9 := two_pow_mod_dvd_powSum (p := p9) (e := e9) hp9_odd
  have h2c : 2 ^ c ∣ powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have hprod := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (mul_dvd_mul (mul_dvd_mul d2 d3) d4) d5) d6) d7) d8) d9
    simpa [c, pow_add] using hprod
  have h4_2c : 4 ∣ 2 ^ c := by
    calc 4 = 2 ^ 2 := by decide
      _ ∣ 2 ^ c := Nat.pow_dvd_pow 2 hc2
  have h4_tail := dvd_trans h4_2c h2c
  rcases h4_tail with ⟨q, hq⟩
  refine ⟨powSum 3 e1 * q, ?_⟩
  calc powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
      = powSum 3 e1 * (powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
    _ = powSum 3 e1 * (4 * q) := by rw [hq]
    _ = 4 * (powSum 3 e1 * q) := by ring

private lemma not_dvd_of_e_2_6_38 {n S p5 p6 p7 : ℕ}
    (hab : 2 * n < S) (h9n : 9 ∣ n) (h13n : 13 ∣ n) (h17n : 17 ∣ n)
    (hp5 : p5.Prime) (hp5_ge : 23 ≤ p5) (hp5n : p5 ∣ n)
    (hp6 : p6.Prime) (hp6_ge : 23 ≤ p6) (hp6n : p6 ∣ n)
    (hp7 : p7.Prime) (hp7_ge : 23 ≤ p7) (hp7n : p7 ∣ n)
    (hE : S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 38) :
    ¬ 9 ∣ S ∧ ¬ 13 ∣ S ∧ ¬ 17 ∣ S ∧ ¬ p5 ∣ S ∧ ¬ p6 ∣ S ∧ ¬ p7 ∣ S := by
  have aux : ∀ d, d ∣ n → ¬ d ∣ 2 → ¬ d ∣ 6 → ¬ d ∣ 38 → ¬ d ∣ S := by
    intro d hdn h2 h6 h38 hdS
    have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
    have hdE : d ∣ S - 2 * n := (Nat.dvd_sub_iff_left (le_of_lt hab) hd2n).mpr hdS
    rcases hE with h | h | h <;> rw [h] at hdE
    · exact h2 hdE
    · exact h6 hdE
    · exact h38 hdE
  have prime_ge23 : ∀ p, p.Prime → 23 ≤ p → ¬ p ∣ 2 ∧ ¬ p ∣ 6 ∧ ¬ p ∣ 38 := by
    intro p hp hge
    refine ⟨fun h => by have := Nat.le_of_dvd (by decide) h; omega,
            fun h => by have := Nat.le_of_dvd (by decide) h; omega,
            fun h => ?_⟩
    have h38 : p ∣ 2 * 19 := by simpa using h
    rcases hp.dvd_mul.mp h38 with h2 | h19
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h19; omega
  obtain ⟨a5, b5, c5⟩ := prime_ge23 p5 hp5 hp5_ge
  obtain ⟨a6, b6, c6⟩ := prime_ge23 p6 hp6 hp6_ge
  obtain ⟨a7, b7, c7⟩ := prime_ge23 p7 hp7 hp7_ge
  exact ⟨aux 9 h9n (by decide) (by decide) (by decide),
         aux 13 h13n (by decide) (by decide) (by decide),
         aux 17 h17n (by decide) (by decide) (by decide),
         aux p5 hp5n a5 b5 c5, aux p6 hp6n a6 b6 c6, aux p7 hp7n a7 b7 c7⟩

private lemma solve_case
    {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_21 : 21 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hweird : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Weird)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors,
      d.Deficient) :
    False := by
  have hp5_lo : 23 ≤ p5 := by
    have h21 : p5 ≠ 21 := fun h => by subst h; norm_num at hp5
    obtain ⟨k, hk⟩ := hp5_odd; omega
  have hp6_lo : 29 ≤ p6 := by
    have h25 : p6 ≠ 25 := fun h => by subst h; norm_num at hp6
    have h27 : p6 ≠ 27 := fun h => by subst h; norm_num at hp6
    obtain ⟨k, hk⟩ := hp6_odd; omega
  have hp7_lo : 31 ≤ p7 := by omega
  have hp8_lo : 37 ≤ p8 := by
    have h33 : p8 ≠ 33 := fun h => by subst h; norm_num at hp8
    have h35 : p8 ≠ 35 := fun h => by subst h; norm_num at hp8
    obtain ⟨k, hk⟩ := hp8_odd; omega
  have hp9_lo : 41 ≤ p9 := by
    have h39 : p9 ≠ 39 := fun h => by subst h; norm_num at hp9
    obtain ⟨k, hk⟩ := hp9_odd; omega
  have cop_pow : ∀ {p q a b : ℕ}, p.Prime → q.Prime → p ≠ q → (p ^ a).Coprime (q ^ b) :=
    fun {p _ _ _} hp hq hne => ((hp.coprime_iff_not_dvd.mpr fun h => hne ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).pow_left _).pow_right _
  have h1 : (3 ^ e1).Coprime (13 ^ e2) := cop_pow (by decide) (by decide) (by decide)
  have h2 : (3 ^ e1 * 13 ^ e2).Coprime (17 ^ e3) :=
    (cop_pow (by decide) (by decide) (by decide)).mul_left (cop_pow (by decide) (by decide) (by decide))
  have h3 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3).Coprime (19 ^ e4) :=
    ((cop_pow (by decide) (by decide) (by decide)).mul_left (cop_pow (by decide) (by decide) (by decide))).mul_left
      (cop_pow (by decide) (by decide) (by decide))
  have h4 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4).Coprime (p5 ^ e5) :=
    (((cop_pow (by decide) hp5 (by omega)).mul_left (cop_pow (by decide) hp5 (by omega))).mul_left
      (cop_pow (by decide) hp5 (by omega))).mul_left (cop_pow (by decide) hp5 (by omega))
  have h5 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((((cop_pow (by decide) hp6 (by omega)).mul_left (cop_pow (by decide) hp6 (by omega))).mul_left
      (cop_pow (by decide) hp6 (by omega))).mul_left (cop_pow (by decide) hp6 (by omega))).mul_left
      (cop_pow hp5 hp6 (by omega))
  have h6 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((((cop_pow (by decide) hp7 (by omega)).mul_left (cop_pow (by decide) hp7 (by omega))).mul_left
      (cop_pow (by decide) hp7 (by omega))).mul_left (cop_pow (by decide) hp7 (by omega))).mul_left
      (cop_pow hp5 hp7 (by omega))).mul_left (cop_pow hp6 hp7 (by omega))
  have h7 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((((cop_pow (by decide) hp8 (by omega)).mul_left (cop_pow (by decide) hp8 (by omega))).mul_left
      (cop_pow (by decide) hp8 (by omega))).mul_left (cop_pow (by decide) hp8 (by omega))).mul_left
      (cop_pow hp5 hp8 (by omega))).mul_left (cop_pow hp6 hp8 (by omega))).mul_left
      (cop_pow hp7 hp8 (by omega))
  have h8 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
    (((((((cop_pow (by decide) hp9 (by omega)).mul_left (cop_pow (by decide) hp9 (by omega))).mul_left
      (cop_pow (by decide) hp9 (by omega))).mul_left (cop_pow (by decide) hp9 (by omega))).mul_left
      (cop_pow hp5 hp9 (by omega))).mul_left (cop_pow hp6 hp9 (by omega))).mul_left
      (cop_pow hp7 hp9 (by omega))).mul_left (cop_pow hp8 hp9 (by omega))
  set m7 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  set m8 := m7 * p8 ^ e8
  set n := m8 * p9 ^ e9
  have hsig_m7 : sigma 1 m7 = powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 := by
    dsimp [m7]
    rw [isMultiplicative_sigma.map_mul_of_coprime h6,
        isMultiplicative_sigma.map_mul_of_coprime h5,
        isMultiplicative_sigma.map_mul_of_coprime h4,
        isMultiplicative_sigma.map_mul_of_coprime h3,
        isMultiplicative_sigma.map_mul_of_coprime h2,
        isMultiplicative_sigma.map_mul_of_coprime h1,
        sigma_one_apply_prime_pow (by decide), sigma_one_apply_prime_pow (by decide),
        sigma_one_apply_prime_pow (by decide), sigma_one_apply_prime_pow (by decide),
        sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
        sigma_one_apply_prime_pow hp7]
  have hsig_m8 : sigma 1 m8 = powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    dsimp [m8]
    rw [isMultiplicative_sigma.map_mul_of_coprime h7, hsig_m7, sigma_one_apply_prime_pow hp8]
  have hsig_n : sigma 1 n = powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    dsimp [n]
    rw [isMultiplicative_sigma.map_mul_of_coprime h8, hsig_m8, sigma_one_apply_prime_pow hp9]
  have hn_ab : n.Abundant := hweird.1
  have hn_not_pp : ¬ n.Pseudoperfect := hweird.2
  have hab : 2 * n < sigma 1 n := abundant_sigma hn_ab
  rw [hsig_n] at hab
  have hm7_pos : 0 < m7 := by
    dsimp [m7]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)
  have hm8_pos : 0 < m8 := Nat.mul_pos hm7_pos (pow_pos hp8.pos e8)
  have hn_pos : 0 < n := Nat.mul_pos hm8_pos (pow_pos hp9.pos e9)
  have hp8_gt1 : 1 < p8 ^ e8 := by
    have : 2 ≤ p8 := hp8.two_le
    calc 1 < 2 := by decide
      _ ≤ p8 := this
      _ = p8 ^ 1 := (pow_one p8).symm
      _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he8
  have hp9_gt1 : 1 < p9 ^ e9 := by
    have : 2 ≤ p9 := hp9.two_le
    calc 1 < 2 := by decide
      _ ≤ p9 := this
      _ = p9 ^ 1 := (pow_one p9).symm
      _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
  have hm7_lt_n : m7 < n := by
    have hprod1 : 1 < p8 ^ e8 * p9 ^ e9 := by nlinarith only [hp8_gt1, hp9_gt1]
    have hmul : m7 * 1 < m7 * (p8 ^ e8 * p9 ^ e9) := Nat.mul_lt_mul_of_pos_left hprod1 hm7_pos
    simpa [n, m8, mul_assoc] using hmul
  have hm8_lt_n : m8 < n := by
    simpa [n] using Nat.mul_lt_mul_of_pos_left hp9_gt1 hm8_pos
  have hm7_def : sigma 1 m7 < 2 * m7 :=
    deficient_sigma (Nat.ne_of_gt hm7_pos)
      (hprim m7 (Nat.mem_properDivisors.mpr ⟨⟨p8 ^ e8 * p9 ^ e9, by dsimp [n, m8]; ring⟩, hm7_lt_n⟩))
  have hm8_def : sigma 1 m8 < 2 * m8 :=
    deficient_sigma (Nat.ne_of_gt hm8_pos)
      (hprim m8 (Nat.mem_properDivisors.mpr ⟨⟨p9 ^ e9, rfl⟩, hm8_lt_n⟩))
  rw [hsig_m7] at hm7_def
  rw [hsig_m8] at hm8_def
  obtain ⟨hp5_hi, hp6_hi, hp7_hi, hp8_hi, h25⟩ :=
    aux_bounds he1 he2 he3 he4 hp5 hp6 hp7 hp8 hp9 hp5_lo hp6_lo hp7_lo hp8_lo hp9_lo
      h56 h67 h78 h89 he5 he6 he7 he8 he9 hn_lt hab
  have h25_n : 2 * sigma 1 n < 5 * n := by
    rw [hsig_n]; exact h25
  have hElt_n : sigma 1 n - 2 * n < n := by omega
  set E := sigma 1 n - 2 * n
  have hM0_dvd_n : M0 ∣ n := by
    have h3 : 9 ∣ 3 ^ e1 := by
      calc 9 = 3 ^ 2 := by decide
        _ ∣ 3 ^ e1 := Nat.pow_dvd_pow 3 he1
    have h13 : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
    have h17 : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
    have h19 : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (by omega)
    have hm4 : M0 ∣ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 := by
      have := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h3 h13) h17) h19
      simpa [M0] using this
    exact dvd_trans hm4 ⟨p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by dsimp [n, m8, m7]; ring⟩
  by_cases hE48 : 48 ≤ E
  · have hcov0 : Covers ((13 * 17 * 19) * 3 ^ 2) L0 SA0 := by
      have : (13 * 17 * 19) * 3 ^ 2 = M0 := by decide
      rw [this]; exact base_covers_M0
    have hcov1 : Covers ((13 * 17 * 19) * 3 ^ e1) L0 (3 ^ (e1 - 2) * SA0) := by
      have h := mul_lift_iter (u := 13 * 17 * 19) (p := 3) (k := 2) (L := L0) (U := SA0) (R := 14)
        (by decide) (by decide) (by decide) rc_3 (by decide) hcov0 (e1 - 2)
      rwa [Nat.add_sub_of_le he1] at h
    have hcov1' : Covers ((3 ^ e1 * 17 * 19) * 13 ^ 1) L0 (3 ^ (e1 - 2) * SA0) := by
      convert hcov1 using 1; ring
    have h3_ge1 : 1 ≤ 3 ^ (e1 - 2) := Nat.one_le_pow _ _ (by decide)
    have hrc13 : ResCovers (3 ^ e1 * 17 * 19) 13 37 :=
      resCovers_mono_dvd (by positivity)
        (by
          have : 9 ∣ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ e1 := Nat.pow_dvd_pow 3 he1
          rcases this with ⟨k, hk⟩
          exact ⟨k, by rw [hk]; ring⟩) rc_13
    have hcop13 : (3 ^ e1 * 17 * 19).Coprime 13 := by
      have : (3 ^ e1).Coprime 13 := ((by decide : Nat.Coprime 3 13).pow_left e1)
      exact (this.mul_left (by decide)).mul_left (by decide)
    have hcov2 : Covers ((3 ^ e1 * 17 * 19) * 13 ^ e2) L0 (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0)) := by
      have h := mul_lift_iter (u := 3 ^ e1 * 17 * 19) (p := 13) (k := 1) (L := L0)
        (U := 3 ^ (e1 - 2) * SA0) (R := 37) (by positivity) (by decide) hcop13 hrc13
        (by have : 13 * L0 + 37 ≤ SA0 := by decide
            exact le_trans this (Nat.le_mul_of_pos_left SA0 h3_ge1))
        hcov1' (e2 - 1)
      rwa [Nat.add_sub_of_le he2] at h
    have hcov2' : Covers ((3 ^ e1 * 13 ^ e2 * 19) * 17 ^ 1) L0 (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0)) := by
      convert hcov2 using 1; ring
    have h13_ge1 : 1 ≤ 13 ^ (e2 - 1) := Nat.one_le_pow _ _ (by decide)
    have hrc17 : ResCovers (3 ^ e1 * 13 ^ e2 * 19) 17 41 :=
      resCovers_mono_dvd (by positivity)
        (by
          have h3d : 9 ∣ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ e1 := Nat.pow_dvd_pow 3 he1
          have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
          rcases h3d with ⟨a, ha⟩; rcases h13d with ⟨b, hb⟩
          exact ⟨a * b, by rw [ha, hb]; ring⟩) rc_17
    have hcop17 : (3 ^ e1 * 13 ^ e2 * 19).Coprime 17 :=
      (((by decide : Nat.Coprime 3 17).pow_left e1).mul_left
        ((by decide : Nat.Coprime 13 17).pow_left e2)).mul_left (by decide)
    have hcov3 : Covers ((3 ^ e1 * 13 ^ e2 * 19) * 17 ^ e3) L0
        (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0))) := by
      have h := mul_lift_iter (u := 3 ^ e1 * 13 ^ e2 * 19) (p := 17) (k := 1) (L := L0)
        (U := 13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0)) (R := 41) (by positivity) (by decide) hcop17 hrc17
        (by have : 17 * L0 + 41 ≤ SA0 := by decide
            have hge : SA0 ≤ 13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0) :=
              le_trans (Nat.le_mul_of_pos_left SA0 h3_ge1) (Nat.le_mul_of_pos_left _ h13_ge1)
            exact le_trans this hge)
        hcov2' (e3 - 1)
      rwa [Nat.add_sub_of_le he3] at h
    have hcov3' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3) * 19 ^ 1) L0
        (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0))) := by
      convert hcov3 using 1; ring
    have h17_ge1 : 1 ≤ 17 ^ (e3 - 1) := Nat.one_le_pow _ _ (by decide)
    have hrc19 : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3) 19 43 :=
      resCovers_mono_dvd (by positivity)
        (by
          have h3d : 9 ∣ 3 ^ e1 := calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ e1 := Nat.pow_dvd_pow 3 he1
          have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
          have h17d : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
          rcases h3d with ⟨a, ha⟩; rcases h13d with ⟨b, hb⟩; rcases h17d with ⟨c, hc⟩
          exact ⟨a * b * c, by rw [ha, hb, hc]; ring⟩) rc_19
    have hcop19 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3).Coprime 19 :=
      (((by decide : Nat.Coprime 3 19).pow_left e1).mul_left
        ((by decide : Nat.Coprime 13 19).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 17 19).pow_left e3)
    have hcov4_raw : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3) * 19 ^ e4) L0
        (19 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0)))) := by
      have h := mul_lift_iter (u := 3 ^ e1 * 13 ^ e2 * 17 ^ e3) (p := 19) (k := 1) (L := L0)
        (U := 17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0))) (R := 43)
        (by positivity) (by decide) hcop19 hrc19
        (by have : 19 * L0 + 43 ≤ SA0 := by decide
            have hge : SA0 ≤ 17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 2) * SA0)) :=
              le_trans (le_trans (Nat.le_mul_of_pos_left SA0 h3_ge1)
                (Nat.le_mul_of_pos_left _ h13_ge1)) (Nat.le_mul_of_pos_left _ h17_ge1)
            exact le_trans this hge)
        hcov3' (e4 - 1)
      rwa [Nat.add_sub_of_le he4] at h
    set SA4 := SA0 * 3 ^ (e1 - 2) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1)
    have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4) L0 SA4 := by
      convert hcov4_raw using 1; dsimp [SA4]; ring
    have hSA4_ge : SA0 ≤ SA4 := by
      have h19_ge1 : 1 ≤ 19 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
      calc SA0 = SA0 * 1 * 1 * 1 * 1 := by ring
        _ ≤ SA4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (le_refl SA0) h3_ge1) h13_ge1) h17_ge1) h19_ge1
    have hcop_p5 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4).Coprime p5 :=
      (Nat.coprime_pow_right_iff (by omega : 0 < e5) _ _).mp h4
    have hcov5 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5) L0 (SA4 * powSum p5 e5) :=
      lift_prime_pow (by positivity) hp5 hcop_p5 (by decide)
        (le_trans (by decide : L0 ≤ SA0) hSA4_ge)
        (by have h1 : L0 * (p5 + 1) ≤ SA0 + 1 := by dsimp [L0, SA0]; omega
            omega) hcov4 e5
    have hSA5_ge : SA0 * 23 ≤ SA4 * powSum p5 e5 := by
      have hp5s : 23 ≤ powSum p5 e5 := le_trans (by calc 23 ≤ p5 := hp5_lo
        _ = p5 ^ 1 := (pow_one p5).symm
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5) (pow_le_powSum p5 e5)
      exact Nat.mul_le_mul hSA4_ge hp5s
    have hcop_p6 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5).Coprime p6 :=
      (Nat.coprime_pow_right_iff (by omega : 0 < e6) _ _).mp h5
    have hcov6 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6) L0
        (SA4 * powSum p5 e5 * powSum p6 e6) :=
      lift_prime_pow (by positivity) hp6 hcop_p6 (by decide)
        (le_trans (by decide : L0 ≤ SA0 * 23) hSA5_ge)
        (by have h1 : L0 * (p6 + 1) ≤ SA0 * 23 + 1 := by dsimp [L0, SA0]; omega
            omega) hcov5 e6
    have hSA6_ge : SA0 * 23 * 29 ≤ SA4 * powSum p5 e5 * powSum p6 e6 := by
      have hp6s : 29 ≤ powSum p6 e6 := le_trans (by calc 29 ≤ p6 := hp6_lo
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6) (pow_le_powSum p6 e6)
      exact Nat.mul_le_mul hSA5_ge hp6s
    have hcop_p7 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime p7 :=
      (Nat.coprime_pow_right_iff (by omega : 0 < e7) _ _).mp h6
    have hcov7 : Covers m7 L0 (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) :=
      lift_prime_pow (by positivity) hp7 hcop_p7 (by decide)
        (le_trans (by decide : L0 ≤ SA0 * 23 * 29) hSA6_ge)
        (by have h1 : L0 * (p7 + 1) ≤ SA0 * 23 * 29 + 1 := by dsimp [L0, SA0]; omega
            omega) hcov6 e7
    have hSA7_ge : SA0 * 23 * 29 * 31 ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 := by
      have hp7s : 31 ≤ powSum p7 e7 := le_trans (by calc 31 ≤ p7 := hp7_lo
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos he7) (pow_le_powSum p7 e7)
      exact Nat.mul_le_mul hSA6_ge hp7s
    have hcop_p8 : m7.Coprime p8 := (Nat.coprime_pow_right_iff (by omega : 0 < e8) _ _).mp h7
    have hcov8 : Covers m8 L0 (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :=
      lift_prime_pow (Nat.ne_of_gt hm7_pos) hp8 hcop_p8 (by decide)
        (le_trans (by decide : L0 ≤ SA0 * 23 * 29 * 31) hSA7_ge)
        (by have h1 : L0 * (p8 + 1) ≤ SA0 * 23 * 29 * 31 + 1 := by dsimp [L0, SA0]; omega
            omega) hcov7 e8
    have hSA8_ge : SA0 ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
      have h8pos := powSum_pos p8 e8
      have hle : SA0 ≤ SA0 * 23 * 29 * 31 := by decide
      exact le_trans (le_trans hle hSA7_ge) (Nat.le_mul_of_pos_right _ h8pos)
    have hp9_cond : L0 * (p9 + 1) ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 + 1 :=
      p9_gap_holds he1 he2 he3 he4 hp5 hp5_lo hp5_hi he5 hp6 hp6_lo hp6_hi h56 he6
        hp7 hp7_lo hp7_hi h67 he7 hp8 hp8_lo h78 he8 hp9 he9 hm8_def hn_lt hab
    have hcop_p9 : m8.Coprime p9 := (Nat.coprime_pow_right_iff (by omega : 0 < e9) _ _).mp h8
    have hcov9 : Covers n L0
        (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
      lift_prime_pow (Nat.ne_of_gt hm8_pos) hp9 hcop_p9 (by decide)
        (le_trans (by decide : L0 ≤ SA0) hSA8_ge) hp9_cond hcov8 e9
    have hE_le_SA9 : E ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
      have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
      have hM0_SA4 : M0 * SA4 = SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4) := by
        have h3 : 9 * 3 ^ (e1 - 2) = 3 ^ e1 := by
          calc 9 * 3 ^ (e1 - 2) = 3 ^ 2 * 3 ^ (e1 - 2) := by rw [h9eq]
            _ = 3 ^ (2 + (e1 - 2)) := (pow_add 3 2 (e1 - 2)).symm
            _ = 3 ^ e1 := by rw [Nat.add_sub_of_le he1]
        have h13 : 13 * 13 ^ (e2 - 1) = 13 ^ e2 := by
          calc 13 * 13 ^ (e2 - 1) = 13 ^ 1 * 13 ^ (e2 - 1) := by ring
            _ = 13 ^ (1 + (e2 - 1)) := (pow_add 13 1 (e2 - 1)).symm
            _ = 13 ^ e2 := by rw [Nat.add_sub_of_le he2]
        have h17 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by
          calc 17 * 17 ^ (e3 - 1) = 17 ^ 1 * 17 ^ (e3 - 1) := by ring
            _ = 17 ^ (1 + (e3 - 1)) := (pow_add 17 1 (e3 - 1)).symm
            _ = 17 ^ e3 := by rw [Nat.add_sub_of_le he3]
        have h19 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by
          calc 19 * 19 ^ (e4 - 1) = 19 ^ 1 * 19 ^ (e4 - 1) := by ring
            _ = 19 ^ (1 + (e4 - 1)) := (pow_add 19 1 (e4 - 1)).symm
            _ = 19 ^ e4 := by rw [Nat.add_sub_of_le he4]
        calc M0 * SA4 = SA0 * ((9 * 3 ^ (e1 - 2)) * (13 * 13 ^ (e2 - 1)) *
                (17 * 17 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1))) := by dsimp [M0, SA4]; ring
          _ = SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4) := by rw [h3, h13, h17, h19]
      have hSA9_ge : SA0 * n ≤ M0 * (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by
        have h5 := pow_le_powSum p5 e5
        have h6 := pow_le_powSum p6 e6
        have h7 := pow_le_powSum p7 e7
        have h8 := pow_le_powSum p8 e8
        have h9 := pow_le_powSum p9 e9
        have hmul5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h6) h7) h8) h9
        calc SA0 * n = (SA0 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4)) *
                (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by dsimp [n, m8, m7]; ring
          _ = (M0 * SA4) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by rw [← hM0_SA4]
          _ ≤ (M0 * SA4) * (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
              Nat.mul_le_mul_left _ hmul5
          _ = _ := by ring
      have h2E_lt : 2 * E < n := by dsimp [E]; omega
      have hmul : 2 * M0 * E ≤ 2 * M0 * (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by
        calc 2 * M0 * E = M0 * (2 * E) := by ring
          _ ≤ M0 * n := Nat.mul_le_mul_left M0 (le_of_lt h2E_lt)
          _ ≤ (2 * SA0) * n := Nat.mul_le_mul_right n (by decide : M0 ≤ 2 * SA0)
          _ = 2 * (SA0 * n) := by ring
          _ ≤ 2 * (M0 * (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)) :=
              Nat.mul_le_mul_left 2 hSA9_ge
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    rcases hcov9 E hE48 hE_le_SA9 with ⟨T, hTsub, hTsum⟩
    exact hn_not_pp (pseudoperfect_of_divisor_sum hn_ab hElt_n T hTsub hTsum)
  · push Not at hE48
    have h4_sig : 4 ∣ sigma 1 n := by
      rw [hsig_n]
      exact four_dvd_sigma he1 he2 he3 he4 hp5_odd hp5_lo he5 hp6_odd hp6_lo he6
        hp7_odd hp7_lo he7 hp8_odd hp8_lo he8 hp9_odd hp9_lo he9 hn_lt
    have hn_odd : Odd n := by
      have h3o : Odd (3 ^ e1) := Odd.pow (by decide)
      have h13o : Odd (13 ^ e2) := Odd.pow (by decide)
      have h17o : Odd (17 ^ e3) := Odd.pow (by decide)
      have h19o : Odd (19 ^ e4) := Odd.pow (by decide)
      have h5o : Odd (p5 ^ e5) := Odd.pow hp5_odd
      have h6o : Odd (p6 ^ e6) := Odd.pow hp6_odd
      have h7o : Odd (p7 ^ e7) := Odd.pow hp7_odd
      have h8o : Odd (p8 ^ e8) := Odd.pow hp8_odd
      have h9o : Odd (p9 ^ e9) := Odd.pow hp9_odd
      exact (((((((h3o.mul h13o).mul h17o).mul h19o).mul h5o).mul h6o).mul h7o).mul h8o).mul h9o
    have hE_mod4 : E % 4 = 2 := by
      rcases h4_sig with ⟨q, hq⟩
      rcases hn_odd with ⟨r, hr⟩
      dsimp [E]; omega
    by_cases hbad : E = 2 ∨ E = 6 ∨ E = 38
    · have h9n : 9 ∣ n := dvd_trans (by decide : 9 ∣ M0) hM0_dvd_n
      have h13n : 13 ∣ n := dvd_trans (by decide : 13 ∣ M0) hM0_dvd_n
      have h17n : 17 ∣ n := dvd_trans (by decide : 17 ∣ M0) hM0_dvd_n
      have hp5n : p5 ∣ n := dvd_trans (dvd_pow_self p5 (n := e5) (by omega))
        ⟨3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by dsimp [n, m8, m7]; ring⟩
      have hp6n : p6 ∣ n := dvd_trans (dvd_pow_self p6 (n := e6) (by omega))
        ⟨3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by dsimp [n, m8, m7]; ring⟩
      have hp7n : p7 ∣ n := dvd_trans (dvd_pow_self p7 (n := e7) (by omega))
        ⟨3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p8 ^ e8 * p9 ^ e9, by dsimp [n, m8, m7]; ring⟩
      have hE_eq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 - 2 * n = 2 ∨
          powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 - 2 * n = 6 ∨
          powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 19 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 - 2 * n = 38 := by
        simpa [E, hsig_n] using hbad
      obtain ⟨hnot9, hnot13, hnot17, hnot5, hnot6, hnot7⟩ :=
        not_dvd_of_e_2_6_38 hab h9n h13n h17n hp5 hp5_lo hp5n hp6 (by omega) hp6n hp7 (by omega) hp7n hE_eq
      have hge48 := bad_div_implies_E_ge_48 he1 he2 he3 he4 hp5 hp5_lo hp5_hi he5
        hp6 hp6_lo hp6_hi h56 he6 hp7 hp7_lo hp7_hi h67 he7 hp8 hp8_lo h78 he8
        hp9 hp9_lo h89 he9 hm7_def hm8_def hn_lt hab hnot9 hnot13 hnot17 hnot5 hnot6 hnot7
      exact absurd hge48 (by dsimp [E, n, m8, m7] at hE48; rw [hsig_n] at hE48; exact not_le.mpr hE48)
    · push Not at hbad
      rcases small_mod4_subset_sum hE48 hE_mod4 hbad.1 hbad.2.1 hbad.2.2 with ⟨T, hTsub, hTsum⟩
      have hTsub_n : T ⊆ n.divisors := hTsub.trans (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hn_pos) hM0_dvd_n)
      exact hn_not_pp (pseudoperfect_of_divisor_sum hn_ab hElt_n T hTsub_n hTsum)

end OMA.Erdos470M37791

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1]
  intro xs ys ⟨hxs, hys, hlen⟩ _ hn_lt hweird hprim
  rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · cases hxs with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨_, _⟩
  · cases hxs with
    | cons h1 hxs =>
      cases hxs with
      | cons h2 hxs =>
        cases hxs with
        | cons h3 hxs =>
          cases hxs with
          | cons h4 _ =>
            rcases h1 with ⟨_, rfl, he1, _⟩
            rcases h2 with ⟨_, rfl, he2, _⟩
            rcases h3 with ⟨_, rfl, he3, _⟩
            rcases h4 with ⟨_, rfl, he4, _⟩
            rcases ys with _ | ⟨⟨p5, e5⟩, ys1⟩; · simp at hlen
            rcases ys1 with _ | ⟨⟨p6, e6⟩, ys2⟩; · simp at hlen
            rcases ys2 with _ | ⟨⟨p7, e7⟩, ys3⟩; · simp at hlen
            rcases ys3 with _ | ⟨⟨p8, e8⟩, ys4⟩; · simp at hlen
            rcases ys4 with _ | ⟨⟨p9, e9⟩, ys5⟩; · simp at hlen
            rcases ys5 with _ | ⟨_, _⟩
            · simp only [List.foldr] at hys
              rcases hys with ⟨hp5_21, _, hp5, hp5_odd, he5,
                ⟨h56, _, hp6, hp6_odd, he6,
                ⟨h67, _, hp7, hp7_odd, he7,
                ⟨h78, _, hp8, hp8_odd, he8,
                ⟨h89, _, hp9, hp9_odd, he9, _⟩⟩⟩⟩⟩
              have hprod :
                  ((([(3, e1), (13, e2), (17, e3), (19, e4)] ++
                    [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]).map
                    fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                  3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                simp [mul_assoc]
              rw [hprod] at hn_lt hweird hprim
              have hlim : (10 ^ 21 : ℕ) = OMA.Erdos470M37791.LIM := by decide
              rw [hlim] at hn_lt
              exact OMA.Erdos470M37791.solve_case he1 he2 he3 he4
                hp5 hp5_odd hp5_21 he5 hp6 hp6_odd h56 he6 hp7 hp7_odd h67 he7
                hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hn_lt hweird hprim
            · simp at hlen
  · cases hxs with
    | cons _ h => cases h with
      | cons _ h => cases h with
        | cons _ h => cases h with
          | cons _ h => cases h
