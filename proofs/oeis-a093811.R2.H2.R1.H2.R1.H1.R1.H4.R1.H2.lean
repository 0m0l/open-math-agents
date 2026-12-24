import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
Proof of `oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1.H2`:
`81 * digitProductSum n < 94 * 9 ^ K` for `5 ≤ K ≤ 15` and `10^(K-2) ≤ n < 10^(K-1)`.

Write the sum over complementary divisors `e ∣ n` (`d = n / e`). Using a two-digit prefix-max
bound `pref2` on `(n / e) / 10^(m - j - 1)` together with the reduction's fourth-power divisor
bound `n.divisors.card ^ 4 ≤ 19680 * n`:
* For `K ∈ {5, 6}` (`n < 10^5`), `τ(n) ≤ 210` and a 2-decade bound (`e < 100`) suffices directly.
* For `7 ≤ K ≤ 15` (`n < 10^14`), `τ(n) ≤ 37455`. Splitting on `5 ∣ n` and `2 ∣ n` restricts
  contributing divisors `e` to `e % 5 ≠ 0`, `e % 2 ≠ 0`, or `e % 2 = 0 ∨ e % 5 = 0` (since
  `10 ∣ n` and `gcd(e, 10) = 1` imply `10 ∣ n / e`, so `(Nat.digits 10 (n / e)).prod = 0`).
  Summing the antitone 5-decade bound over 84 exact breakpoints via closed-form residue counts
  discharges all three cases cleanly.
-/

namespace A093811H4H2

open OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1

/-- Prefix maximum of `(Nat.digits 10 q).prod` on `0 ≤ q < 100`. -/
def pref2 (q : ℕ) : ℕ :=
  if q ≤ 1 then 1
  else if q ≤ 2 then 2
  else if q ≤ 3 then 3
  else if q ≤ 4 then 4
  else if q ≤ 5 then 5
  else if q ≤ 6 then 6
  else if q ≤ 7 then 7
  else if q ≤ 8 then 8
  else if q ≤ 24 then 9
  else if q ≤ 25 then 10
  else if q ≤ 26 then 12
  else if q ≤ 27 then 14
  else if q ≤ 28 then 16
  else if q ≤ 36 then 18
  else if q ≤ 37 then 21
  else if q ≤ 38 then 24
  else if q ≤ 46 then 27
  else if q ≤ 47 then 28
  else if q ≤ 48 then 32
  else if q ≤ 57 then 36
  else if q ≤ 58 then 40
  else if q ≤ 67 then 45
  else if q ≤ 68 then 48
  else if q ≤ 77 then 54
  else if q ≤ 78 then 56
  else if q ≤ 87 then 63
  else if q ≤ 88 then 64
  else if q ≤ 98 then 72
  else 81

private lemma pref2_ge_fin : ∀ q : Fin 100, (Nat.digits 10 q.val).prod ≤ pref2 q.val := by
  decide +kernel

private lemma dp_le_pref2 {q : ℕ} (hq : q < 100) : (Nat.digits 10 q).prod ≤ pref2 q :=
  pref2_ge_fin ⟨q, hq⟩

private lemma pref2_step_fin : ∀ q : Fin 99, pref2 q.val ≤ pref2 (q.val + 1) := by
  decide +kernel

private lemma pref2_mono : ∀ {a b : ℕ}, a ≤ b → b < 100 → pref2 a ≤ pref2 b := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (pref2_step_fin ⟨b, by omega⟩)

private lemma dp_le_div_mul_pow9 :
    ∀ (k d : ℕ), (Nat.digits 10 d).prod ≤ (Nat.digits 10 (d / 10 ^ k)).prod * 9 ^ k
  | 0, d => by simp
  | k + 1, d => by
    by_cases hd0 : d = 0
    · subst hd0; simp; exact Nat.one_le_pow _ _ (by omega)
    · rw [dp_pos_step d (Nat.pos_of_ne_zero hd0)]
      have h1 : d % 10 ≤ 9 := by omega
      have h2 := dp_le_div_mul_pow9 k (d / 10)
      have hdiv : (d / 10) / 10 ^ k = d / 10 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [hdiv] at h2
      calc (d % 10) * (Nat.digits 10 (d / 10)).prod
          ≤ 9 * ((Nat.digits 10 (d / 10 ^ (k + 1))).prod * 9 ^ k) := Nat.mul_le_mul h1 h2
        _ = (Nat.digits 10 (d / 10 ^ (k + 1))).prod * 9 ^ (k + 1) := by
            rw [pow_succ']; ring

private lemma div_pow10_le {n e m s : ℕ} (hsm : s ≤ m) (hnm : n < 10 ^ m) :
    (n / e) / 10 ^ (m - s) ≤ (10 ^ s - 1) / e := by
  rw [Nat.div_div_eq_div_mul]
  have h1 : n ≤ 10 ^ m - 1 := by omega
  have h2 : n / (e * 10 ^ (m - s)) ≤ (10 ^ m - 1) / (e * 10 ^ (m - s)) :=
    Nat.div_le_div_right h1
  have h3 : (10 ^ m - 1) / (e * 10 ^ (m - s)) = ((10 ^ m - 1) / 10 ^ (m - s)) / e := by
    rw [mul_comm, Nat.div_div_eq_div_mul]
  have h4 : (10 ^ m - 1) / 10 ^ (m - s) = 10 ^ s - 1 := by
    have hp : 10 ^ m = 10 ^ (m - s) * 10 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsm]
    have hpos1 : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by omega)
    have hpos2 : 1 ≤ 10 ^ (m - s) := Nat.one_le_pow _ _ (by omega)
    have hle : 10 ^ (m - s) ≤ 10 ^ (m - s) * 10 ^ s := Nat.le_mul_of_pos_right _ (by omega)
    have hEq : 10 ^ m - 1 = 10 ^ (m - s) * (10 ^ s - 1) + (10 ^ (m - s) - 1) := by
      rw [hp, Nat.mul_sub, mul_one]; omega
    rw [hEq, Nat.mul_add_div (by omega : 0 < 10 ^ (m - s)),
      Nat.div_eq_of_lt (by omega : 10 ^ (m - s) - 1 < 10 ^ (m - s)), add_zero]
  rw [h3, h4] at h2
  exact h2

private lemma dp_bound_decade {n e m j : ℕ} (he : 0 < e) (hj0 : 1 ≤ j) (hj : 10 ^ (j - 1) ≤ e)
    (hjm : j + 1 ≤ m) (hnm : n < 10 ^ m) :
    9 ^ (j + 1) * (Nat.digits 10 (n / e)).prod ≤ 9 ^ m * pref2 ((10 ^ (j + 1) - 1) / e) := by
  have hq_le : (n / e) / 10 ^ (m - (j + 1)) ≤ (10 ^ (j + 1) - 1) / e :=
    div_pow10_le hjm hnm
  have hq_lt : (10 ^ (j + 1) - 1) / e < 100 := by
    rw [Nat.div_lt_iff_lt_mul he]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hpow : 10 ^ (k + 1 + 1) = 100 * 10 ^ k := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add]; norm_num
    have hle : 100 * 10 ^ k ≤ 100 * e := Nat.mul_le_mul_left 100 (by simpa using hj)
    have hpos : 1 ≤ 10 ^ (k + 1 + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hstep := dp_le_div_mul_pow9 (m - (j + 1)) (n / e)
  have hdp_q : (Nat.digits 10 ((n / e) / 10 ^ (m - (j + 1)))).prod ≤
      pref2 ((10 ^ (j + 1) - 1) / e) :=
    le_trans (dp_le_pref2 (lt_of_le_of_lt hq_le hq_lt)) (pref2_mono hq_le hq_lt)
  calc 9 ^ (j + 1) * (Nat.digits 10 (n / e)).prod
      ≤ 9 ^ (j + 1) * ((Nat.digits 10 ((n / e) / 10 ^ (m - (j + 1)))).prod * 9 ^ (m - (j + 1))) :=
        Nat.mul_le_mul_left _ hstep
    _ = (9 ^ (j + 1) * 9 ^ (m - (j + 1))) * (Nat.digits 10 ((n / e) / 10 ^ (m - (j + 1)))).prod := by
        ring
    _ = 9 ^ m * (Nat.digits 10 ((n / e) / 10 ^ (m - (j + 1)))).prod := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
    _ ≤ 9 ^ m * pref2 ((10 ^ (j + 1) - 1) / e) := Nat.mul_le_mul_left _ hdp_q

private lemma dp_bound_tail {n e m r : ℕ} (he : 10 ^ r ≤ e) (hrm : r ≤ m) (hnm : n < 10 ^ m) :
    9 ^ r * (Nat.digits 10 (n / e)).prod ≤ 9 ^ m := by
  have hd : n / e < 10 ^ (m - r) := by
    rw [Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by positivity) he)]
    calc n < 10 ^ m := hnm
      _ = 10 ^ (m - r) * 10 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
      _ ≤ 10 ^ (m - r) * e := Nat.mul_le_mul_left _ he
  calc 9 ^ r * (Nat.digits 10 (n / e)).prod
      ≤ 9 ^ r * 9 ^ (m - r) := Nat.mul_le_mul_left _ (dp_le_pow9 _ _ hd)
    _ = 9 ^ m := by rw [← pow_add, Nat.add_sub_of_le hrm]

/-! ### Part 1: `K = 5` or `K = 6` (`m ∈ {4, 5}`, `r = 2`) -/

def g2 (e : ℕ) : ℕ :=
  if e < 10 then pref2 (99 / e) * 9
  else if e < 100 then pref2 (999 / e)
  else 9

private lemma term2 {n e m : ℕ} (he : 0 < e) (hm : 3 ≤ m) (hnm : n < 10 ^ m) :
    9 ^ 3 * (Nat.digits 10 (n / e)).prod ≤ 9 ^ m * g2 e := by
  unfold g2
  split_ifs with h1 h2
  · have hb := dp_bound_decade (j := 1) he (by omega) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 3 * (Nat.digits 10 (n / e)).prod
        = 9 * (9 ^ 2 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 * (9 ^ m * pref2 (99 / e)) := Nat.mul_le_mul_left 9 hb
      _ = 9 ^ m * (pref2 (99 / e) * 9) := by ring
  · exact dp_bound_decade (j := 2) he (by omega) (by norm_num; omega) (by omega) hnm
  · have hb := dp_bound_tail (e := e) (r := 2) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 3 * (Nat.digits 10 (n / e)).prod
        = 9 * (9 ^ 2 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 * 9 ^ m := Nat.mul_le_mul_left 9 hb
      _ = 9 ^ m * 9 := by ring

private lemma g2_small : ∑ e ∈ Finset.Ico 1 100, g2 e = 3176 := by decide +kernel

private lemma bound_small_K {K n : ℕ} (hK5 : 5 ≤ K) (hK6 : K ≤ 6)
    (hlo : 10 ^ (K - 2) ≤ n) (hhi : n < 10 ^ (K - 1)) :
    81 * OMA.S_oeis_a093811.digitProductSum n < 94 * 9 ^ K := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hhi' : n < 10 ^ m := by simpa using hhi
  have hn5 : n < 10 ^ 5 := lt_of_lt_of_le hhi' (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcard := divisors_card_pow4_le n hn
  have hT : n.divisors.card ≤ 210 := by
    by_contra hc; push Not at hc
    have : 211 ^ 4 ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left hc 4
    omega
  have hsum : 9 ^ 3 * OMA.S_oeis_a093811.digitProductSum n ≤ 9 ^ m * (3176 + 9 * n.divisors.card) := by
    unfold OMA.S_oeis_a093811.digitProductSum
    rw [← Nat.sum_div_divisors n (fun d => (Nat.digits 10 d).prod), Finset.mul_sum]
    calc ∑ e ∈ n.divisors, 9 ^ 3 * (Nat.digits 10 (n / e)).prod
        ≤ ∑ e ∈ n.divisors, 9 ^ m * g2 e :=
          Finset.sum_le_sum fun e he =>
            term2 (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hn) (by omega) hhi'
      _ = 9 ^ m * ∑ e ∈ n.divisors, g2 e := by rw [Finset.mul_sum]
      _ ≤ 9 ^ m * (3176 + 9 * n.divisors.card) := by
          apply Nat.mul_le_mul_left
          rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun e => e < 100)]
          apply Nat.add_le_add
          · rw [← g2_small]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico] at he ⊢
              exact ⟨Nat.pos_of_dvd_of_pos he.1.1 hn, he.2⟩
            · intros; exact Nat.zero_le _
          · calc ∑ e ∈ n.divisors.filter (fun e => ¬ e < 100), g2 e
                = ∑ _e ∈ n.divisors.filter (fun e => ¬ e < 100), 9 := by
                  apply Finset.sum_congr rfl; intro e he
                  simp only [Finset.mem_filter] at he; unfold g2; split_ifs <;> omega
              _ = (n.divisors.filter (fun e => ¬ e < 100)).card * 9 := by simp
              _ ≤ n.divisors.card * 9 := Nat.mul_le_mul_right 9 (Finset.card_filter_le _ _)
              _ = 9 * n.divisors.card := by ring
  have hX : 0 < 9 ^ m := by positivity
  have h1 : 81 * (9 ^ 3 * OMA.S_oeis_a093811.digitProductSum n) ≤
      81 * (9 ^ m * (3176 + 9 * 210)) := by
    calc 81 * (9 ^ 3 * OMA.S_oeis_a093811.digitProductSum n)
        ≤ 81 * (9 ^ m * (3176 + 9 * n.divisors.card)) := Nat.mul_le_mul_left 81 hsum
      _ ≤ 81 * (9 ^ m * (3176 + 9 * 210)) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; omega
  have h2 : 81 * (3176 + 9 * 210) < 94 * 9 ^ 4 := by norm_num
  have h3 : 9 ^ 3 * (81 * OMA.S_oeis_a093811.digitProductSum n) < 9 ^ 3 * (94 * 9 ^ (m + 1)) := by
    have hrhs : 9 ^ 3 * (94 * 9 ^ (m + 1)) = 9 ^ m * (94 * 9 ^ 4) := by rw [pow_succ]; ring
    rw [hrhs]
    calc 9 ^ 3 * (81 * OMA.S_oeis_a093811.digitProductSum n)
        = 81 * (9 ^ 3 * OMA.S_oeis_a093811.digitProductSum n) := by ring
      _ ≤ 9 ^ m * (81 * (3176 + 9 * 210)) := by linarith
      _ < 9 ^ m * (94 * 9 ^ 4) := Nat.mul_lt_mul_of_pos_left h2 hX
  exact Nat.lt_of_mul_lt_mul_left h3

/-! ### Part 2: `7 ≤ K ≤ 15` (`6 ≤ m ≤ 14`, `r = 5`) -/

def g5 (e : ℕ) : ℕ :=
  if e < 10 then pref2 (99 / e) * 9 ^ 4
  else if e < 100 then pref2 (999 / e) * 9 ^ 3
  else if e < 1000 then pref2 (9999 / e) * 9 ^ 2
  else if e < 10000 then pref2 (99999 / e) * 9
  else if e < 100000 then pref2 (999999 / e)
  else 9

private lemma term5 {n e m : ℕ} (he : 0 < e) (hm : 6 ≤ m) (hnm : n < 10 ^ m) :
    9 ^ 6 * (Nat.digits 10 (n / e)).prod ≤ 9 ^ m * g5 e := by
  unfold g5
  split_ifs with h1 h2 h3 h4 h5
  · have hb := dp_bound_decade (j := 1) he (by omega) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 6 * (Nat.digits 10 (n / e)).prod
        = 9 ^ 4 * (9 ^ 2 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 ^ 4 * (9 ^ m * pref2 (99 / e)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ m * (pref2 (99 / e) * 9 ^ 4) := by ring
  · have hb := dp_bound_decade (j := 2) he (by omega) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 6 * (Nat.digits 10 (n / e)).prod
        = 9 ^ 3 * (9 ^ 3 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 ^ 3 * (9 ^ m * pref2 (999 / e)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ m * (pref2 (999 / e) * 9 ^ 3) := by ring
  · have hb := dp_bound_decade (j := 3) he (by omega) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 6 * (Nat.digits 10 (n / e)).prod
        = 9 ^ 2 * (9 ^ 4 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 ^ 2 * (9 ^ m * pref2 (9999 / e)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ m * (pref2 (9999 / e) * 9 ^ 2) := by ring
  · have hb := dp_bound_decade (j := 4) he (by omega) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 6 * (Nat.digits 10 (n / e)).prod
        = 9 * (9 ^ 5 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 * (9 ^ m * pref2 (99999 / e)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ m * (pref2 (99999 / e) * 9) := by ring
  · exact dp_bound_decade (j := 5) he (by omega) (by norm_num; omega) (by omega) hnm
  · have hb := dp_bound_tail (e := e) (r := 5) (by norm_num; omega) (by omega) hnm
    calc 9 ^ 6 * (Nat.digits 10 (n / e)).prod
        = 9 * (9 ^ 5 * (Nat.digits 10 (n / e)).prod) := by ring
      _ ≤ 9 * 9 ^ m := Nat.mul_le_mul_left _ hb
      _ = 9 ^ m * 9 := by ring

private lemma g5_anti_decade {lo hi a e : ℕ}
    (hdec : (lo = 1 ∧ hi = 10) ∨ (lo = 10 ∧ hi = 100) ∨ (lo = 100 ∧ hi = 1000) ∨
      (lo = 1000 ∧ hi = 10000) ∨ (lo = 10000 ∧ hi = 100000))
    (ha : lo ≤ a) (hae : a ≤ e) (he : e < hi) : g5 e ≤ g5 a := by
  rcases hdec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold g5
    rw [if_pos (by omega), if_pos (by omega)]
    exact Nat.mul_le_mul_right _
      (pref2_mono (Nat.div_le_div_left hae (by omega)) (Nat.div_lt_of_lt_mul (by omega)))
  · unfold g5
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    exact Nat.mul_le_mul_right _
      (pref2_mono (Nat.div_le_div_left hae (by omega)) (Nat.div_lt_of_lt_mul (by omega)))
  · unfold g5
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact Nat.mul_le_mul_right _
      (pref2_mono (Nat.div_le_div_left hae (by omega)) (Nat.div_lt_of_lt_mul (by omega)))
  · unfold g5
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact Nat.mul_le_mul_right _
      (pref2_mono (Nat.div_le_div_left hae (by omega)) (Nat.div_lt_of_lt_mul (by omega)))
  · unfold g5
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact pref2_mono (Nat.div_le_div_left hae (by omega)) (Nat.div_lt_of_lt_mul (by omega))

/-! Exact interval counts for the 3 residue predicates. -/

private lemma card_range_mod_zero (d : ℕ) (hd : 0 < d) :
    ∀ n : ℕ, ((Finset.range n).filter (fun e => e % d = 0)).card = (n + (d - 1)) / d
  | 0 => by simp; exact (Nat.div_eq_of_lt (by omega)).symm
  | n + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), card_range_mod_zero d hd n]
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      have h1 : (d * q + (d - 1)) / d = q := by
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
      have h2 : (d * q + 1 + (d - 1)) / d = q + 1 := by
        have : d * q + 1 + (d - 1) = d * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.mul_div_right _ hd]
      omega
    · rw [card_range_mod_zero d hd n]
      have hq : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      have hlt := Nat.mod_lt n hd
      have h1 : (n + (d - 1)) / d = n / d + 1 := by
        have : n + (d - 1) = d * (n / d + 1) + (n % d - 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : n % d - 1 < d), add_zero]
      have h2 : (n + 1 + (d - 1)) / d = n / d + 1 := by
        have : n + 1 + (d - 1) = d * (n / d + 1) + n % d := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
      omega

private lemma card_ico_filter (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter P).card + ((Finset.range a).filter P).card =
      ((Finset.range b).filter P).card := by
  have hdisj : Disjoint ((Finset.Ico a b).filter P) ((Finset.range a).filter P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  by_cases hP : P x
  · simp [hP]; omega
  · simp [hP]

private lemma card_ico_compl (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} :
    ((Finset.Ico a b).filter (fun e => ¬ P e)).card + ((Finset.Ico a b).filter P).card = b - a := by
  have hdisj : Disjoint ((Finset.Ico a b).filter (fun e => ¬ P e)) ((Finset.Ico a b).filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2; exact hx1.2 hx2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hu : (Finset.Ico a b).filter (fun e => ¬ P e) ∪ (Finset.Ico a b).filter P = Finset.Ico a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hP : P x <;> simp [hP]
  rw [hu, Nat.card_Ico]

def cntNo5 (a b : ℕ) : ℕ := (b - a) - ((b + 4) / 5 - (a + 4) / 5)
def cntOdd (a b : ℕ) : ℕ := (b - a) - ((b + 1) / 2 - (a + 1) / 2)
def cntD10 (a b : ℕ) : ℕ :=
  ((b + 1) / 2 - (a + 1) / 2) + ((b + 4) / 5 - (a + 4) / 5) - ((b + 9) / 10 - (a + 9) / 10)

private lemma card_ico_no5 {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun e => e % 5 ≠ 0)).card ≤ cntNo5 a b := by
  have h1 := card_ico_compl (fun e => e % 5 = 0) (a := a) (b := b)
  have h2 := card_ico_filter (fun e => e % 5 = 0) hab
  rw [card_range_mod_zero 5 (by omega), card_range_mod_zero 5 (by omega)] at h2
  norm_num at h2
  simp only [ne_eq]
  unfold cntNo5; omega

private lemma card_ico_odd {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun e => e % 2 ≠ 0)).card ≤ cntOdd a b := by
  have h1 := card_ico_compl (fun e => e % 2 = 0) (a := a) (b := b)
  have h2 := card_ico_filter (fun e => e % 2 = 0) hab
  rw [card_range_mod_zero 2 (by omega), card_range_mod_zero 2 (by omega)] at h2
  norm_num at h2
  simp only [ne_eq]
  unfold cntOdd; omega

private lemma card_ico_d10 {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun e => e % 2 = 0 ∨ e % 5 = 0)).card ≤ cntD10 a b := by
  have h2 := card_ico_filter (fun e => e % 2 = 0) hab
  have h5 := card_ico_filter (fun e => e % 5 = 0) hab
  have h10 := card_ico_filter (fun e => e % 10 = 0) hab
  rw [card_range_mod_zero 2 (by omega), card_range_mod_zero 2 (by omega)] at h2
  rw [card_range_mod_zero 5 (by omega), card_range_mod_zero 5 (by omega)] at h5
  rw [card_range_mod_zero 10 (by omega), card_range_mod_zero 10 (by omega)] at h10
  have hu : (Finset.Ico a b).filter (fun e => e % 2 = 0 ∨ e % 5 = 0) =
      (Finset.Ico a b).filter (fun e => e % 2 = 0) ∪ (Finset.Ico a b).filter (fun e => e % 5 = 0) := by
    ext x; simp [and_or_left]
  have hi : (Finset.Ico a b).filter (fun e => e % 2 = 0) ∩ (Finset.Ico a b).filter (fun e => e % 5 = 0) =
      (Finset.Ico a b).filter (fun e => e % 10 = 0) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h2x⟩, ⟨_, h5x⟩⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, h10x⟩; exact ⟨⟨hx, by omega⟩, ⟨hx, by omega⟩⟩
  have hcard := Finset.card_union_add_card_inter
    ((Finset.Ico a b).filter (fun e => e % 2 = 0))
    ((Finset.Ico a b).filter (fun e => e % 5 = 0))
  rw [← hu, hi] at hcard
  unfold cntD10; omega

/-! Chain summation over sorted breakpoints within a single decade. -/

def chainSum (cnt : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => cnt a b * g5 a + chainSum cnt (b :: rest)

def validChain (lo hi : ℕ) : List ℕ → Bool
  | [] => false
  | [x] => decide (x = hi) && decide (lo ≤ x)
  | a :: b :: rest => decide (lo ≤ a) && decide (a ≤ b) && validChain lo hi (b :: rest)

private lemma validChain_head_le_hi (lo hi : ℕ) :
    ∀ (a : ℕ) (rest : List ℕ), validChain lo hi (a :: rest) = true → a ≤ hi
  | a, [], hv => by
    unfold validChain at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
  | a, b :: rest, hv => by
    unfold validChain at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have := validChain_head_le_hi lo hi b rest hv.2
    omega

private lemma sum_ico_split (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ e ∈ (Finset.Ico a c).filter P, g5 e =
      ∑ e ∈ (Finset.Ico a b).filter P, g5 e + ∑ e ∈ (Finset.Ico b c).filter P, g5 e := by
  have hu : (Finset.Ico a c).filter P =
      (Finset.Ico a b).filter P ∪ (Finset.Ico b c).filter P := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    by_cases hP : P x
    · simp [hP]; omega
    · simp [hP]
  have hd : Disjoint ((Finset.Ico a b).filter P) ((Finset.Ico b c).filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  rw [hu, Finset.sum_union hd]

private lemma sum_ico_chain (P : ℕ → Prop) [DecidablePred P] (cnt : ℕ → ℕ → ℕ)
    (hcnt : ∀ a b, a ≤ b → ((Finset.Ico a b).filter P).card ≤ cnt a b)
    (lo hi : ℕ)
    (hdec : (lo = 1 ∧ hi = 10) ∨ (lo = 10 ∧ hi = 100) ∨ (lo = 100 ∧ hi = 1000) ∨
      (lo = 1000 ∧ hi = 10000) ∨ (lo = 10000 ∧ hi = 100000)) :
    ∀ (a : ℕ) (rest : List ℕ), validChain lo hi (a :: rest) = true →
      ∑ e ∈ (Finset.Ico a hi).filter P, g5 e ≤ chainSum cnt (a :: rest)
  | a, [], hv => by
    unfold validChain at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [hv.1, Finset.Ico_self, Finset.filter_empty, Finset.sum_empty]
    exact Nat.zero_le _
  | a, b :: rest, hv => by
    unfold validChain at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hab : a ≤ b := hv.1.2
    have ha_lo : lo ≤ a := hv.1.1
    have hb_hi : b ≤ hi := validChain_head_le_hi lo hi b rest hv.2
    rw [sum_ico_split P hab hb_hi]
    unfold chainSum
    apply Nat.add_le_add
    · calc ∑ e ∈ (Finset.Ico a b).filter P, g5 e
          ≤ ∑ _e ∈ (Finset.Ico a b).filter P, g5 a := by
            apply Finset.sum_le_sum; intro e he
            simp only [Finset.mem_filter, Finset.mem_Ico] at he
            exact g5_anti_decade hdec ha_lo he.1.1 (lt_of_lt_of_le he.1.2 hb_hi)
        _ = ((Finset.Ico a b).filter P).card * g5 a := by simp
        _ ≤ cnt a b * g5 a := Nat.mul_le_mul_right _ (hcnt a b hab)
    · exact sum_ico_chain P cnt hcnt lo hi hdec b rest hv.2

def pts1 : List ℕ := [1, 2, 3, 4, 10]
def pts2 : List ℕ := [10, 11, 12, 13, 15, 17, 18, 21, 22, 26, 27, 28, 35, 36, 38, 39, 40, 100]
def pts3 : List ℕ := [100, 102, 113, 114, 127, 129, 145, 148, 170, 173, 205, 209, 213, 257, 264, 271, 345, 358, 371, 385, 400, 1000]
def pts4 : List ℕ := [1000, 1011, 1124, 1137, 1266, 1283, 1450, 1471, 1695, 1725, 2041, 2084, 2128, 2565, 2632, 2703, 3449, 3572, 3704, 3847, 4000, 10000]
def pts5 : List ℕ := [10000, 10102, 11236, 11364, 12659, 12821, 14493, 14706, 16950, 17242, 20409, 20834, 21277, 25642, 26316, 27028, 34483, 35715, 37038, 38462, 40000, 100000]

private lemma sum_ico_1_100000 (P : ℕ → Prop) [DecidablePred P] (cnt : ℕ → ℕ → ℕ)
    (hcnt : ∀ a b, a ≤ b → ((Finset.Ico a b).filter P).card ≤ cnt a b) :
    ∑ e ∈ (Finset.Ico 1 100000).filter P, g5 e ≤
      chainSum cnt pts1 + chainSum cnt pts2 + chainSum cnt pts3 +
        chainSum cnt pts4 + chainSum cnt pts5 := by
  rw [sum_ico_split P (a := 1) (b := 10) (c := 100000) (by omega) (by omega),
      sum_ico_split P (a := 10) (b := 100) (c := 100000) (by omega) (by omega),
      sum_ico_split P (a := 100) (b := 1000) (c := 100000) (by omega) (by omega),
      sum_ico_split P (a := 1000) (b := 10000) (c := 100000) (by omega) (by omega)]
  have h1 : ∑ e ∈ (Finset.Ico 1 10).filter P, g5 e ≤ chainSum cnt pts1 :=
    sum_ico_chain P cnt hcnt 1 10 (Or.inl ⟨rfl, rfl⟩) 1 _ (by decide +kernel : validChain 1 10 pts1 = true)
  have h2 : ∑ e ∈ (Finset.Ico 10 100).filter P, g5 e ≤ chainSum cnt pts2 :=
    sum_ico_chain P cnt hcnt 10 100 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 10 _ (by decide +kernel : validChain 10 100 pts2 = true)
  have h3 : ∑ e ∈ (Finset.Ico 100 1000).filter P, g5 e ≤ chainSum cnt pts3 :=
    sum_ico_chain P cnt hcnt 100 1000 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) 100 _ (by decide +kernel : validChain 100 1000 pts3 = true)
  have h4 : ∑ e ∈ (Finset.Ico 1000 10000).filter P, g5 e ≤ chainSum cnt pts4 :=
    sum_ico_chain P cnt hcnt 1000 10000 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) 1000 _ (by decide +kernel : validChain 1000 10000 pts4 = true)
  have h5 : ∑ e ∈ (Finset.Ico 10000 100000).filter P, g5 e ≤ chainSum cnt pts5 :=
    sum_ico_chain P cnt hcnt 10000 100000 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) 10000 _ (by decide +kernel : validChain 10000 100000 pts5 = true)
  omega

private lemma eval_no5 :
    chainSum cntNo5 pts1 + chainSum cntNo5 pts2 + chainSum cntNo5 pts3 +
      chainSum cntNo5 pts4 + chainSum cntNo5 pts5 = 5128614 := by decide +kernel

private lemma eval_odd :
    chainSum cntOdd pts1 + chainSum cntOdd pts2 + chainSum cntOdd pts3 +
      chainSum cntOdd pts4 + chainSum cntOdd pts5 = 3292529 := by decide +kernel

private lemma eval_d10 :
    chainSum cntD10 pts1 + chainSum cntD10 pts2 + chainSum cntD10 pts3 +
      chainSum cntD10 pts4 + chainSum cntD10 pts5 = 3468831 := by decide +kernel

private lemma dp_eq_zero_of_ten_dvd {n e : ℕ} (hn : 0 < n) (he : e ∣ n)
    (h2n : 2 ∣ n) (h5n : 5 ∣ n) (he2 : e % 2 ≠ 0) (he5 : e % 5 ≠ 0) :
    (Nat.digits 10 (n / e)).prod = 0 := by
  obtain ⟨d, rfl⟩ := he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left d he0]
  have hc2 : Nat.Coprime 2 e := (Nat.prime_two.coprime_iff_not_dvd).2 (fun h => he2 (Nat.mod_eq_zero_of_dvd h))
  have hc5 : Nat.Coprime 5 e := (Nat.prime_five.coprime_iff_not_dvd).2 (fun h => he5 (Nat.mod_eq_zero_of_dvd h))
  have hd2 : 2 ∣ d := hc2.dvd_of_dvd_mul_left h2n
  have hd5 : 5 ∣ d := hc5.dvd_of_dvd_mul_left h5n
  have hd10 : 10 ∣ d := by
    have : Nat.Coprime 2 5 := by decide
    exact this.mul_dvd_of_dvd_of_dvd hd2 hd5
  rw [dp_pos_step d hd0, Nat.mod_eq_zero_of_dvd hd10, zero_mul]

private lemma sum_g5_filter (n : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∑ e ∈ (Finset.Ico 1 100000).filter P, g5 e ≤ B) :
    ∑ e ∈ n.divisors.filter P, g5 e ≤ B + 9 * n.divisors.card := by
  rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter P) (fun e => e < 100000)]
  apply Nat.add_le_add
  · refine le_trans ?_ hB
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico] at he ⊢
      exact ⟨⟨Nat.pos_of_dvd_of_pos he.1.1.1 hn, he.2⟩, he.1.2⟩
    · intros; exact Nat.zero_le _
  · calc ∑ e ∈ (n.divisors.filter P).filter (fun e => ¬ e < 100000), g5 e
        = ∑ _e ∈ (n.divisors.filter P).filter (fun e => ¬ e < 100000), 9 := by
          apply Finset.sum_congr rfl; intro e he
          simp only [Finset.mem_filter] at he; unfold g5; split_ifs <;> omega
      _ = ((n.divisors.filter P).filter (fun e => ¬ e < 100000)).card * 9 := by simp
      _ ≤ n.divisors.card * 9 :=
          Nat.mul_le_mul_right 9 (le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))
      _ = 9 * n.divisors.card := by ring

private lemma bound_large_K {K n : ℕ} (hK7 : 7 ≤ K) (hK15 : K ≤ 15)
    (hlo : 10 ^ (K - 2) ≤ n) (hhi : n < 10 ^ (K - 1)) :
    81 * OMA.S_oeis_a093811.digitProductSum n < 94 * 9 ^ K := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hhi' : n < 10 ^ m := by simpa using hhi
  have hn14 : n < 10 ^ 14 := lt_of_lt_of_le hhi' (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcard := divisors_card_pow4_le n hn
  have hT : n.divisors.card ≤ 37455 := by
    by_contra hc; push Not at hc
    have : 37456 ^ 4 ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left hc 4
    omega
  have hsum : 9 ^ 6 * OMA.S_oeis_a093811.digitProductSum n ≤ 9 ^ m * (5128614 + 9 * n.divisors.card) := by
    unfold OMA.S_oeis_a093811.digitProductSum
    rw [← Nat.sum_div_divisors n (fun d => (Nat.digits 10 d).prod), Finset.mul_sum]
    by_cases h5 : 5 ∣ n
    · by_cases h2 : 2 ∣ n
      · have hflt : ∑ e ∈ n.divisors, 9 ^ 6 * (Nat.digits 10 (n / e)).prod =
            ∑ e ∈ n.divisors.filter (fun e => e % 2 = 0 ∨ e % 5 = 0),
              9 ^ 6 * (Nat.digits 10 (n / e)).prod := by
          rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun e => e % 2 = 0 ∨ e % 5 = 0)]
          have hz : ∑ e ∈ n.divisors.filter (fun e => ¬ (e % 2 = 0 ∨ e % 5 = 0)),
              9 ^ 6 * (Nat.digits 10 (n / e)).prod = 0 := by
            apply Finset.sum_eq_zero; intro e he
            simp only [Finset.mem_filter, Nat.mem_divisors, not_or] at he
            rw [dp_eq_zero_of_ten_dvd hn he.1.1 h2 h5 he.2.1 he.2.2, mul_zero]
          omega
        rw [hflt]
        calc ∑ e ∈ n.divisors.filter (fun e => e % 2 = 0 ∨ e % 5 = 0),
              9 ^ 6 * (Nat.digits 10 (n / e)).prod
            ≤ ∑ e ∈ n.divisors.filter (fun e => e % 2 = 0 ∨ e % 5 = 0), 9 ^ m * g5 e :=
              Finset.sum_le_sum fun e he => by
                simp only [Finset.mem_filter] at he
                exact term5 (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he.1) hn) (by omega) hhi'
          _ = 9 ^ m * ∑ e ∈ n.divisors.filter (fun e => e % 2 = 0 ∨ e % 5 = 0), g5 e := by
              rw [Finset.mul_sum]
          _ ≤ 9 ^ m * (3468831 + 9 * n.divisors.card) :=
              Nat.mul_le_mul_left _ (sum_g5_filter n hn _ 3468831
                (by rw [← eval_d10]; exact sum_ico_1_100000 _ cntD10 (fun a b h => card_ico_d10 h)))
          _ ≤ 9 ^ m * (5128614 + 9 * n.divisors.card) := by
              apply Nat.mul_le_mul_left; omega
      · have hflt : n.divisors = n.divisors.filter (fun e => e % 2 ≠ 0) := by
          ext e; simp only [Finset.mem_filter, Nat.mem_divisors, iff_self_and]
          intro he hmod
          exact h2 (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) he.1)
        conv_lhs => rw [hflt]
        calc ∑ e ∈ n.divisors.filter (fun e => e % 2 ≠ 0), 9 ^ 6 * (Nat.digits 10 (n / e)).prod
            ≤ ∑ e ∈ n.divisors.filter (fun e => e % 2 ≠ 0), 9 ^ m * g5 e :=
              Finset.sum_le_sum fun e he => by
                simp only [Finset.mem_filter] at he
                exact term5 (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he.1) hn) (by omega) hhi'
          _ = 9 ^ m * ∑ e ∈ n.divisors.filter (fun e => e % 2 ≠ 0), g5 e := by rw [Finset.mul_sum]
          _ ≤ 9 ^ m * (3292529 + 9 * n.divisors.card) :=
              Nat.mul_le_mul_left _ (sum_g5_filter n hn _ 3292529
                (by rw [← eval_odd]; exact sum_ico_1_100000 _ cntOdd (fun a b h => card_ico_odd h)))
          _ ≤ 9 ^ m * (5128614 + 9 * n.divisors.card) := by
              apply Nat.mul_le_mul_left; omega
    · have hflt : n.divisors = n.divisors.filter (fun e => e % 5 ≠ 0) := by
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, iff_self_and]
        intro he hmod
        exact h5 (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) he.1)
      conv_lhs => rw [hflt]
      calc ∑ e ∈ n.divisors.filter (fun e => e % 5 ≠ 0), 9 ^ 6 * (Nat.digits 10 (n / e)).prod
          ≤ ∑ e ∈ n.divisors.filter (fun e => e % 5 ≠ 0), 9 ^ m * g5 e :=
            Finset.sum_le_sum fun e he => by
              simp only [Finset.mem_filter] at he
              exact term5 (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he.1) hn) (by omega) hhi'
        _ = 9 ^ m * ∑ e ∈ n.divisors.filter (fun e => e % 5 ≠ 0), g5 e := by rw [Finset.mul_sum]
        _ ≤ 9 ^ m * (5128614 + 9 * n.divisors.card) :=
            Nat.mul_le_mul_left _ (sum_g5_filter n hn _ 5128614
              (by rw [← eval_no5]; exact sum_ico_1_100000 _ cntNo5 (fun a b h => card_ico_no5 h)))
  have hX : 0 < 9 ^ m := by positivity
  have h1 : 81 * (9 ^ 6 * OMA.S_oeis_a093811.digitProductSum n) ≤
      81 * (9 ^ m * (5128614 + 9 * 37455)) := by
    calc 81 * (9 ^ 6 * OMA.S_oeis_a093811.digitProductSum n)
        ≤ 81 * (9 ^ m * (5128614 + 9 * n.divisors.card)) := Nat.mul_le_mul_left 81 hsum
      _ ≤ 81 * (9 ^ m * (5128614 + 9 * 37455)) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; omega
  have h2 : 81 * (5128614 + 9 * 37455) < 94 * 9 ^ 7 := by norm_num
  have h3 : 9 ^ 6 * (81 * OMA.S_oeis_a093811.digitProductSum n) < 9 ^ 6 * (94 * 9 ^ (m + 1)) := by
    have hrhs : 9 ^ 6 * (94 * 9 ^ (m + 1)) = 9 ^ m * (94 * 9 ^ 7) := by rw [pow_succ]; ring
    rw [hrhs]
    calc 9 ^ 6 * (81 * OMA.S_oeis_a093811.digitProductSum n)
        = 81 * (9 ^ 6 * OMA.S_oeis_a093811.digitProductSum n) := by ring
      _ ≤ 9 ^ m * (81 * (5128614 + 9 * 37455)) := by linarith
      _ < 9 ^ m * (94 * 9 ^ 7) := Nat.mul_lt_mul_of_pos_left h2 hX
  exact Nat.lt_of_mul_lt_mul_left h3

end A093811H4H2

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro K hK5 hK15 n hlo hhi
  by_cases hK6 : K ≤ 6
  · exact A093811H4H2.bound_small_K hK5 hK6 hlo hhi
  · exact A093811H4H2.bound_large_K (by omega) hK15 hlo hhi
