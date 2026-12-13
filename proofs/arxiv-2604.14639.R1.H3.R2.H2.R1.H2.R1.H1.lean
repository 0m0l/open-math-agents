import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
For `m ≤ 3*r - 1`, the recurrence for successive binomial coefficients
bounds their ratio by `Q_j = (3*r - 1 - j)/(j + 1)`. Let
`B_j = (3*r - 1 - j + s)/(j + 1)` and write `N_j` for the numerator
prefix sum. The induction giving `N_{j+1} < B_j^l * N_j` uses
`1 - (Q_j/B_{j-1})^l ≤ B_j^l - Q_j^l` at each positive index.
The shifts 3, 2, and 1 give bounds for exponents 1, 2, and at least 3,
respectively. At the smallest indices with exponent greater than 1,
the final coefficient alone suffices.
The denominator uses the binomial theorem, Vandermonde's identity, and
the denominator bound in arxiv-2604.14639.R1.H3.R2.
-/

namespace OMA.GlasbyPasemanRightBoundary

open scoped BigOperators

noncomputable section

private def term (m l j : ℕ) : ℝ := (m.choose j : ℝ) ^ l

private def prefixSum (m l j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), term m l i

private lemma term_nonneg (m l i : ℕ) : 0 ≤ term m l i := by
  unfold term
  positivity

private lemma prefix_pos (m l j : ℕ) : 0 < prefixSum m l j := by
  unfold prefixSum
  rw [Finset.sum_range_succ']
  have h : 0 ≤ ∑ i ∈ Finset.range j, term m l (i + 1) :=
    Finset.sum_nonneg fun i _ => term_nonneg m l (i + 1)
  have ht : term m l 0 = 1 := by simp [term]
  rw [ht]
  exact add_pos_of_nonneg_of_pos h zero_lt_one

private lemma term_le_prefix (m l j : ℕ) : term m l j ≤ prefixSum m l j := by
  exact Finset.single_le_sum (fun i _ => term_nonneg m l i) (by simp)

private lemma prefix_succ (m l j : ℕ) :
    prefixSum m l (j + 1) = prefixSum m l j + term m l (j + 1) :=
  Finset.sum_range_succ _ (j + 1)

private lemma pow_gap_lower (l : ℕ) (hl : 0 < l) {v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (l : ℝ) * v ^ (l - 1) * (u - v) ≤ u ^ l - v ^ l := by
  rw [← geom_sum₂_mul u v l]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hvu)
  calc
    (l : ℝ) * v ^ (l - 1) = ∑ _i ∈ Finset.range l, v ^ (l - 1) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hidx : i + (l - 1 - i) = l - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc
        v ^ (l - 1) = v ^ i * v ^ (l - 1 - i) := by rw [← pow_add, hidx]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu i) (pow_nonneg hv _)

private lemma one_sub_pow_le (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ l ≤ (l : ℝ) * (1 - t) := by
  rw [← geom_sum_mul_of_le_one ht1]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht1)
  calc
    (∑ i ∈ Finset.range l, t ^ i) ≤
        ∑ _i ∈ Finset.range l, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_one₀ ht ht1
    _ = _ := by simp

/-- Shifted ratio for row `3*r - 1`. -/
private def ratio (r j : ℕ) (s : ℝ) : ℝ :=
  (3 * (r : ℝ) - 1 - j + s) / ((j : ℝ) + 1)

private lemma ratio_mono {r i j : ℕ} {s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hij : i ≤ j) (hj : j ≤ r) : ratio r j s ≤ ratio r i s := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ r := by exact_mod_cast hj
  unfold ratio
  calc
    _ ≤ (3 * (r : ℝ) - 1 - j + s) / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma ratio_pos {r : ℕ} (hr : 1 ≤ r) : 0 < ratio r r 0 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold ratio
  exact div_pos (by linarith) (by positivity)

private lemma term_succ_le {m l r j : ℕ} (hm : m + 1 ≤ 3 * r) (hj : j ≤ m) :
    term m l (j + 1) ≤ ratio r j 0 ^ l * term m l j := by
  have hm' : (m : ℝ) + 1 ≤ 3 * r := by exact_mod_cast hm
  have hrec : (m.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (m.choose j : ℝ) * ((m : ℝ) - j) := by
    rw [← Nat.cast_sub hj]
    exact_mod_cast Nat.choose_succ_right_eq m j
  unfold term
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold ratio
  rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [hrec, mul_comm (3 * (r : ℝ) - 1 - j)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The extra shift in the ratio compensates for its change from one index to the next. -/
private lemma shifted_growth {m l r : ℕ} {s : ℝ}
    (hl : 0 < l) (hr : 1 ≤ r) (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r) (hs : 1 ≤ s)
    (hb : 1 < ratio r r s) (hshift : (s + 3) / 2 ≤ s * ratio r r 0 ^ (l - 1)) :
    prefixSum m l (r + 1) < ratio r r s ^ l * prefixSum m l r := by
  let q := fun j => ratio r j 0
  let b := fun j => ratio r j s
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hqr : 0 < q r := ratio_pos hr
  have hq (j : ℕ) (hj : j ≤ r) : q r ≤ q j := ratio_mono hr le_rfl hj le_rfl
  have hq0 (j : ℕ) (hj : j ≤ r) : 0 ≤ q j := hqr.le.trans (hq j hj)
  have hb' (j : ℕ) (hj : j ≤ r) : 1 < b j :=
    hb.trans_le (ratio_mono hr (by linarith) hj le_rfl)
  have hgap (j : ℕ) (hj : j ≤ r) :
      (l : ℝ) * ((s + 3) / 2 / ((j : ℝ) + 1)) ≤ b j ^ l - q j ^ l := by
    have heq : b j - q j = s / ((j : ℝ) + 1) := by
      simp only [b, q, ratio, add_zero, ← sub_div]
      ring
    have hle : q j ≤ b j := by
      have := div_nonneg (show 0 ≤ s by linarith) (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
      linarith
    have hpow : (s + 3) / 2 ≤ s * q j ^ (l - 1) :=
      hshift.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hqr.le (hq j hj) _) (by linarith))
    calc
      _ ≤ (l : ℝ) * (s * q j ^ (l - 1) / ((j : ℝ) + 1)) := by
        gcongr
      _ = (l : ℝ) * q j ^ (l - 1) * (b j - q j) := by rw [heq]; ring
      _ ≤ _ := pow_gap_lower l hl (hq0 j hj) hle
  have hstep (i : ℕ) (hi : i + 1 ≤ r) :
      q (i + 1) ^ l * (b i ^ l - 1) ≤ (b (i + 1) ^ l - 1) * b i ^ l := by
    have hbi := hb' i (by omega)
    have hqle : q (i + 1) ≤ b i := by
      refine (ratio_mono hr le_rfl (Nat.le_succ i) hi).trans ?_
      change ratio r i 0 ≤ ratio r i s
      unfold ratio
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hrc : (i : ℝ) + 1 ≤ r := by exact_mod_cast hi
    have hden : 0 < 3 * (r : ℝ) - (i + 1) + s := by linarith
    have hform : ((i : ℝ) + 2) * (1 - q (i + 1) / b i) =
        1 + (s + 1) * ((i : ℝ) + 1) / (3 * (r : ℝ) - (i + 1) + s) := by
      dsimp [q, b, ratio]
      push_cast
      field_simp (disch := linarith)
      ring
    have hfrac : ((i : ℝ) + 1) / (3 * (r : ℝ) - (i + 1) + s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    have hscaled : ((i : ℝ) + 2) * (1 - q (i + 1) / b i) ≤ (s + 3) / 2 := by
      rw [hform, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ s + 1 by linarith)
      linarith
    have hdelta : 1 - q (i + 1) / b i ≤ (s + 3) / 2 / ((i : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      simpa only [mul_comm] using hscaled
    have hineq : 1 - (q (i + 1) / b i) ^ l ≤ b (i + 1) ^ l - q (i + 1) ^ l := by
      calc
        _ ≤ (l : ℝ) * (1 - q (i + 1) / b i) :=
          one_sub_pow_le l (div_nonneg (hq0 _ hi) (by linarith)) ((div_le_one (by linarith)).2 hqle)
        _ ≤ (l : ℝ) * ((s + 3) / 2 / ((i : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hdelta (by positivity)
        _ ≤ _ := by
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hgap (i + 1) hi
    have hbip : 0 < b i ^ l := pow_pos (by linarith) _
    rw [div_pow] at hineq
    have hclear := mul_le_mul_of_nonneg_right hineq hbip.le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hbip.ne'] at hclear
    linarith only [hclear, show (b (i + 1) ^ l - 1) * b i ^ l -
        q (i + 1) ^ l * (b i ^ l - 1) =
        (b (i + 1) ^ l - q (i + 1) ^ l) * b i ^ l - (b i ^ l - q (i + 1) ^ l) by ring]
  have hind : ∀ j ≤ r, term m l (j + 1) < (b j ^ l - 1) * prefixSum m l j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hgap0 : (l : ℝ) * ((s + 3) / 2) ≤ b 0 ^ l - q 0 ^ l := by
        simpa using hgap 0 (Nat.zero_le r)
      have hbase := term_succ_le (l := l) hm (Nat.zero_le m)
      have hgt : 1 < (l : ℝ) * ((s + 3) / 2) := by
        calc
          (1 : ℝ) < (s + 3) / 2 := by linarith
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hl' (show 0 ≤ (s + 3) / 2 by linarith)
      have ht : term m l 0 = 1 := by simp [term]
      have hp : prefixSum m l 0 = 1 := by simp [prefixSum, ht]
      change term m l (0 + 1) ≤ q 0 ^ l * term m l 0 at hbase
      rw [ht, mul_one] at hbase
      rw [hp, mul_one]
      linarith
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hbi : 1 < b i ^ l := one_lt_pow₀ (hb' i (by omega)) hl.ne'
      have hqpow : 0 < q (i + 1) ^ l := pow_pos (hqr.trans_le (hq (i + 1) hi)) _
      have hrec : b i ^ l * term m l (i + 1) < (b i ^ l - 1) * prefixSum m l (i + 1) := by
        rw [prefix_succ]
        linarith only [hprev, show (b i ^ l - 1) * (prefixSum m l i + term m l (i + 1)) -
            b i ^ l * term m l (i + 1) =
            (b i ^ l - 1) * prefixSum m l i - term m l (i + 1) by ring]
      apply lt_of_mul_lt_mul_left (a := b i ^ l) _ (by linarith)
      calc
        b i ^ l * term m l (i + 1 + 1) ≤ b i ^ l * (q (i + 1) ^ l * term m l (i + 1)) :=
          mul_le_mul_of_nonneg_left (term_succ_le hm (hi.trans hrm)) (by linarith)
        _ = q (i + 1) ^ l * (b i ^ l * term m l (i + 1)) := by ring
        _ < q (i + 1) ^ l * ((b i ^ l - 1) * prefixSum m l (i + 1)) :=
          mul_lt_mul_of_pos_left hrec hqpow
        _ = (q (i + 1) ^ l * (b i ^ l - 1)) * prefixSum m l (i + 1) := by ring
        _ ≤ ((b (i + 1) ^ l - 1) * b i ^ l) * prefixSum m l (i + 1) :=
          mul_le_mul_of_nonneg_right (hstep i hi) (prefix_pos _ _ _).le
        _ = _ := by ring
  have h := hind r le_rfl
  rw [prefix_succ]
  rw [sub_mul, one_mul] at h
  linarith only [h]

private def lowerRatio (r : ℕ) : ℝ := 2 * ((r : ℝ) + 1) / ((r : ℝ) + 2)

private lemma denominator_ge (l r : ℕ) :
    lowerRatio r ^ l * prefixSum r l r ≤ prefixSum (r + 1) l (r + 1) := by
  unfold lowerRatio
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_lower 1 one_pos l r
  simpa only [one_pow, mul_one, one_add_one_eq_two, prefixSum, term, mul_comm] using h

private lemma strict_of_growth {m l r : ℕ} {a : ℝ}
    (hN : prefixSum m l (r + 1) < a * prefixSum m l r)
    (hD : a * prefixSum r l r ≤ prefixSum (r + 1) l (r + 1)) :
    prefixSum m l (r + 1) * prefixSum r l r <
      prefixSum m l r * prefixSum (r + 1) l (r + 1) := by
  calc
    _ < (a * prefixSum m l r) * prefixSum r l r :=
      mul_lt_mul_of_pos_right hN (prefix_pos _ _ _)
    _ = prefixSum m l r * (a * prefixSum r l r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (prefix_pos _ _ _).le

private lemma small_power {q g : ℝ} (hq : 0 ≤ q) (hqg : q ≤ g) (hg : 1 ≤ g)
    {k l : ℕ} (hkl : k ≤ l) (h : 1 + q ^ k < g ^ k) : 1 + q ^ l < g ^ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ q, pow_succ g]
    calc
      1 + q ^ n * q ≤ (1 + q ^ n) * g := by
        rw [add_mul, one_mul]
        exact add_le_add hg (mul_le_mul_of_nonneg_left hqg (pow_nonneg hq _))
      _ < _ := mul_lt_mul_of_pos_right ih (by linarith)

private lemma growth_of_one_add_pow {m l r : ℕ} (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r)
    (h : 1 + ratio r r 0 ^ l < lowerRatio r ^ l) :
    prefixSum m l (r + 1) < lowerRatio r ^ l * prefixSum m l r := by
  rw [prefix_succ]
  calc
    _ ≤ prefixSum m l r + ratio r r 0 ^ l * term m l r :=
      add_le_add (le_refl _) (term_succ_le hm hrm)
    _ ≤ (1 + ratio r r 0 ^ l) * prefixSum m l r := by
      rw [add_mul, one_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (term_le_prefix m l r)
        (pow_nonneg (ratio_pos (by omega : 1 ≤ r)).le _))
    _ < _ := mul_lt_mul_of_pos_right h (prefix_pos _ _ _)

private lemma diagonal_ratio (r : ℕ) (s : ℝ) :
    ratio r r s = (2 * (r : ℝ) - 1 + s) / ((r : ℝ) + 1) := by unfold ratio; ring

private lemma prefix_square (r : ℕ) : prefixSum r 2 r = (r.centralBinom : ℝ) := by
  simp only [prefixSum, term, ← Nat.cast_pow, ← Nat.cast_sum,
    Nat.sum_range_choose_sq, ← Nat.centralBinom_eq_two_mul_choose]

private lemma right_descent {l m r : ℕ}
    (hl : 0 < l) (hr : 1 ≤ r) (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r) :
    prefixSum m l (r + 1) * prefixSum r l r <
      prefixSum m l r * prefixSum (r + 1) l (r + 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  by_cases hl1 : l = 1
  · subst l
    have hb : ratio r r 3 = 2 := by
      rw [diagonal_ratio, div_eq_iff (by positivity)]
      ring
    refine strict_of_growth (a := 2) ?_ ?_
    · simpa only [hb, pow_one] using
        (shifted_growth (l := 1) (s := 3) (by omega) hr hrm hm (by norm_num)
          (by rw [hb]; norm_num) (by norm_num))
    · have hden (j : ℕ) : prefixSum j 1 j = (2 : ℝ) ^ j := by
        simp only [prefixSum, term, pow_one, ← Nat.cast_sum, Nat.sum_range_choose,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hden, hden, pow_succ, mul_comm]
  by_cases hsmall : r ≤ 2 ∨ (3 ≤ l ∧ r ≤ 4)
  · apply strict_of_growth (growth_of_one_add_pow hrm hm ?_) (denominator_ge l r)
    by_cases hr2 : r ≤ 2
    · have h2 : 2 ≤ l := by omega
      interval_cases r <;>
        apply small_power (k := 2) _ _ _ h2 <;> norm_num [ratio, lowerRatio]
    · have hl3 : 3 ≤ l := by omega
      have hr3 : 3 ≤ r := by omega
      have hr4 : r ≤ 4 := by omega
      interval_cases r <;>
        apply small_power (k := 3) _ _ _ hl3 <;> norm_num [ratio, lowerRatio]
  by_cases hl2 : l = 2
  · subst l
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    have hq : (5 : ℝ) / 4 ≤ ratio r r 0 := by
      rw [diagonal_ratio, le_div_iff₀ (by positivity)]
      linarith
    have hb : 1 < ratio r r 2 := by
      rw [diagonal_ratio, lt_div_iff₀ (by positivity)]
      linarith
    have hb2 : ratio r r 2 < 2 := by
      rw [diagonal_ratio, div_lt_iff₀ (by positivity)]
      linarith
    have hN := shifted_growth (l := 2) (s := 2) (by omega) hr hrm hm (by norm_num) hb
      (by norm_num; linarith)
    refine strict_of_growth hN ?_
    have hden : 2 * ratio r r 2 * prefixSum r 2 r = prefixSum (r + 1) 2 (r + 1) := by
      rw [prefix_square, prefix_square, diagonal_ratio]
      have h : ((r : ℝ) + 1) * ((r + 1).centralBinom : ℝ) =
          2 * (2 * (r : ℝ) + 1) * (r.centralBinom : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ r
      field_simp
      linarith
    rw [← hden]
    apply mul_le_mul_of_nonneg_right _ (prefix_pos _ _ _).le
    nlinarith [mul_nonneg (show 0 ≤ ratio r r 2 by linarith) (sub_nonneg.mpr hb2.le)]
  have hl3 : 3 ≤ l := by omega
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
  have hq : (3 : ℝ) / 2 ≤ ratio r r 0 := by
    rw [diagonal_ratio, le_div_iff₀ (by positivity)]
    linarith
  have hb : 1 < ratio r r 1 := by
    rw [diagonal_ratio, lt_div_iff₀ (by positivity)]
    linarith
  have hbg : ratio r r 1 ≤ lowerRatio r := by
    rw [diagonal_ratio, lowerRatio, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hshift : (1 + 3) / 2 ≤ (1 : ℝ) * ratio r r 0 ^ (l - 1) := by
    rw [one_mul]
    calc
      _ ≤ ((3 : ℝ) / 2) ^ 2 := by norm_num
      _ ≤ ratio r r 0 ^ 2 := pow_le_pow_left₀ (by norm_num) hq _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hN := shifted_growth hl hr hrm hm (s := 1) le_rfl hb hshift
  apply strict_of_growth (hN.trans_le _) (denominator_ge l r)
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hbg _) (prefix_pos _ _ _).le

end

end OMA.GlasbyPasemanRightBoundary

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro l m hl hm
  let r := (m + 3) / 3
  change (∑ i ∈ Finset.range (r + 2), m.choose i ^ l) *
      (∑ i ∈ Finset.range (r + 1), r.choose i ^ l) <
    (∑ i ∈ Finset.range (r + 1), m.choose i ^ l) *
      (∑ i ∈ Finset.range (r + 2), (r + 1).choose i ^ l)
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrm : r ≤ m := by dsimp [r]; omega
  have hmr : m + 1 ≤ 3 * r := by dsimp [r]; omega
  have h := OMA.GlasbyPasemanRightBoundary.right_descent hl hr hrm hmr
  unfold OMA.GlasbyPasemanRightBoundary.prefixSum OMA.GlasbyPasemanRightBoundary.term at h
  exact_mod_cast h
