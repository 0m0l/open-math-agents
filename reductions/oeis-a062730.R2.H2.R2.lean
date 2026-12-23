import OMAReductions.R_oeis_a062730_R2

/-!
# Gap-budget bound, right-gap cone exclusion, and elimination of a = 1, 2 for unequal-gap APs

For an unequal-gap three-term arithmetic progression 2 * C(r, j) = C(r, i) + C(r, k)
on the increasing half (i < j < k, 2 * k <= r), write a = j - i, b = k - j, and w = r - 2 * j >= 2 * b.

1. By inductive Bernoulli bounds on the adjacent binomial ratios in Q:
     C(r, j - a) / C(r, j) >= 1 - a * (w + a) / (r - j + 1)
     C(r, j + b) / C(r, j) >  1 + b * (w - b) / (j + b)    (for b >= 2).
   Combining these forces the sharp linear gap-budget bound whenever a < b:
     (b - a) * (r - 2 * j) < a^2 + b^2.
2. Since r - 2 * j >= 2 * b, this immediately forces b^2 < 2 * a * b + a^2,
   unconditionally eliminating the entire infinite cone b > (1 + sqrt(2)) * a
   (including all pairs (1, b) with b >= 3).
3. For a = 2 and b > 2, b^2 < 4 * b + 4 leaves only b in {3, 4}, and the gap-budget
   bound restricts w = r - 2 * j to [6, 12] for (2, 3) and {8, 9} for (2, 4).
   Each of the nine resulting univariate integer polynomials in j has a unique positive
   real root strictly between consecutive integers, eliminating all (2, b) with b > 2.
4. We also include the multiplicative right-gap bound (r + 1 - k)^b < 2 * k^b.

This reduces OMA.R_oeis_a062730_R2.H2 to:
- H1: 3 <= a < b with b^2 < 2*a*b + a^2, (b - a)*(r - 2*j) < a^2 + b^2, and the product bound.
- H2: b < a with 3 <= a, the linear bound, and the product bound.
-/

namespace OMA.R_oeis_a062730_R2_H2_R2

open OMA.S_oeis_a062730

private lemma choose_step_int (r i : ℕ) (hi : i + 1 ≤ r) :
    (r.choose (i + 1) : ℤ) * ((i : ℤ) + 1) = (r.choose i : ℤ) * ((r : ℤ) - i) := by
  have h := Nat.choose_succ_right_eq r i
  zify [show i ≤ r by omega] at h ⊢
  linear_combination h

private lemma choose_growth (r j k d : ℕ) (h : j + d ≤ k) :
    r.choose j * (r + 1 - k) ^ d ≤ r.choose (j + d) * k ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      r.choose j * (r + 1 - k) ^ (d + 1) =
          (r.choose j * (r + 1 - k) ^ d) * (r + 1 - k) := by rw [pow_succ, mul_assoc]
      _ ≤ (r.choose (j + d) * k ^ d) * (r + 1 - k) :=
          Nat.mul_le_mul_right _ (ih (by omega))
      _ = (r.choose (j + d) * (r + 1 - k)) * k ^ d := by ring
      _ ≤ (r.choose (j + d) * (r - (j + d))) * k ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (r.choose (j + d + 1) * (j + d + 1)) * k ^ d := by rw [Nat.choose_succ_right_eq]
      _ ≤ (r.choose (j + d + 1) * k) * k ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = r.choose (j + (d + 1)) * k ^ (d + 1) := by
        rw [show j + (d + 1) = j + d + 1 by omega, pow_succ]
        ring

private lemma right_product_bound (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2 * k ≤ r)
    (hap : 2 * r.choose j = r.choose i + r.choose k) :
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) := by
  have h := choose_growth r j k (k - j) (by omega)
  rw [show j + (k - j) = k by omega] at h
  have hi : 0 < r.choose i := Nat.choose_pos (by omega)
  have hck : r.choose k < 2 * r.choose j := by omega
  have ht := h.trans_lt (Nat.mul_lt_mul_of_pos_right hck (pow_pos (by omega : 0 < k) _))
  rw [Nat.mul_comm 2 (r.choose j), Nat.mul_assoc] at ht
  by_contra! hn
  exact (not_lt_of_ge (Nat.mul_le_mul_left (r.choose j) hn)) ht

private lemma choose_left_ratio_ge (r j : ℕ) (hj : 2 * j ≤ r) :
    ∀ m : ℕ, m ≤ j →
      (1 : ℚ) - (m : ℚ) * ((r : ℚ) - 2 * j + m) / ((r : ℚ) - j + 1) ≤
        (r.choose (j - m) : ℚ) / (r.choose j : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hpos : (0 : ℚ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
    simp [ne_of_gt hpos]
  | succ m ih =>
    intro hm
    have hcj : (0 : ℚ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
    have hprev := ih (by omega)
    have hstep_nat := Nat.choose_succ_right_eq r (j - (m + 1))
    have hjm : j - (m + 1) + 1 = j - m := by omega
    rw [hjm] at hstep_nat
    have hstep : (r.choose (j - (m + 1)) : ℚ) * ((r : ℚ) - j + m + 1) =
        (r.choose (j - m) : ℚ) * ((j : ℚ) - m) := by
      have hq : (r.choose (j - m) : ℚ) * ((j - m : ℕ) : ℚ) =
          (r.choose (j - (m + 1)) : ℚ) * ((r - (j - (m + 1)) : ℕ) : ℚ) := by
        exact_mod_cast hstep_nat
      have h1 : ((j - m : ℕ) : ℚ) = (j : ℚ) - m := by
        rw [Nat.cast_sub (by omega)]
      have h2 : ((r - (j - (m + 1)) : ℕ) : ℚ) = (r : ℚ) - j + m + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [h1, h2] at hq
      linarith
    have hden1 : (0 : ℚ) < (r : ℚ) - j + 1 := by
      have : (j : ℚ) ≤ r := by exact_mod_cast (show j ≤ r by omega)
      linarith
    have hden2 : (0 : ℚ) < (r : ℚ) - j + m + 1 := by
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      linarith
    have hratio : (r.choose (j - (m + 1)) : ℚ) / (r.choose j : ℚ) =
        ((r.choose (j - m) : ℚ) / (r.choose j : ℚ)) * (((j : ℚ) - m) / ((r : ℚ) - j + m + 1)) := by
      field_simp [ne_of_gt hcj, ne_of_gt hden2]
      linarith
    rw [hratio]
    have hw : (0 : ℚ) ≤ (r : ℚ) - 2 * j := by
      have : (2 * j : ℚ) ≤ r := by exact_mod_cast hj
      linarith
    have hfac_nonneg : (0 : ℚ) ≤ ((j : ℚ) - m) / ((r : ℚ) - j + m + 1) := by
      apply div_nonneg _ (le_of_lt hden2)
      have : ((m : ℚ)) ≤ j := by exact_mod_cast (show m ≤ j by omega)
      linarith
    have hfac_ge : (1 : ℚ) - ((r : ℚ) - 2 * j + 2 * m + 1) / ((r : ℚ) - j + 1) ≤
        ((j : ℚ) - m) / ((r : ℚ) - j + m + 1) := by
      have heq : ((j : ℚ) - m) / ((r : ℚ) - j + m + 1) =
          1 - ((r : ℚ) - 2 * j + 2 * m + 1) / ((r : ℚ) - j + m + 1) := by
        field_simp [ne_of_gt hden2]; ring
      rw [heq]
      have hnum : (0 : ℚ) ≤ (r : ℚ) - 2 * j + 2 * m + 1 := by
        have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        linarith
      have hle : ((r : ℚ) - j + 1) ≤ ((r : ℚ) - j + m + 1) := by
        have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        linarith
      have hdiv := div_le_div_of_nonneg_left hnum hden1 hle
      linarith
    set A := (m : ℚ) * ((r : ℚ) - 2 * j + m) / ((r : ℚ) - j + 1)
    set B := ((r : ℚ) - 2 * j + 2 * m + 1) / ((r : ℚ) - j + 1)
    have hA_nonneg : 0 ≤ A := by
      apply div_nonneg _ (le_of_lt hden1)
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hB_nonneg : 0 ≤ B := by
      apply div_nonneg _ (le_of_lt hden1)
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      linarith
    have hsum : (1 : ℚ) - ((m + 1 : ℕ) : ℚ) * ((r : ℚ) - 2 * j + (m + 1 : ℕ)) / ((r : ℚ) - j + 1) =
        1 - A - B := by
      dsimp [A, B]; push_cast; field_simp [ne_of_gt hden1]; ring
    rw [hsum]
    by_cases h1A : 0 ≤ 1 - A
    · calc
        1 - A - B ≤ (1 - A) * (1 - B) := by nlinarith [mul_nonneg hA_nonneg hB_nonneg]
        _ ≤ (1 - A) * (((j : ℚ) - m) / ((r : ℚ) - j + m + 1)) :=
            mul_le_mul_of_nonneg_left hfac_ge h1A
        _ ≤ ((r.choose (j - m) : ℚ) / (r.choose j : ℚ)) * (((j : ℚ) - m) / ((r : ℚ) - j + m + 1)) :=
            mul_le_mul_of_nonneg_right hprev hfac_nonneg
    · have hprod_nonneg : 0 ≤ ((r.choose (j - m) : ℚ) / (r.choose j : ℚ)) *
          (((j : ℚ) - m) / ((r : ℚ) - j + m + 1)) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hcj)) hfac_nonneg
      linarith

private lemma choose_right_ratio_gt (r j b : ℕ) (hb : 2 ≤ b) (hbk : 2 * (j + b) ≤ r) :
    ∀ m : ℕ, m ≤ b →
      (1 : ℚ) + (m : ℚ) * ((r : ℚ) - 2 * j - m) / ((j : ℚ) + b) ≤
        (r.choose (j + m) : ℚ) / (r.choose j : ℚ) ∧
      (2 ≤ m → (1 : ℚ) + (m : ℚ) * ((r : ℚ) - 2 * j - m) / ((j : ℚ) + b) <
        (r.choose (j + m) : ℚ) / (r.choose j : ℚ)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hpos : (0 : ℚ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
    exact ⟨by simp [ne_of_gt hpos], by omega⟩
  | succ m ih =>
    intro hm
    have hcj : (0 : ℚ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
    obtain ⟨hprev, _⟩ := ih (by omega)
    have hstep_nat := Nat.choose_succ_right_eq r (j + m)
    have hstep : (r.choose (j + (m + 1)) : ℚ) * ((j : ℚ) + m + 1) =
        (r.choose (j + m) : ℚ) * ((r : ℚ) - j - m) := by
      have hq : (r.choose (j + m + 1) : ℚ) * ((j + m + 1 : ℕ) : ℚ) =
          (r.choose (j + m) : ℚ) * ((r - (j + m) : ℕ) : ℚ) := by
        exact_mod_cast hstep_nat
      have h1 : ((r - (j + m) : ℕ) : ℚ) = (r : ℚ) - j - m := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1] at hq
      have hidx : j + (m + 1) = j + m + 1 := by omega
      rw [hidx]; push_cast at hq ⊢; linarith
    have hden1 : (0 : ℚ) < (j : ℚ) + m + 1 := by
      have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      linarith
    have hdenb : (0 : ℚ) < (j : ℚ) + b := by
      have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      have : (2 : ℚ) ≤ b := by exact_mod_cast hb
      linarith
    have hratio : (r.choose (j + (m + 1)) : ℚ) / (r.choose j : ℚ) =
        ((r.choose (j + m) : ℚ) / (r.choose j : ℚ)) * (((r : ℚ) - j - m) / ((j : ℚ) + m + 1)) := by
      field_simp [ne_of_gt hcj, ne_of_gt hden1]
      linarith
    rw [hratio]
    have hnum_pos : (0 : ℚ) < (r : ℚ) - 2 * j - 2 * m - 1 := by
      have : (2 * (j + m + 1) : ℚ) ≤ r := by exact_mod_cast (show 2 * (j + m + 1) ≤ r by omega)
      linarith
    have hfac_ge : (1 : ℚ) + ((r : ℚ) - 2 * j - 2 * m - 1) / ((j : ℚ) + b) ≤
        ((r : ℚ) - j - m) / ((j : ℚ) + m + 1) := by
      have heq : ((r : ℚ) - j - m) / ((j : ℚ) + m + 1) =
          1 + ((r : ℚ) - 2 * j - 2 * m - 1) / ((j : ℚ) + m + 1) := by
        field_simp [ne_of_gt hden1]; ring
      rw [heq]
      have hle : ((j : ℚ) + m + 1) ≤ ((j : ℚ) + b) := by
        have : ((m + 1 : ℕ) : ℚ) ≤ b := by exact_mod_cast hm
        push_cast at this; linarith
      have hdiv := div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden1 hle
      linarith
    set A := (m : ℚ) * ((r : ℚ) - 2 * j - m) / ((j : ℚ) + b)
    set B := ((r : ℚ) - 2 * j - 2 * m - 1) / ((j : ℚ) + b)
    have hB_pos : 0 < B := div_pos hnum_pos hdenb
    have hA_nonneg : 0 ≤ A := by
      apply div_nonneg _ (le_of_lt hdenb)
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      have : (2 * (j + m) : ℚ) ≤ r := by exact_mod_cast (show 2 * (j + m) ≤ r by omega)
      nlinarith
    have hsum : (1 : ℚ) + ((m + 1 : ℕ) : ℚ) * ((r : ℚ) - 2 * j - (m + 1 : ℕ)) / ((j : ℚ) + b) =
        1 + A + B := by
      dsimp [A, B]; push_cast; field_simp [ne_of_gt hdenb]; ring
    rw [hsum]
    have hfac_pos : 0 < ((r : ℚ) - j - m) / ((j : ℚ) + m + 1) := by linarith
    have hmain : (1 + A) * (1 + B) ≤
        ((r.choose (j + m) : ℚ) / (r.choose j : ℚ)) * (((r : ℚ) - j - m) / ((j : ℚ) + m + 1)) := by
      calc
        (1 + A) * (1 + B) ≤ (1 + A) * (((r : ℚ) - j - m) / ((j : ℚ) + m + 1)) :=
          mul_le_mul_of_nonneg_left hfac_ge (by linarith)
        _ ≤ ((r.choose (j + m) : ℚ) / (r.choose j : ℚ)) * (((r : ℚ) - j - m) / ((j : ℚ) + m + 1)) :=
          mul_le_mul_of_nonneg_right hprev (le_of_lt hfac_pos)
    refine ⟨by nlinarith [mul_nonneg hA_nonneg (le_of_lt hB_pos)], ?_⟩
    intro hm2
    have hA_pos : 0 < A := by
      apply div_pos _ hdenb
      have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hrm : (2 * (j + m + 1) : ℚ) ≤ r := by exact_mod_cast (show 2 * (j + m + 1) ≤ r by omega)
      nlinarith
    nlinarith [mul_pos hA_pos hB_pos]

private lemma gap_budget_right (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2 * k ≤ r)
    (hlt : j - i < k - j) (hap : 2 * r.choose j = r.choose i + r.choose k) :
    ((k - j) - (j - i)) * (r - 2 * j) < (j - i) ^ 2 + (k - j) ^ 2 := by
  set a := j - i
  set b := k - j
  have ha : 1 ≤ a := by omega
  have hb : 2 ≤ b := by omega
  have h1 := choose_left_ratio_ge r j (by omega) a (by omega)
  have h2 := (choose_right_ratio_gt r j b hb (by omega) b le_rfl).2 hb
  have hji : j - a = i := by omega
  have hjb : j + b = k := by omega
  rw [hji] at h1
  rw [hjb] at h2
  have hcj : (0 : ℚ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have hsum_eq : (r.choose i : ℚ) / (r.choose j : ℚ) + (r.choose k : ℚ) / (r.choose j : ℚ) = 2 := by
    have hq : (2 : ℚ) * r.choose j = r.choose i + r.choose k := by exact_mod_cast hap
    field_simp [ne_of_gt hcj]
    linarith
  have hlt_frac : (b : ℚ) * ((r : ℚ) - 2 * j - b) / ((j : ℚ) + b) <
      (a : ℚ) * ((r : ℚ) - 2 * j + a) / ((r : ℚ) - j + 1) := by linarith
  have hden1 : (0 : ℚ) < (j : ℚ) + b := by positivity
  have hden2 : (0 : ℚ) < (r : ℚ) - j + 1 := by
    have : (j : ℚ) ≤ r := by exact_mod_cast (show j ≤ r by omega)
    linarith
  have hcross : (b : ℚ) * ((r : ℚ) - 2 * j - b) * ((r : ℚ) - j + 1) <
      (a : ℚ) * ((r : ℚ) - 2 * j + a) * ((j : ℚ) + b) := by
    rwa [div_lt_div_iff₀ hden1 hden2] at hlt_frac
  by_contra! hge
  set w : ℤ := (r : ℤ) - 2 * j
  have hw2b : (2 : ℤ) * b ≤ w := by dsimp [w]; omega
  have hge_int : ((b : ℤ) - a) * w ≥ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    have h1' : (((b - a) * (r - 2 * j) : ℕ) : ℤ) ≥ (((a ^ 2 + b ^ 2 : ℕ) : ℤ)) := by
      exact_mod_cast hge
    have hba : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := Nat.cast_sub (by omega)
    have hr2j : ((r - 2 * j : ℕ) : ℤ) = w := by dsimp [w]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at h1'
    rw [hba, hr2j] at h1'
    exact h1'
  have hcross_int : (b : ℤ) * (w - b) * ((j : ℤ) + w + 1) < (a : ℤ) * (w + a) * ((j : ℤ) + b) := by
    have hq : ((b : ℤ) * (w - b) * ((j : ℤ) + w + 1) : ℚ) < ((a : ℤ) * (w + a) * ((j : ℤ) + b) : ℚ) := by
      dsimp [w]; push_cast; linarith
    exact_mod_cast hq
  have hcoeff : (0 : ℤ) ≤ (b : ℤ) * (w - b) - (a : ℤ) * (w + a) := by nlinarith
  have hba_pos : (0 : ℤ) < (b : ℤ) - a := by omega
  have hconst : (0 : ℤ) < (b : ℤ) * ((w - b) * (w + 1) - (a : ℤ) * (w + a)) := by
    have ha_pos : (0 : ℤ) < a := by omega
    have hb_pos : (0 : ℤ) < b := by omega
    have hwb : (0 : ℤ) < w - b := by omega
    have hw_pos : (0 : ℤ) < w := by omega
    have hstep1 : 2 * (a : ℤ) ^ 2 ≤ ((b : ℤ) - a) * (w - a - b) := by
      have : ((b : ℤ) - a) * (w - a - b) = ((b : ℤ) - a) * w - ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) := by ring
      linarith
    have hstep2 : (b : ℤ) - a < w := by omega
    have h1' : 2 * (a : ℤ) ^ 2 * ((b : ℤ) - a) < 2 * (a : ℤ) ^ 2 * w :=
      mul_lt_mul_of_pos_left hstep2 (by positivity)
    have h2' : 2 * (a : ℤ) ^ 2 * w ≤ ((b : ℤ) - a) * (w * (w - a - b)) := by
      have h := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hw_pos)
      linarith
    have hstep3 : ((b : ℤ) - a) * (a : ℤ) ^ 2 < ((b : ℤ) - a) * (w * (w - a - b)) := by
      have ha2 : (0 : ℤ) < ((b : ℤ) - a) * (a : ℤ) ^ 2 := by positivity
      linarith
    have hstep4 : (a : ℤ) ^ 2 < w * (w - a - b) := lt_of_mul_lt_mul_left hstep3 (le_of_lt hba_pos)
    have h1_eq : (w - b) * (w + 1) - (a : ℤ) * (w + a) = w * (w - a - b) - (a : ℤ) ^ 2 + (w - b) := by ring
    have hstep5 : (0 : ℤ) < (w - b) * (w + 1) - (a : ℤ) * (w + a) := by linarith
    exact mul_pos hb_pos hstep5
  have hident : (b : ℤ) * (w - b) * ((j : ℤ) + w + 1) - (a : ℤ) * (w + a) * ((j : ℤ) + b) =
      ((b : ℤ) * (w - b) - (a : ℤ) * (w + a)) * (j : ℤ) +
      (b : ℤ) * ((w - b) * (w + 1) - (a : ℤ) * (w + a)) := by ring
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  nlinarith

private lemma cone_bound_right (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2 * k ≤ r)
    (hlt : j - i < k - j) (hap : 2 * r.choose j = r.choose i + r.choose k) :
    (k - j) ^ 2 < 2 * (j - i) * (k - j) + (j - i) ^ 2 := by
  have hbud := gap_budget_right r i j k hij hjk hk hlt hap
  have hw : 2 * (k - j) ≤ r - 2 * j := by omega
  have hmul : ((k - j) - (j - i)) * (2 * (k - j)) ≤ ((k - j) - (j - i)) * (r - 2 * j) :=
    Nat.mul_le_mul_left _ hw
  zify [show j - i ≤ k - j by omega] at hbud hmul
  nlinarith

private lemma quartic_ne_zero (c4 c3 c2 c1 c0 L x : ℤ)
    (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0)
    (hL : 0 < L) (hx : 1 ≤ x)
    (hlo : 0 < -c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0)
    (hhi : -c4 * (L + 1) ^ 4 + c3 * (L + 1) ^ 3 + c2 * (L + 1) ^ 2 + c1 * (L + 1) + c0 < 0) :
    -c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 ≠ 0 := by
  by_cases hle : x ≤ L
  · intro heq
    have hdiff : (-c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) * L ^ 4 -
        (-c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0) * x ^ 4 =
        c3 * x ^ 3 * L ^ 3 * (L - x) + c2 * x ^ 2 * L ^ 2 * (L - x) * (L + x) +
        c1 * x * L * (L - x) * (L ^ 2 + L * x + x ^ 2) +
        c0 * (L - x) * (L + x) * (L ^ 2 + x ^ 2) := by ring
    have hnonneg : 0 ≤ c3 * x ^ 3 * L ^ 3 * (L - x) + c2 * x ^ 2 * L ^ 2 * (L - x) * (L + x) +
        c1 * x * L * (L - x) * (L ^ 2 + L * x + x ^ 2) +
        c0 * (L - x) * (L + x) * (L ^ 2 + x ^ 2) := by positivity
    have hx4 : 0 < x ^ 4 := by positivity
    have hprod : 0 < (-c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0) * x ^ 4 := mul_pos hlo hx4
    rw [heq, zero_mul, zero_sub] at hdiff
    linarith
  · intro heq
    have hge : L + 1 ≤ x := by omega
    set M := L + 1
    have hM : 0 < M := by omega
    have hdiff : (-c4 * M ^ 4 + c3 * M ^ 3 + c2 * M ^ 2 + c1 * M + c0) * x ^ 4 -
        (-c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) * M ^ 4 =
        c3 * M ^ 3 * x ^ 3 * (x - M) + c2 * M ^ 2 * x ^ 2 * (x - M) * (x + M) +
        c1 * M * x * (x - M) * (x ^ 2 + x * M + M ^ 2) +
        c0 * (x - M) * (x + M) * (x ^ 2 + M ^ 2) := by ring
    have hnonneg : 0 ≤ c3 * M ^ 3 * x ^ 3 * (x - M) + c2 * M ^ 2 * x ^ 2 * (x - M) * (x + M) +
        c1 * M * x * (x - M) * (x ^ 2 + x * M + M ^ 2) +
        c0 * (x - M) * (x + M) * (x ^ 2 + M ^ 2) := by positivity
    have hx4 : 0 < x ^ 4 := by positivity
    have hprod : (-c4 * M ^ 4 + c3 * M ^ 3 + c2 * M ^ 2 + c1 * M + c0) * x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos hhi hx4
    rw [heq, zero_mul, sub_zero] at hdiff
    linarith

private lemma quintic_ne_zero (c5 c4 c3 c2 c1 c0 L x : ℤ)
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0)
    (hL : 0 < L) (hx : 1 ≤ x)
    (hlo : 0 < -c5 * L ^ 5 + c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0)
    (hhi : -c5 * (L + 1) ^ 5 + c4 * (L + 1) ^ 4 + c3 * (L + 1) ^ 3 + c2 * (L + 1) ^ 2 + c1 * (L + 1) + c0 < 0) :
    -c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 ≠ 0 := by
  by_cases hle : x ≤ L
  · intro heq
    have hdiff : (-c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) * L ^ 5 -
        (-c5 * L ^ 5 + c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0) * x ^ 5 =
        c4 * x ^ 4 * L ^ 4 * (L - x) + c3 * x ^ 3 * L ^ 3 * (L - x) * (L + x) +
        c2 * x ^ 2 * L ^ 2 * (L - x) * (L ^ 2 + L * x + x ^ 2) +
        c1 * x * L * (L - x) * (L + x) * (L ^ 2 + x ^ 2) +
        c0 * (L - x) * (L ^ 4 + L ^ 3 * x + L ^ 2 * x ^ 2 + L * x ^ 3 + x ^ 4) := by ring
    have hnonneg : 0 ≤ c4 * x ^ 4 * L ^ 4 * (L - x) + c3 * x ^ 3 * L ^ 3 * (L - x) * (L + x) +
        c2 * x ^ 2 * L ^ 2 * (L - x) * (L ^ 2 + L * x + x ^ 2) +
        c1 * x * L * (L - x) * (L + x) * (L ^ 2 + x ^ 2) +
        c0 * (L - x) * (L ^ 4 + L ^ 3 * x + L ^ 2 * x ^ 2 + L * x ^ 3 + x ^ 4) := by positivity
    have hx5 : 0 < x ^ 5 := by positivity
    have hprod : 0 < (-c5 * L ^ 5 + c4 * L ^ 4 + c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0) * x ^ 5 := mul_pos hlo hx5
    rw [heq, zero_mul, zero_sub] at hdiff
    linarith
  · intro heq
    have hge : L + 1 ≤ x := by omega
    set M := L + 1
    have hM : 0 < M := by omega
    have hdiff : (-c5 * M ^ 5 + c4 * M ^ 4 + c3 * M ^ 3 + c2 * M ^ 2 + c1 * M + c0) * x ^ 5 -
        (-c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) * M ^ 5 =
        c4 * M ^ 4 * x ^ 4 * (x - M) + c3 * M ^ 3 * x ^ 3 * (x - M) * (x + M) +
        c2 * M ^ 2 * x ^ 2 * (x - M) * (x ^ 2 + x * M + M ^ 2) +
        c1 * M * x * (x - M) * (x + M) * (x ^ 2 + M ^ 2) +
        c0 * (x - M) * (x ^ 4 + x ^ 3 * M + x ^ 2 * M ^ 2 + x * M ^ 3 + M ^ 4) := by ring
    have hnonneg : 0 ≤ c4 * M ^ 4 * x ^ 4 * (x - M) + c3 * M ^ 3 * x ^ 3 * (x - M) * (x + M) +
        c2 * M ^ 2 * x ^ 2 * (x - M) * (x ^ 2 + x * M + M ^ 2) +
        c1 * M * x * (x - M) * (x + M) * (x ^ 2 + M ^ 2) +
        c0 * (x - M) * (x ^ 4 + x ^ 3 * M + x ^ 2 * M ^ 2 + x * M ^ 3 + M ^ 4) := by positivity
    have hx5 : 0 < x ^ 5 := by positivity
    have hprod : (-c5 * M ^ 5 + c4 * M ^ 4 + c3 * M ^ 3 + c2 * M ^ 2 + c1 * M + c0) * x ^ 5 < 0 :=
      mul_neg_of_neg_of_pos hhi hx5
    rw [heq, zero_mul, sub_zero] at hdiff
    linarith

private lemma no_gap_2_3 (r i j k : ℕ) (hij : j - i = 2) (hjk : k - j = 3)
    (hi : i < j) (hk : 2 * k ≤ r) (hap : 2 * r.choose j = r.choose i + r.choose k) : False := by
  have hbud := gap_budget_right r i j k hi (by omega) hk (by omega) hap
  have hw_lo : 6 ≤ r - 2 * j := by omega
  rw [hij, hjk] at hbud
  have hw_hi : r - 2 * j ≤ 12 := by omega
  have hcj_pos : (0 : ℤ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e_l1 := choose_step_int r (j - 2) (by omega)
  have e_l2 := choose_step_int r (j - 1) (by omega)
  have e_r1 := choose_step_int r j (by omega)
  have e_r2 := choose_step_int r (j + 1) (by omega)
  have e_r3 := choose_step_int r (j + 2) (by omega)
  have hi_eq : j - 2 = i := by omega
  have hjm1 : j - 2 + 1 = j - 1 := by omega
  have hjm2 : j - 1 + 1 = j := by omega
  rw [hjm1] at e_l1
  rw [hjm2] at e_l2
  rw [show j + 2 + 1 = k by omega] at e_r3
  have hsub1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Nat.cast_sub (by omega)
  have hsub2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hsub1] at e_l2
  rw [hsub2, hi_eq] at e_l1
  push_cast at e_r1 e_r2 e_r3
  set x : ℤ := (j : ℤ)
  set y : ℤ := (r : ℤ) - j
  have hL : (r.choose i : ℤ) * ((y + 1) * (y + 2)) = (r.choose j : ℤ) * (x * (x - 1)) := by
    have : (r : ℤ) - (x - 2) = y + 2 := by dsimp [x, y]; ring
    have : (r : ℤ) - (x - 1) = y + 1 := by dsimp [x, y]; ring
    linear_combination -(y + 1) * e_l1 - (x - 1) * e_l2
  have hR : (r.choose k : ℤ) * ((x + 1) * (x + 2) * (x + 3)) =
      (r.choose j : ℤ) * (y * (y - 1) * (y - 2)) := by
    have : (r : ℤ) - (x + 1) = y - 1 := by dsimp [x, y]; ring
    have : (r : ℤ) - (x + 2) = y - 2 := by dsimp [x, y]; ring
    linear_combination (x + 1) * (x + 2) * e_r3 + (x + 1) * (y - 2) * e_r2 + (y - 1) * (y - 2) * e_r1
  have hap_z : (2 : ℤ) * r.choose j = r.choose i + r.choose k := by exact_mod_cast hap
  have hpoly_mul : (r.choose j : ℤ) *
      (x * (x - 1) * ((x + 1) * (x + 2) * (x + 3)) +
       ((y + 1) * (y + 2)) * (y * (y - 1) * (y - 2)) -
       2 * ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3))) = 0 := by
    linear_combination -((x + 1) * (x + 2) * (x + 3)) * hL - ((y + 1) * (y + 2)) * hR -
      ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3)) * hap_z
  have hpoly : x * (x - 1) * ((x + 1) * (x + 2) * (x + 3)) +
      ((y + 1) * (y + 2)) * (y * (y - 1) * (y - 2)) -
      2 * ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3)) = 0 := by
    rcases mul_eq_zero.mp hpoly_mul with h | h
    · omega
    · exact h
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  set w : ℕ := r - 2 * j
  have hyw : y = x + (w : ℤ) := by
    dsimp [x, y, w]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hyw] at hpoly
  interval_cases w
  · exact quartic_ne_zero 7 46 1051 4526 6048 17 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 6 120 2070 9480 14256 32 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 5 210 3485 17310 29160 55 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 4 316 5356 28916 54120 94 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 3 438 7743 45318 93456 162 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 2 576 10706 67656 152568 305 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quartic_ne_zero 1 730 14305 97190 238056 749 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)

private lemma no_gap_2_4 (r i j k : ℕ) (hij : j - i = 2) (hjk : k - j = 4)
    (hi : i < j) (hk : 2 * k ≤ r) (hap : 2 * r.choose j = r.choose i + r.choose k) : False := by
  have hbud := gap_budget_right r i j k hi (by omega) hk (by omega) hap
  have hw_lo : 8 ≤ r - 2 * j := by omega
  rw [hij, hjk] at hbud
  have hw_hi : r - 2 * j ≤ 9 := by omega
  have hcj_pos : (0 : ℤ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e_l1 := choose_step_int r (j - 2) (by omega)
  have e_l2 := choose_step_int r (j - 1) (by omega)
  have e_r1 := choose_step_int r j (by omega)
  have e_r2 := choose_step_int r (j + 1) (by omega)
  have e_r3 := choose_step_int r (j + 2) (by omega)
  have e_r4 := choose_step_int r (j + 3) (by omega)
  have hi_eq : j - 2 = i := by omega
  have hjm1 : j - 2 + 1 = j - 1 := by omega
  have hjm2 : j - 1 + 1 = j := by omega
  rw [hjm1] at e_l1
  rw [hjm2] at e_l2
  rw [show j + 3 + 1 = k by omega] at e_r4
  have hsub1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Nat.cast_sub (by omega)
  have hsub2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hsub1] at e_l2
  rw [hsub2, hi_eq] at e_l1
  push_cast at e_r1 e_r2 e_r3 e_r4
  set x : ℤ := (j : ℤ)
  set y : ℤ := (r : ℤ) - j
  have hL : (r.choose i : ℤ) * ((y + 1) * (y + 2)) = (r.choose j : ℤ) * (x * (x - 1)) := by
    have : (r : ℤ) - (x - 2) = y + 2 := by dsimp [x, y]; ring
    have : (r : ℤ) - (x - 1) = y + 1 := by dsimp [x, y]; ring
    linear_combination -(y + 1) * e_l1 - (x - 1) * e_l2
  have hR : (r.choose k : ℤ) * ((x + 1) * (x + 2) * (x + 3) * (x + 4)) =
      (r.choose j : ℤ) * (y * (y - 1) * (y - 2) * (y - 3)) := by
    have : (r : ℤ) - (x + 1) = y - 1 := by dsimp [x, y]; ring
    have : (r : ℤ) - (x + 2) = y - 2 := by dsimp [x, y]; ring
    have : (r : ℤ) - (x + 3) = y - 3 := by dsimp [x, y]; ring
    linear_combination
      (x + 1) * (x + 2) * (x + 3) * e_r4 +
      (x + 1) * (x + 2) * (y - 3) * e_r3 +
      (x + 1) * (y - 2) * (y - 3) * e_r2 +
      (y - 1) * (y - 2) * (y - 3) * e_r1
  have hap_z : (2 : ℤ) * r.choose j = r.choose i + r.choose k := by exact_mod_cast hap
  have hpoly_mul : (r.choose j : ℤ) *
      (x * (x - 1) * ((x + 1) * (x + 2) * (x + 3) * (x + 4)) +
       ((y + 1) * (y + 2)) * (y * (y - 1) * (y - 2) * (y - 3)) -
       2 * ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3) * (x + 4))) = 0 := by
    linear_combination
      -((x + 1) * (x + 2) * (x + 3) * (x + 4)) * hL - ((y + 1) * (y + 2)) * hR -
      ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3) * (x + 4)) * hap_z
  have hpoly : x * (x - 1) * ((x + 1) * (x + 2) * (x + 3) * (x + 4)) +
      ((y + 1) * (y + 2)) * (y * (y - 1) * (y - 2) * (y - 3)) -
      2 * ((y + 1) * (y + 2)) * ((x + 1) * (x + 2) * (x + 3) * (x + 4)) = 0 := by
    rcases mul_eq_zero.mp hpoly_mul with h | h
    · omega
    · exact h
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  set w : ℕ := r - 2 * j
  have hyw : y = x + (w : ℤ) := by
    dsimp [x, y, w]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hyw] at hpoly
  interval_cases w
  · exact quintic_ne_zero 4 230 4960 36250 117924 146880 75 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)
  · exact quintic_ne_zero 2 390 8230 64650 232972 327360 214 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (by norm_num) (by norm_num) (by linear_combination hpoly)

/-- Shorter left gap with 3 <= a < b, cone bound b^2 < 2*a*b + a^2, gap-budget bound, and product filter. -/
def H1 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    3 ≤ j - i → j - i < k - j →
    (k - j) ^ 2 < 2 * (j - i) * (k - j) + (j - i) ^ 2 →
    ((k - j) - (j - i)) * (r - 2 * j) < (j - i) ^ 2 + (k - j) ^ 2 →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

/-- Shorter right gap with b < a, 3 <= a, linear right-gap bound, and product filter. -/
def H2 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    k - j < j - i → 3 ≤ j - i →
    (k - j) * (r - j - k) < k →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2.H2 := by
  intro h1 h2 r i j k hr hij hjk hk hne hwide hlin hap
  have hprod := right_product_bound r i j k hij hjk hk hap
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbud := gap_budget_right r i j k hij hjk hk hlt hap
    have hcone := cone_bound_right r i j k hij hjk hk hlt hap
    rcases le_or_gt 3 (j - i) with ha3 | ha3
    · exact h1 r i j k hr hij hjk hk ha3 hlt hcone hbud hprod hap
    · have ha_cases : j - i = 1 ∨ j - i = 2 := by omega
      rcases ha_cases with ha1 | ha2
      · exfalso
        have hb3 : 3 ≤ k - j := by omega
        rw [ha1] at hcone
        nlinarith
      · exfalso
        rw [ha2] at hcone
        have hb_lt5 : k - j < 5 := by
          by_contra! h5
          nlinarith
        have hb_cases : k - j = 3 ∨ k - j = 4 := by omega
        rcases hb_cases with hb3 | hb4
        · exact no_gap_2_3 r i j k ha2 hb3 hij hk hap
        · exact no_gap_2_4 r i j k ha2 hb4 hij hk hap
  · exact h2 r i j k hr hij hjk hk hgt (by omega) hlin hprod hap

end OMA.R_oeis_a062730_R2_H2_R2
