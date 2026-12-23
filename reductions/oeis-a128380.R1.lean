import OMAStatements.S_oeis_a128380

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open PowerSeries

private lemma coeff_mul_one_sub_pow_gt (F : PowerSeries ℤ) {k m : ℕ} (hkm : k < m) (r : ℕ) :
    coeff k (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r) = coeff k F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

private lemma coeff_prod_Icc_extend {k M1 M2 : ℕ} (hk1 : k < M1) (h12 : M1 ≤ M2) :
    coeff k (∏ i ∈ Finset.Icc 1 M1, ((1 : PowerSeries ℤ) - X ^ i) ^ 24) =
      coeff k (∏ i ∈ Finset.Icc 1 M2, ((1 : PowerSeries ℤ) - X ^ i) ^ 24) := by
  obtain ⟨d, rfl⟩ : ∃ d, M2 = M1 + d := ⟨M2 - M1, by omega⟩
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, show M1 + (d + 1) = (M1 + d) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega),
      coeff_mul_one_sub_pow_gt _ (by omega) 24]

private lemma tau_eq_coeff_trunc {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    OMA.S_oeis_a128380.tau m =
      coeff (m - 1) (∏ i ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - X ^ i) ^ 24) := by
  rw [OMA.S_oeis_a128380.tau]
  nth_rw 1 [show m = (m - 1) + 1 by omega]
  rw [coeff_succ_X_mul]
  exact coeff_prod_Icc_extend (by omega) hmN

private def subShift (m : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· - ·) v (List.replicate m 0 ++ v)

private lemma subShift_length (m : ℕ) (v : List ℤ) :
    (subShift m v).length = v.length := by
  simp [subShift]

private lemma subShift_spec (m : ℕ) (v : List ℤ) (F : PowerSeries ℤ)
    (hlen : v.length = 5)
    (hv : ∀ i < 5, v[i]? = some (coeff i F)) :
    ∀ i < 5, (subShift m v)[i]? = some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m))) := by
  intro i hi
  have hvi : v[i]? = some (coeff i F) := hv i hi
  have hi_v : i < v.length := by omega
  have hget_v : v[i] = coeff i F := by
    rw [List.getElem?_eq_getElem hi_v] at hvi
    injection hvi
  rw [subShift, List.getElem?_eq_getElem (by simp [hi_v]), List.getElem_zipWith]
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hget_v]
  congr 1
  congr 1
  by_cases hmi : m ≤ i
  · rw [if_pos hmi, List.getElem_append_right (by simp [hmi])]
    simp only [List.length_replicate]
    have hvim := hv (i - m) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hvim
    injection hvim
  · rw [if_neg hmi, List.getElem_append_left (by simp; omega)]
    simp

private def powStep (m : ℕ) : ℕ → List ℤ → List ℤ
  | 0, v => v
  | r + 1, v => subShift m (powStep m r v)

private lemma powStep_length (m r : ℕ) (v : List ℤ) :
    (powStep m r v).length = v.length := by
  induction r with
  | zero => rfl
  | succ r ih => rw [powStep, subShift_length, ih]

private lemma powStep_spec (m r : ℕ) (v : List ℤ) (F : PowerSeries ℤ)
    (hlen : v.length = 5)
    (hv : ∀ i < 5, v[i]? = some (coeff i F)) :
    ∀ i < 5, (powStep m r v)[i]? =
      some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r)) := by
  induction r with
  | zero =>
    intro i hi
    simpa [powStep] using hv i hi
  | succ r ih =>
    intro i hi
    rw [powStep, pow_succ, ← mul_assoc]
    exact subShift_spec m (powStep m r v) (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r)
      (by rw [powStep_length, hlen]) ih i hi

private def eta24Vec : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0]
  | m + 1 => powStep (m + 1) 24 (eta24Vec m)

private lemma eta24Vec_length (M : ℕ) : (eta24Vec M).length = 5 := by
  induction M with
  | zero => rfl
  | succ m ih => rw [eta24Vec, powStep_length, ih]

private lemma eta24Vec_spec (M : ℕ) :
    ∀ i < 5, (eta24Vec M)[i]? =
      some (coeff i (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 24)) := by
  induction M with
  | zero =>
    intro i hi
    have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_empty, coeff_one]
    interval_cases i <;> rfl
  | succ m ih =>
    intro i hi
    rw [eta24Vec, Finset.prod_Icc_succ_top (by omega)]
    exact powStep_spec (m + 1) 24 (eta24Vec m) _ (eta24Vec_length m) ih i hi

private lemma powStep_twentyfour (m : ℕ) (v0 v1 v2 v3 v4 : List ℤ)
    (h1 : powStep m 6 v0 = v1) (h2 : powStep m 6 v1 = v2)
    (h3 : powStep m 6 v2 = v3) (h4 : powStep m 6 v3 = v4) :
    powStep m 24 v0 = v4 := by
  have hadd : ∀ a b (u : List ℤ), powStep m (a + b) u = powStep m b (powStep m a u) := by
    intro a b u
    induction b with
    | zero => rfl
    | succ b ih => rw [Nat.add_succ, powStep, powStep, ih]
  rw [show (24 : ℕ) = ((6 + 6) + 6) + 6 from rfl, hadd, hadd, hadd, h1, h2, h3, h4]

private lemma eta24Vec_five_eq : eta24Vec 5 = [1, -24, 252, -1472, 4830] := by
  have he1 : eta24Vec 1 = [1, -24, 276, -2024, 10626] :=
    powStep_twentyfour 1 [1, 0, 0, 0, 0]
      [1, -6, 15, -20, 15] [1, -12, 66, -220, 495]
      [1, -18, 153, -816, 3060] [1, -24, 276, -2024, 10626]
      (by decide) (by decide) (by decide) (by decide)
  have he2 : eta24Vec 2 = [1, -24, 252, -1448, 4278] := by
    rw [eta24Vec, he1]
    exact powStep_twentyfour 2 [1, -24, 276, -2024, 10626]
      [1, -24, 270, -1880, 8985] [1, -24, 264, -1736, 7380]
      [1, -24, 258, -1592, 5811] [1, -24, 252, -1448, 4278]
      (by decide) (by decide) (by decide) (by decide)
  have he3 : eta24Vec 3 = [1, -24, 252, -1472, 4854] := by
    rw [eta24Vec, he2]
    exact powStep_twentyfour 3 [1, -24, 252, -1448, 4278]
      [1, -24, 252, -1454, 4422] [1, -24, 252, -1460, 4566]
      [1, -24, 252, -1466, 4710] [1, -24, 252, -1472, 4854]
      (by decide) (by decide) (by decide) (by decide)
  have he4 : eta24Vec 4 = [1, -24, 252, -1472, 4830] := by
    rw [eta24Vec, he3]
    exact powStep_twentyfour 4 [1, -24, 252, -1472, 4854]
      [1, -24, 252, -1472, 4848] [1, -24, 252, -1472, 4842]
      [1, -24, 252, -1472, 4836] [1, -24, 252, -1472, 4830]
      (by decide) (by decide) (by decide) (by decide)
  rw [eta24Vec, he4]
  exact powStep_twentyfour 5 [1, -24, 252, -1472, 4830]
    [1, -24, 252, -1472, 4830] [1, -24, 252, -1472, 4830]
    [1, -24, 252, -1472, 4830] [1, -24, 252, -1472, 4830]
    (by decide) (by decide) (by decide) (by decide)

private lemma tau_small_values :
    OMA.S_oeis_a128380.tau 1 = 1 ∧
    OMA.S_oeis_a128380.tau 2 = -24 ∧
    OMA.S_oeis_a128380.tau 3 = 252 ∧
    OMA.S_oeis_a128380.tau 4 = -1472 ∧
    OMA.S_oeis_a128380.tau 5 = 4830 := by
  have hspec := eta24Vec_spec 5
  rw [eta24Vec_five_eq] at hspec
  have h0 := hspec 0 (by omega)
  have h1 := hspec 1 (by omega)
  have h2 := hspec 2 (by omega)
  have h3 := hspec 3 (by omega)
  have h4 := hspec 4 (by omega)
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tau_eq_coeff_trunc (by omega) (N := 5) (by omega)]; exact h0.symm
  · rw [tau_eq_coeff_trunc (by omega) (N := 5) (by omega)]; exact h1.symm
  · rw [tau_eq_coeff_trunc (by omega) (N := 5) (by omega)]; exact h2.symm
  · rw [tau_eq_coeff_trunc (by omega) (N := 5) (by omega)]; exact h3.symm
  · rw [tau_eq_coeff_trunc (by omega) (N := 5) (by omega)]; exact h4.symm

private lemma c_zero_left (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a128380.c 0 n = OMA.S_oeis_a128380.tau n := by
  simp [OMA.S_oeis_a128380.c, show 0 < n by omega]

private lemma c_one_right (k : ℕ) :
    OMA.S_oeis_a128380.c k 1 = 1 := by
  rw [OMA.S_oeis_a128380.c, Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range k,
      (Nat.choose k (j + 1) : ℤ) * (if j + 1 < 1 then OMA.S_oeis_a128380.tau (1 - (j + 1)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega), mul_zero]
  rw [hrest, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, if_pos (by omega),
    Nat.sub_zero, tau_small_values.1]

private lemma c_succ_succ (k n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a128380.c (k + 1) (n + 1) =
      OMA.S_oeis_a128380.c k (n + 1) + OMA.S_oeis_a128380.c k n := by
  rw [OMA.S_oeis_a128380.c, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 0 < n + 1 by omega, ↓reduceIte,
    Nat.sub_zero]
  have hsplit :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (j + 1) : ℤ) *
          (if j + 1 < n + 1 then OMA.S_oeis_a128380.tau (n + 1 - (j + 1)) else 0)) =
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℤ) * (if j < n then OMA.S_oeis_a128380.tau (n - j) else 0)) +
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k (j + 1) : ℤ) *
          (if j + 1 < n + 1 then OMA.S_oeis_a128380.tau (n + 1 - (j + 1)) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    congr 1
    have hcond : (j + 1 < n + 1) ↔ (j < n) := by omega
    simp only [hcond, Nat.add_sub_add_right]
  rw [hsplit]
  have htail :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k (j + 1) : ℤ) *
          (if j + 1 < n + 1 then OMA.S_oeis_a128380.tau (n + 1 - (j + 1)) else 0)) +
      OMA.S_oeis_a128380.tau (n + 1) =
      OMA.S_oeis_a128380.c k (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [OMA.S_oeis_a128380.c, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 0 < n + 1 by omega, ↓reduceIte,
      Nat.sub_zero]
  have hckn :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℤ) * (if j < n then OMA.S_oeis_a128380.tau (n - j) else 0)) =
      OMA.S_oeis_a128380.c k n := rfl
  linarith

private lemma c_eq_coeff_powerSeries (k : ℕ) {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    OMA.S_oeis_a128380.c k n =
      coeff n (((1 : PowerSeries ℤ) + X) ^ k *
        (X * ∏ i ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - X ^ i) ^ 24)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_mul, c_zero_left n hn1, tau_eq_coeff_trunc hn1 hnN]
    conv_rhs => rw [show n = (n - 1) + 1 by omega, coeff_succ_X_mul]
  | succ k ih =>
    set P : PowerSeries ℤ := X * ∏ i ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - X ^ i) ^ 24
    have hmul : ((1 : PowerSeries ℤ) + X) ^ (k + 1) * P =
        ((1 : PowerSeries ℤ) + X) ^ k * P + X * (((1 : PowerSeries ℤ) + X) ^ k * P) := by
      rw [pow_succ']
      ring
    rw [hmul, map_add]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [c_one_right, coeff_succ_X_mul]
      have hc0 : coeff 0 (((1 : PowerSeries ℤ) + X) ^ k * P) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul,
          show constantCoeff P = 0 by simp [P], mul_zero]
      rw [hc0, add_zero, ← ih (by omega) hnN, c_one_right]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [c_succ_succ k (m + 1) (by omega),
        show m + 2 = (m + 1) + 1 by omega, coeff_succ_X_mul,
        ← ih (by omega) hnN, ← ih (by omega) (by omega)]

private lemma c_two_right (k : ℕ) :
    OMA.S_oeis_a128380.c k 2 = (k : ℤ) - 24 := by
  induction k with
  | zero =>
    rw [c_zero_left 2 (by omega), tau_small_values.2.1]
    norm_num
  | succ k ih =>
    rw [c_succ_succ k 1 (by omega), ih, c_one_right]
    push_cast
    ring

private lemma two_mul_c_three_right (k : ℕ) :
    2 * OMA.S_oeis_a128380.c k 3 = (k : ℤ) ^ 2 - 49 * (k : ℤ) + 504 := by
  induction k with
  | zero =>
    rw [c_zero_left 3 (by omega), tau_small_values.2.2.1]
    norm_num
  | succ k ih =>
    rw [c_succ_succ k 2 (by omega), mul_add, ih, c_two_right]
    push_cast
    ring

private lemma six_mul_c_four_right (k : ℕ) :
    6 * OMA.S_oeis_a128380.c k 4 =
      (k : ℤ) ^ 3 - 75 * (k : ℤ) ^ 2 + 1586 * (k : ℤ) - 8832 := by
  induction k with
  | zero =>
    rw [c_zero_left 4 (by omega), tau_small_values.2.2.2.1]
    norm_num
  | succ k ih =>
    have h6 : 6 * OMA.S_oeis_a128380.c (k + 1) 4 =
        6 * OMA.S_oeis_a128380.c k 4 + 3 * (2 * OMA.S_oeis_a128380.c k 3) := by
      rw [c_succ_succ k 3 (by omega)]
      ring
    rw [h6, ih, two_mul_c_three_right]
    push_cast
    ring

private lemma twentyfour_mul_c_five_right (k : ℕ) :
    24 * OMA.S_oeis_a128380.c k 5 =
      (k : ℤ) ^ 4 - 102 * (k : ℤ) ^ 3 + 3323 * (k : ℤ) ^ 2 - 38550 * (k : ℤ) + 115920 := by
  induction k with
  | zero =>
    rw [c_zero_left 5 (by omega), tau_small_values.2.2.2.2]
    norm_num
  | succ k ih =>
    have h24 : 24 * OMA.S_oeis_a128380.c (k + 1) 5 =
        24 * OMA.S_oeis_a128380.c k 5 + 4 * (6 * OMA.S_oeis_a128380.c k 4) := by
      rw [c_succ_succ k 4 (by omega)]
      ring
    rw [h24, ih, six_mul_c_four_right]
    push_cast
    ring

private lemma c_three_ne_zero (k : ℕ) : OMA.S_oeis_a128380.c k 3 ≠ 0 := by
  intro hz
  have h2 := two_mul_c_three_right k
  rw [hz, mul_zero] at h2
  by_cases hk : k < 50
  · have hall : (List.range 50).all (fun m : ℕ =>
        decide ((m : ℤ) ^ 2 - 49 * (m : ℤ) + 504 ≠ 0)) = true := by decide
    have hmem : k ∈ List.range 50 := List.mem_range.mpr hk
    have hdec := List.all_eq_true.mp hall k hmem
    exact of_decide_eq_true hdec h2.symm
  · have hkz : (50 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith

private lemma c_four_ne_zero (k : ℕ) : OMA.S_oeis_a128380.c k 4 ≠ 0 := by
  intro hz
  have h6 := six_mul_c_four_right k
  rw [hz, mul_zero] at h6
  by_cases hk : k < 50
  · have hall : (List.range 50).all (fun m : ℕ =>
        decide ((m : ℤ) ^ 3 - 75 * (m : ℤ) ^ 2 + 1586 * (m : ℤ) - 8832 ≠ 0)) = true := by decide
    have hmem : k ∈ List.range 50 := List.mem_range.mpr hk
    have hdec := List.all_eq_true.mp hall k hmem
    exact of_decide_eq_true hdec h6.symm
  · have hkz : (50 : ℤ) ≤ (k : ℤ) := by omega
    have hq : (336 : ℤ) ≤ (k : ℤ) ^ 2 - 75 * (k : ℤ) + 1586 := by nlinarith
    nlinarith

private lemma c_five_ne_zero (k : ℕ) : OMA.S_oeis_a128380.c k 5 ≠ 0 := by
  intro hz
  have h24 := twentyfour_mul_c_five_right k
  rw [hz, mul_zero] at h24
  by_cases hk : k < 80
  · have hall : (List.range 80).all (fun m : ℕ =>
        decide ((m : ℤ) ^ 4 - 102 * (m : ℤ) ^ 3 + 3323 * (m : ℤ) ^ 2 -
          38550 * (m : ℤ) + 115920 ≠ 0)) = true := by decide
    have hmem : k ∈ List.range 80 := List.mem_range.mpr hk
    have hdec := List.all_eq_true.mp hall k hmem
    exact of_decide_eq_true hdec h24.symm
  · have hkz : (80 : ℤ) ≤ (k : ℤ) := by omega
    have hq1 : (1563 : ℤ) ≤ (k : ℤ) ^ 2 - 102 * (k : ℤ) + 3323 := by nlinarith
    have hq2 : (86000 : ℤ) ≤ (k : ℤ) * ((k : ℤ) ^ 2 - 102 * (k : ℤ) + 3323) - 38550 := by
      nlinarith
    nlinarith

private lemma main_from_hyps
    (h₁ : ∀ k n : ℕ, 1 ≤ k → k ≤ 23 → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0)
    (h₂ : ∀ k n : ℕ, 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0) :
    type_of% @OMA.S_oeis_a128380.main := by
  have _hps := @c_eq_coeff_powerSeries
  intro k hk1
  constructor
  · rintro ⟨n, hn1, hcn⟩
    by_contra hk24
    by_cases hn5 : n ≤ 5
    · interval_cases n
      · have := c_one_right k; omega
      · have := c_two_right k; omega
      · exact c_three_ne_zero k hcn
      · exact c_four_ne_zero k hcn
      · exact c_five_ne_zero k hcn
    · rcases lt_or_gt_of_ne hk24 with hlt | hgt
      · exact h₁ k n hk1 (by omega) (by omega) hcn
      · exact h₂ k n (by omega) (by omega) hcn
  · rintro rfl
    refine ⟨2, by omega, ?_⟩
    rw [c_two_right]
    norm_num

namespace OMA.R_oeis_a128380_R1

/-- Non-vanishing of the k-th binomial pair-sum sequence of Ramanujan's tau function for 1 ≤ k ≤ 23 and n ≥ 6. -/
def H1 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k ≤ 23 → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0

/-- Non-vanishing of the k-th binomial pair-sum sequence of Ramanujan's tau function in the super-critical regime k ≥ 25 and n ≥ 6. -/
def H2 : Prop :=
  ∀ k n : ℕ, 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128380.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : ∀ k : ℕ, 1 ≤ k →
      ((∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a128380.c k n = 0) ↔ k = 24)) :
    H1 ∧ H2 := by
  refine ⟨fun k n hk1 hk23 hn6 hz => ?_, fun k n hk25 hn6 hz => ?_⟩
  · have h24 : k = 24 := (hmain k hk1).mp ⟨n, by omega, hz⟩
    omega
  · have h24 : k = 24 := (hmain k (by omega)).mp ⟨n, by omega, hz⟩
    omega

end OMA.R_oeis_a128380_R1
