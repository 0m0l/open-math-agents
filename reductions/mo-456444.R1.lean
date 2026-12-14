import OMAStatements.S_mo_456444

/-!
A curious series for `L(2, (-3/·))` — R1 Reduction

Source: https://mathoverflow.net/questions/456444
Credit: @jarrettbranch

This reduction proves unconditionally the convergence and sharp rational bounds of the Dirichlet
`L`-constant `K = L(2, (-3/·))`, establishes uniform bounds on the harmonic difference
`H_{3k+2} - H_k`, proves absolute convergence (`Summable` and norm-summability) of both series in
Z.-W. Sun's conjecture, evaluates their initial rational terms, and reduces both `HasSum` claims
to `tsum` identities:
1. Convergence and rational enclosure of `K`:
   - `k_term_pos`, `summable_k_term`, and `k_bounds` proving `3 / 4 < K ∧ K < 1` (in fact
     `309 / 400 ≤ K ≤ 35 / 36` via telescoping partial-sum bounds and `Real.tsum_le_of_sum_range_le`).
2. Uniform harmonic-difference bounds:
   - `harmonic_add_sub` and `harmonic_diff_bounds` proving
     `0 < (harmonic (3 * k + 2) : ℝ) - harmonic k ∧ (harmonic (3 * k + 2) : ℝ) - harmonic k ≤ 2`
     for all `k : ℕ`.
3. Central binomial bounds and unconditional absolute convergence of both `e`-series:
   - `sixteen_pow_le_four_mul_choose`: `16^k ≤ 4 * k * (4 * k).choose (2 * k)` for `1 ≤ k`.
   - `abs_e_le_cube` and `abs_e_le_sq`: `|e k| ≤ 4 * (9 / 16)^k / k^3 ≤ 4 * (9 / 16)^k / k^2`
     for `1 ≤ k`.
   - `summable_series1`, `summable_abs_series1`, `summable_series2`, `summable_abs_series2`, plus
     exact initial rational terms `e 1 = -1 / 4`, `-19 / 4`, and `-43 / 8`.
4. Two-way `tsum` decomposition:
   - `H1`: `∑' k, (42 * (k + 1)^2 - 27 * (k + 1) + 4) * e (k + 1) = -6 * K`.
   - `H2`: `∑' k, e (k + 1) * ((42 * (k + 1)^2 - 27 * (k + 1) + 4) * (H_{3k+2} - H_k)
             - 10 * (k + 1) + 3) = -8 * π^3 / (27 * √3)`.
-/

namespace OMA.R_mo_456444_R1

open OMA.S_mo_456444

private lemma sum_inv_sq_succ_le (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    let a : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have ha1_pos : 0 < a + 1 := by positivity
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    rw [hcast]
    have htele : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
      have hle : 1 / (a + 1) ^ 2 ≤ 1 / (a * (a + 1)) :=
        one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) (by nlinarith)
      have hdiff : 1 / (a * (a + 1)) = 1 / a - 1 / (a + 1) := by
        field_simp [ha_pos.ne', ha1_pos.ne']
        ring
      rwa [hdiff] at hle
    have hih : (∑ j ∈ Finset.range (m + 1), 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / a := ih
    linarith

private lemma sum_inv_sq_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [sum_inv_sq_succ_le m]

private lemma k_term_pos (j : ℕ) :
    0 < 1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlt : 1 / (3 * (j : ℝ) + 2) ^ 2 < 1 / (3 * (j : ℝ) + 1) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

private lemma partial_sum_k_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)) ≤
      35 / 36 := by
  cases n with
  | zero => norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : 1 / (3 * ((0 : ℕ) : ℝ) + 1) ^ 2 - 1 / (3 * ((0 : ℕ) : ℝ) + 2) ^ 2 = 3 / 4 := by
      norm_num
    have hterm : ∀ i ∈ Finset.range m,
        1 / (3 * ((i + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 / (3 * ((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
          (1 / 9 : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by
      intro i _
      have hsub : 1 / (3 * ((i + 1 : ℕ) : ℝ) + 1) ^ 2 -
          1 / (3 * ((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
          1 / (3 * ((i + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ 1 / (3 * ((i + 1 : ℕ) : ℝ) + 2) ^ 2 := by positivity
        linarith
      have hdom : 1 / (3 * ((i + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / (3 * ((i : ℝ) + 1)) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith
      have h9 : 1 / (3 * ((i : ℝ) + 1)) ^ 2 = (1 / 9 : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by
        have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hi1]
        ring
      linarith
    have hsum_le : (∑ i ∈ Finset.range m,
        (1 / (3 * ((i + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 / (3 * ((i + 1 : ℕ) : ℝ) + 2) ^ 2)) ≤
        (1 / 9 : ℝ) * ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hinv2 := sum_inv_sq_le_two m
    linarith

private lemma summable_k_term :
    Summable (fun j : ℕ => 1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2) :=
  summable_of_sum_range_le (fun j => (k_term_pos j).le) partial_sum_k_le

private lemma k_bounds : 3 / 4 < K ∧ K < 1 := by
  unfold K
  have hle : (∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)) ≤
      35 / 36 :=
    Real.tsum_le_of_sum_range_le (fun j => (k_term_pos j).le) partial_sum_k_le
  have hge : (∑ j ∈ Finset.range 2,
      (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)) ≤
      ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2) :=
    summable_k_term.sum_le_tsum (Finset.range 2) (fun j _ => (k_term_pos j).le)
  have h2 : (∑ j ∈ Finset.range 2,
      (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)) = 309 / 400 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  constructor <;> linarith

private lemma harmonic_add_sub (k m : ℕ) :
    harmonic (k + m) - harmonic k =
      ∑ j ∈ Finset.range m, ((k + j + 1 : ℕ) : ℚ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, harmonic_succ, Finset.sum_range_succ, ← ih]
    ring

private lemma harmonic_diff_bounds (k : ℕ) :
    0 < (harmonic (3 * k + 2) : ℝ) - harmonic k ∧
      (harmonic (3 * k + 2) : ℝ) - harmonic k ≤ 2 := by
  have hidx : 3 * k + 2 = k + (2 * k + 2) := by omega
  have hq_pos : (0 : ℚ) < harmonic (3 * k + 2) - harmonic k := by
    rw [hidx, harmonic_add_sub, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Finset.sum_range_succ]
    have hsum_nn : (0 : ℚ) ≤ ∑ j ∈ Finset.range (2 * k + 1), ((k + j + 1 : ℕ) : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hlast_pos : (0 : ℚ) < ((k + (2 * k + 1) + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith
  have hq_le : harmonic (3 * k + 2) - harmonic k ≤ 2 := by
    rw [hidx, harmonic_add_sub]
    have hterm_le : ∀ j ∈ Finset.range (2 * k + 2),
        ((k + j + 1 : ℕ) : ℚ)⁻¹ ≤ ((k + 1 : ℕ) : ℚ)⁻¹ := by
      intro j _
      have h1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have h2 : ((k + 1 : ℕ) : ℚ) ≤ ((k + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega)
      exact inv_anti₀ h1 h2
    calc (∑ j ∈ Finset.range (2 * k + 2), ((k + j + 1 : ℕ) : ℚ)⁻¹)
        ≤ (Finset.range (2 * k + 2)).card • ((k + 1 : ℕ) : ℚ)⁻¹ :=
          Finset.sum_le_card_nsmul _ _ _ hterm_le
      _ = (2 : ℚ) := by
          rw [Finset.card_range, nsmul_eq_mul]
          have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp [hk1_ne]
  have hcast : (harmonic (3 * k + 2) : ℝ) - harmonic k =
      ((harmonic (3 * k + 2) - harmonic k : ℚ) : ℝ) := (Rat.cast_sub _ _).symm
  rw [hcast]
  exact ⟨by exact_mod_cast hq_pos, by exact_mod_cast hq_le⟩

private lemma sixteen_pow_le_four_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    16 ^ k ≤ 4 * k * (4 * k).choose (2 * k) := by
  have h4pow : 16 ^ k = 4 ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rw [h4pow]
  by_cases hk2 : 2 ≤ k
  · have hlt : 4 ^ (2 * k) < (2 * k) * (2 * (2 * k)).choose (2 * k) :=
      Nat.four_pow_lt_mul_centralBinom (2 * k) (by omega)
    have h4k : 2 * (2 * k) = 4 * k := by ring
    rw [h4k] at hlt
    have hmul : (2 * k) * (4 * k).choose (2 * k) ≤ (4 * k) * (4 * k).choose (2 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (le_of_lt hlt) hmul
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    decide

private lemma abs_e_le_cube {k : ℕ} (hk : 1 ≤ k) :
    |e k| ≤ 4 * (9 / 16 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  unfold e
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc2 : 1 ≤ (2 * k).choose k := Nat.choose_pos (by omega)
  have hc3 : 1 ≤ (3 * k).choose k := Nat.choose_pos (by omega)
  have hc23 : 1 ≤ (2 * k).choose k * (3 * k).choose k := Nat.mul_pos hc2 hc3
  have h16_nat : 16 ^ k ≤ 4 * k * ((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k)) :=
    calc 16 ^ k ≤ 4 * k * (4 * k).choose (2 * k) := sixteen_pow_le_four_mul_choose hk
      _ = 4 * k * (1 * (4 * k).choose (2 * k)) := by ring
      _ ≤ 4 * k * (((2 * k).choose k * (3 * k).choose k) * (4 * k).choose (2 * k)) :=
          Nat.mul_le_mul_left (4 * k) (Nat.mul_le_mul_right _ hc23)
  have h16 : (16 : ℝ) ^ k ≤ 4 * (k : ℝ) *
      (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ) := by
    exact_mod_cast h16_nat
  have hk_2k : (k : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hk3_nn : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have hprod_nn : (0 : ℝ) ≤
      (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ) := by positivity
  have hden_lb : (k : ℝ) ^ 3 * (16 : ℝ) ^ k / 4 ≤
      (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
        (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ) := by
    have hstep1 : (k : ℝ) ^ 3 * ((16 : ℝ) ^ k / 4) ≤
        (k : ℝ) ^ 3 * ((k : ℝ) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk3_nn
    have hstep2 : (k : ℝ) ^ 3 * ((k : ℝ) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) ≤
        (k : ℝ) ^ 3 * ((2 * (k : ℝ) - 1) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_2k hprod_nn) hk3_nn
    linarith
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
      (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) ^ 3 * (16 : ℝ) ^ k / 4 := by positivity
    linarith
  rw [abs_div, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_of_pos hden_pos]
  calc (9 : ℝ) ^ k / ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) *
          (((2 * k).choose k * (3 * k).choose k * (4 * k).choose (2 * k) : ℕ) : ℝ))
      ≤ (9 : ℝ) ^ k / ((k : ℝ) ^ 3 * (16 : ℝ) ^ k / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
    _ = 4 * ((9 : ℝ) ^ k / (16 : ℝ) ^ k) / (k : ℝ) ^ 3 := by
        field_simp [h16_pos.ne', hk3_pos.ne']
    _ = 4 * (9 / 16 : ℝ) ^ k / (k : ℝ) ^ 3 := by rw [div_pow]

private lemma abs_e_le_sq {k : ℕ} (hk : 1 ≤ k) :
    |e k| ≤ 4 * (9 / 16 : ℝ) ^ k / (k : ℝ) ^ 2 := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq_le_cube : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  calc |e k| ≤ 4 * (9 / 16 : ℝ) ^ k / (k : ℝ) ^ 3 := abs_e_le_cube hk
    _ ≤ 4 * (9 / 16 : ℝ) ^ k / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le_cube

private lemma summable_series1 :
    Summable (fun k : ℕ =>
      (42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) * e (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => 184 * (9 / 16 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 184
  refine hgeom.of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.succ_pos k
  have hm_pos : (0 : ℝ) < m ^ 3 := by positivity
  have hpoly_nn : 0 ≤ 42 * m ^ 2 - 27 * m + 4 := by
    have : 42 * m ^ 2 - 27 * m + 4 = 42 * (m - 1) ^ 2 + 57 * (m - 1) + 19 := by ring
    nlinarith
  have hpoly_le : 42 * m ^ 2 - 27 * m + 4 ≤ 46 * m ^ 3 := by
    have hm_sq : m ^ 2 ≤ m ^ 3 := by nlinarith
    nlinarith
  have hpoly_abs : |42 * m ^ 2 - 27 * m + 4| ≤ 46 * m ^ 3 := by
    rwa [abs_of_nonneg hpoly_nn]
  have he_le : |e (k + 1)| ≤ 4 * (9 / 16 : ℝ) ^ (k + 1) / m ^ 3 :=
    abs_e_le_cube (Nat.succ_pos k)
  calc |42 * m ^ 2 - 27 * m + 4| * |e (k + 1)|
      ≤ (46 * m ^ 3) * (4 * (9 / 16 : ℝ) ^ (k + 1) / m ^ 3) :=
        mul_le_mul hpoly_abs he_le (abs_nonneg _) (by positivity)
    _ = 184 * (9 / 16 : ℝ) ^ (k + 1) := by
        field_simp [hm_pos.ne']
        ring
    _ ≤ 184 * (9 / 16 : ℝ) ^ k := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) k]

private lemma summable_abs_series1 :
    Summable (fun k : ℕ =>
      |(42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) * e (k + 1)|) :=
  summable_series1.abs

private lemma summable_series2 :
    Summable (fun k : ℕ => e (k + 1) *
      ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
        ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3)) := by
  have hgeom : Summable (fun k : ℕ => 380 * (9 / 16 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 380
  refine hgeom.of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.succ_pos k
  have hm_pos : (0 : ℝ) < m ^ 3 := by positivity
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hm_cube : m ^ 2 ≤ m ^ 3 := by nlinarith
  have hpoly_nn : 0 ≤ 42 * m ^ 2 - 27 * m + 4 := by
    have : 42 * m ^ 2 - 27 * m + 4 = 42 * (m - 1) ^ 2 + 57 * (m - 1) + 19 := by ring
    nlinarith
  have hpoly_le : 42 * m ^ 2 - 27 * m + 4 ≤ 46 * m ^ 2 := by nlinarith
  have hh_bds := harmonic_diff_bounds k
  have hfac_abs : |(42 * m ^ 2 - 27 * m + 4) *
      ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * m + 3| ≤ 95 * m ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hh_bds.1, hh_bds.2]
  have he_le : |e (k + 1)| ≤ 4 * (9 / 16 : ℝ) ^ (k + 1) / m ^ 3 :=
    abs_e_le_cube (Nat.succ_pos k)
  calc |e (k + 1)| * |(42 * m ^ 2 - 27 * m + 4) *
          ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * m + 3|
      ≤ (4 * (9 / 16 : ℝ) ^ (k + 1) / m ^ 3) * (95 * m ^ 3) :=
        mul_le_mul he_le hfac_abs (abs_nonneg _) (by positivity)
    _ = 380 * (9 / 16 : ℝ) ^ (k + 1) := by
        field_simp [hm_pos.ne']
        ring
    _ ≤ 380 * (9 / 16 : ℝ) ^ k := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) k]

private lemma summable_abs_series2 :
    Summable (fun k : ℕ => |e (k + 1) *
      ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
        ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3)|) :=
  summable_series2.abs

private lemma e_one : e 1 = -1 / 4 := by
  unfold e
  have hc4 : Nat.choose 4 2 = 6 := by decide
  simp [hc4]
  norm_num

private lemma series1_zero_term :
    (42 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 27 * ((0 + 1 : ℕ) : ℝ) + 4) * e (0 + 1) = -19 / 4 := by
  simp [e_one]
  norm_num

private lemma series2_zero_term :
    e (0 + 1) * ((42 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 27 * ((0 + 1 : ℕ) : ℝ) + 4) *
      ((harmonic (3 * 0 + 2) : ℝ) - harmonic 0) - 10 * ((0 + 1 : ℕ) : ℝ) + 3) = -43 / 8 := by
  simp [e_one]
  norm_num

/-- Z.-W. Sun's first series identity for `K = L(2, (-3/·))`. -/
def H1 : Prop :=
  (∑' k : ℕ, (42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
      OMA.S_mo_456444.e (k + 1)) =
    -6 * OMA.S_mo_456444.K

/-- Z.-W. Sun's second harmonic-twisted series identity for `-8 π³ / (27 √3)`. -/
def H2 : Prop :=
  (∑' k : ℕ, OMA.S_mo_456444.e (k + 1) *
      ((42 * ((k + 1 : ℕ) : ℝ) ^ 2 - 27 * ((k + 1 : ℕ) : ℝ) + 4) *
        ((harmonic (3 * k + 2) : ℝ) - harmonic k) - 10 * ((k + 1 : ℕ) : ℝ) + 3)) =
    -8 * Real.pi ^ 3 / (27 * Real.sqrt 3)

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_456444.main := by
  intro h1 h2
  exact ⟨h1 ▸ summable_series1.hasSum, h2 ▸ summable_series2.hasSum⟩

end OMA.R_mo_456444_R1
