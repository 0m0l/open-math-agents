-- retrigger check after workflow startup failure (content unchanged)
import OMAStatements.S_mo_478237
import Mathlib

namespace OMA_mo_478237

open scoped BigOperators Topology ContDiff
open MeasureTheory Set Filter Real OMA.S_mo_478237

/-!
### Section 1: Gegenbauer/radial power series coefficients and uniform bounds
-/

noncomputable def denomCoeff (n k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ) + ((n : ℝ) - 1) / 2)

lemma denomCoeff_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < denomCoeff n k := by
  unfold denomCoeff
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact mul_pos (by linarith) (by linarith)

lemma denomCoeff_ge_half {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : (1 / 2 : ℝ) ≤ denomCoeff n k := by
  unfold denomCoeff
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

noncomputable def stepRatio (n k : ℕ) (lam : ℝ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam) / denomCoeff n k

noncomputable def coeff (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, lam => stepRatio n k lam * coeff n k lam

noncomputable def coeffD (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, lam => stepRatio n k lam * coeffD n k lam - (1 / denomCoeff n k) * coeff n k lam

lemma coeff_zero (n : ℕ) (lam : ℝ) : coeff n 0 lam = 1 := rfl
lemma coeff_succ (n k : ℕ) (lam : ℝ) :
    coeff n (k + 1) lam = stepRatio n k lam * coeff n k lam := rfl
lemma coeffD_zero (n : ℕ) (lam : ℝ) : coeffD n 0 lam = 0 := rfl
lemma coeffD_succ (n k : ℕ) (lam : ℝ) :
    coeffD n (k + 1) lam = stepRatio n k lam * coeffD n k lam - (1 / denomCoeff n k) * coeff n k lam := rfl

lemma hasDerivAt_stepRatio (n k : ℕ) (lam : ℝ) :
    HasDerivAt (stepRatio n k) (-(1 / denomCoeff n k)) lam := by
  unfold stepRatio
  have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - x) (-1) lam := by
    simpa using (hasDerivAt_id' lam).const_sub ((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2))
  have h2 := h1.div_const (denomCoeff n k)
  exact h2.congr_deriv (by ring)

lemma hasDerivAt_coeff (n k : ℕ) (lam : ℝ) :
    HasDerivAt (coeff n k) (coeffD n k lam) lam := by
  induction k with
  | zero => exact hasDerivAt_const lam 1
  | succ k ih =>
    have hmul := (hasDerivAt_stepRatio n k lam).mul ih
    exact hmul.congr_deriv (by rw [coeffD_succ]; ring)

lemma coeff_at_base {n : ℕ} (hn : 2 ≤ n) :
    coeff n 0 ((n : ℝ) - 1) = 1 ∧
    coeff n 1 ((n : ℝ) - 1) = -2 ∧
    ∀ k : ℕ, 2 ≤ k → coeff n k ((n : ℝ) - 1) = 0 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : coeff n 1 ((n : ℝ) - 1) = -2 := by
    rw [coeff_succ, coeff_zero, mul_one, stepRatio, denomCoeff]
    have hne : ((n : ℝ) - 1) ≠ 0 := by linarith
    simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add, one_mul]
    field_simp [hne]
  refine ⟨rfl, h1, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    rw [show 0 + 2 = 1 + 1 from rfl, coeff_succ, stepRatio]
    have hnum : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (n : ℝ) - 2) - ((n : ℝ) - 1) = 0 := by
      push_cast; ring
    rw [hnum, zero_div, zero_mul]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, coeff_succ, ih (by omega), mul_zero]

lemma abs_stepRatio_le {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 8 * n + 10 ≤ k)
    {lam : ℝ} (hlam : |lam| ≤ (n : ℝ)) :
    |stepRatio n k lam| ≤ (10 / 9 : ℝ) := by
  unfold stepRatio denomCoeff
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : 8 * (n : ℝ) + 10 ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < ((k : ℝ) + 1) * ((k : ℝ) + ((n : ℝ) - 1) / 2) :=
    mul_pos (by linarith) (by linarith)
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam| ≤ (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) + (n : ℝ) := by
    calc |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam|
        ≤ |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)| + |lam| := abs_sub _ _
      _ = (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) + |lam| := by
          rw [abs_of_nonneg (by nlinarith)]
      _ ≤ _ := by linarith
  nlinarith

lemma abs_stepRatio_bound_all {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {lam : ℝ} (hlam : |lam| ≤ (n : ℝ)) :
    |stepRatio n k lam| ≤ 2 * ((k : ℝ) * ((k : ℝ) + (n : ℝ)) + (n : ℝ)) := by
  unfold stepRatio
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < denomCoeff n k := denomCoeff_pos hn k
  have hden_ge : (1 / 2 : ℝ) ≤ denomCoeff n k := denomCoeff_ge_half hn k
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum : |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam| ≤ (k : ℝ) * ((k : ℝ) + (n : ℝ)) + (n : ℝ) := by
    calc |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam|
        ≤ |(k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)| + |lam| := abs_sub _ _
      _ = (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) + |lam| := by
          rw [abs_of_nonneg (by nlinarith)]
      _ ≤ _ := by nlinarith
  have hpos_rhs : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + (n : ℝ)) + (n : ℝ) := by positivity
  nlinarith

lemma exists_coeff_geom_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∀ lam : ℝ, |lam| ≤ (n : ℝ) →
      |coeff n k lam| ≤ M * (10 / 9 : ℝ) ^ k := by
  let K : ℕ := 8 * n + 10
  have hfin : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ lam : ℝ, |lam| ≤ (n : ℝ) → |coeff n m lam| ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun _ _ => by rw [coeff_zero, abs_one]⟩
    | succ m ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      let R : ℝ := 2 * ((m : ℝ) * ((m : ℝ) + (n : ℝ)) + (n : ℝ)) + 1
      have hR0 : 0 < R := by positivity
      refine ⟨R * B, mul_pos hR0 hB0, fun lam hlam => ?_⟩
      rw [coeff_succ, abs_mul]
      have hs := (abs_stepRatio_bound_all hn m hlam).trans (by linarith : _ ≤ R)
      exact mul_le_mul hs (hB lam hlam) (abs_nonneg _) hR0.le
  choose B hB0 hB using hfin
  let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩ B
  have hM0 : 0 < M := lt_of_lt_of_le (hB0 0)
    (Finset.le_sup' B (Finset.mem_range.2 (Nat.succ_pos K)))
  refine ⟨M, hM0, fun k lam hlam => ?_⟩
  by_cases hk : k ≤ K
  · have hBk : B k ≤ M := Finset.le_sup' B (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have hpow : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc |coeff n k lam| ≤ B k := hB k lam hlam
      _ ≤ M := hBk
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (10 / 9 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow hM0.le
  · push Not at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = K + m := ⟨k - K, by omega⟩
    clear hk
    induction m with
    | zero =>
      have hBK : B K ≤ M := Finset.le_sup' B (Finset.mem_range.2 (Nat.lt_succ_self K))
      have hpow : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      simpa using (hB K lam hlam).trans (hBK.trans (by nlinarith))
    | succ m ih =>
      rw [show K + (m + 1) = (K + m) + 1 from by omega, coeff_succ, abs_mul, pow_succ]
      have hstep : |stepRatio n (K + m) lam| ≤ (10 / 9 : ℝ) :=
        abs_stepRatio_le hn (Nat.le_add_right K m) hlam
      have hih : |coeff n (K + m) lam| ≤ M * (10 / 9 : ℝ) ^ (K + m) := ih
      calc |stepRatio n (K + m) lam| * |coeff n (K + m) lam|
          ≤ (10 / 9 : ℝ) * (M * (10 / 9 : ℝ) ^ (K + m)) :=
            mul_le_mul hstep hih (abs_nonneg _) (by norm_num)
        _ = M * ((10 / 9 : ℝ) ^ (K + m) * (10 / 9 : ℝ)) := by ring

lemma exists_coeffD_geom_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∀ lam : ℝ, |lam| ≤ (n : ℝ) →
      |coeffD n k lam| ≤ M * ((k : ℝ) + 1) * (10 / 9 : ℝ) ^ k := by
  obtain ⟨Mc, hMc0, hMc⟩ := exists_coeff_geom_bound hn
  let K : ℕ := 8 * n + 10
  have hfin : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ lam : ℝ, |lam| ≤ (n : ℝ) → |coeffD n m lam| ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun _ _ => by rw [coeffD_zero, abs_zero]; norm_num⟩
    | succ m ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      let R : ℝ := 2 * ((m : ℝ) * ((m : ℝ) + (n : ℝ)) + (n : ℝ)) + 1
      have hR0 : 0 < R := by positivity
      refine ⟨R * B + 2 * Mc * (10 / 9 : ℝ) ^ m, by positivity, fun lam hlam => ?_⟩
      rw [coeffD_succ]
      have h1 : |stepRatio n m lam * coeffD n m lam| ≤ R * B := by
        rw [abs_mul]
        exact mul_le_mul ((abs_stepRatio_bound_all hn m hlam).trans (by linarith : _ ≤ R))
          (hB lam hlam) (abs_nonneg _) hR0.le
      have h2 : |(1 / denomCoeff n m) * coeff n m lam| ≤ 2 * Mc * (10 / 9 : ℝ) ^ m := by
        rw [abs_mul, abs_of_pos (one_div_pos.2 (denomCoeff_pos hn m))]
        have hinv : 1 / denomCoeff n m ≤ 2 := by
          rw [div_le_iff₀ (denomCoeff_pos hn m)]
          linarith [denomCoeff_ge_half hn m]
        have := mul_le_mul hinv (hMc m lam hlam) (abs_nonneg _) (by norm_num)
        linarith
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  choose B hB0 hB using hfin
  let M0 : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩ B
  let M : ℝ := max M0 (2 * Mc)
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2 * Mc) (le_max_right _ _)
  refine ⟨M, hM0, fun k lam hlam => ?_⟩
  by_cases hk : k ≤ K
  · have hBk : B k ≤ M := (Finset.le_sup' B (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) * (10 / 9 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    calc |coeffD n k lam| ≤ B k := hB k lam hlam
      _ ≤ M := hBk
      _ ≤ M * ((k : ℝ) + 1) * (10 / 9 : ℝ) ^ k := by nlinarith
  · push Not at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = K + m := ⟨k - K, by omega⟩
    clear hk
    induction m with
    | zero =>
      have hBK : B K ≤ M := (Finset.le_sup' B (Finset.mem_range.2 (Nat.lt_succ_self K))).trans (le_max_left _ _)
      have hpow : (1 : ℝ) ≤ ((K : ℝ) + 1) * (10 / 9 : ℝ) ^ K := by
        have h1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have h2 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      simpa using (hB K lam hlam).trans (hBK.trans (by nlinarith))
    | succ m ih =>
      rw [show K + (m + 1) = (K + m) + 1 from by omega, coeffD_succ]
      have hstep : |stepRatio n (K + m) lam| ≤ (10 / 9 : ℝ) :=
        abs_stepRatio_le hn (Nat.le_add_right K m) hlam
      have hih : |coeffD n (K + m) lam| ≤ M * (((K + m : ℕ) : ℝ) + 1) * (10 / 9 : ℝ) ^ (K + m) := ih
      have h1 : |stepRatio n (K + m) lam * coeffD n (K + m) lam| ≤
          M * (((K + m : ℕ) : ℝ) + 1) * (10 / 9 : ℝ) ^ ((K + m) + 1) := by
        rw [abs_mul, pow_succ]
        have := mul_le_mul hstep hih (abs_nonneg _) (by norm_num)
        linarith
      have h2 : |(1 / denomCoeff n (K + m)) * coeff n (K + m) lam| ≤
          M * (10 / 9 : ℝ) ^ ((K + m) + 1) := by
        rw [abs_mul, abs_of_pos (one_div_pos.2 (denomCoeff_pos hn (K + m))), pow_succ]
        have hinv : 1 / denomCoeff n (K + m) ≤ 2 := by
          rw [div_le_iff₀ (denomCoeff_pos hn (K + m))]
          linarith [denomCoeff_ge_half hn (K + m)]
        have hMcM : 2 * Mc ≤ M := le_max_right _ _
        have hmul := mul_le_mul hinv (hMc (K + m) lam hlam) (abs_nonneg _) (by norm_num)
        have hpow_nn : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ (K + m) := by positivity
        nlinarith
      have htot := (abs_sub _ _).trans (add_le_add h1 h2)
      push_cast at htot ⊢
      linarith

/-!
### Section 2: Power series `F`, derivatives in `t` and `lam`, radial ODE, and `F_lam(n-1, 1/2) < 0`
-/

noncomputable def F (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, coeff n k lam * t ^ k

noncomputable def Ft (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * coeff n (k + 1) lam * t ^ k

noncomputable def Ftt (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * coeff n (k + 2) lam * t ^ k

noncomputable def Flam (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, coeffD n k lam * t ^ k

noncomputable def Flamt (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * coeffD n (k + 1) lam * t ^ k

noncomputable def Flamtt (n : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * coeffD n (k + 2) lam * t ^ k

lemma summable_poly_geom (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * r ^ k) := by
  induction p generalizing r with
  | zero => simpa using summable_geometric_of_lt_one hr0 hr1
  | succ p ih =>
    let R : ℝ := (r + 1) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hbd : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ((k : ℝ) + 1) * (r / R) ^ k ≤ C := by
      by_cases hrz : r = 0
      · subst hrz
        refine ⟨1, one_pos, fun k => ?_⟩
        cases k with
        | zero => simp
        | succ k => simp
      · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
        let d : ℝ := (R - r) / r
        have hd0 : 0 < d := div_pos (by dsimp [R]; linarith) hrp
        refine ⟨1 + 1 / d, by positivity, fun k => ?_⟩
        have h1d : 1 + d = R / r := by dsimp [d]; field_simp [hrp.ne']; ring
        have hbern : 1 + (k : ℝ) * d ≤ (1 + d) ^ k := one_add_mul_le_pow (by linarith) k
        have hinv : (r / R) ^ k = ((1 + d) ^ k)⁻¹ := by rw [h1d, ← inv_pow, inv_div]
        rw [hinv]
        have hden : 0 < 1 + (k : ℝ) * d := by positivity
        have hle := inv_anti₀ hden hbern
        have h1 : ((k : ℝ) + 1) * ((1 + d) ^ k)⁻¹ ≤ ((k : ℝ) + 1) / (1 + (k : ℝ) * d) := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hle (by positivity)
        have h2 : ((k : ℝ) + 1) / (1 + (k : ℝ) * d) ≤ 1 + 1 / d := by
          rw [div_le_iff₀ hden]
          have : (k : ℝ) * d * (1 / d) = (k : ℝ) := by field_simp [hd0.ne']
          nlinarith [div_pos one_pos hd0]
        exact h1.trans h2
    obtain ⟨C, hC0, hC⟩ := hbd
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((ih hR0.le hR1).mul_left C)
    have hsplit : ((k : ℝ) + 1) ^ (p + 1) * r ^ k =
        (((k : ℝ) + 1) * (r / R) ^ k) * (((k : ℝ) + 1) ^ p * R ^ k) := by
      rw [pow_succ, div_pow]
      field_simp [hR0.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hC k) (by positivity)

lemma continuous_coeff (n k : ℕ) : Continuous (coeff n k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun lam => stepRatio n k lam * coeff n k lam)
    unfold stepRatio
    exact ((continuous_const.sub continuous_id).div_const _).mul ih

lemma continuous_coeffD (n k : ℕ) : Continuous (coeffD n k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun lam => stepRatio n k lam * coeffD n k lam - (1 / denomCoeff n k) * coeff n k lam)
    unfold stepRatio
    exact (((continuous_const.sub continuous_id).div_const _).mul ih).sub
      (continuous_const.mul (continuous_coeff n k))

lemma summable_F_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => coeff n k lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left M) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  have := mul_le_mul_of_nonneg_right (hM k lam hlam) (pow_nonneg (abs_nonneg t) k)
  linarith

lemma summable_Ft_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * coeff n (k + 1) lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded ((summable_poly_geom 1 hr0 hr1).mul_left (M * (10 / 9))) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 := hM (k + 1) lam hlam
  rw [pow_succ] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg t) k)
  rw [pow_one, mul_pow]
  linarith

lemma summable_Ftt_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * coeff n (k + 2) lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded
    ((summable_poly_geom 2 hr0 hr1).mul_left (2 * M * (10 / 9) ^ 2)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 := hM (k + 2) lam hlam
  rw [pow_add] at h1
  have hk2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * |coeff n (k + 2) lam| ≤
      2 * M * (10 / 9 : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (10 / 9 : ℝ) ^ k := by
    have ha : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hb := mul_le_mul ha h1 (abs_nonneg _) (by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg t) k)
  rw [mul_pow]
  linarith

lemma summable_Flam_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => coeffD n k lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded ((summable_poly_geom 1 hr0 hr1).mul_left M) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_one, mul_pow]
  have := mul_le_mul_of_nonneg_right (hM k lam hlam) (pow_nonneg (abs_nonneg t) k)
  linarith

lemma summable_Flamt_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * coeffD n (k + 1) lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded
    ((summable_poly_geom 2 hr0 hr1).mul_left (2 * M * (10 / 9))) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 := hM (k + 1) lam hlam
  push_cast at h1
  rw [pow_succ] at h1
  have hk2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : ((k : ℝ) + 1) * |coeffD n (k + 1) lam| ≤
      2 * M * (10 / 9 : ℝ) * ((k : ℝ) + 1) ^ 2 * (10 / 9 : ℝ) ^ k := by
    have h1' : |coeffD n (k + 1) lam| ≤ 2 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ)) := by
      have hpow : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hk2 hM0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg t) k)
  rw [mul_pow]
  linarith

lemma summable_Flamtt_terms {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 9 / 10) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * coeffD n (k + 2) lam * t ^ k) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  refine Summable.of_norm_bounded
    ((summable_poly_geom 3 hr0 hr1).mul_left (6 * M * (10 / 9) ^ 2)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 := hM (k + 2) lam hlam
  push_cast at h1
  rw [pow_add] at h1
  have hk2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk3 : (k : ℝ) + 2 + 1 ≤ 3 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * |coeffD n (k + 2) lam| ≤
      6 * M * (10 / 9 : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 3 * (10 / 9 : ℝ) ^ k := by
    have h1' : |coeffD n (k + 2) lam| ≤ 3 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) ^ 2) := by
      have hpow : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hk3 hM0.le
      nlinarith
    have ha : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have := mul_le_mul ha h1' (abs_nonneg _) (by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg t) k)
  rw [mul_pow]
  linarith

lemma hasDerivAt_power_series (c : ℕ → ℝ) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ C * ((k : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ k)
    {t : ℝ} (ht : |t| < 4 / 5) :
    HasDerivAt (fun x => ∑' k : ℕ, c k * x ^ k)
      (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * t ^ k) t := by
  let u : ℕ → ℝ := fun k => (2 * C) * ((k : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ k
  have hu : Summable u := by
    simpa [u, mul_assoc] using
      (summable_poly_geom (p + 1) (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * C)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-(4 / 5 : ℝ)) (4 / 5))
    (y₀ := 0) (g := fun k x => c k * x ^ k)
    (g' := fun k x => c k * ((k : ℝ) * x ^ (k - 1)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => (hasDerivAt_pow k y).const_mul (c k))
    (fun k y hy => by
      cases k with
      | zero => simp [u]; positivity
      | succ k =>
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
          Nat.add_sub_cancel, abs_pow]
        have hy45 : |y| ≤ 4 / 5 := (abs_lt.2 ⟨hy.1, hy.2⟩).le
        have h1 := hc (k + 1)
        have h2 : |y| ^ k ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg y) hy45 k
        have hpow_eq : (10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k = (5 / 4 : ℝ) * (8 / 9 : ℝ) ^ (k + 1) := by
          calc (10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k
              = (10 / 9 : ℝ) * ((10 / 9 : ℝ) * (4 / 5 : ℝ)) ^ k := by rw [pow_succ, mul_pow]; ring
            _ = (10 / 9 : ℝ) * (8 / 9 : ℝ) ^ k := by norm_num
            _ = (5 / 4 : ℝ) * (8 / 9 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
        have hbd1 : |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k) ≤
            (C * (((k + 1 : ℕ) : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ (k + 1)) *
              ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ^ k) := by
          refine mul_le_mul h1 ?_ (by positivity) (by positivity)
          exact mul_le_mul hk_le h2 (pow_nonneg (abs_nonneg y) k) (by positivity)
        have hpow_nn : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
          positivity
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (C * (((k + 1 : ℕ) : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ (k + 1)) *
                ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ^ k) := hbd1
          _ = C * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * ((10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k) := by
              rw [pow_succ]; ring
          _ = (5 / 4 : ℝ) * C * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
              rw [hpow_eq]; ring
          _ ≤ (2 * C) * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
              nlinarith [hC, hpow_nn])
    (by constructor <;> norm_num)
    (by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      rw [zero_pow hk0, mul_zero])
    (abs_lt.1 ht)
  have hsum_eq : (∑' k : ℕ, c k * ((k : ℝ) * t ^ (k - 1))) =
      ∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * t ^ k := by
    have hsumm : Summable (fun k : ℕ => c k * ((k : ℝ) * t ^ (k - 1))) := by
      refine Summable.of_norm_bounded hu fun k => ?_
      cases k with
      | zero => simp [u]; positivity
      | succ k =>
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
          Nat.add_sub_cancel, abs_pow]
        have h1 := hc (k + 1)
        have h2 : |t| ^ k ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht.le k
        have hpow_eq : (10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k = (5 / 4 : ℝ) * (8 / 9 : ℝ) ^ (k + 1) := by
          calc (10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k
              = (10 / 9 : ℝ) * ((10 / 9 : ℝ) * (4 / 5 : ℝ)) ^ k := by rw [pow_succ, mul_pow]; ring
            _ = (10 / 9 : ℝ) * (8 / 9 : ℝ) ^ k := by norm_num
            _ = (5 / 4 : ℝ) * (8 / 9 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
        have hbd1 : |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |t| ^ k) ≤
            (C * (((k + 1 : ℕ) : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ (k + 1)) *
              ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ^ k) :=
          mul_le_mul h1 (mul_le_mul hk_le h2 (pow_nonneg (abs_nonneg t) k) (by positivity))
            (by positivity) (by positivity)
        have hpow_nn : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
          positivity
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |t| ^ k)
            ≤ (C * (((k + 1 : ℕ) : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ (k + 1)) *
                ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ^ k) := hbd1
          _ = C * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * ((10 / 9 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ k) := by
              rw [pow_succ]; ring
          _ = (5 / 4 : ℝ) * C * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
              rw [hpow_eq]; ring
          _ ≤ (2 * C) * (((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) * (8 / 9 : ℝ) ^ (k + 1) := by
              nlinarith [hC, hpow_nn]
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun k => ?_
    push_cast
    ring
  rwa [hsum_eq] at hderiv

lemma hasDerivAt_F_t {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    HasDerivAt (fun x => F n lam x) (Ft n lam t) t := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  simpa [F, Ft] using hasDerivAt_power_series (fun k => coeff n k lam) 0 M hM0.le
    (fun k => by simpa using hM k lam hlam) ht

lemma hasDerivAt_Ft_t {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    HasDerivAt (fun x => Ft n lam x) (Ftt n lam t) t := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  have h := hasDerivAt_power_series (fun k => ((k : ℝ) + 1) * coeff n (k + 1) lam) 1
    (M * (10 / 9)) (by positivity)
    (fun k => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), pow_one]
      have h1 := hM (k + 1) lam hlam
      rw [pow_succ] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      linarith) ht
  refine h.congr_deriv ?_
  unfold Ftt
  refine tsum_congr fun k => ?_
  push_cast; ring

lemma hasDerivAt_Flam_t {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    HasDerivAt (fun x => Flam n lam x) (Flamt n lam t) t := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  simpa [Flam, Flamt] using hasDerivAt_power_series (fun k => coeffD n k lam) 1 M hM0.le
    (fun k => by simpa [pow_one] using hM k lam hlam) ht

lemma hasDerivAt_Flamt_t {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    HasDerivAt (fun x => Flamt n lam x) (Flamtt n lam t) t := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  have h := hasDerivAt_power_series (fun k => ((k : ℝ) + 1) * coeffD n (k + 1) lam) 2
    (2 * M * (10 / 9)) (by positivity)
    (fun k => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have h1 := hM (k + 1) lam hlam
      push_cast at h1
      rw [pow_succ] at h1
      have hk2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1' : |coeffD n (k + 1) lam| ≤ 2 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ)) := by
        have hpow : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hk2 hM0.le
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      linarith) ht
  refine h.congr_deriv ?_
  unfold Flamtt
  refine tsum_congr fun k => ?_
  push_cast; ring

lemma hasDerivAt_F_lam {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| < (n : ℝ)) (ht : |t| ≤ 4 / 5) :
    HasDerivAt (fun x => F n x t) (Flam n lam t) lam := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  let u : ℕ → ℝ := fun k => M * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k
  have hu : Summable u := by
    simpa [u, pow_one, mul_assoc] using
      (summable_poly_geom 1 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left M
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-(n : ℝ)) (n : ℝ))
    (y₀ := 0) (g := fun (k : ℕ) (x : ℝ) => coeff n k x * t ^ k)
    (g' := fun (k : ℕ) (x : ℝ) => coeffD n k x * t ^ k)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => (hasDerivAt_coeff n k y).mul_const (t ^ k))
    (fun k y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hy' : |y| ≤ (n : ℝ) := (abs_lt.2 ⟨hy.1, hy.2⟩).le
      have h1 := hM k y hy'
      have h2 : |t| ^ k ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
      have h3 := mul_le_mul h1 h2 (pow_nonneg (abs_nonneg t) k) (by positivity)
      have hpow : (10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      dsimp [u]
      rw [mul_assoc (M * ((k : ℝ) + 1)), hpow] at h3
      exact h3)
    (by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact ⟨by linarith, hn'⟩)
    (summable_F_terms hn (lam := 0) (t := t) (by simp) (by linarith))
    (abs_lt.1 hlam)
  exact hderiv

lemma hasDerivAt_Ft_lam {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| < (n : ℝ)) (ht : |t| ≤ 4 / 5) :
    HasDerivAt (fun x => Ft n x t) (Flamt n lam t) lam := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  let u : ℕ → ℝ := fun k => (2 * M * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ k
  have hu : Summable u := by
    simpa [u, mul_assoc] using
      (summable_poly_geom 2 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * M * (10 / 9))
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-(n : ℝ)) (n : ℝ))
    (y₀ := 0) (g := fun (k : ℕ) (x : ℝ) => ((k : ℝ) + 1) * coeff n (k + 1) x * t ^ k)
    (g' := fun (k : ℕ) (x : ℝ) => ((k : ℝ) + 1) * coeffD n (k + 1) x * t ^ k)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => ((hasDerivAt_coeff n (k + 1) y).const_mul ((k : ℝ) + 1)).mul_const (t ^ k))
    (fun k y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
      have hy' : |y| ≤ (n : ℝ) := (abs_lt.2 ⟨hy.1, hy.2⟩).le
      have h1 := hM (k + 1) y hy'
      push_cast at h1
      rw [pow_succ] at h1
      have hk2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1' : |coeffD n (k + 1) y| ≤ 2 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ)) := by
        have hpow : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hk2 hM0.le
        nlinarith
      have h2 : |t| ^ k ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
      have h3 : ((k : ℝ) + 1) * |coeffD n (k + 1) y| * |t| ^ k ≤
          ((k : ℝ) + 1) * (2 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ))) * (4 / 5 : ℝ) ^ k := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1' (by positivity)) h2 (pow_nonneg (abs_nonneg t) k) (by positivity)
      have hpow : (10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      dsimp [u]
      have hrew : ((k : ℝ) + 1) * (2 * M * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ))) * (4 / 5 : ℝ) ^ k =
          (2 * M * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * ((10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k) := by ring
      rw [hrew, hpow] at h3
      exact h3)
    (by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact ⟨by linarith, hn'⟩)
    (summable_Ft_terms hn (lam := 0) (t := t) (by simp) (by linarith))
    (abs_lt.1 hlam)
  exact hderiv

lemma continuousOn_Flam {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (fun p : ℝ × ℝ => Flam n p.1 p.2)
      (Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5)) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeffD_geom_bound hn
  let u : ℕ → ℝ := fun k => M * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k
  have hu : Summable u := by
    simpa [u, pow_one, mul_assoc] using
      (summable_poly_geom 1 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left M
  refine continuousOn_tsum (u := u)
    (fun k => ((continuous_coeffD n k).comp continuous_fst).mul (continuous_snd.pow k) |>.continuousOn)
    hu fun k p hp => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hlam : |p.1| ≤ (n : ℝ) := abs_le.2 hp.1
  have ht : |p.2| ≤ 4 / 5 := abs_le.2 hp.2
  have h1 := hM k p.1 hlam
  have h2 : |p.2| ^ k ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg p.2) ht k
  have h3 := mul_le_mul h1 h2 (pow_nonneg (abs_nonneg p.2) k) (by positivity)
  have hpow : (10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  dsimp [u]
  rw [mul_assoc (M * ((k : ℝ) + 1)), hpow] at h3
  exact h3

lemma uniform_bounds_F_derivs {n : ℕ} (hn : 2 ≤ n) :
    ∃ MF Mt Ml Mlt : ℝ, 0 < MF ∧ 0 < Mt ∧ 0 < Ml ∧ 0 < Mlt ∧
      ∀ lam t : ℝ, |lam| ≤ (n : ℝ) → |t| ≤ 4 / 5 →
        |F n lam t| ≤ MF ∧ |Ft n lam t| ≤ Mt ∧ |Flam n lam t| ≤ Ml ∧ |Flamt n lam t| ≤ Mlt := by
  obtain ⟨Mc, hMc0, hMc⟩ := exists_coeff_geom_bound hn
  obtain ⟨Md, hMd0, hMd⟩ := exists_coeffD_geom_bound hn
  have hs0 : Summable (fun k : ℕ => Mc * (8 / 9 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Mc
  have hs1 : Summable (fun k : ℕ => (Mc * (10 / 9)) * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k) := by
    simpa [pow_one, mul_assoc] using
      (summable_poly_geom 1 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (Mc * (10 / 9))
  have hs2 : Summable (fun k : ℕ => Md * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k) := by
    simpa [pow_one, mul_assoc] using
      (summable_poly_geom 1 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left Md
  have hs3 : Summable (fun k : ℕ => (2 * Md * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ k) := by
    simpa [mul_assoc] using
      (summable_poly_geom 2 (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * Md * (10 / 9))
  have ht0_nn : 0 ≤ ∑' k : ℕ, Mc * (8 / 9 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  have ht1_nn : 0 ≤ ∑' k : ℕ, (Mc * (10 / 9)) * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  have ht2_nn : 0 ≤ ∑' k : ℕ, Md * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  have ht3_nn : 0 ≤ ∑' k : ℕ, (2 * Md * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  refine ⟨(∑' k : ℕ, Mc * (8 / 9 : ℝ) ^ k) + 1,
          (∑' k : ℕ, (Mc * (10 / 9)) * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k) + 1,
          (∑' k : ℕ, Md * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k) + 1,
          (∑' k : ℕ, (2 * Md * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ k) + 1,
          by linarith, by linarith, by linarith, by linarith,
          fun lam t hlam ht => ?_⟩
  have hpow : ∀ k : ℕ, (10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := fun k => by
    rw [← mul_pow]; norm_num
  have htk : ∀ k : ℕ, |t| ^ k ≤ (4 / 5 : ℝ) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg t) ht k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : ‖F n lam t‖ ≤ ∑' k : ℕ, Mc * (8 / 9 : ℝ) ^ k := by
      refine (norm_tsum_le_tsum_norm (summable_F_terms hn hlam (by linarith)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_F_terms hn hlam (by linarith)).norm hs0
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h2 := mul_le_mul (hMc k lam hlam) (htk k) (pow_nonneg (abs_nonneg t) k) (by positivity)
      rw [mul_assoc Mc, hpow k] at h2
      exact h2
    rw [Real.norm_eq_abs] at hle; linarith
  · have hle : ‖Ft n lam t‖ ≤ ∑' k : ℕ, (Mc * (10 / 9)) * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k := by
      refine (norm_tsum_le_tsum_norm (summable_Ft_terms hn hlam (by linarith)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_Ft_terms hn hlam (by linarith)).norm hs1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
      have h1 := hMc (k + 1) lam hlam
      rw [pow_succ] at h1
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
        (htk k) (pow_nonneg (abs_nonneg t) k) (by positivity)
      have hrew : ((k : ℝ) + 1) * (Mc * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ))) * (4 / 5 : ℝ) ^ k =
          (Mc * (10 / 9)) * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k) := by ring
      rw [hrew, hpow k] at h2
      exact h2
    rw [Real.norm_eq_abs] at hle; linarith
  · have hle : ‖Flam n lam t‖ ≤ ∑' k : ℕ, Md * ((k : ℝ) + 1) * (8 / 9 : ℝ) ^ k := by
      refine (norm_tsum_le_tsum_norm (summable_Flam_terms hn hlam (by linarith)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_Flam_terms hn hlam (by linarith)).norm hs2
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h2 := mul_le_mul (hMd k lam hlam) (htk k) (pow_nonneg (abs_nonneg t) k) (by positivity)
      have hrew : Md * ((k : ℝ) + 1) * (10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k =
          Md * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k) := by ring
      rw [hrew, hpow k] at h2
      exact h2
    rw [Real.norm_eq_abs] at hle; linarith
  · have hle : ‖Flamt n lam t‖ ≤ ∑' k : ℕ, (2 * Md * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ k := by
      refine (norm_tsum_le_tsum_norm (summable_Flamt_terms hn hlam (by linarith)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_Flamt_terms hn hlam (by linarith)).norm hs3
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
      have h1 := hMd (k + 1) lam hlam
      push_cast at h1
      rw [pow_succ] at h1
      have hk2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1' : |coeffD n (k + 1) lam| ≤ 2 * Md * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ)) := by
        have hpow' : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hk2 hMd0.le
        nlinarith
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
        (htk k) (pow_nonneg (abs_nonneg t) k) (by positivity)
      have hrew : ((k : ℝ) + 1) * (2 * Md * ((k : ℝ) + 1) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ))) * (4 / 5 : ℝ) ^ k =
          (2 * Md * (10 / 9)) * ((k : ℝ) + 1) ^ 2 * ((10 / 9 : ℝ) ^ k * (4 / 5 : ℝ) ^ k) := by ring
      rw [hrew, hpow k] at h2
      exact h2
    rw [Real.norm_eq_abs] at hle; linarith

lemma contDiffOn_F {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : |lam| ≤ (n : ℝ)) :
    ContDiffOn ℝ ∞ (fun t => F n lam t) (Ioo (-(9 / 10 : ℝ)) (9 / 10)) := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (fun k => coeff n k lam)
  let r : NNReal := ⟨9 / 10, by norm_num⟩
  have hr_coe : (r : ℝ) = 9 / 10 := rfl
  have hr_enn : (r : ENNReal) = ENNReal.ofReal (9 / 10 : ℝ) := by
    rw [← hr_coe, ENNReal.ofReal_coe_nnreal]
  have hfps : HasFPowerSeriesOnBall (fun t => F n lam t) p 0 (r : ENNReal) := by
    refine ⟨?_, ?_, ?_⟩
    · refine p.le_radius_of_bound M fun k => ?_
      have hnorm : ‖p k‖ ≤ |coeff n k lam| := by
        dsimp [p]
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right (hnorm.trans (hM k lam hlam)) (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ k)
      have hrk : (10 / 9 : ℝ) ^ k * (r : ℝ) ^ k = 1 := by
        rw [hr_coe, ← mul_pow]; norm_num
      rw [mul_assoc M, hrk, mul_one] at h1
      exact h1
    · rw [hr_enn, ENNReal.ofReal_pos]; norm_num
    · intro y hy
      rw [Metric.mem_eball, edist_zero_right, hr_enn, ← ofReal_norm] at hy
      have hy_lt : |y| < 9 / 10 := by
        have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hy
        rwa [Real.norm_eq_abs] at h
      have hsum := (summable_F_terms hn hlam hy_lt).hasSum
      rw [zero_add]
      refine hsum.congr_fun fun k => ?_
      dsimp [p]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hcd := hfps.analyticOnNhd.contDiffOn_of_completeSpace (n := ∞)
  refine hcd.mono fun t ht => ?_
  rw [Metric.mem_eball, edist_zero_right, hr_enn, ← ofReal_norm]
  have ht_abs : ‖t‖ < 9 / 10 := by rw [Real.norm_eq_abs]; exact abs_lt.2 ht
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ht_abs

/-!
### Section 3: Power-series ODE, radial ODE, and strict sign `Flam(n, n-1, 1/2) < 0`
-/

lemma power_series_ode_gen {n : ℕ} (lam : ℝ) (a b : ℕ → ℝ) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ C * ((k : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ k)
    (hb : ∀ k : ℕ, |b k| ≤ C * ((k : ℝ) + 1) ^ p * (10 / 9 : ℝ) ^ k)
    (hrec : ∀ k : ℕ, denomCoeff n k * a (k + 1) =
      ((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam) * a k + b k)
    {t : ℝ} (ht : |t| < 4 / 5) :
    t * (1 - t) * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k) +
      ((n : ℝ) - 1) / 2 * (1 - 2 * t) * (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k) +
      lam * (∑' k : ℕ, a k * t ^ k) =
      ∑' k : ℕ, b k * t ^ k := by
  have hr0 : 0 ≤ (10 / 9 : ℝ) * |t| := by positivity
  have hr1 : (10 / 9 : ℝ) * |t| < 1 := by linarith
  have hsum_a : Summable (fun k : ℕ => a k * t ^ k) := by
    refine Summable.of_norm_bounded ((summable_poly_geom p hr0 hr1).mul_left C) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (abs_nonneg t) k)
    linarith
  have hsum_b : Summable (fun k : ℕ => b k * t ^ k) := by
    refine Summable.of_norm_bounded ((summable_poly_geom p hr0 hr1).mul_left C) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right (hb k) (pow_nonneg (abs_nonneg t) k)
    linarith
  have hsum_a1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * a (k + 1) * t ^ k) := by
    refine Summable.of_norm_bounded
      ((summable_poly_geom (p + 1) hr0 hr1).mul_left (C * 2 ^ p * (10 / 9))) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
    have h1 := ha (k + 1)
    push_cast at h1
    rw [pow_succ] at h1
    have hk2 : ((k : ℝ) + 1 + 1) ^ p ≤ 2 ^ p * ((k : ℝ) + 1) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) p
    have h1' : |a (k + 1)| ≤ C * (2 ^ p * ((k : ℝ) + 1) ^ p) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ)) := by
      have hpow' : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hk2 hC
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
      (pow_nonneg (abs_nonneg t) k)
    rw [pow_succ, mul_pow]
    linarith
  have hsum_a2 : Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k) := by
    refine Summable.of_norm_bounded
      ((summable_poly_geom (p + 2) hr0 hr1).mul_left (2 * C * 3 ^ p * (10 / 9) ^ 2)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
    have h1 := ha (k + 2)
    push_cast at h1
    rw [pow_add] at h1
    have hk3 : ((k : ℝ) + 2 + 1) ^ p ≤ 3 ^ p * ((k : ℝ) + 1) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) p
    have h1' : |a (k + 2)| ≤ C * (3 ^ p * ((k : ℝ) + 1) ^ p) * ((10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) ^ 2) := by
      have hpow' : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k * (10 / 9 : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hk3 hC
      nlinarith
    have hk2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hk2 h1' (abs_nonneg _) (by positivity))
      (pow_nonneg (abs_nonneg t) k)
    rw [pow_add, mul_pow]
    linarith
  -- Rewrite each term as a power series in `t ^ k`
  have ht1 : t * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k) =
      ∑' k : ℕ, ((k : ℝ) + 1) * (k : ℝ) * a (k + 1) * t ^ k := by
    rw [← tsum_mul_left]
    have hsum_sh : Summable (fun k : ℕ => ((k : ℝ) + 1) * (k : ℝ) * a (k + 1) * t ^ k) := by
      rw [← summable_nat_add_iff 1]
      refine (hsum_a2.mul_left t).congr fun k => ?_
      push_cast; rw [pow_succ]; ring
    rw [hsum_sh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  have ht2 : t ^ 2 * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k) =
      ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * a k * t ^ k := by
    rw [← tsum_mul_left]
    have hsum_sh : Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * a k * t ^ k) := by
      rw [← summable_nat_add_iff 2]
      refine (hsum_a2.mul_left (t ^ 2)).congr fun k => ?_
      push_cast; rw [pow_add]; ring
    rw [hsum_sh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hsum_sh1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * a (k + 1) * t ^ (k + 1)) :=
      (summable_nat_add_iff 1).2 hsum_sh
    rw [hsum_sh1.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_add]; ring
  have ht3 : t * (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k) =
      ∑' k : ℕ, (k : ℝ) * a k * t ^ k := by
    rw [← tsum_mul_left]
    have hsum_sh : Summable (fun k : ℕ => (k : ℝ) * a k * t ^ k) := by
      rw [← summable_nat_add_iff 1]
      refine (hsum_a1.mul_left t).congr fun k => ?_
      push_cast; rw [pow_succ]; ring
    rw [hsum_sh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  have hsum_t1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * (k : ℝ) * a (k + 1) * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine (hsum_a2.mul_left t).congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  have hsum_t2 : Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * a k * t ^ k) := by
    rw [← summable_nat_add_iff 2]
    refine (hsum_a2.mul_left (t ^ 2)).congr fun k => ?_
    push_cast; rw [pow_add]; ring
  have hsum_t3 : Summable (fun k : ℕ => (k : ℝ) * a k * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine (hsum_a1.mul_left t).congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  have hsplit :
      t * (1 - t) * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k) +
      ((n : ℝ) - 1) / 2 * (1 - 2 * t) * (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k) +
      lam * (∑' k : ℕ, a k * t ^ k) =
      (t * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k)) -
      (t ^ 2 * (∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * t ^ k)) +
      (((n : ℝ) - 1) / 2) * (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k) -
      ((n : ℝ) - 1) * (t * (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k)) +
      lam * (∑' k : ℕ, a k * t ^ k) := by ring
  rw [hsplit, ht1, ht2, ht3,
    ← tsum_mul_left (a := ((n : ℝ) - 1) / 2),
    ← tsum_mul_left (a := (n : ℝ) - 1),
    ← tsum_mul_left (a := lam)]
  rw [← hsum_t1.tsum_sub hsum_t2,
    ← (hsum_t1.sub hsum_t2).tsum_add (hsum_a1.mul_left (((n : ℝ) - 1) / 2)),
    ← ((hsum_t1.sub hsum_t2).add (hsum_a1.mul_left (((n : ℝ) - 1) / 2))).tsum_sub
        (hsum_t3.mul_left ((n : ℝ) - 1)),
    ← (((hsum_t1.sub hsum_t2).add (hsum_a1.mul_left (((n : ℝ) - 1) / 2))).sub
        (hsum_t3.mul_left ((n : ℝ) - 1))).tsum_add (hsum_a.mul_left lam)]
  refine tsum_congr fun k => ?_
  have hrk := hrec k
  unfold denomCoeff at hrk
  have halg :
      ((k : ℝ) + 1) * (k : ℝ) * a (k + 1) * t ^ k - (k : ℝ) * ((k : ℝ) - 1) * a k * t ^ k +
        ((n : ℝ) - 1) / 2 * (((k : ℝ) + 1) * a (k + 1) * t ^ k) -
        ((n : ℝ) - 1) * ((k : ℝ) * a k * t ^ k) + lam * (a k * t ^ k) =
      ((((k : ℝ) + 1) * ((k : ℝ) + ((n : ℝ) - 1) / 2) * a (k + 1)) -
        (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2) - lam) * a k)) * t ^ k := by ring
  rw [halg, hrk]
  ring

lemma F_ode {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    t * (1 - t) * Ftt n lam t + ((n : ℝ) - 1) / 2 * (1 - 2 * t) * Ft n lam t + lam * F n lam t = 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_coeff_geom_bound hn
  have h := power_series_ode_gen (n := n) lam (fun k => coeff n k lam) (fun _ => 0) 0 M hM0.le
    (fun k => by simpa using hM k lam hlam)
    (fun k => by simp; positivity)
    (fun k => by
      rw [add_zero, coeff_succ, stepRatio]
      have hpos := (denomCoeff_pos hn k).ne'
      field_simp [hpos])
    ht
  simpa [F, Ft, Ftt] using h

lemma Flam_ode {n : ℕ} (hn : 2 ≤ n) {lam t : ℝ} (hlam : |lam| ≤ (n : ℝ)) (ht : |t| < 4 / 5) :
    t * (1 - t) * Flamtt n lam t + ((n : ℝ) - 1) / 2 * (1 - 2 * t) * Flamt n lam t +
      lam * Flam n lam t = -F n lam t := by
  obtain ⟨Mc, hMc0, hMc⟩ := exists_coeff_geom_bound hn
  obtain ⟨Md, hMd0, hMd⟩ := exists_coeffD_geom_bound hn
  let C : ℝ := max Mc Md
  have hC0 : 0 ≤ C := le_trans hMc0.le (le_max_left _ _)
  have h := power_series_ode_gen (n := n) lam (fun k => coeffD n k lam) (fun k => -coeff n k lam) 1 C hC0
    (fun k => by
      rw [pow_one]
      have h1 := hMd k lam hlam
      have hle : Md ≤ C := le_max_right _ _
      have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * (10 / 9 : ℝ) ^ k := by positivity
      have := mul_le_mul_of_nonneg_right hle hnn
      linarith)
    (fun k => by
      rw [abs_neg, pow_one]
      have h1 := hMc k lam hlam
      have hle : Mc ≤ C := le_max_left _ _
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ k := by positivity
      have h2 : Mc ≤ C * ((k : ℝ) + 1) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 hpow
      linarith)
    (fun k => by
      rw [coeffD_succ, stepRatio]
      have hpos := (denomCoeff_pos hn k).ne'
      field_simp [hpos]
      ring)
    ht
  simpa [F, Flam, Flamt, Flamtt, neg_mul, tsum_neg] using h

lemma F_at_base {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    F n ((n : ℝ) - 1) t = 1 - 2 * t := by
  obtain ⟨h0, h1, hge⟩ := coeff_at_base hn
  unfold F
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [h0, h1]; ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hge k (by omega), zero_mul]

lemma Ft_at_base {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Ft n ((n : ℝ) - 1) t = -2 := by
  obtain ⟨_, h1, hge⟩ := coeff_at_base hn
  unfold Ft
  rw [tsum_eq_sum (s := {0})]
  · simp [h1]
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    rw [hge (k + 1) (by omega), mul_zero, zero_mul]

lemma radial_ode_deriv {n : ℕ} (hn : 2 ≤ n) {g gt gtt : ℝ → ℝ}
    {θ : ℝ}
    (_hg : HasDerivAt g (gt ((1 - Real.cos θ) / 2)) ((1 - Real.cos θ) / 2))
    (hgt : HasDerivAt gt (gtt ((1 - Real.cos θ) / 2)) ((1 - Real.cos θ) / 2)) :
    HasDerivAt
      (fun x => radialWeight n x * (gt ((1 - Real.cos x) / 2) * (Real.sin x / 2)))
      (radialWeight n θ * (((n : ℝ) - 1) / 2 * (1 - 2 * ((1 - Real.cos θ) / 2)) *
          gt ((1 - Real.cos θ) / 2) +
        ((1 - Real.cos θ) / 2) * (1 - (1 - Real.cos θ) / 2) * gtt ((1 - Real.cos θ) / 2)))
      θ := by
  have hfun : (fun x => radialWeight n x * (gt ((1 - Real.cos x) / 2) * (Real.sin x / 2))) =
      (fun x => (1 / 2 : ℝ) * (Real.sin x ^ (n - 1) * gt ((1 - Real.cos x) / 2))) := by
    ext x
    unfold radialWeight
    have hpow : Real.sin x ^ (n - 2) * Real.sin x = Real.sin x ^ (n - 1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    calc Real.sin x ^ (n - 2) * (gt ((1 - Real.cos x) / 2) * (Real.sin x / 2))
        = (1 / 2 : ℝ) * ((Real.sin x ^ (n - 2) * Real.sin x) * gt ((1 - Real.cos x) / 2)) := by ring
      _ = (1 / 2 : ℝ) * (Real.sin x ^ (n - 1) * gt ((1 - Real.cos x) / 2)) := by rw [hpow]
  rw [hfun]
  have ht : HasDerivAt (fun x => (1 - Real.cos x) / 2) (Real.sin θ / 2) θ := by
    have h1 : HasDerivAt (fun x => 1 - Real.cos x) (-(-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_sub 1
    simpa using h1.div_const 2
  have hcomp : HasDerivAt (fun x => gt ((1 - Real.cos x) / 2))
      (gtt ((1 - Real.cos θ) / 2) * (Real.sin θ / 2)) θ := hgt.comp θ ht
  have hsinp : HasDerivAt (fun x => Real.sin x ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * Real.sin θ ^ (n - 2) * Real.cos θ) θ := by
    have h := (Real.hasDerivAt_sin θ).pow (n - 1)
    rwa [show n - 1 - 1 = n - 2 by omega] at h
  have hmul := (hsinp.mul hcomp).const_mul (1 / 2 : ℝ)
  refine hmul.congr_deriv ?_
  unfold radialWeight
  have hnc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hpow : Real.sin θ ^ (n - 1) = Real.sin θ ^ (n - 2) * Real.sin θ := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hnc, hpow]
  have hrew : Real.sin θ ^ (n - 2) * Real.sin θ * (gtt ((1 - Real.cos θ) / 2) * (Real.sin θ / 2)) =
      Real.sin θ ^ (n - 2) * (Real.sin θ ^ 2 / 2) * gtt ((1 - Real.cos θ) / 2) := by ring
  rw [hrew, hsc]
  ring

lemma Flam_at_base_neg {n : ℕ} (hn : 2 ≤ n) :
    Flam n ((n : ℝ) - 1) (1 / 2) < 0 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam : |(n : ℝ) - 1| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  let v : ℝ → ℝ := fun θ => Flam n ((n : ℝ) - 1) ((1 - Real.cos θ) / 2)
  let vp : ℝ → ℝ := fun θ => Flamt n ((n : ℝ) - 1) ((1 - Real.cos θ) / 2) * (Real.sin θ / 2)
  let W : ℝ → ℝ := fun θ => Real.cos θ * (radialWeight n θ * vp θ) + Real.sin θ ^ (n - 1) * v θ
  have hW_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt W (-(Real.sin θ ^ (n - 2) * Real.cos θ ^ 2)) θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have ht_lt : |(1 - Real.cos θ) / 2| < 4 / 5 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have ht_d : HasDerivAt (fun x => (1 - Real.cos x) / 2) (Real.sin θ / 2) θ := by
      simpa using ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2
    have hv : HasDerivAt v (vp θ) θ := by
      change HasDerivAt ((fun x => Flam n ((n : ℝ) - 1) x) ∘ (fun x => (1 - Real.cos x) / 2)) _ θ
      exact (hasDerivAt_Flam_t hn hlam ht_lt).comp θ ht_d
    have hrvp := radial_ode_deriv hn (hasDerivAt_Flam_t hn hlam ht_lt) (hasDerivAt_Flamt_t hn hlam ht_lt)
    have hode := Flam_ode hn hlam ht_lt
    have hFbase := F_at_base hn ((1 - Real.cos θ) / 2)
    have hode_val :
        ((n : ℝ) - 1) / 2 * (1 - 2 * ((1 - Real.cos θ) / 2)) * Flamt n ((n : ℝ) - 1) ((1 - Real.cos θ) / 2) +
        ((1 - Real.cos θ) / 2) * (1 - (1 - Real.cos θ) / 2) * Flamtt n ((n : ℝ) - 1) ((1 - Real.cos θ) / 2) =
        -((n : ℝ) - 1) * v θ - Real.cos θ := by
      dsimp [v]
      linarith [hode, hFbase]
    have hrvp' : HasDerivAt (fun x => radialWeight n x * vp x)
        (radialWeight n θ * (-((n : ℝ) - 1) * v θ - Real.cos θ)) θ :=
      hrvp.congr_deriv (by rw [hode_val])
    have h1 := (Real.hasDerivAt_cos θ).mul hrvp'
    have hsinp : HasDerivAt (fun x => Real.sin x ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * Real.sin θ ^ (n - 2) * Real.cos θ) θ := by
      have h := (Real.hasDerivAt_sin θ).pow (n - 1)
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    have h2 := hsinp.mul hv
    have htot := h1.add h2
    refine htot.congr_deriv ?_
    unfold radialWeight
    have hnc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hpow : Real.sin θ ^ (n - 1) = Real.sin θ ^ (n - 2) * Real.sin θ := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [hnc, hpow]
    ring
  have hint : IntervalIntegrable (fun θ => -(Real.sin θ ^ (n - 2) * Real.cos θ ^ 2)) volume 0 (Real.pi / 2) :=
    (Continuous.neg ((Real.continuous_sin.pow (n - 2)).mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hint
  have hW0 : W 0 = 0 := by
    dsimp [W, vp]
    rw [Real.sin_zero, zero_pow (by omega : n - 1 ≠ 0)]
    ring
  have hWpi : W (Real.pi / 2) = Flam n ((n : ℝ) - 1) (1 / 2) := by
    dsimp [W, v]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow]
    norm_num
  have hpos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n - 2) * Real.cos θ ^ 2 := by
    refine intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2)
      ((Real.continuous_sin.pow (n - 2)).mul (Real.continuous_cos.pow 2)).continuousOn
      (fun θ hθ => by
        have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
        positivity)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        positivity⟩
  rw [hW0, hWpi, sub_zero, intervalIntegral.integral_neg] at hftc
  linarith

/-!
### Section 4: Elementary MVT helpers and 1D Lipschitz implicit branch `lamStar(t)`
-/

lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc a b, |f' x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc x y) := fun z hz =>
      (hf z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
      hf z ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hsub : f y - f x = f' c * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [abs_sub_comm x y, abs_sub_comm (f x) (f y), hsub, abs_mul,
      abs_of_pos (by linarith : 0 < y - x)]
    exact mul_le_mul_of_nonneg_right (hb c ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩) (by linarith)
  · simp
  · have hcont : ContinuousOn f (Icc y x) := fun z hz =>
      (hf z ⟨le_trans hy.1 hz.1, le_trans hz.2 hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo y x, HasDerivAt f (f' z) z := fun z hz =>
      hf z ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le hx.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hdiff
    have hsub : f x - f y = f' c * (x - y) := by
      have hne : x - y ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < x - y)]
    exact mul_le_mul_of_nonneg_right (hb c ⟨le_trans hy.1 hc.1.le, le_trans hc.2.le hx.2⟩) (by linarith)

lemma sub_le_of_hasDerivAt_le_neg {f f' : ℝ → ℝ} {a b m : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Icc a b, f' x ≤ -m)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    f y - f x ≤ -m * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Icc x y) := fun z hz =>
      (hf z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
      hf z ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hsub : f y - f x = f' c * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [hsub]
    have hfc : f' c ≤ -m := hm c ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
    nlinarith

lemma mul_abs_sub_le_of_hasDerivAt_le_neg {f f' : ℝ → ℝ} {a b m : ℝ} (hm0 : 0 < m)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Icc a b, f' x ≤ -m)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    m * |x - y| ≤ |f x - f y| := by
  rcases le_total x y with hxy | hyx
  · have h := sub_le_of_hasDerivAt_le_neg hf hm hx hy hxy
    rw [abs_of_nonpos (by linarith : x - y ≤ 0), abs_of_nonneg (by nlinarith : 0 ≤ f x - f y)]
    linarith
  · have h := sub_le_of_hasDerivAt_le_neg hf hm hy hx hyx
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_of_nonpos (by nlinarith : f x - f y ≤ 0)]
    linarith

lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  let a := min x y
  let b := max x y
  have h := abs_sub_le_of_hasDerivAt_le (f := Real.arctan) (f' := fun z => 1 / (1 + z ^ 2))
    (a := a) (b := b) (M := 1) zero_le_one
    (fun z _ => Real.hasDerivAt_arctan z)
    (fun z _ => by
      rw [one_div, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 1 + z ^ 2))]
      exact inv_le_one_of_one_le₀ (by nlinarith))
    ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simpa using h

lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  let a := min x y
  let b := max x y
  have h := abs_sub_le_of_hasDerivAt_le (f := Real.cos) (f' := fun z => -Real.sin z)
    (a := a) (b := b) (M := 1) zero_le_one
    (fun z _ => Real.hasDerivAt_cos z)
    (fun z _ => by rw [abs_neg]; exact Real.abs_sin_le_one z)
    ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simpa using h

lemma exists_implicit_branch {n : ℕ} (hn : 2 ≤ n) :
    ∃ ρ η C_lam MF Mt Ml : ℝ,
      0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < η ∧ η ≤ 1 / 4 ∧ 0 < C_lam ∧ 0 < MF ∧ 0 < Mt ∧ 0 < Ml ∧
      ∃ lamStar : ℝ → ℝ,
        lamStar (1 / 2) = (n : ℝ) - 1 ∧
        (∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ),
          |lamStar t - ((n : ℝ) - 1)| ≤ η ∧
          0 < lamStar t ∧
          |lamStar t| ≤ (n : ℝ) - 3 / 4 ∧
          F n (lamStar t) t = 0 ∧
          (∀ s ∈ Icc (0 : ℝ) (3 / 4), Ft n (lamStar t) s ≤ -1)) ∧
        (∀ t₁ ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), ∀ t₂ ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ),
          |lamStar t₁ - lamStar t₂| ≤ C_lam * |t₁ - t₂|) ∧
        (∀ lam t : ℝ, |lam| ≤ (n : ℝ) → |t| ≤ 4 / 5 →
          |F n lam t| ≤ MF ∧ |Ft n lam t| ≤ Mt ∧ |Flam n lam t| ≤ Ml) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨MF, Mt, Ml, Mlt, hMF0, hMt0, hMl0, hMlt0, hbd⟩ := uniform_bounds_F_derivs hn
  have hneg : Flam n ((n : ℝ) - 1) (1 / 2) < 0 := Flam_at_base_neg hn
  let m : ℝ := -Flam n ((n : ℝ) - 1) (1 / 2) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hcont := continuousOn_Flam hn
  have hmem0 : ((n : ℝ) - 1, (1 / 2 : ℝ)) ∈
      Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.continuousOn_iff.1 hcont ((n : ℝ) - 1, 1 / 2) hmem0 m hm0
  let η : ℝ := min (min (r₀ / 2) (1 / 4)) (min (1 / (2 * Mlt)) (1 / 2))
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by norm_num))
  have hη_r0 : η < r₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hη_quarter : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_Mlt : η ≤ 1 / (2 * Mlt) := (min_le_right _ _).trans (min_le_left _ _)
  let ρ : ℝ := min (r₀ / 2) (min (1 / 4) (m * η / (2 * Mt)))
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ_r0 : ρ < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_quarter : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Mt : ρ ≤ m * η / (2 * Mt) := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := (n : ℝ) - 1 - η
  let b : ℝ := (n : ℝ) - 1 + η
  have ha_def : a = (n : ℝ) - 1 - η := rfl
  have hb_def : b = (n : ℝ) - 1 + η := rfl
  have hFlam_neg : ∀ lam ∈ Icc a b, ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), Flam n lam t ≤ -m := by
    intro lam hlam t ht
    have hlam_dist : |lam - ((n : ℝ) - 1)| < r₀ := by
      rw [abs_lt]; constructor <;> linarith [hlam.1, hlam.2, ha_def, hb_def]
    have ht_dist : |t - 1 / 2| < r₀ := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hmem : (lam, t) ∈ Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (-(4 / 5 : ℝ)) (4 / 5) := by
      refine ⟨⟨by linarith [hlam.1, ha_def], by linarith [hlam.2, hb_def]⟩,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hdist : dist (lam, t) ((n : ℝ) - 1, (1 / 2 : ℝ)) < r₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hlam_dist ht_dist
    have hval := hr₀ (lam, t) hmem hdist
    rw [Real.dist_eq] at hval
    have := (abs_lt.1 hval).2
    dsimp [m] at this ⊢
    linarith
  have hlam_lt_n : ∀ lam ∈ Icc a b, |lam| < (n : ℝ) := by
    intro lam hlam
    rw [abs_lt]; constructor <;> linarith [hlam.1, hlam.2, ha_def, hb_def]
  have hlam_le_n : ∀ lam ∈ Icc a b, |lam| ≤ (n : ℝ) := fun lam hlam => (hlam_lt_n lam hlam).le
  have ht_le : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), |t| ≤ 4 / 5 := by
    intro t ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have ht_lt : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), |t| < 4 / 5 := by
    intro t ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hex : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), ∃ lam ∈ Icc a b, F n lam t = 0 := by
    intro t ht
    have hF0 : F n ((n : ℝ) - 1) (1 / 2) = 0 := by rw [F_at_base hn]; norm_num
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) := ⟨by linarith, by linarith⟩
    have hbase_mem : (n : ℝ) - 1 ∈ Icc a b := ⟨by linarith [ha_def], by linarith [hb_def]⟩
    have ha_mem : a ∈ Icc a b := ⟨le_refl a, by linarith [ha_def, hb_def]⟩
    have hb_mem : b ∈ Icc a b := ⟨by linarith [ha_def, hb_def], le_refl b⟩
    have hFa_half : m * η ≤ F n a (1 / 2) := by
      have h := sub_le_of_hasDerivAt_le_neg (f := fun lam => F n lam (1 / 2))
        (f' := fun lam => Flam n lam (1 / 2)) (a := a) (b := b) (m := m)
        (fun lam hlam => hasDerivAt_F_lam hn (hlam_lt_n lam hlam) (by norm_num))
        (fun lam hlam => hFlam_neg lam hlam (1 / 2) hhalf_mem)
        ha_mem hbase_mem (by linarith [ha_def])
      rw [hF0] at h
      linarith [h, ha_def]
    have hFb_half : F n b (1 / 2) ≤ -(m * η) := by
      have h := sub_le_of_hasDerivAt_le_neg (f := fun lam => F n lam (1 / 2))
        (f' := fun lam => Flam n lam (1 / 2)) (a := a) (b := b) (m := m)
        (fun lam hlam => hasDerivAt_F_lam hn (hlam_lt_n lam hlam) (by norm_num))
        (fun lam hlam => hFlam_neg lam hlam (1 / 2) hhalf_mem)
        hbase_mem hb_mem (by linarith [hb_def])
      rw [hF0] at h
      linarith [h, hb_def]
    have hMtρ : Mt * |t - 1 / 2| ≤ m * η / 2 := by
      have ht_d : |t - 1 / 2| ≤ ρ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : Mt * |t - 1 / 2| ≤ Mt * ρ := mul_le_mul_of_nonneg_left ht_d hMt0.le
      have h2 : Mt * ρ ≤ Mt * (m * η / (2 * Mt)) := mul_le_mul_of_nonneg_left hρ_Mt hMt0.le
      have h3 : Mt * (m * η / (2 * Mt)) = m * η / 2 := by field_simp [hMt0.ne']
      linarith
    have hFa_diff : |F n a t - F n a (1 / 2)| ≤ Mt * |t - 1 / 2| :=
      abs_sub_le_of_hasDerivAt_le hMt0.le
        (fun s hs => hasDerivAt_F_t hn (hlam_le_n a ha_mem) (ht_lt s hs))
        (fun s hs => (hbd a s (hlam_le_n a ha_mem) (ht_le s hs)).2.1)
        ht hhalf_mem
    have hFb_diff : |F n b t - F n b (1 / 2)| ≤ Mt * |t - 1 / 2| :=
      abs_sub_le_of_hasDerivAt_le hMt0.le
        (fun s hs => hasDerivAt_F_t hn (hlam_le_n b hb_mem) (ht_lt s hs))
        (fun s hs => (hbd b s (hlam_le_n b hb_mem) (ht_le s hs)).2.1)
        ht hhalf_mem
    have hmη : 0 < m * η := mul_pos hm0 hη0
    have hFa_pos : 0 ≤ F n a t := by
      have := (abs_le.1 hFa_diff).1
      linarith
    have hFb_neg : F n b t ≤ 0 := by
      have := (abs_le.1 hFb_diff).2
      linarith
    have hcont_lam : ContinuousOn (fun lam => F n lam t) (Icc a b) := fun lam hlam =>
      (hasDerivAt_F_lam hn (hlam_lt_n lam hlam) (ht_le t ht)).continuousAt.continuousWithinAt
    have hab : a ≤ b := by linarith [ha_def, hb_def]
    exact intermediate_value_Icc' hab hcont_lam ⟨hFb_neg, hFa_pos⟩
  let lamStar : ℝ → ℝ := fun t =>
    if ht : t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) then Classical.choose (hex t ht) else (n : ℝ) - 1
  have hlamStar_mem : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), lamStar t ∈ Icc a b := by
    intro t ht
    simp only [lamStar, dif_pos ht]
    exact (Classical.choose_spec (hex t ht)).1
  have hlamStar_zero : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), F n (lamStar t) t = 0 := by
    intro t ht
    simp only [lamStar, dif_pos ht]
    exact (Classical.choose_spec (hex t ht)).2
  have hlamStar_half : lamStar (1 / 2) = (n : ℝ) - 1 := by
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) := ⟨by linarith, by linarith⟩
    have hbase_mem : (n : ℝ) - 1 ∈ Icc a b := ⟨by linarith [ha_def], by linarith [hb_def]⟩
    have h1 := mul_abs_sub_le_of_hasDerivAt_le_neg hm0
      (fun lam hlam => hasDerivAt_F_lam hn (hlam_lt_n lam hlam) (by norm_num))
      (fun lam hlam => hFlam_neg lam hlam (1 / 2) hhalf_mem)
      (hlamStar_mem (1 / 2) hhalf_mem) hbase_mem
    have hF0 : F n ((n : ℝ) - 1) (1 / 2) = 0 := by rw [F_at_base hn]; norm_num
    rw [hlamStar_zero (1 / 2) hhalf_mem, hF0, sub_self, abs_zero] at h1
    have h0 : |lamStar (1 / 2) - ((n : ℝ) - 1)| = 0 :=
      le_antisymm (by nlinarith [abs_nonneg (lamStar (1 / 2) - ((n : ℝ) - 1))]) (abs_nonneg _)
    linarith [abs_eq_zero.1 h0]
  have hlamStar_lip : ∀ t₁ ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), ∀ t₂ ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ),
      |lamStar t₁ - lamStar t₂| ≤ (Mt / m) * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have h1 := mul_abs_sub_le_of_hasDerivAt_le_neg hm0
      (fun lam hlam => hasDerivAt_F_lam hn (hlam_lt_n lam hlam) (ht_le t₁ ht₁))
      (fun lam hlam => hFlam_neg lam hlam t₁ ht₁)
      (hlamStar_mem t₁ ht₁) (hlamStar_mem t₂ ht₂)
    have h2 := abs_sub_le_of_hasDerivAt_le hMt0.le
      (fun s hs => hasDerivAt_F_t hn (hlam_le_n (lamStar t₂) (hlamStar_mem t₂ ht₂)) (ht_lt s hs))
      (fun s hs => (hbd (lamStar t₂) s (hlam_le_n (lamStar t₂) (hlamStar_mem t₂ ht₂)) (ht_le s hs)).2.1)
      ht₁ ht₂
    have heq : |F n (lamStar t₁) t₁ - F n (lamStar t₂) t₁| = |F n (lamStar t₂) t₁ - F n (lamStar t₂) t₂| := by
      rw [hlamStar_zero t₁ ht₁, hlamStar_zero t₂ ht₂, zero_sub, sub_zero, abs_neg]
    rw [heq] at h1
    have h3 : m * |lamStar t₁ - lamStar t₂| ≤ Mt * |t₁ - t₂| := h1.trans h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  refine ⟨ρ, η, Mt / m, MF, Mt, Ml, hρ0, hρ_quarter, hη0, hη_quarter, div_pos hMt0 hm0,
    hMF0, hMt0, hMl0, lamStar, hlamStar_half, ?_, hlamStar_lip, fun lam t hlam ht => ?_⟩
  · intro t ht
    have hm_ab := hlamStar_mem t ht
    have hdiff : |lamStar t - ((n : ℝ) - 1)| ≤ η := by
      rw [abs_le]; constructor <;> linarith [hm_ab.1, hm_ab.2, ha_def, hb_def]
    refine ⟨hdiff, by linarith [hm_ab.1, ha_def], ?_, hlamStar_zero t ht, ?_⟩
    · rw [abs_le]; constructor <;> linarith [hm_ab.1, hm_ab.2, ha_def, hb_def]
    · intro s hs
      have hs45 : |s| ≤ 4 / 5 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hbase_mem : (n : ℝ) - 1 ∈ Icc a b := ⟨by linarith [ha_def], by linarith [hb_def]⟩
      have hFt_lip := abs_sub_le_of_hasDerivAt_le hMlt0.le
        (fun lam hlam => hasDerivAt_Ft_lam hn (hlam_lt_n lam hlam) hs45)
        (fun lam hlam => (hbd lam s (hlam_le_n lam hlam) hs45).2.2.2)
        hm_ab hbase_mem
      rw [Ft_at_base hn s] at hFt_lip
      have hMlt_eta : Mlt * |lamStar t - ((n : ℝ) - 1)| ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hdiff hMlt0.le
        have h2 := mul_le_mul_of_nonneg_left hη_Mlt hMlt0.le
        have h3 : Mlt * (1 / (2 * Mlt)) = 1 / 2 := by field_simp [hMlt0.ne']
        linarith
      have := (abs_le.1 hFt_lip).2
      linarith
  · exact ⟨(hbd lam t hlam ht).1, (hbd lam t hlam ht).2.1, (hbd lam t hlam ht).2.2.1⟩

/-!
### Section 5: Smooth cutoff, normalization, and `IsFirstProfile`
-/

lemma equatorArea_pos {n : ℕ} (hn : 2 ≤ n) : 0 < equatorArea n := by
  unfold equatorArea
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by linarith
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos ha)

noncomputable def cutoffBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1, 5 / 4, by norm_num, by norm_num⟩

lemma cutoffBump_eq_one {x : ℝ} (hx1 : -(1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 3 / 2) :
    cutoffBump x = 1 := by
  refine cutoffBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - 1 / 2| ≤ 1
  rw [abs_le]
  constructor <;> linarith

lemma contDiff_cutoff_F {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : |lam| ≤ (n : ℝ)) :
    ContDiff ℝ ∞ (fun x : ℝ => cutoffBump x * F n lam ((1 - x) / 2)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (-(4 / 5 : ℝ)) 2
  · have hlin : ContDiff ℝ ∞ (fun y : ℝ => (1 - y) / 2) :=
      (contDiff_const.sub contDiff_id).div_const 2
    have hmaps : MapsTo (fun y : ℝ => (1 - y) / 2) (Ioo (-(4 / 5 : ℝ)) 2) (Ioo (-(9 / 10 : ℝ)) (9 / 10)) := by
      intro y hy
      constructor <;> linarith [hy.1, hy.2]
    have hcomp : ContDiffOn ℝ ∞ (fun y : ℝ => F n lam ((1 - y) / 2)) (Ioo (-(4 / 5 : ℝ)) 2) :=
      (contDiffOn_F hn hlam).comp hlin.contDiffOn hmaps
    exact (cutoffBump.contDiff.contDiffAt).mul (hcomp.contDiffAt (isOpen_Ioo.mem_nhds hx))
  · have hx_out : x ∈ (Metric.closedBall (1 / 2 : ℝ) (5 / 4))ᶜ := by
      intro hmem
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
      exact hx ⟨by linarith, by linarith⟩
    have hev : (fun y : ℝ => cutoffBump y * F n lam ((1 - y) / 2)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_out] with y hy
      have hnsupp : y ∉ Function.support cutoffBump := by
        rw [cutoffBump.support_eq]
        intro hball
        exact hy (Metric.ball_subset_closedBall hball)
      rw [Function.notMem_support.1 hnsupp, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

lemma cos_mem_cutoff_of_mem_Icc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / 3) :
    -(1 / 2 : ℝ) ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
  refine ⟨?_, Real.cos_le_one θ⟩
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hrew : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [← hcos_2pi3]
  exact Real.antitoneOn_cos ⟨hθ0, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ1

lemma radialWeight_nonneg_of_mem_Icc {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    0 ≤ radialWeight n θ :=
  pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h0, h1⟩) (n - 2)

lemma radialWeight_le_one {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    radialWeight n θ ≤ 1 :=
  pow_le_one₀ (Real.sin_nonneg_of_mem_Icc ⟨h0, h1⟩) (Real.sin_le_one θ)

lemma inv_sqrt_sub_bound {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ (1 / (2 * c * Real.sqrt c)) * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsx_ge : Real.sqrt c ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsy_ge : Real.sqrt c ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
  have halg : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have h1 : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = y - x := by
      rw [Real.sq_sqrt hy0.le, Real.sq_sqrt hx0.le]
    have hden : Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) ≠ 0 := by positivity
    field_simp [hsx.ne', hsy.ne', hden]
    nlinarith [h1]
  rw [halg, abs_div, abs_sub_comm y x]
  have hden_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  rw [abs_of_pos hden_pos]
  have hden_ge : 2 * c * Real.sqrt c ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have hprod : c ≤ Real.sqrt x * Real.sqrt y := by
      have := mul_le_mul hsx_ge hsy_ge hsc.le hsx.le
      rwa [Real.mul_self_sqrt hc.le] at this
    have hsum : 2 * Real.sqrt c ≤ Real.sqrt x + Real.sqrt y := by linarith
    have := mul_le_mul hprod hsum (by positivity) (by positivity)
    linarith
  have hinv := inv_anti₀ (by positivity : 0 < 2 * c * Real.sqrt c) hden_ge
  rw [div_eq_mul_inv, one_div, mul_comm (2 * c * Real.sqrt c)⁻¹]
  exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)

/-!
### Section 6: Final construction of `q L`, verification of `IsFirstProfile`, and `L^2` Lipschitz bound
-/

theorem main_proof :
    ∀ n : ℕ, 2 ≤ n → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∃ q : ℝ → ℝ → ℝ,
      (∀ L : ℝ, |L| < δ → IsFirstProfile n (aperture L) (q L)) ∧
      ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ →
        Real.sqrt (squaredSurfaceNorm n Real.pi (fun θ =>
          zeroExtend (aperture L₁) (q L₁) θ - zeroExtend (aperture L₂) (q L₂) θ)) ≤
            C * |L₁ - L₂| := by
  intro n hn
  obtain ⟨ρ, η, C_lam, MF, Mt, Ml, hρ0, hρ_q, hη0, hη_q, hClam0, hMF0, hMt0, hMl0,
    lamStar, hlamStar_half, hlamStar_prop, hlamStar_lip, hbd⟩ := exists_implicit_branch hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- Map L ↦ t_cap L = (1 - cos (aperture L)) / 2
  let tCap : ℝ → ℝ := fun L => (1 - Real.cos (aperture L)) / 2
  have hap_lip : ∀ L₁ L₂ : ℝ, |aperture L₁ - aperture L₂| ≤ |L₁ - L₂| := by
    intro L₁ L₂
    unfold aperture
    rw [show Real.pi / 2 - Real.arctan L₁ - (Real.pi / 2 - Real.arctan L₂) =
        -(Real.arctan L₁ - Real.arctan L₂) by ring, abs_neg]
    exact abs_arctan_sub_le L₁ L₂
  have hap0 : aperture 0 = Real.pi / 2 := by unfold aperture; simp
  have htCap0 : tCap 0 = 1 / 2 := by dsimp [tCap]; rw [hap0, Real.cos_pi_div_two]; norm_num
  have htCap_lip : ∀ L₁ L₂ : ℝ, |tCap L₁ - tCap L₂| ≤ (1 / 2 : ℝ) * |L₁ - L₂| := by
    intro L₁ L₂
    dsimp [tCap]
    rw [show (1 - Real.cos (aperture L₁)) / 2 - (1 - Real.cos (aperture L₂)) / 2 =
        -(Real.cos (aperture L₁) - Real.cos (aperture L₂)) / 2 by ring,
      abs_div, abs_neg, abs_two]
    have h1 := (abs_cos_sub_le (aperture L₁) (aperture L₂)).trans (hap_lip L₁ L₂)
    linarith
  let δ₁ : ℝ := min (1 / 2 : ℝ) ρ
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) hρ0
  have hap_range : ∀ L : ℝ, |L| < δ₁ → Real.pi / 3 < aperture L ∧ aperture L < 2 * Real.pi / 3 := by
    intro L hL
    have h1 : |aperture L - Real.pi / 2| ≤ |L| := by
      simpa [hap0] using hap_lip L 0
    have hL_half : |L| < 1 / 2 := lt_of_lt_of_le hL (min_le_left _ _)
    have h2 : |aperture L - Real.pi / 2| < Real.pi / 6 := by linarith
    rw [abs_lt] at h2
    constructor <;> linarith
  have htCap_mem : ∀ L : ℝ, |L| < δ₁ → tCap L ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) := by
    intro L hL
    have h1 : |tCap L - 1 / 2| ≤ (1 / 2 : ℝ) * |L| := by
      simpa [htCap0] using htCap_lip L 0
    have hLρ : |L| < ρ := lt_of_lt_of_le hL (min_le_right _ _)
    have h2 : |tCap L - 1 / 2| ≤ ρ := by linarith
    exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  let lamL : ℝ → ℝ := fun L => lamStar (tCap L)
  have hlamL_lip : ∀ L₁ L₂ : ℝ, |L₁| < δ₁ → |L₂| < δ₁ →
      |lamL L₁ - lamL L₂| ≤ (C_lam / 2) * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂
    have h1 := hlamStar_lip (tCap L₁) (htCap_mem L₁ hL₁) (tCap L₂) (htCap_mem L₂ hL₂)
    have h2 := mul_le_mul_of_nonneg_left (htCap_lip L₁ L₂) hClam0.le
    linarith
  let uRaw : ℝ → ℝ → ℝ := fun L θ => F n (lamL L) ((1 - Real.cos θ) / 2)
  have huRaw_lip : ∀ L₁ L₂ : ℝ, |L₁| < δ₁ → |L₂| < δ₁ →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi / 3 →
        |uRaw L₁ θ - uRaw L₂ θ| ≤ (Ml * C_lam / 2) * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂ θ hθ0 hθ1
    have hcos := cos_mem_cutoff_of_mem_Icc hθ0 hθ1
    have ht45 : |(1 - Real.cos θ) / 2| ≤ 4 / 5 := by
      rw [abs_le]; constructor <;> linarith [hcos.1, hcos.2]
    let aL := min (lamL L₁) (lamL L₂)
    let bL := max (lamL L₁) (lamL L₂)
    have hmem_lt : ∀ lam ∈ Icc aL bL, |lam| < (n : ℝ) := by
      intro lam hlam
      have h1 := (hlamStar_prop (tCap L₁) (htCap_mem L₁ hL₁)).2.2.1
      have h2 := (hlamStar_prop (tCap L₂) (htCap_mem L₂ hL₂)).2.2.1
      rw [abs_le] at h1 h2
      rw [abs_lt]
      have ha : -((n : ℝ) - 3 / 4) ≤ aL := le_min h1.1 h2.1
      have hb : bL ≤ (n : ℝ) - 3 / 4 := max_le h1.2 h2.2
      constructor <;> linarith [hlam.1, hlam.2]
    have hmv := abs_sub_le_of_hasDerivAt_le (a := aL) (b := bL) hMl0.le
      (fun lam hlam => hasDerivAt_F_lam hn (hmem_lt lam hlam) ht45)
      (fun lam hlam => (hbd lam ((1 - Real.cos θ) / 2) (hmem_lt lam hlam).le ht45).2.2)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hl := mul_le_mul_of_nonneg_left (hlamL_lip L₁ L₂ hL₁ hL₂) hMl0.le
    dsimp [uRaw]
    linarith
  have huRaw_bound : ∀ L : ℝ, |L| < δ₁ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi / 3 →
      |uRaw L θ| ≤ MF := by
    intro L hL θ hθ0 hθ1
    have hcos := cos_mem_cutoff_of_mem_Icc hθ0 hθ1
    have ht45 : |(1 - Real.cos θ) / 2| ≤ 4 / 5 := by
      rw [abs_le]; constructor <;> linarith [hcos.1, hcos.2]
    have hlam_le : |lamL L| ≤ (n : ℝ) := by
      have := (hlamStar_prop (tCap L) (htCap_mem L hL)).2.2.1
      linarith
    exact (hbd (lamL L) ((1 - Real.cos θ) / 2) hlam_le ht45).1
  have huRaw_cont : ∀ L : ℝ, |L| < δ₁ → ContinuousOn (uRaw L) (Icc 0 (2 * Real.pi / 3)) := by
    intro L hL
    have hlam_le : |lamL L| ≤ (n : ℝ) := by
      have := (hlamStar_prop (tCap L) (htCap_mem L hL)).2.2.1
      linarith
    have hFcont : ContinuousOn (fun t => F n (lamL L) t) (Ioo (-(9 / 10 : ℝ)) (9 / 10)) :=
      (contDiffOn_F hn hlam_le).continuousOn
    refine hFcont.comp (((continuous_const.sub Real.continuous_cos).div_const 2).continuousOn) ?_
    intro θ hθ
    have hcos := cos_mem_cutoff_of_mem_Icc hθ.1 hθ.2
    constructor <;> linarith [hcos.1, hcos.2]
  -- Unnormalized radial integral J(L)
  let J : ℝ → ℝ := fun L => ∫ θ in Ioc (0 : ℝ) (aperture L), (uRaw L θ) ^ 2 * radialWeight n θ
  have hJ0_pos : 0 < J 0 := by
    have hIoc : J 0 = ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ (n - 2) := by
      dsimp [J]
      rw [hap0, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [uRaw, lamL, radialWeight]
      rw [htCap0, hlamStar_half, F_at_base hn]
      ring
    rw [hIoc]
    refine intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2)
      ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow (n - 2))).continuousOn
      (fun θ hθ => by
        have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
        positivity)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        positivity⟩
  let Cu : ℝ := Ml * C_lam / 2
  have hCu0 : 0 < Cu := by dsimp [Cu]; positivity
  let CJ : ℝ := Real.pi * (2 * MF * Cu) + MF ^ 2
  have hCJ0 : 0 < CJ := by dsimp [CJ]; positivity
  have hJ_lip_ordered : ∀ L₁ L₂ : ℝ, |L₁| < δ₁ → |L₂| < δ₁ → aperture L₁ ≤ aperture L₂ →
      |J L₂ - J L₁| ≤ CJ * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂ hle
    have hr1 := hap_range L₁ hL₁
    have hr2 := hap_range L₂ hL₂
    have hα1_pos : 0 ≤ aperture L₁ := by linarith [Real.pi_pos]
    have hα2_pos : 0 ≤ aperture L₂ := by linarith [Real.pi_pos]
    have hJ1 : J L₁ = ∫ θ in (0 : ℝ)..(aperture L₁), (uRaw L₁ θ) ^ 2 * radialWeight n θ :=
      (intervalIntegral.integral_of_le hα1_pos).symm
    have hJ2 : J L₂ = ∫ θ in (0 : ℝ)..(aperture L₂), (uRaw L₂ θ) ^ 2 * radialWeight n θ :=
      (intervalIntegral.integral_of_le hα2_pos).symm
    have hint1 : IntervalIntegrable (fun θ => (uRaw L₁ θ) ^ 2 * radialWeight n θ) volume 0 (aperture L₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hα1_pos]
      exact (((huRaw_cont L₁ hL₁).mono (Icc_subset_Icc_right hr1.2.le)).pow 2).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn
    have hint2a : IntervalIntegrable (fun θ => (uRaw L₂ θ) ^ 2 * radialWeight n θ) volume 0 (aperture L₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hα1_pos]
      exact (((huRaw_cont L₂ hL₂).mono (Icc_subset_Icc_right hr1.2.le)).pow 2).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn
    have hint2b : IntervalIntegrable (fun θ => (uRaw L₂ θ) ^ 2 * radialWeight n θ) volume (aperture L₁) (aperture L₂) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]
      exact (((huRaw_cont L₂ hL₂).mono (fun θ hθ => ⟨le_trans hα1_pos hθ.1, le_trans hθ.2 hr2.2.le⟩)).pow 2).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn
    have hsplit : J L₂ - J L₁ =
        (∫ θ in (0 : ℝ)..(aperture L₁), ((uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2) * radialWeight n θ) +
        (∫ θ in (aperture L₁)..(aperture L₂), (uRaw L₂ θ) ^ 2 * radialWeight n θ) := by
      rw [hJ1, hJ2, ← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b]
      have hsub := intervalIntegral.integral_sub hint2a hint1
      have heq : (∫ θ in (0 : ℝ)..(aperture L₁), ((uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2) * radialWeight n θ) =
          ∫ θ in (0 : ℝ)..(aperture L₁),
            ((uRaw L₂ θ) ^ 2 * radialWeight n θ - (uRaw L₁ θ) ^ 2 * radialWeight n θ) :=
        intervalIntegral.integral_congr fun θ _ => by ring
      rw [heq, hsub]
      ring
    have hterm1 : |∫ θ in (0 : ℝ)..(aperture L₁), ((uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2) * radialWeight n θ| ≤
        (2 * MF * Cu * |L₁ - L₂|) * |aperture L₁ - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hα1_pos] at hθ
      have hθ_le : θ ≤ 2 * Real.pi / 3 := le_trans hθ.2 hr1.2.le
      have hθ_pi : θ ≤ Real.pi := by linarith [Real.pi_pos]
      have hsq : |(uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2| ≤ 2 * MF * Cu * |L₁ - L₂| := by
        rw [show (uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2 = (uRaw L₂ θ - uRaw L₁ θ) * (uRaw L₂ θ + uRaw L₁ θ) by ring,
          abs_mul, abs_sub_comm (uRaw L₂ θ) (uRaw L₁ θ)]
        have h1 : |uRaw L₁ θ - uRaw L₂ θ| ≤ Cu * |L₁ - L₂| := huRaw_lip L₁ L₂ hL₁ hL₂ θ hθ.1.le hθ_le
        have h2 : |uRaw L₂ θ + uRaw L₁ θ| ≤ 2 * MF := by
          calc |uRaw L₂ θ + uRaw L₁ θ|
              ≤ |uRaw L₂ θ| + |uRaw L₁ θ| := abs_add_le _ _
            _ ≤ MF + MF := add_le_add (huRaw_bound L₂ hL₂ θ hθ.1.le hθ_le) (huRaw_bound L₁ hL₁ θ hθ.1.le hθ_le)
            _ = 2 * MF := by ring
        have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
      rw [abs_mul, abs_of_nonneg (radialWeight_nonneg_of_mem_Icc hθ.1.le hθ_pi)]
      calc |(uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2| * radialWeight n θ
          ≤ (2 * MF * Cu * |L₁ - L₂|) * 1 :=
            mul_le_mul hsq (radialWeight_le_one hθ.1.le hθ_pi)
              (radialWeight_nonneg_of_mem_Icc hθ.1.le hθ_pi) (by positivity)
        _ = 2 * MF * Cu * |L₁ - L₂| := mul_one _
    have hterm2 : |∫ θ in (aperture L₁)..(aperture L₂), (uRaw L₂ θ) ^ 2 * radialWeight n θ| ≤
        MF ^ 2 * |aperture L₂ - aperture L₁| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hle] at hθ
      have hθ0 : 0 ≤ θ := le_trans hα1_pos hθ.1.le
      have hθ_le : θ ≤ 2 * Real.pi / 3 := le_trans hθ.2 hr2.2.le
      have hθ_pi : θ ≤ Real.pi := by linarith [Real.pi_pos]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (radialWeight_nonneg_of_mem_Icc hθ0 hθ_pi)]
      have hu2 : (uRaw L₂ θ) ^ 2 ≤ MF ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (huRaw_bound L₂ hL₂ θ hθ0 hθ_le) 2
      calc (uRaw L₂ θ) ^ 2 * radialWeight n θ
          ≤ MF ^ 2 * 1 :=
            mul_le_mul hu2 (radialWeight_le_one hθ0 hθ_pi)
              (radialWeight_nonneg_of_mem_Icc hθ0 hθ_pi) (by positivity)
        _ = MF ^ 2 := mul_one _
    have hα1_abs : |aperture L₁ - 0| ≤ Real.pi := by
      rw [sub_zero, abs_of_nonneg hα1_pos]; linarith [Real.pi_pos]
    have hα_diff : |aperture L₂ - aperture L₁| ≤ |L₁ - L₂| := by
      rw [abs_sub_comm]; exact hap_lip L₁ L₂
    rw [hsplit]
    calc |(∫ θ in (0 : ℝ)..(aperture L₁), ((uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2) * radialWeight n θ) +
          (∫ θ in (aperture L₁)..(aperture L₂), (uRaw L₂ θ) ^ 2 * radialWeight n θ)|
        ≤ |∫ θ in (0 : ℝ)..(aperture L₁), ((uRaw L₂ θ) ^ 2 - (uRaw L₁ θ) ^ 2) * radialWeight n θ| +
          |∫ θ in (aperture L₁)..(aperture L₂), (uRaw L₂ θ) ^ 2 * radialWeight n θ| := abs_add_le _ _
      _ ≤ (2 * MF * Cu * |L₁ - L₂|) * |aperture L₁ - 0| + MF ^ 2 * |aperture L₂ - aperture L₁| :=
          add_le_add hterm1 hterm2
      _ ≤ (2 * MF * Cu * |L₁ - L₂|) * Real.pi + MF ^ 2 * |L₁ - L₂| :=
          add_le_add (mul_le_mul_of_nonneg_left hα1_abs (by positivity))
            (mul_le_mul_of_nonneg_left hα_diff (by positivity))
      _ = CJ * |L₁ - L₂| := by dsimp [CJ]; ring
  have hJ_lip : ∀ L₁ L₂ : ℝ, |L₁| < δ₁ → |L₂| < δ₁ → |J L₁ - J L₂| ≤ CJ * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂
    rcases le_total (aperture L₁) (aperture L₂) with hle | hle
    · rw [abs_sub_comm]; exact hJ_lip_ordered L₁ L₂ hL₁ hL₂ hle
    · rw [abs_sub_comm L₁ L₂]; exact hJ_lip_ordered L₂ L₁ hL₂ hL₁ hle
  -- Shrink δ so that J(L) ≥ J(0)/2 > 0
  let δ : ℝ := min δ₁ (J 0 / (2 * CJ))
  have hδ0 : 0 < δ := lt_min hδ₁0 (by positivity)
  have hδ_le : δ ≤ δ₁ := min_le_left _ _
  have hJ_lower : ∀ L : ℝ, |L| < δ → J 0 / 2 ≤ J L := by
    intro L hL
    have hL1 : |L| < δ₁ := lt_of_lt_of_le hL hδ_le
    have h1 : |J L - J 0| ≤ CJ * |L - 0| := hJ_lip L 0 hL1 (by simpa using hδ₁0)
    rw [sub_zero] at h1
    have hL2 : |L| < J 0 / (2 * CJ) := lt_of_lt_of_le hL (min_le_right _ _)
    have h2 : CJ * |L| ≤ J 0 / 2 := by
      have := mul_le_mul_of_nonneg_left hL2.le hCJ0.le
      have heq : CJ * (J 0 / (2 * CJ)) = J 0 / 2 := by field_simp [hCJ0.ne']
      linarith
    linarith [(abs_le.1 h1).1]
  have hA0 : 0 < equatorArea n := equatorArea_pos hn
  let N : ℝ → ℝ := fun L => equatorArea n * J L
  let c₀ : ℝ := equatorArea n * (J 0 / 2)
  have hc₀0 : 0 < c₀ := by dsimp [c₀]; positivity
  have hN_lower : ∀ L : ℝ, |L| < δ → c₀ ≤ N L := fun L hL =>
    mul_le_mul_of_nonneg_left (hJ_lower L hL) hA0.le
  have hN_lip : ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ →
      |N L₁ - N L₂| ≤ (equatorArea n * CJ) * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂
    dsimp [N]
    rw [← mul_sub, abs_mul, abs_of_pos hA0]
    have := mul_le_mul_of_nonneg_left (hJ_lip L₁ L₂ (lt_of_lt_of_le hL₁ hδ_le) (lt_of_lt_of_le hL₂ hδ_le)) hA0.le
    linarith
  let s : ℝ → ℝ := fun L => (Real.sqrt (N L))⁻¹
  let Smax : ℝ := (Real.sqrt c₀)⁻¹
  have hSmax0 : 0 < Smax := inv_pos.2 (Real.sqrt_pos.2 hc₀0)
  let Cs : ℝ := (1 / (2 * c₀ * Real.sqrt c₀)) * (equatorArea n * CJ)
  have hCs0 : 0 < Cs := by dsimp [Cs]; positivity
  have hs_pos : ∀ L : ℝ, |L| < δ → 0 < s L := fun L hL =>
    inv_pos.2 (Real.sqrt_pos.2 (lt_of_lt_of_le hc₀0 (hN_lower L hL)))
  have hs_le : ∀ L : ℝ, |L| < δ → s L ≤ Smax := fun L hL =>
    inv_anti₀ (Real.sqrt_pos.2 hc₀0) (Real.sqrt_le_sqrt (hN_lower L hL))
  have hs_lip : ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ → |s L₁ - s L₂| ≤ Cs * |L₁ - L₂| := by
    intro L₁ L₂ hL₁ hL₂
    have h1 := inv_sqrt_sub_bound hc₀0 (hN_lower L₁ hL₁) (hN_lower L₂ hL₂)
    have h2 := mul_le_mul_of_nonneg_left (hN_lip L₁ L₂ hL₁ hL₂) (by positivity : (0 : ℝ) ≤ 1 / (2 * c₀ * Real.sqrt c₀))
    dsimp [s, Cs]
    linarith
  -- Define the normalized smooth profile q L
  let q : ℝ → ℝ → ℝ := fun L x => s L * (cutoffBump x * F n (lamL L) ((1 - x) / 2))
  have hq_eq_raw : ∀ L : ℝ, |L| < δ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi / 3 →
      q L (Real.cos θ) = s L * uRaw L θ := by
    intro L _ θ hθ0 hθ1
    have hcos := cos_mem_cutoff_of_mem_Icc hθ0 hθ1
    dsimp [q, uRaw]
    rw [cutoffBump_eq_one hcos.1 (by linarith [hcos.2]), one_mul]
  -- Pointwise Lipschitz constant for zero-extended profiles
  let Cpt : ℝ := max (Cs * MF + Smax * Cu) (Smax * Mt / 2)
  have hCpt0 : 0 < Cpt := lt_of_lt_of_le (by positivity : 0 < Smax * Mt / 2) (le_max_right _ _)
  let C : ℝ := Real.sqrt (equatorArea n * Real.pi) * Cpt
  have hC0 : 0 < C := mul_pos (Real.sqrt_pos.2 (mul_pos hA0 Real.pi_pos)) hCpt0
  refine ⟨δ, C, hδ0, hC0, q, ?_, ?_⟩
  · -- Part 1: IsFirstProfile n (aperture L) (q L) for every |L| < δ
    intro L hL
    have hL1 : |L| < δ₁ := lt_of_lt_of_le hL hδ_le
    have hr := hap_range L hL1
    have hlp := hlamStar_prop (tCap L) (htCap_mem L hL1)
    have hlam_le : |lamL L| ≤ (n : ℝ) := by dsimp [lamL]; linarith [hlp.2.2.1]
    refine ⟨?_, ?_, ?_, ?_, lamL L, hlp.2.1, ?_⟩
    · -- ContDiff ℝ ∞ (q L)
      exact contDiff_const.mul (contDiff_cutoff_F hn hlam_le)
    · -- q L (cos (aperture L)) = 0
      dsimp only
      rw [hq_eq_raw L hL (aperture L) (by linarith [Real.pi_pos]) hr.2.le]
      dsimp [uRaw, lamL]
      rw [show (1 - Real.cos (aperture L)) / 2 = tCap L from rfl, hlp.2.2.2.1, mul_zero]
    · -- Positivity on Ico 0 (aperture L)
      intro θ hθ
      dsimp only
      rw [hq_eq_raw L hL θ hθ.1 (le_trans hθ.2.le hr.2.le)]
      have hcos_lt : Real.cos (aperture L) < Real.cos θ :=
        Real.strictAntiOn_cos ⟨hθ.1, by linarith [hθ.2, hr.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [hr.2, Real.pi_pos]⟩ hθ.2
      have ht_lt : (1 - Real.cos θ) / 2 < tCap L := by dsimp [tCap]; linarith
      have ht_mem : (1 - Real.cos θ) / 2 ∈ Icc (0 : ℝ) (3 / 4) := by
        have hcos := cos_mem_cutoff_of_mem_Icc hθ.1 (le_trans hθ.2.le hr.2.le)
        constructor <;> linarith [hcos.1, hcos.2]
      have htCap_mem34 : tCap L ∈ Icc (0 : ℝ) (3 / 4) := by
        have hcos := cos_mem_cutoff_of_mem_Icc (by linarith [Real.pi_pos]) hr.2.le
        dsimp [tCap]; constructor <;> linarith [hcos.1, hcos.2]
      have hdecr := sub_le_of_hasDerivAt_le_neg (f := fun t => F n (lamL L) t)
        (f' := fun t => Ft n (lamL L) t) (a := 0) (b := 3 / 4) (m := 1)
        (fun t ht => hasDerivAt_F_t hn hlam_le (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
        (fun t ht => hlp.2.2.2.2 t ht)
        ht_mem htCap_mem34 ht_lt.le
      have hFcap : F n (lamL L) (tCap L) = 0 := hlp.2.2.2.1
      have hFpos : 0 < uRaw L θ := by dsimp [uRaw]; linarith
      exact mul_pos (hs_pos L hL) hFpos
    · -- squaredSurfaceNorm n (aperture L) (fun θ => q L (cos θ)) = 1
      unfold squaredSurfaceNorm
      have hcongr : (∫ θ in Ioc (0 : ℝ) (aperture L), (q L (Real.cos θ)) ^ 2 * radialWeight n θ) =
          (s L) ^ 2 * J L := by
        dsimp [J]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        rw [hq_eq_raw L hL θ hθ.1.le (le_trans hθ.2 hr.2.le)]
        ring
      rw [hcongr]
      have hNpos : 0 < N L := lt_of_lt_of_le hc₀0 (hN_lower L hL)
      have hsq : (s L) ^ 2 = (N L)⁻¹ := by
        dsimp [s]
        rw [inv_pow, Real.sq_sqrt hNpos.le]
      calc equatorArea n * ((s L) ^ 2 * J L)
          = (s L) ^ 2 * N L := by dsimp [N]; ring
        _ = (N L)⁻¹ * N L := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
    · -- Eigenvalue ODE on Ioo 0 (aperture L)
      intro θ hθ
      have hU_nhds : Ioo (0 : ℝ) (2 * Real.pi / 3) ∈ 𝓝 θ :=
        isOpen_Ioo.mem_nhds ⟨hθ.1, lt_trans hθ.2 hr.2⟩
      have hderiv_u : ∀ y ∈ Ioo (0 : ℝ) (2 * Real.pi / 3),
          deriv (fun t => q L (Real.cos t)) y =
            s L * (Ft n (lamL L) ((1 - Real.cos y) / 2) * (Real.sin y / 2)) := by
        intro y hy
        have hcos := cos_mem_cutoff_of_mem_Icc hy.1.le hy.2.le
        have ht_lt : |(1 - Real.cos y) / 2| < 4 / 5 := by
          rw [abs_lt]; constructor <;> linarith [hcos.1, hcos.2]
        have ht_d : HasDerivAt (fun x => (1 - Real.cos x) / 2) (Real.sin y / 2) y := by
          simpa using ((Real.hasDerivAt_cos y).const_sub 1).div_const 2
        have hraw : HasDerivAt (fun x => s L * uRaw L x)
            (s L * (Ft n (lamL L) ((1 - Real.cos y) / 2) * (Real.sin y / 2))) y := by
          have hcomp : HasDerivAt (uRaw L) (Ft n (lamL L) ((1 - Real.cos y) / 2) * (Real.sin y / 2)) y := by
            change HasDerivAt ((fun x => F n (lamL L) x) ∘ (fun x => (1 - Real.cos x) / 2)) _ y
            exact (hasDerivAt_F_t hn hlam_le ht_lt).comp y ht_d
          exact hcomp.const_mul (s L)
        have hev : (fun t => q L (Real.cos t)) =ᶠ[𝓝 y] (fun t => s L * uRaw L t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
          exact hq_eq_raw L hL t ht.1.le ht.2.le
        exact (hraw.congr_of_eventuallyEq hev).deriv
      have hcosθ := cos_mem_cutoff_of_mem_Icc hθ.1.le (le_trans hθ.2.le hr.2.le)
      have ht_ltθ : |(1 - Real.cos θ) / 2| < 4 / 5 := by
        rw [abs_lt]; constructor <;> linarith [hcosθ.1, hcosθ.2]
      have hrad := radial_ode_deriv hn (hasDerivAt_F_t hn hlam_le ht_ltθ) (hasDerivAt_Ft_t hn hlam_le ht_ltθ)
      have hode := F_ode hn hlam_le ht_ltθ
      have hode_val :
          ((n : ℝ) - 1) / 2 * (1 - 2 * ((1 - Real.cos θ) / 2)) * Ft n (lamL L) ((1 - Real.cos θ) / 2) +
          ((1 - Real.cos θ) / 2) * (1 - (1 - Real.cos θ) / 2) * Ftt n (lamL L) ((1 - Real.cos θ) / 2) =
          -(lamL L * uRaw L θ) := by
        dsimp [uRaw]; linarith [hode]
      have hrad' : HasDerivAt
          (fun y => s L * (radialWeight n y * (Ft n (lamL L) ((1 - Real.cos y) / 2) * (Real.sin y / 2))))
          (s L * (radialWeight n θ * (-(lamL L * uRaw L θ)))) θ :=
        (hrad.congr_deriv (by rw [hode_val])).const_mul (s L)
      have hev2 : (fun t => radialWeight n t * deriv (fun x => q L (Real.cos x)) t) =ᶠ[𝓝 θ]
          (fun y => s L * (radialWeight n y * (Ft n (lamL L) ((1 - Real.cos y) / 2) * (Real.sin y / 2)))) := by
        filter_upwards [hU_nhds] with y hy
        rw [hderiv_u y hy]; ring
      have hd := (hrad'.congr_of_eventuallyEq hev2).deriv
      dsimp only
      rw [hd, hq_eq_raw L hL θ hθ.1.le (le_trans hθ.2.le hr.2.le)]
      ring
  · -- Part 2: L^2 Lipschitz bound for zero-extended profiles
    have hpt_ordered : ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ → aperture L₁ ≤ aperture L₂ →
        ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
          |zeroExtend (aperture L₁) (q L₁) θ - zeroExtend (aperture L₂) (q L₂) θ| ≤ Cpt * |L₁ - L₂| := by
      intro L₁ L₂ hL₁ hL₂ hle θ hθ
      have hL₁' : |L₁| < δ₁ := lt_of_lt_of_le hL₁ hδ_le
      have hL₂' : |L₂| < δ₁ := lt_of_lt_of_le hL₂ hδ_le
      have hr1 := hap_range L₁ hL₁'
      have hr2 := hap_range L₂ hL₂'
      unfold zeroExtend
      by_cases h1 : θ < aperture L₁
      · have h2 : θ < aperture L₂ := lt_of_lt_of_le h1 hle
        rw [if_pos h1, if_pos h2,
          hq_eq_raw L₁ hL₁ θ hθ.1.le (le_trans h1.le hr1.2.le),
          hq_eq_raw L₂ hL₂ θ hθ.1.le (le_trans h2.le hr2.2.le)]
        have hsplit : s L₁ * uRaw L₁ θ - s L₂ * uRaw L₂ θ =
            (s L₁ - s L₂) * uRaw L₁ θ + s L₂ * (uRaw L₁ θ - uRaw L₂ θ) := by ring
        rw [hsplit]
        have ha1 : |(s L₁ - s L₂) * uRaw L₁ θ| ≤ Cs * MF * |L₁ - L₂| := by
          rw [abs_mul]
          have := mul_le_mul (hs_lip L₁ L₂ hL₁ hL₂)
            (huRaw_bound L₁ hL₁' θ hθ.1.le (le_trans h1.le hr1.2.le)) (abs_nonneg _) (by positivity)
          linarith
        have ha2 : |s L₂ * (uRaw L₁ θ - uRaw L₂ θ)| ≤ Smax * Cu * |L₁ - L₂| := by
          rw [abs_mul, abs_of_pos (hs_pos L₂ hL₂)]
          have h1 : |uRaw L₁ θ - uRaw L₂ θ| ≤ Cu * |L₁ - L₂| :=
            huRaw_lip L₁ L₂ hL₁' hL₂' θ hθ.1.le (le_trans h2.le hr2.2.le)
          have := mul_le_mul (hs_le L₂ hL₂) h1 (abs_nonneg _) hSmax0.le
          linarith
        have hle_Cpt : Cs * MF + Smax * Cu ≤ Cpt := le_max_left _ _
        calc |(s L₁ - s L₂) * uRaw L₁ θ + s L₂ * (uRaw L₁ θ - uRaw L₂ θ)|
            ≤ |(s L₁ - s L₂) * uRaw L₁ θ| + |s L₂ * (uRaw L₁ θ - uRaw L₂ θ)| := abs_add_le _ _
          _ ≤ (Cs * MF + Smax * Cu) * |L₁ - L₂| := by linarith
          _ ≤ Cpt * |L₁ - L₂| := mul_le_mul_of_nonneg_right hle_Cpt (abs_nonneg _)
      · by_cases h2 : θ < aperture L₂
        · rw [if_neg h1, if_pos h2, zero_sub, abs_neg,
            hq_eq_raw L₂ hL₂ θ hθ.1.le (le_trans h2.le hr2.2.le),
            abs_mul, abs_of_pos (hs_pos L₂ hL₂)]
          have hlp2 := hlamStar_prop (tCap L₂) (htCap_mem L₂ hL₂')
          have hlam2_le : |lamL L₂| ≤ (n : ℝ) := by dsimp [lamL]; linarith [hlp2.2.2.1]
          have ht1_mem : (1 - Real.cos θ) / 2 ∈ Icc (0 : ℝ) (3 / 4) := by
            have hcos := cos_mem_cutoff_of_mem_Icc hθ.1.le (le_trans h2.le hr2.2.le)
            constructor <;> linarith [hcos.1, hcos.2]
          have ht2_mem : tCap L₂ ∈ Icc (0 : ℝ) (3 / 4) := by
            have hcos := cos_mem_cutoff_of_mem_Icc (by linarith [Real.pi_pos]) hr2.2.le
            dsimp [tCap]; constructor <;> linarith [hcos.1, hcos.2]
          have hmv := abs_sub_le_of_hasDerivAt_le (f := fun t => F n (lamL L₂) t)
            (f' := fun t => Ft n (lamL L₂) t) (a := 0) (b := 3 / 4) hMt0.le
            (fun t ht => hasDerivAt_F_t hn hlam2_le (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
            (fun t ht => (hbd (lamL L₂) t hlam2_le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).2.1)
            ht1_mem ht2_mem
          have hFzero : F n (lamL L₂) (tCap L₂) = 0 := hlp2.2.2.2.1
          rw [hFzero, sub_zero] at hmv
          have htdiff : |(1 - Real.cos θ) / 2 - tCap L₂| ≤ (1 / 2 : ℝ) * |L₁ - L₂| := by
            dsimp [tCap]
            rw [show (1 - Real.cos θ) / 2 - (1 - Real.cos (aperture L₂)) / 2 =
                -(Real.cos θ - Real.cos (aperture L₂)) / 2 by ring,
              abs_div, abs_neg, abs_two]
            have hcos_d := abs_cos_sub_le θ (aperture L₂)
            have hθ_d : |θ - aperture L₂| ≤ |aperture L₁ - aperture L₂| := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith [not_lt.1 h1]
            have := (hcos_d.trans hθ_d).trans (hap_lip L₁ L₂)
            linarith
          have hu_bd : |uRaw L₂ θ| ≤ (Mt / 2) * |L₁ - L₂| := by
            dsimp [uRaw]
            have := hmv.trans (mul_le_mul_of_nonneg_left htdiff hMt0.le)
            linarith
          have hle_Cpt : Smax * Mt / 2 ≤ Cpt := le_max_right _ _
          calc s L₂ * |uRaw L₂ θ|
              ≤ Smax * ((Mt / 2) * |L₁ - L₂|) :=
                mul_le_mul (hs_le L₂ hL₂) hu_bd (abs_nonneg _) hSmax0.le
            _ = (Smax * Mt / 2) * |L₁ - L₂| := by ring
            _ ≤ Cpt * |L₁ - L₂| := mul_le_mul_of_nonneg_right hle_Cpt (abs_nonneg _)
        · rw [if_neg h1, if_neg h2, sub_self, abs_zero]
          positivity
    intro L₁ L₂ hL₁ hL₂
    let D : ℝ → ℝ := fun θ => zeroExtend (aperture L₁) (q L₁) θ - zeroExtend (aperture L₂) (q L₂) θ
    have hD_pt : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, |D θ| ≤ Cpt * |L₁ - L₂| := by
      intro θ hθ
      rcases le_total (aperture L₁) (aperture L₂) with hle | hle
      · exact hpt_ordered L₁ L₂ hL₁ hL₂ hle θ hθ
      · dsimp [D]
        rw [abs_sub_comm, abs_sub_comm L₁ L₂]
        exact hpt_ordered L₂ L₁ hL₂ hL₁ hle θ hθ
    have hmeas_z : ∀ L : ℝ, |L| < δ → Measurable (zeroExtend (aperture L) (q L)) := by
      intro L hL
      have hlam_le : |lamL L| ≤ (n : ℝ) := by
        have := (hlamStar_prop (tCap L) (htCap_mem L (lt_of_lt_of_le hL hδ_le))).2.2.1
        linarith
      have hcont_q : Continuous (fun θ => q L (Real.cos θ)) :=
        ((contDiff_const.mul (contDiff_cutoff_F hn hlam_le)).continuous).comp Real.continuous_cos
      have heq : zeroExtend (aperture L) (q L) = Set.indicator (Iio (aperture L)) (fun θ => q L (Real.cos θ)) := by
        ext θ; simp [zeroExtend, Set.indicator]
      rw [heq]
      exact hcont_q.measurable.indicator measurableSet_Iio
    have hmeas_int : Measurable (fun θ => (D θ) ^ 2 * radialWeight n θ) :=
      (((hmeas_z L₁ hL₁).sub (hmeas_z L₂ hL₂)).pow_const 2).mul
        ((Real.continuous_sin.pow (n - 2)).measurable)
    let K : ℝ := (Cpt * |L₁ - L₂|) ^ 2
    have hint_const : IntegrableOn (fun _ : ℝ => K) (Ioc (0 : ℝ) Real.pi) volume :=
      integrableOn_const (by simp)
    have hint_D : IntegrableOn (fun θ => (D θ) ^ 2 * radialWeight n θ) (Ioc (0 : ℝ) Real.pi) volume := by
      refine hint_const.mono' hmeas_int.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (radialWeight_nonneg_of_mem_Icc hθ.1.le hθ.2))]
      have hD2 : (D θ) ^ 2 ≤ K := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD_pt θ hθ) 2
      calc (D θ) ^ 2 * radialWeight n θ
          ≤ K * 1 := mul_le_mul hD2 (radialWeight_le_one hθ.1.le hθ.2)
            (radialWeight_nonneg_of_mem_Icc hθ.1.le hθ.2) (sq_nonneg _)
        _ = K := mul_one K
    have hint_le : (∫ θ in Ioc (0 : ℝ) Real.pi, (D θ) ^ 2 * radialWeight n θ) ≤ Real.pi * K := by
      have hmono : (∫ θ in Ioc (0 : ℝ) Real.pi, (D θ) ^ 2 * radialWeight n θ) ≤
          ∫ _ in Ioc (0 : ℝ) Real.pi, K := by
        refine setIntegral_mono_on hint_D hint_const measurableSet_Ioc fun θ hθ => ?_
        have hD2 : (D θ) ^ 2 ≤ K := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_pt θ hθ) 2
        calc (D θ) ^ 2 * radialWeight n θ
            ≤ K * 1 := mul_le_mul hD2 (radialWeight_le_one hθ.1.le hθ.2)
              (radialWeight_nonneg_of_mem_Icc hθ.1.le hθ.2) (sq_nonneg _)
          _ = K := mul_one K
      have hconst : (∫ _ in Ioc (0 : ℝ) Real.pi, K) = Real.pi * K := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal Real.pi_pos.le]
      linarith
    have hnorm_le : squaredSurfaceNorm n Real.pi D ≤ (C * |L₁ - L₂|) ^ 2 := by
      unfold squaredSurfaceNorm
      have h1 : equatorArea n * (∫ θ in Ioc (0 : ℝ) Real.pi, (D θ) ^ 2 * radialWeight n θ) ≤
          equatorArea n * (Real.pi * K) := mul_le_mul_of_nonneg_left hint_le hA0.le
      have h2 : equatorArea n * (Real.pi * K) = (C * |L₁ - L₂|) ^ 2 := by
        dsimp [C, K]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA0.le Real.pi_pos.le)]
        ring
      linarith
    calc Real.sqrt (squaredSurfaceNorm n Real.pi D)
        ≤ Real.sqrt ((C * |L₁ - L₂|) ^ 2) := Real.sqrt_le_sqrt hnorm_le
      _ = C * |L₁ - L₂| := Real.sqrt_sq (mul_nonneg hC0.le (abs_nonneg _))

end OMA_mo_478237

theorem OMA.solution : type_of% @OMA.S_mo_478237.main :=
  OMA_mo_478237.main_proof
