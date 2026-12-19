import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R4 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1
-- Credit: @chunter18

/-!
# Odd-order Cesàro Chowla is exactly the existence of the Cesàro limits

For an odd number of points the logarithmically averaged Chowla conjecture is a theorem
(Tao–Teräväinen, *Odd order cases of the logarithmically averaged Chowla conjecture*,
J. Théor. Nombres Bordeaux 30 (2018)). Cesàro convergence implies logarithmic convergence to the
same limit, so the Cesàro form of the step is equivalent to the mere **existence** of the Cesàro
limits: the whole difficulty is Tauberian, i.e. correlations that oscillate across scales.

* `H1` (the Cesàro correlations converge, to some limit).
* `H2` (Tao–Teräväinen 2018): the logarithmic averages tend to `0`.

`main` proves, by Abel summation, `∑_{n ≤ N} a_n / n = A(N) + ∑_{i < N} A(i) / (i + 1)` with
`A(N) = (1/N) ∑_{n ≤ N} a_n`. Then, with `log (N + 1) ≤ H_N ≤ 1 + log N` (Mathlib), Cesàro
convergence to `L` gives logarithmic convergence to `L`, and `H2` forces `L = 0`.

Together with `R1.H3.R1.H1.R2` (no bumps) and `R1.H3.R1.H1.R3` (the per-prime dilation law) this
locates the obstruction: a correlation whose Cesàro mean oscillates on sparse ranges of scales,
with logarithmic mean `0`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R4

open Filter Topology

/-- The Cesàro correlations of an odd number of values of `λ` converge. -/
def H1 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 L)

/-- Logarithmically averaged Chowla for an odd number of points (Tao–Teräväinen 2018). -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (n : ℝ)) / Real.log N)
      atTop (𝓝 0)

/-- Abel summation: `∑_{n ≤ N} a_n / n = A(N) + ∑_{i < N} A(i) / (i + 1)`. -/
lemma abel (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) +
        ∑ i ∈ Finset.range N, ((∑ n ∈ Finset.Icc 1 i, a n) / (i : ℝ)) / ((i : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- Cesàro convergence of a bounded sequence implies logarithmic convergence to the same limit. -/
lemma log_of_cesaro (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (L : ℝ)
    (hL : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ)) / Real.log N) atTop (𝓝 L) := by
  set A : ℕ → ℝ := fun N => (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ) with hA
  have hAb : ∀ N, |A N| ≤ 1 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hA]
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [hA]
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      calc |∑ n ∈ Finset.Icc 1 N, a n| ≤ ∑ n ∈ Finset.Icc 1 N, |a n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum (fun n _ => ha n)
        _ = N := by simp
  have hLb : |L| ≤ 1 := by
    have : Tendsto (fun N => |A N|) atTop (𝓝 |L|) := hL.abs
    exact le_of_tendsto' this hAb
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- tail of the Cesàro limit
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hL (ε / 4) (by positivity)
  set C : ℝ := 4 + 2 * n₀ + ε with hC
  -- `log N` large
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (4 * C / ε))
  refine ⟨max (max N₁ n₀) 2, fun N hN => ?_⟩
  have hN₁' := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  simp only [Function.comp_apply] at hN₁'
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hCpos : 0 < C := by positivity
  have hlogC : 4 * C / ε < Real.log N := hN₁'
  -- harmonic bounds
  set h : ℝ := ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1) with hh
  have hharm : h = (harmonic N : ℝ) := by
    simp only [hh, harmonic]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div]
  have hh1 : Real.log N ≤ h := by
    have h1 := log_add_one_le_harmonic N
    have h2 : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by push_cast; linarith)
    rw [hharm]
    linarith
  have hh2 : h ≤ 1 + Real.log N := by rw [hharm]; exact harmonic_le_one_add_log N
  -- the error sum
  have herr : |∑ i ∈ Finset.range N, (A i - L) / ((i : ℝ) + 1)| ≤ 2 * n₀ + ε / 4 * h := by
    rw [← Finset.sum_range_add_sum_Ico _ (show n₀ ≤ N by
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)]
    have e1 : |∑ i ∈ Finset.range n₀, (A i - L) / ((i : ℝ) + 1)| ≤ 2 * n₀ := by
      calc _ ≤ ∑ i ∈ Finset.range n₀, |(A i - L) / ((i : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n₀, (2 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
            rw [div_le_iff₀ (by positivity)]
            have := abs_sub (A i) L
            have := hAb i
            have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            nlinarith
        _ = 2 * n₀ := by simp; ring
    have e2 : |∑ i ∈ Finset.Ico n₀ N, (A i - L) / ((i : ℝ) + 1)| ≤ ε / 4 * h := by
      calc _ ≤ ∑ i ∈ Finset.Ico n₀ N, |(A i - L) / ((i : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico n₀ N, ε / 4 * (1 / ((i : ℝ) + 1)) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : n₀ ≤ i := (Finset.mem_Ico.mp hi).1
            have := hn₀ i hi'
            rw [Real.dist_eq] at this
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
            rw [show ε / 4 * (1 / ((i : ℝ) + 1)) = (ε / 4) / ((i : ℝ) + 1) by ring]
            exact div_le_div_of_nonneg_right this.le (by positivity)
        _ = ε / 4 * ∑ i ∈ Finset.Ico n₀ N, 1 / ((i : ℝ) + 1) := by rw [Finset.mul_sum]
        _ ≤ ε / 4 * h := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hh]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
            · intro i _ _
              positivity
    calc _ ≤ |∑ i ∈ Finset.range n₀, (A i - L) / ((i : ℝ) + 1)| +
          |∑ i ∈ Finset.Ico n₀ N, (A i - L) / ((i : ℝ) + 1)| := abs_add_le _ _
      _ ≤ 2 * n₀ + ε / 4 * h := add_le_add e1 e2
  -- assemble
  have hsplit : (∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ)) =
      A N + L * h + ∑ i ∈ Finset.range N, (A i - L) / ((i : ℝ) + 1) := by
    rw [abel a N]
    have : ∑ i ∈ Finset.range N, ((∑ n ∈ Finset.Icc 1 i, a n) / (i : ℝ)) / ((i : ℝ) + 1) =
        L * h + ∑ i ∈ Finset.range N, (A i - L) / ((i : ℝ) + 1) := by
      rw [hh, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hA]
      ring
    rw [this]
    simp only [hA]
    ring
  rw [Real.dist_eq, hsplit]
  set E := ∑ i ∈ Finset.range N, (A i - L) / ((i : ℝ) + 1) with hE
  have key : (A N + L * h + E) / Real.log N - L = (A N + L * (h - Real.log N) + E) / Real.log N := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hlog, div_lt_iff₀ hlog]
  have t1 := abs_add_le (A N + L * (h - Real.log N)) E
  have t2 := abs_add_le (A N) (L * (h - Real.log N))
  have t3 : |L * (h - Real.log N)| ≤ 1 := by
    rw [abs_mul]
    have : |h - Real.log N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |L| * |h - Real.log N| ≤ 1 * 1 := mul_le_mul hLb this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have t4 := hAb N
  have hCε : 4 * C < ε * Real.log N := by
    rw [div_lt_iff₀ hε] at hlogC
    linarith
  have hhle : ε / 4 * h ≤ ε / 4 * (1 + Real.log N) := mul_le_mul_of_nonneg_left hh2 (by positivity)
  have t5 : |A N| ≤ 1 := t4
  linarith

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1.H1 := by
  intro hconv hlog k _hk hke g hg hpos
  obtain ⟨L, hL⟩ := hconv k hke g hg hpos
  have hterm : ∀ n, |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 := by
    intro n
    rw [abs_mul, Finset.abs_prod]
    have h1 : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ArithmeticFunction.liouville_apply hn.ne']
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
    have h2 : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ 1 := by
      apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
      intro i _
      rcases Nat.eq_zero_or_pos (n + g i) with h0 | hn
      · rw [h0]; simp
      · rw [ArithmeticFunction.liouville_apply hn.ne']
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  have hlogL := log_of_cesaro _ hterm L hL
  have h0 := hlog k hke g hg hpos
  have hL0 : L = 0 := tendsto_nhds_unique hlogL h0
  rw [hL0] at hL
  exact hL

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R4
