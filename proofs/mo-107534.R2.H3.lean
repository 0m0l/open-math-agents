import OMAReductions.R_mo_107534_R2
import Mathlib

/-!
Proof of `OMA.R_mo_107534_R2.H3`: for `n ≥ 6` and `2 < x < 99/25`,
  `0 ≤ (1 + 2 * S) * M₁ ^ 2 - S * (1 + S) * M₂`
where `w k = (k / (n + 1)) ^ x`, `g k = log ((n + 1) / k)`, `S = ∑ w k`,
`M₁ = ∑ w k * g k`, `M₂ = ∑ w k * g k ^ 2`.

Method: Apply fourth-order Euler–Maclaurin (`TrapezoidFourth.local_error`) on `[1/N, 1]`
(`N = n + 1 ≥ 7`), leaving cell `[0, 1/N]` exact. Using Cauchy–Schwarz and monotonicity of
`Q(S, M₁, M₂)` together with `log N ≤ 2 * N^(1/4) - 6/5` and elementary fourth-derivative
bounds on four half-unit intervals `[2, 5/2]`, `[5/2, 3]`, `[3, 7/2]`, `[7/2, 4]`, the
linearized lower bound reduces on each interval to a univariate polynomial in
`t = N^(1/4) - 13/8 ≥ 0` with strictly positive rational coefficients.
-/

namespace PowerSumH3

open Finset MeasureTheory
open PowerSumUpperRegions.TrapezoidFourth
open PowerSumUpperRegions.PowerSumRealEndpoint

/-! ### 1. Fourth-order composite trapezoid bounds on `[1/N, 1]` -/

private lemma cell_kernel_le {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    (t - a) ^ 2 * (t - b) ^ 2 ≤ (b - a) ^ 4 / 16 := by
  have h1 : 0 ≤ t - a := sub_nonneg.mpr ha
  have h2 : 0 ≤ b - t := sub_nonneg.mpr hb
  have h3 : 4 * ((t - a) * (b - t)) ≤ (b - a) ^ 2 := by nlinarith [sq_nonneg ((t - a) - (b - t))]
  have h4 : 0 ≤ (t - a) * (b - t) := mul_nonneg h1 h2
  have h5 : (4 * ((t - a) * (b - t))) ^ 2 ≤ ((b - a) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have h6 : (t - a) ^ 2 * (t - b) ^ 2 = ((t - a) * (b - t)) ^ 2 := by ring
  rw [h6]
  linarith

private lemma sum_adjacent_Ico {f : ℕ → ℝ} (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Ico 1 (n + 1), (f i + f (i + 1)) =
      2 * (∑ k ∈ Icc 1 n, f k) - f 1 + f (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp; ring
    · have hm1 : 1 ≤ m := by omega
      have h1 : Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have h2 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih hm1]
      ring

private lemma telescope_Ico {f : ℕ → ℝ} (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Ico 1 (n + 1), (f (i + 1) - f i) = f (n + 1) - f 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 : Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      rw [h1, sum_insert (by simp), ih (by omega)]
      ring

private lemma intervalIntegrable_Ico {f : ℝ → ℝ} {a : ℕ → ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hi : ∀ i ∈ Ico 1 (n + 1), IntervalIntegrable f volume (a i) (a (i + 1))) :
    IntervalIntegrable f volume (a 1) (a (n + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact hi 1 (by simp)
    · have hi_prev : ∀ i ∈ Ico 1 (m + 1), IntervalIntegrable f volume (a i) (a (i + 1)) :=
        fun i h => hi i (mem_Ico.mpr ⟨(mem_Ico.mp h).1, by have := (mem_Ico.mp h).2; omega⟩)
      exact (ih (by omega) hi_prev).trans (hi (m + 1) (mem_Ico.mpr ⟨by omega, by omega⟩))

private lemma sum_integral_Ico {f : ℝ → ℝ} {a : ℕ → ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hi : ∀ i ∈ Ico 1 (n + 1), IntervalIntegrable f volume (a i) (a (i + 1))) :
    ∑ i ∈ Ico 1 (n + 1), (∫ t in a i..a (i + 1), f t) = ∫ t in a 1..a (n + 1), f t := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have h1 : Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hi_prev : ∀ i ∈ Ico 1 (m + 1), IntervalIntegrable f volume (a i) (a (i + 1)) :=
        fun i h => hi i (mem_Ico.mpr ⟨(mem_Ico.mp h).1, by have := (mem_Ico.mp h).2; omega⟩)
      rw [h1, sum_insert (by simp), ih hm1 hi_prev, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Ico m hm1 hi_prev)
        (hi (m + 1) (mem_Ico.mpr ⟨by omega, by omega⟩))

private lemma trapezoid_tail_eq (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (f0 f1 f2 f3 f4 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc (1 / N) 1))
    (hc1 : ContinuousOn f1 (Set.Icc (1 / N) 1))
    (hc2 : ContinuousOn f2 (Set.Icc (1 / N) 1))
    (hc3 : ContinuousOn f3 (Set.Icc (1 / N) 1))
    (hc4 : ContinuousOn f4 (Set.Icc (1 / N) 1))
    (hd01 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f1 (f2 t) t)
    (hd23 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f2 (f3 t) t)
    (hd34 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f3 (f4 t) t) :
    let a : ℕ → ℝ := fun i => (i : ℝ) / N
    ∑ k ∈ Icc 1 n, f0 (a k) =
      N * (∫ t in (1 / N)..1, f0 t) - f0 1 / 2 + f0 (1 / N) / 2 +
        (f1 1 - f1 (1 / N)) / (12 * N) -
        (N / 24) * ∑ i ∈ Ico 1 (n + 1),
          ∫ t in a i..a (i + 1), (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 * f4 t := by
  intro a
  have hN : (0 : ℝ) < N := by rw [hN_eq]; positivity
  have ha_mem : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → a i ∈ Set.Icc (1 / N) 1 := fun i hi1 hin => by
    dsimp [a]
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hi1) hN.le
    · refine (div_le_one hN).mpr ?_
      rw [hN_eq]
      exact_mod_cast hin
  have ha_step : ∀ i : ℕ, a (i + 1) - a i = 1 / N := fun i => by
    dsimp [a]; push_cast; ring
  have ha_le : ∀ i : ℕ, a i ≤ a (i + 1) := fun i => by
    rw [← sub_nonneg, ha_step]; positivity
  have ha1 : a 1 = 1 / N := by dsimp [a]; simp
  have haN : a (n + 1) = 1 := by
    dsimp [a]
    rw [hN_eq]
    push_cast
    exact div_self (by positivity)
  have hcell : ∀ i ∈ Ico 1 (n + 1),
      (f0 (a i) + f0 (a (i + 1))) / (2 * N) - (∫ t in a i..a (i + 1), f0 t) =
        (f1 (a (i + 1)) - f1 (a i)) / (12 * N ^ 2) -
        (1 / 24 : ℝ) * (∫ t in a i..a (i + 1), (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 * f4 t) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hin : i + 1 ≤ n + 1 := (mem_Ico.mp hi).2
    have hsub : Set.Icc (a i) (a (i + 1)) ⊆ Set.Icc (1 / N) 1 :=
      Set.Icc_subset_Icc (ha_mem i hi1 (by omega)).1 (ha_mem (i + 1) (by omega) hin).2
    have hsubo : Set.Ioo (a i) (a (i + 1)) ⊆ Set.Ioo (1 / N) 1 := fun t ht =>
      ⟨lt_of_le_of_lt (ha_mem i hi1 (by omega)).1 ht.1,
       lt_of_lt_of_le ht.2 (ha_mem (i + 1) (by omega) hin).2⟩
    have hloc := local_error (a i) (a (i + 1)) (ha_le i) f0 f1 f2 f3 f4
      (hc0.mono hsub) (hc1.mono hsub) (hc2.mono hsub) (hc3.mono hsub)
      (fun t ht => hd01 t (hsubo ht)) (fun t ht => hd12 t (hsubo ht))
      (fun t ht => hd23 t (hsubo ht)) (fun t ht => hd34 t (hsubo ht))
      ((hc4.mono hsub).intervalIntegrable_of_Icc (ha_le i))
    dsimp only [trapezoidal_error] at hloc
    rw [trapezoidal_integral_one, ha_step] at hloc
    have hL : (f0 (a i) + f0 (a (i + 1))) / (2 * N) = (1 / N) / 2 * (f0 (a i) + f0 (a (i + 1))) := by ring
    have hR : (1 / N) ^ 2 / 12 * (f1 (a (i + 1)) - f1 (a i)) = (f1 (a (i + 1)) - f1 (a i)) / (12 * N ^ 2) := by ring
    rw [hL, hloc, hR]
  have hsum := Finset.sum_congr rfl hcell
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum] at hsum
  have hint0 : ∑ i ∈ Ico 1 (n + 1), (∫ t in a i..a (i + 1), f0 t) = ∫ t in (1 / N)..1, f0 t := by
    rw [← ha1, ← haN]
    exact sum_integral_Ico n hn fun i hi =>
      (hc0.mono (Set.Icc_subset_Icc (ha_mem i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)).1
        (ha_mem (i + 1) (by omega) (mem_Ico.mp hi).2).2)).intervalIntegrable_of_Icc (ha_le i)
  have htel : ∑ i ∈ Ico 1 (n + 1), (f1 (a (i + 1)) - f1 (a i)) = f1 1 - f1 (1 / N) := by
    rw [telescope_Ico (f := fun i => f1 (a i)) n hn, ha1, haN]
  have hadj : ∑ i ∈ Ico 1 (n + 1), (f0 (a i) + f0 (a (i + 1))) =
      2 * (∑ k ∈ Icc 1 n, f0 (a k)) - f0 (1 / N) + f0 1 := by
    rw [sum_adjacent_Ico (f := fun i => f0 (a i)) n hn, ha1, haN]
  rw [hadj, hint0, htel] at hsum
  have hmul := congrArg (fun z => N * z) hsum
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
  field_simp [hN.ne', hN2] at hmul ⊢
  linarith

private lemma trapezoid_tail_upper (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (f0 f1 f2 f3 f4 g : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc (1 / N) 1))
    (hc1 : ContinuousOn f1 (Set.Icc (1 / N) 1))
    (hc2 : ContinuousOn f2 (Set.Icc (1 / N) 1))
    (hc3 : ContinuousOn f3 (Set.Icc (1 / N) 1))
    (hc4 : ContinuousOn f4 (Set.Icc (1 / N) 1))
    (hcg : ContinuousOn g (Set.Icc (1 / N) 1))
    (hd01 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f1 (f2 t) t)
    (hd23 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f2 (f3 t) t)
    (hd34 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f3 (f4 t) t)
    (hg0 : ∀ t ∈ Set.Icc (1 / N) 1, 0 ≤ g t)
    (hg : ∀ t ∈ Set.Icc (1 / N) 1, -f4 t ≤ g t) :
    ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N) ≤
      N * (∫ t in (1 / N)..1, f0 t) - f0 1 / 2 + f0 (1 / N) / 2 +
        (f1 1 - f1 (1 / N)) / (12 * N) + (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) := by
  let a : ℕ → ℝ := fun i => (i : ℝ) / N
  have hN : (0 : ℝ) < N := by rw [hN_eq]; positivity
  have heq := trapezoid_tail_eq n hn N hN_eq f0 f1 f2 f3 f4 hc0 hc1 hc2 hc3 hc4 hd01 hd12 hd23 hd34
  dsimp only at heq
  rw [heq]
  have ha_mem : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → a i ∈ Set.Icc (1 / N) 1 := fun i hi1 hin => by
    dsimp [a]
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hi1) hN.le
    · refine (div_le_one hN).mpr ?_
      rw [hN_eq]
      exact_mod_cast hin
  have ha_step : ∀ i : ℕ, a (i + 1) - a i = 1 / N := fun i => by dsimp [a]; push_cast; ring
  have ha_le : ∀ i : ℕ, a i ≤ a (i + 1) := fun i => by rw [← sub_nonneg, ha_step]; positivity
  have hcell : ∀ i ∈ Ico 1 (n + 1),
      -(∫ t in a i..a (i + 1), (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 * f4 t) ≤
        (1 / (16 * N ^ 4)) * (∫ t in a i..a (i + 1), g t) := by
    intro i hi
    have hsub : Set.Icc (a i) (a (i + 1)) ⊆ Set.Icc (1 / N) 1 :=
      Set.Icc_subset_Icc (ha_mem i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)).1
        (ha_mem (i + 1) (by omega) (mem_Ico.mp hi).2).2
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (ha_le i)
    · have hc_ker : ContinuousOn (fun t : ℝ => (t - a i) ^ 2 * (t - a (i + 1)) ^ 2) (Set.Icc (a i) (a (i + 1))) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).mul ((continuousOn_id.sub continuousOn_const).pow 2)
      exact ((hc_ker.mul (hc4.mono hsub)).neg).intervalIntegrable_of_Icc (ha_le i)
    · exact ((hcg.mono hsub).const_mul _).intervalIntegrable_of_Icc (ha_le i)
    · intro t ht
      have hker := cell_kernel_le ht.1 ht.2
      rw [ha_step] at hker
      have hker' : (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 ≤ 1 / (16 * N ^ 4) :=
        hker.trans_eq (by ring)
      have hkn : 0 ≤ (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 := by positivity
      have h1 : -((t - a i) ^ 2 * (t - a (i + 1)) ^ 2 * f4 t) =
          (t - a i) ^ 2 * (t - a (i + 1)) ^ 2 * (-f4 t) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left (hg t (hsub ht)) hkn).trans
        (mul_le_mul_of_nonneg_right hker' (hg0 t (hsub ht)))
  have hsum := Finset.sum_le_sum hcell
  rw [sum_neg_distrib, ← mul_sum] at hsum
  have hgsum : ∑ i ∈ Ico 1 (n + 1), (∫ t in a i..a (i + 1), g t) = ∫ t in (1 / N)..1, g t := by
    have ha1 : a 1 = 1 / N := by dsimp [a]; simp
    have haN : a (n + 1) = 1 := by
      dsimp [a]; rw [hN_eq]; push_cast; exact div_self (by positivity)
    rw [← ha1, ← haN]
    exact sum_integral_Ico n hn fun i hi =>
      (hcg.mono (Set.Icc_subset_Icc (ha_mem i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)).1
        (ha_mem (i + 1) (by omega) (mem_Ico.mp hi).2).2)).intervalIntegrable_of_Icc (ha_le i)
  rw [hgsum] at hsum
  have hN4 : (N / 24) * (1 / (16 * N ^ 4) * ∫ t in (1 / N)..1, g t) =
      (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) := by
    field_simp [hN.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ N / 24 by positivity)
  linarith only [hmul, hN4]

private lemma trapezoid_tail_lower (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (f0 f1 f2 f3 f4 g : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Set.Icc (1 / N) 1))
    (hc1 : ContinuousOn f1 (Set.Icc (1 / N) 1))
    (hc2 : ContinuousOn f2 (Set.Icc (1 / N) 1))
    (hc3 : ContinuousOn f3 (Set.Icc (1 / N) 1))
    (hc4 : ContinuousOn f4 (Set.Icc (1 / N) 1))
    (hcg : ContinuousOn g (Set.Icc (1 / N) 1))
    (hd01 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f1 (f2 t) t)
    (hd23 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f2 (f3 t) t)
    (hd34 : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt f3 (f4 t) t)
    (hg0 : ∀ t ∈ Set.Icc (1 / N) 1, 0 ≤ g t)
    (hg : ∀ t ∈ Set.Icc (1 / N) 1, f4 t ≤ g t) :
    N * (∫ t in (1 / N)..1, f0 t) - f0 1 / 2 + f0 (1 / N) / 2 +
      (f1 1 - f1 (1 / N)) / (12 * N) - (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) ≤
      ∑ k ∈ Icc 1 n, f0 ((k : ℝ) / N) := by
  have h := trapezoid_tail_upper n hn N hN_eq
    (fun t => -f0 t) (fun t => -f1 t) (fun t => -f2 t) (fun t => -f3 t) (fun t => -f4 t) g
    hc0.neg hc1.neg hc2.neg hc3.neg hc4.neg hcg
    (fun t ht => (hd01 t ht).neg) (fun t ht => (hd12 t ht).neg)
    (fun t ht => (hd23 t ht).neg) (fun t ht => (hd34 t ht).neg)
    hg0 (fun t ht => by simpa only [neg_neg] using hg t ht)
  rw [sum_neg_distrib, intervalIntegral.integral_neg] at h
  have h1 : (-f1 1 - -f1 (1 / N)) / (12 * N) = -((f1 1 - f1 (1 / N)) / (12 * N)) := by ring
  have h2 : N * -(∫ t in (1 / N)..1, f0 t) = -(N * (∫ t in (1 / N)..1, f0 t)) := by ring
  have h3 : -f0 1 / 2 = -(f0 1 / 2) := by ring
  have h4 : -f0 (1 / N) / 2 = -(f0 (1 / N) / 2) := by ring
  rw [h1, h2, h3, h4] at h
  linarith only [h]

/-! ### 2. Log-polynomial helpers & exact integrals on `[1/N, 1]` -/

private lemma continuousOn_rpow_Icc (r c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun t : ℝ => t ^ r) (Set.Icc c 1) :=
  fun _ ht => (continuousAt_id.rpow_const (Or.inl (hc.trans_le ht.1).ne')).continuousWithinAt

private lemma continuousOn_log_Icc (c : ℝ) (hc : 0 < c) :
    ContinuousOn Real.log (Set.Icc c 1) :=
  fun _ ht => (Real.continuousAt_log (hc.trans_le ht.1).ne').continuousWithinAt

private lemma continuousOn_rpow_neg_log_pow (r c : ℝ) (hc : 0 < c) (k : ℕ) :
    ContinuousOn (fun t : ℝ => t ^ r * (-Real.log t) ^ k) (Set.Icc c 1) :=
  (continuousOn_rpow_Icc r c hc).mul (((continuousOn_log_Icc c hc).neg).pow k)

private noncomputable def lp (r A B C t : ℝ) : ℝ :=
  t ^ r * (A * (Real.log t) ^ 2 + B * Real.log t + C)

private lemma lp_continuousOn (r A B C c : ℝ) (hc : 0 < c) :
    ContinuousOn (lp r A B C) (Set.Icc c 1) :=
  (continuousOn_rpow_Icc r c hc).mul
    (((continuousOn_const.mul ((continuousOn_log_Icc c hc).pow 2)).add
      (continuousOn_const.mul (continuousOn_log_Icc c hc))).add continuousOn_const)

private lemma lp_deriv (r A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (lp r A B C) (lp (r - 1) (r * A) (2 * A + r * B) (B + r * C) t) t :=
  deriv_log_polynomial r A B C t ht

private lemma lp_integral (r A B C c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫ t in c..1, lp (r - 1) (r * A) (2 * A + r * B) (B + r * C) t =
      C - lp r A B C c := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := lp r A B C)
    (f' := lp (r - 1) (r * A) (2 * A + r * B) (B + r * C))
    (fun t ht => by
      rw [Set.uIcc_of_le hc1] at ht
      exact lp_deriv r A B C t (hc.trans_le ht.1))
    ((lp_continuousOn _ _ _ _ c hc).intervalIntegrable_of_Icc hc1)
  have h1 : lp r A B C 1 = C := by simp [lp]
  rw [h, h1]

/-! ### 3. Elementary bounds on `log N`, `N^(1/4)`, and remainder integrals -/

private lemma rpow_quarter_pow_four {N : ℝ} (hN : 0 < N) :
    (N ^ ((1 : ℝ) / 4)) ^ 4 = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  norm_num

private lemma rpow_quarter_ge {N : ℝ} (hN : (7 : ℝ) ≤ N) :
    (13 : ℝ) / 8 ≤ N ^ ((1 : ℝ) / 4) := by
  have hN0 : 0 < N := by linarith
  have hu0 : 0 ≤ N ^ ((1 : ℝ) / 4) := by positivity
  by_contra hlt
  push Not at hlt
  have hpow : (N ^ ((1 : ℝ) / 4)) ^ 4 < ((13 : ℝ) / 8) ^ 4 :=
    pow_lt_pow_left₀ hlt hu0 (by norm_num)
  rw [rpow_quarter_pow_four hN0] at hpow
  norm_num at hpow
  linarith

private lemma log_le_two_rpow_quarter_sub {N : ℝ} (hN : 0 < N) :
    Real.log N ≤ 2 * N ^ ((1 : ℝ) / 4) - 6 / 5 := by
  set u := N ^ ((1 : ℝ) / 4)
  have hu : 0 < u := Real.rpow_pos_of_pos hN _
  have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hu.ne' (by norm_num)] at h1
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlogN : Real.log N = 4 * Real.log u := by
    rw [← rpow_quarter_pow_four hN, Real.log_pow]
    push_cast; ring
  linarith

private lemma rpow_neg_le_inv_u_pow {N : ℝ} (p : ℝ) (hN : 1 ≤ N) (k : ℕ) (hp : (k : ℝ) / 4 ≤ p) :
    N ^ (-p) ≤ 1 / (N ^ ((1 : ℝ) / 4)) ^ k := by
  have hN0 : 0 < N := by linarith
  have h1 : N ^ (-p) ≤ N ^ (-((k : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h2 : N ^ (-((k : ℝ) / 4)) = 1 / (N ^ ((1 : ℝ) / 4)) ^ k := by
    rw [Real.rpow_neg hN0.le, one_div]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1; ring
  linarith

private lemma inv_rpow_eq_rpow_neg {N p : ℝ} (hN : 0 < N) :
    (1 / N) ^ p = N ^ (-p) := by
  rw [one_div, Real.inv_rpow hN.le, Real.rpow_neg hN.le]

private lemma rpow_three_sub_div_cube {N p : ℝ} (hN : 0 < N) :
    N ^ (3 - p) / N ^ 3 = N ^ (-p) := by
  rw [show (3 : ℝ) - p = -p + (3 : ℕ) by push_cast; ring, Real.rpow_add hN, Real.rpow_natCast]
  field_simp [hN.ne']

private lemma int_rpow_sub_four_le {N p : ℝ} (hN : 1 ≤ N) (hp3 : p ≤ 3) :
    ∫ t in (1 / N)..1, (3 - p) * t ^ (p - 4) ≤ N ^ (3 - p) := by
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  rcases hp3.eq_or_lt with rfl | hp3'
  · simp
  · have hder : ∀ t ∈ Set.uIcc (1 / N) 1,
        HasDerivAt (fun s : ℝ => -(s ^ (p - 3))) ((3 - p) * t ^ (p - 4)) t := by
      intro t ht
      rw [Set.uIcc_of_le hc1] at ht
      have ht0 : 0 < t := hc0.trans_le ht.1
      have hd := (Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl ht0.ne')).neg
      change HasDerivAt (fun s : ℝ => -(s ^ (p - 3))) _ t at hd
      rw [show p - 3 - 1 = p - 4 by ring] at hd
      convert hd using 1
      ring
    have hcont : ContinuousOn (fun t : ℝ => (3 - p) * t ^ (p - 4)) (Set.Icc (1 / N) 1) :=
      continuousOn_const.mul (continuousOn_rpow_Icc (p - 4) (1 / N) hc0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc hc1)]
    have hinv : (1 / N) ^ (p - 3) = N ^ (3 - p) := by
      rw [inv_rpow_eq_rpow_neg hN0]; congr 1; ring
    rw [Real.one_rpow, hinv]
    linarith

private lemma int_rpow_neg_log_pow_le {N p : ℝ} (hN : 1 ≤ N) (hp3 : p ≤ 3) (k : ℕ) :
    ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ^ k ≤
      N ^ (3 - p) * (Real.log N) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hcontL : ContinuousOn (fun t : ℝ => t ^ (p - 4) * (-Real.log t) ^ k) (Set.Icc (1 / N) 1) :=
    continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 k
  have hcontR : ContinuousOn (fun t : ℝ => N ^ (3 - p) * ((-Real.log t) ^ k / t)) (Set.Icc (1 / N) 1) :=
    continuousOn_const.mul
      ((((continuousOn_log_Icc (1 / N) hc0).neg).pow k).div continuousOn_id
        (fun t ht => (hc0.trans_le ht.1).ne'))
  have hle : ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ^ k ≤
      ∫ t in (1 / N)..1, N ^ (3 - p) * ((-Real.log t) ^ k / t) := by
    apply intervalIntegral.integral_mono_on hc1
      (hcontL.intervalIntegrable_of_Icc hc1) (hcontR.intervalIntegrable_of_Icc hc1)
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hpow : t ^ (p - 4) = t ^ (p - 3) / t := by
      rw [show p - 4 = (p - 3) - 1 by ring, Real.rpow_sub_one ht0.ne']
    have hbd : t ^ (p - 3) ≤ N ^ (3 - p) := by
      have h1 : (1 / t) ^ (3 - p) ≤ N ^ (3 - p) := by
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        rw [div_le_iff₀ ht0]
        have := ht.1
        rw [div_le_iff₀ hN0] at this
        linarith
      rw [inv_rpow_eq_rpow_neg ht0, show -(3 - p) = p - 3 by ring] at h1
      exact h1
    rw [hpow, show t ^ (p - 3) / t * (-Real.log t) ^ k = t ^ (p - 3) * ((-Real.log t) ^ k / t) by ring]
    exact mul_le_mul_of_nonneg_right hbd (div_nonneg (pow_nonneg hlog k) ht0.le)
  have hder : ∀ t ∈ Set.uIcc (1 / N) 1,
      HasDerivAt (fun s : ℝ => -(N ^ (3 - p) * (-Real.log s) ^ (k + 1) / ((k : ℝ) + 1)))
        (N ^ (3 - p) * ((-Real.log t) ^ k / t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hd1 : HasDerivAt (fun s : ℝ => -Real.log s) (-(t⁻¹)) t := (Real.hasDerivAt_log ht0.ne').neg
    have hd2 := hd1.pow (k + 1)
    have hd3 := ((hd2.const_mul (N ^ (3 - p))).div_const ((k : ℝ) + 1)).neg
    change HasDerivAt (fun s : ℝ => -(N ^ (3 - p) * (-Real.log s) ^ (k + 1) / ((k : ℝ) + 1))) _ t at hd3
    convert hd3 using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ht0.ne', hk1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontR.intervalIntegrable_of_Icc hc1)] at hle
  have hlog_inv : -Real.log (1 / N) = Real.log N := by simp
  rw [Real.log_one, hlog_inv] at hle
  simp only [neg_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div, zero_sub, neg_neg] at hle
  exact hle

private lemma int_rpow_neg_log_le_half_sq {N p : ℝ} (hN : 1 ≤ N) (hp3 : 3 ≤ p) :
    ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ≤ (Real.log N) ^ 2 / 2 := by
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hcontL : ContinuousOn (fun t : ℝ => t ^ (p - 4) * (-Real.log t)) (Set.Icc (1 / N) 1) :=
    (continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg
  have hcontR : ContinuousOn (fun t : ℝ => (-Real.log t) / t) (Set.Icc (1 / N) 1) :=
    ((continuousOn_log_Icc (1 / N) hc0).neg).div continuousOn_id (fun t ht => (hc0.trans_le ht.1).ne')
  have hle : ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ≤
      ∫ t in (1 / N)..1, (-Real.log t) / t := by
    apply intervalIntegral.integral_mono_on hc1
      (hcontL.intervalIntegrable_of_Icc hc1) (hcontR.intervalIntegrable_of_Icc hc1)
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hpow : t ^ (p - 4) = t ^ (p - 3) / t := by
      rw [show p - 4 = (p - 3) - 1 by ring, Real.rpow_sub_one ht0.ne']
    have hbd : t ^ (p - 3) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by linarith)
    rw [hpow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) ht0.le
  have hder : ∀ t ∈ Set.uIcc (1 / N) 1,
      HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2 / 2) ((-Real.log t) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hd := (((Real.hasDerivAt_log ht0.ne').pow 2).neg).div_const 2
    change HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2 / 2) _ t at hd
    convert hd using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [ht0.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontR.intervalIntegrable_of_Icc hc1)] at hle
  have hlog_inv : Real.log (1 / N) = -Real.log N := by simp
  rw [Real.log_one, hlog_inv] at hle
  have hrhs : -(0 : ℝ) ^ 2 / 2 - -(-Real.log N) ^ 2 / 2 = (Real.log N) ^ 2 / 2 := by ring
  rw [hrhs] at hle
  exact hle

private lemma cube_le_exp {y : ℝ} (hy : 0 ≤ y) :
    (1 + y / 3) ^ 3 ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have h3 : (3 : ℕ).factorial = 6 := by decide
  rw [h3] at hsum
  push_cast at hsum
  have h2 : 0 ≤ y ^ 2 := sq_nonneg y
  have h3p : 0 ≤ y ^ 3 := pow_nonneg hy 3
  nlinarith

private lemma int_rpow_neg_log_le_rat {N p : ℝ} (hN : 1 ≤ N) (hp : (7 : ℝ) / 2 ≤ p) :
    ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ≤
      (Real.log N) ^ 2 / (2 * (1 + Real.log N / 6) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hcontL : ContinuousOn (fun t : ℝ => t ^ (p - 4) * (-Real.log t)) (Set.Icc (1 / N) 1) :=
    (continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg
  have hden_pos : ∀ t ∈ Set.Icc (1 / N) 1, 0 < 1 - Real.log t / 6 := by
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
    linarith
  have hcontR : ContinuousOn (fun t : ℝ => (-Real.log t) / (t * (1 - Real.log t / 6) ^ 3)) (Set.Icc (1 / N) 1) :=
    ((continuousOn_log_Icc (1 / N) hc0).neg).div
      (continuousOn_id.mul ((continuousOn_const.sub ((continuousOn_log_Icc (1 / N) hc0).div_const 6)).pow 3))
      (fun t ht => mul_ne_zero (hc0.trans_le ht.1).ne' (pow_ne_zero 3 (hden_pos t ht).ne'))
  have hle : ∫ t in (1 / N)..1, t ^ (p - 4) * (-Real.log t) ≤
      ∫ t in (1 / N)..1, (-Real.log t) / (t * (1 - Real.log t / 6) ^ 3) := by
    apply intervalIntegral.integral_mono_on hc1
      (hcontL.intervalIntegrable_of_Icc hc1) (hcontR.intervalIntegrable_of_Icc hc1)
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hdpos : 0 < 1 - Real.log t / 6 := hden_pos t ht
    have hpow : t ^ (p - 4) = t ^ (p - 3) / t := by
      rw [show p - 4 = (p - 3) - 1 by ring, Real.rpow_sub_one ht0.ne']
    have hbd1 : t ^ (p - 3) ≤ t ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
    have hbd2 : t ^ ((1 : ℝ) / 2) ≤ 1 / (1 - Real.log t / 6) ^ 3 := by
      have hy : 0 ≤ (-Real.log t) / 2 := by linarith
      have hexp := cube_le_exp hy
      rw [show 1 + (-Real.log t) / 2 / 3 = 1 - Real.log t / 6 by ring] at hexp
      have hts : t ^ ((1 : ℝ) / 2) = (Real.exp ((-Real.log t) / 2))⁻¹ := by
        rw [Real.rpow_def_of_pos ht0, ← Real.exp_neg]
        congr 1; ring
      rw [hts, one_div]
      exact inv_anti₀ (pow_pos hdpos 3) hexp
    have hbd := hbd1.trans hbd2
    rw [hpow]
    have hEq : (-Real.log t) / (t * (1 - Real.log t / 6) ^ 3) =
        (1 / (1 - Real.log t / 6) ^ 3) * ((-Real.log t) / t) := by
      field_simp [ht0.ne', hdpos.ne']
    rw [hEq, show t ^ (p - 3) / t * (-Real.log t) = t ^ (p - 3) * ((-Real.log t) / t) by ring]
    exact mul_le_mul_of_nonneg_right hbd (div_nonneg hlog ht0.le)
  have hder : ∀ t ∈ Set.uIcc (1 / N) 1,
      HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2 / (2 * (1 - Real.log s / 6) ^ 2))
        ((-Real.log t) / (t * (1 - Real.log t / 6) ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have hdpos : 0 < 1 - Real.log t / 6 := hden_pos t ht
    have hnum : HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2) (-(2 * Real.log t * t⁻¹)) t := by
      have hd := ((Real.hasDerivAt_log ht0.ne').pow 2).neg
      change HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2) _ t at hd
      convert hd using 1
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have hden : HasDerivAt (fun s : ℝ => 2 * (1 - Real.log s / 6) ^ 2)
        (2 * (2 * (1 - Real.log t / 6) * (-(t⁻¹ / 6)))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - Real.log s / 6) (-(t⁻¹ / 6)) t := by
        simpa using ((Real.hasDerivAt_log ht0.ne').div_const 6).const_sub 1
      have h2 := (h1.pow 2).const_mul 2
      change HasDerivAt (fun s : ℝ => 2 * (1 - Real.log s / 6) ^ 2) _ t at h2
      convert h2 using 1
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have hd := hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdpos.ne'))
    change HasDerivAt (fun s : ℝ => -(Real.log s) ^ 2 / (2 * (1 - Real.log s / 6) ^ 2)) _ t at hd
    convert hd using 1
    field_simp [ht0.ne', hdpos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontR.intervalIntegrable_of_Icc hc1)] at hle
  have hlog_inv : Real.log (1 / N) = -Real.log N := by simp
  have hrhs : -(Real.log 1) ^ 2 / (2 * (1 - Real.log 1 / 6) ^ 2) -
      -(Real.log (1 / N)) ^ 2 / (2 * (1 - Real.log (1 / N) / 6) ^ 2) =
      (Real.log N) ^ 2 / (2 * (1 + Real.log N / 6) ^ 2) := by
    rw [Real.log_one, hlog_inv]; ring
  rw [hrhs] at hle
  exact hle

private lemma sq_div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (2 * (1 + a / 6) ^ 2) ≤ b ^ 2 / (2 * (1 + b / 6) ^ 2) := by
  have hb : 0 ≤ b := ha.trans hab
  have hda : 0 < 1 + a / 6 := by linarith
  have hdb : 0 < 1 + b / 6 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : a * (1 + b / 6) ≤ b * (1 + a / 6) := by nlinarith
  have h2 : (a * (1 + b / 6)) ^ 2 ≤ (b * (1 + a / 6)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-! ### 4. Algebraic fourth-derivative & moment bounds -/

private lemma quad_nonneg_of_disc {A B C v : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (hB : 0 ≤ B ∨ B ^ 2 ≤ 4 * A * C) : 0 ≤ A * v ^ 2 + B * v + C := by
  rcases hB with hB | hB
  · nlinarith [sq_nonneg v]
  · rcases hA.eq_or_lt with rfl | hApos
    · have : B = 0 := by nlinarith
      subst this; linarith
    · have hsq : 0 ≤ (2 * A * v + B) ^ 2 := sq_nonneg _
      nlinarith

private lemma neg_h2_d4_le_twenty {p t : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    -(lp (p - 4) (p * (p - 1) * (p - 2) * (p - 3))
        (2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6))
        (2 * (6 * p ^ 2 - 18 * p + 11)) t) ≤
      20 * (t ^ (p - 4) * (-Real.log t)) := by
  unfold lp
  set v := -Real.log t
  have hv : 0 ≤ v := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have htp : 0 ≤ t ^ (p - 4) := Real.rpow_nonneg ht0.le _
  set A := p * (p - 1) * (p - 2) * (p - 3)
  set C1 := 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)
  set C0 := 2 * (6 * p ^ 2 - 18 * p + 11)
  have hA : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ p - 1 := by linarith
    have : 0 ≤ p - 2 := by linarith
    have : 0 ≤ p - 3 := by linarith
    positivity
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]; nlinarith [sq_nonneg (p - 3)]
  have hgoal : 0 ≤ A * v ^ 2 + (20 - C1) * v + C0 := by
    apply quad_nonneg_of_disc hA hC0 hv
    by_cases hcut : p ≤ 63 / 20
    · left
      dsimp [C1]
      set q := p - 3
      have hq0 : 0 ≤ q := by linarith
      have hq1 : q ≤ 3 / 20 := by linarith
      have hq2 : q ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by nlinarith
      have hq3 : q ^ 3 ≤ (3 / 20 : ℝ) ^ 3 := by nlinarith
      have heq : 20 - 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
          8 - 44 * q - 36 * q ^ 2 - 8 * q ^ 3 := by dsimp [q]; ring
      rw [heq]; linarith
    · right
      push Not at hcut
      set a := (p - 63 / 20) / (17 / 20)
      set b := (4 - p) / (17 / 20)
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hp_eq : p = (63 / 20 : ℝ) * b + 4 * a := by dsimp [a, b]; ring
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hdisc : 4 * A * C0 - (20 - C1) ^ 2 =
          (515942531 : ℝ) / 4000000 * b ^ 6 +
          (75938831 : ℝ) / 40000 * a * b ^ 5 +
          (30544763 : ℝ) / 4000 * a ^ 2 * b ^ 4 +
          (338364 : ℝ) / 25 * a ^ 3 * b ^ 3 +
          (575291 : ℝ) / 50 * a ^ 4 * b ^ 2 +
          (4164 : ℝ) * a ^ 5 * b +
          (320 : ℝ) * a ^ 6 := by
        dsimp [A, C1, C0]
        rw [hp_eq, show b = 1 - a by linarith]
        ring
      have hpos : 0 ≤ 4 * A * C0 - (20 - C1) ^ 2 := by rw [hdisc]; positivity
      linarith
  have hlog : Real.log t = -v := by dsimp [v]; ring
  rw [hlog]
  have h1 : -(t ^ (p - 4) * (A * (-v) ^ 2 + C1 * (-v) + C0)) =
      20 * (t ^ (p - 4) * v) - t ^ (p - 4) * (A * v ^ 2 + (20 - C1) * v + C0) := by ring
  rw [h1]
  nlinarith

/-! ### 5. Exact moment bounds for `S`, `M₁`, `M₂` from trapezoid formulas -/

private lemma sum_w_eq_lp (n : ℕ) (N p : ℝ) (hN : 0 < N) :
    ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) =
      ∑ k ∈ Icc 1 n, lp p 0 0 1 ((k : ℝ) / N) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1)
  unfold lp
  rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
  ring_nf

private lemma sum_wg_eq_lp (n : ℕ) (N p : ℝ) (hN : 0 < N) :
    ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) * (Real.log N - Real.log k) =
      ∑ k ∈ Icc 1 n, lp p 0 (-1) 0 ((k : ℝ) / N) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1)
  unfold lp
  rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
  ring_nf

private lemma sum_wg2_eq_lp (n : ℕ) (N p : ℝ) (hN : 0 < N) :
    ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2 =
      ∑ k ∈ Icc 1 n, lp p 1 0 0 ((k : ℝ) / N) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1)
  unfold lp
  rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
  ring_nf

private lemma S_upper_of_g (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (p a : ℝ) (hp : 0 < p) (ha_eq : a = 1 / (p + 1)) (g : ℝ → ℝ)
    (hcg : ContinuousOn g (Set.Icc (1 / N) 1))
    (hg0 : ∀ t ∈ Set.Icc (1 / N) 1, 0 ≤ g t)
    (hg : ∀ t ∈ Set.Icc (1 / N) 1,
      -(p * (p - 1) * (p - 2) * (p - 3) * t ^ (p - 4)) ≤ g t) :
    ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) ≤
      a * N - 1 / 2 + p / (12 * N) +
        N ^ (-p) * (1 / 2 - a - p / 12) +
        (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) := by
  have hN : (0 : ℝ) < N := by rw [hN_eq]; positivity
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN).mpr (by rw [hN_eq]; linarith)
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [sum_w_eq_lp n N p hN]
  have h := trapezoid_tail_upper n hn N hN_eq
    (lp p 0 0 1)
    (lp (p - 1) 0 0 p)
    (lp (p - 2) 0 0 (p * (p - 1)))
    (lp (p - 3) 0 0 (p * (p - 1) * (p - 2)))
    (lp (p - 4) 0 0 (p * (p - 1) * (p - 2) * (p - 3)))
    g
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) hcg
    (fun t ht => by convert lp_deriv p 0 0 1 t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 1) 0 0 p t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 2) 0 0 (p * (p - 1)) t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 3) 0 0 (p * (p - 1) * (p - 2)) t (hc0.trans ht.1) using 2 <;> ring)
    hg0
    (fun t ht => by
      have heq : lp (p - 4) 0 0 (p * (p - 1) * (p - 2) * (p - 3)) t =
          p * (p - 1) * (p - 2) * (p - 3) * t ^ (p - 4) := by unfold lp; ring
      rw [heq]; exact hg t ht)
  have hint : ∫ t in (1 / N)..1, lp p 0 0 1 t = a * (1 - (1 / N) ^ (p + 1)) := by
    have hi := lp_integral (p + 1) 0 0 a (1 / N) hc0 hc1
    have hfn : lp (p + 1 - 1) ((p + 1) * 0) (2 * 0 + (p + 1) * 0) (0 + (p + 1) * a) =
        lp p 0 0 1 := by
      funext t; unfold lp; rw [show p + 1 - 1 = p by ring, ha_eq]; field_simp [hp1]; ring
    rw [hfn] at hi
    rw [hi]; unfold lp; ring
  have hN_pow : N * ((1 / N) ^ (p + 1)) = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one hN.ne']
    field_simp [hN.ne']
  have hN_m1 : (1 / N) ^ (p - 1) / N = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p - 1) = -p + 1 by ring, Real.rpow_add_one hN.ne']
    field_simp [hN.ne']
  have heval : N * (∫ t in (1 / N)..1, lp p 0 0 1 t) - lp p 0 0 1 1 / 2 +
      lp p 0 0 1 (1 / N) / 2 + (lp (p - 1) 0 0 p 1 - lp (p - 1) 0 0 p (1 / N)) / (12 * N) =
      a * N - 1 / 2 + p / (12 * N) + N ^ (-p) * (1 / 2 - a - p / 12) := by
    rw [hint]
    unfold lp
    simp only [Real.one_rpow, Real.log_one, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
    have h1 : N * (a * (1 - (1 / N) ^ (p + 1))) = a * N - a * N ^ (-p) := by
      rw [← hN_pow]; ring
    have h2 : (p - (1 / N) ^ (p - 1) * p) / (12 * N) = p / (12 * N) - p * N ^ (-p) / 12 := by
      rw [← hN_m1]; ring
    rw [h1, h2, inv_rpow_eq_rpow_neg hN]
    ring
  linarith only [h, heval]

private lemma M1_lower_of_g (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (p a : ℝ) (hp : 0 < p) (ha_eq : a = 1 / (p + 1)) (g : ℝ → ℝ)
    (hcg : ContinuousOn g (Set.Icc (1 / N) 1))
    (hg0 : ∀ t ∈ Set.Icc (1 / N) 1, 0 ≤ g t)
    (hg : ∀ t ∈ Set.Icc (1 / N) 1,
      lp (p - 4) 0 (-(p * (p - 1) * (p - 2) * (p - 3)))
        (-(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)) t ≤ g t) :
    a ^ 2 * N - 1 / (12 * N) +
      N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) -
      (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) ≤
      ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) * (Real.log N - Real.log k) := by
  have hN : (0 : ℝ) < N := by rw [hN_eq]; positivity
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN).mpr (by rw [hN_eq]; linarith)
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [sum_wg_eq_lp n N p hN]
  have h := trapezoid_tail_lower n hn N hN_eq
    (lp p 0 (-1) 0)
    (lp (p - 1) 0 (-p) (-1))
    (lp (p - 2) 0 (-(p * (p - 1))) (-(2 * p - 1)))
    (lp (p - 3) 0 (-(p * (p - 1) * (p - 2))) (-(3 * p ^ 2 - 6 * p + 2)))
    (lp (p - 4) 0 (-(p * (p - 1) * (p - 2) * (p - 3))) (-(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)))
    g
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) hcg
    (fun t ht => by convert lp_deriv p 0 (-1) 0 t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 1) 0 (-p) (-1) t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 2) 0 (-(p * (p - 1))) (-(2 * p - 1)) t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 3) 0 (-(p * (p - 1) * (p - 2))) (-(3 * p ^ 2 - 6 * p + 2)) t (hc0.trans ht.1) using 2 <;> ring)
    hg0 hg
  have hlog_inv : Real.log (1 / N) = -Real.log N := by simp
  have hint : ∫ t in (1 / N)..1, lp p 0 (-1) 0 t =
      a ^ 2 - (1 / N) ^ (p + 1) * (a * Real.log N + a ^ 2) := by
    have hi := lp_integral (p + 1) 0 (-a) (a ^ 2) (1 / N) hc0 hc1
    have hfn : lp (p + 1 - 1) ((p + 1) * 0) (2 * 0 + (p + 1) * (-a)) (-a + (p + 1) * a ^ 2) =
        lp p 0 (-1) 0 := by
      funext t; unfold lp; rw [show p + 1 - 1 = p by ring, ha_eq]; field_simp [hp1]; ring
    rw [hfn] at hi
    rw [hi]; unfold lp; rw [hlog_inv]; ring
  have hN_pow : N * ((1 / N) ^ (p + 1)) = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one hN.ne']
    field_simp [hN.ne']
  have hN_m1 : (1 / N) ^ (p - 1) / N = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p - 1) = -p + 1 by ring, Real.rpow_add_one hN.ne']
    field_simp [hN.ne']
  have heval : N * (∫ t in (1 / N)..1, lp p 0 (-1) 0 t) - lp p 0 (-1) 0 1 / 2 +
      lp p 0 (-1) 0 (1 / N) / 2 + (lp (p - 1) 0 (-p) (-1) 1 - lp (p - 1) 0 (-p) (-1) (1 / N)) / (12 * N) =
      a ^ 2 * N - 1 / (12 * N) + N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) := by
    rw [hint]
    unfold lp
    simp only [Real.one_rpow, Real.log_one, hlog_inv, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    have h1 : N * (a ^ 2 - (1 / N) ^ (p + 1) * (a * Real.log N + a ^ 2)) =
        a ^ 2 * N - N ^ (-p) * (a * Real.log N + a ^ 2) := by
      rw [← hN_pow]; ring
    have h2 : (-1 - (1 / N) ^ (p - 1) * (-p * -Real.log N + -1)) / (12 * N) =
        -1 / (12 * N) - N ^ (-p) * (p * Real.log N - 1) / 12 := by
      rw [← hN_m1]; ring
    rw [h1, h2, inv_rpow_eq_rpow_neg hN]
    ring
  linarith only [h, heval]

private lemma M2_upper_of_g (n : ℕ) (hn : 1 ≤ n) (N : ℝ) (hN_eq : N = (n : ℝ) + 1)
    (p a : ℝ) (hp : 0 < p) (ha_eq : a = 1 / (p + 1)) (g : ℝ → ℝ)
    (hcg : ContinuousOn g (Set.Icc (1 / N) 1))
    (hg0 : ∀ t ∈ Set.Icc (1 / N) 1, 0 ≤ g t)
    (hg : ∀ t ∈ Set.Icc (1 / N) 1,
      -(lp (p - 4) (p * (p - 1) * (p - 2) * (p - 3))
          (2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6))
          (2 * (6 * p ^ 2 - 18 * p + 11)) t) ≤ g t) :
    ∑ k ∈ Icc 1 n, Real.exp (p * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2 ≤
      2 * a ^ 3 * N +
      N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) +
      (∫ t in (1 / N)..1, g t) / (384 * N ^ 3) := by
  have hN : (0 : ℝ) < N := by rw [hN_eq]; positivity
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN).mpr (by rw [hN_eq]; linarith)
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [sum_wg2_eq_lp n N p hN]
  have h := trapezoid_tail_upper n hn N hN_eq
    (lp p 1 0 0)
    (lp (p - 1) p 2 0)
    (lp (p - 2) (p * (p - 1)) (4 * p - 2) 2)
    (lp (p - 3) (p * (p - 1) * (p - 2)) (2 * (3 * p ^ 2 - 6 * p + 2)) (6 * p - 6))
    (lp (p - 4) (p * (p - 1) * (p - 2) * (p - 3))
      (2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6))
      (2 * (6 * p ^ 2 - 18 * p + 11)))
    g
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) (lp_continuousOn _ _ _ _ _ hc0)
    (lp_continuousOn _ _ _ _ _ hc0) hcg
    (fun t ht => by convert lp_deriv p 1 0 0 t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 1) p 2 0 t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 2) (p * (p - 1)) (4 * p - 2) 2 t (hc0.trans ht.1) using 2 <;> ring)
    (fun t ht => by convert lp_deriv (p - 3) (p * (p - 1) * (p - 2)) (2 * (3 * p ^ 2 - 6 * p + 2)) (6 * p - 6) t (hc0.trans ht.1) using 2 <;> ring)
    hg0 hg
  have hlog_inv : Real.log (1 / N) = -Real.log N := by simp
  have hint : ∫ t in (1 / N)..1, lp p 1 0 0 t =
      2 * a ^ 3 - (1 / N) ^ (p + 1) * (a * (Real.log N) ^ 2 + 2 * a ^ 2 * Real.log N + 2 * a ^ 3) := by
    have hi := lp_integral (p + 1) a (-2 * a ^ 2) (2 * a ^ 3) (1 / N) hc0 hc1
    have hfn : lp (p + 1 - 1) ((p + 1) * a) (2 * a + (p + 1) * (-2 * a ^ 2))
        (-2 * a ^ 2 + (p + 1) * (2 * a ^ 3)) = lp p 1 0 0 := by
      funext t; unfold lp; rw [show p + 1 - 1 = p by ring, ha_eq]; field_simp [hp1]; ring
    rw [hfn] at hi
    rw [hi]; unfold lp; rw [hlog_inv]; ring
  have hN_pow : N * ((1 / N) ^ (p + 1)) = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one hN.ne']
    field_simp [hN.ne']
  have hN_m1 : (1 / N) ^ (p - 1) / N = N ^ (-p) := by
    rw [inv_rpow_eq_rpow_neg hN, show -(p - 1) = -p + 1 by ring, Real.rpow_add_one hN.ne']
    field_simp [hN.ne']
  have heval : N * (∫ t in (1 / N)..1, lp p 1 0 0 t) - lp p 1 0 0 1 / 2 +
      lp p 1 0 0 (1 / N) / 2 + (lp (p - 1) p 2 0 1 - lp (p - 1) p 2 0 (1 / N)) / (12 * N) =
      2 * a ^ 3 * N + N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) := by
    rw [hint]
    unfold lp
    simp only [Real.one_rpow, Real.log_one, hlog_inv, zero_mul, mul_zero, add_zero, one_mul,
      zero_pow (by norm_num : 2 ≠ 0)]
    have h1 : N * (2 * a ^ 3 - (1 / N) ^ (p + 1) * (a * Real.log N ^ 2 + 2 * a ^ 2 * Real.log N + 2 * a ^ 3)) =
        2 * a ^ 3 * N - N ^ (-p) * (a * Real.log N ^ 2 + 2 * a ^ 2 * Real.log N + 2 * a ^ 3) := by
      rw [← hN_pow]; ring
    have h2 : (0 - (1 / N) ^ (p - 1) * (p * (-Real.log N) ^ 2 + 2 * -Real.log N)) / (12 * N) =
        -N ^ (-p) * (p * Real.log N ^ 2 - 2 * Real.log N) / 12 := by
      rw [← hN_m1]; ring
    rw [h1, h2, inv_rpow_eq_rpow_neg hN]
    ring
  linarith only [h, heval]

/-! ### 6. Monotonicity & linearization of `Q(S, M₁, M₂)` -/

private lemma cauchy_schwarz_moments (n : ℕ) (w g : ℕ → ℝ) (hw : ∀ k ∈ Icc 1 n, 0 ≤ w k) :
    (∑ k ∈ Icc 1 n, w k * g k) ^ 2 ≤
      (∑ k ∈ Icc 1 n, w k) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 n)
    (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k) * g k)
  have hL : ∑ k ∈ Icc 1 n, Real.sqrt (w k) * (Real.sqrt (w k) * g k) =
      ∑ k ∈ Icc 1 n, w k * g k := by
    apply Finset.sum_congr rfl; intro k hk
    rw [← mul_assoc, Real.mul_self_sqrt (hw k hk)]
  have hR1 : ∑ k ∈ Icc 1 n, Real.sqrt (w k) ^ 2 = ∑ k ∈ Icc 1 n, w k := by
    apply Finset.sum_congr rfl; intro k hk
    exact Real.sq_sqrt (hw k hk)
  have hR2 : ∑ k ∈ Icc 1 n, (Real.sqrt (w k) * g k) ^ 2 = ∑ k ∈ Icc 1 n, w k * g k ^ 2 := by
    apply Finset.sum_congr rfl; intro k hk
    rw [mul_pow, Real.sq_sqrt (hw k hk)]
  simpa only [hL, hR1, hR2] using h

private lemma Q_mono {S M1 M2 SU M1L M2U : ℝ}
    (hS0 : 0 ≤ S) (hM20 : 0 ≤ M2) (hCS : M1 ^ 2 ≤ S * M2)
    (hS : S ≤ SU) (hM1L : 0 ≤ M1L) (hM1 : M1L ≤ M1) (hM2 : M2 ≤ M2U) :
    (1 + 2 * SU) * M1L ^ 2 - SU * (1 + SU) * M2U ≤
      (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
  have step1 : (1 + 2 * SU) * M1 ^ 2 - SU * (1 + SU) * M2 ≤
      (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
    have hdiff : ((1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2) -
        ((1 + 2 * SU) * M1 ^ 2 - SU * (1 + SU) * M2) =
        (SU - S) * ((1 + S + SU) * M2 - 2 * M1 ^ 2) := by ring
    have hfac : 0 ≤ (1 + S + SU) * M2 - 2 * M1 ^ 2 := by nlinarith only [hS0, hM20, hCS, hS]
    nlinarith only [hdiff, hfac, hS]
  have step2 : (1 + 2 * SU) * M1L ^ 2 - SU * (1 + SU) * M2 ≤
      (1 + 2 * SU) * M1 ^ 2 - SU * (1 + SU) * M2 := by
    have hsq : M1L ^ 2 ≤ M1 ^ 2 := pow_le_pow_left₀ hM1L hM1 2
    nlinarith only [hsq, hS0, hS]
  have step3 : (1 + 2 * SU) * M1L ^ 2 - SU * (1 + SU) * M2U ≤
      (1 + 2 * SU) * M1L ^ 2 - SU * (1 + SU) * M2 := by
    have hprod : 0 ≤ SU * (1 + SU) := by nlinarith only [hS0, hS]
    nlinarith only [hprod, hM2]
  linarith only [step1, step2, step3]

private lemma Q_base_identity (N p a : ℝ) (hN : N ≠ 0) (hp : p + 1 ≠ 0) (ha : a = 1 / (p + 1)) :
    let S0 := a * N - 1 / 2 + p / (12 * N)
    let M10 := a ^ 2 * N - 1 / (12 * N)
    let M20 := 2 * a ^ 3 * N
    (1 + 2 * S0) * M10 ^ 2 - S0 * (1 + S0) * M20 =
      a ^ 4 * N / 6 - (2 * p ^ 2 - 1) * a ^ 3 / (72 * N) + p / (864 * N ^ 3) := by
  dsimp only
  rw [ha]
  field_simp [hN, hp]
  ring

private lemma Q_linearize {N p a dS d1 d2 fac_S S_fac : ℝ}
    (hN7 : 7 ≤ N) (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (ha_eq : a = 1 / (p + 1))
    (hdS : 0 ≤ dS) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hfac : 2 + p * (p + 1) / (6 * N ^ 2) ≤ fac_S)
    (hSfac : (fac_S + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤ S_fac)
    (hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * fac_S * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + S_fac * N * dS ≤ 1 / 6) :
    0 ≤ (a ^ 2 * N - 1 / (12 * N)) - d1 ∧
      0 ≤ (1 + 2 * ((a * N - 1 / 2 + p / (12 * N)) + dS)) * ((a ^ 2 * N - 1 / (12 * N)) - d1) ^ 2 -
          ((a * N - 1 / 2 + p / (12 * N)) + dS) * (1 + ((a * N - 1 / 2 + p / (12 * N)) + dS)) *
            (2 * a ^ 3 * N + d2) := by
  have hN0 : 0 < N := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have ha : 0 < a := by rw [ha_eq]; positivity
  set S0 := a * N - 1 / 2 + p / (12 * N)
  set M10 := a ^ 2 * N - 1 / (12 * N)
  set M20 := 2 * a ^ 3 * N
  have h12S0_eq : 1 + 2 * S0 = (2 + p * (p + 1) / (6 * N ^ 2)) * (a * N) := by
    dsimp [S0]; rw [ha_eq]; field_simp [hN0.ne', hp1.ne']; ring
  have h12S0 : 1 + 2 * S0 ≤ fac_S * (a * N) := by
    rw [h12S0_eq]
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have h12S0_pos : 0 ≤ 1 + 2 * S0 := by rw [h12S0_eq]; positivity
  have hfac2 : 2 ≤ fac_S := le_trans (by linarith [show 0 ≤ p * (p + 1) / (6 * N ^ 2) by positivity]) hfac
  have hM10_le : M10 ≤ a ^ 2 * N := by dsimp [M10]; linarith [show 0 < 1 / (12 * N) by positivity]
  have ha_ge : 1 / 5 ≤ a := by rw [ha_eq, div_le_div_iff₀ (by norm_num) hp1]; linarith
  have ha2_ge : 1 / 25 ≤ a ^ 2 := by nlinarith only [ha_ge]
  have h12N_le : 1 / (12 * N) ≤ 1 / 84 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hM10_ge : 1 / 4 ≤ M10 := by
    have h1 : 7 / 25 ≤ a ^ 2 * N := by nlinarith only [ha2_ge, hN7]
    dsimp [M10]; linarith only [h1, h12N_le]
  have hS0_prod : S0 * (1 + S0) ≤ a ^ 2 * N ^ 2 := by
    have h1 : S0 * (1 + S0) - a ^ 2 * N ^ 2 =
        (p / (6 * (p + 1)) - 1 / 4) + p ^ 2 / (144 * N ^ 2) := by
      dsimp [S0]; rw [ha_eq]; field_simp [hN0.ne', hp1.ne']; ring
    have h2 : p / (6 * (p + 1)) ≤ 2 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : p ^ 2 / (144 * N ^ 2) ≤ 16 / (144 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hp2, hp4, hN7]
    linarith only [h1, h2, h3]
  have hS_prod : (1 + 2 * S0 + dS) * (M20 + d2) ≤ S_fac * (a ^ 4 * N ^ 2) := by
    have h1 : 1 + 2 * S0 + dS ≤ (fac_S + dS * (p + 1) / N) * (a * N) := by
      have : dS = (dS * (p + 1) / N) * (a * N) := by rw [ha_eq]; field_simp [hN0.ne', hp1.ne']
      linarith only [h12S0, this]
    have h2 : M20 + d2 ≤ (2 + d2 * (p + 1) ^ 3 / N) * (a ^ 3 * N) := by
      have : d2 = (d2 * (p + 1) ^ 3 / N) * (a ^ 3 * N) := by rw [ha_eq]; field_simp [hN0.ne', hp1.ne']
      dsimp [M20]; linarith only [this]
    have h4 : 0 ≤ M20 + d2 := by dsimp [M20]; positivity
    have h5 : 0 ≤ fac_S + dS * (p + 1) / N := by positivity
    calc
      (1 + 2 * S0 + dS) * (M20 + d2)
          ≤ ((fac_S + dS * (p + 1) / N) * (a * N)) * ((2 + d2 * (p + 1) ^ 3 / N) * (a ^ 3 * N)) :=
            mul_le_mul h1 h2 h4 (by positivity)
      _ = ((fac_S + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N)) * (a ^ 4 * N ^ 2) := by ring
      _ ≤ S_fac * (a ^ 4 * N ^ 2) := mul_le_mul_of_nonneg_right hSfac (by positivity)
  have hM1L_nonneg : 0 ≤ M10 - d1 := by
    have hq0 : 0 ≤ (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) := by
      apply div_nonneg _ (by positivity); nlinarith only [hp2]
    have hpd2 : 0 ≤ (p + 1) ^ 2 * N * d2 := by positivity
    have hSfac0 : 0 ≤ S_fac := le_trans (by positivity) hSfac
    have hpdS : 0 ≤ S_fac * N * dS := by positivity
    have hpen1 : 2 * fac_S * (p + 1) * N * d1 ≤ 1 / 6 := by linarith only [hmain, hq0, hpd2, hpdS]
    have h84d1 : 84 * d1 ≤ 1 / 6 := by
      have hcoef : 84 ≤ 2 * fac_S * (p + 1) * N := by
        have hA : 12 ≤ 2 * fac_S * (p + 1) := by nlinarith only [hfac2, hp2]
        nlinarith only [hA, hN7]
      nlinarith only [hcoef, hd1, hpen1]
    linarith only [hM10_ge, h84d1]
  refine ⟨hM1L_nonneg, ?_⟩
  have hbase := Q_base_identity N p a hN0.ne' hp1.ne' ha_eq
  dsimp only at hbase
  have hexpand :
      (1 + 2 * (S0 + dS)) * (M10 - d1) ^ 2 - (S0 + dS) * (1 + (S0 + dS)) * (M20 + d2) =
      ((1 + 2 * S0) * M10 ^ 2 - S0 * (1 + S0) * M20) +
      (1 + 2 * S0) * d1 ^ 2 + 2 * dS * (M10 - d1) ^ 2 -
      2 * (1 + 2 * S0) * M10 * d1 - S0 * (1 + S0) * d2 - (1 + 2 * S0 + dS) * (M20 + d2) * dS := by
    ring
  rw [hexpand, hbase]
  have hterm1 : 2 * (1 + 2 * S0) * M10 * d1 ≤ (2 * fac_S * (p + 1) * N * d1) * (a ^ 4 * N) := by
    have hM10_nn : 0 ≤ M10 := by linarith only [hM10_ge]
    have h0 : (1 + 2 * S0) * M10 ≤ (fac_S * (a * N)) * (a ^ 2 * N) :=
      mul_le_mul h12S0 hM10_le hM10_nn (by positivity)
    have h1 : 2 * (1 + 2 * S0) * M10 * d1 ≤ 2 * (fac_S * (a * N)) * (a ^ 2 * N) * d1 := by
      nlinarith only [h0, hd1]
    have heq : 2 * (fac_S * (a * N)) * (a ^ 2 * N) * d1 =
        (2 * fac_S * (p + 1) * N * d1) * (a ^ 4 * N) := by
      rw [ha_eq]; field_simp [hp1.ne']
    linarith only [h1, heq]
  have hterm2 : S0 * (1 + S0) * d2 ≤ ((p + 1) ^ 2 * N * d2) * (a ^ 4 * N) := by
    have h0 : S0 * (1 + S0) * d2 ≤ (a ^ 2 * N ^ 2) * d2 := mul_le_mul_of_nonneg_right hS0_prod hd2
    have heq : (a ^ 2 * N ^ 2) * d2 = ((p + 1) ^ 2 * N * d2) * (a ^ 4 * N) := by
      rw [ha_eq]; field_simp [hp1.ne']
    linarith only [h0, heq]
  have hterm3 : (1 + 2 * S0 + dS) * (M20 + d2) * dS ≤ (S_fac * N * dS) * (a ^ 4 * N) := by
    have h0 := mul_le_mul_of_nonneg_right hS_prod hdS
    have heq : S_fac * (a ^ 4 * N ^ 2) * dS = (S_fac * N * dS) * (a ^ 4 * N) := by ring
    linarith only [h0, heq]
  have hq0_eq : (2 * p ^ 2 - 1) * a ^ 3 / (72 * N) =
      ((2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2)) * (a ^ 4 * N) := by
    rw [ha_eq]; field_simp [hN0.ne', hp1.ne']
  have hmul := mul_le_mul_of_nonneg_right hmain (show 0 ≤ a ^ 4 * N by positivity)
  have hpos_tail : 0 ≤ p / (864 * N ^ 3) := by positivity
  have hsq1 : 0 ≤ (1 + 2 * S0) * d1 ^ 2 := by positivity
  have hsq2 : 0 ≤ 2 * dS * (M10 - d1) ^ 2 := by positivity
  rw [hq0_eq]
  have hmul' : ((2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2)) * (a ^ 4 * N) +
      (2 * fac_S * (p + 1) * N * d1) * (a ^ 4 * N) +
      ((p + 1) ^ 2 * N * d2) * (a ^ 4 * N) +
      (S_fac * N * dS) * (a ^ 4 * N) ≤ a ^ 4 * N / 6 := by
    linarith only [hmul]
  linarith only [hterm1, hterm2, hterm3, hmul', hpos_tail, hsq1, hsq2]

/-! ### 7. The four half-unit intervals on `[2, 4]` -/

private lemma cb0_le_three_fivehundred {p : ℝ} (hp2 : 2 ≤ p) :
    1 / 2 - 1 / (p + 1) - p / 12 ≤ 3 / 500 := by
  have hp1 : 0 < p + 1 := by linarith
  have h1 : 1 / 2 - 1 / (p + 1) - p / 12 = (p - 2) * (3 - p) / (12 * (p + 1)) := by
    field_simp [hp1.ne']; ring
  rw [h1, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (500 * p - 1232)]

private lemma cb0_nonneg {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    0 ≤ 1 / 2 - 1 / (p + 1) - p / 12 := by
  have hp1 : 0 < p + 1 := by linarith
  have h1 : 1 / 2 - 1 / (p + 1) - p / 12 = (p - 2) * (3 - p) / (12 * (p + 1)) := by
    field_simp [hp1.ne']; ring
  rw [h1]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

private lemma cb0_nonpos {p : ℝ} (hp3 : 3 ≤ p) :
    1 / 2 - 1 / (p + 1) - p / 12 ≤ 0 := by
  have hp1 : 0 < p + 1 := by linarith
  have h1 : 1 / 2 - 1 / (p + 1) - p / 12 = (p - 2) * (3 - p) / (12 * (p + 1)) := by
    field_simp [hp1.ne']; ring
  rw [h1]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-! #### Region 1: `p ∈ [2, 5/2]` -/

private lemma region1_poly {N u p : ℝ} (hN7 : 7 ≤ N) (hu4 : u ^ 4 = N) (hu_ge : 13 / 8 ≤ u)
    (hp2 : 2 ≤ p) (hp25 : p ≤ 5 / 2) :
    let L := 2 * u - 6 / 5
    let b0 := L ^ 2 * (3 / 500) + 2 * L * (1 / 588) - 3 / 100
    let dS := (1 / u ^ 8) * (3 / 500 + (15 / 8) / 384)
    let d1 := (1 / u ^ 8) * (1 / 36 + (5 / 2) * L / 384)
    let d2 := (1 / u ^ 8) * (b0 + (L ^ 3 / 3 + 2 * L) / 384)
    0 ≤ b0 ∧
    2 + p * (p + 1) / (6 * N ^ 2) ≤ 205 / 100 ∧
    ((205 / 100 : ℝ) + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤ 9 / 2 ∧
    (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤ 1 / 6 := by
  intro L b0 dS d1 d2
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  set t := u - 13 / 8
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hu_eq : u = 13 / 8 + t := by dsimp [t]; ring
  have hb0_pos : 0 ≤ b0 := by
    have : b0 = (64321 : ℝ) / 29400000 + (20581 : ℝ) / 367500 * t + (3 : ℝ) / 125 * t ^ 2 := by
      dsimp [b0, L]; rw [hu_eq]; ring
    rw [this]; positivity
  have hfac : 2 + p * (p + 1) / (6 * N ^ 2) ≤ 205 / 100 := by
    have h1 : p * (p + 1) ≤ 35 / 4 := by nlinarith only [hp2, hp25]
    have h2 : 49 ≤ N ^ 2 := by nlinarith only [hN7]
    have h3 : p * (p + 1) / (6 * N ^ 2) ≤ (35 / 4) / (6 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1, h2]
    linarith only [h3]
  have hSfac : ((205 / 100 : ℝ) + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤ 9 / 2 := by
    have hdS_sm : dS * (p + 1) / N ≤ 1 / 100 := by
      have hu8 : (49 : ℝ) ≤ u ^ 8 := by
        have : u ^ 8 = N ^ 2 := by rw [← hu4]; ring
        rw [this]; nlinarith only [hN7]
      have hinv : 1 / u ^ 8 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) hu8
      have h1 : dS ≤ (1 / 49) * (1 / 80) := by dsimp [dS]; linarith only [hinv]
      have h2 : (p + 1) / N ≤ (7 / 2) / 7 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hN7
      have hdS0 : 0 ≤ dS := by dsimp [dS]; positivity
      have h20 : 0 ≤ (p + 1) / N := by positivity
      have hprod := mul_le_mul h1 h2 h20 (by norm_num)
      have heq : dS * ((p + 1) / N) = dS * (p + 1) / N := by ring
      linarith only [hprod, heq]
    have hd2_sm : d2 * (p + 1) ^ 3 / N ≤ 7 / 40 := by
      have hL_le : L ≤ 2 * u := by dsimp [L]; linarith
      have hL2_le : L ^ 2 ≤ 4 * u ^ 2 := by
        have := pow_le_pow_left₀ hL0 hL_le 2; linarith only [this]
      have hL3_le : L ^ 3 ≤ 8 * u ^ 3 := by
        have := pow_le_pow_left₀ hL0 hL_le 3; linarith only [this]
      have hb0_le : b0 ≤ (3 / 500) * (4 * u ^ 2) + (2 / 588) * (2 * u) := by
        dsimp [b0]; linarith only [hL2_le, hL_le]
      have hd2_u : d2 ≤ 1 / (5 * N) := by
        rw [← hu4]
        dsimp [d2]
        have hu8_pos : 0 < u ^ 8 := by positivity
        rw [one_div_mul_eq_div, div_le_div_iff₀ hu8_pos (by positivity)]
        have hpoly : 5 * ((3 / 500) * (4 * u ^ 2) + (2 / 588) * (2 * u) + (8 * u ^ 3 / 3 + 2 * (2 * u)) / 384) ≤ u ^ 4 := by
          have : u ^ 4 - 5 * ((3 / 500) * (4 * u ^ 2) + (2 / 588) * (2 * u) + (8 * u ^ 3 / 3 + 2 * (2 * u)) / 384) =
              (575058289 : ℝ) / 90316800 + (61765027 : ℝ) / 3763200 * t +
              (149323 : ℝ) / 9600 * t ^ 2 + (931 : ℝ) / 144 * t ^ 3 + t ^ 4 := by
            rw [hu_eq]; ring
          linarith [show 0 ≤ u ^ 4 - 5 * ((3 / 500) * (4 * u ^ 2) + (2 / 588) * (2 * u) +
            (8 * u ^ 3 / 3 + 2 * (2 * u)) / 384) by rw [this]; positivity]
        have hnum : b0 + (L ^ 3 / 3 + 2 * L) / 384 ≤
            (3 / 500) * (4 * u ^ 2) + (2 / 588) * (2 * u) + (8 * u ^ 3 / 3 + 2 * (2 * u)) / 384 := by
          linarith only [hb0_le, hL3_le, hL_le]
        have hu4_nn : 0 ≤ u ^ 4 := by positivity
        nlinarith only [hpoly, hnum, hu4_nn, show u ^ 4 * u ^ 4 = u ^ 8 by ring]
      have hp3 : (p + 1) ^ 3 ≤ (7 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hN2 : (49 : ℝ) ≤ N ^ 2 := by nlinarith only [hN7]
      have h1 : d2 * (p + 1) ^ 3 / N ≤ (1 / (5 * N)) * (343 / 8) / N := by
        apply div_le_div_of_nonneg_right _ hN0.le
        exact mul_le_mul hd2_u (by linarith only [hp3]) (by positivity) (by positivity)
      have h2 : (1 / (5 * N)) * (343 / 8) / N = 343 / (40 * N ^ 2) := by field_simp [hN0.ne']; ring
      have h3 : 343 / (40 * N ^ 2) ≤ 343 / (40 * 49) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hN2])
      linarith only [h1, h2, h3]
    have hdS0 : 0 ≤ dS * (p + 1) / N := by dsimp [dS]; positivity
    have hd20 : 0 ≤ d2 * (p + 1) ^ 3 / N := by dsimp [d2]; positivity
    nlinarith only [hdS_sm, hd2_sm, hdS0, hd20]
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤ 1 / 6 := by
    have hq0 : (2 * p ^ 2 - 1) * (p + 1) ≤ 81 / 2 := by
      have h1 : 2 * p ^ 2 - 1 ≤ 23 / 2 := by nlinarith only [hp2, hp25]
      have h2 : 0 ≤ 2 * p ^ 2 - 1 := by nlinarith only [hp2]
      nlinarith only [h1, h2, hp25]
    have hp1_sq : (p + 1) ^ 2 ≤ 49 / 4 := by nlinarith only [hp2, hp25]
    have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
    have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
    have ha1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) ≤ (81 / 2) / (72 * N ^ 2) :=
      div_le_div_of_nonneg_right hq0 (by positivity)
    have ha2 : 2 * (205 / 100) * (p + 1) * N * d1 ≤ 2 * (205 / 100) * (7 / 2) * N * d1 := by
      have : 0 ≤ N * d1 := mul_nonneg hN0.le hd1_nn
      nlinarith only [hp25, this]
    have ha3 : (p + 1) ^ 2 * N * d2 ≤ (49 / 4) * N * d2 := by
      have : 0 ≤ N * d2 := mul_nonneg hN0.le hd2_nn
      nlinarith only [hp1_sq, this]
    have hstep1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
        2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤
        (81 / 2) / (72 * N ^ 2) + 2 * (205 / 100) * (7 / 2) * N * d1 + (49 / 4) * N * d2 + (9 / 2) * N * dS := by
      linarith only [ha1, ha2, ha3]
    refine hstep1.trans ?_
    have hu8_pos : 0 < u ^ 8 := by positivity
    rw [← hu4]
    have hpoly : (1 / 6 : ℝ) * u ^ 8 - ((81 / 2) / 72 + u ^ 4 * (
          2 * (205 / 100) * (7 / 2) * (1 / 36 + (5 / 2) * L / 384) +
          (49 / 4) * (b0 + (L ^ 3 / 3 + 2 * L) / 384) +
          (9 / 2) * (3 / 500 + (15 / 8) / 384))) =
        (1694874964657 : ℝ) / 1258291200000 + (2485363462751 : ℝ) / 157286400000 * t +
        (908401251953 : ℝ) / 19660800000 * t ^ 2 + (514272669937 : ℝ) / 7372800000 * t ^ 3 +
        (57096305581 : ℝ) / 921600000 * t ^ 4 + (86583603 : ℝ) / 2560000 * t ^ 5 +
        (6459481 : ℝ) / 576000 * t ^ 6 + (1199 : ℝ) / 576 * t ^ 7 + (1 : ℝ) / 6 * t ^ 8 := by
      dsimp [b0, L]; rw [hu_eq]; ring
    have hpos : 0 ≤ (1 / 6 : ℝ) * u ^ 8 - ((81 / 2) / 72 + u ^ 4 * (
          2 * (205 / 100) * (7 / 2) * (1 / 36 + (5 / 2) * L / 384) +
          (49 / 4) * (b0 + (L ^ 3 / 3 + 2 * L) / 384) +
          (9 / 2) * (3 / 500 + (15 / 8) / 384))) := by
      rw [hpoly]; positivity
    have hmul : ((81 / 2) / (72 * (u ^ 4) ^ 2) +
        2 * (205 / 100) * (7 / 2) * u ^ 4 * d1 +
        (49 / 4) * u ^ 4 * d2 + (9 / 2) * u ^ 4 * dS) * u ^ 8 ≤ (1 / 6) * u ^ 8 := by
      have hlhs : ((81 / 2) / (72 * (u ^ 4) ^ 2) +
          2 * (205 / 100) * (7 / 2) * u ^ 4 * d1 +
          (49 / 4) * u ^ 4 * d2 + (9 / 2) * u ^ 4 * dS) * u ^ 8 =
          (81 / 2) / 72 + u ^ 4 * (
            2 * (205 / 100) * (7 / 2) * (1 / 36 + (5 / 2) * L / 384) +
            (49 / 4) * (b0 + (L ^ 3 / 3 + 2 * L) / 384) +
            (9 / 2) * (3 / 500 + (15 / 8) / 384)) := by
        dsimp [d1, d2, dS]; field_simp [hu0.ne']; ring
      linarith only [hlhs, hpos]
    exact le_of_mul_le_mul_right hmul hu8_pos
  exact ⟨hb0_pos, hfac, hSfac, hmain⟩

private lemma region1_deriv_bounds {p : ℝ} (hp2 : 2 ≤ p) (hp25 : p ≤ 5 / 2) :
    -1 ≤ p * (p - 1) * (p - 2) * (p - 3) ∧
    p * (p - 1) * (p - 2) * (p - 3) ≤ 0 ∧
    -(5 / 2 : ℝ) ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ∧
    4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ 0 ∧
    -(2 : ℝ) ≤ 2 * (6 * p ^ 2 - 18 * p + 11) := by
  set α := 2 * (p - 2)
  set β := 2 * (5 / 2 - p)
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have h1 : -1 ≤ p * (p - 1) * (p - 2) * (p - 3) := by
    have : 1 + p * (p - 1) * (p - 2) * (p - 3) =
        β ^ 4 + 3 * α * β ^ 3 + (11 / 4 : ℝ) * α ^ 2 * β ^ 2 +
        (3 / 4 : ℝ) * α ^ 3 * β + (1 / 16 : ℝ) * α ^ 4 := by dsimp [α, β]; ring
    linarith [show 0 ≤ 1 + p * (p - 1) * (p - 2) * (p - 3) by rw [this]; positivity]
  have h2 : p * (p - 1) * (p - 2) * (p - 3) ≤ 0 := by
    have hp1 : 0 ≤ p - 1 := by linarith
    have hp2' : 0 ≤ p - 2 := by linarith
    have h3 : 0 ≤ 3 - p := by linarith
    have hpos : 0 ≤ p * (p - 1) * (p - 2) := by positivity
    nlinarith only [hpos, h3]
  have h3 : -(5 / 2 : ℝ) ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    have : 5 / 2 + (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
        (1 / 2 : ℝ) * β ^ 3 + (1 / 2 : ℝ) * α * β ^ 2 + α ^ 2 * β + (3 / 2 : ℝ) * α ^ 3 := by dsimp [α, β]; ring
    linarith [show 0 ≤ 5 / 2 + (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) by rw [this]; positivity]
  have h4 : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ 0 := by
    have : -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
        2 * β ^ 3 + 7 * α * β ^ 2 + (13 / 2 : ℝ) * α ^ 2 * β + α ^ 3 := by dsimp [α, β]; ring
    linarith [show 0 ≤ -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) by rw [this]; positivity]
  have h5 : -(2 : ℝ) ≤ 2 * (6 * p ^ 2 - 18 * p + 11) := by
    have : 2 + 2 * (6 * p ^ 2 - 18 * p + 11) = 6 * α * β + 9 * α ^ 2 := by dsimp [α, β]; ring
    linarith [show 0 ≤ 2 + 2 * (6 * p ^ 2 - 18 * p + 11) by rw [this]; positivity]
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma H3_region1_aux (n : ℕ) (hn : 6 ≤ n) (N p a u : ℝ)
    (hN_eq : N = (n : ℝ) + 1) (ha_eq : a = 1 / (p + 1)) (hu_def : u = N ^ ((1 : ℝ) / 4))
    (hp2 : 2 ≤ p) (hp25 : p ≤ 5 / 2) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  have hN7 : (7 : ℝ) ≤ N := by rw [hN_eq]; exact_mod_cast (by omega : 7 ≤ n + 1)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN1
  have hu4 : u ^ 4 = N := by rw [hu_def]; exact rpow_quarter_pow_four hN0
  have hu_ge : (13 : ℝ) / 8 ≤ u := by rw [hu_def]; exact rpow_quarter_ge hN7
  have hu0 : 0 < u := by linarith
  set L : ℝ := 2 * u - 6 / 5
  have hL_ge : Real.log N ≤ L := by dsimp [L]; rw [hu_def]; exact log_le_two_rpow_quarter_sub hN0
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := hlogN0.trans hL_ge
  have hNp : N ^ (-p) ≤ 1 / u ^ 8 := by
    rw [hu_def]; exact rpow_neg_le_inv_u_pow p hN1 8 (by norm_num; linarith)
  have hcb_hi : 1 / 2 - a - p / 12 ≤ 3 / 500 := by rw [ha_eq]; exact cb0_le_three_fivehundred hp2
  have hcb_lo : 0 ≤ 1 / 2 - a - p / 12 := by rw [ha_eq]; exact cb0_nonneg hp2 (by linarith)
  have hp_sub1 : 0 ≤ p - 1 := by linarith
  have hp_sub2 : 0 ≤ p - 2 := by linarith
  have h3_sub : 0 ≤ 3 - p := by linarith
  obtain ⟨hc1_lo, hc1_hi, hc0_lo, hc0_hi, hc0h2_lo⟩ := region1_deriv_bounds hp2 hp25
  obtain ⟨hb0_pos, hfac, hSfac, hmain⟩ := region1_poly hN7 hu4 hu_ge hp2 hp25
  set b0 : ℝ := L ^ 2 * (3 / 500) + 2 * L * (1 / 588) - 3 / 100
  set dS : ℝ := (1 / u ^ 8) * (3 / 500 + (15 / 8) / 384)
  set d1 : ℝ := (1 / u ^ 8) * (1 / 36 + (5 / 2) * L / 384)
  set d2 : ℝ := (1 / u ^ 8) * (b0 + (L ^ 3 / 3 + 2 * L) / 384)
  have hS_ub : S ≤ a * N - 1 / 2 + p / (12 * N) + dS := by
    have hS0 := S_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => p * (p - 1) * (p - 2) * ((3 - p) * s ^ (p - 4)))
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_rpow_Icc (p - 4) (1 / N) hc0)))
      (fun s hs => by have hs0 : 0 < s := hc0.trans_le hs.1; positivity)
      (fun s _ => by ring_nf; rfl)
    rw [intervalIntegral.integral_const_mul] at hS0
    have hint := int_rpow_sub_four_le hN1 (by linarith : p ≤ 3)
    have hppp : p * (p - 1) * (p - 2) ≤ 15 / 8 := by
      have h1 : p * (p - 1) ≤ (5 / 2) * (3 / 2) := by nlinarith only [hp2, hp25]
      have h2 : p - 2 ≤ 1 / 2 := by linarith
      exact (mul_le_mul h1 h2 hp_sub2 (by norm_num)).trans_eq (by norm_num)
    have hint_nn : 0 ≤ ∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4) := by
      apply intervalIntegral.integral_nonneg hc1
      intro s hs; have hs0 : 0 < s := hc0.trans_le hs.1; positivity
    have h1 : p * (p - 1) * (p - 2) * (∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4)) ≤ (15 / 8) * N ^ (3 - p) :=
      mul_le_mul hppp hint hint_nn (by norm_num)
    have hrem : p * (p - 1) * (p - 2) * (∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4)) / (384 * N ^ 3) ≤
        N ^ (-p) * ((15 / 8) / 384) := by
      calc
        _ ≤ (15 / 8) * N ^ (3 - p) / (384 * N ^ 3) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (15 / 8) / 384 * (N ^ (3 - p) / N ^ 3) := by ring
        _ = N ^ (-p) * ((15 / 8) / 384) := by rw [rpow_three_sub_div_cube hN0]; ring
    have hB0 : N ^ (-p) * (1 / 2 - a - p / 12) ≤ N ^ (-p) * (3 / 500) :=
      mul_le_mul_of_nonneg_left hcb_hi (Real.rpow_nonneg hN0.le _)
    have hdS_cmp : N ^ (-p) * (3 / 500 + (15 / 8) / 384) ≤ dS :=
      mul_le_mul_of_nonneg_right hNp (by norm_num)
    linarith only [hS0, hrem, hB0, hdS_cmp]
  have hM1_lb : a ^ 2 * N - 1 / (12 * N) - d1 ≤ ∑ k ∈ Icc 1 n, w k * g k := by
    have hM1 := M1_lower_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => (5 / 2 : ℝ) * (s ^ (p - 4) * (-Real.log s) ^ 0))
      (continuousOn_const.mul (continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 0))
      (fun s hs => by have hs0 : 0 < s := hc0.trans_le hs.1; positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs.2
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp
        simp only [pow_zero, mul_one, zero_mul, zero_add]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s ≤ 0 := by
          nlinarith only [hc1_hi, hlog]
        have h2 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s +
            -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) ≤ 5 / 2 := by
          linarith only [h1, hc0_lo]
        nlinarith only [hsp, h2])
    rw [intervalIntegral.integral_const_mul] at hM1
    have hint := int_rpow_neg_log_pow_le hN1 (by linarith : p ≤ 3) 0
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at hint
    have hrem : (5 / 2 : ℝ) * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0) / (384 * N ^ 3) ≤
        N ^ (-p) * ((5 / 2) * L / 384) := by
      have h1 : (5 / 2 : ℝ) * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0) ≤ (5 / 2) * (N ^ (3 - p) * L) := by
        have hL' : N ^ (3 - p) * Real.log N ≤ N ^ (3 - p) * L :=
          mul_le_mul_of_nonneg_left hL_ge (Real.rpow_nonneg hN0.le _)
        linarith only [hint, hL']
      calc
        _ ≤ (5 / 2) * (N ^ (3 - p) * L) / (384 * N ^ 3) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (N ^ (3 - p) / N ^ 3) * ((5 / 2) * L / 384) := by ring
        _ = N ^ (-p) * ((5 / 2) * L / 384) := by rw [rpow_three_sub_div_cube hN0]
    have ha2_sub : -(1 / 36 : ℝ) ≤ 1 / 12 - a ^ 2 := by
      have h1 : a ≤ 1 / 3 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 0 ≤ a := by rw [ha_eq]; positivity
      nlinarith only [h1, h2]
    have hB0 : -(N ^ (-p) * (1 / 36)) ≤ N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) := by
      have h1 : 0 ≤ Real.log N * (1 / 2 - a - p / 12) := mul_nonneg hlogN0 hcb_lo
      have h2 : -(1 / 36 : ℝ) ≤ Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2) := by linarith only [h1, ha2_sub]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le (-p))
      linarith only [h3]
    have hd1_cmp : N ^ (-p) * (1 / 36 + (5 / 2) * L / 384) ≤ d1 :=
      mul_le_mul_of_nonneg_right hNp (by positivity)
    linarith only [hM1, hrem, hB0, hd1_cmp]
  have hM2_ub : ∑ k ∈ Icc 1 n, w k * g k ^ 2 ≤ 2 * a ^ 3 * N + d2 := by
    have hcA := continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 2
    have hcB : ContinuousOn (fun s : ℝ => 2 * (s ^ (p - 4) * (-Real.log s) ^ 0)) (Set.Icc (1 / N) 1) :=
      continuousOn_const.mul (continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 0)
    have hM2 := M2_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => s ^ (p - 4) * (-Real.log s) ^ 2 + 2 * (s ^ (p - 4) * (-Real.log s) ^ 0))
      (hcA.add hcB)
      (fun s hs => by have hs0 : 0 < s := hc0.trans_le hs.1; positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs.2
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp
        simp only [pow_zero, mul_one, neg_sq]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * (Real.log s) ^ 2 ≤ 1 * (Real.log s) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hc1_lo]) (sq_nonneg _)
        have h2 : -(2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)) * Real.log s ≤ 0 := by
          nlinarith only [hc0_hi, hlog]
        have h3 : -(2 * (6 * p ^ 2 - 18 * p + 11)) ≤ 2 := by linarith only [hc0h2_lo]
        have h4 : -(s ^ (p - 4) * (p * (p - 1) * (p - 2) * (p - 3) * (Real.log s) ^ 2 +
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * Real.log s +
            2 * (6 * p ^ 2 - 18 * p + 11))) =
            s ^ (p - 4) * (-(p * (p - 1) * (p - 2) * (p - 3)) * (Real.log s) ^ 2 +
              (-(2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6)) * Real.log s) +
              (-(2 * (6 * p ^ 2 - 18 * p + 11)))) := by ring
        rw [h4]
        nlinarith only [hsp, h1, h2, h3])
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable_of_Icc hc1) (hcB.intervalIntegrable_of_Icc hc1),
      intervalIntegral.integral_const_mul] at hM2
    have hi2 := int_rpow_neg_log_pow_le hN1 (by linarith : p ≤ 3) 2
    have hi0 := int_rpow_neg_log_pow_le hN1 (by linarith : p ≤ 3) 0
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hi2
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, pow_one, div_one] at hi0
    have hL3 : (Real.log N) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlogN0 hL_ge 3
    have hL2 : (Real.log N) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogN0 hL_ge 2
    have hrem : ((∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 2) +
        2 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0)) / (384 * N ^ 3) ≤
        N ^ (-p) * ((L ^ 3 / 3 + 2 * L) / 384) := by
      have hNp3 : 0 ≤ N ^ (3 - p) := Real.rpow_nonneg hN0.le _
      have hA : N ^ (3 - p) * Real.log N ^ 3 / 3 ≤ N ^ (3 - p) * (L ^ 3 / 3) := by nlinarith only [hL3, hNp3]
      have hB : N ^ (3 - p) * Real.log N ≤ N ^ (3 - p) * L := mul_le_mul_of_nonneg_left hL_ge hNp3
      have h1 : (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 2) +
          2 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0) ≤ N ^ (3 - p) * (L ^ 3 / 3 + 2 * L) := by
        linarith only [hi2, hi0, hA, hB]
      calc
        _ ≤ N ^ (3 - p) * (L ^ 3 / 3 + 2 * L) / (384 * N ^ 3) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (N ^ (3 - p) / N ^ 3) * ((L ^ 3 / 3 + 2 * L) / 384) := by ring
        _ = N ^ (-p) * ((L ^ 3 / 3 + 2 * L) / 384) := by rw [rpow_three_sub_div_cube hN0]
    have ha_lo : 2 / 7 ≤ a := by rw [ha_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h12_sub : 1 / 12 - a ^ 2 ≤ 1 / 588 := by nlinarith only [ha_lo]
    have h2a3 : (3 : ℝ) / 100 ≤ 2 * a ^ 3 := by
      have h2 : (2 / 7 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo 3
      linarith only [h2]
    have hB0 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) + 2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3 ≤ b0 := by
      have h1 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) ≤ L ^ 2 * (3 / 500) :=
        mul_le_mul hL2 hcb_hi hcb_lo (sq_nonneg L)
      have h2 : 2 * Real.log N * (1 / 12 - a ^ 2) ≤ 2 * L * (1 / 588) := by
        by_cases hneg : 1 / 12 - a ^ 2 ≤ 0
        · have : 2 * Real.log N * (1 / 12 - a ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
          have : 0 ≤ 2 * L * (1 / 588) := by positivity
          linarith only [this, ‹2 * Real.log N * (1 / 12 - a ^ 2) ≤ 0›]
        · push Not at hneg
          exact mul_le_mul (by linarith only [hL_ge]) h12_sub hneg.le (by positivity)
      dsimp [b0]; linarith only [h1, h2, h2a3]
    have hB0' : N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) ≤ N ^ (-p) * b0 :=
      mul_le_mul_of_nonneg_left hB0 (Real.rpow_nonneg hN0.le _)
    have hd2_cmp : N ^ (-p) * (b0 + (L ^ 3 / 3 + 2 * L) / 384) ≤ d2 :=
      mul_le_mul_of_nonneg_right hNp (add_nonneg hb0_pos (by positivity))
    linarith only [hM2, hrem, hB0', hd2_cmp]
  have hdS_nn : 0 ≤ dS := mul_nonneg (by positivity) (by norm_num)
  have hd1_nn : 0 ≤ d1 := mul_nonneg (by positivity) (by positivity)
  have hd2_nn : 0 ≤ d2 := mul_nonneg (by positivity) (add_nonneg hb0_pos (by positivity))
  obtain ⟨hM1L0, hQpos⟩ := Q_linearize hN7 hp2 (by linarith) ha_eq hdS_nn hd1_nn hd2_nn hfac hSfac hmain
  have hCS := cauchy_schwarz_moments n w g (fun k _ => (Real.exp_pos _).le)
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => (Real.exp_pos _).le
  have hM20 : 0 ≤ ∑ k ∈ Icc 1 n, w k * g k ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact hQpos.trans (Q_mono hS0 hM20 hCS hS_ub hM1L0 hM1_lb hM2_ub)

/-! #### Region 2: `p ∈ [5/2, 3]` -/

private lemma region2_poly {N u p : ℝ} (hN7 : 7 ≤ N) (hu4 : u ^ 4 = N) (hu_ge : 13 / 8 ≤ u)
    (hp25 : 5 / 2 ≤ p) (hp3 : p ≤ 3) :
    let L := 2 * u - 6 / 5
    let b0 := L ^ 2 * (3 / 500) + 2 * L * (1 / 48) - 1 / 32
    let dS := (1 / u ^ 10) * (3 / 500 + 6 / 384)
    let d1 := (1 / u ^ 10) * (L / 384)
    let d2 := (1 / u ^ 10) * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384)
    0 ≤ b0 ∧
    2 + p * (p + 1) / (6 * N ^ 2) ≤ 205 / 100 ∧
    ((205 / 100 : ℝ) + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤ 9 / 2 ∧
    (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤ 1 / 6 := by
  intro L b0 dS d1 d2
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  set t := u - 13 / 8
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hu_eq : u = 13 / 8 + t := by dsimp [t]; ring
  have hb0_pos : 0 ≤ b0 := by
    have : b0 = (47629 : ℝ) / 600000 + (497 : ℝ) / 3750 * t + (3 : ℝ) / 125 * t ^ 2 := by
      dsimp [b0, L]; rw [hu_eq]; ring
    rw [this]; positivity
  have hfac : 2 + p * (p + 1) / (6 * N ^ 2) ≤ 205 / 100 := by
    have h1 : p * (p + 1) ≤ 12 := by nlinarith only [hp25, hp3]
    have h2 : 49 ≤ N ^ 2 := by nlinarith only [hN7]
    have h3 : p * (p + 1) / (6 * N ^ 2) ≤ 12 / (6 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1, h2]
    linarith only [h3]
  have hSfac : ((205 / 100 : ℝ) + dS * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤ 9 / 2 := by
    have hdS_sm : dS * (p + 1) / N ≤ 1 / 100 := by
      have hu10 : (49 : ℝ) ≤ u ^ 10 := by
        have h1 : u ^ 8 = N ^ 2 := by rw [← hu4]; ring
        have h2 : 1 ≤ u ^ 2 := by nlinarith only [hu_ge]
        have h3 : 49 ≤ N ^ 2 := by nlinarith only [hN7]
        nlinarith only [h1, h2, h3, show u ^ 10 = u ^ 8 * u ^ 2 by ring]
      have hinv : 1 / u ^ 10 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) hu10
      have h1 : dS ≤ (1 / 49) * (3 / 100) := by dsimp [dS]; linarith only [hinv]
      have h2 : (p + 1) / N ≤ 4 / 7 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hN7
      have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
      have heq : dS * ((p + 1) / N) = dS * (p + 1) / N := by ring
      linarith only [hprod, heq]
    have hd2_sm : d2 * (p + 1) ^ 3 / N ≤ 1 / 10 := by
      have hL_le : L ≤ 2 * u := by dsimp [L]; linarith
      have hL2_le : L ^ 2 ≤ 4 * u ^ 2 := by
        have := pow_le_pow_left₀ hL0 hL_le 2; linarith only [this]
      have hL3_le : L ^ 3 ≤ 8 * u ^ 3 := by
        have := pow_le_pow_left₀ hL0 hL_le 3; linarith only [this]
      have hb0_le : b0 ≤ (3 / 500) * (4 * u ^ 2) + (2 / 48) * (2 * u) := by
        dsimp [b0]; linarith only [hL2_le, hL_le]
      have hd2_u : d2 ≤ 1 / (15 * N) := by
        rw [← hu4]
        dsimp [d2]
        have hu10_pos : 0 < u ^ 10 := by positivity
        rw [one_div_mul_eq_div, div_le_div_iff₀ hu10_pos (by positivity)]
        have hpoly : 15 * ((3 / 500) * (4 * u ^ 2) + (2 / 48) * (2 * u) +
            ((11 / 10) * (8 * u ^ 3) / 3 + 6 * (4 * u ^ 2)) / 384) ≤ u ^ 6 := by
          have : u ^ 6 - 15 * ((3 / 500) * (4 * u ^ 2) + (2 / 48) * (2 * u) +
              ((11 / 10) * (8 * u ^ 3) / 3 + 6 * (4 * u ^ 2)) / 384) =
              (245045827 : ℝ) / 19660800 + (25235943 : ℝ) / 409600 * t +
              (10520311 : ℝ) / 102400 * t ^ 2 + (32911 : ℝ) / 384 * t ^ 3 +
              (2535 : ℝ) / 64 * t ^ 4 + (39 : ℝ) / 4 * t ^ 5 + t ^ 6 := by
            rw [hu_eq]; ring
          linarith [show 0 ≤ u ^ 6 - 15 * ((3 / 500) * (4 * u ^ 2) + (2 / 48) * (2 * u) +
            ((11 / 10) * (8 * u ^ 3) / 3 + 6 * (4 * u ^ 2)) / 384) by rw [this]; positivity]
        have hnum : b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384 ≤
            (3 / 500) * (4 * u ^ 2) + (2 / 48) * (2 * u) +
            ((11 / 10) * (8 * u ^ 3) / 3 + 6 * (4 * u ^ 2)) / 384 := by
          linarith only [hb0_le, hL3_le, hL2_le]
        have hu4_nn : 0 ≤ u ^ 4 := by positivity
        nlinarith only [hpoly, hnum, hu4_nn, show u ^ 6 * u ^ 4 = u ^ 10 by ring]
      have hp3' : (p + 1) ^ 3 ≤ 64 := by
        have := pow_le_pow_left₀ (by linarith) (show p + 1 ≤ 4 by linarith) 3
        norm_num at this; exact this
      have hN2 : (49 : ℝ) ≤ N ^ 2 := by nlinarith only [hN7]
      have h1 : d2 * (p + 1) ^ 3 / N ≤ (1 / (15 * N)) * 64 / N := by
        apply div_le_div_of_nonneg_right _ hN0.le
        exact mul_le_mul hd2_u hp3' (by positivity) (by positivity)
      have h2 : (1 / (15 * N)) * 64 / N = 64 / (15 * N ^ 2) := by field_simp [hN0.ne']
      have h3 : 64 / (15 * N ^ 2) ≤ 64 / (15 * 49) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hN2])
      linarith only [h1, h2, h3]
    have hdS0 : 0 ≤ dS * (p + 1) / N := by dsimp [dS]; positivity
    have hd20 : 0 ≤ d2 * (p + 1) ^ 3 / N := by dsimp [d2]; positivity
    nlinarith only [hdS_sm, hd2_sm, hdS0, hd20]
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤ 1 / 6 := by
    have hq0 : (2 * p ^ 2 - 1) * (p + 1) ≤ 68 := by
      have h1 : 2 * p ^ 2 - 1 ≤ 17 := by nlinarith only [hp25, hp3]
      have h2 : 0 ≤ 2 * p ^ 2 - 1 := by nlinarith only [hp25]
      nlinarith only [h1, h2, hp3]
    have hp1_sq : (p + 1) ^ 2 ≤ 16 := by nlinarith only [hp25, hp3]
    have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
    have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
    have ha1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) ≤ 68 / (72 * N ^ 2) :=
      div_le_div_of_nonneg_right hq0 (by positivity)
    have ha2 : 2 * (205 / 100) * (p + 1) * N * d1 ≤ 2 * (205 / 100) * 4 * N * d1 := by
      have : 0 ≤ N * d1 := mul_nonneg hN0.le hd1_nn
      nlinarith only [hp3, this]
    have ha3 : (p + 1) ^ 2 * N * d2 ≤ 16 * N * d2 := by
      have : 0 ≤ N * d2 := mul_nonneg hN0.le hd2_nn
      nlinarith only [hp1_sq, this]
    have hstep1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
        2 * (205 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 + (9 / 2) * N * dS ≤
        68 / (72 * N ^ 2) + 2 * (205 / 100) * 4 * N * d1 + 16 * N * d2 + (9 / 2) * N * dS := by
      linarith only [ha1, ha2, ha3]
    refine hstep1.trans ?_
    have hu8_pos : 0 < u ^ 8 := by positivity
    rw [← hu4]
    have hpoly : (1 / 6 : ℝ) * u ^ 8 - (68 / 72 + u ^ 2 * (
          2 * (205 / 100) * 4 * (L / 384) +
          16 * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) +
          (9 / 2) * (3 / 500 + 6 / 384))) =
        (184226222719 : ℝ) / 943718400000 + (281167128827 : ℝ) / 14745600000 * t +
        (234301545809 : ℝ) / 3686400000 * t ^ 2 + (4380930449 : ℝ) / 46080000 * t ^ 3 +
        (364923413 : ℝ) / 4608000 * t ^ 4 + (229981 : ℝ) / 5760 * t ^ 5 +
        (1183 : ℝ) / 96 * t ^ 6 + (13 : ℝ) / 6 * t ^ 7 + (1 : ℝ) / 6 * t ^ 8 := by
      dsimp [b0, L]; rw [hu_eq]; ring
    have hpos : 0 ≤ (1 / 6 : ℝ) * u ^ 8 - (68 / 72 + u ^ 2 * (
          2 * (205 / 100) * 4 * (L / 384) +
          16 * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) +
          (9 / 2) * (3 / 500 + 6 / 384))) := by
      rw [hpoly]; positivity
    have hmul : (68 / (72 * (u ^ 4) ^ 2) +
        2 * (205 / 100) * 4 * u ^ 4 * d1 +
        16 * u ^ 4 * d2 + (9 / 2) * u ^ 4 * dS) * u ^ 8 ≤ (1 / 6) * u ^ 8 := by
      have hlhs : (68 / (72 * (u ^ 4) ^ 2) +
          2 * (205 / 100) * 4 * u ^ 4 * d1 +
          16 * u ^ 4 * d2 + (9 / 2) * u ^ 4 * dS) * u ^ 8 =
          68 / 72 + u ^ 2 * (
            2 * (205 / 100) * 4 * (L / 384) +
            16 * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) +
            (9 / 2) * (3 / 500 + 6 / 384)) := by
        dsimp [d1, d2, dS]; field_simp [hu0.ne']; ring
      linarith only [hlhs, hpos]
    exact le_of_mul_le_mul_right hmul hu8_pos
  exact ⟨hb0_pos, hfac, hSfac, hmain⟩

private lemma H3_region2_aux (n : ℕ) (hn : 6 ≤ n) (N p a u : ℝ)
    (hN_eq : N = (n : ℝ) + 1) (ha_eq : a = 1 / (p + 1)) (hu_def : u = N ^ ((1 : ℝ) / 4))
    (hp25 : 5 / 2 ≤ p) (hp3 : p ≤ 3) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  have hN7 : (7 : ℝ) ≤ N := by rw [hN_eq]; exact_mod_cast (by omega : 7 ≤ n + 1)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hc1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN1
  have hu4 : u ^ 4 = N := by rw [hu_def]; exact rpow_quarter_pow_four hN0
  have hu_ge : (13 : ℝ) / 8 ≤ u := by rw [hu_def]; exact rpow_quarter_ge hN7
  have hu0 : 0 < u := by linarith
  set L : ℝ := 2 * u - 6 / 5
  have hL_ge : Real.log N ≤ L := by dsimp [L]; rw [hu_def]; exact log_le_two_rpow_quarter_sub hN0
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := hlogN0.trans hL_ge
  have hNp : N ^ (-p) ≤ 1 / u ^ 10 := by
    rw [hu_def]; exact rpow_neg_le_inv_u_pow p hN1 10 (by norm_num; linarith)
  have hcb_hi : 1 / 2 - a - p / 12 ≤ 3 / 500 := by rw [ha_eq]; exact cb0_le_three_fivehundred (by linarith)
  have hcb_lo : 0 ≤ 1 / 2 - a - p / 12 := by rw [ha_eq]; exact cb0_nonneg (by linarith) hp3
  have hp_sub1 : 0 ≤ p - 1 := by linarith
  have hp_sub2 : 0 ≤ p - 2 := by linarith
  have h3_sub : 0 ≤ 3 - p := by linarith
  have hc1_lo : -(11 / 10 : ℝ) ≤ p * (p - 1) * (p - 2) * (p - 3) := by
    set α := 2 * (p - 5 / 2); set β := 2 * (3 - p)
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have : 11 / 10 + p * (p - 1) * (p - 2) * (p - 3) =
        (13 / 80 : ℝ) * β ^ 4 + (3 / 20 : ℝ) * α * β ^ 3 + (7 / 20 : ℝ) * α ^ 2 * β ^ 2 +
        (7 / 5 : ℝ) * α ^ 3 * β + (11 / 10 : ℝ) * α ^ 4 := by dsimp [α, β]; ring
    linarith [show 0 ≤ 11 / 10 + p * (p - 1) * (p - 2) * (p - 3) by rw [this]; positivity]
  have hc1_hi : p * (p - 1) * (p - 2) * (p - 3) ≤ 0 := by
    have : 0 ≤ p * (p - 1) * (p - 2) := by positivity
    nlinarith only [this, h3_sub]
  have hc0_lo : -(1 : ℝ) ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    set α := 2 * (p - 5 / 2); set β := 2 * (3 - p)
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have : 1 + (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
        (7 / 2 : ℝ) * α * β ^ 2 + 10 * α ^ 2 * β + 7 * α ^ 3 := by dsimp [α, β]; ring
    linarith [show 0 ≤ 1 + (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) by rw [this]; positivity]
  have hc0_hi : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 ≤ 6 := by
    set α := 2 * (p - 5 / 2); set β := 2 * (3 - p)
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have : 6 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) =
        7 * β ^ 3 + (35 / 2 : ℝ) * α * β ^ 2 + 11 * α ^ 2 * β := by dsimp [α, β]; ring
    linarith [show 0 ≤ 6 - (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) by rw [this]; positivity]
  have hc0h2_lo : 0 ≤ 2 * (6 * p ^ 2 - 18 * p + 11) := by
    set α := 2 * (p - 5 / 2); set β := 2 * (3 - p)
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have : 2 * (6 * p ^ 2 - 18 * p + 11) = 7 * β ^ 2 + 26 * α * β + 22 * α ^ 2 := by dsimp [α, β]; ring
    rw [this]; positivity
  obtain ⟨hb0_pos, hfac, hSfac, hmain⟩ := region2_poly hN7 hu4 hu_ge hp25 hp3
  set b0 : ℝ := L ^ 2 * (3 / 500) + 2 * L * (1 / 48) - 1 / 32
  set dS : ℝ := (1 / u ^ 10) * (3 / 500 + 6 / 384)
  set d1 : ℝ := (1 / u ^ 10) * (L / 384)
  set d2 : ℝ := (1 / u ^ 10) * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384)
  have hS_ub : S ≤ a * N - 1 / 2 + p / (12 * N) + dS := by
    have hS0 := S_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => p * (p - 1) * (p - 2) * ((3 - p) * s ^ (p - 4)))
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_rpow_Icc (p - 4) (1 / N) hc0)))
      (fun s hs => by have hs0 : 0 < s := hc0.trans_le hs.1; positivity)
      (fun s _ => by ring_nf; rfl)
    rw [intervalIntegral.integral_const_mul] at hS0
    have hint := int_rpow_sub_four_le hN1 hp3
    have hppp : p * (p - 1) * (p - 2) ≤ 6 := by
      have h1 : p * (p - 1) ≤ 6 := by nlinarith only [hp25, hp3]
      have h2 : p - 2 ≤ 1 := by linarith
      exact (mul_le_mul h1 h2 hp_sub2 (by norm_num)).trans_eq (by norm_num)
    have hint_nn : 0 ≤ ∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4) := by
      apply intervalIntegral.integral_nonneg hc1
      intro s hs; have hs0 : 0 < s := hc0.trans_le hs.1; positivity
    have h1 : p * (p - 1) * (p - 2) * (∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4)) ≤ 6 * N ^ (3 - p) :=
      mul_le_mul hppp hint hint_nn (by norm_num)
    have hrem : p * (p - 1) * (p - 2) * (∫ s in (1 / N)..1, (3 - p) * s ^ (p - 4)) / (384 * N ^ 3) ≤
        N ^ (-p) * (6 / 384) := by
      calc
        _ ≤ 6 * N ^ (3 - p) / (384 * N ^ 3) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (6 / 384) * (N ^ (3 - p) / N ^ 3) := by ring
        _ = N ^ (-p) * (6 / 384) := by rw [rpow_three_sub_div_cube hN0]; ring
    have hB0 : N ^ (-p) * (1 / 2 - a - p / 12) ≤ N ^ (-p) * (3 / 500) :=
      mul_le_mul_of_nonneg_left hcb_hi (Real.rpow_nonneg hN0.le _)
    have hdS_cmp : N ^ (-p) * (3 / 500 + 6 / 384) ≤ dS :=
      mul_le_mul_of_nonneg_right hNp (by norm_num)
    linarith only [hS0, hrem, hB0, hdS_cmp]
  have hM1_lb : a ^ 2 * N - 1 / (12 * N) - d1 ≤ ∑ k ∈ Icc 1 n, w k * g k := by
    have hM1 := M1_lower_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => s ^ (p - 4) * (-Real.log s) ^ 0)
      (continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 0)
      (fun s hs => by have hs0 : 0 < s := hc0.trans_le hs.1; positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs.2
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp
        simp only [pow_zero, mul_one, zero_mul, zero_add]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s ≤ 0 := by nlinarith only [hc1_hi, hlog]
        have h2 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s +
            -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) ≤ 1 := by linarith only [h1, hc0_lo]
        nlinarith only [hsp, h2])
    have hint := int_rpow_neg_log_pow_le hN1 hp3 0
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at hint
    have hrem : (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0) / (384 * N ^ 3) ≤ d1 := by
      have h1 : (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 0) ≤ N ^ (3 - p) * L :=
        hint.trans (mul_le_mul_of_nonneg_left hL_ge (Real.rpow_nonneg hN0.le _))
      calc
        _ ≤ N ^ (3 - p) * L / (384 * N ^ 3) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (N ^ (3 - p) / N ^ 3) * (L / 384) := by ring
        _ = N ^ (-p) * (L / 384) := by rw [rpow_three_sub_div_cube hN0]
        _ ≤ d1 := mul_le_mul_of_nonneg_right hNp (by positivity)
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by
      have h1 : a ≤ 2 / 7 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 0 ≤ a := by rw [ha_eq]; positivity
      nlinarith only [h1, h2]
    have hB0 : 0 ≤ N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) :=
      mul_nonneg (Real.rpow_nonneg hN0.le _) (add_nonneg (mul_nonneg hlogN0 hcb_lo) h12_nn)
    linarith only [hM1, hrem, hB0]
  have hM2_ub : ∑ k ∈ Icc 1 n, w k * g k ^ 2 ≤ 2 * a ^ 3 * N + d2 := by
    have hcA : ContinuousOn (fun s : ℝ => (11 / 10 : ℝ) * (s ^ (p - 4) * (-Real.log s) ^ 2)) (Set.Icc (1 / N) 1) :=
      continuousOn_const.mul (continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 2)
    have hcB : ContinuousOn (fun s : ℝ => 12 * (s ^ (p - 4) * (-Real.log s) ^ 1)) (Set.Icc (1 / N) 1) :=
      continuousOn_const.mul (continuousOn_rpow_neg_log_pow (p - 4) (1 / N) hc0 1)
    have hM2 := M2_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => (11 / 10 : ℝ) * (s ^ (p - 4) * (-Real.log s) ^ 2) +
        12 * (s ^ (p - 4) * (-Real.log s) ^ 1))
      (hcA.add hcB)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp
        simp only [pow_one, neg_sq]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * (Real.log s) ^ 2 ≤
            (11 / 10) * (Real.log s) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hc1_lo]) (sq_nonneg _)
        have h2 : 2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * (-Real.log s) ≤ 12 * (-Real.log s) :=
          mul_le_mul_of_nonneg_right (by linarith only [hc0_hi]) hlog
        have h4 : -(s ^ (p - 4) * (p * (p - 1) * (p - 2) * (p - 3) * (Real.log s) ^ 2 +
            2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * Real.log s +
            2 * (6 * p ^ 2 - 18 * p + 11))) =
            s ^ (p - 4) * (-(p * (p - 1) * (p - 2) * (p - 3)) * (Real.log s) ^ 2 +
              2 * (4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) * (-Real.log s) -
              2 * (6 * p ^ 2 - 18 * p + 11)) := by ring
        rw [h4]
        nlinarith only [hsp, h1, h2, hc0h2_lo])
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable_of_Icc hc1) (hcB.intervalIntegrable_of_Icc hc1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hM2
    have hi2 := int_rpow_neg_log_pow_le hN1 hp3 2
    have hi1 := int_rpow_neg_log_pow_le hN1 hp3 1
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hi2
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hi1
    have hL3 : (Real.log N) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlogN0 hL_ge 3
    have hL2 : (Real.log N) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogN0 hL_ge 2
    have hrem : ((11 / 10 : ℝ) * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 2) +
        12 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 1)) / (384 * N ^ 3) ≤
        N ^ (-p) * (((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) := by
      have hNp3 : 0 ≤ N ^ (3 - p) := Real.rpow_nonneg hN0.le _
      have hA : N ^ (3 - p) * Real.log N ^ 3 / 3 ≤ N ^ (3 - p) * (L ^ 3 / 3) := by nlinarith only [hL3, hNp3]
      have hB : N ^ (3 - p) * Real.log N ^ 2 / 2 ≤ N ^ (3 - p) * (L ^ 2 / 2) := by nlinarith only [hL2, hNp3]
      have h1 : (11 / 10 : ℝ) * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 2) +
          12 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ^ 1) ≤
          N ^ (3 - p) * ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) := by
        linarith only [hi2, hi1, hA, hB]
      calc
        _ ≤ N ^ (3 - p) * ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / (384 * N ^ 3) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = (N ^ (3 - p) / N ^ 3) * (((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) := by ring
        _ = N ^ (-p) * (((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) := by rw [rpow_three_sub_div_cube hN0]
    have ha_lo : 1 / 4 ≤ a := by rw [ha_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have ha_hi : a ≤ 2 / 7 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h12_sub : 1 / 12 - a ^ 2 ≤ 1 / 48 := by nlinarith only [ha_lo]
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by nlinarith only [ha_lo, ha_hi]
    have h2a3 : (1 : ℝ) / 32 ≤ 2 * a ^ 3 := by
      have h2 : (1 / 4 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo 3
      linarith only [h2]
    have hB0 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) + 2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3 ≤ b0 := by
      have h1 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) ≤ L ^ 2 * (3 / 500) :=
        mul_le_mul hL2 hcb_hi hcb_lo (sq_nonneg L)
      have h2 : 2 * Real.log N * (1 / 12 - a ^ 2) ≤ 2 * L * (1 / 48) :=
        mul_le_mul (by linarith only [hL_ge]) h12_sub h12_nn (by positivity)
      dsimp [b0]; linarith only [h1, h2, h2a3]
    have hB0' : N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) ≤ N ^ (-p) * b0 :=
      mul_le_mul_of_nonneg_left hB0 (Real.rpow_nonneg hN0.le _)
    have hd2_cmp : N ^ (-p) * (b0 + ((11 / 10) * L ^ 3 / 3 + 6 * L ^ 2) / 384) ≤ d2 :=
      mul_le_mul_of_nonneg_right hNp (add_nonneg hb0_pos (by positivity))
    linarith only [hM2, hrem, hB0', hd2_cmp]
  have hdS_nn : 0 ≤ dS := mul_nonneg (by positivity) (by norm_num)
  have hd1_nn : 0 ≤ d1 := mul_nonneg (by positivity) (by positivity)
  have hd2_nn : 0 ≤ d2 := mul_nonneg (by positivity) (add_nonneg hb0_pos (by positivity))
  obtain ⟨hM1L0, hQpos⟩ := Q_linearize hN7 (by linarith) (by linarith) ha_eq hdS_nn hd1_nn hd2_nn hfac hSfac hmain
  have hCS := cauchy_schwarz_moments n w g (fun k _ => (Real.exp_pos _).le)
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => (Real.exp_pos _).le
  have hM20 : 0 ≤ ∑ k ∈ Icc 1 n, w k * g k ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact hQpos.trans (Q_mono hS0 hM20 hCS hS_ub hM1L0 hM1_lb hM2_ub)

/-! #### Region 3: `p ∈ [3, 7/2]` -/

private lemma region3_poly {N u p : ℝ} (hN7 : 7 ≤ N) (hu4 : u ^ 4 = N) (hu_ge : 13 / 8 ≤ u)
    (hp3 : 3 ≤ p) (hp35 : p ≤ 7 / 2) :
    let L := 2 * u - 6 / 5
    let b0 := 2 * L * (11 / 324) - 16 / 729
    let d1 := (1 / u ^ 12) * ((1 / 72) * L + (105 / 16) * (L ^ 2 / 2) / 384)
    let d2 := (1 / u ^ 12) * (b0 + 20 * (L ^ 2 / 2) / 384)
    0 ≤ b0 ∧
    2 + p * (p + 1) / (6 * N ^ 2) ≤ 206 / 100 ∧
    (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (206 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤ 1 / 6 := by
  intro L b0 d1 d2
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  set t := u - 13 / 8
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hu_eq : u = 13 / 8 + t := by dsimp [t]; ring
  have hb0_pos : 0 ≤ b0 := by
    have : b0 = (3419 : ℝ) / 29160 + (11 : ℝ) / 81 * t := by dsimp [b0, L]; rw [hu_eq]; ring
    rw [this]; positivity
  have hfac : 2 + p * (p + 1) / (6 * N ^ 2) ≤ 206 / 100 := by
    have h1 : p * (p + 1) ≤ 63 / 4 := by nlinarith only [hp3, hp35]
    have h2 : 49 ≤ N ^ 2 := by nlinarith only [hN7]
    have h3 : p * (p + 1) / (6 * N ^ 2) ≤ (63 / 4) / (6 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1, h2]
    linarith only [h3]
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (206 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤ 1 / 6 := by
    have hq0 : (2 * p ^ 2 - 1) * (p + 1) ≤ 106 := by
      have h1 : 2 * p ^ 2 - 1 ≤ 47 / 2 := by nlinarith only [hp3, hp35]
      have h2 : 0 ≤ 2 * p ^ 2 - 1 := by nlinarith only [hp3]
      nlinarith only [h1, h2, hp35]
    have hp1_sq : (p + 1) ^ 2 ≤ 81 / 4 := by nlinarith only [hp3, hp35]
    have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
    have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
    have ha1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) ≤ 106 / (72 * N ^ 2) :=
      div_le_div_of_nonneg_right hq0 (by positivity)
    have ha2 : 2 * (206 / 100) * (p + 1) * N * d1 ≤ 2 * (206 / 100) * (9 / 2) * N * d1 := by
      have : 0 ≤ N * d1 := mul_nonneg hN0.le hd1_nn
      nlinarith only [hp35, this]
    have ha3 : (p + 1) ^ 2 * N * d2 ≤ (81 / 4) * N * d2 := by
      have : 0 ≤ N * d2 := mul_nonneg hN0.le hd2_nn
      nlinarith only [hp1_sq, this]
    have hstep1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
        2 * (206 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤
        106 / (72 * N ^ 2) + 2 * (206 / 100) * (9 / 2) * N * d1 + (81 / 4) * N * d2 := by
      linarith only [ha1, ha2, ha3]
    refine hstep1.trans ?_
    have hu8_pos : 0 < u ^ 8 := by positivity
    rw [← hu4]
    have hpoly : (1 / 6 : ℝ) * u ^ 8 - (106 / 72 +
          2 * (206 / 100) * (9 / 2) * ((1 / 72) * L + (105 / 16) * (L ^ 2 / 2) / 384) +
          (81 / 4) * (b0 + 20 * (L ^ 2 / 2) / 384)) =
        (31981473623 : ℝ) / 37748736000 + (1219211293 : ℝ) / 39321600 * t +
        (163545227 : ℝ) / 1966080 * t ^ 2 + (2599051 : ℝ) / 24576 * t ^ 3 +
        (999635 : ℝ) / 12288 * t ^ 4 + (15379 : ℝ) / 384 * t ^ 5 +
        (1183 : ℝ) / 96 * t ^ 6 + (13 : ℝ) / 6 * t ^ 7 + (1 : ℝ) / 6 * t ^ 8 := by
      dsimp [b0, L]; rw [hu_eq]; ring
    have hpos : 0 ≤ (1 / 6 : ℝ) * u ^ 8 - (106 / 72 +
          2 * (206 / 100) * (9 / 2) * ((1 / 72) * L + (105 / 16) * (L ^ 2 / 2) / 384) +
          (81 / 4) * (b0 + 20 * (L ^ 2 / 2) / 384)) := by
      rw [hpoly]; positivity
    have hmul : (106 / (72 * (u ^ 4) ^ 2) +
        2 * (206 / 100) * (9 / 2) * u ^ 4 * d1 +
        (81 / 4) * u ^ 4 * d2) * u ^ 8 ≤ (1 / 6) * u ^ 8 := by
      have hlhs : (106 / (72 * (u ^ 4) ^ 2) +
          2 * (206 / 100) * (9 / 2) * u ^ 4 * d1 +
          (81 / 4) * u ^ 4 * d2) * u ^ 8 =
          106 / 72 +
          2 * (206 / 100) * (9 / 2) * ((1 / 72) * L + (105 / 16) * (L ^ 2 / 2) / 384) +
          (81 / 4) * (b0 + 20 * (L ^ 2 / 2) / 384) := by
        dsimp [d1, d2]; field_simp [hu0.ne']
      linarith only [hlhs, hpos]
    exact le_of_mul_le_mul_right hmul hu8_pos
  exact ⟨hb0_pos, hfac, hmain⟩

private lemma H3_region3_aux (n : ℕ) (hn : 6 ≤ n) (N p a u : ℝ)
    (hN_eq : N = (n : ℝ) + 1) (ha_eq : a = 1 / (p + 1)) (hu_def : u = N ^ ((1 : ℝ) / 4))
    (hp3 : 3 ≤ p) (hp35 : p ≤ 7 / 2) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  have hN7 : (7 : ℝ) ≤ N := by rw [hN_eq]; exact_mod_cast (by omega : 7 ≤ n + 1)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hu4 : u ^ 4 = N := by rw [hu_def]; exact rpow_quarter_pow_four hN0
  have hu_ge : (13 : ℝ) / 8 ≤ u := by rw [hu_def]; exact rpow_quarter_ge hN7
  have hu0 : 0 < u := by linarith
  set L : ℝ := 2 * u - 6 / 5
  have hL_ge : Real.log N ≤ L := by dsimp [L]; rw [hu_def]; exact log_le_two_rpow_quarter_sub hN0
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := hlogN0.trans hL_ge
  have hNp : N ^ (-p) ≤ 1 / u ^ 12 := by
    rw [hu_def]; exact rpow_neg_le_inv_u_pow p hN1 12 (by norm_num; linarith)
  have hcb_hi : 1 / 2 - a - p / 12 ≤ 0 := by rw [ha_eq]; exact cb0_nonpos hp3
  have hcb_lo : -(1 / 72 : ℝ) ≤ 1 / 2 - a - p / 12 := by
    have hp1 : 0 < p + 1 := by linarith
    have h1 : 1 / 2 - a - p / 12 = (p - 2) * (3 - p) / (12 * (p + 1)) := by
      rw [ha_eq]; field_simp [hp1.ne']; ring
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith only [hp3, hp35]
  have hc1_hi : p * (p - 1) * (p - 2) * (p - 3) ≤ 105 / 16 := by
    have h2 : 0 ≤ p - 2 := by linarith
    have h3 : 0 ≤ p - 3 := by linarith
    have h4 : p * (p - 1) ≤ (7 / 2) * (5 / 2) := by nlinarith only [hp3, hp35]
    have h5 : (p - 2) * (p - 3) ≤ (3 / 2) * (1 / 2) := by nlinarith only [hp3, hp35]
    calc
      p * (p - 1) * (p - 2) * (p - 3) = (p * (p - 1)) * ((p - 2) * (p - 3)) := by ring
      _ ≤ ((7 / 2) * (5 / 2)) * ((3 / 2) * (1 / 2)) := mul_le_mul h4 h5 (mul_nonneg h2 h3) (by norm_num)
      _ = 105 / 16 := by norm_num
  have hc0_lo : 6 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    set q := p - 3
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 - 6 = 22 * q + 18 * q ^ 2 + 4 * q ^ 3 := by dsimp [q]; ring
    linarith [show 0 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 - 6 by rw [this]; positivity]
  obtain ⟨hb0_pos, hfac, hmain_core⟩ := region3_poly hN7 hu4 hu_ge hp3 hp35
  set b0 : ℝ := 2 * L * (11 / 324) - 16 / 729
  set d1 : ℝ := (1 / u ^ 12) * ((1 / 72) * L + (105 / 16) * (L ^ 2 / 2) / 384)
  set d2 : ℝ := (1 / u ^ 12) * (b0 + 20 * (L ^ 2 / 2) / 384)
  have hS_ub : S ≤ a * N - 1 / 2 + p / (12 * N) + 0 := by
    have hS0 := S_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq (fun _ => 0) continuousOn_const
      (fun _ _ => le_refl 0)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have : 0 ≤ p - 1 := by linarith
        have : 0 ≤ p - 2 := by linarith
        have : 0 ≤ p - 3 := by linarith
        have : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * s ^ (p - 4) := by positivity
        linarith only [this])
    simp only [intervalIntegral.integral_zero, zero_div, add_zero] at hS0
    have hB0 : N ^ (-p) * (1 / 2 - a - p / 12) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hN0.le _) hcb_hi
    linarith only [hS0, hB0]
  have hN3_eq : N ^ 3 = u ^ 12 := by rw [← hu4]; ring
  have hL2 : (Real.log N) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogN0 hL_ge 2
  have hint_sq : ∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ≤ L ^ 2 / 2 :=
    (int_rpow_neg_log_le_half_sq hN1 hp3).trans (by linarith only [hL2])
  have hM1_lb : a ^ 2 * N - 1 / (12 * N) - d1 ≤ ∑ k ∈ Icc 1 n, w k * g k := by
    have hM1 := M1_lower_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => (105 / 16 : ℝ) * (s ^ (p - 4) * (-Real.log s)))
      (continuousOn_const.mul ((continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg))
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp; simp only [zero_mul, zero_add]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s =
            (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) := by ring
        rw [h1]
        have h2 : (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) ≤ (105 / 16) * (-Real.log s) :=
          mul_le_mul_of_nonneg_right hc1_hi hlog
        have h3 : (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) +
            -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) ≤ (105 / 16) * (-Real.log s) := by
          linarith only [h2, hc0_lo]
        nlinarith only [hsp, h3])
    rw [intervalIntegral.integral_const_mul] at hM1
    have hrem : (105 / 16 : ℝ) * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s)) / (384 * N ^ 3) ≤
        (1 / u ^ 12) * ((105 / 16) * (L ^ 2 / 2) / 384) := by
      rw [hN3_eq]
      have h2 := mul_le_mul_of_nonneg_left hint_sq (show (0 : ℝ) ≤ 105 / 16 by norm_num)
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 384 * u ^ 12 by positivity)
      linarith only [h3, show (105 / 16 : ℝ) * (L ^ 2 / 2) / (384 * u ^ 12) =
        (1 / u ^ 12) * ((105 / 16) * (L ^ 2 / 2) / 384) by ring]
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by
      have h1 : a ≤ 1 / 4 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 0 ≤ a := by rw [ha_eq]; positivity
      nlinarith only [h1, h2]
    have hB0 : -((1 / u ^ 12) * ((1 / 72) * L)) ≤
        N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) := by
      have h1 : -((1 / 72 : ℝ) * L) ≤ Real.log N * (1 / 2 - a - p / 12) := by
        have hA : -(1 / 72 : ℝ) * Real.log N ≤ Real.log N * (1 / 2 - a - p / 12) := by
          nlinarith only [hcb_lo, hlogN0]
        linarith only [hA, hL_ge]
      have h2 : -((1 / 72 : ℝ) * L) ≤ Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2) := by
        linarith only [h1, h12_nn]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le (-p))
      have h4 : N ^ (-p) * ((1 / 72 : ℝ) * L) ≤ (1 / u ^ 12) * ((1 / 72) * L) :=
        mul_le_mul_of_nonneg_right hNp (by positivity)
      linarith only [h3, h4]
    have hd1_eq : d1 = (1 / u ^ 12) * ((1 / 72) * L) + (1 / u ^ 12) * ((105 / 16) * (L ^ 2 / 2) / 384) := by
      dsimp [d1]; ring
    linarith only [hM1, hrem, hB0, hd1_eq]
  have hM2_ub : ∑ k ∈ Icc 1 n, w k * g k ^ 2 ≤ 2 * a ^ 3 * N + d2 := by
    have hM2 := M2_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => 20 * (s ^ (p - 4) * (-Real.log s)))
      (continuousOn_const.mul ((continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg))
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        positivity)
      (fun s hs => neg_h2_d4_le_twenty hp3 (by linarith) (hc0.trans_le hs.1) hs.2)
    rw [intervalIntegral.integral_const_mul] at hM2
    have hrem : 20 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s)) / (384 * N ^ 3) ≤
        (1 / u ^ 12) * (20 * (L ^ 2 / 2) / 384) := by
      rw [hN3_eq]
      have h2 := mul_le_mul_of_nonneg_left hint_sq (show (0 : ℝ) ≤ 20 by norm_num)
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 384 * u ^ 12 by positivity)
      linarith only [h3, show (20 : ℝ) * (L ^ 2 / 2) / (384 * u ^ 12) =
        (1 / u ^ 12) * (20 * (L ^ 2 / 2) / 384) by ring]
    have ha_lo : 2 / 9 ≤ a := by rw [ha_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have ha_hi : a ≤ 1 / 4 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h12_sub : 1 / 12 - a ^ 2 ≤ 11 / 324 := by nlinarith only [ha_lo]
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by nlinarith only [ha_lo, ha_hi]
    have h2a3 : (16 : ℝ) / 729 ≤ 2 * a ^ 3 := by
      have h2 : (2 / 9 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo 3
      linarith only [h2]
    have hB0 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) + 2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3 ≤ b0 := by
      have h1 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcb_hi
      have h2 : 2 * Real.log N * (1 / 12 - a ^ 2) ≤ 2 * L * (11 / 324) :=
        mul_le_mul (by linarith only [hL_ge]) h12_sub h12_nn (by positivity)
      dsimp [b0]; linarith only [h1, h2, h2a3]
    have hB0' : N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) ≤ (1 / u ^ 12) * b0 :=
      (mul_le_mul_of_nonneg_left hB0 (Real.rpow_nonneg hN0.le _)).trans
        (mul_le_mul_of_nonneg_right hNp hb0_pos)
    have hd2_eq : d2 = (1 / u ^ 12) * b0 + (1 / u ^ 12) * (20 * (L ^ 2 / 2) / 384) := by dsimp [d2]; ring
    linarith only [hM2, hrem, hB0', hd2_eq]
  have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
  have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
  have hSfac : ((206 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤
      ((206 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) := le_refl _
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (206 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 +
      (((206 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N)) * N * 0 ≤ 1 / 6 := by
    simpa only [mul_zero, add_zero] using hmain_core
  obtain ⟨hM1L0, hQpos⟩ := Q_linearize hN7 (by linarith) (by linarith) ha_eq (le_refl 0) hd1_nn hd2_nn hfac hSfac hmain
  have hCS := cauchy_schwarz_moments n w g (fun k _ => (Real.exp_pos _).le)
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => (Real.exp_pos _).le
  have hM20 : 0 ≤ ∑ k ∈ Icc 1 n, w k * g k ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact hQpos.trans (Q_mono hS0 hM20 hCS hS_ub hM1L0 hM1_lb hM2_ub)

/-! #### Region 4: `p ∈ [7/2, 4]` -/

private lemma region4_poly {N u p : ℝ} (hN7 : 7 ≤ N) (hu4 : u ^ 4 = N) (hu_ge : 13 / 8 ≤ u)
    (hp35 : 7 / 2 ≤ p) (hp4 : p ≤ 4) :
    let L := 2 * u - 6 / 5
    let I1 := L ^ 2 / (2 * (1 + L / 6) ^ 2)
    let b0 := 2 * L * (13 / 300) - 2 / 125
    let d1 := (1 / u ^ 14) * ((1 / 30) * L) + (1 / u ^ 12) * (24 * I1 / 384)
    let d2 := (1 / u ^ 14) * b0 + (1 / u ^ 12) * (20 * I1 / 384)
    0 ≤ b0 ∧
    2 + p * (p + 1) / (6 * N ^ 2) ≤ 207 / 100 ∧
    (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (207 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤ 1 / 6 := by
  intro L I1 b0 d1 d2
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  set t := u - 13 / 8
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hu_eq : u = 13 / 8 + t := by dsimp [t]; ring
  have hb0_pos : 0 ≤ b0 := by
    have : b0 = (97 : ℝ) / 600 + (13 : ℝ) / 75 * t := by dsimp [b0, L]; rw [hu_eq]; ring
    rw [this]; positivity
  have hfac : 2 + p * (p + 1) / (6 * N ^ 2) ≤ 207 / 100 := by
    have h1 : p * (p + 1) ≤ 20 := by nlinarith only [hp35, hp4]
    have h2 : 49 ≤ N ^ 2 := by nlinarith only [hN7]
    have h3 : p * (p + 1) / (6 * N ^ 2) ≤ 20 / (6 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1, h2]
    linarith only [h3]
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (207 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤ 1 / 6 := by
    have hq0 : (2 * p ^ 2 - 1) * (p + 1) ≤ 155 := by
      have h1 : 2 * p ^ 2 - 1 ≤ 31 := by nlinarith only [hp35, hp4]
      have h2 : 0 ≤ 2 * p ^ 2 - 1 := by nlinarith only [hp35]
      nlinarith only [h1, h2, hp4]
    have hp1_sq : (p + 1) ^ 2 ≤ 25 := by nlinarith only [hp35, hp4]
    have hI1_nn : 0 ≤ I1 := by dsimp [I1]; positivity
    have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
    have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
    have ha1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) ≤ 155 / (72 * N ^ 2) :=
      div_le_div_of_nonneg_right hq0 (by positivity)
    have ha2 : 2 * (207 / 100) * (p + 1) * N * d1 ≤ 2 * (207 / 100) * 5 * N * d1 := by
      have : 0 ≤ N * d1 := mul_nonneg hN0.le hd1_nn
      nlinarith only [hp4, this]
    have ha3 : (p + 1) ^ 2 * N * d2 ≤ 25 * N * d2 := by
      have : 0 ≤ N * d2 := mul_nonneg hN0.le hd2_nn
      nlinarith only [hp1_sq, this]
    have hstep1 : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
        2 * (207 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 ≤
        155 / (72 * N ^ 2) + 2 * (207 / 100) * 5 * N * d1 + 25 * N * d2 := by
      linarith only [ha1, ha2, ha3]
    refine hstep1.trans ?_
    set D : ℝ := (1 + L / 6) ^ 2
    have hL6 : 0 < 1 + L / 6 := by linarith
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hM_pos : 0 < u ^ 10 * D := by positivity
    rw [← hu4]
    have hpoly : (1 / 6 : ℝ) * u ^ 10 * D - (155 / 72 * u ^ 2 * D +
          2 * (207 / 100) * 5 * ((1 / 30) * L) * D +
          2 * (207 / 100) * 5 * (24 / 384) * u ^ 2 * (L ^ 2 / 2) +
          25 * b0 * D +
          25 * (20 / 384) * u ^ 2 * (L ^ 2 / 2)) =
        (141283704372265007 : ℝ) / 34789235097600000 +
        (38595035020696189 : ℝ) / 217432719360000 * t +
        (2559688485403877 : ℝ) / 3623878656000 * t ^ 2 +
        (188505638349481 : ℝ) / 135895449600 * t ^ 3 +
        (4703040716269 : ℝ) / 2717908992 * t ^ 4 +
        (19655137541 : ℝ) / 13107200 * t ^ 5 +
        (5524182937 : ℝ) / 5898240 * t ^ 6 +
        (52303979 : ℝ) / 122880 * t ^ 7 +
        (5715073 : ℝ) / 40960 * t ^ 8 +
        (1110239 : ℝ) / 34560 * t ^ 9 +
        (70891 : ℝ) / 14400 * t ^ 10 +
        (9 : ℝ) / 20 * t ^ 11 +
        (1 : ℝ) / 54 * t ^ 12 := by
      dsimp [b0, D, L]; rw [hu_eq]; ring
    have hpos : 0 ≤ (1 / 6 : ℝ) * u ^ 10 * D - (155 / 72 * u ^ 2 * D +
          2 * (207 / 100) * 5 * ((1 / 30) * L) * D +
          2 * (207 / 100) * 5 * (24 / 384) * u ^ 2 * (L ^ 2 / 2) +
          25 * b0 * D +
          25 * (20 / 384) * u ^ 2 * (L ^ 2 / 2)) := by
      rw [hpoly]; positivity
    have hmul : (155 / (72 * (u ^ 4) ^ 2) +
        2 * (207 / 100) * 5 * u ^ 4 * d1 +
        25 * u ^ 4 * d2) * (u ^ 10 * D) ≤ (1 / 6) * (u ^ 10 * D) := by
      have hlhs : (155 / (72 * (u ^ 4) ^ 2) +
          2 * (207 / 100) * 5 * u ^ 4 * d1 +
          25 * u ^ 4 * d2) * (u ^ 10 * D) =
          155 / 72 * u ^ 2 * D +
          2 * (207 / 100) * 5 * ((1 / 30) * L) * D +
          2 * (207 / 100) * 5 * (24 / 384) * u ^ 2 * (L ^ 2 / 2) +
          25 * b0 * D +
          25 * (20 / 384) * u ^ 2 * (L ^ 2 / 2) := by
        dsimp [d1, d2, I1, D]; field_simp [hu0.ne', hL6.ne']; ring
      linarith only [hlhs, hpos]
    exact le_of_mul_le_mul_right hmul hM_pos
  exact ⟨hb0_pos, hfac, hmain⟩

private lemma H3_region4_aux (n : ℕ) (hn : 6 ≤ n) (N p a u : ℝ)
    (hN_eq : N = (n : ℝ) + 1) (ha_eq : a = 1 / (p + 1)) (hu_def : u = N ^ ((1 : ℝ) / 4))
    (hp35 : 7 / 2 ≤ p) (hp4 : p ≤ 4) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  intro w g S
  have hN7 : (7 : ℝ) ≤ N := by rw [hN_eq]; exact_mod_cast (by omega : 7 ≤ n + 1)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : 0 < 1 / N := by positivity
  have hu4 : u ^ 4 = N := by rw [hu_def]; exact rpow_quarter_pow_four hN0
  have hu_ge : (13 : ℝ) / 8 ≤ u := by rw [hu_def]; exact rpow_quarter_ge hN7
  have hu0 : 0 < u := by linarith
  set L : ℝ := 2 * u - 6 / 5
  have hL_ge : Real.log N ≤ L := by dsimp [L]; rw [hu_def]; exact log_le_two_rpow_quarter_sub hN0
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := hlogN0.trans hL_ge
  have hNp : N ^ (-p) ≤ 1 / u ^ 14 := by
    rw [hu_def]; exact rpow_neg_le_inv_u_pow p hN1 14 (by norm_num; linarith)
  have hcb_hi : 1 / 2 - a - p / 12 ≤ 0 := by rw [ha_eq]; exact cb0_nonpos (by linarith)
  have hcb_lo : -(1 / 30 : ℝ) ≤ 1 / 2 - a - p / 12 := by
    have hp1 : 0 < p + 1 := by linarith
    have h1 : 1 / 2 - a - p / 12 = (p - 2) * (3 - p) / (12 * (p + 1)) := by
      rw [ha_eq]; field_simp [hp1.ne']; ring
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith only [hp35, hp4]
  have hc1_hi : p * (p - 1) * (p - 2) * (p - 3) ≤ 24 := by
    have h2 : 0 ≤ p - 2 := by linarith
    have h3 : 0 ≤ p - 3 := by linarith
    have h4 : p * (p - 1) ≤ 12 := by nlinarith only [hp35, hp4]
    have h5 : (p - 2) * (p - 3) ≤ 2 := by nlinarith only [hp35, hp4]
    calc
      p * (p - 1) * (p - 2) * (p - 3) = (p * (p - 1)) * ((p - 2) * (p - 3)) := by ring
      _ ≤ 12 * 2 := mul_le_mul h4 h5 (mul_nonneg h2 h3) (by norm_num)
      _ = 24 := by norm_num
  have hc0_lo : 6 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 := by
    set q := p - 3
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have : 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 - 6 = 22 * q + 18 * q ^ 2 + 4 * q ^ 3 := by dsimp [q]; ring
    linarith [show 0 ≤ 4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6 - 6 by rw [this]; positivity]
  obtain ⟨hb0_pos, hfac, hmain_core⟩ := region4_poly hN7 hu4 hu_ge hp35 hp4
  set I1 : ℝ := L ^ 2 / (2 * (1 + L / 6) ^ 2)
  set b0 : ℝ := 2 * L * (13 / 300) - 2 / 125
  set d1 : ℝ := (1 / u ^ 14) * ((1 / 30) * L) + (1 / u ^ 12) * (24 * I1 / 384)
  set d2 : ℝ := (1 / u ^ 14) * b0 + (1 / u ^ 12) * (20 * I1 / 384)
  have hI1_nn : 0 ≤ I1 := by dsimp [I1]; positivity
  have hint_I1 : ∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s) ≤ I1 :=
    (int_rpow_neg_log_le_rat hN1 hp35).trans (sq_div_one_add_mono hlogN0 hL_ge)
  have hS_ub : S ≤ a * N - 1 / 2 + p / (12 * N) + 0 := by
    have hS0 := S_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq (fun _ => 0) continuousOn_const
      (fun _ _ => le_refl 0)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have : 0 ≤ p - 1 := by linarith
        have : 0 ≤ p - 2 := by linarith
        have : 0 ≤ p - 3 := by linarith
        have : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * s ^ (p - 4) := by positivity
        linarith only [this])
    simp only [intervalIntegral.integral_zero, zero_div, add_zero] at hS0
    have hB0 : N ^ (-p) * (1 / 2 - a - p / 12) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hN0.le _) hcb_hi
    linarith only [hS0, hB0]
  have hN3_eq : N ^ 3 = u ^ 12 := by rw [← hu4]; ring
  have hM1_lb : a ^ 2 * N - 1 / (12 * N) - d1 ≤ ∑ k ∈ Icc 1 n, w k * g k := by
    have hM1 := M1_lower_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => 24 * (s ^ (p - 4) * (-Real.log s)))
      (continuousOn_const.mul ((continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg))
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        positivity)
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        have hsp : 0 ≤ s ^ (p - 4) := Real.rpow_nonneg hs0.le _
        unfold lp; simp only [zero_mul, zero_add]
        have h1 : -(p * (p - 1) * (p - 2) * (p - 3)) * Real.log s =
            (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) := by ring
        rw [h1]
        have h2 : (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) ≤ 24 * (-Real.log s) :=
          mul_le_mul_of_nonneg_right hc1_hi hlog
        have h3 : (p * (p - 1) * (p - 2) * (p - 3)) * (-Real.log s) +
            -(4 * p ^ 3 - 18 * p ^ 2 + 22 * p - 6) ≤ 24 * (-Real.log s) := by
          linarith only [h2, hc0_lo]
        nlinarith only [hsp, h3])
    rw [intervalIntegral.integral_const_mul] at hM1
    have hrem : 24 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s)) / (384 * N ^ 3) ≤
        (1 / u ^ 12) * (24 * I1 / 384) := by
      rw [hN3_eq]
      have h2 := mul_le_mul_of_nonneg_left hint_I1 (show (0 : ℝ) ≤ 24 by norm_num)
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 384 * u ^ 12 by positivity)
      linarith only [h3, show (24 : ℝ) * I1 / (384 * u ^ 12) = (1 / u ^ 12) * (24 * I1 / 384) by ring]
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by
      have h1 : a ≤ 2 / 9 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 0 ≤ a := by rw [ha_eq]; positivity
      nlinarith only [h1, h2]
    have hB0 : -((1 / u ^ 14) * ((1 / 30) * L)) ≤
        N ^ (-p) * (Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2)) := by
      have h1 : -((1 / 30 : ℝ) * L) ≤ Real.log N * (1 / 2 - a - p / 12) := by
        have hA : -(1 / 30 : ℝ) * Real.log N ≤ Real.log N * (1 / 2 - a - p / 12) := by
          nlinarith only [hcb_lo, hlogN0]
        linarith only [hA, hL_ge]
      have h2 : -((1 / 30 : ℝ) * L) ≤ Real.log N * (1 / 2 - a - p / 12) + (1 / 12 - a ^ 2) := by
        linarith only [h1, h12_nn]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le (-p))
      have h4 : N ^ (-p) * ((1 / 30 : ℝ) * L) ≤ (1 / u ^ 14) * ((1 / 30) * L) :=
        mul_le_mul_of_nonneg_right hNp (by positivity)
      linarith only [h3, h4]
    have hd1_eq : d1 = (1 / u ^ 14) * ((1 / 30) * L) + (1 / u ^ 12) * (24 * I1 / 384) := rfl
    linarith only [hM1, hrem, hB0, hd1_eq]
  have hM2_ub : ∑ k ∈ Icc 1 n, w k * g k ^ 2 ≤ 2 * a ^ 3 * N + d2 := by
    have hM2 := M2_upper_of_g n (by omega) N hN_eq p a (by linarith) ha_eq
      (fun s => 20 * (s ^ (p - 4) * (-Real.log s)))
      (continuousOn_const.mul ((continuousOn_rpow_Icc (p - 4) (1 / N) hc0).mul (continuousOn_log_Icc (1 / N) hc0).neg))
      (fun s hs => by
        have hs0 : 0 < s := hc0.trans_le hs.1
        have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
        positivity)
      (fun s hs => neg_h2_d4_le_twenty (by linarith) hp4 (hc0.trans_le hs.1) hs.2)
    rw [intervalIntegral.integral_const_mul] at hM2
    have hrem : 20 * (∫ s in (1 / N)..1, s ^ (p - 4) * (-Real.log s)) / (384 * N ^ 3) ≤
        (1 / u ^ 12) * (20 * I1 / 384) := by
      rw [hN3_eq]
      have h2 := mul_le_mul_of_nonneg_left hint_I1 (show (0 : ℝ) ≤ 20 by norm_num)
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 384 * u ^ 12 by positivity)
      linarith only [h3, show (20 : ℝ) * I1 / (384 * u ^ 12) = (1 / u ^ 12) * (20 * I1 / 384) by ring]
    have ha_lo : 1 / 5 ≤ a := by rw [ha_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have ha_hi : a ≤ 2 / 9 := by rw [ha_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h12_sub : 1 / 12 - a ^ 2 ≤ 13 / 300 := by nlinarith only [ha_lo]
    have h12_nn : 0 ≤ 1 / 12 - a ^ 2 := by nlinarith only [ha_lo, ha_hi]
    have h2a3 : (2 : ℝ) / 125 ≤ 2 * a ^ 3 := by
      have h2 : (1 / 5 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo 3
      linarith only [h2]
    have hB0 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) + 2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3 ≤ b0 := by
      have h1 : (Real.log N) ^ 2 * (1 / 2 - a - p / 12) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcb_hi
      have h2 : 2 * Real.log N * (1 / 12 - a ^ 2) ≤ 2 * L * (13 / 300) :=
        mul_le_mul (by linarith only [hL_ge]) h12_sub h12_nn (by positivity)
      dsimp [b0]; linarith only [h1, h2, h2a3]
    have hB0' : N ^ (-p) * ((Real.log N) ^ 2 * (1 / 2 - a - p / 12) +
        2 * Real.log N * (1 / 12 - a ^ 2) - 2 * a ^ 3) ≤ (1 / u ^ 14) * b0 :=
      (mul_le_mul_of_nonneg_left hB0 (Real.rpow_nonneg hN0.le _)).trans
        (mul_le_mul_of_nonneg_right hNp hb0_pos)
    have hd2_eq : d2 = (1 / u ^ 14) * b0 + (1 / u ^ 12) * (20 * I1 / 384) := rfl
    linarith only [hM2, hrem, hB0', hd2_eq]
  have hd1_nn : 0 ≤ d1 := by dsimp [d1]; positivity
  have hd2_nn : 0 ≤ d2 := by dsimp [d2]; positivity
  have hSfac : ((207 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) ≤
      ((207 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N) := le_refl _
  have hmain : (2 * p ^ 2 - 1) * (p + 1) / (72 * N ^ 2) +
      2 * (207 / 100) * (p + 1) * N * d1 + (p + 1) ^ 2 * N * d2 +
      (((207 / 100 : ℝ) + 0 * (p + 1) / N) * (2 + d2 * (p + 1) ^ 3 / N)) * N * 0 ≤ 1 / 6 := by
    simpa only [mul_zero, add_zero] using hmain_core
  obtain ⟨hM1L0, hQpos⟩ := Q_linearize hN7 (by linarith) hp4 ha_eq (le_refl 0) hd1_nn hd2_nn hfac hSfac hmain
  have hCS := cauchy_schwarz_moments n w g (fun k _ => (Real.exp_pos _).le)
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => (Real.exp_pos _).le
  have hM20 : 0 ≤ ∑ k ∈ Icc 1 n, w k * g k ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact hQpos.trans (Q_mono hS0 hM20 hCS hS_ub hM1L0 hM1_lb hM2_ub)

theorem main : OMA.R_mo_107534_R2.H3 := by
  intro n hn x hx2 hx4
  have hx4' : x ≤ 4 := by linarith
  rcases le_or_gt x (5 / 2) with h1 | h1
  · exact H3_region1_aux n hn ((n : ℝ) + 1) x (1 / (x + 1)) (((n : ℝ) + 1) ^ ((1 : ℝ) / 4))
      rfl rfl rfl hx2.le h1
  · rcases le_or_gt x 3 with h2 | h2
    · exact H3_region2_aux n hn ((n : ℝ) + 1) x (1 / (x + 1)) (((n : ℝ) + 1) ^ ((1 : ℝ) / 4))
        rfl rfl rfl h1.le h2
    · rcases le_or_gt x (7 / 2) with h3 | h3
      · exact H3_region3_aux n hn ((n : ℝ) + 1) x (1 / (x + 1)) (((n : ℝ) + 1) ^ ((1 : ℝ) / 4))
          rfl rfl rfl h2.le h3
      · exact H3_region4_aux n hn ((n : ℝ) + 1) x (1 / (x + 1)) (((n : ℝ) + 1) ^ ((1 : ℝ) / 4))
          rfl rfl rfl h3.le hx4'

end PowerSumH3

theorem OMA.solution : OMA.R_mo_107534_R2.H3 := PowerSumH3.main
