import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators ArithmeticFunction

/-- Vinogradov–Korobov zero-free region and holomorphic `-ζ'/ζ - 1/(s-1)` bound. -/
def H1 : Prop :=
  ∃ c A : ℝ, ∃ g : ℂ → ℂ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧
    ∀ σ τ : ℝ, 1 - c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ → σ ≤ 2 →
      DifferentiableAt ℂ g ((σ : ℂ) + Complex.I * (τ : ℂ)) ∧
      ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) ∧
      ((σ, τ) ≠ (1, 0) →
        riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 ∧
        g ((σ : ℂ) + Complex.I * (τ : ℂ)) =
          -deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) -
          1 / (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1))

/-- Twisted once-smoothed Perron identity for `ψ₁(x; t)` and its pole integral bound. -/
def H2 : Prop :=
  (∀ x σ t : ℝ, 1 ≤ x → 1 < σ → σ ≤ 2 →
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (n : ℂ) ^ (-Complex.I * (t : ℂ)) * ((x - (n : ℝ) : ℝ) : ℂ) =
    (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (-deriv riemannZeta ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) /
        riemannZeta ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ)))) *
      (x : ℂ) ^ ((σ : ℂ) + Complex.I * (u : ℂ) + 1) /
      (((σ : ℂ) + Complex.I * (u : ℂ)) * ((σ : ℂ) + Complex.I * (u : ℂ) + 1))) ∧
  (∀ x σ t : ℝ, 1 ≤ x → 1 < σ → σ ≤ 2 → 1 ≤ |t| →
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (1 / (((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) - 1)) *
      (x : ℂ) ^ ((σ : ℂ) + Complex.I * (u : ℂ) + 1) /
      (((σ : ℂ) + Complex.I * (u : ℂ)) * ((σ : ℂ) + Complex.I * (u : ℂ) + 1))‖ ≤
    x ^ 2 / |t| ^ 2 + 4 * x / |t|)

section Helpers

open MeasureTheory

private noncomputable def psi1T (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (t : ℂ)) * ((x - (n : ℝ) : ℝ) : ℂ)

/-- Discrete 2nd-order Abel summation. -/
private lemma abel2_sum_Icc {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (u : ℕ → ℂ) (f : ℕ → ℝ)
    (hfa2 : f (a - 2) = 0) (hfa1 : f (a - 1) = 0) (hfb1 : f (b + 1) = 0) (hfb2 : f (b + 2) = 0) :
    let P : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, u n * (((k : ℝ) - (n : ℝ) : ℝ) : ℂ)
    ∑ n ∈ Finset.Icc a b, u n * (f n : ℂ) =
      ∑ k ∈ Finset.Icc (a - 1) (b + 1),
        P k * (((f (k - 1) - 2 * f k + f (k + 1)) : ℝ) : ℂ) := by
  intro P
  have hPdiff : ∀ k : ℕ, P (k + 1) - P k = ∑ n ∈ Finset.Icc 1 k, u n := by
    intro k
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [P]
    rw [hIcc, Finset.sum_insert (by simp)]
    have h0 : (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) : ℝ) = 0 := sub_self _
    rw [h0, Complex.ofReal_zero, mul_zero, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  have hP2 : ∀ n : ℕ, 1 ≤ n → P (n + 1) - 2 * P n + P (n - 1) = u n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := hPdiff (m + 1)
    have h2 := hPdiff m
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : (∑ j ∈ Finset.Icc 1 (m + 1), u j) - (∑ j ∈ Finset.Icc 1 m, u j) = u (m + 1) := by
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    have heq : P (m + 1 + 1) - 2 * P (m + 1) + P (m + 1 - 1) =
        (P (m + 1 + 1) - P (m + 1)) - (P (m + 1) - P m) := by simp; ring
    rw [heq, h1, h2, hsub]
  have hsum1 : ∑ n ∈ Finset.Icc a b, P (n + 1) * (f n : ℂ) =
      ∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f (k - 1) : ℂ) := by
    have hshift : ∑ n ∈ Finset.Icc a b, P (n + 1) * (f n : ℂ) =
        ∑ k ∈ Finset.Icc (a + 1) (b + 1), P k * (f (k - 1) : ℂ) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro n _; simp
    rw [hshift]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun k hk hkn => ?_
    simp only [Finset.mem_Icc] at hk hkn
    have hk_cases : k = a - 1 ∨ k = a := by omega
    rcases hk_cases with rfl | rfl
    · have : a - 1 - 1 = a - 2 := by omega
      rw [this, hfa2, Complex.ofReal_zero, mul_zero]
    · rw [hfa1, Complex.ofReal_zero, mul_zero]
  have hsum2 : ∑ n ∈ Finset.Icc a b, P n * (f n : ℂ) =
      ∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f k : ℂ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k hk hkn => ?_
    simp only [Finset.mem_Icc] at hk hkn
    have hk_cases : k = a - 1 ∨ k = b + 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [hfa1, Complex.ofReal_zero, mul_zero]
    · rw [hfb1, Complex.ofReal_zero, mul_zero]
  have hsum3 : ∑ n ∈ Finset.Icc a b, P (n - 1) * (f n : ℂ) =
      ∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f (k + 1) : ℂ) := by
    have hshift : ∑ n ∈ Finset.Icc a b, P (n - 1) * (f n : ℂ) =
        ∑ k ∈ Finset.Icc (a - 1) (b - 1), P k * (f (k + 1) : ℂ) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; simp only [Finset.mem_Icc] at hn
        have : n - 1 + 1 = n := by omega
        rw [this]
    rw [hshift]
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun k hk hkn => ?_
    simp only [Finset.mem_Icc] at hk hkn
    have hk_cases : k = b ∨ k = b + 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [hfb1, Complex.ofReal_zero, mul_zero]
    · have : b + 1 + 1 = b + 2 := by omega
      rw [this, hfb2, Complex.ofReal_zero, mul_zero]
  calc ∑ n ∈ Finset.Icc a b, u n * (f n : ℂ)
      = ∑ n ∈ Finset.Icc a b, (P (n + 1) - 2 * P n + P (n - 1)) * (f n : ℂ) :=
        Finset.sum_congr rfl fun n hn => by rw [hP2 n (by have := (Finset.mem_Icc.1 hn).1; omega)]
    _ = (∑ n ∈ Finset.Icc a b, P (n + 1) * (f n : ℂ)) -
        2 * (∑ n ∈ Finset.Icc a b, P n * (f n : ℂ)) +
        (∑ n ∈ Finset.Icc a b, P (n - 1) * (f n : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ = (∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f (k - 1) : ℂ)) -
        2 * (∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f k : ℂ)) +
        (∑ k ∈ Finset.Icc (a - 1) (b + 1), P k * (f (k + 1) : ℂ)) := by
        rw [hsum1, hsum2, hsum3]
    _ = ∑ k ∈ Finset.Icc (a - 1) (b + 1),
          P k * (((f (k - 1) - 2 * f k + f (k + 1)) : ℝ) : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring

private lemma sum_diff2_Icc {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc p q, (h (k - 1) - 2 * h k + h (k + 1)) =
      (h (q + 1) - h q) - (h p - h (p - 1)) := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]; ring
  | succ m hpm ih =>
    have hIcc : Finset.Icc p (m + 1) = insert (m + 1) (Finset.Icc p m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]; ring

private lemma sum_abs_diff2_ramp {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (c : ℝ) :
    ∑ k ∈ Finset.Icc p q,
      |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - c) - 2 * max (0 : ℝ) ((k : ℝ) - c) +
        max (0 : ℝ) (((k + 1 : ℕ) : ℝ) - c)| ≤ 1 := by
  let h : ℕ → ℝ := fun k => max (0 : ℝ) ((k : ℝ) - c)
  have hconv : ∀ k : ℕ, 1 ≤ k → 0 ≤ h (k - 1) - 2 * h k + h (k + 1) := by
    intro k hk
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
    have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    dsimp only [h]; rw [hk1, hk2]
    rcases le_total ((k : ℝ) - c) 0 with hle | hge
    · rw [max_eq_left hle]; linarith [le_max_left (0 : ℝ) ((k : ℝ) - 1 - c), le_max_left (0 : ℝ) ((k : ℝ) + 1 - c)]
    · rw [max_eq_right hge]
      linarith [le_max_right (0 : ℝ) ((k : ℝ) - 1 - c), le_max_right (0 : ℝ) ((k : ℝ) + 1 - c)]
  have heq : ∑ k ∈ Finset.Icc p q, |h (k - 1) - 2 * h k + h (k + 1)| =
      ∑ k ∈ Finset.Icc p q, (h (k - 1) - 2 * h k + h (k + 1)) :=
    Finset.sum_congr rfl fun k hk => abs_of_nonneg (hconv k (by have := (Finset.mem_Icc.1 hk).1; omega))
  rw [heq, sum_diff2_Icc hp hpq h]
  have hupper : h (q + 1) - h q ≤ 1 := by
    dsimp only [h]; push_cast
    rcases le_total ((q : ℝ) + 1 - c) 0 with h1 | h1
    · rw [max_eq_left h1]; linarith [le_max_left (0 : ℝ) ((q : ℝ) - c)]
    · rw [max_eq_right h1]; linarith [le_max_right (0 : ℝ) ((q : ℝ) - c)]
  have hlower : 0 ≤ h p - h (p - 1) := by
    dsimp only [h]
    have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    exact sub_nonneg.2 (max_le_max_left 0 (by linarith))
  linarith

private lemma tent_eq_four_ramps {A B Δ x : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) :
    max 0 (min 1 (min ((x - (A - Δ)) / Δ) (((B + Δ) - x) / Δ))) =
      (1 / Δ) * (max 0 (x - (A - Δ)) - max 0 (x - A) - max 0 (x - B) + max 0 (x - (B + Δ))) := by
  by_cases h1 : x ≤ A - Δ
  · rw [max_eq_left (by linarith : x - (A - Δ) ≤ 0), max_eq_left (by linarith : x - A ≤ 0),
      max_eq_left (by linarith : x - B ≤ 0), max_eq_left (by linarith : x - (B + Δ) ≤ 0)]
    have hneg : (x - (A - Δ)) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
    rw [max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hneg))]; ring
  · push Not at h1
    by_cases h2 : x ≤ A
    · rw [max_eq_right (by linarith : 0 ≤ x - (A - Δ)), max_eq_left (by linarith : x - A ≤ 0),
        max_eq_left (by linarith : x - B ≤ 0), max_eq_left (by linarith : x - (B + Δ) ≤ 0)]
      have hl1 : (x - (A - Δ)) / Δ ≤ 1 := (div_le_one hΔ).2 (by linarith)
      have hl2 : 1 ≤ ((B + Δ) - x) / Δ := (one_le_div hΔ).2 (by linarith)
      have hpos : 0 ≤ (x - (A - Δ)) / Δ := div_nonneg (by linarith) hΔ.le
      rw [min_eq_left (le_trans hl1 hl2), min_eq_right hl1, max_eq_right hpos]; ring
    · push Not at h2
      by_cases h3 : x ≤ B
      · rw [max_eq_right (by linarith : 0 ≤ x - (A - Δ)), max_eq_right (by linarith : 0 ≤ x - A),
          max_eq_left (by linarith : x - B ≤ 0), max_eq_left (by linarith : x - (B + Δ) ≤ 0)]
        have hl1 : 1 ≤ (x - (A - Δ)) / Δ := (one_le_div hΔ).2 (by linarith)
        have hl2 : 1 ≤ ((B + Δ) - x) / Δ := (one_le_div hΔ).2 (by linarith)
        rw [min_eq_left (le_min hl1 hl2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        field_simp [hΔ.ne']; ring
      · push Not at h3
        by_cases h4 : x ≤ B + Δ
        · rw [max_eq_right (by linarith : 0 ≤ x - (A - Δ)), max_eq_right (by linarith : 0 ≤ x - A),
            max_eq_right (by linarith : 0 ≤ x - B), max_eq_left (by linarith : x - (B + Δ) ≤ 0)]
          have hl1 : 1 ≤ (x - (A - Δ)) / Δ := (one_le_div hΔ).2 (by linarith)
          have hl2 : ((B + Δ) - x) / Δ ≤ 1 := (div_le_one hΔ).2 (by linarith)
          have hpos : 0 ≤ ((B + Δ) - x) / Δ := div_nonneg (by linarith) hΔ.le
          rw [min_eq_right (le_trans hl2 hl1), min_eq_right hl2, max_eq_right hpos]
          field_simp [hΔ.ne']; ring
        · push Not at h4
          rw [max_eq_right (by linarith : 0 ≤ x - (A - Δ)), max_eq_right (by linarith : 0 ≤ x - A),
            max_eq_right (by linarith : 0 ≤ x - B), max_eq_right (by linarith : 0 ≤ x - (B + Δ))]
          have hneg : ((B + Δ) - x) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
          rw [max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hneg))]; ring

private lemma inv_log_diff2_nonneg {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ 1 / Real.log ((k - 1 : ℕ) : ℝ) - 2 / Real.log (k : ℝ) + 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hkp : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hkm, hkp]
  have hl1 : 0 < Real.log ((k : ℝ) - 1) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hl3 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hconc : Real.log ((k : ℝ) - 1) + Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
    rw [← Real.log_mul (by linarith) (by linarith), show ((k : ℝ) - 1) * ((k : ℝ) + 1) = (k : ℝ) ^ 2 - 1 by ring]
    calc Real.log ((k : ℝ) ^ 2 - 1) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by nlinarith) (by linarith)
      _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  have hprod_pos : 0 < Real.log ((k : ℝ) - 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1) := by positivity
  have hnum : 2 * (Real.log ((k : ℝ) - 1) * Real.log ((k : ℝ) + 1)) ≤
      Real.log (k : ℝ) * (Real.log ((k : ℝ) - 1) + Real.log ((k : ℝ) + 1)) := by
    have h4 : 4 * (Real.log ((k : ℝ) - 1) * Real.log ((k : ℝ) + 1)) ≤
        (Real.log ((k : ℝ) - 1) + Real.log ((k : ℝ) + 1)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log ((k : ℝ) - 1) - Real.log ((k : ℝ) + 1))]
    nlinarith [sq_nonneg (Real.log ((k : ℝ) - 1) + Real.log ((k : ℝ) + 1))]
  have heq : 1 / Real.log ((k : ℝ) - 1) - 2 / Real.log (k : ℝ) + 1 / Real.log ((k : ℝ) + 1) =
      (Real.log (k : ℝ) * (Real.log ((k : ℝ) - 1) + Real.log ((k : ℝ) + 1)) -
        2 * (Real.log ((k : ℝ) - 1) * Real.log ((k : ℝ) + 1))) /
      (Real.log ((k : ℝ) - 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1)) := by
    field_simp [hl1.ne', hl2.ne', hl3.ne']; ring
  rw [heq]; exact div_nonneg (by linarith) hprod_pos.le

private lemma sum_abs_diff2_tent_div_log {A B Δ : ℝ} (hA : 16 ≤ A) (hAB : A ≤ B)
    (hΔ_pos : 0 < Δ) (hΔ_hi : Δ ≤ A / 4) :
    let a : ℕ := ⌈A - Δ⌉₊
    let b : ℕ := ⌊B + Δ⌋₊
    let w : ℕ → ℝ := fun p => max 0 (min 1 (min (((p : ℝ) - (A - Δ)) / Δ) (((B + Δ) - (p : ℝ)) / Δ)))
    let f : ℕ → ℝ := fun n => w n / Real.log (n : ℝ)
    ∑ k ∈ Finset.Icc (a - 1) (b + 1), |f (k - 1) - 2 * f k + f (k + 1)| ≤ 16 / (Δ * Real.log A) := by
  intro a b w f
  have hAd_ge12 : 12 ≤ A - Δ := by linarith
  have ha_ge12 : 12 ≤ a := by exact_mod_cast le_trans hAd_ge12 (Nat.le_ceil (A - Δ))
  have hab : a - 1 ≤ b + 1 := by
    have h1 : (a : ℝ) < A - Δ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : B + Δ - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (B + Δ)]
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((a - 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  let g : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hfg : ∀ n : ℕ, f n = w n * g n := fun n => by dsimp only [f, g]; ring
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun _ => le_max_left _ _
  have hw_le1 : ∀ n : ℕ, w n ≤ 1 := fun _ => max_le (by norm_num) (min_le_left _ _)
  have hw_lip : ∀ n : ℕ, |w (n + 1) - w n| ≤ 1 / Δ := by
    intro n
    have hlip_r : ∀ x y : ℝ, |max (0 : ℝ) (min 1 (min ((x - (A - Δ)) / Δ) (((B + Δ) - x) / Δ))) -
        max (0 : ℝ) (min 1 (min ((y - (A - Δ)) / Δ) (((B + Δ) - y) / Δ)))| ≤ |x - y| / Δ := by
      intro x y
      have hmin1 : ∀ u₁ u₂ v₁ v₂ : ℝ, |min u₁ v₁ - min u₂ v₂| ≤ max |u₁ - u₂| |v₁ - v₂| := by
        intro u₁ u₂ v₁ v₂
        rw [abs_le]; constructor
        · have : min u₂ v₂ - max |u₁ - u₂| |v₁ - v₂| ≤ min u₁ v₁ := le_min
            (by linarith [min_le_left u₂ v₂, le_max_left |u₁ - u₂| |v₁ - v₂|, neg_abs_le (u₁ - u₂)])
            (by linarith [min_le_right u₂ v₂, le_max_right |u₁ - u₂| |v₁ - v₂|, neg_abs_le (v₁ - v₂)])
          linarith
        · have : min u₁ v₁ - max |u₁ - u₂| |v₁ - v₂| ≤ min u₂ v₂ := le_min
            (by linarith [min_le_left u₁ v₁, le_max_left |u₁ - u₂| |v₁ - v₂|, le_abs_self (u₁ - u₂)])
            (by linarith [min_le_right u₁ v₁, le_max_right |u₁ - u₂| |v₁ - v₂|, le_abs_self (v₁ - v₂)])
          linarith
      have hmax0 : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v => by
        rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
          simp [max_eq_left, max_eq_right, hu, hv, abs_le] <;> constructor <;>
          linarith [le_abs_self (u - v), neg_abs_le (u - v), abs_nonneg (u - v)]
      have hmin_c : ∀ u v : ℝ, |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
        intro u v; simpa [abs_nonneg] using hmin1 1 1 u v
      have ha_diff : |(x - (A - Δ)) / Δ - (y - (A - Δ)) / Δ| = |x - y| / Δ := by
        rw [show (x - (A - Δ)) / Δ - (y - (A - Δ)) / Δ = (x - y) / Δ by ring, abs_div, abs_of_pos hΔ_pos]
      have hb_diff : |((B + Δ) - x) / Δ - ((B + Δ) - y) / Δ| = |x - y| / Δ := by
        rw [show ((B + Δ) - x) / Δ - ((B + Δ) - y) / Δ = -(x - y) / Δ by ring, abs_div, abs_neg, abs_of_pos hΔ_pos]
      calc _ ≤ |min 1 (min ((x - (A - Δ)) / Δ) (((B + Δ) - x) / Δ)) -
              min 1 (min ((y - (A - Δ)) / Δ) (((B + Δ) - y) / Δ))| := hmax0 _ _
        _ ≤ |min ((x - (A - Δ)) / Δ) (((B + Δ) - x) / Δ) -
              min ((y - (A - Δ)) / Δ) (((B + Δ) - y) / Δ)| := hmin_c _ _
        _ ≤ max |(x - (A - Δ)) / Δ - (y - (A - Δ)) / Δ| |((B + Δ) - x) / Δ - ((B + Δ) - y) / Δ| := hmin1 _ _ _ _
        _ = |x - y| / Δ := by rw [ha_diff, hb_diff, max_self]
    have h := hlip_r ((n + 1 : ℕ) : ℝ) (n : ℝ)
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one] at h
    exact h
  have hg_mono : ∀ m n : ℕ, 2 ≤ m → m ≤ n → g n ≤ g m := by
    intro m n hm hmn
    dsimp only [g]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hmn')
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlog_am2 : Real.log A / 2 ≤ Real.log ((a - 2 : ℕ) : ℝ) := by
    have h1 : A / 2 ≤ ((a - 2 : ℕ) : ℝ) := by
      have haZ : A - Δ ≤ (a : ℝ) := Nat.le_ceil (A - Δ)
      have hcast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      linarith
    have h2 : Real.log (A / 2) ≤ Real.log ((a - 2 : ℕ) : ℝ) := Real.log_le_log (by linarith) h1
    rw [Real.log_div (by linarith) (by norm_num)] at h2
    have hlog2 : Real.log 2 ≤ Real.log A / 2 := by
      have : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log A := Real.log_le_log (by norm_num) (by norm_num; linarith)
      rw [Real.log_pow] at this; norm_num at this; linarith
    linarith
  have hg_am2 : g (a - 2) ≤ 2 / Real.log A := by
    dsimp only [g]
    have h10 : (10 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ a - 2)
    rw [div_le_div_iff₀ (Real.log_pos (by linarith)) hlogA_pos]
    linarith
  have hpt : ∀ k ∈ Finset.Icc (a - 1) (b + 1),
      |f (k - 1) - 2 * f k + f (k + 1)| ≤
        |w (k - 1) - 2 * w k + w (k + 1)| * g (a - 2) +
        (1 / Δ) * (g k - g (k + 1)) +
        (1 / Δ) * (g (k - 1) - g k) +
        (g (k - 1) - 2 * g k + g (k + 1)) := by
    intro k hk
    have hk_ge : 11 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
    have hprod_id : f (k - 1) - 2 * f k + f (k + 1) =
        (w (k - 1) - 2 * w k + w (k + 1)) * g k +
        (w (k + 1) - w k) * (g (k + 1) - g k) +
        (w (k - 1) - w k) * (g (k - 1) - g k) +
        w k * (g (k - 1) - 2 * g k + g (k + 1)) := by
      simp only [hfg]; ring
    rw [hprod_id]
    have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := fun x₁ x₂ x₃ x₄ => by
      linarith [abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
    refine (htri _ _ _ _).trans ?_
    have ht1 : |(w (k - 1) - 2 * w k + w (k + 1)) * g k| ≤ |w (k - 1) - 2 * w k + w (k + 1)| * g (a - 2) := by
      have hgk_nn : 0 ≤ g k := by dsimp [g]; exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
      rw [abs_mul, abs_of_nonneg hgk_nn]
      exact mul_le_mul_of_nonneg_left (hg_mono (a - 2) k (by omega) (by have := (Finset.mem_Icc.1 hk).1; omega)) (abs_nonneg _)
    have ht2 : |(w (k + 1) - w k) * (g (k + 1) - g k)| ≤ (1 / Δ) * (g k - g (k + 1)) := by
      rw [abs_mul, abs_sub_comm (g (k + 1)) (g k), abs_of_nonneg (sub_nonneg.2 (hg_mono k (k + 1) (by omega) (by omega)))]
      exact mul_le_mul_of_nonneg_right (hw_lip k) (sub_nonneg.2 (hg_mono k (k + 1) (by omega) (by omega)))
    have ht3 : |(w (k - 1) - w k) * (g (k - 1) - g k)| ≤ (1 / Δ) * (g (k - 1) - g k) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hg_mono (k - 1) k (by omega) (by omega)))]
      have hlip_prev : |w (k - 1) - w k| ≤ 1 / Δ := by
        have hkm : k - 1 + 1 = k := by omega
        rw [abs_sub_comm, show w k = w (k - 1 + 1) by rw [hkm]]
        exact hw_lip (k - 1)
      exact mul_le_mul_of_nonneg_right hlip_prev (sub_nonneg.2 (hg_mono (k - 1) k (by omega) (by omega)))
    have ht4 : |w k * (g (k - 1) - 2 * g k + g (k + 1))| ≤ g (k - 1) - 2 * g k + g (k + 1) := by
      have hnn : 0 ≤ g (k - 1) - 2 * g k + g (k + 1) := by
        dsimp only [g]
        have h := inv_log_diff2_nonneg (k := k) (by omega)
        linarith [show 2 * (1 / Real.log (k : ℝ)) = 2 / Real.log (k : ℝ) by ring]
      rw [abs_mul, abs_of_nonneg (hw_nn k), abs_of_nonneg hnn]
      nlinarith [hw_le1 k]
    linarith
  have hS1 : ∑ k ∈ Finset.Icc (a - 1) (b + 1), |w (k - 1) - 2 * w k + w (k + 1)| ≤ 4 / Δ := by
    have hpt_w : ∀ k ∈ Finset.Icc (a - 1) (b + 1),
        |w (k - 1) - 2 * w k + w (k + 1)| ≤
          (1 / Δ) * (|max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (A - Δ)) - 2 * max 0 ((k : ℝ) - (A - Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (A - Δ))| +
                     |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - A) - 2 * max 0 ((k : ℝ) - A) + max 0 (((k + 1 : ℕ) : ℝ) - A)| +
                     |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - B) - 2 * max 0 ((k : ℝ) - B) + max 0 (((k + 1 : ℕ) : ℝ) - B)| +
                     |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (B + Δ)) - 2 * max 0 ((k : ℝ) - (B + Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (B + Δ))|) := by
      intro k _
      have hw1 := tent_eq_four_ramps (x := ((k - 1 : ℕ) : ℝ)) hAB hΔ_pos
      have hw2 := tent_eq_four_ramps (x := (k : ℝ)) hAB hΔ_pos
      have hw3 := tent_eq_four_ramps (x := ((k + 1 : ℕ) : ℝ)) hAB hΔ_pos
      dsimp only [w]; rw [hw1, hw2, hw3]
      set r1 := max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (A - Δ)) - 2 * max 0 ((k : ℝ) - (A - Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (A - Δ))
      set r2 := max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - A) - 2 * max 0 ((k : ℝ) - A) + max 0 (((k + 1 : ℕ) : ℝ) - A)
      set r3 := max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - B) - 2 * max 0 ((k : ℝ) - B) + max 0 (((k + 1 : ℕ) : ℝ) - B)
      set r4 := max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (B + Δ)) - 2 * max 0 ((k : ℝ) - (B + Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (B + Δ))
      have heq : 1 / Δ * (max 0 (((k - 1 : ℕ) : ℝ) - (A - Δ)) - max 0 (((k - 1 : ℕ) : ℝ) - A) -
            max 0 (((k - 1 : ℕ) : ℝ) - B) + max 0 (((k - 1 : ℕ) : ℝ) - (B + Δ))) -
          2 * (1 / Δ * (max 0 ((k : ℝ) - (A - Δ)) - max 0 ((k : ℝ) - A) -
            max 0 ((k : ℝ) - B) + max 0 ((k : ℝ) - (B + Δ)))) +
          1 / Δ * (max 0 (((k + 1 : ℕ) : ℝ) - (A - Δ)) - max 0 (((k + 1 : ℕ) : ℝ) - A) -
            max 0 (((k + 1 : ℕ) : ℝ) - B) + max 0 (((k + 1 : ℕ) : ℝ) - (B + Δ))) =
          (1 / Δ) * (r1 - r2 - r3 + r4) := by dsimp only [r1, r2, r3, r4]; ring
      rw [heq, abs_mul, abs_of_pos (div_pos one_pos hΔ_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [abs_add_le (r1 - r2 - r3) r4, abs_sub (r1 - r2) r3, abs_sub r1 r2]
    calc ∑ k ∈ Finset.Icc (a - 1) (b + 1), |w (k - 1) - 2 * w k + w (k + 1)|
        ≤ ∑ k ∈ Finset.Icc (a - 1) (b + 1), (1 / Δ) *
            (|max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (A - Δ)) - 2 * max 0 ((k : ℝ) - (A - Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (A - Δ))| +
             |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - A) - 2 * max 0 ((k : ℝ) - A) + max 0 (((k + 1 : ℕ) : ℝ) - A)| +
             |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - B) - 2 * max 0 ((k : ℝ) - B) + max 0 (((k + 1 : ℕ) : ℝ) - B)| +
             |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (B + Δ)) - 2 * max 0 ((k : ℝ) - (B + Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (B + Δ))|) :=
          Finset.sum_le_sum hpt_w
      _ = (1 / Δ) * ((∑ k ∈ Finset.Icc (a - 1) (b + 1), |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (A - Δ)) - 2 * max 0 ((k : ℝ) - (A - Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (A - Δ))|) +
                     (∑ k ∈ Finset.Icc (a - 1) (b + 1), |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - A) - 2 * max 0 ((k : ℝ) - A) + max 0 (((k + 1 : ℕ) : ℝ) - A)|) +
                     (∑ k ∈ Finset.Icc (a - 1) (b + 1), |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - B) - 2 * max 0 ((k : ℝ) - B) + max 0 (((k + 1 : ℕ) : ℝ) - B)|) +
                     (∑ k ∈ Finset.Icc (a - 1) (b + 1), |max (0 : ℝ) (((k - 1 : ℕ) : ℝ) - (B + Δ)) - 2 * max 0 ((k : ℝ) - (B + Δ)) + max 0 (((k + 1 : ℕ) : ℝ) - (B + Δ))|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (1 / Δ) * (1 + 1 + 1 + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [sum_abs_diff2_ramp (by omega : 1 ≤ a - 1) hab (A - Δ),
            sum_abs_diff2_ramp (by omega : 1 ≤ a - 1) hab A,
            sum_abs_diff2_ramp (by omega : 1 ≤ a - 1) hab B,
            sum_abs_diff2_ramp (by omega : 1 ≤ a - 1) hab (B + Δ)]
      _ = 4 / Δ := by ring
  have htele1 : ∀ p q : ℕ, p ≤ q → ∑ k ∈ Finset.Icc p q, (g k - g (k + 1)) = g p - g (q + 1) := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ m hpm ih =>
      have hIcc : Finset.Icc p (m + 1) = insert (m + 1) (Finset.Icc p m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  have htele2 : ∀ p q : ℕ, 1 ≤ p → p ≤ q → ∑ k ∈ Finset.Icc p q, (g (k - 1) - g k) = g (p - 1) - g q := by
    intro p q hp hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ m hpm ih =>
      have hIcc : Finset.Icc p (m + 1) = insert (m + 1) (Finset.Icc p m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  have hS2 : ∑ k ∈ Finset.Icc (a - 1) (b + 1), (g k - g (k + 1)) ≤ g (a - 2) := by
    rw [htele1 (a - 1) (b + 1) hab]
    have hnn : 0 ≤ g (b + 1 + 1) := by dsimp [g]; exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 1 + 1)))
    have hle : g (a - 1) ≤ g (a - 2) := hg_mono (a - 2) (a - 1) (by omega) (by omega)
    linarith
  have hS3 : ∑ k ∈ Finset.Icc (a - 1) (b + 1), (g (k - 1) - g k) ≤ g (a - 2) := by
    rw [htele2 (a - 1) (b + 1) (by omega) hab]
    have hnn : 0 ≤ g (b + 1) := by dsimp [g]; exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 1)))
    have heq : a - 1 - 1 = a - 2 := by omega
    rw [heq]; linarith
  have hS4 : ∑ k ∈ Finset.Icc (a - 1) (b + 1), (g (k - 1) - 2 * g k + g (k + 1)) ≤ 2 / (Δ * Real.log A) := by
    rw [sum_diff2_Icc (by omega : 1 ≤ a - 1) hab g]
    have h1 : g (b + 1 + 1) - g (b + 1) ≤ 0 := sub_nonpos.2 (hg_mono (b + 1) (b + 1 + 1) (by omega) (by omega))
    have h2 : g (a - 2) - g (a - 1) ≤ 2 / (Δ * Real.log A) := by
      have ha2_ge : A / 2 ≤ ((a - 2 : ℕ) : ℝ) := by
        have haZ : A - Δ ≤ (a : ℝ) := Nat.le_ceil (A - Δ)
        have hcast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
        linarith
      have hdiff_log : Real.log ((a - 1 : ℕ) : ℝ) - Real.log ((a - 2 : ℕ) : ℝ) ≤ 1 / ((a - 2 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((a - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 2)
        have hp2 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
        rw [← Real.log_div hp2.ne' hp1.ne']
        have hrat : ((a - 1 : ℕ) : ℝ) / ((a - 2 : ℕ) : ℝ) = 1 + 1 / ((a - 2 : ℕ) : ℝ) := by
          have : ((a - 1 : ℕ) : ℝ) = ((a - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : a - 1 = a - 2 + 1)
          rw [this, add_div, div_self hp1.ne']
        rw [hrat]
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((a - 2 : ℕ) : ℝ))]
      have hl1 : 0 < Real.log ((a - 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 2))
      have hl2 : 0 < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
      have heq : g (a - 2) - g (a - 1) =
          (Real.log ((a - 1 : ℕ) : ℝ) - Real.log ((a - 2 : ℕ) : ℝ)) /
            (Real.log ((a - 2 : ℕ) : ℝ) * Real.log ((a - 1 : ℕ) : ℝ)) := by
        dsimp only [g]; field_simp [hl1.ne', hl2.ne']
      rw [heq]
      have hl12 : 1 ≤ Real.log ((a - 1 : ℕ) : ℝ) := by
        have : Real.exp 1 ≤ ((a - 1 : ℕ) : ℝ) := by
          have : (11 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ a - 1)
          linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
      have hden_ge : Real.log A / 2 ≤ Real.log ((a - 2 : ℕ) : ℝ) * Real.log ((a - 1 : ℕ) : ℝ) := by
        nlinarith [hlog_am2]
      calc (Real.log ((a - 1 : ℕ) : ℝ) - Real.log ((a - 2 : ℕ) : ℝ)) /
            (Real.log ((a - 2 : ℕ) : ℝ) * Real.log ((a - 1 : ℕ) : ℝ))
          ≤ (1 / ((a - 2 : ℕ) : ℝ)) / (Real.log A / 2) :=
            div_le_div₀ (by positivity) hdiff_log (by linarith) hden_ge
        _ = 2 / (((a - 2 : ℕ) : ℝ) * Real.log A) := by
            have : ((a - 2 : ℕ) : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < a - 2) : (0 : ℝ) < _).ne'
            field_simp [this, hlogA_pos.ne']
        _ ≤ 2 / (Δ * Real.log A) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith) hlogA_pos.le)
    have heq : a - 1 - 1 = a - 2 := by omega
    rw [heq]; linarith
  calc ∑ k ∈ Finset.Icc (a - 1) (b + 1), |f (k - 1) - 2 * f k + f (k + 1)|
      ≤ ∑ k ∈ Finset.Icc (a - 1) (b + 1),
          (|w (k - 1) - 2 * w k + w (k + 1)| * g (a - 2) +
           (1 / Δ) * (g k - g (k + 1)) +
           (1 / Δ) * (g (k - 1) - g k) +
           (g (k - 1) - 2 * g k + g (k + 1))) := Finset.sum_le_sum hpt
    _ = (∑ k ∈ Finset.Icc (a - 1) (b + 1), |w (k - 1) - 2 * w k + w (k + 1)|) * g (a - 2) +
        (1 / Δ) * (∑ k ∈ Finset.Icc (a - 1) (b + 1), (g k - g (k + 1))) +
        (1 / Δ) * (∑ k ∈ Finset.Icc (a - 1) (b + 1), (g (k - 1) - g k)) +
        (∑ k ∈ Finset.Icc (a - 1) (b + 1), (g (k - 1) - 2 * g k + g (k + 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (4 / Δ) * (2 / Real.log A) + (1 / Δ) * (2 / Real.log A) + (1 / Δ) * (2 / Real.log A) + 2 / (Δ * Real.log A) := by
        have hg_nn : 0 ≤ g (a - 2) := by dsimp [g]; exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a - 2)))
        have h1 := mul_le_mul hS1 hg_am2 hg_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hS2.trans hg_am2) (by positivity : (0 : ℝ) ≤ 1 / Δ)
        have h3 := mul_le_mul_of_nonneg_left (hS3.trans hg_am2) (by positivity : (0 : ℝ) ≤ 1 / Δ)
        linarith
    _ = 14 / (Δ * Real.log A) := by ring
    _ ≤ 16 / (Δ * Real.log A) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma card_prime_powers_le {Y : ℝ} (hY : 16 ≤ Y) :
    (((Finset.Icc 2 ⌊Y⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) ≤
      2 * Real.sqrt Y * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  let P := (Finset.Icc 2 ⌊Real.sqrt Y⌋₊).filter Nat.Prime
  let K := Finset.Icc 2 (Nat.log 2 ⌊Y⌋₊)
  have hsub : ∀ n ∈ (Finset.Icc 2 ⌊Y⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0),
      ∃ pk ∈ P ×ˢ K, pk.1 ^ pk.2 = n := by
    intro n hn
    have hmem := Finset.mem_filter.1 hn
    have hne : Λ n ≠ 0 := hmem.2.2
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hnp)
    rcases (isPrimePow_nat_iff n).1 hpp with ⟨p, k, hp, hk_pos, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hmem.2.1 (hpk ▸ hp)
    have hn_le : n ≤ ⌊Y⌋₊ := (Finset.mem_Icc.1 hmem.1).2
    have hp_sq : p ^ 2 ≤ ⌊Y⌋₊ := le_trans (Nat.pow_le_pow_right hp.pos hk2) (hpk ▸ hn_le)
    have hp_le : p ≤ ⌊Real.sqrt Y⌋₊ := by
      apply Nat.le_floor
      rw [Real.le_sqrt (Nat.cast_nonneg p) hY0.le]
      exact (by exact_mod_cast hp_sq : (p : ℝ) ^ 2 ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le hY0.le)
    have hk_le : k ≤ Nat.log 2 ⌊Y⌋₊ := by
      have h2k : 2 ^ k ≤ ⌊Y⌋₊ := le_trans (Nat.pow_le_pow_left hp.two_le k) (hpk ▸ hn_le)
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    exact ⟨(p, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, hp_le⟩, hp⟩,
      Finset.mem_Icc.2 ⟨hk2, hk_le⟩⟩, hpk⟩
  have hcard : ((Finset.Icc 2 ⌊Y⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card ≤ (P ×ˢ K).card := by
    have hsub_img : (Finset.Icc 2 ⌊Y⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0) ⊆
        (P ×ˢ K).image (fun pk => pk.1 ^ pk.2) := by
      intro n hn; rcases hsub n hn with ⟨pk, hpk, heq⟩
      exact Finset.mem_image.2 ⟨pk, hpk, heq⟩
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hP_card : (P.card : ℝ) ≤ Real.sqrt Y := by
    have h1 : P.card ≤ ⌊Real.sqrt Y⌋₊ := by
      have := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 2 ⌊Real.sqrt Y⌋₊))
      rw [Nat.card_Icc] at this; dsimp only [P]; omega
    exact (by exact_mod_cast h1 : (P.card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg Y))
  have hK_card : (K.card : ℝ) ≤ 2 * Real.log Y := by
    have h1 : K.card ≤ Nat.log 2 ⌊Y⌋₊ := by dsimp only [K]; rw [Nat.card_Icc]; omega
    have h2 : ((Nat.log 2 ⌊Y⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ Real.log Y := by
      have hfl_pos : 0 < ⌊Y⌋₊ := Nat.floor_pos.2 (by linarith)
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊Y⌋₊) ≤ Y :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hfl_pos.ne' : (2 : ℝ) ^ (Nat.log 2 ⌊Y⌋₊) ≤ (⌊Y⌋₊ : ℝ)).trans
          (Nat.floor_le hY0.le)
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : (K.card : ℝ) ≤ (Nat.log 2 ⌊Y⌋₊ : ℝ) := by exact_mod_cast h1
    nlinarith
  calc (((Finset.Icc 2 ⌊Y⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ)
      ≤ ((P ×ˢ K).card : ℝ) := by exact_mod_cast hcard
    _ = (P.card : ℝ) * (K.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ Real.sqrt Y * (2 * Real.log Y) := mul_le_mul hP_card hK_card (Nat.cast_nonneg _) (Real.sqrt_nonneg Y)
    _ = 2 * Real.sqrt Y * Real.log Y := by ring

private lemma norm_denom1_ge {σ u : ℝ} (hσ : 1 / 2 ≤ σ) :
    (1 / 2 : ℝ) * (1 + u ^ 2) ≤ ‖((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)‖ ∧
    |u| ^ 2 ≤ ‖((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)‖ := by
  have h1 : 1 / 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ ∧ |u| ≤ ‖(σ : ℂ) + Complex.I * u‖ := by
    constructor
    · calc (1 / 2 : ℝ) ≤ σ := hσ
        _ ≤ |((σ : ℂ) + Complex.I * u).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    · calc |u| = |((σ : ℂ) + Complex.I * u).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
  have h2 : 1 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ ∧ |u| ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ := by
    constructor
    · calc (1 : ℝ) ≤ σ + 1 := by linarith
        _ ≤ |((σ : ℂ) + Complex.I * u + 1).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    · calc |u| = |((σ : ℂ) + Complex.I * u + 1).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
  rw [norm_mul]
  constructor
  · have hsq : 1 / 4 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hle : ‖(σ : ℂ) + Complex.I * u‖ ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
    have hprod1 : 1 / 4 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ := by
      nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * u)]
    have hprod2 : 1 / 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ := by
      nlinarith [h1.1, h2.1]
    nlinarith
  · calc |u| ^ 2 = |u| * |u| := sq |u|
      _ ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ := by
          gcongr; exact h1.2; exact h2.2

private lemma log_pow9_le {y : ℝ} (hy : 3 ≤ y) :
    Real.log y ^ (9 : ℕ) ≤ 18 ^ (9 : ℕ) * y ^ (1 / 2 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hlog_le : Real.log y ≤ 18 * y ^ (1 / 18 : ℝ) := by
    have h1 : Real.log (y ^ (1 / 18 : ℝ)) ≤ y ^ (1 / 18 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 _)).trans (by linarith)
    rw [Real.log_rpow hy0] at h1; linarith
  calc Real.log y ^ (9 : ℕ) ≤ (18 * y ^ (1 / 18 : ℝ)) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 9
    _ = 18 ^ (9 : ℕ) * (y ^ (1 / 18 : ℝ)) ^ (9 : ℕ) := by rw [mul_pow]
    _ = 18 ^ (9 : ℕ) * y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (y ^ (1 / 18 : ℝ)), ← Real.rpow_mul hy0.le]; norm_num

set_option maxHeartbeats 1600000 in
private lemma contour_psi1_bound
    {c A_vk : ℝ} {g : ℂ → ℂ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hA_pos : 0 < A_vk)
    (hg : ∀ σ τ : ℝ, 1 - c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ → σ ≤ 2 →
      DifferentiableAt ℂ g ((σ : ℂ) + Complex.I * (τ : ℂ)) ∧
      ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤ A_vk * Real.log (|τ| + 3) ^ (9 : ℕ) ∧
      ((σ, τ) ≠ (1, 0) →
        riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 ∧
        g ((σ : ℂ) + Complex.I * (τ : ℂ)) =
          -deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) -
          1 / (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1)))
    (h2 : H2)
    {T x τ : ℝ} (hT_big : max (Real.exp (Real.exp 100)) (Real.exp ((10000 / c) ^ (20 : ℝ))) ≤ T)
    (hx_lo : Real.exp ((1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ)) ≤ x)
    (hτ1 : 1 ≤ |τ|) (hτT : |τ| ≤ T) :
    ‖psi1T τ x‖ ≤
      x ^ 2 / |τ| ^ 2 + 4 * x / |τ| +
      (100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * x ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
  rcases h2 with ⟨hPerron, hPole⟩
  have hT_ee : Real.exp (Real.exp 100) ≤ T := le_trans (le_max_left _ _) hT_big
  have hT_c : Real.exp ((10000 / c) ^ (20 : ℝ)) ≤ T := le_trans (le_max_right _ _) hT_big
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_ee
  have hlT_ge : Real.exp 100 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 100)]; exact Real.log_le_log (Real.exp_pos _) hT_ee
  have hlT_c : (10000 / c) ^ (20 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp ((10000 / c) ^ (20 : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hT_c
  have hlT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlT_ge
  have hlT_ge100 : 100 ≤ Real.log T := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_lo
  have hlx_ge : (1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp ((1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hx_lo
  have hlx_ge10 : 10 ≤ Real.log x := by
    have h1 : (20 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
      calc (20 : ℝ) ≤ (Real.exp 100) ^ (97 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            linarith [Real.add_one_le_exp (100 * (97 / 100 : ℝ))]
        _ ≤ Real.log T ^ (97 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
    linarith
  have hlx_pos : 0 < Real.log x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith [Real.add_one_le_exp (Real.log x), Real.exp_log hx_pos]
  let σ₁ : ℝ := 1 + 1 / Real.log x
  have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [div_pos one_pos hlx_pos]
  have hσ₁_le2 : σ₁ ≤ 2 := by
    dsimp [σ₁]; have : 1 / Real.log x ≤ 1 := by rw [div_le_one hlx_pos]; linarith
    linarith
  let U : ℝ := Real.exp (Real.log T ^ (1 / 4 : ℝ))
  have hU_ge3 : 3 ≤ U := by
    have h2 : (2 : ℝ) ≤ Real.log T ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Real.log T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
    linarith [Real.add_one_le_exp (Real.log T ^ (1 / 4 : ℝ))]
  have hU_pos : 0 < U := by linarith
  have hU_le_T : U ≤ T := by
    dsimp only [U]
    have h1 : Real.log T ^ (1 / 4 : ℝ) ≤ Real.log T := by
      calc Real.log T ^ (1 / 4 : ℝ) ≤ Real.log T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log T := Real.rpow_one _
    calc Real.exp (Real.log T ^ (1 / 4 : ℝ)) ≤ Real.exp (Real.log T) := Real.exp_le_exp.2 h1
      _ = T := Real.exp_log hT_pos
  have hlogτU3 : Real.log (|τ| + U + 3) ≤ 2 * Real.log T := by
    have h1 : |τ| + U + 3 ≤ T ^ (2 : ℕ) := by nlinarith
    calc Real.log (|τ| + U + 3) ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by linarith) h1
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogτU3_ge1 : 1 ≤ Real.log (|τ| + U + 3) := by
    have : Real.exp 1 ≤ |τ| + U + 3 := by linarith [Real.exp_one_lt_d9, abs_nonneg τ]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  let σ₀ : ℝ := 1 - c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)
  have hσ₀_ge : 1 / 2 ≤ σ₀ := by
    have hpow : 1 ≤ Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) :=
      Real.one_le_rpow hlogτU3_ge1 (by norm_num)
    have : c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    dsimp [σ₀]; linarith
  have hσ₀_le_σ₁ : σ₀ ≤ σ₁ := by
    have hpow : 0 < Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    dsimp [σ₀, σ₁]; linarith [div_pos hc_pos hpow, div_pos one_pos hlx_pos]
  let F : ℂ → ℂ := fun s => g (s + Complex.I * τ) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
  have hF_vert_eq : ∀ v : ℝ,
      F (σ₁ + Complex.I * v) =
        (-deriv riemannZeta ((σ₁ : ℂ) + Complex.I * (v + τ)) /
          riemannZeta ((σ₁ : ℂ) + Complex.I * (v + τ))) *
          (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
            (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1)) -
        (1 / (((σ₁ : ℂ) + Complex.I * (v + τ)) - 1)) *
          (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
            (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1)) := by
    intro v
    have hne : (σ₁, v + τ) ≠ (1, 0) := fun h => by have := congrArg Prod.fst h; linarith
    have hge : 1 - c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
      have : 0 ≤ c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) :=
        div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) _)
      linarith
    have hgv := (hg σ₁ (v + τ) hge hσ₁_le2).2.2 hne
    have harg : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (τ : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + τ : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [F]; rw [harg, hgv.2, show ((v + τ : ℝ) : ℂ) = (v : ℂ) + (τ : ℂ) from Complex.ofReal_add v τ]; ring
  have hF_diff_rect : DifferentiableOn ℂ F (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-U) U) := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσ₀_le_σ₁, Set.uIcc_of_le (by linarith : -U ≤ U)] at hs
    have hre_ge : σ₀ ≤ s.re := hs.1.1
    have hre_le : s.re ≤ σ₁ := hs.1.2
    have him_abs : |s.im| ≤ U := abs_le.2 hs.2
    have habs_im : |s.im + τ| ≤ |τ| + U := by have := abs_add_le s.im τ; linarith
    have hge : 1 - c / Real.log (|s.im + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ s.re := by
      have hlog_le : Real.log (|s.im + τ| + 3) ≤ Real.log (|τ| + U + 3) :=
        Real.log_le_log (by linarith [abs_nonneg (s.im + τ)]) (by linarith)
      have hpow_le : Real.log (|s.im + τ| + 3) ^ (66668 / 100000 : ℝ) ≤
          Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (s.im + τ)])) hlog_le (by norm_num)
      have hdiv : c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤
          c / Real.log (|s.im + τ| + 3) ^ (66668 / 100000 : ℝ) :=
        div_le_div_of_nonneg_left hc_pos.le
          (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (s.im + τ)])) _) hpow_le
      dsimp only [σ₀] at hre_ge; linarith
    have hs_eq : (s.re : ℂ) + Complex.I * ((s.im + τ : ℝ) : ℂ) = s + Complex.I * (τ : ℂ) := by
      apply Complex.ext <;> simp
    have hdg : DifferentiableAt ℂ (fun z => g (z + Complex.I * τ)) s := by
      have hg0 := (hg s.re (s.im + τ) hge (hre_le.trans hσ₁_le2)).1
      rw [hs_eq] at hg0
      exact hg0.comp s (differentiableAt_id.add (differentiableAt_const _))
    have hdpow : DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1)) s :=
      (differentiableAt_const (x : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 1))
        (Or.inl (by simp [hx_pos] : 0 < ((x : ℂ)).re))
    have hdden : DifferentiableAt ℂ (fun z => z * (z + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    have hden_ne : s * (s + 1) ≠ 0 := by
      have h0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      exact mul_ne_zero h0 h1
    exact ((hdg.mul hdpow).div hdden hden_ne).differentiableWithinAt
  -- Vertical tail bound on `Re = σ₁` for `|v| ≥ 3`:
  let Btail1 : ℝ := (2 ^ (9 : ℕ) * A_vk * 2 * 18 ^ (9 : ℕ) * Real.exp 1) * x ^ 2
  let Btail2 : ℝ := (2 ^ (9 : ℕ) * A_vk * 2 ^ (9 : ℕ) * Real.exp 1) * x ^ 2 * Real.log T ^ (9 : ℕ)
  have hF_norm_tail : ∀ v : ℝ, 3 ≤ |v| →
      ‖F (σ₁ + Complex.I * v)‖ ≤ Btail1 * |v| ^ (-(3 / 2 : ℝ)) + Btail2 * |v| ^ (-(2 : ℝ)) := by
    intro v hv3
    have hv_pos : 0 < |v| := by linarith
    have hge : 1 - c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
      have : 0 ≤ c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) :=
        div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) _)
      linarith
    have hg_bd := (hg σ₁ (v + τ) hge hσ₁_le2).2.1
    have hlog_split : Real.log (|v + τ| + 3) ≤ Real.log (|v| + 3) + 2 * Real.log T := by
      have hprod : |v + τ| + 3 ≤ (|v| + 3) * (|τ| + 3) := by
        have := abs_add_le v τ; nlinarith [abs_nonneg v, abs_nonneg τ]
      have h1 : Real.log (|v + τ| + 3) ≤ Real.log (|v| + 3) + Real.log (|τ| + 3) := by
        calc Real.log (|v + τ| + 3) ≤ Real.log ((|v| + 3) * (|τ| + 3)) :=
              Real.log_le_log (by linarith [abs_nonneg (v + τ)]) hprod
          _ = Real.log (|v| + 3) + Real.log (|τ| + 3) := Real.log_mul (by linarith) (by linarith [abs_nonneg τ])
      have h2 : Real.log (|τ| + 3) ≤ 2 * Real.log T :=
        (Real.log_le_log (by linarith [abs_nonneg τ]) (by linarith)).trans hlogτU3
      linarith
    have hpow9 : Real.log (|v + τ| + 3) ^ (9 : ℕ) ≤
        2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) + 2 ^ (9 : ℕ) * Real.log T ^ (9 : ℕ)) := by
      have h1 : Real.log (|v + τ| + 3) ^ (9 : ℕ) ≤ (Real.log (|v| + 3) + 2 * Real.log T) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) hlog_split 9
      have h2 : (Real.log (|v| + 3) + 2 * Real.log T) ^ (9 : ℕ) ≤
          2 ^ (9 : ℕ) * (Real.log (|v| + 3) ^ (9 : ℕ) + (2 * Real.log T) ^ (9 : ℕ)) := by
        set a := Real.log (|v| + 3); set b := 2 * Real.log T
        have ha : 0 ≤ a := Real.log_nonneg (by linarith)
        have hb : 0 ≤ b := by positivity
        rcases le_total a b with hab | hba
        · calc (a + b) ^ (9 : ℕ) ≤ (2 * b) ^ (9 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 9
            _ = 2 ^ (9 : ℕ) * b ^ (9 : ℕ) := by rw [mul_pow]
            _ ≤ 2 ^ (9 : ℕ) * (a ^ (9 : ℕ) + b ^ (9 : ℕ)) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha 9)) (by positivity)
        · calc (a + b) ^ (9 : ℕ) ≤ (2 * a) ^ (9 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 9
            _ = 2 ^ (9 : ℕ) * a ^ (9 : ℕ) := by rw [mul_pow]
            _ ≤ 2 ^ (9 : ℕ) * (a ^ (9 : ℕ) + b ^ (9 : ℕ)) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb 9)) (by positivity)
      have h3 : Real.log (|v| + 3) ^ (9 : ℕ) ≤ 2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) := by
        have h3a := log_pow9_le (y := |v| + 3) (by linarith)
        have h3b : (|v| + 3) ^ (1 / 2 : ℝ) ≤ 2 * |v| ^ (1 / 2 : ℝ) := by
          calc (|v| + 3) ^ (1 / 2 : ℝ) ≤ (2 * |v|) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ = 2 ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (abs_nonneg v)
            _ ≤ 2 * |v| ^ (1 / 2 : ℝ) := by
                have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
                  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
                exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (abs_nonneg v) _)
        nlinarith [h3a, h3b, pow_nonneg (by norm_num : (0 : ℝ) ≤ 18) 9]
      calc Real.log (|v + τ| + 3) ^ (9 : ℕ)
          ≤ 2 ^ (9 : ℕ) * (Real.log (|v| + 3) ^ (9 : ℕ) + (2 * Real.log T) ^ (9 : ℕ)) := h1.trans h2
        _ ≤ 2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) + (2 * Real.log T) ^ (9 : ℕ)) := by gcongr
        _ = 2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) + 2 ^ (9 : ℕ) * Real.log T ^ (9 : ℕ)) := by rw [mul_pow]
    have hpow_norm : ‖(x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1)‖ = Real.exp 1 * x ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((σ₁ : ℂ) + Complex.I * v + 1).re = (2 : ℕ) + 1 / Real.log x := by simp [σ₁]; push_cast; ring
      rw [hre, Real.rpow_add hx_pos, Real.rpow_natCast, Real.rpow_def_of_pos hx_pos,
        mul_one_div_cancel hlx_pos.ne']; ring
    have hden := (norm_denom1_ge (σ := σ₁) (u := v) (by linarith)).2
    have harg : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (τ : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + τ : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [F]
    rw [harg, norm_div, norm_mul, hpow_norm]
    have hnum_le : ‖g (σ₁ + Complex.I * ((v + τ : ℝ) : ℂ))‖ * (Real.exp 1 * x ^ 2) ≤
        (A_vk * (2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) + 2 ^ (9 : ℕ) * Real.log T ^ (9 : ℕ)))) *
          (Real.exp 1 * x ^ 2) :=
      mul_le_mul_of_nonneg_right (hg_bd.trans (mul_le_mul_of_nonneg_left hpow9 hA_pos.le)) (by positivity)
    have hrp1 : |v| ^ (1 / 2 : ℝ) / |v| ^ (2 : ℕ) = |v| ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hv_pos]; norm_num
    have hrp2 : (1 : ℝ) / |v| ^ (2 : ℕ) = |v| ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    calc ‖g (σ₁ + Complex.I * ((v + τ : ℝ) : ℂ))‖ * (Real.exp 1 * x ^ 2) /
          ‖((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1)‖
        ≤ ((A_vk * (2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) + 2 ^ (9 : ℕ) * Real.log T ^ (9 : ℕ)))) *
            (Real.exp 1 * x ^ 2)) / |v| ^ (2 : ℕ) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden
      _ = Btail1 * (|v| ^ (1 / 2 : ℝ) / |v| ^ (2 : ℕ)) + Btail2 * ((1 : ℝ) / |v| ^ (2 : ℕ)) := by
          dsimp only [Btail1, Btail2]; ring
      _ = Btail1 * |v| ^ (-(3 / 2 : ℝ)) + Btail2 * |v| ^ (-(2 : ℝ)) := by rw [hrp1, hrp2]
  -- Continuity and integrability of `F` and `P` on `Re = σ₁`:
  have hF_cont_vert : Continuous (fun v : ℝ => F (σ₁ + Complex.I * v)) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have hge : 1 - c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
      have : 0 ≤ c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) :=
        div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) _)
      linarith
    have hseq : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (τ : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + τ : ℝ) : ℂ) := by
      push_cast; ring
    have hg_d : DifferentiableAt ℂ (fun z : ℂ => g (z + Complex.I * τ)) ((σ₁ : ℂ) + Complex.I * v) := by
      have h1 : DifferentiableAt ℂ g ((σ₁ : ℂ) + Complex.I * v + Complex.I * τ) := by
        rw [hseq]; exact (hg σ₁ (v + τ) hge hσ₁_le2).1
      exact h1.comp ((σ₁ : ℂ) + Complex.I * v) (differentiableAt_id.add (differentiableAt_const _))
    have hden_ne : ((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) ≠ 0 := by
      have h0 : (σ₁ : ℂ) + Complex.I * v ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h1 : (σ₁ : ℂ) + Complex.I * v + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      exact mul_ne_zero h0 h1
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) ((σ₁ : ℂ) + Complex.I * v) :=
      (differentiableAt_const (x : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 1))
        (Or.inl (by simp [hx_pos] : 0 < ((x : ℂ)).re))
    have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) ((σ₁ : ℂ) + Complex.I * v) :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    have hFd : DifferentiableAt ℂ F ((σ₁ : ℂ) + Complex.I * v) := (hg_d.mul hpow).div hden hden_ne
    have hlin : Continuous (fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact ContinuousAt.comp (g := F) (f := fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) hFd.continuousAt hlin.continuousAt
  have hF_int : Integrable (fun v : ℝ => F (σ₁ + Complex.I * v)) volume := by
    have htail_int : IntegrableOn (fun v : ℝ => Btail1 * |v| ^ (-(3 / 2 : ℝ)) + Btail2 * |v| ^ (-(2 : ℝ)))
        (Set.Ici 3) volume := by
      have h1 : IntegrableOn (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi (3 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 3)
      have h2 : IntegrableOn (fun v : ℝ => v ^ (-(2 : ℝ))) (Set.Ioi (3 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 3)
      have hIci : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(3 / 2 : ℝ)) + Btail2 * v ^ (-(2 : ℝ))) (Set.Ici (3 : ℝ)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact (h1.const_mul Btail1).add (h2.const_mul Btail2)
      refine hIci.congr_fun (fun v hv => ?_) measurableSet_Ici
      simp only [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hv)]
    have htail_neg : IntegrableOn (fun v : ℝ => Btail1 * |v| ^ (-(3 / 2 : ℝ)) + Btail2 * |v| ^ (-(2 : ℝ)))
        (Set.Iic (-3)) volume := by
      have hcomp := htail_int.comp_neg
      convert hcomp using 1
      · ext v; simp
      · funext v; simp
    have hmid : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Icc (-3) 3) volume :=
      hF_cont_vert.continuousOn.integrableOn_compact isCompact_Icc
    have hpos : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Ici 3) volume :=
      htail_int.mono' hF_cont_vert.aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ici).2 (Filter.Eventually.of_forall fun v hv =>
          hF_norm_tail v (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hv)]; exact hv)))
    have hneg : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Iic (-3)) volume :=
      htail_neg.mono' hF_cont_vert.aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun v hv =>
          hF_norm_tail v (by have hv' : v ≤ -3 := hv; rw [abs_of_neg (by linarith)]; linarith)))
    have hunion : (Set.Iic (-3 : ℝ) ∪ Set.Icc (-3) 3) ∪ Set.Ici 3 = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
      by_cases h1 : v ≤ -3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v ≤ 3
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    rw [← integrableOn_univ, ← hunion]
    exact (hneg.union hmid).union hpos
  have hP_int : Integrable (fun v : ℝ =>
      (1 / (((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1)) * (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
        (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1))) volume := by
    have hP_cont : Continuous (fun v : ℝ =>
        (1 / (((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1)) * (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
          (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1))) := by
      refine continuous_iff_continuousAt.2 fun v => ?_
      have hne1 : ((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne2 : ((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) ≠ 0 := by
        have h0 : (σ₁ : ℂ) + Complex.I * v ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ₁ : ℂ) + Complex.I * v + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero h0 h1
      have hlin : Continuous (fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      have hcp : ContinuousAt (fun w : ℝ => (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * w + 1)) v := by
        have hd : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) ((σ₁ : ℂ) + Complex.I * v) :=
          (differentiableAt_const (x : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 1))
            (Or.inl (by simp [hx_pos] : 0 < ((x : ℂ)).re))
        exact ContinuousAt.comp (g := fun z : ℂ => (x : ℂ) ^ (z + 1))
          (f := fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) hd.continuousAt hlin.continuousAt
      have hsub_c : Continuous (fun w : ℝ => ((σ₁ : ℂ) + Complex.I * ((w : ℂ) + (τ : ℂ))) - 1) :=
        (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).sub continuous_const
      have hden_c : Continuous (fun w : ℝ => ((σ₁ : ℂ) + Complex.I * (w : ℂ)) * ((σ₁ : ℂ) + Complex.I * (w : ℂ) + 1)) :=
        hlin.mul (hlin.add continuous_const)
      exact ((continuousAt_const.div hsub_c.continuousAt hne1).mul hcp).div hden_c.continuousAt hne2
    let C_P : ℝ := (Real.log x * Real.exp 1 * x ^ 2) * 2
    refine (integrable_inv_one_add_sq.const_mul C_P).mono' hP_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have h1 : 1 / Real.log x ≤ ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1‖ := by
      calc 1 / Real.log x = |(((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1).re| := by
            simp [σ₁, abs_of_pos hlx_pos]
        _ ≤ _ := Complex.abs_re_le_norm _
    have hpow_norm : ‖(x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1)‖ = Real.exp 1 * x ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((σ₁ : ℂ) + Complex.I * v + 1).re = (2 : ℕ) + 1 / Real.log x := by simp [σ₁]; push_cast; ring
      rw [hre, Real.rpow_add hx_pos, Real.rpow_natCast, Real.rpow_def_of_pos hx_pos,
        mul_one_div_cancel hlx_pos.ne']; ring
    have hden := (norm_denom1_ge (σ := σ₁) (u := v) (by linarith)).1
    rw [norm_div, norm_mul, norm_div, norm_one, hpow_norm]
    have hinv1 : 1 / ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1‖ ≤ Real.log x := by
      rw [div_le_iff₀ (lt_of_lt_of_le (div_pos one_pos hlx_pos) h1)]
      have := mul_le_mul_of_nonneg_left h1 hlx_pos.le
      rwa [mul_one_div_cancel hlx_pos.ne'] at this
    calc (1 / ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1‖) * (Real.exp 1 * x ^ 2) /
          ‖((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1)‖
        ≤ (Real.log x * (Real.exp 1 * x ^ 2)) / ((1 / 2) * (1 + v ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hinv1 (by positivity)) (by positivity) hden
      _ = C_P * (1 + v ^ 2)⁻¹ := by dsimp [C_P]; field_simp
  have hpsi1_split : psi1T τ x =
      ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v)) +
      ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
        (1 / (((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1)) * (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
          (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1))) := by
    rw [show psi1T τ x = _ from hPerron x σ₁ τ hx_ge1 hσ₁_gt1 hσ₁_le2, ← mul_add, ← integral_add hF_int hP_int]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; rw [hF_vert_eq v]; ring
  have hsplit : ∫ v : ℝ, F (σ₁ + Complex.I * v) =
      (∫ v in (-U)..U, F (σ₁ + Complex.I * v)) +
      (∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v)) +
      (∫ v in Set.Ioi U, F (σ₁ + Complex.I * v)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h12 : Disjoint (Set.Iic (-U)) (Set.Ioc (-U) U) := by
      rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    have h123 : Disjoint (Set.Iic (-U) ∪ Set.Ioc (-U) U) (Set.Ioi U) := by
      rw [Set.disjoint_left]; intro v h1 h2
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
    have hunion : (Set.Iic (-U) ∪ Set.Ioc (-U) U) ∪ Set.Ioi U = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases h1 : v ≤ -U
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v ≤ U
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    have h_all : ∫ v : ℝ, F (σ₁ + Complex.I * v) =
        ∫ v in (Set.Iic (-U) ∪ Set.Ioc (-U) U) ∪ Set.Ioi U, F (σ₁ + Complex.I * v) := by
      rw [hunion, setIntegral_univ]
    rw [h_all,
      setIntegral_union h123 measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
      setIntegral_union h12 measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn]
    ring
  -- 1. Vertical tails:
  have hIoi1 : ∫ v in Set.Ioi U, v ^ (-(3 / 2 : ℝ)) = 2 * U ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hU_pos]
    have : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
    rw [this]; ring
  have hIoi2 : ∫ v in Set.Ioi U, v ^ (-(2 : ℝ)) = U ^ (-(1 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hU_pos]
    have : (-(2 : ℝ) + 1) = -(1 : ℝ) := by norm_num
    rw [this]; ring
  have htail_pos : ‖∫ v in Set.Ioi U, F (σ₁ + Complex.I * v)‖ ≤
      Btail1 * (2 * U ^ (-(1 / 2 : ℝ))) + Btail2 * U ^ (-(1 : ℝ)) := by
    have hi1 : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(3 / 2 : ℝ))) (Set.Ioi U) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hU_pos).const_mul Btail1
    have hi2 : IntegrableOn (fun v : ℝ => Btail2 * v ^ (-(2 : ℝ))) (Set.Ioi U) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hU_pos).const_mul Btail2
    calc ‖∫ v in Set.Ioi U, F (σ₁ + Complex.I * v)‖
        ≤ ∫ v in Set.Ioi U, ‖F (σ₁ + Complex.I * v)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Ioi U, (Btail1 * v ^ (-(3 / 2 : ℝ)) + Btail2 * v ^ (-(2 : ℝ))) := by
          refine setIntegral_mono_on hF_int.integrableOn.norm (hi1.add hi2) measurableSet_Ioi fun v hv => ?_
          have hv3 : 3 ≤ |v| := by rw [abs_of_pos (lt_trans hU_pos hv)]; linarith [Set.mem_Ioi.1 hv]
          have h1 := hF_norm_tail v hv3
          rwa [abs_of_pos (lt_trans hU_pos hv)] at h1
      _ = Btail1 * (∫ v in Set.Ioi U, v ^ (-(3 / 2 : ℝ))) + Btail2 * (∫ v in Set.Ioi U, v ^ (-(2 : ℝ))) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ = _ := by rw [hIoi1, hIoi2]
  have htail_neg : ‖∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v)‖ ≤
      Btail1 * (2 * U ^ (-(1 / 2 : ℝ))) + Btail2 * U ^ (-(1 : ℝ)) := by
    have hi_pos : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(3 / 2 : ℝ)) + Btail2 * v ^ (-(2 : ℝ))) (Set.Ici U) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hU_pos).const_mul Btail1).add
         ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hU_pos).const_mul Btail2)
    have hint_dom : IntegrableOn (fun v : ℝ => Btail1 * (-v) ^ (-(3 / 2 : ℝ)) + Btail2 * (-v) ^ (-(2 : ℝ)))
        (Set.Iic (-U)) volume := by
      have hcomp := hi_pos.comp_neg
      convert hcomp using 1; ext v; simp
    have hdom_eq : ∫ v in Set.Iic (-U), (Btail1 * (-v) ^ (-(3 / 2 : ℝ)) + Btail2 * (-v) ^ (-(2 : ℝ))) =
        Btail1 * (2 * U ^ (-(1 / 2 : ℝ))) + Btail2 * U ^ (-(1 : ℝ)) := by
      have h1 : ∫ v in Set.Iic (-U), (Btail1 * (-v) ^ (-(3 / 2 : ℝ)) + Btail2 * (-v) ^ (-(2 : ℝ))) =
          ∫ v in Set.Ici U, (Btail1 * v ^ (-(3 / 2 : ℝ)) + Btail2 * v ^ (-(2 : ℝ))) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Iic]
        have hneg := MeasureTheory.integral_neg_eq_self
          (fun v : ℝ => (Set.Ici U).indicator (fun w => Btail1 * w ^ (-(3 / 2 : ℝ)) + Btail2 * w ^ (-(2 : ℝ))) v) volume
        convert hneg using 1
        congr 1; funext x
        by_cases hx : x ≤ -U
        · have hx' : U ≤ -x := by linarith
          simp [Set.indicator_of_mem, hx, hx']
        · have hx' : ¬ U ≤ -x := by linarith
          simp [Set.indicator_of_notMem, hx, hx']
      rw [h1, integral_Ici_eq_integral_Ioi,
        integral_add ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hU_pos).const_mul Btail1)
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hU_pos).const_mul Btail2),
        integral_const_mul, integral_const_mul, hIoi1, hIoi2]
    calc ‖∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v)‖
        ≤ ∫ v in Set.Iic (-U), ‖F (σ₁ + Complex.I * v)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Iic (-U), (Btail1 * (-v) ^ (-(3 / 2 : ℝ)) + Btail2 * (-v) ^ (-(2 : ℝ))) := by
          refine setIntegral_mono_on hF_int.integrableOn.norm hint_dom measurableSet_Iic fun v hv => ?_
          have hv_neg : v < 0 := lt_of_le_of_lt hv (by linarith)
          have hv3 : 3 ≤ |v| := by rw [abs_of_neg hv_neg]; linarith [Set.mem_Iic.1 hv]
          have h1 := hF_norm_tail v hv3
          rwa [abs_of_neg hv_neg] at h1
      _ = _ := hdom_eq
  -- 2. Cauchy's theorem on `[σ₀, σ₁] × [-U, U]`:
  have hCauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((σ₀ : ℂ) + (-U : ℝ) * Complex.I) ((σ₁ : ℂ) + (U : ℝ) * Complex.I)
    (by
      have hre1 : ((σ₀ : ℂ) + (-U : ℝ) * Complex.I).re = σ₀ := by simp
      have hre2 : ((σ₁ : ℂ) + (U : ℝ) * Complex.I).re = σ₁ := by simp
      have him1 : ((σ₀ : ℂ) + (-U : ℝ) * Complex.I).im = -U := by simp
      have him2 : ((σ₁ : ℂ) + (U : ℝ) * Complex.I).im = U := by simp
      rw [hre1, hre2, him1, him2]; exact hF_diff_rect)
  have hrect_rearrange :
      ∫ v in (-U)..U, F (σ₁ + Complex.I * v) =
        (∫ v in (-U)..U, F (σ₀ + Complex.I * v)) +
        Complex.I * ((∫ σ in σ₀..σ₁, F (σ + (-U : ℝ) * Complex.I)) -
                     (∫ σ in σ₀..σ₁, F (σ + (U : ℝ) * Complex.I))) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add, smul_eq_mul] at hCauchy
    have hcomm1 : (∫ y : ℝ in (-U)..U, F (↑σ₁ + ↑y * Complex.I)) = ∫ v in (-U)..U, F (σ₁ + Complex.I * v) :=
      intervalIntegral.integral_congr fun v _ => by ring_nf
    have hcomm2 : (∫ y : ℝ in (-U)..U, F (↑σ₀ + ↑y * Complex.I)) = ∫ v in (-U)..U, F (σ₀ + Complex.I * v) :=
      intervalIntegral.integral_congr fun v _ => by ring_nf
    rw [hcomm1, hcomm2] at hCauchy
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -Complex.I * hCauchy + (∫ v in (-U)..U, F (σ₁ + Complex.I * v)) * hI2
      - (∫ v in (-U)..U, F (σ₀ + Complex.I * v)) * hI2
  -- 3. Horizontal edges `Im = ±U`:
  have hhoriz_bd : ∀ sgn : ℝ, |sgn| = U →
      ‖∫ σ in σ₀..σ₁, F (σ + (sgn : ℂ) * Complex.I)‖ ≤
        A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2 := by
    intro sgn hsgn
    have hbd_pt : ∀ σ ∈ Set.uIoc σ₀ σ₁,
        ‖F (σ + (sgn : ℂ) * Complex.I)‖ ≤ A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2 := by
      intro σ hσ
      rw [Set.uIoc_of_le hσ₀_le_σ₁] at hσ
      have hσ_ge : σ₀ ≤ σ := hσ.1.le
      have hσ_le : σ ≤ σ₁ := hσ.2
      have habs_st : |sgn + τ| ≤ |τ| + U := by have := abs_add_le sgn τ; linarith
      have hlog_le : Real.log (|sgn + τ| + 3) ≤ Real.log (|τ| + U + 3) :=
        Real.log_le_log (by linarith [abs_nonneg (sgn + τ)]) (by linarith)
      have hge : 1 - c / Real.log (|sgn + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ := by
        have hpow_le : Real.log (|sgn + τ| + 3) ^ (66668 / 100000 : ℝ) ≤
            Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (sgn + τ)])) hlog_le (by norm_num)
        have hdiv : c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤
            c / Real.log (|sgn + τ| + 3) ^ (66668 / 100000 : ℝ) :=
          div_le_div_of_nonneg_left hc_pos.le
            (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (sgn + τ)])) _) hpow_le
        dsimp only [σ₀] at hσ_ge; linarith
      have hseq : (σ : ℂ) + (sgn : ℂ) * Complex.I = (σ : ℂ) + Complex.I * (sgn : ℂ) := by ring
      rw [hseq]
      have harg : (σ : ℂ) + Complex.I * (sgn : ℂ) + Complex.I * (τ : ℂ) = (σ : ℂ) + Complex.I * ((sgn + τ : ℝ) : ℂ) := by
        push_cast; ring
      have hg_bd := (hg σ (sgn + τ) hge (hσ_le.trans hσ₁_le2)).2.1
      have hpow_norm : ‖(x : ℂ) ^ ((σ : ℂ) + Complex.I * sgn + 1)‖ ≤ Real.exp 1 * x ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show ((σ : ℂ) + Complex.I * sgn + 1).re = σ + 1 by simp]
        calc x ^ (σ + 1) ≤ x ^ (σ₁ + 1) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
          _ = Real.exp 1 * x ^ 2 := by
              have : σ₁ + 1 = (2 : ℕ) + 1 / Real.log x := by dsimp [σ₁]; push_cast; ring
              rw [this, Real.rpow_add hx_pos, Real.rpow_natCast, Real.rpow_def_of_pos hx_pos,
                mul_one_div_cancel hlx_pos.ne']; ring
      have hden := (norm_denom1_ge (σ := σ) (u := sgn) (by linarith)).2
      rw [hsgn] at hden
      dsimp only [F]
      rw [harg, norm_div, norm_mul]
      calc ‖g (σ + Complex.I * ((sgn + τ : ℝ) : ℂ))‖ * ‖(x : ℂ) ^ ((σ : ℂ) + Complex.I * sgn + 1)‖ /
            ‖((σ : ℂ) + Complex.I * sgn) * ((σ : ℂ) + Complex.I * sgn + 1)‖
          ≤ (A_vk * (2 * Real.log T) ^ (9 : ℕ)) * (Real.exp 1 * x ^ 2) / U ^ 2 := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hden
            refine mul_le_mul ?_ hpow_norm (norm_nonneg _) (by positivity)
            exact hg_bd.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (sgn + τ)])) (hlog_le.trans hlogτU3) 9) hA_pos.le)
        _ = _ := by ring
    have hlen : |σ₁ - σ₀| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h1 : 1 / Real.log x ≤ 1 / 2 := by rw [div_le_iff₀ hlx_pos]; linarith
      have h2 : c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤ 1 / 4 := by
        have hpow : 1 ≤ Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) := Real.one_le_rpow hlogτU3_ge1 (by norm_num)
        rw [div_le_iff₀ (by linarith)]; nlinarith
      dsimp only [σ₁, σ₀]; linarith
    calc ‖∫ σ in σ₀..σ₁, F (σ + (sgn : ℂ) * Complex.I)‖
        ≤ (A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2) * |σ₁ - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
      _ ≤ A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2 := by
          have hnn : 0 ≤ A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2 := by positivity
          nlinarith
  -- 4. Left vertical edge `Re = σ₀`:
  have hleft_bd : ‖∫ v in (-U)..U, F (σ₀ + Complex.I * v)‖ ≤
      (2 * Real.pi * A_vk * (2 * Real.log T) ^ (9 : ℕ)) * x ^ 2 *
        Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by
    have hpow_sig0 : x ^ (σ₀ + 1) =
        x ^ 2 * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by
      have : σ₀ + 1 = (2 : ℕ) + (-c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by
        dsimp [σ₀]; push_cast; ring
      rw [this, Real.rpow_add hx_pos, Real.rpow_natCast, Real.rpow_def_of_pos hx_pos]
      congr 2; ring
    have hcont_left : ContinuousOn (fun v : ℝ => F (σ₀ + Complex.I * v)) (Set.uIcc (-U) U) := by
      have hlin : Continuous (fun w : ℝ => (σ₀ : ℂ) + Complex.I * (w : ℂ)) :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      refine hF_diff_rect.continuousOn.comp hlin.continuousOn fun w hw => ?_
      exact ⟨by simp [Set.left_mem_uIcc], by simpa using hw⟩
    have hint_inv : IntervalIntegrable (fun v : ℝ =>
        (2 * A_vk * (2 * Real.log T) ^ (9 : ℕ) * x ^ 2 *
          Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))) *
          (1 + v ^ 2)⁻¹) volume (-U) U :=
      (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
    have hint_atan : ∫ v in (-U)..U, (1 + v ^ 2)⁻¹ ≤ Real.pi := by
      rw [integral_inv_one_add_sq]
      linarith [Real.arctan_lt_pi_div_two U, Real.neg_pi_div_two_lt_arctan (-U)]
    calc ‖∫ v in (-U)..U, F (σ₀ + Complex.I * v)‖
        ≤ ∫ v in (-U)..U, ‖F (σ₀ + Complex.I * v)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-U)..U,
            (2 * A_vk * (2 * Real.log T) ^ (9 : ℕ) * x ^ 2 *
              Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))) *
              (1 + v ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont_left.norm.intervalIntegrable) hint_inv fun v hv => ?_
          have hv_abs : |v| ≤ U := abs_le.2 hv
          have habs_vt : |v + τ| ≤ |τ| + U := by have := abs_add_le v τ; linarith
          have hlog_le : Real.log (|v + τ| + 3) ≤ Real.log (|τ| + U + 3) :=
            Real.log_le_log (by linarith [abs_nonneg (v + τ)]) (by linarith)
          have hge : 1 - c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₀ := by
            have hpow_le : Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) ≤
                Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) hlog_le (by norm_num)
            have hdiv : c / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤
                c / Real.log (|v + τ| + 3) ^ (66668 / 100000 : ℝ) :=
              div_le_div_of_nonneg_left hc_pos.le
                (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (v + τ)])) _) hpow_le
            dsimp only [σ₀]; linarith
          have hg_bd := (hg σ₀ (v + τ) hge (by linarith)).2.1
          have hpow_norm : ‖(x : ℂ) ^ ((σ₀ : ℂ) + Complex.I * v + 1)‖ =
              x ^ 2 * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show ((σ₀ : ℂ) + Complex.I * v + 1).re = σ₀ + 1 by simp,
              hpow_sig0]
          have hden := (norm_denom1_ge (σ := σ₀) (u := v) hσ₀_ge).1
          have harg : (σ₀ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (τ : ℂ) = (σ₀ : ℂ) + Complex.I * ((v + τ : ℝ) : ℂ) := by
            push_cast; ring
          dsimp only [F]
          rw [harg, norm_div, norm_mul, hpow_norm]
          calc ‖g (σ₀ + Complex.I * ((v + τ : ℝ) : ℂ))‖ *
                (x ^ 2 * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))) /
                ‖((σ₀ : ℂ) + Complex.I * v) * ((σ₀ : ℂ) + Complex.I * v + 1)‖
              ≤ (A_vk * (2 * Real.log T) ^ (9 : ℕ)) *
                  (x ^ 2 * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))) /
                  ((1 / 2) * (1 + v ^ 2)) := by
                refine div_le_div₀ (by positivity) ?_ (by positivity) hden
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact hg_bd.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (v + τ)])) (hlog_le.trans hlogτU3) 9) hA_pos.le)
            _ = _ := by field_simp
      _ = _ * ∫ v in (-U)..U, (1 + v ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ _ * Real.pi := mul_le_mul_of_nonneg_left hint_atan (by positivity)
      _ = (2 * Real.pi * A_vk * (2 * Real.log T) ^ (9 : ℕ)) * x ^ 2 *
            Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by ring
  -- 5. Exponential decay bounds against `E = exp(-(1/4) * (log T)^(1/4))`:
  set E : ℝ := Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  have hU_mhalf : U ^ (-(1 / 2 : ℝ)) ≤ E := by
    dsimp only [U, E]
    rw [← Real.exp_mul]; apply Real.exp_le_exp.2
    have : 0 ≤ Real.log T ^ (1 / 4 : ℝ) := by positivity
    linarith
  have hlT9_le : Real.log T ^ (9 : ℕ) ≤ Real.exp ((1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
    have hll : 9 * Real.log (Real.log T) ≤ (1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ) := by
      have hr : Real.log (Real.log T ^ (1 / 8 : ℝ)) ≤ Real.log T ^ (1 / 8 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlT_pos _)).trans (by linarith)
      rw [Real.log_rpow hlT_pos] at hr
      have h144 : (144 : ℝ) ≤ Real.log T ^ (1 / 8 : ℝ) := by
        calc (144 : ℝ) ≤ (Real.exp 100) ^ (1 / 8 : ℝ) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
              have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100 * (1 / 8 : ℝ)) 4
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
              norm_num at hsum; linarith
          _ ≤ Real.log T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
      have hsq : Real.log T ^ (1 / 8 : ℝ) * Real.log T ^ (1 / 8 : ℝ) = Real.log T ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hlT_pos]; norm_num
      nlinarith [Real.rpow_nonneg hlT_pos.le (1 / 8 : ℝ)]
    rw [show Real.log T ^ (9 : ℕ) = Real.exp (9 * Real.log (Real.log T)) by
      rw [show (9 : ℝ) * Real.log (Real.log T) = Real.log (Real.log T) * ((9 : ℕ) : ℝ) by push_cast; ring,
        ← Real.rpow_def_of_pos hlT_pos, Real.rpow_natCast]]
    exact Real.exp_le_exp.2 hll
  have hlT9_U : Real.log T ^ (9 : ℕ) * U ^ (-(1 : ℝ)) ≤ E := by
    dsimp only [U, E]
    calc Real.log T ^ (9 : ℕ) * Real.exp (Real.log T ^ (1 / 4 : ℝ)) ^ (-(1 : ℝ))
        ≤ Real.exp ((1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) * Real.exp (-(Real.log T ^ (1 / 4 : ℝ))) := by
          rw [← Real.exp_mul, mul_neg_one]
          exact mul_le_mul_of_nonneg_right hlT9_le (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
          apply Real.exp_le_exp.2
          have hnn : 0 ≤ Real.log T ^ (1 / 4 : ℝ) := by positivity
          linarith
  have hlT9_U2 : Real.log T ^ (9 : ℕ) / U ^ (2 : ℕ) ≤ E := by
    have hle : Real.log T ^ (9 : ℕ) / U ^ (2 : ℕ) ≤ Real.log T ^ (9 : ℕ) * U ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hU_pos.le, Real.rpow_one, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) hU_pos (by nlinarith)
    exact hle.trans hlT9_U
  have hleft_exp : Real.log T ^ (9 : ℕ) *
      Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) ≤ E := by
    have hden_le : Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) ≤ 2 * Real.log T ^ (66668 / 100000 : ℝ) := by
      calc Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)
          ≤ (2 * Real.log T) ^ (66668 / 100000 : ℝ) := Real.rpow_le_rpow (by linarith) hlogτU3 (by norm_num)
        _ = 2 ^ (66668 / 100000 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ) := Real.mul_rpow (by norm_num) hlT_pos.le
        _ ≤ 2 * Real.log T ^ (66668 / 100000 : ℝ) := by
            have h2 : (2 : ℝ) ^ (66668 / 100000 : ℝ) ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (66668 / 100000 : ℝ) ≤ 1)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have harg_ge : Real.log T ^ (1 / 4 : ℝ) ≤ c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hc_rp : 10000 / c ≤ Real.log T ^ (1 / 20 : ℝ) := by
        calc 10000 / c = ((10000 / c) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ Real.log T ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hlT_c (by norm_num)
      have h1 : 4 * Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ) ≤ c * Real.log T ^ (97 / 100 : ℝ) := by
        have hexp_le : Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ) * Real.log T ^ (1 / 20 : ℝ) ≤
            Real.log T ^ (97 / 100 : ℝ) := by
          rw [← Real.rpow_add hlT_pos, ← Real.rpow_add hlT_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h4c : 4 ≤ c * Real.log T ^ (1 / 20 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hc_rp hc_pos.le
          have hc_eq : c * (10000 / c) = 10000 := by field_simp [hc_pos.ne']
          linarith
        have hnn : 0 ≤ Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ) := by positivity
        calc 4 * Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ)
            = 4 * (Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ)) := by ring
          _ ≤ (c * Real.log T ^ (1 / 20 : ℝ)) * (Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ)) :=
              mul_le_mul_of_nonneg_right h4c hnn
          _ = c * (Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ) * Real.log T ^ (1 / 20 : ℝ)) := by ring
          _ ≤ c * Real.log T ^ (97 / 100 : ℝ) := mul_le_mul_of_nonneg_left hexp_le hc_pos.le
      calc Real.log T ^ (1 / 4 : ℝ) * Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)
          ≤ Real.log T ^ (1 / 4 : ℝ) * (2 * Real.log T ^ (66668 / 100000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (1 / 2 : ℝ) * (4 * Real.log T ^ (1 / 4 : ℝ) * Real.log T ^ (66668 / 100000 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (c * Real.log T ^ (97 / 100 : ℝ)) := by linarith
        _ = c * ((1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ)) := by ring
        _ ≤ c * Real.log x := mul_le_mul_of_nonneg_left hlx_ge hc_pos.le
    calc Real.log T ^ (9 : ℕ) * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))
        ≤ Real.exp ((1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) * Real.exp (-(Real.log T ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul hlT9_le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
          have : -c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ) =
              -(c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ)) := by ring
          linarith
      _ = Real.exp (-(1 / 2 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ E := by
          dsimp only [E]; apply Real.exp_le_exp.2
          have hnn : 0 ≤ Real.log T ^ (1 / 4 : ℝ) := by positivity
          linarith
  -- Assemble all contour pieces:
  have hF_tot : ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
      (2 * Real.pi) * ((100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * x ^ 2 * E) := by
    have hrect_norm : ‖∫ v in (-U)..U, F (σ₁ + Complex.I * v)‖ ≤
        ‖∫ v in (-U)..U, F (σ₀ + Complex.I * v)‖ +
        ‖∫ σ in σ₀..σ₁, F (σ + (-U : ℝ) * Complex.I)‖ +
        ‖∫ σ in σ₀..σ₁, F (σ + (U : ℝ) * Complex.I)‖ := by
      rw [hrect_rearrange]
      have h1 := norm_add_le (∫ v in (-U)..U, F (σ₀ + Complex.I * v))
        (Complex.I * ((∫ σ in σ₀..σ₁, F (σ + (-U : ℝ) * Complex.I)) -
                      (∫ σ in σ₀..σ₁, F (σ + (U : ℝ) * Complex.I))))
      rw [norm_mul, Complex.norm_I, one_mul] at h1
      linarith [norm_sub_le (∫ σ in σ₀..σ₁, F (σ + (-U : ℝ) * Complex.I))
        (∫ σ in σ₀..σ₁, F (σ + (U : ℝ) * Complex.I))]
    have htot1 : ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
        ‖∫ v in (-U)..U, F (σ₁ + Complex.I * v)‖ +
        ‖∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v)‖ +
        ‖∫ v in Set.Ioi U, F (σ₁ + Complex.I * v)‖ := by
      rw [hsplit]
      linarith [norm_add_le ((∫ v in (-U)..U, F (σ₁ + Complex.I * v)) +
          (∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v))) (∫ v in Set.Ioi U, F (σ₁ + Complex.I * v)),
        norm_add_le (∫ v in (-U)..U, F (σ₁ + Complex.I * v)) (∫ v in Set.Iic (-U), F (σ₁ + Complex.I * v))]
    have hhor1 := hhoriz_bd (-U) (by rw [abs_neg, abs_of_pos hU_pos])
    have hhor2 := hhoriz_bd U (abs_of_pos hU_pos)
    have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpi_ge3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
    set W : ℝ := A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * x ^ 2 * E
    have hW_nn : 0 ≤ W := by positivity
    have h2le18 : (2 : ℝ) ^ (9 : ℕ) ≤ 18 ^ (9 : ℕ) := by norm_num
    have hleft_W : ‖∫ v in (-U)..U, F (σ₀ + Complex.I * v)‖ ≤ 2 * Real.pi * W := by
      calc ‖∫ v in (-U)..U, F (σ₀ + Complex.I * v)‖
          ≤ (2 * Real.pi * A_vk * 2 ^ (9 : ℕ) * x ^ 2) *
              (Real.log T ^ (9 : ℕ) * Real.exp (-c * Real.log x / Real.log (|τ| + U + 3) ^ (66668 / 100000 : ℝ))) := by
            have := hleft_bd; rw [mul_pow] at this; linarith
        _ ≤ (2 * Real.pi * A_vk * 2 ^ (9 : ℕ) * x ^ 2) * E := mul_le_mul_of_nonneg_left hleft_exp (by positivity)
        _ ≤ 2 * Real.pi * W := by
            dsimp only [W]
            have h1 : (1 : ℝ) ≤ 18 ^ (9 : ℕ) := by norm_num
            have hfac : 0 ≤ 2 * Real.pi * A_vk * 2 ^ (9 : ℕ) * x ^ 2 * E := by positivity
            nlinarith
    have hhor_W : A_vk * (2 * Real.log T) ^ (9 : ℕ) * (Real.exp 1 * x ^ 2) / U ^ 2 ≤ 3 * W := by
      rw [mul_pow]
      calc A_vk * (2 ^ (9 : ℕ) * Real.log T ^ (9 : ℕ)) * (Real.exp 1 * x ^ 2) / U ^ 2
          = (A_vk * 2 ^ (9 : ℕ) * Real.exp 1 * x ^ 2) * (Real.log T ^ (9 : ℕ) / U ^ 2) := by ring
        _ ≤ (A_vk * 2 ^ (9 : ℕ) * 3 * x ^ 2) * E := by gcongr
        _ ≤ 3 * W := by
            dsimp only [W]
            have h1 : (1 : ℝ) ≤ 18 ^ (9 : ℕ) := by norm_num
            have hfac : 0 ≤ 3 * A_vk * 2 ^ (9 : ℕ) * x ^ 2 * E := by positivity
            nlinarith
    have htail_W : Btail1 * (2 * U ^ (-(1 / 2 : ℝ))) + Btail2 * U ^ (-(1 : ℝ)) ≤ 15 * W := by
      have h1 : Btail1 * (2 * U ^ (-(1 / 2 : ℝ))) ≤ 12 * W := by
        dsimp only [Btail1, W]
        calc (2 ^ (9 : ℕ) * A_vk * 2 * 18 ^ (9 : ℕ) * Real.exp 1) * x ^ 2 * (2 * U ^ (-(1 / 2 : ℝ)))
            ≤ (2 ^ (9 : ℕ) * A_vk * 2 * 18 ^ (9 : ℕ) * 3) * x ^ 2 * (2 * E) := by gcongr
          _ = 12 * (A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * x ^ 2 * E) := by ring
      have h2 : Btail2 * U ^ (-(1 : ℝ)) ≤ 3 * W := by
        dsimp only [Btail2, W]
        calc (2 ^ (9 : ℕ) * A_vk * 2 ^ (9 : ℕ) * Real.exp 1) * x ^ 2 * Real.log T ^ (9 : ℕ) * U ^ (-(1 : ℝ))
            = (2 ^ (9 : ℕ) * A_vk * 2 ^ (9 : ℕ) * Real.exp 1 * x ^ 2) * (Real.log T ^ (9 : ℕ) * U ^ (-(1 : ℝ))) := by ring
          _ ≤ (2 ^ (9 : ℕ) * A_vk * 18 ^ (9 : ℕ) * 3 * x ^ 2) * E := by gcongr
          _ = 3 * (A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * x ^ 2 * E) := by ring
      linarith
    have hfin : 2 * Real.pi * W + 3 * W + 3 * W + 15 * W + 15 * W ≤ 2 * Real.pi * (100 * W) := by nlinarith
    have heq : 2 * Real.pi * (100 * W) = 2 * Real.pi * (100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * x ^ 2 * E) := by
      dsimp only [W]; ring
    linarith [htot1, hrect_norm, hleft_W, hhor1, hhor2, hhor_W, htail_pos, htail_neg, htail_W]
  rw [hpsi1_split]
  have htri := norm_add_le ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v))
    ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
      (1 / (((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (τ : ℂ))) - 1)) * (x : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 1) /
        (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1)))
  have hnorm1 : ‖(1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
      (100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * x ^ 2 * E := by
    rw [norm_mul, norm_div, norm_one,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖
        ≤ 1 / (2 * Real.pi) * ((2 * Real.pi) * ((100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * x ^ 2 * E)) :=
          mul_le_mul_of_nonneg_left hF_tot (by positivity)
      _ = (100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * x ^ 2 * E := by field_simp
  have hnorm2 := hPole x σ₁ τ hx_ge1 hσ₁_gt1 hσ₁_le2 hτ1
  linarith

set_option maxHeartbeats 1200000 in
private lemma main_aux (h1 : H1) (h2 : H2) :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rcases h1 with ⟨c, A_vk, g, hc_pos, hc_le, hA_pos, hg⟩
  let M_vk : ℝ := 100 * A_vk * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)
  let T₀ : ℝ := max (Real.exp (Real.exp 100)) (Real.exp ((10000 / c) ^ (20 : ℝ)))
  refine ⟨1000 * M_vk + 1000, T₀, by positivity,
    fun T A B Δ τ hT hA_exp hAB hB_2A hΔ_lo hΔ_hi hτ1 hτT => ?_⟩
  have hT_ee : Real.exp (Real.exp 100) ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_ee
  have hlT_ge : Real.exp 100 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 100)]; exact Real.log_le_log (Real.exp_pos _) hT_ee
  have hlT_ge100 : 100 ≤ Real.log T := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hlT_pos : 0 < Real.log T := by linarith
  have hA_pos_r : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA_exp
  have hlA_ge : Real.log T ^ (97 / 100 : ℝ) ≤ Real.log A := by
    rw [← Real.log_exp (Real.log T ^ (97 / 100 : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hA_exp
  have hlA_ge20 : 20 ≤ Real.log A := by
    have h1 : (20 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
      calc (20 : ℝ) ≤ (Real.exp 100) ^ (97 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            linarith [Real.add_one_le_exp (100 * (97 / 100 : ℝ))]
        _ ≤ Real.log T ^ (97 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
    linarith
  have hA_ge16 : 16 ≤ A := by linarith [Real.add_one_le_exp (Real.log A), Real.exp_log hA_pos_r]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (div_pos hA_pos_r hlT_pos) hΔ_lo
  let a : ℕ := ⌈A - Δ⌉₊
  let b : ℕ := ⌊B + Δ⌋₊
  have ha_ge12 : 12 ≤ a := by exact_mod_cast le_trans (by linarith : (12 : ℝ) ≤ A - Δ) (Nat.le_ceil (A - Δ))
  have hab : a ≤ b := by
    have h1 : (a : ℝ) < A - Δ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : B + Δ - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (B + Δ)]
    have hΔ_ge2 : 2 ≤ Δ := by
      have h1 : Real.log T ≤ A / 2 := by
        have : 2 * Real.log T ≤ Real.exp (Real.log T ^ (97 / 100 : ℝ)) := by
          have hll : Real.log (2 * Real.log T) ≤ Real.log T ^ (97 / 100 : ℝ) := by
            have h1 : Real.log (2 * Real.log T) ≤ Real.log 2 + Real.log (Real.log T) := by
              rw [Real.log_mul (by norm_num) hlT_pos.ne']
            have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h3 : Real.log (Real.log T) ≤ 2 * Real.log T ^ (1 / 2 : ℝ) := by
              have hr : Real.log (Real.log T ^ (1 / 2 : ℝ)) ≤ Real.log T ^ (1 / 2 : ℝ) :=
                (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlT_pos _)).trans (by linarith)
              rw [Real.log_rpow hlT_pos] at hr; linarith
            have h4 : 3 * Real.log T ^ (1 / 2 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
              have h5 : (3 : ℝ) ≤ Real.log T ^ (47 / 100 : ℝ) := by
                calc (3 : ℝ) ≤ (Real.exp 100) ^ (47 / 100 : ℝ) := by
                      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                      linarith [Real.add_one_le_exp (100 * (47 / 100 : ℝ))]
                  _ ≤ Real.log T ^ (47 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
              calc 3 * Real.log T ^ (1 / 2 : ℝ) ≤ Real.log T ^ (47 / 100 : ℝ) * Real.log T ^ (1 / 2 : ℝ) := by gcongr
                _ = Real.log T ^ (97 / 100 : ℝ) := by rw [← Real.rpow_add hlT_pos]; norm_num
            have h1le : (1 : ℝ) ≤ Real.log T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
            linarith
          calc 2 * Real.log T = Real.exp (Real.log (2 * Real.log T)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (Real.log T ^ (97 / 100 : ℝ)) := Real.exp_le_exp.2 hll
        linarith
      have : (2 : ℝ) ≤ A / Real.log T := (le_div_iff₀ hlT_pos).2 (by linarith)
      linarith
    exact_mod_cast (by linarith : (a : ℝ) ≤ (b : ℝ))
  let w : ℕ → ℝ := fun p => max 0 (min 1 (min (((p : ℝ) - (A - Δ)) / Δ) (((B + Δ) - (p : ℝ)) / Δ)))
  let f : ℕ → ℝ := fun n => w n / Real.log (n : ℝ)
  let u_seq : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ))
  -- Split `∑_{p prime} w(p) p^{-iτ}` into `∑_{n ∈ Icc a b} Λ(n) n^{-iτ} (w n / log n)` minus prime powers:
  have hprime_eq : ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, ((w p : ℝ) : ℂ) * (p : ℂ) ^ (-Complex.I * (τ : ℂ)) =
      (∑ n ∈ Finset.Icc a b, u_seq n * (f n : ℂ)) -
      (∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (f n : ℂ)) := by
    have hsplit_fin := (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) Nat.Prime (fun n => u_seq n * (f n : ℂ))).symm
    have hprime_term : ∑ n ∈ (Finset.Icc a b).filter Nat.Prime, u_seq n * (f n : ℂ) =
        ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, ((w p : ℝ) : ℂ) * (p : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.1 hp).2
      have hlogp_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      dsimp only [u_seq, f]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, Complex.ofReal_div]; field_simp [hlogp_ne]
    rw [hsplit_fin, hprime_term]; ring
  -- `f` vanishes at `a-2, a-1, b+1, b+2`:
  have hw_zero_lo : ∀ n : ℕ, (n : ℝ) ≤ A - Δ → w n = 0 := fun n hn => by
    dsimp only [w]
    have hneg : ((n : ℝ) - (A - Δ)) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_pos.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hneg))
  have hw_zero_hi : ∀ n : ℕ, B + Δ ≤ (n : ℝ) → w n = 0 := fun n hn => by
    dsimp only [w]
    have hneg : ((B + Δ) - (n : ℝ)) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_pos.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hneg))
  have hfa2 : f (a - 2) = 0 := by
    dsimp only [f]; rw [hw_zero_lo (a - 2) (by
      have h1 : (a : ℝ) < A - Δ + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      linarith), zero_div]
  have hfa1 : f (a - 1) = 0 := by
    dsimp only [f]; rw [hw_zero_lo (a - 1) (by
      have h1 : (a : ℝ) < A - Δ + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      linarith), zero_div]
  have hfb1 : f (b + 1) = 0 := by
    dsimp only [f]; rw [hw_zero_hi (b + 1) (by push_cast; linarith [Nat.lt_floor_add_one (B + Δ)]), zero_div]
  have hfb2 : f (b + 2) = 0 := by
    dsimp only [f]; rw [hw_zero_hi (b + 2) (by push_cast; linarith [Nat.lt_floor_add_one (B + Δ)]), zero_div]
  -- Bound `‖psi1T τ k‖` for all `k ∈ Icc (a - 1) (b + 1)`:
  have hP_bd : ∀ k ∈ Finset.Icc (a - 1) (b + 1),
      ‖psi1T τ (k : ℝ)‖ ≤
        9 * A ^ 2 / |τ| ^ 2 + 12 * A / |τ| +
        9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
    intro k hk
    have hk_ge : A / 2 ≤ (k : ℝ) := by
      have h1 : A - Δ ≤ (a : ℝ) := Nat.le_ceil (A - Δ)
      have h2 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h3 : ((a - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      linarith
    have hk_le : (k : ℝ) ≤ 3 * A := by
      have h1 : (b : ℝ) ≤ B + Δ := Nat.floor_le (by linarith)
      have h2 : (k : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).2
      push_cast at h2; linarith
    have hk_exp : Real.exp ((1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ)) ≤ (k : ℝ) := by
      have h1 : Real.log (A / 2) ≤ Real.log (k : ℝ) := Real.log_le_log (by linarith) hk_ge
      rw [Real.log_div hA_pos_r.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : (1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ) ≤ Real.log (k : ℝ) := by linarith
      calc Real.exp ((1 / 2 : ℝ) * Real.log T ^ (97 / 100 : ℝ)) ≤ Real.exp (Real.log (k : ℝ)) := Real.exp_le_exp.2 h2
        _ = (k : ℝ) := Real.exp_log (by linarith)
    have hcb := contour_psi1_bound hc_pos hc_le hA_pos hg h2 hT hk_exp hτ1 hτT
    have hk2 : (k : ℝ) ^ 2 ≤ 9 * A ^ 2 := by nlinarith
    have h1 : (k : ℝ) ^ 2 / |τ| ^ 2 ≤ 9 * A ^ 2 / |τ| ^ 2 := div_le_div_of_nonneg_right hk2 (by positivity)
    have h2' : 4 * (k : ℝ) / |τ| ≤ 12 * A / |τ| := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : M_vk * (k : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) ≤
        9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ M_vk * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by positivity
      nlinarith
    dsimp only [M_vk] at h3 ⊢; linarith
  -- Apply `abel2_sum_Icc` + `sum_abs_diff2_tent_div_log`:
  have habel_bd : ‖∑ n ∈ Finset.Icc a b, u_seq n * (f n : ℂ)‖ ≤
      (9 * A ^ 2 / |τ| ^ 2 + 12 * A / |τ| +
        9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) *
      (16 / (Δ * Real.log A)) := by
    rw [abel2_sum_Icc (by omega) hab u_seq f hfa2 hfa1 hfb1 hfb2]
    calc ‖∑ k ∈ Finset.Icc (a - 1) (b + 1),
            (∑ n ∈ Finset.Icc 1 k, u_seq n * (((k : ℝ) - (n : ℝ) : ℝ) : ℂ)) *
              (((f (k - 1) - 2 * f k + f (k + 1)) : ℝ) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc (a - 1) (b + 1),
            ‖(∑ n ∈ Finset.Icc 1 k, u_seq n * (((k : ℝ) - (n : ℝ) : ℝ) : ℂ)) *
              (((f (k - 1) - 2 * f k + f (k + 1)) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (a - 1) (b + 1),
            (9 * A ^ 2 / |τ| ^ 2 + 12 * A / |τ| +
              9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) *
              |f (k - 1) - 2 * f k + f (k + 1)| := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hPeq : ∑ n ∈ Finset.Icc 1 k, u_seq n * (((k : ℝ) - (n : ℝ) : ℝ) : ℂ) = psi1T τ (k : ℝ) := by
            unfold psi1T; rw [Nat.floor_natCast]
          rw [hPeq]
          exact mul_le_mul_of_nonneg_right (hP_bd k hk) (abs_nonneg _)
      _ = (9 * A ^ 2 / |τ| ^ 2 + 12 * A / |τ| +
            9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) *
          ∑ k ∈ Finset.Icc (a - 1) (b + 1), |f (k - 1) - 2 * f k + f (k + 1)| := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_diff2_tent_div_log hA_ge16 hAB hΔ_pos hΔ_hi) (by positivity)
  -- Prime-power error `≤ 2 * √(3A) * log(3A) ≤ A * exp(-(log T)^(1/20))`:
  have hpp_bd : ‖∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (f n : ℂ)‖ ≤
      A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
    have h1 : ‖∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (f n : ℂ)‖ ≤
        (((Finset.Icc 2 ⌊3 * A⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), ‖u_seq n * (f n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), (if Λ n ≠ 0 then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hna : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
            dsimp only [u_seq, f]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Complex.norm_natCast_cpow_of_pos (by omega), show (-Complex.I * (τ : ℂ)).re = 0 by simp,
              Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (le_max_left _ _) hlogn.le)]
            by_cases hL : Λ n = 0
            · simp [hL]
            · rw [if_pos hL]
              have hw1 : w n ≤ 1 := max_le (by norm_num) (min_le_left _ _)
              have hLle : Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              calc Λ n * (w n / Real.log (n : ℝ)) ≤ Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) := by gcongr
                _ = 1 := by field_simp [hlogn.ne']
        _ = (((Finset.Icc a b).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_filter]; simp
        _ ≤ (((Finset.Icc 2 ⌊3 * A⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (by
              intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              refine ⟨⟨by omega, le_trans hn.1.2 (Nat.floor_mono (by linarith))⟩, hn.2⟩)
    have h2 := h1.trans (card_prime_powers_le (by linarith : 16 ≤ 3 * A))
    have h3 : 2 * Real.sqrt (3 * A) * Real.log (3 * A) ≤ A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
      have hsq : Real.sqrt (3 * A) ≤ 2 * Real.sqrt A := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg A]
      have hlog3A : Real.log (3 * A) ≤ 2 * Real.log A := by
        rw [Real.log_mul (by norm_num) hA_pos_r.ne']
        have : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have hrem : 8 * Real.log A * Real.exp (Real.log T ^ (1 / 20 : ℝ)) ≤ Real.sqrt A := by
        have hl_bound : Real.log (8 * Real.log A) + Real.log T ^ (1 / 20 : ℝ) ≤ Real.log A / 2 := by
          have h1 : Real.log (8 * Real.log A) ≤ 3 + Real.log (Real.log A) := by
            rw [Real.log_mul (by norm_num) (by linarith)]
            have h8 : Real.log 8 ≤ 3 := by
              have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
              rw [this, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hbig : (1000 : ℝ) ≤ Real.log A := by
            have h1 : (1000 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
              calc (1000 : ℝ) ≤ (Real.exp 100) ^ (97 / 100 : ℝ) := by
                    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100 * (97 / 100 : ℝ)) 4
                    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
                    norm_num at hsum; linarith
                _ ≤ Real.log T ^ (97 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
            linarith
          have h2 : Real.log (Real.log A) ≤ Real.log A / 8 := by
            have hr2 : Real.log (Real.log A ^ (1 / 2 : ℝ)) ≤ Real.log A ^ (1 / 2 : ℝ) :=
              (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
            rw [Real.log_rpow (by linarith)] at hr2
            have h16 : (16 : ℝ) ≤ Real.log A ^ (1 / 2 : ℝ) := by
              calc (16 : ℝ) = ((16 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ Real.log A ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
            have hsqA : Real.log A ^ (1 / 2 : ℝ) * Real.log A ^ (1 / 2 : ℝ) = Real.log A := by
              rw [← Real.rpow_add (by linarith)]; norm_num
            nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log A) (1 / 2 : ℝ)]
          have h3 : Real.log T ^ (1 / 20 : ℝ) ≤ Real.log A / 4 := by
            have h4 : (4 : ℝ) ≤ Real.log T ^ (92 / 100 : ℝ) := by
              calc (4 : ℝ) ≤ (Real.exp 100) ^ (92 / 100 : ℝ) := by
                    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                    linarith [Real.add_one_le_exp (100 * (92 / 100 : ℝ))]
                _ ≤ Real.log T ^ (92 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
            have hprod : 4 * Real.log T ^ (1 / 20 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
              calc 4 * Real.log T ^ (1 / 20 : ℝ) ≤ Real.log T ^ (92 / 100 : ℝ) * Real.log T ^ (1 / 20 : ℝ) := by gcongr
                _ = Real.log T ^ (97 / 100 : ℝ) := by rw [← Real.rpow_add hlT_pos]; norm_num
            linarith
          linarith
        calc 8 * Real.log A * Real.exp (Real.log T ^ (1 / 20 : ℝ))
            = Real.exp (Real.log (8 * Real.log A) + Real.log T ^ (1 / 20 : ℝ)) := by
              rw [Real.exp_add, Real.exp_log (by positivity)]
          _ ≤ Real.exp (Real.log A / 2) := Real.exp_le_exp.2 hl_bound
          _ = Real.sqrt A := by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hA_pos_r]; congr 1; ring
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos_r.le
      have hlog3A_nn : 0 ≤ Real.log (3 * A) := Real.log_nonneg (by linarith)
      calc 2 * Real.sqrt (3 * A) * Real.log (3 * A)
          ≤ 2 * (2 * Real.sqrt A) * (2 * Real.log A) := by gcongr
        _ = (8 * Real.log A * Real.exp (Real.log T ^ (1 / 20 : ℝ))) * Real.sqrt A *
              Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
            rw [show 8 * Real.log A * Real.exp (Real.log T ^ (1 / 20 : ℝ)) * Real.sqrt A *
                Real.exp (-Real.log T ^ (1 / 20 : ℝ)) =
                (8 * Real.log A * Real.sqrt A) * (Real.exp (Real.log T ^ (1 / 20 : ℝ)) * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) by ring,
              ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
        _ ≤ Real.sqrt A * Real.sqrt A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by gcongr
        _ = A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by rw [hsqA]
    exact h2.trans h3
  -- Finally bound each of the 3 Abel terms against `A^2 / (Δ τ^2 log A) + A exp(-(log T)^(1/20))`:
  have hterm1 : (9 * A ^ 2 / |τ| ^ 2) * (16 / (Δ * Real.log A)) = 144 * (A ^ 2 / (Δ * τ ^ 2 * Real.log A)) := by
    rw [sq_abs]; field_simp [hΔ_pos.ne', (by linarith : Real.log A ≠ 0), (by linarith : |τ| ≠ 0)]; ring
  have hterm2 : (12 * A / |τ|) * (16 / (Δ * Real.log A)) ≤
      192 * (A ^ 2 / (Δ * τ ^ 2 * Real.log A)) + 192 * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) := by
    by_cases hτA : |τ| ≤ A
    · have h1 : (12 * A / |τ|) * (16 / (Δ * Real.log A)) ≤ 192 * (A ^ 2 / (Δ * τ ^ 2 * Real.log A)) := by
        have heq1 : (12 * A / |τ|) * (16 / (Δ * Real.log A)) = 192 * (A * |τ|) / (Δ * τ ^ 2 * Real.log A) := by
          rw [← sq_abs τ]; field_simp [hΔ_pos.ne', (by linarith : Real.log A ≠ 0), (by linarith : |τ| ≠ 0)]; ring
        rw [heq1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [show (0 : ℝ) ≤ 192 * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) by positivity]
    · push Not at hτA
      have h1 : (12 * A / |τ|) * (16 / (Δ * Real.log A)) ≤ 192 * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) := by
        have hA_div : A / |τ| ≤ 1 := (div_le_one (by linarith)).2 hτA.le
        have hΔ_inv : 1 / (Δ * Real.log A) ≤ Real.log T / A := by
          calc 1 / (Δ * Real.log A) ≤ 1 / Δ := one_div_le_one_div_of_le hΔ_pos (by nlinarith)
            _ ≤ 1 / (A / Real.log T) := one_div_le_one_div_of_le (by positivity) hΔ_lo
            _ = Real.log T / A := by field_simp [hA_pos_r.ne', hlT_pos.ne']
        have hlT_exp : Real.log T / A ≤ A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
          have h1 : Real.log T * Real.exp (Real.log T ^ (1 / 20 : ℝ)) ≤ A := by
            have hl : Real.log (Real.log T) + Real.log T ^ (1 / 20 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
              have hll : Real.log (Real.log T) ≤ 2 * Real.log T ^ (1 / 2 : ℝ) := by
                have hr : Real.log (Real.log T ^ (1 / 2 : ℝ)) ≤ Real.log T ^ (1 / 2 : ℝ) :=
                  (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlT_pos _)).trans (by linarith)
                rw [Real.log_rpow hlT_pos] at hr; linarith
              have hle1 : Real.log T ^ (1 / 20 : ℝ) ≤ Real.log T ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              have h3 : 3 * Real.log T ^ (1 / 2 : ℝ) ≤ Real.log T ^ (97 / 100 : ℝ) := by
                have h5 : (3 : ℝ) ≤ Real.log T ^ (47 / 100 : ℝ) := by
                  calc (3 : ℝ) ≤ (Real.exp 100) ^ (47 / 100 : ℝ) := by
                        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                        linarith [Real.add_one_le_exp (100 * (47 / 100 : ℝ))]
                    _ ≤ Real.log T ^ (47 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
                calc 3 * Real.log T ^ (1 / 2 : ℝ) ≤ Real.log T ^ (47 / 100 : ℝ) * Real.log T ^ (1 / 2 : ℝ) := by gcongr
                  _ = Real.log T ^ (97 / 100 : ℝ) := by rw [← Real.rpow_add hlT_pos]; norm_num
              linarith
            calc Real.log T * Real.exp (Real.log T ^ (1 / 20 : ℝ))
                = Real.exp (Real.log (Real.log T) + Real.log T ^ (1 / 20 : ℝ)) := by rw [Real.exp_add, Real.exp_log hlT_pos]
              _ ≤ Real.exp (Real.log T ^ (97 / 100 : ℝ)) := Real.exp_le_exp.2 hl
              _ ≤ A := hA_exp
          have hA1 : (1 : ℝ) ≤ A := by linarith
          calc Real.log T / A ≤ Real.log T := div_le_self hlT_pos.le hA1
            _ = (Real.log T * Real.exp (Real.log T ^ (1 / 20 : ℝ))) * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        calc (12 * A / |τ|) * (16 / (Δ * Real.log A))
            = 192 * (A / |τ|) * (1 / (Δ * Real.log A)) := by ring
          _ ≤ 192 * 1 * (Real.log T / A) := by gcongr
          _ ≤ 192 * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) := by linarith
      linarith [show (0 : ℝ) ≤ 192 * (A ^ 2 / (Δ * τ ^ 2 * Real.log A)) by positivity]
  have hterm3 : (9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) * (16 / (Δ * Real.log A)) ≤
      144 * M_vk * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) := by
    have hΔ_inv : A / (Δ * Real.log A) ≤ Real.log T := by
      have h1 : A / Δ ≤ Real.log T := (div_le_iff₀ hΔ_pos).2 (by rw [div_le_iff₀ hlT_pos] at hΔ_lo; linarith)
      calc A / (Δ * Real.log A) = (A / Δ) / Real.log A := by ring
        _ ≤ A / Δ := div_le_self (by positivity) (by linarith)
        _ ≤ Real.log T := h1
    have hexp_dec : Real.log T * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) ≤
        Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by
      have hl : Real.log (Real.log T) + Real.log T ^ (1 / 20 : ℝ) ≤ (1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ) := by
        have hr : Real.log (Real.log T ^ (1 / 8 : ℝ)) ≤ Real.log T ^ (1 / 8 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlT_pos _)).trans (by linarith)
        rw [Real.log_rpow hlT_pos] at hr
        have h64 : (64 : ℝ) ≤ Real.log T ^ (1 / 8 : ℝ) := by
          calc (64 : ℝ) ≤ (Real.exp 100) ^ (1 / 8 : ℝ) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100 * (1 / 8 : ℝ)) 4
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
                norm_num at hsum; linarith
            _ ≤ Real.log T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
        have hsq : Real.log T ^ (1 / 8 : ℝ) * Real.log T ^ (1 / 8 : ℝ) = Real.log T ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hlT_pos]; norm_num
        have h1 : Real.log (Real.log T) ≤ (1 / 8 : ℝ) * Real.log T ^ (1 / 4 : ℝ) := by
          nlinarith [Real.rpow_nonneg hlT_pos.le (1 / 8 : ℝ)]
        have h2 : Real.log T ^ (1 / 20 : ℝ) ≤ (1 / 8 : ℝ) * Real.log T ^ (1 / 4 : ℝ) := by
          have h8 : (8 : ℝ) ≤ Real.log T ^ (1 / 5 : ℝ) := by
            calc (8 : ℝ) ≤ (Real.exp 100) ^ (1 / 5 : ℝ) := by
                  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                  linarith [Real.add_one_le_exp (100 * (1 / 5 : ℝ))]
              _ ≤ Real.log T ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlT_ge (by norm_num)
          calc Real.log T ^ (1 / 20 : ℝ) = (1 / 8 : ℝ) * (8 * Real.log T ^ (1 / 20 : ℝ)) := by ring
            _ ≤ (1 / 8 : ℝ) * (Real.log T ^ (1 / 5 : ℝ) * Real.log T ^ (1 / 20 : ℝ)) := by gcongr
            _ = (1 / 8 : ℝ) * Real.log T ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hlT_pos]; norm_num
        linarith
      calc Real.log T * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))
          = Real.exp (Real.log (Real.log T) - (1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlT_pos]; ring_nf
        _ ≤ Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    calc (9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) * (16 / (Δ * Real.log A))
        = (144 * M_vk * A) * ((A / (Δ * Real.log A)) * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) := by ring
      _ ≤ (144 * M_vk * A) * (Real.log T * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) := by gcongr
      _ ≤ (144 * M_vk * A) * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by gcongr
      _ = 144 * M_vk * (A * Real.exp (-Real.log T ^ (1 / 20 : ℝ))) := by ring
  rw [hprime_eq]
  have htri := norm_sub_le (∑ n ∈ Finset.Icc a b, u_seq n * (f n : ℂ))
    (∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (f n : ℂ))
  have hS_nn : 0 ≤ A ^ 2 / (Δ * τ ^ 2 * Real.log A) := by positivity
  have hE_nn : 0 ≤ A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)) := by positivity
  have hM_nn : 0 ≤ M_vk := by positivity
  have hdist : (9 * A ^ 2 / |τ| ^ 2 + 12 * A / |τ| +
        9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) * (16 / (Δ * Real.log A)) =
      (9 * A ^ 2 / |τ| ^ 2) * (16 / (Δ * Real.log A)) +
      (12 * A / |τ|) * (16 / (Δ * Real.log A)) +
      (9 * M_vk * A ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log T ^ (1 / 4 : ℝ))) * (16 / (Δ * Real.log A)) := by ring
  nlinarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  fun h1 h2 => main_aux h1 h2

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
