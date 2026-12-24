import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Siegel-Walfisz for real primitive characters of conductor below log X:
- H1: Siegel's theorem at exponent 1/2. A real primitive character of conductor d has no
  real zero above 1 - C d^(-1/2), for one ineffective constant C.
- H2: the explicit-formula consequence. A real primitive character of conductor
  d at most 20 log y with no real zero above 1 - C d^(-1/2) has von Mangoldt sum
  up to y of size at most δ y / (log y)^2, for y large.
The main proof counts at most d characters for each conductor d and at most log X
conductors, and uses log X at most 20 log y because y is at least X^(1/20).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Siegel's theorem at exponent 1/2 for real primitive characters.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ)) < β → χ.LFunction (β : ℂ) ≠ 0

-- Explicit formula plus the classical zero-free region, given no Siegel zero.
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℝ in atTop,
    ∀ (d : ℕ) [NeZero d], 2 < d → (d : ℝ) ≤ 20 * log y →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
        (∀ β : ℝ, 1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ)) < β → χ.LFunction (β : ℂ) ≠ 0) →
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤ δ * y / (log y) ^ 2

lemma card_real_prim_le (q : ℕ) :
    ((univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
        χ.IsPrimitive ∧ χ ^ 2 = 1)).card : ℝ) ≤ (q : ℝ) + 1 := by
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ (q + 1)))
    (fun χ => χ.IsPrimitive ∧ χ ^ 2 = 1)
  have h2 : (univ : Finset (DirichletCharacter ℂ (q + 1))).card = (q + 1).totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (q + 1)
  have h3 := Nat.totient_le (q + 1)
  have h4 := h1.trans (h2.le.trans h3)
  have h5 : (((univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
      χ.IsPrimitive ∧ χ ^ 2 = 1)).card : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    exact_mod_cast h4
  push_cast at h5
  exact h5

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C, hC, hsieg⟩ h2
  intro δ hδ
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (h2 C hC (δ / 400) (by positivity))
  have hrp : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrp.eventually_ge_atTop (max y₀ 2), eventually_ge_atTop 1] with X hX hX1
  intro y hy1 _hy2
  have hyy₀ : y₀ ≤ y := (le_max_left _ _).trans (hX.trans hy1)
  have hy2' : 2 ≤ y := (le_max_right _ _).trans (hX.trans hy1)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < log y := Real.log_pos (by linarith)
  have hlogX0 : 0 ≤ log (X : ℝ) := Real.log_natCast_nonneg X
  have hlogX : log (X : ℝ) ≤ 20 * log y := by
    have h := Real.log_le_log (by positivity) hy1
    rw [Real.log_rpow hXpos] at h
    linarith
  set B : ℝ := δ / 400 * y / (log y) ^ 2 with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have hterm : ∀ q ∈ Ico 2 ⌊log (X : ℝ)⌋₊,
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ log (X : ℝ) * B := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq1 : ((q + 1 : ℕ) : ℝ) ≤ log (X : ℝ) := by
      have hqf : q + 1 ≤ ⌊log (X : ℝ)⌋₊ := hq.2
      calc ((q + 1 : ℕ) : ℝ) ≤ (⌊log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hqf
        _ ≤ log (X : ℝ) := Nat.floor_le hlogX0
    have hd : ((q + 1 : ℕ) : ℝ) ≤ 20 * log y := hq1.trans hlogX
    have hχ : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
        χ.IsPrimitive ∧ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖ ≤ B := by
      intro χ hχ
      obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp hχ).2
      exact hy₀ y hyy₀ (q + 1) (by omega) hd χ hp hs (hsieg (q + 1) (by omega) χ hp hs)
    have hsum := Finset.sum_le_card_nsmul _ _ B hχ
    rw [nsmul_eq_mul] at hsum
    have hq1' : (q : ℝ) + 1 ≤ log (X : ℝ) := by
      push_cast at hq1
      exact hq1
    calc _ ≤ _ := hsum
      _ ≤ ((q : ℝ) + 1) * B := mul_le_mul_of_nonneg_right (card_real_prim_le q) hB0
      _ ≤ log (X : ℝ) * B := mul_le_mul_of_nonneg_right hq1' hB0
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((Ico 2 ⌊log (X : ℝ)⌋₊).card : ℝ) ≤ log (X : ℝ) := by
    rw [Nat.card_Ico]
    calc ((⌊log (X : ℝ)⌋₊ - 2 : ℕ) : ℝ) ≤ (⌊log (X : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
      _ ≤ log (X : ℝ) := Nat.floor_le hlogX0
  have hL0 : (log y) ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
  have hinv : (log y) ^ 2 * ((log y) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hL0
  calc _ ≤ _ := hsum
    _ ≤ log (X : ℝ) * (log (X : ℝ) * B) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hlogX0 hB0)
    _ = (log (X : ℝ) * log (X : ℝ)) * B := by ring
    _ ≤ (20 * log y) * (20 * log y) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul hlogX hlogX hlogX0 (by linarith)) hB0
    _ = δ * y * ((log y) ^ 2 * ((log y) ^ 2)⁻¹) := by rw [hB]; ring
    _ = δ * y := by rw [hinv, mul_one]

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
