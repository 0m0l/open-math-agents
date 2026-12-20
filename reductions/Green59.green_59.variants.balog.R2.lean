import FormalConjectures.GreensOpenProblems.«59»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt

/-!
# The elementary range of Balog's theorem

For exponents above one half, quotient and remainder by the integer square root
produce two positive summands, each a product of two small factors.
-/

-- Credit: @bigdegenenergy

open Filter
open Green59 (IsSmooth)

namespace OMA.R_Green59_green_59_variants_balog_R2

/-- Elementary range: the requested exponent is strictly greater than one half. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 / 2 - 4 / (9 * Real.sqrt (Real.exp 1)) < ε →
    ∀ᶠ N : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧
      IsSmooth ((N : ℝ) ^ (4 / (9 * Real.sqrt (Real.exp 1)) + ε)) a ∧
      IsSmooth ((N : ℝ) ^ (4 / (9 * Real.sqrt (Real.exp 1)) + ε)) b

/-- Remaining range, including the endpoint at exponent one half. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - 4 / (9 * Real.sqrt (Real.exp 1)) →
    ∀ᶠ N : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧
      IsSmooth ((N : ℝ) ^ (4 / (9 * Real.sqrt (Real.exp 1)) + ε)) a ∧
      IsSmooth ((N : ℝ) ^ (4 / (9 * Real.sqrt (Real.exp 1)) + ε)) b

section

private theorem smooth_mul_of_bounds {y : ℝ} {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huy : (u : ℝ) ≤ y) (hvy : (v : ℝ) ≤ y) :
    IsSmooth y (u * v) := by
  intro p hp
  rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)
    with h | h
  · exact (show (p : ℝ) ≤ (u : ℝ) by exact_mod_cast Nat.le_of_dvd hu h).trans huy
  · exact (show (p : ℝ) ≤ (v : ℝ) by exact_mod_cast Nat.le_of_dvd hv h).trans hvy

private theorem split_into_small_products (N : ℕ) (hN : 4 ≤ N) :
    ∃ u v s t : ℕ, u * v + s * t = N ∧
      0 < u ∧ 0 < v ∧ 0 < s ∧ 0 < t ∧
      u ≤ N.sqrt + 2 ∧ v ≤ N.sqrt + 2 ∧ s ≤ N.sqrt + 2 ∧ t ≤ N.sqrt + 2 := by
  let m := N.sqrt
  let q := N / m
  let r := N % m
  have hm : 2 ≤ m := Nat.le_sqrt.mpr hN
  have hm0 : 0 < m := by omega
  have hmq : m ≤ q := (Nat.le_div_iff_mul_le hm0).mpr (Nat.sqrt_le N)
  have hq : q ≤ m + 2 := by
    have hupper : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
    have hmul : N < (m + 3) * m := by nlinarith
    have hlt : q < m + 3 := (Nat.div_lt_iff_lt_mul hm0).mpr hmul
    omega
  have hr : r < m := Nat.mod_lt N hm0
  have hdiv : r + m * q = N := Nat.mod_add_div N m
  change ∃ u v s t : ℕ, u * v + s * t = N ∧
      0 < u ∧ 0 < v ∧ 0 < s ∧ 0 < t ∧
      u ≤ m + 2 ∧ v ≤ m + 2 ∧ s ≤ m + 2 ∧ t ≤ m + 2
  by_cases hz : r = 0
  · refine ⟨m, 1, m, q - 1, ?_, hm0, by omega, hm0, by omega,
      by omega, by omega, by omega, by omega⟩
    have hsub : q - 1 + 1 = q := by omega
    calc
      m * 1 + m * (q - 1) = m * (q - 1 + 1) := by ring
      _ = N := by rw [hsub]; omega
  · refine ⟨m, q - r, m + 1, r, ?_, hm0, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
    have hsub : q - r + r = q := by omega
    calc
      m * (q - r) + (m + 1) * r = r + m * (q - r + r) := by ring
      _ = N := by rw [hsub]; exact hdiv

private theorem eventually_sqrt_add_two_le_rpow {x : ℝ} (hx : 1 / 2 < x) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ (N.sqrt : ℝ) + 2 ≤ (N : ℝ) ^ x := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (x - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hx)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ), (tendsto_atTop.1 ht) 2] with N hN hg
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hs := Real.sqrt_nonneg (N : ℝ)
  have hsq := Real.sq_sqrt h0
  have hm2 : ((N.sqrt : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le' N
  have hm : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (N.sqrt : ℝ) := Nat.cast_nonneg _
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < (N.sqrt : ℝ) + Real.sqrt (N : ℝ) by linarith)
    nlinarith
  have hs2 : 2 ≤ Real.sqrt (N : ℝ) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 2 + Real.sqrt (N : ℝ) by linarith)
    nlinarith
  have he : (N : ℝ) ^ x = Real.sqrt (N : ℝ) * (N : ℝ) ^ (x - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (show 0 < (N : ℝ) by linarith)]
    congr 1
    ring
  refine ⟨hN, ?_⟩
  calc
    (N.sqrt : ℝ) + 2 ≤ Real.sqrt (N : ℝ) * 2 := by linarith
    _ ≤ Real.sqrt (N : ℝ) * (N : ℝ) ^ (x - 1 / 2) := mul_le_mul_of_nonneg_left hg hs
    _ = (N : ℝ) ^ x := he.symm

end

/-- The square-root construction proves the elementary hypothesis. -/
theorem elementary_range : H1 := by
  intro ε hε
  let x : ℝ := 4 / (9 * Real.sqrt (Real.exp 1)) + ε
  have hx : 1 / 2 < x := by dsimp [x]; linarith
  filter_upwards [eventually_sqrt_add_two_le_rpow hx] with N hN
  obtain ⟨u, v, s, t, hsum, hu, hv, hs, ht, hu', hv', hs', ht'⟩ :=
    split_into_small_products N hN.1
  have hb (w : ℕ) (hw : w ≤ N.sqrt + 2) : (w : ℝ) ≤ (N : ℝ) ^ x :=
    (show (w : ℝ) ≤ (N.sqrt : ℝ) + 2 by exact_mod_cast hw).trans hN.2
  exact ⟨u * v, s * t, Nat.mul_pos hu hv, Nat.mul_pos hs ht, hsum,
    smooth_mul_of_bounds hu hv (hb u hu') (hb v hv'),
    smooth_mul_of_bounds hs ht (hb s hs') (hb t ht')⟩

theorem main : H1 → H2 → type_of% @Green59.green_59.variants.balog := by
  intro h1 h2 ε hε
  rcases lt_or_ge (1 / 2 - 4 / (9 * Real.sqrt (Real.exp 1))) ε with h | h
  · exact h1 ε h
  · exact h2 ε hε h

end OMA.R_Green59_green_59_variants_balog_R2
