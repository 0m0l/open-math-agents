import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1
import Mathlib

/-!
Reduction of `wpc-restriction-conjecture.R1.H2.R1.H2` (the sphere extension estimate
`‖(g dσ)^∨‖_{L^p(ℝⁿ)} ≤ C` for `‖g‖_{L^∞(σ)} ≤ 1`, `n ≥ 3`, `p > 2n/(n-1)`) along the
Stein–Tomas exponent `p_ST = 2(n+1)/(n-1)`.

* `H1`: the open range `2n/(n-1) < p < 2(n+1)/(n-1)`.
* `H2`: the Stein–Tomas endpoint `p = 2(n+1)/(n-1)` (a classical theorem, stated for unit
  `L^∞` inputs).

Proved unconditionally here:

* `extension_enorm_le`: the extension of a unit `L^∞` input is pointwise bounded by the total
  mass `σ(univ) < ∞` of the (pushed-forward) sphere measure.
* `eLpNorm_le_of_enorm_le`: `L^∞`–`L^{p₀}` interpolation. If `‖F‖ₑ ≤ K < ∞` everywhere and
  `‖F‖_{p₀} ≤ C`, then `‖F‖_p ≤ (K^{p-p₀} C^{p₀})^{1/p}` for every `p ≥ p₀ > 0`.

Combining the two, the endpoint bound `H2` propagates to every `p ≥ 2(n+1)/(n-1)` with a
uniform natural constant, so only the open range `H1` and the endpoint `H2` remain.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1

/-- `L^∞`–`L^{p₀}` interpolation: a finite pointwise bound together with an `L^{p₀}` bound
controls every `L^p` norm with `p ≥ p₀`. -/
private lemma eLpNorm_le_of_enorm_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℂ) (K C : ℝ≥0∞) (hK : K ≠ ∞) (hF : ∀ x, ‖F x‖ₑ ≤ K) (p₀ p : ℝ) (hp₀ : 0 < p₀)
    (hp : p₀ ≤ p) (hC : eLpNorm F (ENNReal.ofReal p₀) μ ≤ C) :
    eLpNorm F (ENNReal.ofReal p) μ ≤ (K ^ (p - p₀) * C ^ p₀) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp₀) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le] at hC
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hpt : ∀ x, ‖F x‖ₑ ^ p ≤ K ^ (p - p₀) * ‖F x‖ₑ ^ p₀ := by
    intro x
    have hsplit : p = (p - p₀) + p₀ := by ring
    calc ‖F x‖ₑ ^ p = ‖F x‖ₑ ^ ((p - p₀) + p₀) := by rw [← hsplit]
      _ = ‖F x‖ₑ ^ (p - p₀) * ‖F x‖ₑ ^ p₀ :=
          ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) hp₀.le
      _ ≤ K ^ (p - p₀) * ‖F x‖ₑ ^ p₀ := by
          gcongr
          exact hF x
  calc ∫⁻ x, ‖F x‖ₑ ^ p ∂μ ≤ ∫⁻ x, K ^ (p - p₀) * ‖F x‖ₑ ^ p₀ ∂μ := lintegral_mono hpt
    _ = K ^ (p - p₀) * ∫⁻ x, ‖F x‖ₑ ^ p₀ ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) hK)
    _ = K ^ (p - p₀) * eLpNorm' F p₀ μ ^ p₀ := by
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp₀]
    _ ≤ K ^ (p - p₀) * C ^ p₀ := by
        gcongr

/-- The extension of an input bounded by `1` a.e. is pointwise bounded by the total mass of
the sphere measure. -/
private lemma extension_enorm_le (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val),
      ‖g w‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)‖ₑ ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ w, ‖Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w‖ₑ
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)
      ≤ ∫⁻ _w, 1
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hg] with w hw
        rw [enorm_mul]
        have h1 : ‖Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ))‖ₑ = 1 := by
          rw [← ofReal_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]
          simp
        rw [h1, one_mul, ← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hw
    _ = _ := by simp

/-- The open range `2n/(n-1) < p < 2(n+1)/(n-1)` below the Stein–Tomas exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → p < 2 * ((n : ℝ) + 1) / (n - 1) →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

/-- The Stein–Tomas endpoint `p = 2(n+1)/(n-1)` for unit `L^∞` inputs. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal (2 * ((n : ℝ) + 1) / (n - 1))) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn p hp
  by_cases hlt : p < 2 * ((n : ℝ) + 1) / (n - 1)
  · exact h1 n hn p hp hlt
  · rw [not_lt] at hlt
    obtain ⟨C₀, -, hC₀⟩ := h2 n hn
    set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val with hσ
    set p₀ : ℝ := 2 * ((n : ℝ) + 1) / (n - 1) with hp₀def
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hp₀ : 0 < p₀ := by
      rw [hp₀def]
      apply div_pos _ hn1
      positivity
    have hK : σ Set.univ ≠ ∞ := measure_ne_top σ Set.univ
    set B : ℝ≥0∞ := (σ Set.univ ^ (p - p₀) * (C₀ : ℝ≥0∞) ^ p₀) ^ (1 / p) with hB
    have hBne : B ≠ ∞ := by
      have hp0 : 0 < p := lt_of_lt_of_le hp₀ hlt
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hlt) hK)
        (ENNReal.rpow_ne_top_of_nonneg hp₀.le (ENNReal.natCast_ne_top C₀))
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hBne
    refine ⟨N + 1, by omega, fun g hgm hg => ?_⟩
    have hle := eLpNorm_le_of_enorm_le volume
      (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ)
      (σ Set.univ) (C₀ : ℝ≥0∞) hK (fun x => extension_enorm_le n g hg x) p₀ p hp₀ hlt
      (hC₀ g hgm hg)
    calc _ ≤ B := hle
      _ ≤ (N : ℝ≥0∞) := hN.le
      _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ N

end OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1
