import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Twisted fourth moment plus a gcd sum for the mollified fourth moment.

Reduces `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1.H1`
(the bound `C T^(1+η)` for the integral of `|ζ(1/2+it) M_X(1/2+it)|^4` over `[0, 3T]`,
with `M_X` the truncated Moebius polynomial of length `X = ⌊2 T^(1/100)⌋`) to:
1. `H1`: the twisted fourth moment bound. For `d₁, d₂, d₃, d₄ ≤ X`, the integral of
   `|ζ(1/2+it)|^4 (d₃ d₄ / (d₁ d₂))^(it)` over `[0, 3T]` is at most
   `C T^(1+η) gcd(d₁ d₂, d₃ d₄) / sqrt(d₁ d₂ d₃ d₄)`, which is the size of the main
   term in the Hughes-Young twisted fourth moment asymptotic (twists up to `T^(1/11)`).
   With the factors `d^(-1/2)` of `d^(-1/2-it)` included, the right side becomes
   `C T^(1+η) gcd(d₁ d₂, d₃ d₄) / (d₁ d₂ d₃ d₄)`.
2. `H2`: the elementary gcd sum over `[1, N]^4` of
   `gcd(d₁ d₂, d₃ d₄) / (d₁ d₂ d₃ d₄)` is `O(N^η)` (it is a power of `log N`).

The proof expands `|M_X|^4 = M_X M_X conj(M_X) conj(M_X)` into a four-fold sum,
exchanges the finite sum with the integral, and applies the triangle inequality
with `|μ(d)| ≤ 1`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1

open Complex

/-- Twisted fourth moment of zeta on the critical line, with main-term size bound. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ d₁ d₂ d₃ d₄ : ℕ,
    d₁ ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ → d₂ ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ →
    d₃ ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ → d₄ ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ →
    ‖∫ t in (0 : ℝ)..(3 * T),
      ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((d₁ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          (d₂ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          (starRingEnd ℂ) ((d₃ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (starRingEnd ℂ) ((d₄ : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))))‖ ≤
      C * T ^ (1 + η) * ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ))

/-- Elementary gcd sum bound: the four-fold sum is `O(N^η)` for every `η > 0`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ d₃ ∈ Finset.Icc 1 N, ∑ d₄ ∈ Finset.Icc 1 N,
      ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ)) ≤ C * (N : ℝ) ^ η

private theorem continuous_zeta_half :
    Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

private theorem continuous_w {N d : ℕ} (hd : d ∈ Finset.Icc 1 N) :
    Continuous (fun t : ℝ => (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) := by
  have hd0 : (d : ℂ) ≠ 0 := by
    have hd1 := (Finset.mem_Icc.mp hd).1
    exact_mod_cast (by omega : d ≠ 0)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hd0)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨C₁, hC₁, hb₁⟩ := h1 (η / 2) (by positivity)
  obtain ⟨C₂, hC₂, hb₂⟩ := h2 (η / 2) (by positivity)
  refine ⟨C₁ * C₂ * (2 : ℝ) ^ (η / 2), by positivity, ?_⟩
  intro T hT
  set X : ℕ := ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ with hX
  set D : Finset ℕ := Finset.Icc 1 X with hD
  set Z : ℝ → ℂ := fun t => riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) with hZ
  set w : ℕ → ℝ → ℂ := fun d t => (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) with hw
  set mu : ℕ → ℂ := fun d => (ArithmeticFunction.moebius d : ℂ) with hmu
  set Z4 : ℝ → ℂ := fun t => ((‖Z t‖ ^ 4 : ℝ) : ℂ) with hZ4
  set tw : ℕ → ℕ → ℕ → ℕ → ℝ → ℂ := fun d₁ d₂ d₃ d₄ t =>
    Z4 t * (w d₁ t * w d₂ t * (starRingEnd ℂ) (w d₃ t) * (starRingEnd ℂ) (w d₄ t)) with htw
  set f : ℝ → ℝ := fun t => ‖Z t * ∑ d ∈ D, mu d * w d t‖ ^ 4 with hf
  change ∫ t in (0 : ℝ)..(3 * T), f t ≤ _
  have hconjmu : ∀ d, (starRingEnd ℂ) (mu d) = mu d := by
    intro d; simp [hmu]
  have hpt : ∀ t, ((f t : ℝ) : ℂ) = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ d₃ ∈ D, ∑ d₄ ∈ D,
      (mu d₁ * mu d₂ * mu d₃ * mu d₄) * tw d₁ d₂ d₃ d₄ t := by
    intro t
    have hM : ((‖∑ d ∈ D, mu d * w d t‖ ^ 2 : ℝ) : ℂ) =
        (∑ d ∈ D, mu d * w d t) * (starRingEnd ℂ) (∑ d ∈ D, mu d * w d t) := by
      rw [Complex.mul_conj']; push_cast; rfl
    have hf' : ((f t : ℝ) : ℂ) = Z4 t * (((‖∑ d ∈ D, mu d * w d t‖ ^ 2 : ℝ) : ℂ) *
        ((‖∑ d ∈ D, mu d * w d t‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [hf, hZ4, norm_mul, mul_pow]; push_cast; ring
    rw [hf', hM, map_sum]
    simp only [map_mul, hconjmu]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    refine Finset.sum_congr rfl fun d₃ _ => ?_
    refine Finset.sum_congr rfl fun d₄ _ => ?_
    simp only [htw]
    ring
  have hZc : Continuous Z := continuous_zeta_half
  have hZ4c : Continuous Z4 := by
    simp only [hZ4]; exact Complex.continuous_ofReal.comp ((hZc.norm).pow 4)
  have htwc : ∀ d₁ ∈ D, ∀ d₂ ∈ D, ∀ d₃ ∈ D, ∀ d₄ ∈ D, Continuous (tw d₁ d₂ d₃ d₄) := by
    intro d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄
    simp only [htw]
    exact hZ4c.mul ((((continuous_w h₁).mul (continuous_w h₂)).mul
      (Complex.continuous_conj.comp (continuous_w h₃))).mul
      (Complex.continuous_conj.comp (continuous_w h₄)))
  have hII : ∀ (g : ℝ → ℂ), Continuous g → IntervalIntegrable g MeasureTheory.volume 0 (3 * T) :=
    fun g hg => hg.intervalIntegrable _ _
  have hint : ((∫ t in (0 : ℝ)..(3 * T), f t : ℝ) : ℂ) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ d₃ ∈ D, ∑ d₄ ∈ D,
        (mu d₁ * mu d₂ * mu d₃ * mu d₄) * ∫ t in (0 : ℝ)..(3 * T), tw d₁ d₂ d₃ d₄ t := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun d₁ h₁ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun d₂ h₂ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun d₃ h₃ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun d₄ _ => ?_
            exact intervalIntegral.integral_const_mul _ _
          · intro d₄ h₄
            exact hII _ (continuous_const.mul (htwc d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄))
        · intro d₃ h₃
          exact hII _ (continuous_finsetSum _ fun d₄ h₄ =>
            continuous_const.mul (htwc d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄))
      · intro d₂ h₂
        exact hII _ (continuous_finsetSum _ fun d₃ h₃ => continuous_finsetSum _ fun d₄ h₄ =>
            continuous_const.mul (htwc d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄))
    · intro d₁ h₁
      exact hII _ (continuous_finsetSum _ fun d₂ h₂ => continuous_finsetSum _ fun d₃ h₃ =>
        continuous_finsetSum _ fun d₄ h₄ => continuous_const.mul (htwc d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄))
  set g : ℕ → ℕ → ℕ → ℕ → ℝ := fun d₁ d₂ d₃ d₄ =>
    (Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ) with hg
  have hmu1 : ∀ d, ‖mu d‖ ≤ 1 := by
    intro d
    simp only [hmu, Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D, ∀ d₃ ∈ D, ∀ d₄ ∈ D,
      ‖(mu d₁ * mu d₂ * mu d₃ * mu d₄) * ∫ t in (0 : ℝ)..(3 * T), tw d₁ d₂ d₃ d₄ t‖ ≤
        C₁ * T ^ (1 + η / 2) * g d₁ d₂ d₃ d₄ := by
    intro d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄
    rw [norm_mul]
    have hmm : ‖mu d₁ * mu d₂ * mu d₃ * mu d₄‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_mul]
      have := hmu1 d₁; have := hmu1 d₂; have := hmu1 d₃; have := hmu1 d₄
      have := norm_nonneg (mu d₁); have := norm_nonneg (mu d₂)
      have := norm_nonneg (mu d₃); have := norm_nonneg (mu d₄)
      calc ‖mu d₁‖ * ‖mu d₂‖ * ‖mu d₃‖ * ‖mu d₄‖ ≤ 1 * 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hI := hb₁ T hT d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄
    calc ‖mu d₁ * mu d₂ * mu d₃ * mu d₄‖ * ‖∫ t in (0 : ℝ)..(3 * T), tw d₁ d₂ d₃ d₄ t‖
        ≤ 1 * ‖∫ t in (0 : ℝ)..(3 * T), tw d₁ d₂ d₃ d₄ t‖ :=
          mul_le_mul_of_nonneg_right hmm (norm_nonneg _)
      _ ≤ C₁ * T ^ (1 + η / 2) * g d₁ d₂ d₃ d₄ := by rw [one_mul]; exact hI
  have hTpos : 0 < T := by linarith
  have hCT : 0 ≤ C₁ * T ^ (1 + η / 2) := by positivity
  have hsum : ‖((∫ t in (0 : ℝ)..(3 * T), f t : ℝ) : ℂ)‖ ≤
      C₁ * T ^ (1 + η / 2) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ d₃ ∈ D, ∑ d₄ ∈ D, g d₁ d₂ d₃ d₄ := by
    rw [hint]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₁ h₁ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₂ h₂ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₃ h₃ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d₄ h₄ => hterm d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄
  have hS := hb₂ X
  have hXle : (X : ℝ) ≤ 2 * T := by
    have h0 : 0 ≤ 2 * T ^ (1 / 100 : ℝ) := by positivity
    have h1 : (X : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ) := Nat.floor_le h0
    have h2 : T ^ (1 / 100 : ℝ) ≤ T := by
      calc T ^ (1 / 100 : ℝ) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = T := Real.rpow_one T
    linarith
  have hXpow : (X : ℝ) ^ (η / 2) ≤ (2 : ℝ) ^ (η / 2) * T ^ (η / 2) := by
    rw [← Real.mul_rpow (by norm_num) hTpos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hXle (by positivity)
  have hfin : ∫ t in (0 : ℝ)..(3 * T), f t ≤
      ‖((∫ t in (0 : ℝ)..(3 * T), f t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  calc ∫ t in (0 : ℝ)..(3 * T), f t
      ≤ C₁ * T ^ (1 + η / 2) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ d₃ ∈ D, ∑ d₄ ∈ D, g d₁ d₂ d₃ d₄ :=
        hfin.trans hsum
    _ ≤ C₁ * T ^ (1 + η / 2) * (C₂ * ((2 : ℝ) ^ (η / 2) * T ^ (η / 2))) := by
        gcongr
        exact hS.trans (mul_le_mul_of_nonneg_left hXpow hC₂.le)
    _ = C₁ * C₂ * (2 : ℝ) ^ (η / 2) * (T ^ (1 + η / 2) * T ^ (η / 2)) := by ring
    _ = C₁ * C₂ * (2 : ℝ) ^ (η / 2) * T ^ (1 + η) := by
        rw [← Real.rpow_add hTpos]; congr 2; ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1
