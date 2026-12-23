import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.

Steps 1–3 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)} = ∏ (X - ξ j)`, `m = n - k`, `V(z) = ∑ (z - ξ j)⁻¹ = P'/P`, and
`P_k(v) = k⁻¹ ∑_{j<k} |sin((v + jπ)/k)|`, a `π`-periodic function of `v`. For `T ≥ 0` put
`W(T) = (1/2) ∫_{|z| ≤ T} |V| P_k(k arg V - arg P)` and `M(T) = (1/π) ∫_{|z| ≤ T} |V|`.

- `H1` (Step 1, area formula / Crofton for the sampled slices): the sampled slice deficit
  `Λ_k = (1/2) ∫∫ (m - N_k)` is the limit of `2 m T - W(T)`; only the upper half is kept.
- `H2` (angular mean): the planar root energy `U` of `P` is the limit from below of
  `2 m T - M(T)`, by monotone convergence, `∑ |z - ξ j|⁻¹ - |V| = O(|z|⁻³)` (`P` centred), and
  `∫_{|z| ≤ T} |z - ξ|⁻¹ ≤ 2 π T` (circular rearrangement).
- `H3` (Steps 2 and 3, Fourier sampling): `W(T) - M(T) = (1/2) ∫_{|z| ≤ T} |V| (P_k - 2/π)` is at
  most `2 π m R α_k` on `|z| ≤ 2R` and, through the cosine series of `P_k` and the contour shift
  bound for the circular modes `C_q(r)`, at most `8 π m R β_k (95/117)^n / (2n - 1)` on the annulus.

The main theorem chains them: `U ≤ 2 m T - M(T) + ε ≤ 2 m T - W(T) + R E + ε ≤ c + R E + 2 ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

/-- Step 1: the sampled slice deficit is the limit of `2 m T - W(T)` (upper bound kept). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (((n - k : ℕ) : ℝ) -
            (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
            ENNReal.ofReal c →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          2 * ((n - k : ℕ) : ℝ) * T -
            1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
                Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤ c + ε

/-- Angular mean: the planar root energy is the limit from below of `2 m T - M(T)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T -
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) + ε)

/-- Steps 2 and 3: `W(T) - M(T) ≤ R E_{n,k}` for every radius `T ≥ 0`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
        1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
          1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
            R * (2 * π * ((n - k : ℕ) : ℝ) *
              (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
                4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                  (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef ξ hξ R hR c hc hΛ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨T₁, hT₁⟩ := h1 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ c hc hΛ _ hε2
  obtain ⟨T₂, hT₂⟩ := h2 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ _ hε2
  have hA := hT₁ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_left _ _))
  have hB := hT₂ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_right _ _))
  have hC := h3 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ R hR (max (max T₁ T₂) 0)
    (le_max_right _ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  have key : ∀ a W M X e : ℝ, a - W ≤ c + e / 2 → W ≤ M + X → a - M + e / 2 ≤ c + X + e := by
    intro a W M X e h₁ h₂
    linarith
  refine hB.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  exact key _ _ _ _ _ hA hC

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
