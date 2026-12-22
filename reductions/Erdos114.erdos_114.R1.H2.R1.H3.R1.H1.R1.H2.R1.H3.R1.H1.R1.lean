import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.

Step 1 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)}`, `m = n - k`, and for a line `ℓ(θ, h) = e^{iθ}(ℝ + i h)` let
`N_k(θ, h)` count the real zeros `x` of `Im(e^{ikθ} P(e^{iθ}(x + i h)))` and `N_T(θ, h)` count
those zeros with `x^2 + h^2 ≤ T^2`, that is with `‖e^{iθ}(x + i h)‖ ≤ T`.

- `H1` (Crofton on the disk, area formula): `(1/2) ∫∫ N_T = W(T)`, the length of the zero
  set of `Im(e^{ikθ} P)` in the closed disk `|z| ≤ T`, written through `|V| P_k(k arg V - arg P)`.
- `H2` (tail count): `2 m T ≤ (1/2) ∫∫ (m - N_k) + (1/2) ∫∫ N_T + ε` for all large `T`.

The main theorem chains them with the bound `Λ_k ≤ c`: `2 m T ≤ c + W(T) + ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma key {a c W e : ℝ} {L X : ℝ≥0∞} (hc : 0 ≤ c) (hW : 0 ≤ W) (he : 0 < e)
    (hL : L ≤ ENNReal.ofReal c) (hX : X = ENNReal.ofReal W)
    (h : ENNReal.ofReal a ≤ L + X + ENNReal.ofReal e) : a - W ≤ c + e := by
  subst hX
  have h' : ENNReal.ofReal a ≤ ENNReal.ofReal (c + W + e) := by
    rw [ENNReal.ofReal_add (by linarith) he.le, ENNReal.ofReal_add hc hW]
    exact h.trans (by gcongr)
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h'
  linarith

/-- Crofton on the disk: the sampled slice count inside `|z| ≤ T` integrates to `W(T)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ T : ℝ, 0 ≤ T →
        ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
              (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) =
          ENNReal.ofReal (1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)))

/-- Tail count: `2 m T` is at most the slice deficit plus the disk count, up to `ε`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T) ≤
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (((n - k : ℕ) : ℝ) -
              (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
          ENNReal.ofReal ε

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 n k hk hkn G hmon hdeg hcoef ξ hξ c hc hΛ ε hε
  obtain ⟨T₀, hT₀⟩ := h2 n k hk hkn G hmon hdeg hcoef ξ hξ ε hε
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hB := hT₀ T (le_trans (le_max_left _ _) hT)
  have hW := h1 n k hk hkn G hmon hdeg hcoef ξ hξ T (le_trans (le_max_right _ _) hT)
  refine key hc ?_ hε hΛ hW hB
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_closedBall fun z _ => ?_)
  positivity

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
