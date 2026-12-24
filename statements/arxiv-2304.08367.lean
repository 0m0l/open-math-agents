import Mathlib

/-!
# Ill-Posedness of 2D Stationary Navier-Stokes: Bilinear Perturbation Contraction and Duhamel Scaling

Source: https://arxiv.org/abs/2304.08367
(Mikihiro Fujii, "Ill-posedness of the two-dimensional stationary Navier--Stokes equations on the
whole plane": Lemma `lemm:ill-duhamel-est` parameter verification from Lemma `lemm:duhamel-est-2`,
and the Banach fixed-point perturbation argument and norm-inflation triangle inequality in
Theorem `thm:ill`.)

Conventions mapped to Mathlib:
- Extended Lebesgue/Besov exponent `∞` is represented via reciprocal exponent `0` (so `1 / r₀ = 0`,
  `1 / σ = 0`, etc.).
- The perturbation operator `Φ(w) = g + B a w + B w a + B w w` is formalized for any continuous
  bilinear map `B : E →L[ℝ] E →L[ℝ] E` on a real Banach space `E`, solved via Mathlib's
  `ContractingWith.fixedPoint` on `Metric.closedBall 0 R`.
- The norm-inflation inequalities in Theorem `thm:ill` are stated as explicit `Filter.Tendsto` /
  eventually-large-`N` bounds for any `δ > 0`, `c > 0`, `C > 0`.

Not stated:
- Littlewood-Paley dyadic decompositions, homogeneous Besov spaces, Chemin-Lerner spaces, the
  Stokes heat-kernel estimates (Lemma `lemm:max-reg`), the bilinear estimates `lemm:duhamel-est-2`,
  `lemm:duhamel-est-1`, `lemm:prod-2`, and the explicit frequency-localized forcing sequence
  `{F_{δ,N}}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2304_08367

def MainClaim : Prop :=
  (∀ (p N : ℝ), 1 ≤ p → p ≤ 2 → 3 ≤ N →
    max (0 : ℝ) (1 - 2 / p) = 0 ∧
    (let invQ : ℝ := 1; let invSig : ℝ := 1; let invZeta : ℝ := 1
     let invQ1 : ℝ := 1 / 2; let invQ2 : ℝ := 1 / 2
     let invR : ℝ := 2 / N; let invR1 : ℝ := 1 / N; let invR2 : ℝ := 1 / N
     1 + invQ = invSig + invZeta ∧
     invZeta ≤ invQ1 + invQ2 ∧
     max (0 : ℝ) (1 - 2 / p) < invR ∧
     invR = invR1 + invR2 ∧
     (invR - max (0 : ℝ) (1 - 2 / p)) ^ (-invSig) = N / 2 ∧
     (invR - max (0 : ℝ) (1 - 2 / p)) ^ (-invSig) ≤ N) ∧
    (let invQ : ℝ := 1 / 2; let invSig : ℝ := 1 / 2; let invZeta : ℝ := 1
     let invQ1 : ℝ := 1 / 2; let invQ2 : ℝ := 1 / 2
     let invR : ℝ := 2 / N; let invR0 : ℝ := 1 / N; let invR1 : ℝ := 1 / N; let invR2 : ℝ := 1 / N
     1 + invQ = invSig + invZeta ∧
     invZeta ≤ invQ1 + invQ2 ∧
     max (0 : ℝ) (1 - 2 / p) < invR ∧
     invR = invR1 + invR2 ∧
     invR0 ≤ invR1 + invR2 ∧
     (invR - max (0 : ℝ) (1 - 2 / p)) ^ (-invSig) = Real.sqrt (N / 2) ∧
     (invR - max (0 : ℝ) (1 - 2 / p)) ^ (-invSig) ≤ Real.sqrt N)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E →L[ℝ] E) (M R : ℝ) (a g : E),
    0 ≤ M → 0 < R →
    (∀ u v : E, ‖B u v‖ ≤ M * ‖u‖ * ‖v‖) →
    2 * M * (‖a‖ + R) ≤ 1 / 2 →
    ‖g‖ ≤ R / 2 →
    ∃! w : E, w ∈ Metric.closedBall (0 : E) R ∧ w = g + B a w + B w a + B w w) ∧
  (∀ (δ c C : ℝ), 0 < δ → 0 < c → 0 < C →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (u1 u2 w : ℝ),
        0 ≤ u1 → u1 ≤ C * δ / Real.sqrt N →
        c * δ ^ 2 ≤ u2 → u2 ≤ C * δ ^ 2 →
        0 ≤ w → w ≤ C * δ ^ 3 / Real.sqrt N →
        c * δ ^ 2 / 2 < u2 - u1 - w ∧
        u1 + u2 + w < 2 * C * δ ^ 2)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2304_08367
