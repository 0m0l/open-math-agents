import Mathlib

/-!
# MathOverflow 476983: Besov spaces containing piecewise linear functions

Source: https://mathoverflow.net/questions/476983
For a bounded nonempty regular domain in positive dimensional Euclidean
space, the question asks for the Besov parameters that admit the
restrictions of all continuous functions with finitely many affine pieces.
The pieces are encoded by selecting at each point one affine formula from
a finite family. For a continuous function the arrangement of the equality
hyperplanes of these formulas gives a finite polyhedral partition.
Domain membership is expressed using a measurable whole-space extension.
The whole-space norm uses the dyadic modulus of finite differences of
integer order strictly larger than the smoothness, together with the
inhomogeneous Lᵖ norm. Regular openness is expressed as equality with
the interior of the closure. The max norm on coordinates gives equivalent moduli
to the Euclidean norm. Infinity is allowed for both integrability indices.
MathOverflow has no posted answer, but the comments already settle the
inclusion part: ToGle noted that continuous piecewise linear functions lie
in every such Besov space with smoothness below 1 plus 1/p, since their
derivatives are piecewise constant and the indicator of a half space is a
Besov multiplier (citing Triebel), and the asker accepted this. Beyond that
comment, this statement also asserts sharpness (failure above 1 plus 1/p)
and the endpoint (smoothness exactly 1 plus 1/p, allowed only for q infinite).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_476983

open MeasureTheory Set
open scoped ENNReal

def AffineSelection {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (n : ℕ) (a : Fin n → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin n → ℝ),
    ∀ x, ∃ i, f x = a i x + b i

def difference {d : ℕ} (h : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ℕ → (Fin d → ℝ) → ℝ
  | 0 => f
  | m + 1 => fun x => difference h f m (x + h) - difference h f m x

noncomputable def dyadic (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

noncomputable def weightedModulus {d : ℕ} (p : ℝ≥0∞) (s : ℝ) (m : ℕ)
    (F : (Fin d → ℝ) → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dyadic k) ^ (-s)) *
    ⨆ h : Fin d → ℝ, ⨆ (_ : ‖h‖ ≤ dyadic k), eLpNorm (difference h F m) p volume

def BesovOn {d : ℕ} (p q : ℝ≥0∞) (s : ℝ) (Ω : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (F : (Fin d → ℝ) → ℝ) (m : ℕ), Measurable F ∧ EqOn F f Ω ∧ s < (m : ℝ) ∧
    eLpNorm F p volume < ⊤ ∧
    (if q = ⊤ then (⨆ k, weightedModulus p s m F k) < ⊤
      else (∑' k, (weightedModulus p s m F k) ^ q.toReal) < ⊤)

theorem main :
    ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)) (p q : ℝ≥0∞) (s : ℝ),
      0 < d → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsPreconnected Ω →
      interior (closure Ω) = Ω → 1 ≤ p → 1 ≤ q → 0 < s →
      ((∀ f, AffineSelection f → BesovOn p q s Ω f) ↔
        s < 1 + p.toReal⁻¹ ∨ (s = 1 + p.toReal⁻¹ ∧ q = ⊤)) := by
  sorry

end OMA.S_mo_476983
