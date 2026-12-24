import Mathlib.Dynamics.OmegaLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact

/-!
Question 1 in the many-leaf minimal case specified in the question.

Use the oriented tangent lift X of the lamination, with its real geodesic
flow F, projected to the surface M by p. Minimality says every *full*
projected leaf is dense in the lamination. We do not assume minimality
upstairs, a dense discrete orbit, recurrence, or compactness of X.

Use cusp coordinates for a finite-area surface. Truncate to a compact
core and rescale each horoball to y > 1 with period 0 < w ≤ 1. H is
height there and 1 off the cusps. The lift over H ≤ 2 is compact (closed
in the unit tangent bundle of the enlarged compact core). C gives the
projection of each horoball. The two kinds of lifted geodesics in a
horoball are vertical lines in unit-speed time and Euclidean semicircles
centered on the real axis. For the latter we use the horizontal offset
from the center as parameter, writing τ for the corresponding time.
Only the parts at height > 1 are needed.

We prove that the lamination avoids H > 2 and that both tails of every
leaf are dense. This does not apply to an isolated proper cusp-to-cusp
geodesic considered as a lamination by itself.
-/

namespace OMA.S_mo_172965
open Set

def Geodesic {M I : Type} (C : I → ℝ → ℝ → M) (H : M → ℝ) (g : ℝ → M) : Prop :=
  ∀ t : ℝ, 2 < H (g t) →
    (∃ i a, (∀ d : ℝ, 0 ≤ d → g (t + d) = C i a (H (g t) * Real.exp d)) ∨
            (∀ d : ℝ, 0 ≤ d → g (t - d) = C i a (H (g t) * Real.exp d))) ∨
    (∃ (i : I) (c R : ℝ) (τ : ℝ → ℝ), H (g t) ≤ R ∧ Function.Injective τ ∧
      ∀ u : ℝ, 1 + u^2 < R^2 → g (τ u) = C i (c + u) (Real.sqrt (R^2 - u^2)))

theorem main :
    ∀ (M X I : Type) [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
      (F : Flow ℝ X) (p : X → M) (H : M → ℝ) (C : I → ℝ → ℝ → M) (w : I → ℝ),
    Continuous p → Continuous H → IsCompact {x | H (p x) ≤ 2} →
    (∀ i, 0 < w i ∧ w i ≤ 1) →
    (∀ i a y, 1 < y → C i (a + w i) y = C i a y ∧ H (C i a y) = y) →
    (∀ x, Function.Injective (fun t => p (F t x))) →
    (∀ x, Geodesic C H (fun t => p (F t x))) →
    (∀ x y, p y ∈ closure (range (fun t => p (F t x)))) →
    (∀ x, ∃ y, p x ∉ range (fun t => p (F t y))) →
    (∀ x, H (p x) ≤ 2) ∧
    ∀ (x y : X) (b : ℝ),
      p y ∈ closure ((fun t => p (F t x)) '' Ici b) ∧
      p y ∈ closure ((fun t => p (F t x)) '' Iic b) := by
  sorry

end OMA.S_mo_172965
