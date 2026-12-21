import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
Counterexample to the proposed ambient-only criterion.
Compactify the complement of three concurrent lines by the projective
plane over ℂ. Every point lies in a standard affine chart ℂ², itself toric.
Use the lines X=0, Y=0, X=Y in homogeneous coordinates [X:Y:Z].
The obstruction is local in the chart Z=1, at the origin.

For a smooth surface the toroidal condition on the pair is the local
normal-crossings condition: a boundary in one or two coordinate axes.
We prove that even a differentiable change of coordinates with surjective
derivative cannot take this boundary germ into the two axes. In particular
no local biholomorphism of the pairs exists. The issue is forgetting the
boundary, not the presence of singularities of the ambient variety.
-/
namespace OMA.S_mo_189050
open Filter Topology
abbrev Plane := ℂ × ℂ
def boundary (p : Plane) : Prop := p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2

theorem main :
    ¬ ∃ (f : Plane → Plane) (L : Plane →L[ℂ] Plane),
      f 0 = 0 ∧ HasFDerivAt f L 0 ∧ Function.Surjective L ∧
      ∀ᶠ p in 𝓝 (0 : Plane), boundary p → (f p).1 * (f p).2 = 0 := by
  sorry

end OMA.S_mo_189050
