import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Source: https://mathoverflow.net/questions/234312
Credit: @Kay0k1

A quantitative obstruction on the hyperbolic side of simultaneous
minimality. A two-sided minimal page in a minimal foliation has positive
Jacobi lapse and hence stable second variation. For a complete finite
area page with finite total curvature take compactly supported cutoffs
approaching one with vanishing Dirichlet energy. In the notation below
E, M, W are the polarized Dirichlet, L2 and squared-second-fundamental-form
weighted L2 integrals on compactly supported tests. In curvature minus
one the second variation is E + 2M - W. A is area, B integrated squared
second fundamental form and k the negative Euler characteristic.

Given stability, the cutoff limits and integrated Gauss-Bonnet, we
derive a quantitative constraint for every test f on the mixed defect
L(f) = integral of (2 - squared second fundamental form) times f.
Area must lie between pi*k and 2*pi*k; equality at the lower endpoint
forces the defect distribution to vanish. Any violation rules out
simultaneous minimality. The geometric inputs, realization of a given
knot and existence in the remaining range are not asserted.
-/

namespace OMA.S_mo_234312

open Filter Topology

noncomputable def second {V : Type} (E M W : V → V → ℝ) (f g : V) : ℝ :=
  E f g + 2 * M f g - W f g

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E M W : V → V → ℝ)
      (A B k : ℝ) (η : ℕ → V) (L : V → ℝ),
      0 ≤ B → 2*A + B = 4*Real.pi*k →
      (∀ f, 0 ≤ second E M W f f) →
      (∀ f g (s t : ℝ), second E M W (s • f + t • g) (s • f + t • g) =
        s^2 * second E M W f f + 2*s*t * second E M W f g + t^2 * second E M W g g) →
      Tendsto (fun n => E (η n) (η n)) atTop (𝓝 0) →
      Tendsto (fun n => M (η n) (η n)) atTop (𝓝 A) →
      Tendsto (fun n => W (η n) (η n)) atTop (𝓝 B) →
      (∀ f, Tendsto (fun n => second E M W (η n) f) atTop (𝓝 (L f))) →
      Real.pi*k ≤ A ∧ A ≤ 2*Real.pi*k ∧
      (∀ f, (L f)^2 ≤ 4*(A - Real.pi*k)*second E M W f f) ∧
      ((∃ f, L f ≠ 0) → Real.pi*k < A) := by
  sorry

end OMA.S_mo_234312
