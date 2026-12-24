import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The half-order junction singularity for mixed boundary conditions
Source: https://mathoverflow.net/questions/221930
For regularity and expansions see Akhmetgaliyev & Bruno,
https://arxiv.org/abs/1508.03438.

Even on a straight boundary the Dirichlet-Neumann transition can
prevent H² regularity. On the upper half disk take u=A(r)B(θ).
We check the boundary conditions, polar Laplace equation and exact
energy densities. The area weight r times |grad u|² is constant.
But r |u_rr|² equals r^(-2) B(θ)²/16, with positive angular integral
and radial integral diverging as the inner radius goes to zero.
Since u_rr contracts the Cartesian Hessian against two unit vectors,
this rules out H². The inner semicircle flux against any bounded
test function is O(√r), so there is no point source at the junction.
A smooth radial cutoff equal to one near zero localizes the example
with smooth forcing and zero data away from the junction.
-/

open Real
namespace OMA.S_mo_221930

noncomputable def A (r : ℝ) := √r
noncomputable def B (t : ℝ) := sin (t/2)
noncomputable def Ar (r : ℝ) := 1/(2*√r)
noncomputable def Arr (r : ℝ) := -1/(4*r*√r)
noncomputable def Bt (t : ℝ) := cos (t/2)/2

theorem main : B 0 = 0 ∧ Bt π = 0 ∧
    (∀ t, HasDerivAt B (Bt t) t ∧ HasDerivAt Bt (-B t/4) t) ∧
    (∀ r > 0, HasDerivAt A (Ar r) r ∧ HasDerivAt Ar (Arr r) r ∧
      ∀ t, (r^2*Arr r + r*Ar r)*B t + A r*(-B t/4) = 0 ∧
        r*((Ar r*B t)^2 + (A r*Bt t/r)^2) = 1/4 ∧
        r*(Arr r*B t)^2 = (r^(-2:ℤ))*B t^2/16) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ r : ℝ in ε..1, r^(-2:ℤ)) = ε⁻¹-1) := by
  sorry

end OMA.S_mo_221930
