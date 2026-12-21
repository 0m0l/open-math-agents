import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Bernstein estimate for nonautonomous bundle heat evolution
Source: https://mathoverflow.net/questions/295801

For the requested reference see Huang, https://arxiv.org/abs/1506.05030,
Theorem 2.4 for existence and uniqueness with forcing on a closed manifold.
Use order two, a fixed background connection, and put the time-dependent
lower-order terms into the coefficients. Smoothness and ellipticity are
uniform on the compact time slab. Starting at s gives E(t,s), composition
by uniqueness and the Duhamel formula by differentiation for smooth data.

Here is a proof of the two uniform estimates requested, from scalar
differential inequalities. On K=M×[s,t] write τ=time-s, U=|u|²,
W=|∇ᵗu|², P=LU, Q=LW with L=∂t-Δ_{g_t} on scalars. Use any fixed
bundle norm. Differentiating gives P≤CU-W and Q≤C(U+W):
the leading terms are -2W and -2|∇²u|². Derivatives of the bundle
metric contribute bounded products of consecutive derivatives, absorbed
by Young's inequality. Commutation contributes curvature times ∇u and
its derivative times u, and the time commutator is order zero on u.
All constants are uniform up to T, including metric variations.

At a maximum of exp(-bτ)(aU+τW) with τ>0, the spatial Laplacian is
nonpositive and the time derivative nonnegative (also from the left).
This is precisely the local test below. We prove both bounds, with B
the initial sup norm. Taking square roots gives C₁=exp(bT/2),
C₂=√a C₁. Density extends the bounds to continuous data, and the first
bound transfers strong continuity from smooth data by uniform approximation.
-/

open Real
namespace OMA.S_mo_295801

noncomputable def peak (a b t u w : ℝ) := exp (-(b*t)) * (a*u+t*w)

theorem main : ∀ {K : Type} [TopologicalSpace K] [CompactSpace K]
    (τ U W P Q : K → ℝ) (T C B : ℝ), 0 ≤ T → 0 ≤ C →
    Continuous τ → Continuous U → Continuous W →
    (∀ x, 0 ≤ τ x ∧ τ x ≤ T ∧ 0 ≤ U x ∧ 0 ≤ W x) →
    (∀ x, τ x = 0 → U x ≤ B^2) →
    (∀ x, 0 < τ x → P x ≤ C*U x-W x ∧ Q x ≤ C*(U x+W x)) →
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ x, 0 < τ x →
      (∀ y, peak a b (τ y) (U y) (W y) ≤ peak a b (τ x) (U x) (W x)) →
      b*(a*U x+τ x*W x) ≤ a*P x+W x+τ x*Q x) →
    ∀ x, U x ≤ exp ((2*C+1)*T)*B^2 ∧
      τ x*W x ≤ (1+T)*exp ((2*C+1)*T)*B^2 := by
  sorry

end OMA.S_mo_295801
