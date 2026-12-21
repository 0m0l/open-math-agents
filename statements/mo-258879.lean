import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-!
# Explicit dependence on a finite boundary atlas for higher order extension
Source: https://mathoverflow.net/questions/258879

Instead of an implicit domain constant here is a bound one can use.
Take s=m+σ, m≥1, 0≤σ<1, 1≤p<∞, and a finite smooth graph atlas.
Use the sum of Lᵖ norms of derivatives through m and, if σ>0, the
Slobodeckii seminorms of the order m derivatives. Write H,W for half
and full space, X,Y for the given domain and full space.

Reflect below the plane by ∑ c_j u(x',-j x_N), j=1,…,m+1. We construct
the c_j and verify ALL matching moments. For a derivative with l normal
indices the resulting jet is the sum with weights c_j of (-j)^l times
that derivative folded by the map identity above, -j x_N below.
Matching through m-1 eliminates distributional boundary terms. Matching
also at m allows folding the fractional differences across the plane.
Each such jet map R_j has bound
 D_j=4^(1/p) j^(m+N/p+σ).
Indeed the fold has Lipschitz constant j, at most two inverse branches
with Jacobian ≤1, thus the double integral gains at most 4 j^(N+σp).
For integer order omit the double integrals. J is the isometric
inclusion into the product Z of derivative and difference-quotient
slots. No single folded jet is assumed to be the jet of a W function.

Write A_i for localization, flattening and zero padding into H, C_i
for inverse chart and a second cutoff, U for the interior extension,
L for restriction. Below the chart costs are a_i,b_i and d for U.
Here is one way of bounding them from the atlas. Use global graph
shears (unit determinant) with both Lipschitz constants ≤L₀, and
cutoffs supported a distance δ inside the chart edges. Expand each
derivative by the chain rule. Sum the following costs over all terms
h times a pulled-back derivative, using h's sup M and Lipschitz bound P.
The Lᵖ cost is M. For each fractional slot add
 M L₀^(N/p+σ) + P H + 2 M T(min(δ,1)),
 H=(|S^(N-1)|/(p(1-σ)))^(1/p), T(r)=(|S^(N-1)| r^(-pσ)/(pσ))^(1/p).
For a lower-order input derivative replace the first summand by
 H M L₀ + 2 M T(min(δ,1)) using the line segment in flat coordinates
for displacements below min(δ,1). These costs follow by splitting
the product difference, changing variables for the top derivative,
and integrating |h|^p against the fractional kernel at small shifts
and the kernel alone on the tail. For the interior patch use the
identity chart. Thus no uniformity under arbitrary changes of the
boundary is presumed. We prove the reflection cost and global
right-inverse bound from the jet representation and local map costs.
-/

open Polynomial
namespace OMA.S_mo_258879

noncomputable def node {m : ℕ} (i : Fin (m+1)) : ℝ := -((i.val:ℝ)+1)
noncomputable def coeff {m : ℕ} (i : Fin (m+1)) : ℝ :=
  eval 1 (Lagrange.basis Finset.univ node i)

theorem main : ∀ m : ℕ,
    (∀ l ≤ m, ∑ i : Fin (m+1), coeff i * node i ^ l = 1) ∧
    ∀ {X Y H W Z : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (J : W →ₗᵢ[ℝ] Z) (P : H →ₗ[ℝ] W)
      (R : Fin (m+1) → H →ₗ[ℝ] Z) (D : Fin (m+1) → ℝ),
      (∀ u, J (P u) = ∑ i, coeff i • R i u) →
      (∀ i, 0 ≤ D i) → (∀ i u, ‖R i u‖ ≤ D i*‖u‖) →
      ∀ {ι : Type} [Fintype ι] (A : ι → X →L[ℝ] H) (C : ι → W →L[ℝ] Y)
        (U : X →L[ℝ] Y) (L : Y →L[ℝ] X),
        (∀ x, L (U x) + ∑ i, L (C i (P (A i x))) = x) →
        let K := ∑ i, |coeff i| * D i
        (∀ u, ‖P u‖ ≤ K*‖u‖) ∧
        ∃ E : X →L[ℝ] Y, (∀ x, L (E x) = x) ∧
          ‖E‖ ≤ ‖U‖ + ∑ i, ‖C i‖ * K * ‖A i‖ := by
  sorry

end OMA.S_mo_258879
