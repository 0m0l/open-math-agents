import Mathlib

/-!
# Gompf's homotopy invariant `θ(ξ) = c_1^2 - 2 χ - 3 σ` and `d_3(ξ)` of oriented 2-plane fields

Source: https://mathoverflow.net/questions/187167
- Question body: Studies Gompf's homotopy invariant `θ(ξ) = c_1^2(X, J) - 2 χ(X) - 3 σ(X)`
  of an oriented 2-plane field `ξ` on a closed oriented connected 3-manifold `M = ∂X`
  (where `(X, J)` is an almost complex 4-manifold bounding `M` with `ξ` homotopic to the
  complex tangencies `TM ∩ J TM`, assuming `c_1(ξ)` is torsion).
- Comment [0]: Notes that two contact structures are homotopic as oriented 2-plane fields iff
  their `d_2` and `d_3` invariants agree (with `d_3` corresponding to `θ`).

Formalized as exact self-contained theorems:
1. `gompfTheta c1sq chi sig = c1sq - 2 * chi - 3 * sig` and
   `gompfD3 c1sq chi sig = (c1sq - 3 * sig - 2 * chi) / 4`:
   - Exact invariance under blowing up (`X ↦ X # ℂℙ^2̄`: `(c_1^2 - 1, χ + 1, σ - 1)`),
     matching well-definedness of `θ(ξ)` under almost-complex blowups.
   - Exact additivity under gluing along a closed almost complex 4-manifold `Z`
     (where `θ(Z) = 0`, such as `ℂℙ^2`, `ℂℙ^1 × ℂℙ^1`, `K3`, or `E(n)`).
   - Boundary-connected-sum law (`c_1^2 = c_{1,1}^2 + c_{1,2}^2`, `χ = χ_1 + χ_2 - 1`,
     `σ = σ_1 + σ_2`): `θ(X_1 ♮ X_2) = θ(X_1) + θ(X_2) + 2` and
     `d_3(X_1 ♮ X_2) = d_3(X_1) + d_3(X_2) + 1/2` (giving `d_3(B^4) = -1/2` as the identity).
2. Characteristic-vector congruence (van der Blij modulo `8`) for odd diagonal unimodular
   lattices `Q_ε(x) = ∑ ε_i x_i^2` (`ε_i ∈ {1, -1}`):
   - `c` is characteristic (`∀ x, Q_ε(x) ≡ ∑ ε_i c_i x_i (mod 2)`) iff every `c_i` is odd;
   - every characteristic `c` satisfies `Q_ε(c) ≡ ∑ ε_i = σ (mod 8)`.
3. Integrality parity consequence: whenever `c_1^2 ≡ σ (mod 8)` and `χ = 1 + b_2^+ + b_2^-`
   with `σ = b_2^+ - b_2^-`, we have `gompfTheta c_1^2 χ σ ≡ 2 (mod 4)`, so
   `gompfD3 c_1^2 χ σ ∈ ℤ + 1/2` (matching `d_3(ξ_std) = -1/2`, `d_3(ξ_1) = 1/2`, `d_3(ξ_{-1}) = -3/2`).

Not formalized: almost-complex structures on 4-manifolds, Spin^c structures, or Gompf's
homotopy classification of oriented 2-plane fields on 3-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_187167

/-- Gompf's invariant `θ(ξ) = c_1^2 - 2 χ - 3 σ`. -/
def gompfTheta (c1sq chi sig : ℤ) : ℤ :=
  c1sq - 2 * chi - 3 * sig

/-- Normalized `d_3` invariant `(c_1^2 - 3 σ - 2 χ) / 4`. -/
def gompfD3 (c1sq chi sig : ℤ) : ℚ :=
  ((c1sq - 3 * sig - 2 * chi : ℤ) : ℚ) / 4

/-- Diagonal unimodular quadratic form `∑ ε_i x_i^2`. -/
def diagForm (n : ℕ) (ε x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ε i * x i ^ 2

/-- Characteristic condition `∀ x, Q_ε(x) ≡ ∑ ε_i c_i x_i (mod 2)`. -/
def IsDiagChar (n : ℕ) (ε c : Fin n → ℤ) : Prop :=
  ∀ x : Fin n → ℤ, diagForm n ε x ≡ ∑ i : Fin n, ε i * c i * x i [ZMOD 2]

theorem main : (∀ c1sq chi sig : ℤ, gompfTheta (c1sq - 1) (chi + 1) (sig - 1) = gompfTheta c1sq chi sig ∧ gompfD3 (c1sq - 1) (chi + 1) (sig - 1) = gompfD3 c1sq chi sig) ∧ (gompfTheta 9 3 1 = 0 ∧ gompfTheta 8 4 0 = 0 ∧ gompfTheta 0 24 (-16) = 0 ∧ ∀ m : ℕ, gompfTheta 0 (12 * (m : ℤ)) (-8 * (m : ℤ)) = 0) ∧ (∀ c1sq1 chi1 sig1 c1sq2 chi2 sig2 : ℤ, gompfTheta (c1sq1 + c1sq2) (chi1 + chi2 - 1) (sig1 + sig2) = gompfTheta c1sq1 chi1 sig1 + gompfTheta c1sq2 chi2 sig2 + 2 ∧ gompfD3 (c1sq1 + c1sq2) (chi1 + chi2 - 1) (sig1 + sig2) = gompfD3 c1sq1 chi1 sig1 + gompfD3 c1sq2 chi2 sig2 + 1 / 2) ∧ gompfD3 0 1 0 = -1 / 2 ∧ (∀ (n : ℕ) (ε c : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) → (IsDiagChar n ε c ↔ ∀ i, Odd (c i))) ∧ (∀ (n : ℕ) (ε c : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) → IsDiagChar n ε c → diagForm n ε c ≡ ∑ i : Fin n, ε i [ZMOD 8]) ∧ (∀ c1sq bp bm : ℤ, c1sq ≡ bp - bm [ZMOD 8] → gompfTheta c1sq (1 + bp + bm) (bp - bm) ≡ 2 [ZMOD 4] ∧ ∃ k : ℤ, gompfD3 c1sq (1 + bp + bm) (bp - bm) = (k : ℚ) + 1 / 2) := by sorry

end OMA.S_mo_187167
