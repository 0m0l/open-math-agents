import Mathlib

/-!
# Graphical Lagrangian Mean Curvature Flow: Ellipticity, Metric Lipschitz Bound, and Grim Reaper

Source: https://mathoverflow.net/q/487996 (question body and comments).

The question concerns interior parabolic `C²` regularity for graphical Lagrangian mean
curvature flow `(x, v(x, t))` on `B₁(0) × [0, 1]`, governed by
`∂_t v = g^{ij} ∂_{ij} v` with induced metric `g_{ij} = δ_{ij} + ∂_i v · ∂_j v`
(the question writes `∂_i v · ∂_i v` as a minor index typo for `∂_i v · ∂_j v`),
asking how the coefficients `g^{ij}` obtain uniform ellipticity and continuity bounds
(such as the modulus of continuity needed for Krylov/Lieberman `W^{2,p}` estimates)
from a universal `C¹` bound `‖v(·, t)‖_{C¹} ≤ 1`.

This statement formalizes the exact matrix-analytic, regularity, and PDE facts:
1. Induced metric ellipticity (all dimensions `m, r`): for any Jacobian matrix
   `J : Matrix (Fin r) (Fin m) ℝ`, the induced metric `g(J) := 1 + Jᵀ J` is symmetric,
   satisfies `‖ξ‖² ≤ ξᵀ g(J) ξ ≤ (1 + ‖J‖_F²) ‖ξ‖²`, is invertible (`0 < g(J).det`),
   and its inverse `g(J)⁻¹` is symmetric and satisfies the uniform ellipticity bounds
   `(1 + ‖J‖_F²)⁻¹ ‖ξ‖² ≤ ξᵀ g(J)⁻¹ ξ ≤ ‖ξ‖²`.
   (In particular, for `m = r = 2` and `‖J‖_F ≤ 1`, `(1/2) ‖ξ‖² ≤ ξᵀ g(J)⁻¹ ξ ≤ ‖ξ‖²`,
   and `1 ≤ g(J).det ≤ 4` when each column has Euclidean norm `≤ 1`.)
2. Universal Lipschitz bound for `g(J)⁻¹` (quantifying the modulus of continuity of
   `g^{ij}(Dv)` whenever `Dv` is uniformly continuous or `C^{0,α}`):
   for all `J₁, J₂ : Matrix (Fin r) (Fin m) ℝ`,
   `‖g(J₁)⁻¹ - g(J₂)⁻¹‖_F ≤ (‖J₁‖_F + ‖J₂‖_F) ‖J₁ - J₂‖_F`.
3. Exact 2D Lagrangian grim reaper solution: on `(-π/2, π/2)² × ℝ`, the smooth map
   `v(x, t) = (-log(cos x₀) + t, -log(cos x₁) + t)` satisfies the full graphical mean
   curvature flow system `∂_t v_k = ∑_{i,j} g(Dv)^{ij} ∂_{ij} v_k` for `k = 0, 1`,
   where `g(Dv) = diag(sec² x₀, sec² x₁)` and `g(Dv)⁻¹ = diag(cos² x₀, cos² x₁)`.
4. Linear parabolic scalar maximum principle inequality: if `A : Matrix (Fin m) (Fin m) ℝ`
   is symmetric positive semidefinite and `H` is symmetric negative semidefinite, then
   `∑_{i,j} A_{ij} H_{ij} ≤ 0`; consequently, if `w : (Fin m → ℝ) → ℝ` is `C²` and has a
   local maximum at `x₀`, then `∑_{i,j} A_{ij} ∂_i ∂_j w(x₀) ≤ 0`.

Full interior parabolic `W^{2,p}` (Calderón-Zygmund) and Schauder bootstrap estimates
for graphical Lagrangian mean curvature flow are not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_487996

def inducedMetric {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + J.transpose * J

def frobSq {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin m, (A i j) ^ 2

noncomputable def frobNorm {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

def vecSq {m : ℕ} (ξ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (ξ i) ^ 2

def quadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ξ i * A i j * ξ j

noncomputable def pderiv {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

noncomputable def grimReaper2D (x : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun k => -Real.log (Real.cos (x k)) + t

theorem main :
    (∀ (r m : ℕ) (J : Matrix (Fin r) (Fin m) ℝ),
      (inducedMetric J).transpose = inducedMetric J ∧
      0 < (inducedMetric J).det ∧
      (inducedMetric J)⁻¹.transpose = (inducedMetric J)⁻¹ ∧
      (∀ ξ : Fin m → ℝ,
        vecSq ξ ≤ quadForm (inducedMetric J) ξ ∧
        quadForm (inducedMetric J) ξ ≤ (1 + frobSq J) * vecSq ξ) ∧
      (∀ ξ : Fin m → ℝ,
        vecSq ξ / (1 + frobSq J) ≤ quadForm (inducedMetric J)⁻¹ ξ ∧
        quadForm (inducedMetric J)⁻¹ ξ ≤ vecSq ξ)) ∧
    (∀ (J : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j : Fin 2, ∑ i : Fin 2, (J i j) ^ 2 ≤ 1) →
      1 ≤ (inducedMetric J).det ∧ (inducedMetric J).det ≤ 4) ∧
    (∀ (r m : ℕ) (J₁ J₂ : Matrix (Fin r) (Fin m) ℝ),
      frobNorm ((inducedMetric J₁)⁻¹ - (inducedMetric J₂)⁻¹) ≤
        (frobNorm J₁ + frobNorm J₂) * frobNorm (J₁ - J₂)) ∧
    (∀ (x : Fin 2 → ℝ) (t : ℝ),
      |x 0| < Real.pi / 2 → |x 1| < Real.pi / 2 →
      let J : Matrix (Fin 2) (Fin 2) ℝ := fun k i => pderiv i (fun y => grimReaper2D y t k) x
      inducedMetric J = Matrix.diagonal (fun k => (Real.cos (x k) ^ 2)⁻¹) ∧
      (inducedMetric J)⁻¹ = Matrix.diagonal (fun k => Real.cos (x k) ^ 2) ∧
      (∀ k : Fin 2,
        deriv (fun s => grimReaper2D x s k) t =
          ∑ i : Fin 2, ∑ j : Fin 2,
            (inducedMetric J)⁻¹ i j *
              pderiv i (fun y => pderiv j (fun z => grimReaper2D z t k) y) x)) ∧
    (∀ (m : ℕ) (A H : Matrix (Fin m) (Fin m) ℝ),
      A.transpose = A → (∀ ξ : Fin m → ℝ, 0 ≤ quadForm A ξ) →
      H.transpose = H → (∀ ξ : Fin m → ℝ, quadForm H ξ ≤ 0) →
      ∑ i : Fin m, ∑ j : Fin m, A i j * H i j ≤ 0) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (w : (Fin m → ℝ) → ℝ) (x₀ : Fin m → ℝ),
      A.transpose = A → (∀ ξ : Fin m → ℝ, 0 ≤ quadForm A ξ) →
      ContDiff ℝ 2 w → IsLocalMax w x₀ →
      ∑ i : Fin m, ∑ j : Fin m, A i j * pderiv i (pderiv j w) x₀ ≤ 0) := by
  sorry

end OMA.S_mo_487996
