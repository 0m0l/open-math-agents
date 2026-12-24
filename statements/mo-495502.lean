import Mathlib

/-!
# Green Kernel of a Dirac Operator via the Heat Kernel of `D²`

Source: https://mathoverflow.net/q/495502 (question body).

The question notes that for an invertible Dirac operator `D` (`ker D = 0`), the Green kernel
of `D²` can be obtained from `(D²)⁻¹ = ∫₀^∞ e^{-t D²} dt` via the heat kernel, and asks how
to obtain the Green kernel (and its near-diagonal asymptotics) of `D` itself.

This statement formalizes the exact operator, integral, and differential identities reducing
`D⁻¹` to `D` applied to the heat kernel of `D²`:
1. Spectral/matrix heat-integral representation: for every real symmetric matrix `D` with
   `IsUnit D.det` (i.e. `ker D = 0`), or more generally any family of nonzero real eigenvalues
   `λ_k ≠ 0`,
   `∫₀^∞ e^{-t λ²} dt = λ⁻²` and `∫₀^∞ λ e^{-t λ²} dt = λ⁻¹`;
   hence for a diagonal matrix `D = Matrix.diagonal λ` with all `λ k ≠ 0`,
   `D⁻¹` equals `∫₀^∞ D e^{-t D²} dt` (componentwise), and `D (D²)⁻¹ = D⁻¹`.
   More generally, for every invertible `D : Matrix (Fin n) (Fin n) ℝ` satisfying
   `Dᵀ = D` (using `Matrix.IsHermitian.spectral_theorem`), writing
   `H_t := U * diagonal (fun k => e^{-t λ_k²}) * Uᵀ`,
   we have `∫₀^∞ H_t i j dt = (D²)⁻¹ i j` and `∫₀^∞ (D * H_t) i j dt = D⁻¹ i j`,
   with `D * (∫₀^∞ D * H_t dt) = 1`.
2. Exact 1D massive Dirac heat-to-Green integrals: for all `m > 0` and `x ≠ 0`,
   - `∫₀^∞ (4 π t)^{-1/2} exp(-x² / (4 t) - m² t) dt = exp(-m |x|) / (2 m)`
     (the Green kernel `K₀(x)` of `-∂_x² + m²`);
   - `∫₀^∞ (-x / (2 t)) (4 π t)^{-1/2} exp(-x² / (4 t) - m² t) dt = -(1/2) sign(x) exp(-m |x|)`
     (the spatial derivative `∂_x K₀(x)`, i.e. the off-diagonal part of `D_m K₀(x)`).
3. Exact 1D massive Dirac Green matrix `K(x) = D_m (K₀(x) I₂)`: for `m > 0` and
   `D_m u = [[m u₀₀ - ∂_x u₁₀, m u₀₁ - ∂_x u₁₁], [∂_x u₀₀ - m u₁₀, ∂_x u₀₁ - m u₁₁]]`,
   `K(x) = (1/2) exp(-m |x|) [[1, sign(x)], [-sign(x), -1]]` satisfies
   `D_m K(x) = 0` for all `x ≠ 0`, has the universal mass-independent jump discontinuity
   `lim_{x→0⁺} K(x) - lim_{x→0⁻} K(x) = [[0, 1], [-1, 0]]`, and satisfies
   `K(x) = (1/2) [[1, sign(x)], [-sign(x), -1]] + O(|x|)` as `x → 0`
   (specifically `‖K(x) - (1/2) [[1, sign(x)], [-sign(x), -1]]‖_∞ ≤ (m / 2) |x|`).
4. Higher-dimensional near-diagonal singularity scaling: for `d ≥ 3` and `x ≠ 0` in `ℝ^d`,
   the Euclidean Green kernel `G(x) = ‖x‖^{2 - d}` of `-Δ` is harmonic for `x ≠ 0`, and its
   first derivative `∂_i G(x) = (2 - d) x_i ‖x‖^{-d}` (which enters the Dirac Green kernel
   `D G`) is homogeneous of degree `1 - d` with exact Euclidean norm
   `√(∑ i, (∂_i G(x))²) = (d - 2) ‖x‖^{1 - d}`.

Full microlocal pseudodifferential symbol expansions on curved Clifford bundles over
Riemannian manifolds are not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_495502

noncomputable def heatKernel1D (m x t : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * t) - m ^ 2 * t)

noncomputable def diracGreen1D (m x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s : ℝ := if 0 < x then 1 else -1
  (Real.exp (-m * |x|) / 2) • ![![1, s], ![-s, -1]]

noncomputable def diracOp1D (m : ℝ) (U : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![m * U x 0 0 - deriv (fun y => U y 1 0) x, m * U x 0 1 - deriv (fun y => U y 1 1) x;
     deriv (fun y => U y 0 0) x - m * U x 1 0, deriv (fun y => U y 0 1) x - m * U x 1 1]

noncomputable def radialNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

theorem main :
    (∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ),
      D.transpose = D → IsUnit D.det →
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
        D = U * Matrix.diagonal lam * U.transpose ∧
        (∀ k, lam k ≠ 0) ∧
        let H (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
          U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose
        H 0 = 1 ∧
        (∀ (t : ℝ) (i j : Fin n),
          deriv (fun s => H s i j) t = -(D * D * H t) i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), H t i j) = (D * D)⁻¹ i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), (D * H t) i j) = D⁻¹ i j) ∧
        D * (D * D)⁻¹ = D⁻¹) ∧
    (∀ (lam : ℝ), lam ≠ 0 →
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * lam ^ 2)) = (lam ^ 2)⁻¹ ∧
      (∫ t in Set.Ioi (0 : ℝ), lam * Real.exp (-t * lam ^ 2)) = lam⁻¹) ∧
    (∀ (m x : ℝ), 0 < m → x ≠ 0 →
      (∫ t in Set.Ioi (0 : ℝ), heatKernel1D m x t) = Real.exp (-m * |x|) / (2 * m) ∧
      (∫ t in Set.Ioi (0 : ℝ), (-x / (2 * t)) * heatKernel1D m x t) =
        -(if 0 < x then (1 : ℝ) else -1) * (Real.exp (-m * |x|) / 2)) ∧
    (∀ (m x : ℝ), 0 < m → x ≠ 0 →
      diracOp1D m (diracGreen1D m) x = 0 ∧
      (∀ i j : Fin 2,
        |diracGreen1D m x i j -
          (1 / 2 : ℝ) * ![![1, if 0 < x then 1 else -1],
                          ![-(if 0 < x then 1 else -1), -1]] i j| ≤
        (m / 2) * |x|)) ∧
    (∀ (m : ℝ), 0 < m →
      Filter.Tendsto (diracGreen1D m) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / 2 : ℝ) • ![![1, 1], ![-1, -1]])) ∧
      Filter.Tendsto (diracGreen1D m) (nhdsWithin 0 (Set.Iio 0))
        (nhds ((1 / 2 : ℝ) • ![![1, -1], ![1, -1]])) ∧
      ((1 / 2 : ℝ) • ![![(1 : ℝ), 1], ![-1, -1]] -
       (1 / 2 : ℝ) • ![![(1 : ℝ), -1], ![1, -1]] = ![![0, 1], ![-1, 0]])) ∧
    (∀ (d : ℕ) (x : Fin d → ℝ), 3 ≤ d → x ≠ 0 →
      let G : (Fin d → ℝ) → ℝ := fun y => (radialNorm y) ^ ((2 : ℝ) - (d : ℝ))
      let pG (i : Fin d) (y : Fin d → ℝ) : ℝ :=
        deriv (fun s : ℝ => G (Function.update y i s)) (y i)
      (∀ i : Fin d, pG i x = ((2 : ℝ) - (d : ℝ)) * x i * (radialNorm x) ^ (-(d : ℝ))) ∧
      (∑ i : Fin d, deriv (fun s : ℝ => pG i (Function.update x i s)) (x i)) = 0 ∧
      Real.sqrt (∑ i : Fin d, (pG i x) ^ 2) =
        ((d : ℝ) - 2) * (radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) := by
  sorry

end OMA.S_mo_495502
