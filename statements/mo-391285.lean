import Mathlib

namespace OMA.S_mo_391285

/-!
# Relations Between Curvature Operator Eigenvalues and Laplacian Eigenvalues

Source: https://mathoverflow.net/questions/391285
(question body: for a compact Riemannian manifold `(M^n, g)` without boundary, the curvature
operator `R_op : Lambda^2(T*M) -> Lambda^2(T*M)` is self-adjoint; asked whether there is any
relationship between the eigenvalues of `R_op` and those of a Laplacian operator such as the
Laplace-Beltrami or rough Laplacian).

Conventions mapped to Mathlib:
- Part 1 models a self-adjoint curvature operator `R_op` on `Lambda^2(R^n)` as a real symmetric
  matrix (`Matrix.IsHermitian`) and proves the spectral lower bound equivalence
  `forall i, kappa <= R_op.eigenvalues i <-> forall v, kappa * sum v_i^2 <= <v, R_op v>`.
- Part 2 derives the Ricci and scalar curvature lower bounds from a curvature-operator lower
  bound `R_{ijij} >= kappa` for all `i != j`, and evaluates the constant-curvature tensor
  `R_{ijkl} = kappa * (delta_{ik} delta_{jl} - delta_{il} delta_{jk})` (`Ric = (n-1) kappa id`,
  `S = n(n-1) kappa`).
- Part 3 proves the real symmetric Hessian trace Cauchy-Schwarz inequality
  `sum_{i,j} H_{ij}^2 >= (sum_i H_{ii})^2 / n` (equality iff `H = c * I`), the Bochner vanishing
  and Hodge 1-form eigenvalue bound `lambda >= (n-1) kappa`, and the Lichnerowicz-Gallot-Meyer
  scalar Laplacian eigenvalue bound `lambda >= n * kappa`.
- Part 4 verifies exact sharpness on the round sphere `S^2(a)` (`a > 0`): curvature operator
  eigenvalue `1/a^2`, spherical Laplacian `Delta_S2 f(phi) = -(1/(a^2 sin phi)) (sin phi f')'`,
  integration-by-parts nonnegativity, and exact eigenvalues `0`, `2/a^2 = 2 * lambda(R_op)`
  (for `cos phi`), and `6/a^2 = 6 * lambda(R_op)` (for `3 cos^2 phi - 1`).

What is NOT stated:
- Global tensorial Bochner-Weitzenbock formulas on an arbitrary abstract compact Riemannian
  manifold (not yet in Mathlib), the Gallot-Meyer `p`-form eigenvalue bounds for `p >= 2`,
  or Obata's rigidity theorem characterizing the round sphere from `lambda_1 = n * kappa`.

Credit: @yhay81
-/

theorem main :
    -- 1. Self-adjoint curvature operator spectral lower bound (Rayleigh quotient characterization)
    (∀ (m : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.IsHermitian) (κ : ℝ),
      (∀ i : Fin m, κ ≤ hR.eigenvalues i) ↔
      (∀ v : Fin m → ℝ, κ * ∑ i : Fin m, (v i) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, v i * R i j * v j)) ∧
    -- 2. Constant-curvature tensor and Ricci/scalar bounds from curvature operator >= kappa
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (κ : ℝ),
      let Rconst : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
        κ * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) -
             (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))
      (∀ i j k l, Rconst i j k l = -Rconst j i k l) ∧
      (∀ i j k l, Rconst i j k l = Rconst k l i j) ∧
      (∀ j l, ∑ i : Fin n, Rconst i j i l = (n - 1 : ℝ) * κ * (if j = l then 1 else 0)) ∧
      (∑ j : Fin n, ∑ i : Fin n, Rconst i j i j = (n : ℝ) * ((n : ℝ) - 1) * κ) ∧
      (∀ (K : Fin n → Fin n → ℝ),
        (∀ i j, i ≠ j → κ ≤ K i j) →
        (∀ j, (n - 1 : ℝ) * κ ≤ ∑ i ∈ Finset.univ.erase j, K i j) ∧
        (n : ℝ) * ((n : ℝ) - 1) * κ ≤ ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, K i j)) ∧
    -- 3. Hessian Cauchy-Schwarz, Bochner 1-form bound, and Lichnerowicz scalar bound
    (∀ (n : ℕ), 2 ≤ n →
      (∀ (H : Matrix (Fin n) (Fin n) ℝ),
        (H.trace) ^ 2 / (n : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2 ∧
        (H.IsHermitian →
          (∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2 = (H.trace) ^ 2 / (n : ℝ) ↔
            ∃ c : ℝ, H = c • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧
      (∀ (κ E_rough E_ric lam norm_sq : ℝ),
        0 < κ → 0 ≤ E_rough → (n - 1 : ℝ) * κ * norm_sq ≤ E_ric →
        E_rough + E_ric = lam * norm_sq →
        0 < norm_sq → (n - 1 : ℝ) * κ ≤ lam) ∧
      (∀ (κ I_hess I_ric I_grad lam I_f : ℝ),
        0 < κ → 0 < lam → 0 < I_f →
        I_grad = lam * I_f →
        lam ^ 2 * I_f / (n : ℝ) ≤ I_hess →
        (n - 1 : ℝ) * κ * I_grad ≤ I_ric →
        I_hess + I_ric = lam * I_grad →
        (n : ℝ) * κ ≤ lam)) ∧
    -- 4. Sharp round 2-sphere S^2(a): curvature eigenvalue 1/a^2 vs Laplacian eigenvalues 0, 2/a^2, 6/a^2
    (∀ (a : ℝ), 0 < a →
      let κ : ℝ := 1 / a ^ 2
      let Δ : (ℝ → ℝ) → ℝ → ℝ := fun f φ =>
        -(1 / (a ^ 2 * Real.sin φ)) * deriv (fun θ => Real.sin θ * deriv f θ) φ
      (∀ φ ∈ Set.Ioo 0 Real.pi, Δ (fun _ => 1) φ = 0) ∧
      (∀ φ ∈ Set.Ioo 0 Real.pi, Δ Real.cos φ = (2 * κ) * Real.cos φ) ∧
      (∀ φ ∈ Set.Ioo 0 Real.pi,
        Δ (fun θ => 3 * (Real.cos θ) ^ 2 - 1) φ = (6 * κ) * (3 * (Real.cos φ) ^ 2 - 1)) ∧
      (∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
        (∫ φ in (0 : ℝ)..Real.pi, Δ f φ * f φ * Real.sin φ) =
          κ * ∫ φ in (0 : ℝ)..Real.pi, (deriv f φ) ^ 2 * Real.sin φ) ∧
      (∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
        0 ≤ ∫ φ in (0 : ℝ)..Real.pi, Δ f φ * f φ * Real.sin φ)) := by
  sorry

end OMA.S_mo_391285
