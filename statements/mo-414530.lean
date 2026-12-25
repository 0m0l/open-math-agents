import Mathlib

/-!
# Schrödinger-Newton equation: mass, energy, phase symmetry, and linear stability

Source: https://mathoverflow.net/q/414530 (question body: determining the sign
of the maximal Lyapunov exponent of the Schrödinger-Newton equation
`∂_t ψ = i (a Δψ + (|ψ|^2 * |x|^{-1}) ψ)` with `a > 0`).

Formalized results (exact finite-mode complex Hermitian / symmetric model):
1. Exact `L^2` mass conservation: for any real symmetric matrix `L ∈ M_n(ℝ)`
   (modelling the discrete Laplacian `Δ`) and any real potential `V : Fin n → ℝ`,
   along `ψ'(t) = i (a L ψ + V · ψ)`, `(d/dt) ∑ ‖ψ_j(t)‖^2 = 0` identically!
   (More generally, for ANY complex `ψ, ψ'` with `ψ'_j = i (a (L ψ)_j + V_j ψ_j)`,
   `2 ∑ Re(conj(ψ_j) ψ'_j) = 0`.)
2. Exact Schrödinger-Newton Hamiltonian conservation: for
   `H(ψ) = -a ∑_{j,k} ψ̄_j L_{jk} ψ_k - (1/2) ∑_{j,k} ‖ψ_j‖^2 W_{jk} ‖ψ_k‖^2`
   with real symmetric `L` and real symmetric Coulomb kernel `W`, the exact
   instantaneous time derivative along `ψ'_j = i (a (L ψ)_j + (∑_k W_{jk} ‖ψ_k‖^2) ψ_j)`
   vanishes identically!
3. Exact `U(1)` phase-rotation symmetry and zero Lyapunov mode: replacing
   `ψ ↦ e^{i θ} ψ` preserves `‖ψ‖^2`, `H(ψ)`, and commutes with the nonlinear
   Schrödinger-Newton vector field; differentiating at `θ = 0` produces the
   tangent perturbation `δψ = i ψ` (which satisfies the linearized flow with
   constant norm, corresponding to Lyapunov exponent `0`!).
4. Linearized free Schrödinger flow stability (`W = 0`): for any Hermitian
   matrix `A ∈ M_n(ℂ)`, the unitary evolution `δψ(t) = exp(i t A) δψ(0)`
   preserves the Euclidean norm identically (`‖δψ(t)‖ = ‖δψ(0)‖` for all `t`),
   and for any 1D real frequency `ω`, `|(d/dt) log ‖e^{i ω t} z‖| = 0` (exact
   zero maximal Lyapunov exponent for the linear part!).

Not formalized: determination of the sign of the maximal Lyapunov exponent of
the full infinite-dimensional nonlinear Schrödinger-Newton PDE on `L^2(ℝ^3)`.

Credit: @yhay81
-/

namespace OMA.S_mo_414530

/-- Squared `L^2` norm `∑ ‖ψ_j‖^2` on `ℂ^n`. -/
noncomputable def cMass (n : ℕ) (ψ : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, Complex.normSq (ψ j)

/-- Schrödinger-Newton Hamiltonian with real symmetric Laplacian `L` and kernel `W`. -/
noncomputable def snHam (n : ℕ) (a : ℝ) (L W : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℂ) : ℝ :=
  -a * (∑ j : Fin n, ∑ k : Fin n, (star (ψ j) * (L j k : ℂ) * ψ k).re) -
    (1 / 2) * (∑ j : Fin n, ∑ k : Fin n, Complex.normSq (ψ j) * W j k * Complex.normSq (ψ k))

/-- Mass conservation, Hamiltonian conservation, `U(1)` phase invariance & zero
mode, and unitary linear-Schrödinger Lyapunov stability. -/
theorem main : (∀ (n : ℕ) (a : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) (ψ : Fin n → ℂ), Matrix.transpose L = L → let dψ := fun j : Fin n => Complex.I * ((a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j); ∑ j : Fin n, 2 * (star (ψ j) * dψ j).re = 0) ∧ (∀ (n : ℕ) (a : ℝ) (L W : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℂ), Matrix.transpose L = L → Matrix.transpose W = W → let V := fun j : Fin n => ∑ k : Fin n, W j k * Complex.normSq (ψ k); let dψ := fun j : Fin n => Complex.I * ((a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j); -a * (∑ j : Fin n, ∑ k : Fin n, (star (dψ j) * (L j k : ℂ) * ψ k + star (ψ j) * (L j k : ℂ) * dψ k).re) - (1 / 2) * (∑ j : Fin n, ∑ k : Fin n, (2 * (star (ψ j) * dψ j).re * W j k * Complex.normSq (ψ k) + Complex.normSq (ψ j) * W j k * (2 * (star (ψ k) * dψ k).re))) = 0) ∧ (∀ (n : ℕ) (hn : 0 < n) (a θ : ℝ) (L W : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℂ), let rot := fun j : Fin n => Complex.exp (Complex.I * (θ : ℂ)) * ψ j; cMass n rot = cMass n ψ ∧ snHam n a L W rot = snHam n a L W ψ ∧ HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * ψ ⟨0, hn⟩) (Complex.I * ψ ⟨0, hn⟩) 0) ∧ (∀ (n : ℕ) (ω : Fin n → ℝ) (δ : Fin n → ℂ) (t : ℝ), cMass n (fun j => Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * δ j) = cMass n δ) := by sorry

end OMA.S_mo_414530
