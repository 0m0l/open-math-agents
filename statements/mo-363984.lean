import Mathlib

/-!
# McKean-Singer Formula, Chern Character, Â-Genus, and Chern-Weil Closedness

Source: https://mathoverflow.net/questions/363984
(question body and comments: index of an elliptic/Dirac-type operator `D` via the McKean-Singer
formula `index(D) = supertrace(e^{-tD²})` for all `t > 0`, multiplicativity/additivity of the
Chern character `ch(E) = tr(exp(-F / (2πi)))`, the `Â`-genus `(x/2) / sinh(x/2)`, and Chern-Weil
closedness of curvature trace forms).

Conventions:
- For a finite-dimensional `ℤ/2`-graded complex space `ℂ^n ⊕ ℂ^m` and `A : Matrix (Fin m) (Fin n) ℂ`,
  `diracMat A = [[0, Aᴴ], [A, 0]]` is the odd self-adjoint Dirac operator, `grading n m = [[I_n, 0], [0, -I_m]]`,
  and `supertrace n m M = tr(grading n m * M)`.
- `NormedSpace.exp` (with operator-norm topology via `Matrix.linftyOpNormedRing`) or the explicit
  convergent exponential series `matExp M = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • M ^ k` is used —
  here we define `matExp` directly via the standard `tsum` so the type is independent of any
  matrix norm choice.
- `chernChar M = tr(matExp (-M / (2πi)))`.
- `ahat x = (x / 2) / Real.sinh (x / 2)` for `x : ℝ`.

Formalized results:
1. Algebraic & grading properties of `diracMat A`: self-adjointness `(diracMat A)ᴴ = diracMat A`,
   oddness `γ D + D γ = 0`, `γ² = I`, block-diagonal Laplacian `D² = [[Aᴴ A, 0], [0, A Aᴴ]]`,
   and positive-eigenvalue pairing: for every `λ ≠ 0`, `A` restricts to a linear equivalence
   `ker(Aᴴ A - λ I) ≃ₗ[ℂ] ker(A Aᴴ - λ I)`.
2. Heat semigroup & McKean-Singer formula: for every `M`, `matExp 0 = 1`, `matExp(t M)` solves
   the heat equation `d/dt matExp((-t) • M) = -M * matExp((-t) • M)`, commutes with `M`, and
   satisfies `matExp((s + t) • M) = matExp(s • M) * matExp(t • M)`. For `D = diracMat A` and all
   `t : ℝ`, `supertrace n m (matExp((-t) • D²)) = (n : ℂ) - (m : ℂ) = dim ker(A) - dim ker(Aᴴ)`.
3. Chern character properties: `chernChar 0 = n`, additivity
   `chernChar (fromBlocks F₁ 0 0 F₂) = chernChar F₁ + chernChar F₂`, line-bundle formula
   `chernChar (fun _ _ => c) = exp(-c / (2πi))`, and tensor-product multiplicativity
   `chernChar (F₁ ⊗ₖ 1 + 1 ⊗ₖ F₂) = chernChar F₁ * chernChar F₂`.
4. `Â`-genus properties: evenness `ahat(-x) = ahat x`, strict bounds `0 < ahat x < 1` for
   `x ≠ 0`, limit `ahat x → 1` as `x → 0`, and exact degree-4 Taylor expansion:
   `(1 + t²/6 + t⁴/120) * (1 - t²/6 + 7 t⁴/360) - 1 = -t⁶/540 + 7 t⁸/43200` (yielding
   `Â(x) = 1 - x²/24 + 7 x⁴/5760 + O(x⁶)` with `|sinh(x/2) * (1 - x²/24 + 7x⁴/5760) - x/2| = o(|x|^5)`).
5. Chern-Weil trace invariance (algebraic Bianchi closedness): for any matrices `F, A : Matrix (Fin n) (Fin n) ℂ`
   and `k : ℕ`, `tr(∑_{j < k} F^j * (F * A - A * F) * F^{k-1-j}) = 0`, so every `d(tr(F^k))` vanishes
   under the Bianchi relation `dF = [F, A]`.

What is NOT stated: infinite-dimensional elliptic pseudodifferential heat-kernel asymptotics,
the Thom-space K-theory construction of Atiyah-Singer III, or the full cohomological index theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_363984

open Filter Topology Matrix

/-- Convergent matrix exponential defined via its power series (independent of norm instance). -/
noncomputable def matExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * (M ^ k) i j)

/-- Odd self-adjoint Dirac operator `[[0, Aᴴ], [A, 0]]` on `ℂ^n ⊕ ℂ^m`. -/
def diracMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 Aᴴ A 0

/-- Grading involution `[[I_n, 0], [0, -I_m]]` on `ℂ^n ⊕ ℂ^m`. -/
def grading (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-(1 : Matrix (Fin m) (Fin m) ℂ))

/-- Supertrace `tr(γ M) = ∑_{i < n} M_{ii} - ∑_{j < m} M_{jj}`. -/
def supertrace (n m : ℕ) (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) : ℂ :=
  Matrix.trace (grading n m * M)

/-- Chern character `ch(F) = tr(exp(-F / (2πi)))`. -/
noncomputable def chernChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (matExp ((-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) • F))

/-- Scalar `Â`-genus generating function `(x / 2) / sinh(x / 2)`. -/
noncomputable def ahat (x : ℝ) : ℝ :=
  (x / 2) / Real.sinh (x / 2)

theorem main : (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ), (diracMat A)ᴴ = diracMat A ∧ grading n m * diracMat A + diracMat A * grading n m = 0 ∧ grading n m * grading n m = 1 ∧ diracMat A * diracMat A = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) ∧ ∀ (lam : ℂ), lam ≠ 0 → ∃ (e : LinearMap.ker (Aᴴ * A - lam • 1).mulVecLin ≃ₗ[ℂ] LinearMap.ker (A * Aᴴ - lam • 1).mulVecLin), ∀ v, (e v).val = A.mulVec v.val) ∧ (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (t s : ℝ), matExp (0 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) = 1 ∧ (∀ i j, HasDerivAt (fun r : ℝ => matExp ((-r : ℂ) • (diracMat A * diracMat A)) i j) ((-(diracMat A * diracMat A) * matExp ((-t : ℂ) • (diracMat A * diracMat A))) i j) t) ∧ matExp (((s + t : ℝ) : ℂ) • (diracMat A * diracMat A)) = matExp ((s : ℂ) • (diracMat A * diracMat A)) * matExp ((t : ℂ) • (diracMat A * diracMat A)) ∧ supertrace n m (matExp ((-t : ℂ) • (diracMat A * diracMat A))) = (n : ℂ) - (m : ℂ) ∧ (n : ℤ) - (m : ℤ) = (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℤ) - (Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) : ℤ)) ∧ (∀ (n₁ n₂ : ℕ) (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ) (c : ℂ), chernChar (0 : Matrix (Fin n₁) (Fin n₁) ℂ) = (n₁ : ℂ) ∧ chernChar (Matrix.fromBlocks F₁ 0 0 F₂) = chernChar F₁ + chernChar F₂ ∧ chernChar (Matrix.of fun (_ _ : Fin 1) => c) = Complex.exp (-c / (2 * (Real.pi : ℂ) * Complex.I)) ∧ chernChar (Matrix.kroneckerMap (· * ·) F₁ (1 : Matrix (Fin n₂) (Fin n₂) ℂ) + Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) F₂) = chernChar F₁ * chernChar F₂) ∧ ((∀ x : ℝ, ahat (-x) = ahat x) ∧ (∀ x : ℝ, x ≠ 0 → 0 < ahat x ∧ ahat x < 1) ∧ Tendsto ahat (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧ (∀ t : ℝ, (1 + t ^ 2 / 6 + t ^ 4 / 120) * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360) - 1 = t ^ 6 / 540 + 7 * t ^ 8 / 43200) ∧ Tendsto (fun h : ℝ => (Real.sinh (h / 2) * (1 - h ^ 2 / 24 + 7 * h ^ 4 / 5760) - h / 2) / h ^ 5) (nhdsWithin 0 {0}ᶜ) (nhds 0)) ∧ (∀ (n k : ℕ) (F A : Matrix (Fin n) (Fin n) ℂ), Matrix.trace (∑ j ∈ Finset.range k, F ^ j * (F * A - A * F) * F ^ (k - 1 - j)) = 0) := by sorry

end OMA.S_mo_363984
