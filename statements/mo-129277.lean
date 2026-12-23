import Mathlib

/-!
# Conjugate gradient versus GMRES on symmetric positive definite systems
Source: https://mathoverflow.net/questions/129277

The asker wants to know when CG works much better than GMRES for SPD systems, and asks whether
GMRES always has the lower residual norm than CG after the same number of matrix-vector products.

We formalize the actual conjugate gradient recursion (in exact arithmetic, started from `x0`),
the Krylov space `K_k(A, r0) = span {r0, A r0, ..., A^(k-1) r0}`, and prove for a real symmetric
positive definite matrix `A`, a solution `xs` of `A xs = b` and every `k`:

1. the k-th CG iterate lies in `x0 + K_k(A, r0)`;
2. the k-th CG iterate minimizes the energy-norm error `(xs - y)^T A (xs - y)` over all
   `y` in `x0 + K_k(A, r0)` (this is why CG is the method of choice for SPD systems);
3. any GMRES iterate `g` (a minimizer of the residual norm over `x0 + K_k`) has residual norm
   at most that of CG, and energy-norm error at least that of CG. So the answer to the asker's
   last question is yes: in the residual norm GMRES is never worse than CG, and CG can only
   be better in the energy norm of the error.
Existence of a GMRES iterate is included.
-/

namespace OMA.S_mo_129277

open Matrix

/-- One conjugate gradient step on a state `(x, r, p)` (iterate, residual, search direction):
`alpha = (r.r)/(p.Ap)`, `x' = x + alpha p`, `r' = r - alpha A p`, `beta = (r'.r')/(r.r)`,
`p' = r' + beta p`. -/
noncomputable def cgStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (s.1 + ((s.2.1 ⬝ᵥ s.2.1) / (s.2.2 ⬝ᵥ (A *ᵥ s.2.2))) • s.2.2,
    s.2.1 - ((s.2.1 ⬝ᵥ s.2.1) / (s.2.2 ⬝ᵥ (A *ᵥ s.2.2))) • (A *ᵥ s.2.2),
    (s.2.1 - ((s.2.1 ⬝ᵥ s.2.1) / (s.2.2 ⬝ᵥ (A *ᵥ s.2.2))) • (A *ᵥ s.2.2)) +
      (((s.2.1 - ((s.2.1 ⬝ᵥ s.2.1) / (s.2.2 ⬝ᵥ (A *ᵥ s.2.2))) • (A *ᵥ s.2.2)) ⬝ᵥ
        (s.2.1 - ((s.2.1 ⬝ᵥ s.2.1) / (s.2.2 ⬝ᵥ (A *ᵥ s.2.2))) • (A *ᵥ s.2.2))) /
        (s.2.1 ⬝ᵥ s.2.1)) • s.2.2)

/-- The state `(x_k, r_k, p_k)` of the conjugate gradient method for `A x = b` started at `x0`:
`x_0 = x0`, `r_0 = p_0 = b - A x0`, then `k` steps of `cgStep`. -/
noncomputable def cgState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (k : ℕ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (cgStep A)^[k] (x0, b - A *ᵥ x0, b - A *ᵥ x0)

/-- The Krylov space `span {v, A v, ..., A^(k-1) v}`. -/
def krylov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun j : ℕ => (fun w : Fin n → ℝ => A *ᵥ w)^[j] v) '' Set.Iio k)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (b x0 xs : Fin n → ℝ), A *ᵥ xs = b → ∀ k : ℕ,
      ((cgState A b x0 k).1 - x0 ∈ krylov A (b - A *ᵥ x0) k) ∧
      (∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
        (xs - (cgState A b x0 k).1) ⬝ᵥ (A *ᵥ (xs - (cgState A b x0 k).1)) ≤
          (xs - y) ⬝ᵥ (A *ᵥ (xs - y))) ∧
      (∃ g : Fin n → ℝ, g - x0 ∈ krylov A (b - A *ᵥ x0) k ∧
        ∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
          (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)) ∧
      (∀ g : Fin n → ℝ, g - x0 ∈ krylov A (b - A *ᵥ x0) k →
        (∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
          (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)) →
        ((b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤
            (b - A *ᵥ (cgState A b x0 k).1) ⬝ᵥ (b - A *ᵥ (cgState A b x0 k).1)) ∧
        ((xs - (cgState A b x0 k).1) ⬝ᵥ (A *ᵥ (xs - (cgState A b x0 k).1)) ≤
            (xs - g) ⬝ᵥ (A *ᵥ (xs - g)))) := by
  sorry

end OMA.S_mo_129277
