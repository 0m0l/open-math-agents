import Mathlib

/-!
# Symplectic Wronskian flux invariance and cutoff identity for periodic waveguide modes

Source: https://arxiv.org/abs/2008.07289 (`WavRes6.tex`, Section 5, Lemma `\ref{lm5.8}`).

For generalized Floquet-Bloch waveguide modes $\varphi^{(k,\pm)}$ solving the
homogeneous boundary value problem $(\hat{\mathcal{H}}_{\mathrm{per}}^{(k)} - \lambda_0) \varphi = 0$
on a periodic waveguide $\Pi$ with self-adjoint transverse operator and real
spectral parameter $\lambda_0$, Lemma `\ref{lm5.8}` proves that the cross-section
Wronskian flux
$$J(t) = \int_\omega \left(\overline{v}\frac{\partial u}{\partial x_1} - u\overline{\frac{\partial v}{\partial x_1}}\right)\Big|_{x_1=t}\,dx'$$
yields finite limits as $N \to \pm\infty$ at multiples $N T^{(k)}$ of the period,
that the two signed limits agree, and that they equal the compactly supported
cutoff integral obtained by multiplying $u$ by a smooth cutoff $\xi$ equal to $0$
for $x_1 \le 1$ and $1$ for $x_1 \ge 2$.

Conventions mapped to Mathlib:
- The cross-section Hilbert space is any complex Hilbert space `E` with
  `[NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]`.
- The transverse operator is a symmetric continuous linear operator `A : E →L[ℂ] E`
  satisfying `∀ x y, inner ℂ y (A x) = inner ℂ (A y) x`.
- `waveOp A lam₀ u u'' t := -u'' t + A (u t) - (lam₀ : ℂ) • u t` models
  $(-\partial_1^2 + A - \lambda_0) u$.
- `sympWronskian u u' v v' t := inner ℂ (v t) (u' t) - inner ℂ (v' t) (u t)`
  (using Mathlib's conjugate-linear-first inner product convention).
- `main` proves:
  1. Green's second identity on any interval `[a, b]` for symmetric `A` and
     real `lam₀`:
     `∫ t in a..b, (inner ℂ (v t) (waveOp A lam₀ u u'' t) - inner ℂ (waveOp A lam₀ v v'' t) (u t)) = sympWronskian u u' v v' a - sympWronskian u u' v v' b`;
  2. exact invariance `sympWronskian u u' v v' t₂ = sympWronskian u u' v v' t₁`
     for any two solutions of `waveOp A lam₀ = 0`, together with exact
     convergence and sign agreement of the sequences along `±N * T`;
  3. the exact cutoff integral identity for any `C²` cutoff `ξ : ℝ → ℝ`
     vanishing (with `ξ' = 0`) on `(-∞, 1]` and equal to `1` (with `ξ' = 0`)
     on `[2, ∞)`: for every `m ≥ 2`, the cutoff integral on `[-m, m]` equals
     `-sympWronskian u u' v v' 0` (independent of `m` and matching the common
     limit at `±∞`).

Not stated: constructing the Floquet-Bloch modes `\eqref{5.44}` of the PDE
operator on the unbounded strip, the asymptotic expansion of `A_{k±1, k}` in
Lemma `\ref{lm5.6b}`, or Theorems `\ref{th2.1}` and `\ref{th2.2}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2008_07289

open Filter Topology

/-- Waveguide differential operator `(-∂₁² + A - lam₀) u`. -/
noncomputable def waveOp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (lam₀ : ℝ) (u u'' : ℝ → E) (t : ℝ) : E :=
  -u'' t + A (u t) - (lam₀ : ℂ) • u t

/-- Cross-section symplectic Wronskian `⟪v(t), u'(t)⟫ - ⟪v'(t), u(t)⟫`. -/
noncomputable def sympWronskian {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u u' v v' : ℝ → E) (t : ℝ) : ℂ :=
  inner ℂ (v t) (u' t) - inner ℂ (v' t) (u t)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A : E →L[ℂ] E) (_hA : ∀ x y : E, inner ℂ (y) (A x) = inner ℂ (A y) (x))
      (lam₀ : ℝ)
      (u u' u'' v v' v'' : ℝ → E)
      (_hu : ∀ t, HasDerivAt u (u' t) t)
      (_hu' : ∀ t, HasDerivAt u' (u'' t) t)
      (_hv : ∀ t, HasDerivAt v (v' t) t)
      (_hv' : ∀ t, HasDerivAt v' (v'' t) t)
      (_hu''_cont : Continuous u'')
      (_hv''_cont : Continuous v''),
      (∀ a b : ℝ,
        ∫ t in a..b, (inner ℂ (v t) (waveOp A lam₀ u u'' t) - inner ℂ (waveOp A lam₀ v v'' t) (u t)) =
          sympWronskian u u' v v' a - sympWronskian u u' v v' b) ∧
      ((∀ t, waveOp A lam₀ u u'' t = 0) →
       (∀ t, waveOp A lam₀ v v'' t = 0) →
        (∀ t₁ t₂ : ℝ, sympWronskian u u' v v' t₂ = sympWronskian u u' v v' t₁) ∧
        (∀ T : ℝ,
          Tendsto (fun N : ℕ => sympWronskian u u' v v' ((N : ℝ) * T)) atTop
            (𝓝 (sympWronskian u u' v v' 0)) ∧
          Tendsto (fun N : ℕ => sympWronskian u u' v v' (-((N : ℝ) * T))) atTop
            (𝓝 (sympWronskian u u' v v' 0))) ∧
        (∀ (ξ ξ' ξ'' : ℝ → ℝ),
          (∀ t, HasDerivAt ξ (ξ' t) t) →
          (∀ t, HasDerivAt ξ' (ξ'' t) t) →
          Continuous ξ'' →
          (∀ t, t ≤ 1 → ξ t = 0 ∧ ξ' t = 0) →
          (∀ t, 2 ≤ t → ξ t = 1 ∧ ξ' t = 0) →
          ∀ m : ℝ, 2 ≤ m →
            let w : ℝ → E := fun t => (ξ t : ℂ) • u t
            let w'' : ℝ → E := fun t => (ξ'' t : ℂ) • u t + (2 * ξ' t : ℂ) • u' t + (ξ t : ℂ) • u'' t
            ∫ t in (-m)..m, inner ℂ (v t) (waveOp A lam₀ w w'' t) = -sympWronskian u u' v v' 0)) := by sorry

end OMA.S_arxiv_2008_07289
