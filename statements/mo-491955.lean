import Mathlib

/-!
# Two-Dimensional Gradient Ricci Solitons: Cigar Soliton, Hamilton Conservation Law, and Rigidity

Source: https://mathoverflow.net/q/491955 (question body and comment).

The question asks about Hamilton's classification of two-dimensional gradient Ricci solitons
(noting compact constant-curvature rigidity, shrinking solitons `S²`, `ℝP²`, `ℝ²`, and the
comment's mention of the Kazdan-Warner / Chow proofs).

This statement formalizes the exact 2D conformal, rotationally symmetric, and compact
soliton identities underlying Hamilton's classification:
1. Full 2D tensor equation for Hamilton's steady cigar soliton on all of `ℝ²`:
   for the conformal metric `g(x) = e^{2u(x)} I₂` with `u(x) = -(1/2) log(1 + ‖x‖²)`
   and potential `f(x) = -log(1 + ‖x‖²)`, the Gaussian curvature is
   `K(x) = -e^{-2u(x)} Δu(x) = 2 / (1 + ‖x‖²) > 0`, every component of the covariant
   Hessian satisfies `(Hess_g f)_{ij}(x) + K(x) g_{ij}(x) = 0` (i.e., `Ric_g + Hess_g f = 0`),
   and Hamilton's quantity satisfies `2 K(x) + |∇_g f(x)|_g² = 4` identically.
2. Exact conformal Gaussian curvature of the round sphere `S²` in stereographic coordinates:
   for `u(x) = -log((1 + ‖x‖²) / 2)`, `K(x) = -e^{-2u(x)} Δu(x) = 1` everywhere on `ℝ²`
   (and for the hyperbolic plane in the Poincaré disk `‖x‖ < 1`,
   `u(x) = -log((1 - ‖x‖²) / 2)` gives `K(x) = -1`).
3. Hamilton's Bianchi/conservation law for rotationally symmetric 2D gradient Ricci solitons:
   for any `C³` warped-product metric `ds² + h(s)² dθ²` (`h(s) > 0`) and radial potential
   `f(s)` solving `f''(s) + K(s) = λ` and `(h'(s) / h(s)) f'(s) + K(s) = λ` with
   `K(s) = -h''(s) / h(s)`, we have `K'(s) = K(s) f'(s)` and
   `(d/ds)(2 K(s) + f'(s)² - 2 λ f(s)) = 0` identically.
4. Explicit soliton models in warped-product form:
   - Steady cigar soliton `h(s) = tanh s`, `f(s) = -2 log(cosh s)` (`s > 0`, `λ = 0`),
     with `K(s) = 2 / cosh² s` and `2 K + f'² = 4`;
   - Gaussian shrinking/expanding soliton `h(s) = s`, `f(s) = (λ / 2) s²` (`s > 0`, any `λ`),
     with `K(s) = 0` and `2 K + f'² - 2 λ f = 0`.
5. Compact 1D periodic rigidity (model of compact constant-curvature rigidity):
   for any `L > 0`, any `C²` `L`-periodic function `f` satisfying `f''(s) + K₀ = λ`
   for constants `K₀, λ` must satisfy `λ = K₀` and `f` constant; more generally, if
   `f''(s) + K(s) = λ` with `L`-periodic `f` and continuous `K`, then
   `λ = (1 / L) ∫₀ᴸ K(s) ds` (so the sign of `λ` matches the average curvature).
   Furthermore, on the unit sphere `S²` (`h(s) = sin s`, `s ∈ (0, π)`, `K(s) = 1`),
   any radial `C²` solution of the gradient soliton equations satisfies `λ = 1` and `f' ≡ 0`
   (i.e. `f` is constant, hence descends to `ℝP²`).

The full global classification of complete noncompact 2D shrinking gradient Ricci solitons
(and the uniformization theorem on arbitrary closed surfaces) is not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_491955

noncomputable def pderiv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

noncomputable def lapl2 (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  pderiv 0 (pderiv 0 f) x + pderiv 1 (pderiv 1 f) x

noncomputable def confCurv (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -Real.exp (-2 * u x) * lapl2 u x

-- Christoffel symbols of the conformal metric `g = e^{2u} I₂` on `ℝ²`.
noncomputable def confChristoffel (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ)
    (k i j : Fin 2) : ℝ :=
  (if k = i then pderiv j u x else 0) +
  (if k = j then pderiv i u x else 0) -
  (if i = j then pderiv k u x else 0)

noncomputable def confHess (u f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  pderiv i (pderiv j f) x - ∑ k : Fin 2, confChristoffel u x k i j * pderiv k f x

theorem main :
    (∀ x : Fin 2 → ℝ,
      let r2 := (x 0) ^ 2 + (x 1) ^ 2
      let u : (Fin 2 → ℝ) → ℝ := fun y => -(1 / 2 : ℝ) * Real.log (1 + (y 0) ^ 2 + (y 1) ^ 2)
      let f : (Fin 2 → ℝ) → ℝ := fun y => -Real.log (1 + (y 0) ^ 2 + (y 1) ^ 2)
      confCurv u x = 2 / (1 + r2) ∧
      (∀ i j : Fin 2,
        confCurv u x * (if i = j then Real.exp (2 * u x) else 0) + confHess u f x i j = 0) ∧
      2 * confCurv u x + Real.exp (-2 * u x) * ((pderiv 0 f x) ^ 2 + (pderiv 1 f x) ^ 2) = 4) ∧
    (∀ x : Fin 2 → ℝ,
      let uS : (Fin 2 → ℝ) → ℝ := fun y => -Real.log ((1 + (y 0) ^ 2 + (y 1) ^ 2) / 2)
      confCurv uS x = 1) ∧
    (∀ x : Fin 2 → ℝ, (x 0) ^ 2 + (x 1) ^ 2 < 1 →
      let uH : (Fin 2 → ℝ) → ℝ := fun y => -Real.log ((1 - (y 0) ^ 2 - (y 1) ^ 2) / 2)
      confCurv uH x = -1) ∧
    (∀ (h f : ℝ → ℝ) (lam s : ℝ),
      ContDiff ℝ 3 h → ContDiff ℝ 3 f → 0 < h s →
      let K : ℝ → ℝ := fun r => -deriv (deriv h) r / h r
      (∀ r, 0 < h r → deriv (deriv f) r + K r = lam) →
      (∀ r, 0 < h r → deriv h r / h r * deriv f r + K r = lam) →
      deriv K s = K s * deriv f s ∧
      deriv (fun r => 2 * K r + (deriv f r) ^ 2 - 2 * lam * f r) s = 0) ∧
    (∀ s : ℝ, 0 < s →
      let h : ℝ → ℝ := Real.tanh
      let f : ℝ → ℝ := fun r => -2 * Real.log (Real.cosh r)
      let K : ℝ → ℝ := fun r => -deriv (deriv h) r / h r
      K s = 2 / Real.cosh s ^ 2 ∧
      deriv (deriv f) s + K s = 0 ∧
      deriv h s / h s * deriv f s + K s = 0 ∧
      2 * K s + (deriv f s) ^ 2 = 4) ∧
    (∀ (lam s : ℝ), 0 < s →
      let h : ℝ → ℝ := id
      let f : ℝ → ℝ := fun r => (lam / 2) * r ^ 2
      let K : ℝ → ℝ := fun r => -deriv (deriv h) r / h r
      K s = 0 ∧
      deriv (deriv f) s + K s = lam ∧
      deriv h s / h s * deriv f s + K s = lam ∧
      2 * K s + (deriv f s) ^ 2 - 2 * lam * f s = 0) ∧
    (∀ (L : ℝ) (f K : ℝ → ℝ) (lam : ℝ),
      0 < L → ContDiff ℝ 2 f → Continuous K →
      f L = f 0 → deriv f L = deriv f 0 →
      (∀ s, deriv (deriv f) s + K s = lam) →
      lam = (1 / L) * ∫ s in (0 : ℝ)..L, K s) ∧
    (∀ (L : ℝ) (f : ℝ → ℝ) (K₀ lam : ℝ),
      0 < L → ContDiff ℝ 2 f →
      f L = f 0 → deriv f L = deriv f 0 →
      (∀ s, deriv (deriv f) s + K₀ = lam) →
      lam = K₀ ∧ ∀ s, f s = f 0) ∧
    (∀ (f : ℝ → ℝ) (lam : ℝ),
      ContDiff ℝ 2 f →
      (∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, deriv (deriv f) s + 1 = lam) →
      (∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, Real.cos s / Real.sin s * deriv f s + 1 = lam) →
      lam = 1 ∧ ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, deriv f s = 0) := by
  sorry

end OMA.S_mo_491955
