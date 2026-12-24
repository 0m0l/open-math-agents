import Mathlib

/-!
# Complete Conformally Kähler Metrics on ℂⁿ with Vanishing Holomorphic Sectional Curvature (Chen-Chen-Ni Example 3.9)

Source: https://mathoverflow.net/questions/387360
(question body update: Chen-Chen-Ni Example 3.9 — take the Fubini-Study metric
`ω = √(-1) ∂ ∂̄ log(1 + |z|²)` on `ℂⁿ` and conformal factor `f = 2 log(1 + |z|²)`; then
`ω̃ = e^f ω = (1 + |z|²)² ω` is a complete conformally Kähler Hermitian metric with vanishing
holomorphic sectional curvature and non-vanishing curvature for `n ≥ 2`, relevant to the
non-compact counterpart of Boothby's theorem on Chern-flat Hermitian manifolds).

Conventions:
- Wirtinger partial derivatives `wDeriv i f z` (`∂/∂z_i = ½(∂/∂x_i - i ∂/∂y_i)`) and
  `wBarDeriv i f z` (`∂/∂z̄_i = ½(∂/∂x_i + i ∂/∂y_i)`) act on `f : (Fin n → ℂ) → ℂ` via
  coordinate updates along real and imaginary axes.
- `fsS n z = 1 + ∑ k, ‖z k‖²` is the Fubini-Study denominator; `fsG n i j z = ∂_{z̄_j} ∂_{z_i} log fsS`
  is the Fubini-Study metric component, `fsInv` its inverse, and `ccnG n i j z = (fsS n z)² * fsG n i j z`
  the Chen-Chen-Ni metric component.
- `chernR n g ginv i j k l z = -∂_k ∂_{l̄} g_{i j̄}(z) + ∑ p q, ginv_{q p}(z) (∂_k g_{i q̄})(z) (∂_{l̄} g_{p j̄})(z)`
  is the Chern curvature tensor in the convention where Fubini-Study satisfies
  `R^{FS}_{i j̄ k l̄} = g_{i j̄} g_{k l̄} + g_{i l̄} g_{k j̄}` (constant holomorphic sectional curvature `2`).

Formalized results (globally at every `z ∈ ℂⁿ`):
1. Explicit Fubini-Study metric formula `g_{i j̄} = (δ_{ij} s - z̄_i z_j) / s²`, exact inverse
   `g^{j̄ k} = s (δ_{jk} + z̄_j z_k)`, Hermitian symmetry, and Euclidean lower bound on the
   Chen-Chen-Ni metric `∑_{i,j} g̃_{i j̄} v_i v̄_j ≥ ‖v‖²` (implying metric completeness, with exact
   radial equality `g̃(z, z) = ‖z‖²`).
2. Universal conformal Chern curvature transformation
   `R̃_{i j̄ k l̄} = e^f (R_{i j̄ k l̄} - g_{i j̄} ∂_k ∂_{l̄} f)` for smooth real `f` and Hermitian `g`
   with inverse `ginv`.
3. Global Fubini-Study Chern curvature `R^{FS}_{i j̄ k l̄} = g_{i j̄} g_{k l̄} + g_{i l̄} g_{k j̄}`
   and exact Chern curvature of the family `g_c = s^c g^{FS}`:
   `R^{(c)}_{i j̄ k l̄} = s^c ((1 - c) g_{i j̄} g_{k l̄} + g_{i l̄} g_{k j̄})`.
4. Chen-Chen-Ni metric (`c = 2`): global formula
   `R̃_{i j̄ k l̄} = s² (g_{i l̄} g_{k j̄} - g_{i j̄} g_{k l̄})`, identically vanishing holomorphic
   sectional curvature `∑_{i,j,k,l} R̃_{i j̄ k l̄} v_i v̄_j v_k v̄_l = 0` for all `z, v ∈ ℂⁿ`,
   exact Chern-Ricci curvature `Ric̃_{k l̄} = (1 - n) g_{k l̄}`, flatness when `n = 1`, and
   non-vanishing curvature `R̃_{0 1̄ 1 0̄}(0) = 1 ≠ 0` (and failure of the Kähler symmetry
   `R̃_{0 1̄ 1 0̄}(0) ≠ R̃_{1 1̄ 0 0̄}(0)`) for every `n ≥ 2`.
5. Non-Kählerity of the Chen-Chen-Ni metric for every `n ≥ 2` directly from
   `∂_k g̃_{i j̄} - ∂_i g̃_{k j̄} = 2 s (z̄_k g_{i j̄} - z̄_i g_{k j̄})`, which is nonzero at `z = e₁`,
   `i = 0, j = 0, k = 1`.

What is NOT stated: Boothby's classification theorem for compact Chern-flat Hermitian manifolds,
completeness of the induced Riemannian distance via Hopf-Rinow (only the uniform Euclidean lower
bound `g̃ ≥ g_{Eucl}` and radial identity are proved), or general non-compact classification.

Credit: @yhay81
-/

namespace OMA.S_mo_387360

/-- Real partial derivative in the `Re(z_i)` direction. -/
noncomputable def pRe {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update z i (⟨t, (z i).im⟩ : ℂ))) (z i).re

/-- Real partial derivative in the `Im(z_i)` direction. -/
noncomputable def pIm {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update z i (⟨(z i).re, t⟩ : ℂ))) (z i).im

/-- Holomorphic Wirtinger derivative `∂/∂z_i = ½(∂/∂x_i - i ∂/∂y_i)`. -/
noncomputable def wDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (pRe i f z - Complex.I * pIm i f z)

/-- Anti-holomorphic Wirtinger derivative `∂/∂z̄_i = ½(∂/∂x_i + i ∂/∂y_i)`. -/
noncomputable def wBarDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (pRe i f z + Complex.I * pIm i f z)

/-- Fubini-Study denominator `s(z) = 1 + ∑ k, |z_k|²`. -/
noncomputable def fsS (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  1 + ∑ k : Fin n, ‖z k‖ ^ 2

/-- Explicit Fubini-Study metric component `g_{i j̄}(z) = (δ_{ij} s - z̄_i z_j) / s²`. -/
noncomputable def fsG (n : ℕ) (i j : Fin n) (z : Fin n → ℂ) : ℂ :=
  ((if i = j then (fsS n z : ℂ) else 0) - starRingEnd ℂ (z i) * z j) / (fsS n z : ℂ) ^ 2

/-- Explicit inverse Fubini-Study metric `g^{j̄ k}(z) = s (δ_{jk} + z̄_j z_k)`. -/
noncomputable def fsInv (n : ℕ) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  (fsS n z : ℂ) * ((if j = k then (1 : ℂ) else 0) + starRingEnd ℂ (z j) * z k)

/-- Chen-Chen-Ni conformally Kähler metric `g̃_{i j̄}(z) = s(z)² g_{i j̄}(z)`. -/
noncomputable def ccnG (n : ℕ) (i j : Fin n) (z : Fin n → ℂ) : ℂ :=
  (fsS n z : ℂ) ^ 2 * fsG n i j z

/-- Inverse Chen-Chen-Ni metric `g̃^{j̄ k}(z) = s(z)⁻² g^{j̄ k}(z)`. -/
noncomputable def ccnInv (n : ℕ) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  ((fsS n z : ℂ) ^ 2)⁻¹ * fsInv n j k z

/-- Chern curvature tensor `R_{i j̄ k l̄} = -∂_k ∂_{l̄} g_{i j̄} + ∑ p q, g^{q̄ p} (∂_k g_{i q̄}) (∂_{l̄} g_{p j̄})`. -/
noncomputable def chernR (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℂ) → ℂ)
    (i j k l : Fin n) (z : Fin n → ℂ) : ℂ :=
  -wDeriv k (wBarDeriv l (g i j)) z +
    ∑ p : Fin n, ∑ q : Fin n, ginv q p z * wDeriv k (g i q) z * wBarDeriv l (g p j) z

/-- Chern-Ricci curvature `Ric_{k l̄} = ∑ i j, g^{j̄ i} R_{i j̄ k l̄}`. -/
noncomputable def chernRic (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℂ) → ℂ)
    (k l : Fin n) (z : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, ginv j i z * chernR n g ginv i j k l z

/-- Conformal rescaling of a metric `e^f g`. -/
noncomputable def confG (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (g : Fin n → Fin n → (Fin n → ℂ) → ℂ) (i j : Fin n) (z : Fin n → ℂ) : ℂ :=
  (Real.exp (f z) : ℂ) * g i j z

/-- Inverse of a conformally rescaled metric `e^{-f} g⁻¹`. -/
noncomputable def confInv (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (ginv : Fin n → Fin n → (Fin n → ℂ) → ℂ) (p q : Fin n) (z : Fin n → ℂ) : ℂ :=
  (Real.exp (-f z) : ℂ) * ginv p q z

theorem main : (∀ (n : ℕ) (i j k : Fin n) (z v : Fin n → ℂ), wBarDeriv j (wDeriv i (fun w => (Real.log (fsS n w) : ℂ))) z = fsG n i j z ∧ (∑ p : Fin n, fsG n i p z * fsInv n p k z) = (if i = k then (1 : ℂ) else 0) ∧ starRingEnd ℂ (fsG n i j z) = fsG n j i z ∧ (∑ a : Fin n, ‖v a‖ ^ 2) ≤ (∑ a : Fin n, ∑ b : Fin n, ccnG n a b z * v a * starRingEnd ℂ (v b)).re ∧ (∑ a : Fin n, ∑ b : Fin n, ccnG n a b z * z a * starRingEnd ℂ (z b)) = ((∑ a : Fin n, ‖z a‖ ^ 2 : ℝ) : ℂ)) ∧ (∀ (n : ℕ) (f : (Fin n → ℂ) → ℝ) (g ginv : Fin n → Fin n → (Fin n → ℂ) → ℂ) (i j k l : Fin n) (z : Fin n → ℂ), ContDiff ℝ 2 f → (∀ a b, ContDiff ℝ 2 (g a b)) → (∀ a b w, (∑ p : Fin n, g a p w * ginv p b w) = if a = b then 1 else 0) → chernR n (confG n f g) (confInv n f ginv) i j k l z = (Real.exp (f z) : ℂ) * (chernR n g ginv i j k l z - g i j z * wDeriv k (wBarDeriv l (fun w => (f w : ℂ))) z)) ∧ (∀ (n : ℕ) (c : ℝ) (i j k l : Fin n) (z : Fin n → ℂ), chernR n (fsG n) (fsInv n) i j k l z = fsG n i j z * fsG n k l z + fsG n i l z * fsG n k j z ∧ chernR n (confG n (fun w => c * Real.log (fsS n w)) (fsG n)) (confInv n (fun w => c * Real.log (fsS n w)) (fsInv n)) i j k l z = ((fsS n z ^ c : ℝ) : ℂ) * (((1 - c : ℝ) : ℂ) * fsG n i j z * fsG n k l z + fsG n i l z * fsG n k j z)) ∧ (∀ (n : ℕ) (i j k l : Fin n) (z v : Fin n → ℂ), chernR n (ccnG n) (ccnInv n) i j k l z = (fsS n z : ℂ) ^ 2 * (fsG n i l z * fsG n k j z - fsG n i j z * fsG n k l z) ∧ (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n, chernR n (ccnG n) (ccnInv n) a b p q z * v a * starRingEnd ℂ (v b) * v p * starRingEnd ℂ (v q)) = 0 ∧ chernRic n (ccnG n) (ccnInv n) k l z = ((1 - (n : ℝ) : ℝ) : ℂ) * fsG n k l z) ∧ (∀ (n : ℕ) (hn : 2 ≤ n), chernR n (ccnG n) (ccnInv n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ 0 = 1 ∧ chernR n (ccnG n) (ccnInv n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ 0 ≠ chernR n (ccnG n) (ccnInv n) ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ 0 ∧ (∀ (i j k : Fin n) (z : Fin n → ℂ), wDeriv k (ccnG n i j) z - wDeriv i (ccnG n k j) z = 2 * (fsS n z : ℂ) * (starRingEnd ℂ (z k) * fsG n i j z - starRingEnd ℂ (z i) * fsG n k j z)) ∧ wDeriv ⟨1, by omega⟩ (ccnG n ⟨0, by omega⟩ ⟨0, by omega⟩) (Pi.single ⟨1, by omega⟩ (1 : ℂ)) - wDeriv ⟨0, by omega⟩ (ccnG n ⟨1, by omega⟩ ⟨0, by omega⟩) (Pi.single ⟨1, by omega⟩ (1 : ℂ)) ≠ 0) ∧ (∀ (i j k l : Fin 1) (z : Fin 1 → ℂ), chernR 1 (ccnG 1) (ccnInv 1) i j k l z = 0) := by sorry

end OMA.S_mo_387360
