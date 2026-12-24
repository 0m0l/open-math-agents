import Mathlib

/-!
# Atiyah-Patodi-Singer Signature Theorem: Hirzebruch `L`-Polynomials and `η`-Invariant

Source: https://mathoverflow.net/q/495295 (question body and comment).

The question recalls the Atiyah-Patodi-Singer signature theorem for a compact oriented
`4k`-dimensional Riemannian manifold `X` with boundary `∂X = Y` isometric to a product near
the boundary, `sign(X) = ∫_X L_k(p₁, ..., p_k) - η(0)` (reducing in dimension 4 to
`sign(X) = ∫_X p₁ / 3 - η(0)`), and asks: (1) whether `∫_X p₁` can be determined from
`sign(X)` without computing `η(0)`, and (2) whether `η(0)` is additive under connected sums
(with the comment noting metric dependence and additivity under nice metrics).

This statement formalizes the exact algebraic, spectral, and cobordism identities:
1. Hirzebruch `L`-polynomials and exact splitting-principle multiplicativity:
   `L₁(p₁) = p₁ / 3`, `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`,
   `L₃(p₁, p₂, p₃) = (62 p₃ - 13 p₂ p₁ + 2 p₁³) / 945` match the degree-`2, 4, 6`
   homogeneous parts of `f(x) f(y) f(z)` for `f(x) = 1 + x²/3 - x⁴/45 + 2 x⁶/945`
   (the degree-`≤ 6` truncation of `x / tanh x`) in the elementary symmetric polynomials
   `p₁ = x² + y² + z²`, `p₂ = x² y² + y² z² + z² x²`, `p₃ = x² y² z²`; with concrete
   values `L₁(3) = 1` (`ℂP²`), `L₁(0) = 0` (`S² × S²`), `L₁(-48) = -16` (`K3`).
2. Metric-dependence / cobordism identity for `sign(X) = p₁ / 3 - η(0)`:
   any two metrics on `X` satisfy `p₁ - p₁' = 3 (η(0) - η'(0))`, and `η(0) = 0` determines
   `p₁ = 3 sign(X)` directly.
3. Exact signature of real symmetric intersection forms (defined via `IsHermitian.eigenvalues`):
   - Orientation reversal: `matSig (-Q) = -matSig Q`;
   - Direct/connected-sum additivity: `matSig (fromBlocks Q₁ 0 0 Q₂) = matSig Q₁ + matSig Q₂`;
   - Concrete 4-manifold intersection forms: `matSig ![![1]] = 1` (`ℂP²`),
     `matSig ![![-1]] = -1` (`-ℂP²`), `matSig ![![0, 1], ![1, 0]] = 0` (`S² × S²`).
4. Exact finite-spectrum `η`-invariant `η_λ(s) = ∑_k sgn(λ_k) |λ_k|^{-s}` and `η_λ(0)`:
   - Orientation reversal: `η_{-λ}(s) = -η_λ(s)` and `η_{-λ}(0) = -η_λ(0)` (so any
     sign-symmetric spectrum has `η_λ(s) = 0` and `η_λ(0) = 0`);
   - Disjoint-union additivity: `η_{append λ₁ λ₂}(s) = η_{λ₁}(s) + η_{λ₂}(s)` and
     `η_{append λ₁ λ₂}(0) = η_{λ₁}(0) + η_{λ₂}(0)`;
   - Scaling law: for `c > 0`, `η_{c • λ}(s) = c^{-s} η_λ(s)` and `η_{c • λ}(0) = η_λ(0)`;
   - Spectral-flow discontinuity (illustrating metric dependence of `η(0)`):
     crossing a single eigenvalue from `-ε` to `+ε` (`ε > 0`) jumps `η(0)` by `+2`.
5. Exact infinite-spectrum `S¹` Dirac twist symmetry (`λ_n(α) = n + α`, `α ∈ (0, 1)`):
   for every `s > 1`, `etaCircle α s := ∑' n : ℤ, sgn0 (n + α) |n + α|^{-s}` converges
   (`Summable`) and satisfies `etaCircle (1 - α) s = -etaCircle α s`, hence
   `etaCircle (1 / 2) s = 0` identically for all `s > 1`.

The analytic proof of the APS index theorem on curved 4-manifolds with boundary and the
meromorphic continuation of `η(s)` to `s = 0` for elliptic operators are not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_495295

noncomputable def L1 (p1 : ℝ) : ℝ := p1 / 3
noncomputable def L2 (p1 p2 : ℝ) : ℝ := (7 * p2 - p1 ^ 2) / 45
noncomputable def L3 (p1 p2 p3 : ℝ) : ℝ := (62 * p3 - 13 * p2 * p1 + 2 * p1 ^ 3) / 945

noncomputable def sgn0 (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

noncomputable def etaFin {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin n, sgn0 (lam k) * |lam k| ^ (-s)

noncomputable def eta0 {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, sgn0 (lam k)

noncomputable def matSig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) : ℤ :=
  (Finset.univ.filter fun k : ι => 0 < hQ.eigenvalues k).card -
  (Finset.univ.filter fun k : ι => hQ.eigenvalues k < 0).card

noncomputable def etaCircle (α s : ℝ) : ℝ :=
  ∑' n : ℤ, sgn0 ((n : ℝ) + α) * |(n : ℝ) + α| ^ (-s)

theorem main :
    (∀ x y z : ℝ,
      let p1 := x ^ 2 + y ^ 2 + z ^ 2
      let p2 := x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2
      let p3 := x ^ 2 * y ^ 2 * z ^ 2
      let c2 := (x ^ 2 + y ^ 2 + z ^ 2) / 3
      let c4 := -(x ^ 4 + y ^ 4 + z ^ 4) / 45 + (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) / 9
      let c6 := 2 * (x ^ 6 + y ^ 6 + z ^ 6) / 945 -
                (x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2 + y ^ 4 * x ^ 2 +
                 y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 + z ^ 4 * y ^ 2) / 135 +
                x ^ 2 * y ^ 2 * z ^ 2 / 27
      c2 = L1 p1 ∧ c4 = L2 p1 p2 ∧ c6 = L3 p1 p2 p3 ∧
      L1 3 = 1 ∧ L1 0 = 0 ∧ L1 (-48) = -16) ∧
    (∀ (sig p1 p1' eta eta' : ℝ),
      sig = L1 p1 - eta → sig = L1 p1' - eta' →
      p1 - p1' = 3 * (eta - eta') ∧ (eta = 0 → p1 = 3 * sig)) ∧
    (∀ (n m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
      (Q₁ : Matrix (Fin n) (Fin n) ℝ) (hQ₁ : Q₁.IsHermitian)
      (Q₂ : Matrix (Fin m) (Fin m) ℝ) (hQ₂ : Q₂.IsHermitian)
      (hB : (Matrix.fromBlocks Q₁ 0 0 Q₂).IsHermitian),
      matSig (-Q) hQ.neg = -matSig Q hQ ∧
      matSig (Matrix.fromBlocks Q₁ 0 0 Q₂) hB = matSig Q₁ hQ₁ + matSig Q₂ hQ₂) ∧
    (∀ (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsHermitian)
      (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.IsHermitian)
      (N : Matrix (Fin 1) (Fin 1) ℝ) (hN : N.IsHermitian),
      H = ![![0, 1], ![1, 0]] → P = ![![1]] → N = ![![-1]] →
      matSig H hH = 0 ∧ matSig P hP = 1 ∧ matSig N hN = -1) ∧
    (∀ (n m : ℕ) (lam : Fin n → ℝ) (lam₁ : Fin n → ℝ) (lam₂ : Fin m → ℝ) (s c : ℝ),
      etaFin (-lam) s = -etaFin lam s ∧
      eta0 (-lam) = -eta0 lam ∧
      etaFin (Fin.append lam₁ lam₂) s = etaFin lam₁ s + etaFin lam₂ s ∧
      eta0 (Fin.append lam₁ lam₂) = eta0 lam₁ + eta0 lam₂ ∧
      (0 < c → etaFin (fun k => c * lam k) s = c ^ (-s) * etaFin lam s ∧
        eta0 (fun k => c * lam k) = eta0 lam) ∧
      ((∃ e : Fin n ≃ Fin n, ∀ k, lam (e k) = -lam k) →
        etaFin lam s = 0 ∧ eta0 lam = 0)) ∧
    (∀ (n : ℕ) (μ : Fin n → ℝ) (ε : ℝ), 0 < ε →
      eta0 (Fin.cons ε μ) - eta0 (Fin.cons (-ε) μ) = 2) ∧
    (∀ (α s : ℝ), 0 < α → α < 1 → 1 < s →
      Summable (fun n : ℤ => sgn0 ((n : ℝ) + α) * |(n : ℝ) + α| ^ (-s)) ∧
      etaCircle (1 - α) s = -etaCircle α s ∧
      etaCircle (1 / 2) s = 0) := by
  sorry

end OMA.S_mo_495295
