import Mathlib

/-!
# Hodge operator on a cylindrical end and weighted `L²` spectral separation

Source: https://mathoverflow.net/questions/289972 (question body: cylindrical
end `Y = X ∪ [0, ∞) × S³`, self-dual operator `d⁺ + d* = ∂_t + L` with
`L = ![![0, d*], ![d, *d]]`, exponential weight `δ(t, y) = a (t - 1)`, and
dependence of `ker` / `coker` on `a` relative to `spec(L)`).

Formalized results:
1. Abstract block Hodge operator `L = ![![0, d*], ![d, s]]` on `ℝ^p × ℝ^q`
   with `d* = dᵀ`, `sᵀ = s`, and `s ∘ d = 0` (modeling `s = *d` on 1-forms of
   a closed oriented 3-manifold!):
   - Exact symmetry (self-adjointness): `⟨u, L v⟩ = ⟨L u, v⟩`,
   - Exact block-diagonal Hodge square:
     `L² (f, α) = (dᵀ (d f), d (dᵀ α) + s (s α))` (the cross terms `dᵀ s = 0`
     and `s d = 0` vanish identically!).
   - Exact kernel characterization: `(f, α) ∈ ker L ↔ d f = 0 ∧ dᵀ α = 0 ∧ s α = 0`
     (harmonic 0-forms and closed-coclosed 1-forms — explaining why `ker L ≅ H⁰ ⊕ H¹`!).
2. Exact exponential weight conjugation for `∂_t + L`:
   for any `a, λ : ℝ` and differentiable `u : ℝ → ℝ`:
   `e^{a t} (u'(t) + λ u(t)) = (e^{a t} u(t))' + (λ - a) (e^{a t} u(t))`!
3. Exact weighted `L²([0, ∞))` mode criterion for `u(t) = e^{-λ t}`:
   - `∫_0^R (e^{a t} e^{-λ t})² dt = (1 - e^{2(a - λ) R}) / (2 (λ - a))` for `a ≠ λ`,
   - as `R → +∞`, this integral converges to `1 / (2 (λ - a))` (finite weighted
     `L²` mode!) whenever `a < λ`, and diverges to `+∞` whenever `λ ≤ a`!
   - hence shifting `a` across `0` switches the zero-mode `λ = 0` from
     non-`L²` (at `a ≥ 0`) to `L²` (at `a < 0`)!

Not formalized: global elliptic Fredholm theory on `L^p_{1,δ}(Y)` and
identification of `ker`/`coker` with `H¹(Y)` and `H⁰(Y) ⊕ H⁺(Y)`.

Credit: @yhay81
-/

namespace OMA.S_mo_289972

/-- Abstract cylindrical-end boundary operator `L(f, α) = (dᵀ α, d f + s α)` on `ℝ^p × ℝ^q`. -/
def cylL (p q : ℕ) (d : Matrix (Fin q) (Fin p) ℝ) (s : Matrix (Fin q) (Fin q) ℝ)
    (u : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (d.transpose.mulVec u.2, d.mulVec u.1 + s.mulVec u.2)

/-- Product Euclidean inner product on `ℝ^p × ℝ^q`. -/
def prodDot (p q : ℕ) (u v : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  dotProduct u.1 v.1 + dotProduct u.2 v.2

/-- Self-adjointness, block-diagonal square, and harmonic kernel of `L = ![![0, dᵀ], ![d, s]]`, exponential-weight conjugation of `∂_t + λ`, and weighted `L²([0, ∞))` convergence threshold `a < λ`. -/
theorem main : (∀ (p q : ℕ) (d : Matrix (Fin q) (Fin p) ℝ) (s : Matrix (Fin q) (Fin q) ℝ), s.transpose = s → s * d = 0 → ∀ (u v : (Fin p → ℝ) × (Fin q → ℝ)), prodDot p q u (cylL p q d s v) = prodDot p q (cylL p q d s u) v ∧ cylL p q d s (cylL p q d s u) = (d.transpose.mulVec (d.mulVec u.1), d.mulVec (d.transpose.mulVec u.2) + s.mulVec (s.mulVec u.2)) ∧ (cylL p q d s u = 0 ↔ d.mulVec u.1 = 0 ∧ d.transpose.mulVec u.2 = 0 ∧ s.mulVec u.2 = 0)) ∧ (∀ (a lam t : ℝ) (u : ℝ → ℝ), DifferentiableAt ℝ u t → Real.exp (a * t) * (deriv u t + lam * u t) = deriv (fun τ => Real.exp (a * τ) * u τ) t + (lam - a) * (Real.exp (a * t) * u t)) ∧ (∀ (a lam R : ℝ), a < lam → 0 ≤ R → (∫ t in (0 : ℝ)..R, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2) = (1 - Real.exp (2 * (a - lam) * R)) / (2 * (lam - a)) ∧ Filter.Tendsto (fun S : ℝ => ∫ t in (0 : ℝ)..S, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2) Filter.atTop (nhds (1 / (2 * (lam - a))))) ∧ (∀ (a lam : ℝ), lam ≤ a → Filter.Tendsto (fun S : ℝ => ∫ t in (0 : ℝ)..S, (Real.exp (a * t) * Real.exp (-lam * t)) ^ 2) Filter.atTop Filter.atTop) := by sorry

end OMA.S_mo_289972
