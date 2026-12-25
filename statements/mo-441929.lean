import Mathlib

/-!
# Kähler compatibility and almost complex structure `J` in Fenchel–Nielsen coordinates

Source: https://mathoverflow.net/questions/441929 (question body: almost
complex structure `J` on Teichmüller space in Fenchel–Nielsen coordinates
`(θ, ℓ)`, and answer score 1: Wolpert's identity `ω_WP(t_α, ·) = dl_α` and
orthogonality `g_WP(t_α, J t_β) = ω_WP(t_α, J² t_β) = -dl_α(t_β) = 0` for
disjoint curves `α, β`).

Formalized results:
1. General Kähler triple `(g, ω, J)` on any real vector space `V`
   (`J² = -id`, `ω` skew-symmetric, `g(u, v) = ω(u, J v)` symmetric):
   - `ω` is `J`-invariant (`ω(J u, J v) = ω(u, v)`),
   - `g` is `J`-invariant (`g(J u, J v) = g(u, v)`),
   - `g(u, J v) = -ω(u, v)` and `g(J u, v) = ω(u, v)`.
2. Exact Wolpert orthogonality identity from the answer:
   if `ω(t_α, w) = dl_α w` for all `w`, then
   - `g(t_α, J v) = -dl_α v` for every tangent vector `v`,
   - if `dl_α(t_β) = 0` (disjoint simple closed curves), then `g(t_α, J t_β) = 0`,
   - and the dual identity `g(J t_α, t_β) = dl_α(t_β)` vanishes as well.
3. Exact 2×2 Fenchel–Nielsen coordinate matrix characterization
   (`g = 2`, single pair `(θ, ℓ)`):
   for `ω_std = ![![0, 1], ![-1, 0]]` and any real matrix `J = ![![a, b], ![c, d]]`,
   `J` is an `ω_std`-compatible positive-definite almost complex structure
   (`J² = -I` and `g = ω_stdᵀ J` — i.e., `g(u, v) = ω_std(u, J v)` — symmetric
   and positive definite) iff
   `d = -a ∧ b * c = -(a ^ 2 + 1) ∧ 0 < c` (with `det J = 1`, `tr J = 0`,
   and metric `g = ![![c, -a], ![-a, -b]]` of determinant `1`)!

Not formalized: global dependence of the Weil–Petersson metric coefficients
in Fenchel–Nielsen coordinates on higher-genus Teichmüller space.

Credit: @yhay81
-/

namespace OMA.S_mo_441929

/-- Standard 2D symplectic matrix `ω_std = ![![0, 1], ![-1, 0]]`. -/
def symp2Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

/-- Standard 2D symplectic pairing `ω_std(u, v) = u₀ v₁ - u₁ v₀`. -/
def symp2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Kähler triple identities, Wolpert's Fenchel–Nielsen orthogonality `g(t_α, J t_β) = -dl_α(t_β) = 0`, and exact 2×2 matrix classification of `ω_std`-compatible almost complex structures. -/
theorem main : (∀ (n : ℕ) (ω : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), (∀ u v, ω v u = -ω u v) → (∀ u, J (J u) = -u) → (∀ u v, ω u (J v) = ω v (J u)) → let g := fun u v => ω u (J v); ∀ u v, ω (J u) (J v) = ω u v ∧ g (J u) (J v) = g u v ∧ g u (J v) = -ω u v ∧ g (J u) v = ω u v) ∧ (∀ (n : ℕ) (ω : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (dlα : (Fin n → ℝ) →ₗ[ℝ] ℝ) (tα tβ : Fin n → ℝ), (∀ u v, ω v u = -ω u v) → (∀ u, J (J u) = -u) → (∀ u v, ω u (J v) = ω v (J u)) → (∀ w, ω tα w = dlα w) → let g := fun u v => ω u (J v); g tα (J tβ) = -dlα tβ ∧ g (J tα) tβ = dlα tβ ∧ (dlα tβ = 0 → g tα (J tβ) = 0 ∧ g (J tα) tβ = 0)) ∧ (∀ (a b c d : ℝ), let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![c, d]]; let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -a], ![-a, -b]]; (J * J = -1 ∧ (∀ u v, symp2 u (J.mulVec v) = symp2 v (J.mulVec u)) ∧ (∀ u, u ≠ 0 → 0 < symp2 u (J.mulVec u))) ↔ (d = -a ∧ b * c = -(a ^ 2 + 1) ∧ 0 < c)) ∧ (∀ (a b c : ℝ), b * c = -(a ^ 2 + 1) → 0 < c → let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![c, -a]]; let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -a], ![-a, -b]]; J.det = 1 ∧ J.trace = 0 ∧ g.det = 1 ∧ ∀ u v, symp2 u (J.mulVec v) = dotProduct u (g.mulVec v)) := by sorry

end OMA.S_mo_441929
