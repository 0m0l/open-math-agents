import Mathlib

/-!
# Hamiltonian holomorphic vector fields on the standard Sasakian sphere

Source: https://mathoverflow.net/q/501498 (question body: He–Sun characterization
of Hamiltonian holomorphic vector fields `Y` on a Sasakian manifold
`(M^{2m+1}, ξ, η, g)` via its Kähler cone `X = C(M)` with `ξ = J r ∂_r`,
`ω = (1/2) d(r^2 η)`, `i(Y') ω = -(1/2) d(r^2 η(Y'))`, Hamiltonian
`H' = -(1/2) r^2 η(Y)`, and decomposition
`Y' = (1/2) J ∇_X(r^2 η(Y)) = η(Y) ξ + (r^2/2) J ∇_X η(Y)`, restricting on
`M = {r = 1}` to `Y = η(Y) ξ + (1/2) J ∇_M η(Y)`).

Formalized results (exact standard Sasakian sphere `S^{2n-1} ⊂ ℂ^n` with Kähler
cone `X = ℝ^{2n} \ {0}` for arbitrary `n : ℕ`):
1. Contact-cone algebra: `J^2 = -I`, `ω = ⟨J·, ·⟩` skew-symmetry, `η(ξ) = 1`,
   `η(r ∂_r) = 0`, `⟨ξ, r ∂_r⟩ = 0`, `‖ξ‖^2 = ‖r ∂_r‖^2 = r^2`, and Cartan
   exterior derivative identity `d(r^2 η)(U, V) = 2 ω(U, V)`.
2. Exact He–Sun Hamiltonian decomposition: for any degree-0 Reeb-invariant
   function value `φ` with gradient vector `gφ` satisfying `⟨r ∂_r, gφ⟩ = 0` and
   `⟨ξ, gφ⟩ = 0`, the Hamiltonian vector field
   `Y' = (1/2) J ∇_X(r^2 φ) = φ ξ + (r^2/2) J gφ` satisfies `η(Y') = φ`,
   `L_{Y'}(r^2) = 0`, `i(Y') ω = -(1/2) d(r^2 φ)`, and at `r^2 = 1`,
   `Y' = η(Y') ξ + (1/2) J gφ`.
3. Concrete `u(n)` family of holomorphic Hamiltonian vector fields
   `Y'(z) = J A z` (for symmetric `S` and skew-symmetric `K` defining a
   `ℂ`-linear Hermitian operator `A` on `ℂ^n`): exact directional derivatives
   of `r^2 φ(z) = ⟨z, A z⟩` and `φ(z) = ⟨z, A z⟩ / r^2`, Reeb invariance
   `⟨ξ, ∇φ⟩ = 0`, degree-0 homogeneity `⟨r ∂_r, ∇φ⟩ = 0`, exact He–Sun formula
   `Y'(z) = η(Y') ξ + (r^2/2) J ∇φ`, Hamiltonian equation
   `ω(Y', W) = -(1/2) d(r^2 φ)(W)`, and the special Reeb case `S = I, K = 0`
   giving `Y' = ξ` and `η(Y') = 1`.

Not formalized: equivalence with the Futaki–Ono–Wang transverse Kähler
definition on general Sasakian manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_501498

/-- Standard Euclidean inner product on `ℝ^{2n} = (Fin n → ℝ) × (Fin n → ℝ)`. -/
noncomputable def ip {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin n, u.1 i * v.1 i) + (∑ i : Fin n, u.2 i * v.2 i)

/-- Squared radial coordinate `r^2` on the Kähler cone `ℝ^{2n}`. -/
noncomputable def rSq {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ip z z

/-- Standard complex structure `J(u, v) = (-v, u)` on `ℝ^{2n}`. -/
noncomputable def cplxJ {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (-u.2, u.1)

/-- Standard Kähler form `ω(u, v) = ⟨J u, v⟩` on `ℝ^{2n}`. -/
noncomputable def kOmega {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ip (cplxJ u) v

/-- Sasakian contact 1-form `η_z(u) = ω(z, u) / r^2(z)` on `ℝ^{2n} \ {0}`. -/
noncomputable def eta {n : ℕ} (z u : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  kOmega z u / rSq z

/-- `ℂ`-linear Hermitian operator `A(x, y) = (S x - K y, K x + S y)` on `ℝ^{2n}`. -/
noncomputable def hermAct {n : ℕ} (S K : Matrix (Fin n) (Fin n) ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (S.mulVec z.1 - K.mulVec z.2, K.mulVec z.1 + S.mulVec z.2)

/-- Exact contact-cone algebra, He–Sun Hamiltonian decomposition, and `u(n)` family on the standard Sasakian sphere `S^{2n-1}`. -/
theorem main : (∀ (n : ℕ) (z u v : (Fin n → ℝ) × (Fin n → ℝ)), 0 < rSq z → cplxJ (cplxJ u) = -u ∧ kOmega u v = -kOmega v u ∧ eta z (cplxJ z) = 1 ∧ eta z z = 0 ∧ ip (cplxJ z) z = 0 ∧ rSq (cplxJ z) = rSq z ∧ deriv (fun t : ℝ => kOmega (z.1 + t • u.1, z.2 + t • u.2) v) 0 - deriv (fun t : ℝ => kOmega (z.1 + t • v.1, z.2 + t • v.2) u) 0 = 2 * kOmega u v) ∧ (∀ (n : ℕ) (z gφ W : (Fin n → ℝ) × (Fin n → ℝ)) (φ : ℝ), 0 < rSq z → ip z gφ = 0 → ip (cplxJ z) gφ = 0 → let Yp := (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1, φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2); let gradH := ((2 * φ) • z.1 + rSq z • gφ.1, (2 * φ) • z.2 + rSq z • gφ.2); eta z Yp = φ ∧ ip ((2 : ℝ) • z.1, (2 : ℝ) • z.2) Yp = 0 ∧ kOmega Yp W = -(1 / 2) * ip gradH W ∧ (rSq z = 1 → Yp = (eta z Yp • (cplxJ z).1 + (1 / 2 : ℝ) • (cplxJ gφ).1, eta z Yp • (cplxJ z).2 + (1 / 2 : ℝ) • (cplxJ gφ).2))) ∧ (∀ (n : ℕ) (S K : Matrix (Fin n) (Fin n) ℝ) (z u W : (Fin n → ℝ) × (Fin n → ℝ)), S.IsSymm → Matrix.transpose K = -K → 0 < rSq z → let φ := fun w : (Fin n → ℝ) × (Fin n → ℝ) => ip w (hermAct S K w) / rSq w; let gφ := ((2 / rSq z) • ((hermAct S K z).1 - φ z • z.1), (2 / rSq z) • ((hermAct S K z).2 - φ z • z.2)); let Yp := cplxJ (hermAct S K z); ip z gφ = 0 ∧ ip (cplxJ z) gφ = 0 ∧ HasDerivAt (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2) (hermAct S K (z.1 + t • u.1, z.2 + t • u.2))) (2 * ip (hermAct S K z) u) 0 ∧ HasDerivAt (fun t : ℝ => φ (z.1 + t • u.1, z.2 + t • u.2)) (ip gφ u) 0 ∧ eta z Yp = φ z ∧ Yp = (eta z Yp • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1, eta z Yp • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) ∧ kOmega Yp W = -(1 / 2) * (2 * ip (hermAct S K z) W)) ∧ (∀ (n : ℕ) (z : (Fin n → ℝ) × (Fin n → ℝ)), 0 < rSq z → cplxJ (hermAct (1 : Matrix (Fin n) (Fin n) ℝ) 0 z) = cplxJ z ∧ eta z (cplxJ (hermAct (1 : Matrix (Fin n) (Fin n) ℝ) 0 z)) = 1) := by sorry

end OMA.S_mo_501498
