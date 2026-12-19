import Mathlib

/-!
# Hilbert-Mumford stability implies closed orbits for `GL_n(ℂ)`, by an elementary argument
Source: https://mathoverflow.net/questions/458039

The asker recalls Sury's elementary proof of the Hilbert-Mumford criterion for semistability of a
vector `v` under `G = GL_n(ℂ)` acting linearly on a finite dimensional complex vector space `V`
(Cartan decomposition `G = U(n) T_n U(n)`, diagonalization of the torus action, Gordan's theorem),
and asks whether there is a similarly elementary proof of the stability statement:

  if `μ(v, φ) > 0` for every (nontrivial) one parameter subgroup `φ : ℂ^* → G`, then the orbit
  `G.v` is closed in `V` for the Hermitian (Euclidean) topology.

This file states that implication; its proof (in the companion proof file) is elementary in the
asker's sense: Cartan decomposition `g = k₁ · diag(e^{s}) · k₂` with `k₁, k₂` unitary,
compactness of the unitary group, simultaneous Dirichlet approximation (instead of Gordan's
theorem plus density of rationals), and a compactness estimate on the unit sphere.

Setting. `V = ℂ^N`, and `G = GL_n(ℂ)` acts through a continuous homomorphism
`ρ : GL_n(ℂ) → GL_N(ℂ)` whose restriction to the diagonal torus is diagonalized by a fixed
basis (the columns of `P`) with integer characters `χ_j`:
`ρ(diag(t₁,…,tₙ)) = P · diag(∏ᵢ tᵢ^{χ_j(i)})_j · P⁻¹`. Every rational representation of `GL_n(ℂ)`
(for instance `GL_n(ℂ)` seen as a Zariski-closed subgroup of `GL(V)`, as in the question) has these
properties: it is continuous, and the action of the diagonal torus is diagonalizable with
characters `t ↦ t^χ`, which is exactly the step used in the asker's sketch.

One parameter subgroups. The one parameter subgroups of `GL_n(ℂ)` are `φ_{g,a}(t) = g · diag(t^{a₁},…,t^{aₙ}) · g⁻¹`
with `g ∈ GL_n(ℂ)`, `a ∈ ℤⁿ` (nontrivial iff `a ≠ 0`). Since
`ρ(φ_{g,a}(t)) = (ρ(g) P) · diag(t^{⟨a, χ_j⟩}) · (ρ(g) P)⁻¹`, the vectors `ρ(g) P e_j` are weight vectors of
`φ_{g,a}` of weight `⟨a, χ_j⟩ = Σᵢ aᵢ χ_j(i)`, and the components of `v` in this weight basis are the
coordinates of `P⁻¹ ρ(g⁻¹) v`. Hence `μ(v, φ_{g,a}) = - min { ⟨a, χ_j⟩ : (P⁻¹ ρ(g⁻¹) v)_j ≠ 0 }`, and
`μ(v, φ_{g,a}) > 0` says exactly that some `j` with `(P⁻¹ ρ(g⁻¹) v)_j ≠ 0` has `⟨a, χ_j⟩ < 0`.

Claim: if `μ(v, φ) > 0` for every nontrivial one parameter subgroup `φ`, then the orbit
`{ρ(g) v : g ∈ GL_n(ℂ)}` is a closed subset of `ℂ^N`. This is the stability half of the
Hilbert-Mumford criterion (Mumford; Birkes, Richardson-Slodowy, Kempf-Ness for the analytic
picture), here proved in the asker's elementary framework.
-/

namespace OMA.S_mo_458039

open Matrix

theorem main :
    ∀ (n N : ℕ) (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ →* Matrix.GeneralLinearGroup (Fin N) ℂ),
      Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
        ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) →
      ∀ (P : Matrix.GeneralLinearGroup (Fin N) ℂ) (χ : Fin N → Fin n → ℤ),
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (t : Fin n → ℂ),
          (g : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal t →
          ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
            (P : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun j => ∏ i, t i ^ χ j i) *
              ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) →
      ∀ v : Fin N → ℂ,
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (a : Fin n → ℤ), a ≠ 0 →
          ∃ j : Fin N,
            (((P⁻¹ * ρ g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
              *ᵥ v) j ≠ 0 ∧ ∑ i, a i * χ j i < 0) →
      IsClosed (Set.range (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
        ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v)) := by
  sorry

end OMA.S_mo_458039
