import Mathlib

/-!
# Normal singularities homeomorphic to a smooth space

Source: https://mathoverflow.net/questions/374712

We exhibit the Brieskorn threefold hypersurface

  X = {(z_0, z_1, z_2, z_3) in C^4 : z_0^2 + z_1^2 + z_2^2 + z_3^3 = 0}

with singular point at the origin 0 in X:
1. The defining polynomial P = X_0^2 + X_1^2 + X_2^2 + X_3^3 in C[X_0, X_1, X_2, X_3] is
   irreducible, its coordinate ring A = C[X_0, X_1, X_2, X_3] / (P) is an integrally closed
   domain, and every localization A_p at a prime ideal p is integrally closed (so X is a normal
   complex hypersurface).
2. The origin 0 is an isolated singular point of X: the partial derivatives of P vanish at
   p in X if and only if p = 0; the Zariski cotangent space m / m^2 of A at 0 has complex
   dimension 4 (strictly greater than dim X = 3); and for every d in N, no neighborhood of 0
   in X admits a complex-differentiable local parametrization from C^d with a
   complex-differentiable local section at 0 (in particular, no neighborhood of 0 in X is
   biholomorphic to an open subset of C^d).
3. X (with the subspace topology from C^4) is globally homeomorphic to the smooth complex
   manifold C^3 via an explicit homeomorphism sending 0 to 0.
-/

namespace OMA.S_mo_374712

/-- The defining Brieskorn polynomial `X_0^2 + X_1^2 + X_2^2 + X_3^3` in `C[X_0, X_1, X_2, X_3]`. -/
noncomputable def brieskornPoly : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3

/-- The coordinate ring `C[X_0, X_1, X_2, X_3] / (X_0^2 + X_1^2 + X_2^2 + X_3^3)`. -/
abbrev coordRing : Type :=
  MvPolynomial (Fin 4) ℂ ⧸ Ideal.span ({brieskornPoly} : Set (MvPolynomial (Fin 4) ℂ))

/-- Evaluation at the origin `0 in C^4` as a ring homomorphism on `coordRing`. -/
noncomputable def evalZeroHom : coordRing →+* ℂ :=
  Ideal.Quotient.lift (Ideal.span ({brieskornPoly} : Set (MvPolynomial (Fin 4) ℂ)))
    (MvPolynomial.eval (0 : Fin 4 → ℂ)) (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      simp [brieskornPoly])

/-- The maximal ideal of the origin `0` in `coordRing`. -/
noncomputable def originIdeal : Ideal coordRing :=
  RingHom.ker evalZeroHom

/-- The complex hypersurface `X = {p in C^4 : p_0^2 + p_1^2 + p_2^2 + p_3^3 = 0}`. -/
def varietySet : Set (Fin 4 → ℂ) :=
  {p | MvPolynomial.eval p brieskornPoly = 0}

/-- The topological space `X` with the subspace topology inherited from `C^4`. -/
abbrev Variety : Type :=
  {p : Fin 4 → ℂ // p ∈ varietySet}

/-- The singular point `0` of `X`. -/
def origin : Variety :=
  ⟨0, by simp [varietySet, brieskornPoly]⟩

theorem main :
    Irreducible brieskornPoly ∧
    IsDomain coordRing ∧
    IsIntegrallyClosed coordRing ∧
    (∀ (p : Ideal coordRing) [p.IsPrime], IsIntegrallyClosed (Localization.AtPrime p)) ∧
    (∀ p : Fin 4 → ℂ, p ∈ varietySet →
      ((∀ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i brieskornPoly) = 0) ↔ p = 0)) ∧
    Module.finrank ℂ originIdeal.Cotangent = 4 ∧
    (∀ (d : ℕ) (U : Set (Fin d → ℂ)) (V : Set (Fin 4 → ℂ))
      (f : (Fin d → ℂ) → (Fin 4 → ℂ)) (g : (Fin 4 → ℂ) → (Fin d → ℂ)),
      U ∈ nhds (0 : Fin d → ℂ) → V ∈ nhds (0 : Fin 4 → ℂ) →
      f 0 = 0 → g 0 = 0 →
      DifferentiableAt ℂ f 0 → DifferentiableAt ℂ g 0 →
      (∀ u ∈ U, f u ∈ varietySet) →
      (∀ p ∈ V, p ∈ varietySet → f (g p) = p) → False) ∧
    (∃ e : Variety ≃ₜ (Fin 3 → ℂ), e origin = 0) := by
  sorry

end OMA.S_mo_374712
