import Mathlib

/-!
# Algebraic adjoint of the elliptic Darboux operator

Pavel Etingof, Edward Frenkel and David Kazhdan,
*An analytic version of the Langlands correspondence for complex curves*,
Proposition 9.3.
https://arxiv.org/abs/1908.09677

In the flat elliptic coordinate, the Darboux potential is the sum of four
translates of the Weierstrass function at the half-periods. We express the
algebraic adjoint off the poles by its action on test functions in that
coordinate, together with the induced change from twist s to twist −2−s.
-/

namespace OMA.S_arxiv_1908_09677

noncomputable section

def halfPeriod (L : PeriodPair) (p : Fin 4) : ℂ :=
  ![0, L.ω₁ / 2, L.ω₂ / 2, (L.ω₁ + L.ω₂) / 2] p

def twist (a : Fin 4 → ℂ) : ℂ :=
  (∑ p, a p) / 2 - 1

def potential (L : PeriodPair) (a : Fin 4 → ℂ) (u : ℂ) : ℂ :=
  ∑ p, (1 / 4 - a p ^ 2) * L.weierstrassP (u - halfPeriod L p)

def darboux (L : PeriodPair) (a : Fin 4 → ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  deriv (deriv f) u + potential L a u * f u

def algebraicAdjoint (b v f : ℂ → ℂ) (u : ℂ) : ℂ :=
  deriv (deriv f) u - deriv (fun z => b z * f z) u + v u * f u

theorem main : ∀ (L : PeriodPair) (a : Fin 4 → ℂ),
    twist (-a) = -2 - twist a ∧
    ∀ (f : ℂ → ℂ) (u : ℂ), (∀ p, u - halfPeriod L p ∉ L.lattice) →
      algebraicAdjoint (fun _ => 0) (potential L a) f u = darboux L (-a) f u := by
  sorry

end

end OMA.S_arxiv_1908_09677
