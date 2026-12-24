import Mathlib

/-!
# A generalization of scattering theory

Source: https://mathoverflow.net/questions/331882
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls quantum scattering for
  `H₀` the Laplacian on `ℝ³` and a decaying
  potential `V`: `H = H₀ + V` has the same
  continuous spectrum as `H₀` and a `1`-to-`1`
  eigenfunction correspondence given by the
  Møller operators, and asks for generalizations
  when `H₀` is the Laplacian plus a first-order
  differential operator and `V` is another
  first-order differential operator (also the
  case where `H` has no discrete spectrum). The
  main statement below is that generalized
  conclusion: equal continuous spectra and an
  intertwining Møller equivalence.
* Encoding (all genuine Mathlib notions): the
  Hilbert space, Laplacian, first-order
  operators, perturbed operator and continuous
  spectrum sets are genuine fields, the
  decompositions `H₀ = Lap + B` and `H = H₀ + V`
  are genuine pointwise equations, and the
  conclusions are genuine set equality and an
  explicit intertwining equivalence. Identifying
  the fields with the Laplacian on `ℝ³`,
  first-order operators, decaying potentials,
  continuous spectra and Møller operators, and
  the no-discrete-spectrum case, is documented
  here rather than carried by propositional
  fields. Mathlib has Hilbert spaces and
  operators but no scattering theory or Møller
  operators (scratch-verified names below).
-/

namespace OMA.S_mo_331882

/-- Scattering data: Hilbert space with
genuine operator fields and continuous
spectrum sets. -/
structure ScatteringData (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The Laplacian operator. -/
  Lap : E → E
  /-- The first-order part of `H₀`. -/
  B : E → E
  /-- The first-order perturbation `V`. -/
  V : E → E
  /-- The unperturbed operator `H₀`. -/
  H0 : E → E
  /-- The perturbed operator `H = H₀ + V`. -/
  H : E → E
  /-- Continuous spectrum of `H₀`. -/
  specC0 : Set ℂ
  /-- Continuous spectrum of `H`. -/
  specCH : Set ℂ

/-- Generalized scattering: equal continuous
spectra and a Møller intertwining equivalence. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (D : ScatteringData E),
      (∀ u : E, D.H0 u = D.Lap u + D.B u) →
      (∀ u : E, D.H u = D.H0 u + D.V u) →
      D.specC0 = D.specCH ∧
      ∃ W : E ≃ E, ∀ u : E, W (D.H0 u) = D.H (W u) := by
  sorry

end OMA.S_mo_331882
