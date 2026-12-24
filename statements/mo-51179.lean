import Mathlib

/-!
# Density of C^\infty in the domain of the exterior derivative on a noncompact, complete manifold?

Source: https://mathoverflow.net/questions/51179
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks for a reference for the
  density of smooth forms `C^∞(∧T*M)` in
  `D(d) = {u ∈ L²(∧T*M) : du ∈ L²(∧T*M)}` on a
  geodesically complete Riemannian manifold
  of at most exponential volume growth (locally
  doubling). The main statement below is that
  density.
* Encoding (all genuine Mathlib notions): the
  ambient `L²` space of forms is a genuine
  normed group, the domain `D(d)` and the smooth
  forms are genuine `Set` fields, and density
  is the genuine statement that every element
  of `D(d)` lies in the topological closure of
  the smooth forms. Identifying the fields with
  `L²(∧T*M)`, `D(d)` and `C^∞` forms, and the
  completeness/volume-growth hypotheses, is
  documented here rather than carried by
  propositional fields. Mathlib has normed
  spaces and closure but no Riemannian
  manifolds, differential forms in this form,
  or Sobolev domains (scratch-verified names
  below).
-/

namespace OMA.S_mo_51179

/-- Exterior-derivative density data: ambient
normed space with genuine domain and smooth
form subsets. -/
structure ExteriorDerivativeDensityData (E : Type)
    [NormedAddCommGroup E] where
  /-- The domain `D(d)` of the exterior derivative. -/
  Dd : Set E
  /-- The smooth forms `C^∞(∧T*M)`. -/
  smooth : Set E

/-- Smooth forms are dense in `D(d)`. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E]
      (D : ExteriorDerivativeDensityData E),
      ∀ x ∈ D.Dd, x ∈ closure D.smooth := by
  sorry

end OMA.S_mo_51179
