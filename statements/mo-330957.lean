import Mathlib

/-!
# Cubic, abelian analogue of a result of Mertens-Siegel

Source: https://mathoverflow.net/questions/330957
Credit: @chenyangsu

For a number field `K` let `h_K` be its class number, `R_K` its regulator and `D_K` its
discriminant. Mertens and Siegel proved, for quadratic fields,
`∑_{0 < ± D < X} h_{ℚ(√D)} R_{ℚ(√D)} = c X^{3/2} + O(X log X)` with constants `c > 0`.
The question: let `C_3` be the set of cyclic cubic fields. Is there an asymptotic formula for
`S(X) = ∑_{m ≤ X} ∑_{K ∈ C_3, D_K = m^2} h_K R_K`?

## Formalization

* Cyclic cubic fields up to isomorphism are the subfields `K` of `ℂ` with `[K : ℚ] = 3` and
  `K / ℚ` Galois with cyclic Galois group. A Galois extension of `ℚ` has exactly one image in `ℂ`,
  so each isomorphism class of cyclic cubic fields is counted exactly once. Number fields inside
  `ℂ` are indexed as in Mathlib's Hermite theorem `NumberField.finite_of_discr_bdd`: the subtype of
  `IntermediateField ℚ ℂ` of finite-dimensional subfields.
* `h_K = NumberField.classNumber K`, `R_K = NumberField.Units.regulator K`,
  `D_K = NumberField.discr K` (Mathlib's definitions; Mathlib's analytic class number formula
  `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` uses exactly these).
* The outer index `m` runs over the positive integers `m ≤ X`. The inner sum is a `finsum`; its
  support is finite by Hermite's theorem (`|D_K| = m^2 ≤ X^2`), so it is the genuine finite sum.
* An asymptotic formula analogous to Mertens-Siegel means `S(X) ∼ c X^2` with a constant `c > 0`.
  The exponent `2` is the analogue of `3/2`: for `K ∈ C_3` of conductor `m` the class number
  formula gives `h_K R_K = (m / 4) |L(1, χ)|^2` with `χ` a primitive cubic character of conductor
  `m`, i.e. `h_K R_K ≈ √D_K = m` (Brauer-Siegel, as recalled in the question), and Cohn (1954)
  showed that the number of `K ∈ C_3` with `D_K ≤ X^2` grows linearly in `X`.
  We state the main-term version `S(X) / X^2 → c > 0`; a power-saving error term would be a
  strengthening and is not asserted.
-/

namespace OMA.S_mo_330957

open NumberField Filter Topology

/-- A number field embedded in `ℂ`: a subfield of `ℂ` that is finite-dimensional over `ℚ`
(the index type of Mathlib's Hermite theorem `NumberField.finite_of_discr_bdd`). -/
abbrev EmbeddedNumberField : Type := {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F}

noncomputable instance (K : EmbeddedNumberField) : NumberField K.1 :=
  @NumberField.mk _ _ inferInstance K.2

/-- `K` is a cyclic cubic field: `[K : ℚ] = 3` and `K / ℚ` is Galois with cyclic Galois group. -/
def IsCyclicCubic (K : EmbeddedNumberField) : Prop :=
  Module.finrank ℚ K.1 = 3 ∧ IsGalois ℚ K.1 ∧ IsCyclic (K.1 ≃ₐ[ℚ] K.1)

/-- The product `h_K R_K` of the class number and the regulator of `K`. -/
noncomputable def hR (K : EmbeddedNumberField) : ℝ :=
  (classNumber K.1 : ℝ) * Units.regulator K.1

/-- `S(X) = ∑_{m ≤ X} ∑_{K ∈ C_3, D_K = m^2} h_K R_K`, the outer sum over integers `1 ≤ m ≤ X`. -/
noncomputable def S (X : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
    ∑ᶠ (K : EmbeddedNumberField) (_ : IsCyclicCubic K ∧ discr K.1 = (m : ℤ) ^ 2), hR K

/-- MO 330957: there is an asymptotic formula `S(X) ∼ c X^2` with a constant `c > 0`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ Tendsto (fun X : ℝ => S X / X ^ 2) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_330957
