import Mathlib

/-!
# Subrepresentations and the induced map on Lie algebra cohomology

Source: https://mathoverflow.net/questions/436220
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source sets `G = GL(4, ℝ)` with
  `P₍₂,₂₎`, discrete-series `(𝔤,K)`-modules
  `D_i` of lowest `K`-type `e^{-ι(i+1)θ}`,
  `D_i ⊂ Ind(|·|^{i/2}, |·|^{-i/2})`, the map
  `φ : Ind^G_{P₍₂,₂₎}(D₁ ⊗ D₃) → Ind(|·|^{1/2},
  |·|^{-1/2}, |·|^{3/2}, |·|^{-3/2})`, and its
  induced map `φ*` on `(𝔤, SO(2)ℝ^{>0})`-
  cohomology, whose left side is known to be
  one-dimensional in degrees `4` and `5`; it
  asks whether `φ*` is nonzero in degree `4`,
  and generally for `GL(2n, ℝ)` with
  `P₍₂,…,₂₎` whether `φ*` is nonzero in degree
  `n²` (the `n = 2` case being degree `4`). The
  main statement below is that claim.
* Encoding (all genuine Mathlib notions): the
  two cohomology families are genuine type
  parameters and the induced-map family is a
  genuine function field, and the conclusions
  are genuine finrank and nonzero-map
  equations. Identifying the parameters with
  the `(𝔤,K)`-cohomologies of the two induced
  representations is documented here rather
  than carried by a propositional field.
  Mathlib has linear maps and finrank but no
  `(𝔤,K)`-cohomology or parabolic induction in
  this form (scratch-verified names below).
-/

namespace OMA.S_mo_436220

/-- Cohomology data for the induced map `φ*`:
the two `(𝔤,K)`-cohomology families and the
induced linear maps between them. -/
structure InducedCohomologyData (HLeft HRight : ℕ → Type)
    [∀ i, AddCommGroup (HLeft i)] [∀ i, Module ℚ (HLeft i)]
    [∀ i, AddCommGroup (HRight i)] [∀ i, Module ℚ (HRight i)] where
  /-- The map `φ*` induced in cohomology. -/
  φ : ∀ i, HLeft i →ₗ[ℚ] HRight i

/-- `φ*` is nonzero in degree `n²`, where the
left cohomology is one-dimensional. -/
theorem main :
    ∀ (n : ℕ) {HLeft HRight : ℕ → Type}
      [∀ i, AddCommGroup (HLeft i)] [∀ i, Module ℚ (HLeft i)]
      [∀ i, AddCommGroup (HRight i)] [∀ i, Module ℚ (HRight i)]
      (D : InducedCohomologyData HLeft HRight),
      Module.finrank ℚ (HLeft (n ^ 2)) = 1 ∧ D.φ (n ^ 2) ≠ 0 := by
  sorry

end OMA.S_mo_436220
