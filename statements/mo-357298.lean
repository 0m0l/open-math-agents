import Mathlib

/-!
# Cwikel–Lieb–Rosenbljum inequality including zero resonances

Source: https://mathoverflow.net/questions/357298
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

The CLR inequality (taken as known by the asker): for `n ≥ 3` and every potential `V : ℝⁿ → ℝ`,
`#(eigenvalues ≤ 0 of -Δ + V, with multiplicity) ≤ L_n ∫ V₋^{n/2}` with an optimal constant `L_n`.
Asked: does the same inequality hold, for some optimal constant `L̃_n`, when the left side also counts the zero-energy
resonances; and what bounds can be proved for `L̃_n`?

## The formal answer (`main`)

For every `n ≥ 3` and every real constant `C`: the CLR inequality with constant `C` holds for all potentials if and
only if the resonance-including inequality with the same constant `C` holds for all potentials. So the two inequalities
have exactly the same admissible constants: the resonance-including inequality is true precisely because (and with
exactly the constants with which) CLR is true, and its optimal constant is `L̃_n = L_n`; every bound on `L_n` is a bound
on `L̃_n`. (That some finite `C` works, i.e. CLR itself, is the classical theorem of Cwikel, Lieb and Rozenblum, which
the question takes as its premise.)

## Encoding

* `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure; `n ≥ 3` (CLR is false for `n = 1, 2`).
* Real-valued functions: `V` is real, so complex conjugation commutes with `-Δ + V` and real and complex
  multiplicities agree.
* `2* = 2n/(n-2) = 2 + 4/(n-2)` (`sobExp`). An element of `Amb n = L^{2*} × L²(ℝⁿ; (ℝⁿ)*)` is a pair `(ψ, ∇ψ)`.
* `homSobolev n` is `Ḣ¹(ℝⁿ)`: the closure of the graphs `(φ, ∇φ)` of test functions `φ ∈ C_c^∞(ℝⁿ)` in
  `L^{2*} × L²` (the completion of `C_c^∞` for `‖∇φ‖₂`, realised inside `L^{2*}` by Sobolev). Its elements with
  `ψ ∈ L²` are exactly `H¹(ℝⁿ)`.
* `qForm n V (ψ, ∇ψ) = ‖∇ψ‖₂² + ∫ V ψ²`, the quadratic form of `-Δ + V`; the form domain requires `V ψ² ∈ L¹`.
* `countEig n V`: the largest dimension of a subspace of the `L²` form domain (`ψ ∈ H¹`, `V ψ² ∈ L¹`) on which
  `qForm ≤ 0`. By the min-max principle (Glazman's lemma) this is the rank of the spectral projection
  `1_{(-∞,0]}(-Δ + V)`, i.e. the number of eigenvalues `≤ 0` counted with multiplicity (`⊤` if infinite).
* `countEigRes n V`: the same supremum over subspaces of the `Ḣ¹` form domain (no `ψ ∈ L²` requirement). By the
  Birman–Schwinger principle in `Ḣ¹` this is `#(negative eigenvalues) + dim {ψ ∈ Ḣ¹ : (-Δ + V) ψ = 0}`, i.e. the
  number of eigenvalues `≤ 0` plus the number of zero-energy resonances (solutions of `(-Δ + V) ψ = 0` with
  `ψ ∈ L^{2*}`, `∇ψ ∈ L²`, `ψ ∉ L²`; in dimension 3 they behave like `c/|x|`, in dimension 4 like `c/|x|²`), with
  multiplicity.
* Potentials: measurable `V` with `V₋^{n/2} ∈ L¹`, `V₋ = max (-V) 0` (otherwise the right side is `+∞`).
  Counts live in `ℕ∞ ⊆ ℝ≥0∞`, so an infinite count never satisfies a finite bound.
-/

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace OMA.S_mo_357298

/-- Euclidean space `ℝⁿ` (with Lebesgue measure `volume`). -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The Sobolev exponent `2* = 2n/(n-2) = 2 + 4/(n-2)` (used for `n ≥ 3`). -/
noncomputable def sobExp (n : ℕ) : ℝ≥0 := 2 + 4 / ((n : ℝ≥0) - 2)

instance (n : ℕ) : Fact (1 ≤ ((sobExp n : ℝ≥0) : ℝ≥0∞)) :=
  ⟨ENNReal.one_le_coe_iff.mpr (le_add_right one_le_two)⟩

/-- The ambient space `L^{2*}(ℝⁿ) × L²(ℝⁿ; (ℝⁿ)*)` of pairs `(ψ, ∇ψ)`. -/
abbrev Amb (n : ℕ) : Type :=
  Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n)) × Lp (Rn n →L[ℝ] ℝ) 2 (volume : Measure (Rn n))

/-- Graphs `(φ, ∇φ)` of test functions `φ ∈ C_c^∞(ℝⁿ)`. -/
def testGraphs (n : ℕ) : Set (Amb n) :=
  {w | ∃ φ : Rn n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (w.1 : Rn n → ℝ) =ᵐ[volume] φ ∧ (w.2 : Rn n → (Rn n →L[ℝ] ℝ)) =ᵐ[volume] fderiv ℝ φ}

/-- The homogeneous Sobolev space `Ḣ¹(ℝⁿ)`, as pairs `(ψ, ∇ψ)`: the closure of the test-function graphs
in `L^{2*} × L²`. -/
def homSobolev (n : ℕ) : Set (Amb n) := closure (testGraphs n)

/-- The quadratic form `‖∇ψ‖₂² + ∫ V ψ²` of the Schrödinger operator `-Δ + V`. -/
noncomputable def qForm (n : ℕ) (V : Rn n → ℝ) (w : Amb n) : ℝ :=
  ‖w.2‖ ^ 2 + ∫ x, V x * (w.1 x) ^ 2

/-- Number of eigenvalues `≤ 0` of `-Δ + V` in `L²(ℝⁿ)`, counted with multiplicity (min-max principle): the largest
dimension of a subspace of the form domain `{ψ ∈ H¹ : V ψ² ∈ L¹}` on which the quadratic form is `≤ 0`. -/
noncomputable def countEig (n : ℕ) (V : Rn n → ℝ) : ℕ∞ :=
  ⨆ (W : Submodule ℝ (Amb n)) (_ : FiniteDimensional ℝ W) (_ : (W : Set (Amb n)) ⊆ homSobolev n)
    (_ : ∀ w ∈ W, MemLp (w.1 : Rn n → ℝ) 2 ∧ Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0),
    (Module.finrank ℝ W : ℕ∞)

/-- Number of eigenvalues `≤ 0` plus zero-energy resonances of `-Δ + V`, counted with multiplicity: the largest
dimension of a subspace of the `Ḣ¹` form domain `{ψ ∈ Ḣ¹ : V ψ² ∈ L¹}` on which the quadratic form is `≤ 0`. -/
noncomputable def countEigRes (n : ℕ) (V : Rn n → ℝ) : ℕ∞ :=
  ⨆ (W : Submodule ℝ (Amb n)) (_ : FiniteDimensional ℝ W) (_ : (W : Set (Amb n)) ⊆ homSobolev n)
    (_ : ∀ w ∈ W, Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0),
    (Module.finrank ℝ W : ℕ∞)

/-- For `n ≥ 3`, a constant `C` is admissible in the CLR inequality (counting eigenvalues `≤ 0`) if and only if it is
admissible in the inequality that also counts zero-energy resonances: `L̃_n = L_n`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ C : ℝ,
    (∀ V : Rn n → ℝ, Measurable V → Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)) →
      (countEig n V : ℝ≥0∞) ≤ ENNReal.ofReal (C * ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2))) ↔
    (∀ V : Rn n → ℝ, Measurable V → Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)) →
      (countEigRes n V : ℝ≥0∞) ≤ ENNReal.ofReal (C * ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2))) := by
  sorry

end OMA.S_mo_357298
