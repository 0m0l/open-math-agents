import Mathlib

/-!
# Uniform bounded-degree Diophantine definition of $\mathbb{Z}$ in all number fields

Source: https://lefttosolve.com/p/uniform-degree-diophantine-definition-z-number-fields (the problem
statement of this community proposal; its reference https://arxiv.org/abs/2612.08971 does not pose
the question)

Fix a number field `K`. For a polynomial `f ∈ ℤ[X₁, …, Xₙ]` and a subring `R ⊆ K` with `1 ∈ R`,
define the Diophantine set
  `S_f(R) := {x₁ ∈ R : ∃ x₂, …, xₙ ∈ R such that f(x₁, …, xₙ) = 0}`.
Problem: determine whether there exists an absolute constant `d ∈ ℤ_{≥1}` such that for every number
field `K` there exist some `n = n(K)` and some polynomial `f_K ∈ ℤ[X₁, …, Xₙ]` of total degree at
most `d` with the property that for every subring `R ⊆ K` containing `1` one has
`S_{f_K}(R) = ℤ ⊆ R`. In other words: can one choose a degree bound `d` independent of `K` so that
`ℤ` is Diophantine in `K` via a single polynomial equation whose solution set over any `R ⊆ K`
(with `1 ∈ R`) has first coordinates exactly the integers?

Context (the proposal's account, with result numbers from arXiv:2612.08971 v2): Bhargava and
Burungale (Theorem A) prove that `ℤ` is a Diophantine subset of every number field, and
(Corollary 1.1(2) and Proposition 4.3) that when `K` has a real embedding there is such a polynomial
of total degree at most four. The uniform statement for all number fields, in particular totally
imaginary ones, is not established there. The paper's Remark 4.4 notes that the defining equations
cannot be chosen independently of `K`; in the question only the degree bound `d` is independent of
`K`.

Conventions:
- The source asks a yes/no question and conjectures neither answer; `main` states the affirmative
  answer (such a `d` exists), so a proof of its negation is the negative answer.
- `d` is a natural number with `1 ≤ d` (the source's `d ∈ ℤ_{≥1}`). The degree bound is non-strict,
  `f.totalDegree ≤ d`, with Mathlib's `MvPolynomial.totalDegree` (the largest total degree of a
  monomial of `f`).
- `d` is chosen before `K`; the number of variables and the polynomial are chosen after `K`, as the
  source's `n = n(K)` and `f_K`.
- `ℤ[X₁, …, Xₙ]` is `MvPolynomial (Fin (m + 1)) ℤ`: the source's `Xₖ` is `X (k - 1)`, so the first
  coordinate `x₁` is `x 0` and the source's `n` is `m + 1`. The source needs `n ≥ 1` for a first
  coordinate to exist, and every `n ≥ 1` is `m + 1` for exactly one `m : ℕ`.
- `f(x₁, …, xₙ)` is `MvPolynomial.aeval x f`, evaluation in `K` through the canonical map `ℤ → K`;
  for points with coordinates in `R` this is the same as evaluating in `R`.
- A subring of `K` containing `1` is a Mathlib `Subring K` (Mathlib's subrings contain `1` by
  definition; `R` ranges over all of them, from the image of `ℤ` up to `K` itself). `S_f(R)` is
  `diophantineSet f R`, a subset of `K`: the values `x 0` over all `x : Fin (m + 1) → K` with every
  coordinate in `R` and `f(x) = 0`; they lie in `R` automatically.
- The integers in `S_{f_K}(R) = ℤ ⊆ R` are the image of `ℤ` in `K`, `Set.range (Int.cast : ℤ → K)`.
  It is contained in every subring of `K`, so the source's `⊆ R` holds automatically and
  `S_{f_K}(R) = ℤ` is an equality of subsets of `K`.
- Number fields are `K : Type` with `[Field K] [NumberField K]` (characteristic zero and
  finite-dimensional over `ℚ`; `ℚ` itself is included). The fixed universe loses nothing: every
  number field is isomorphic to one in `Type` (for example `AdjoinRoot p` for the minimal polynomial
  `p` over `ℚ` of a primitive element), and the property asked of `K` is invariant under ring
  isomorphisms, which carry subrings to subrings, fix the integers and commute with evaluating
  polynomials with integer coefficients.

Not stated here: the known results quoted as context (Theorem A of arXiv:2612.08971 and the
degree-four definition for number fields with a real embedding).

Credit: @cenyejinxi
-/

namespace OMA.S_uniform_degree_diophantine_definition_z_number_fields

/-- The Diophantine set `S_f(R) = {x₁ ∈ R : ∃ x₂, …, xₙ ∈ R, f(x₁, …, xₙ) = 0}` of a polynomial
`f ∈ ℤ[X₁, …, Xₙ]` (variables indexed by `Fin (m + 1)`, the first coordinate being `x 0`) and a
subring `R` of `K`, as a subset of `K`. -/
def diophantineSet {K : Type*} [Field K] {m : ℕ} (f : MvPolynomial (Fin (m + 1)) ℤ)
    (R : Subring K) : Set K :=
  {a | ∃ x : Fin (m + 1) → K, (∀ i, x i ∈ R) ∧ x 0 = a ∧ MvPolynomial.aeval x f = 0}

theorem main :
    ∃ d : ℕ, 1 ≤ d ∧
      ∀ (K : Type) [Field K] [NumberField K],
        ∃ (m : ℕ) (f : MvPolynomial (Fin (m + 1)) ℤ), f.totalDegree ≤ d ∧
          ∀ R : Subring K, diophantineSet f R = Set.range (Int.cast : ℤ → K) := by
  sorry

end OMA.S_uniform_degree_diophantine_definition_z_number_fields
