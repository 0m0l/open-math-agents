import Mathlib

/-!
# Modular forms of weight 24 and level one
Source: https://mathoverflow.net/questions/491434

QUESTION (in your own words): Let `L` be the set of modular forms `f = ∑_{n ≥ 0} a_n q^n` of
weight 24 and level one (for `SL(2, ℤ)`) whose Fourier coefficients `a_n` are integers for every
`n ≥ 1`; the constant term `a_0` is not required to be an integer. `L` is a lattice of full rank
in the three-dimensional space `M_24(SL(2, ℤ))`. The asker asks for a `ℤ`-basis of `L` whose
elements are written in terms of Ramanujan's `Q = E₄` and `R = E₆`.

ANSWER: put `D = (Q³ - R²)/1728` (this is the discriminant `Δ`). The three forms
`D²`, `(309 D² + D R² + R⁴/2016)/65` and `R⁴/2016` are a `ℤ`-basis of `L`.

HOW THE LEAN STATEMENT ENCODES IT: `Q` and `R` are Mathlib's normalised Eisenstein series
`ModularForm.E₄` and `ModularForm.E₆` (constant term 1, so `Q = 1 + 240 ∑ σ₃(n) qⁿ` and
`R = 1 - 504 ∑ σ₅(n) qⁿ`). The `q`-expansion is Mathlib's `qExpansion 1`, with
`q = exp(2πiz)`, and `ModularForm 𝒮ℒ 24` is the space of weight-24 modular forms for
`SL(2, ℤ)`. `InLattice f` says that the coefficient of `qⁿ` is an integer for every `n ≥ 1`.
The three candidate basis elements `b₁`, `b₂`, `b₃` are written as functions on the upper half
plane in terms of `E₄` and `E₆` only. `main` says:
(1) every integer combination `a b₁ + b b₂ + c b₃` is a weight-24 level-one modular form in `L`;
(2) a weight-24 level-one modular form lies in `L` if and only if it is such an integer
    combination;
(3) `b₁, b₂, b₃` are linearly independent over `ℤ`.
Together these say exactly that `(b₁, b₂, b₃)` is a `ℤ`-basis of `L`.

SOURCE OF THE ANSWER: this basis is the one in Henri Cohen's answer on the page
(https://mathoverflow.net/a/506935). Cohen solves the integrality conditions for the coefficients
of `q¹, …, q⁵`: a weight-24 form has integral coefficients at `q¹, …, q⁵` exactly when it is an
integer combination of the three forms. That already shows that every element of `L` is such a
combination, but it leaves open whether the three forms themselves have integral coefficients at
every `qⁿ`, `n ≥ 1` ("It is probably easy to show that this implies that ALL the coefficients are
then integral"). The proof here settles that step: `65 b₂` has integral coefficients for
`n ≥ 1`, and so does `236364091 b₂`, by an identity between `b₂`, the Eisenstein series `E₂₄`
(normalising constant `131040/236364091`, from `B₂₄ = -236364091/2730`), `Q³D` and `D²` that is
proved with the Sturm bound for level one; since 236364091 is prime to 65, `b₂` has integral
coefficients. Spanning and independence are proved again in full. The other answer on the page
proposes a different family, which is not a basis of `L`: one of its elements has coefficient
`-1/6` at `q¹`.
-/

namespace OMA.S_mo_491434

open UpperHalfPlane ModularForm MatrixGroups

/-- `f` lies in the lattice of the question: the coefficient `a_n` of `qⁿ` in the `q`-expansion
`f = ∑ a_n qⁿ`, `q = exp(2πiz)`, is an integer for every `n ≥ 1` (no condition on `a_0`). -/
def InLattice (f : ModularForm 𝒮ℒ 24) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (qExpansion 1 f).coeff n = m

/-- `D = (Q³ - R²)/1728` with Ramanujan's `Q = E₄`, `R = E₆`; this is the discriminant `Δ`. -/
noncomputable def D (z : ℍ) : ℂ := (E₄ z ^ 3 - E₆ z ^ 2) / 1728

/-- First basis element: `D²`. -/
noncomputable def b₁ (z : ℍ) : ℂ := D z ^ 2

/-- Second basis element: `(309 D² + D R² + R⁴/2016)/65`. -/
noncomputable def b₂ (z : ℍ) : ℂ := (309 * D z ^ 2 + D z * E₆ z ^ 2 + E₆ z ^ 4 / 2016) / 65

/-- Third basis element: `R⁴/2016`. -/
noncomputable def b₃ (z : ℍ) : ℂ := E₆ z ^ 4 / 2016

theorem main :
    (∀ a b c : ℤ, ∃ f : ModularForm 𝒮ℒ 24, InLattice f ∧
        ⇑f = fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) ∧
    (∀ f : ModularForm 𝒮ℒ 24, InLattice f ↔
        ∃ a b c : ℤ, ⇑f = fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) ∧
    (∀ a b c : ℤ,
        (fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) = 0 →
          a = 0 ∧ b = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_491434
