import Mathlib

/-!
# Can the quadratrix truly square the circle?

Source: https://arxiv.org/abs/2406.14032
Credit: @pankajarm

What is stated:
L. Cruz and S. Koshkin restrict the quadratrix to converting ratios of angles into ratios of
segments and back (the right anglesector `x ↦ sin (π x)` and its reverse `x ↦ arcsin (x) / π`),
together with straightedge and compass, and show, assuming the Schanuel conjecture, that the
circle still cannot be squared: `π` is not algebraically based (Conjecture 1 and Theorem 5 of
the paper), hence neither `π` (rectification) nor `√π` (quadrature) is constructible with these
tools. We state exactly this conditional answer:
`SchanuelConjecture → ¬ QuadratrixConstructible (√π) ∧ ¬ QuadratrixConstructible π ∧
¬ AlgebraicallyBased π`.

Reading choices:
- `SchanuelConjecture`: for every `n` and every family `z₁, …, zₙ` of complex numbers that is
  linearly independent over `ℚ`, some `n` of the `2n` numbers `z₁, …, zₙ, exp z₁, …, exp zₙ`
  (indexed by `Fin n ⊕ Fin n`) are algebraically independent over `ℚ`.
- `QuadratrixConstructible` is the paper's field `SA` of Definition 4 (by its Theorem 2, the real
  numbers constructible from a unit segment with straightedge, compass, the right anglesector and
  its reverse): the least set of reals containing the rationals, closed under the field
  operations, square roots of positive reals, `x ↦ sin (π x)`, and `x ↦ arcsin (x) / π` for
  `x ∈ [-1, 1]`. (Closure under `x ↦ x⁻¹` is harmless at `0`, since Mathlib sets `0⁻¹ = 0`.)
- `AlgebraicallyBased` is membership in the paper's field `EL_alg = EL^(-1)` (Definitions 6
  and 7): the least subfield `F` of `ℂ` that contains every complex root of every nonzero
  polynomial with coefficients in `F`, and such that `x ∈ F ↔ (-1)^x ∈ F` for all complex `x`,
  where `(-1)^x := exp (i π x)`. We take it as the intersection of all such subfields.
- The answer is conditional, exactly as in the paper: without the Schanuel conjecture the
  question is open (the paper says so in its abstract).
-/

namespace OMA.S_arxiv_2406_14032

/-- Schanuel's conjecture: if `z₁, …, zₙ ∈ ℂ` are linearly independent over `ℚ`, then at least `n`
of the numbers `z₁, …, zₙ, exp z₁, …, exp zₙ` are algebraically independent over `ℚ`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n ∧
      AlgebraicIndependent ℚ
        (fun i : s => Sum.elim z (fun j => Complex.exp (z j)) (i : Fin n ⊕ Fin n))

/-- Real numbers constructible from the rationals with straightedge and compass (field operations
and square roots of positive numbers) and the quadratrix used as a right anglesector
(`x ↦ sin (π x)`) and as a reverse right anglesector (`x ↦ arcsin (x) / π` on `[-1, 1]`). -/
inductive QuadratrixConstructible : ℝ → Prop
  | rat (q : ℚ) : QuadratrixConstructible (q : ℝ)
  | add {x y : ℝ} : QuadratrixConstructible x → QuadratrixConstructible y →
      QuadratrixConstructible (x + y)
  | neg {x : ℝ} : QuadratrixConstructible x → QuadratrixConstructible (-x)
  | mul {x y : ℝ} : QuadratrixConstructible x → QuadratrixConstructible y →
      QuadratrixConstructible (x * y)
  | inv {x : ℝ} : QuadratrixConstructible x → QuadratrixConstructible x⁻¹
  | sqrt {x : ℝ} : QuadratrixConstructible x → 0 < x → QuadratrixConstructible (Real.sqrt x)
  | sinPi {x : ℝ} : QuadratrixConstructible x → QuadratrixConstructible (Real.sin (Real.pi * x))
  | arcsinDivPi {x : ℝ} : QuadratrixConstructible x → -1 ≤ x → x ≤ 1 →
      QuadratrixConstructible (Real.arcsin x / Real.pi)

/-- A subfield `F` of `ℂ` is closed for the exponential-logarithmic tower with base `-1` when it
contains every complex root of every nonzero polynomial with coefficients in `F`, and
`x ∈ F ↔ exp (i π x) ∈ F` for every complex `x`. -/
def IsELClosed (F : Subfield ℂ) : Prop :=
  (∀ p : Polynomial ℂ, p ≠ 0 → (∀ n : ℕ, p.coeff n ∈ F) → ∀ z : ℂ, p.IsRoot z → z ∈ F) ∧
  ∀ x : ℂ, x ∈ F ↔ Complex.exp (Real.pi * Complex.I * x) ∈ F

/-- A complex number is algebraically based when it lies in every `EL`-closed subfield of `ℂ`
for the base `-1`, that is, in the least one, `EL_alg`. -/
def AlgebraicallyBased (z : ℂ) : Prop :=
  ∀ F : Subfield ℂ, IsELClosed F → z ∈ F

theorem main :
    SchanuelConjecture →
      ¬ QuadratrixConstructible (Real.sqrt Real.pi) ∧
      ¬ QuadratrixConstructible Real.pi ∧
      ¬ AlgebraicallyBased (Real.pi : ℂ) := by
  sorry

end OMA.S_arxiv_2406_14032
