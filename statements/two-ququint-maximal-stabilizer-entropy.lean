import Mathlib

/-!
# Exact maximum stabilizer Rényi entropy of two ququints

Source: https://arxiv.org/abs/2607.07197v1
Credit: @cgaray

Let `F = ℤ/5ℤ` and `ω = e^{2πi/5}`. A pure state of two five-level systems is a function
`ψ : F² → ℂ` with `∑ₓ |ψ(x)|² = 1`. The stabilizer purity is
  `P(ψ) = (1/25) ∑_{u,v ∈ F²} |∑_{x ∈ F²} conj(ψ(x+u)) ω^{v·x} ψ(x)|⁴`,
with the dot product and addition taken modulo five, and the order-two stabilizer Rényi entropy
is `-log P(ψ)`. The question: does `P(ψ) ≥ 49/625` hold for every normalized `ψ` (equivalently,
is the entropy at most `log(625/49)`)? It is stated as the affirmative claim; a normalized state
with strictly smaller purity disproves it. Knipfer, Roman, Matcheva and Matchev (arXiv
2607.07197, Eq. (59), Section IV.1 and Table 2) conjecture `ln(d⁴/(2d² - 1))` as the maximal
magic of two qudits of prime dimension `d`, which is `ln(625/49)` for `d = 5`.

Conventions: `F²` is `Fin 2 → ZMod 5`, `v · x = ∑ᵢ vᵢ xᵢ` in `ZMod 5`, and `ω^{v·x}` uses the
representative `(v · x).val ∈ {0, …, 4}` (well defined since `ω⁵ = 1`).
-/

namespace OMA.S_two_ququint_maximal_stabilizer_entropy

/-- `F² = (ℤ/5ℤ)²`. -/
abbrev F2 := Fin 2 → ZMod 5

/-- `ω = e^{2πi/5}`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The dot product `v · x` modulo five. -/
def dot (v x : F2) : ZMod 5 := ∑ i, v i * x i

/-- A normalized pure state: `∑ₓ |ψ(x)|² = 1`. -/
def IsNormalized (ψ : F2 → ℂ) : Prop := ∑ x, ‖ψ x‖ ^ 2 = 1

/-- The stabilizer purity
`P(ψ) = (1/25) ∑_{u,v} |∑ₓ conj(ψ(x+u)) ω^{v·x} ψ(x)|⁴`. -/
noncomputable def purity (ψ : F2 → ℂ) : ℝ :=
  (1 / 25) * ∑ u : F2, ∑ v : F2,
    ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4

/-- Every normalized two-ququint pure state has stabilizer purity at least `49/625`. -/
theorem main : ∀ ψ : F2 → ℂ, IsNormalized ψ → (49 / 625 : ℝ) ≤ purity ψ := by
  sorry

end OMA.S_two_ququint_maximal_stabilizer_entropy
