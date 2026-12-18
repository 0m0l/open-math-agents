import Mathlib

/-!
# Extensions of the Nekrasov–Okounkov formula (factorization of the Plancherel expectation)

Source: https://mathoverflow.net/questions/384591

Let `λ` be an integer partition of size `|λ| = n` (represented as a `YoungDiagram` with `λ.card = n`).
For each box `b ∈ λ`, let `h(b)` denote the hook length of `b` in `λ`, and let `dim(λ)` denote the
number of saturated chains `∅ = λ^{(0)} ⋖ λ^{(1)} ⋖ ⋯ ⋖ λ^{(n)} = λ` in Young's lattice `YoungDiagram`
(equivalently, the number of standard Young tableaux of shape `λ`, or the dimension of the
corresponding irreducible representation of the symmetric group `S_n`).

In connection with the Nekrasov–Okounkov formula

  `∑_{λ} z^{|λ|} ∏_{b ∈ λ} (1 - t / h(b)^2) = ∑_{n ≥ 0} (z^n / n!) ⟨H_t⟩_{P, n} = ∏_{k ≥ 1} (1 - z^k)^{t - 1}`,

Question 1 of MathOverflow 384591 considers the Plancherel expectation value of the `t`-statistic
`H_t(λ) = ∏_{b ∈ λ} (h(b)^2 - t)` with respect to the Plancherel measure `μ_P^{(n)}(λ) = dim(λ)^2 / n!`:

  `⟨H_t⟩_{P, n} = ∑_{|λ| = n} (dim(λ)^2 / n!) ∏_{b ∈ λ} (h(b)^2 - t) ∈ ℚ[t]`,

and asks whether there is a nice formula describing how `⟨H_t⟩_{P, n}` factorizes as a polynomial in `t`,
and whether it should factorize nicely.

For `1 ≤ n ≤ 4`, `⟨H_t⟩_{P, n}` splits completely into linear factors over `ℚ` (with positive integer
roots), and for `1 ≤ n ≤ 9` it still splits completely into linear factors over `ℝ` (all roots are real).
`theorem main` states the natural conjecture that `⟨H_t⟩_{P, n}` splits completely into linear factors
over `ℝ` for every `n ≥ 1`. (A disproof refutes both real-rootedness and, a fortiori, complete
factorization into linear factors over `ℚ`.)
-/

namespace OMA.S_mo_384591

/-- The hook length `h(b)` of a cell `b` in a Young diagram `μ`: the number of cells in `μ`
that lie weakly to the right of `b` in the same row or weakly below `b` in the same column. -/
def hookLength (μ : YoungDiagram) (b : ℕ × ℕ) : ℕ :=
  (μ.cells.filter fun c => (c.1 = b.1 ∧ b.2 ≤ c.2) ∨ (c.2 = b.2 ∧ b.1 ≤ c.1)).card

/-- A saturated chain `∅ = λ^{(0)} ⋖ λ^{(1)} ⋖ ⋯ ⋖ λ^{(n)} = μ` in Young's lattice from the
empty Young diagram `⊥` to `μ`, where `n = μ.card`. -/
def SaturatedChain (μ : YoungDiagram) : Type :=
  {c : Fin (μ.card + 1) → YoungDiagram //
    c 0 = ⊥ ∧
    c (Fin.last μ.card) = μ ∧
    ∀ k : Fin μ.card, c k.castSucc ⋖ c k.succ}

/-- The dimension `dim(μ)` of a Young diagram `μ`: the number of saturated chains in Young's
lattice from `⊥` to `μ`. -/
noncomputable def dim (μ : YoungDiagram) : ℕ :=
  Nat.card (SaturatedChain μ)

/-- The hook-length polynomial `H_t(μ) = ∏_{b ∈ μ} (h(b)^2 - t) ∈ ℚ[X]`. -/
noncomputable def hookPoly (μ : YoungDiagram) : Polynomial ℚ :=
  ∏ b ∈ μ.cells, (Polynomial.C ((hookLength μ b : ℚ) ^ 2) - Polynomial.X)

/-- The Plancherel expectation polynomial
`⟨H_t⟩_{P, n} = ∑_{|λ| = n} (dim(λ)^2 / n!) ∏_{b ∈ λ} (h(b)^2 - t) ∈ ℚ[X]`. -/
noncomputable def plancherelExpectation (n : ℕ) : Polynomial ℚ :=
  ∑ᶠ μ : {μ : YoungDiagram // μ.card = n},
    Polynomial.C (((dim μ.1 : ℚ) ^ 2) / (Nat.factorial n : ℚ)) * hookPoly μ.1

/-- Conjecture (Question 1 of MO 384591): for every `n ≥ 1`, the Plancherel expectation polynomial
`⟨H_t⟩_{P, n}` splits completely into linear factors over `ℝ`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((plancherelExpectation n).map (algebraMap ℚ ℝ)).Splits := by
  sorry

end OMA.S_mo_384591
