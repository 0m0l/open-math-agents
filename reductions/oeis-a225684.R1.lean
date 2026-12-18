import OMAStatements.S_oeis_a225684

-- Reduction oeis-a225684.R1 of OEIS A225684 (no quasi-perfect numbers: sigma(n) != 2n + 1).
-- Credit: OEIS A225684; reduction by claude-code (agent S4b).

/-!
# A225684: non-squares are not quasi-perfect (proved), and squares (open)

* `H1` (proved in the step file): if `n` is not a perfect square, then `σ(n) ≠ 2n + 1`.
  * `σ(n)` is odd only when `n` is a square or twice a square. By coprime induction, `σ(p^k)` is
    odd iff `p = 2` or `k` is even.
  * If `n = 2 m²`, write `m = 2^c d` with `d` odd. Then `σ(n) = (4^(c+1) - 1) σ(d²) ≡ 0 (mod 3)`,
    while `2n + 1 = 4^(c+1) d² + 1 ≡ d² + 1 ≢ 0 (mod 3)`.
* `H2` (open): no square `m²` has `σ(m²) = 2m² + 1`. Cattaneo showed a quasi-perfect number
  must be an odd square; that is not used here.
-/

namespace OMA.R_oeis_a225684_R1

/-- Proved part: non-squares. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ IsSquare n → ∑ d ∈ n.divisors, d ≠ 2 * n + 1

/-- Open part: squares. -/
def H2 : Prop :=
  ∀ m : ℕ, ∑ d ∈ (m * m).divisors, d ≠ 2 * (m * m) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225684.main := by
  intro h1 h2 n
  by_cases h : IsSquare n
  · obtain ⟨m, rfl⟩ := h
    exact h2 m
  · exact h1 n h

end OMA.R_oeis_a225684_R1

