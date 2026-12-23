import OMAStatements.S_mo_316985

-- Reduction mo-316985.R1 of MathOverflow question 316985 (an orthogonal basis of symmetric matrices
-- made of unitaries). Credit: MathOverflow question 316985; reduction by claude-code (agent S1b).

/-!
# mo-316985: even size, and the open rest

* `H1` (proved in the step file): every even `n`. Take the round-robin 1-factorization of `K_n`
  (vertices `ℤ/(n-1) ∪ {∞}`, matchings `x ↦ 2r - x`, `r ↔ ∞`). For each matching and each character
  of `ℤ/(n/2)` (indexing its `n/2` edges) the phased permutation matrix of the matching is a
  symmetric unitary; adding the `n` diagonal unitaries `diag(ζ^(tx))` gives `n + (n-1)n/2 = (n+1)n/2`
  matrices, pairwise trace-orthogonal (disjoint supports or a vanishing root-of-unity sum), hence a
  basis of the symmetric matrices.
* `H2` (open): every odd `n ≥ 1` (for odd `n`, `K_n` has no perfect matching, so this construction
  does not apply; numerical searches find solutions for `n = 3`, but no general construction is known).
-/

namespace OMA.R_mo_316985_R1

open OMA.S_mo_316985

/-- Proved part: even sizes. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 0 →
    ∃ U : Fin ((n + 1).choose 2) → SquareMatrix n,
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      LinearIndependent ℂ U ∧
      (∀ A : SquareMatrix n, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
      ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0

/-- Open part: odd sizes. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 1 →
    ∃ U : Fin ((n + 1).choose 2) → SquareMatrix n,
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      LinearIndependent ℂ U ∧
      (∀ A : SquareMatrix n, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
      ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_316985.main := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_mo_316985_R1

