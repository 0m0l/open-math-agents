import Mathlib

/-!
# Elementary proof of an inequality for the Radon-Hurwitz numbers

Source: https://mathoverflow.net/questions/381253
Credit: @huddster2000

The source defines the Radon-Hurwitz number `ρ(n)` as the maximal dimension of a subspace `W` of
the real vector space of `n × n` matrices with `W ⊆ GL_n(ℝ) ∪ {0}`, and asks whether the
inequality `ρ(16n) ≤ ρ(n) + 8` has an elementary proof (one not relying on K-theory).

What is stated: the inequality itself, for every `n ≥ 1`. The request for an elementary proof is a
condition on the method and is not expressible as a Lean statement; any Lean proof of `main` is in
particular a proof of the inequality. The source notes that the general formula for `ρ(n)` gives
`ρ(16n) = ρ(n) + 8`, so the inequality is a known theorem (via Adams' theorem).

Not stated: the open-ended modified question added in the edit (which elementary upper bounds on
the symmetric analogue `ρ_H(n)` exist), which has no single precise claim.

Conventions:
* `W ⊆ GL_n(ℝ) ∪ {0}` is read as: every nonzero matrix in `W` has nonzero determinant.
* `ρ(n)` is the supremum of the dimensions of such subspaces; the set of dimensions is nonempty
  (the zero subspace) and bounded by `n ^ 2`, so this supremum is a maximum.
* `n` ranges over positive integers.
-/

namespace OMA.S_mo_381253

/-- `W` is contained in `GL_n(ℝ) ∪ {0}`: every nonzero matrix of `W` is invertible. -/
def Nonsingular (n : ℕ) (W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ A ∈ W, A ≠ 0 → A.det ≠ 0

/-- The Radon-Hurwitz number `ρ(n)` as defined in the source. -/
noncomputable def rho (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ), Nonsingular n W ∧
    Module.finrank ℝ W = d}

/-- The inequality `ρ(16n) ≤ ρ(n) + 8` of mo-381253. -/
theorem main : ∀ n : ℕ, 1 ≤ n → rho (16 * n) ≤ rho n + 8 := by
  sorry

end OMA.S_mo_381253
