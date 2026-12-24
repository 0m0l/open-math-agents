import Mathlib

/-!
# Statistical-query complexity of sparse halfspaces

Source: https://vaclavrozhon.github.io/TCS500/
Reference: V. Feldman, "Open Problem: The Statistical Query Complexity of Learning Sparse
Halfspaces", COLT 2014 (PMLR 35:1283–1289), https://proceedings.mlr.press/v35/feldman14c.html
Credit: @sbkoth

Open problem (TCS-0694, Feldman's problem): is the distribution-independent statistical-query
dimension `SQ-DIM` of `r`-sparse halfspaces on `{0, 1}^n`, at correlation threshold
`τ = 1 / (C * (r * log n)^a)`, bounded by `C * n^b` for some constants `a, b, C > 0`
independent of `r` and `n`?

Conventions:
* Concepts are `±1`-valued functions `(Fin n → Bool) → ℝ`.
* A function is an `r`-sparse halfspace (`IsSparseHalfspace r f`) if it equals
  `if θ ≤ ∑ i, w i * (if x i then 1 else 0) then 1 else -1` for some threshold `θ : ℝ` and
  weight vector `w : Fin n → ℝ` with at most `r` nonzero coordinates. (On finite `{0, 1}^n`,
  strict vs. non-strict threshold and `{0, 1}^n` vs. `{±1}^n` define the exact same concept
  class.)
* Correlation is measured under an arbitrary probability distribution `D` on `{0, 1}^n`
  (`IsProbDist D`, distribution-independent as in Feldman 2014).
* `SQ-DIM ≤ M` is stated directly as: every finite family `S` of distinct `r`-sparse
  halfspaces with pairwise correlations `|⟨f, g⟩_D| ≤ τ` has cardinality at most `M`.
* Ranges `2 ≤ n` and `1 ≤ r ≤ n` avoid the degenerate `log 1 = 0` case.
* `main` states the affirmative answer; a proof of either `main` or its negation resolves the
  problem.
-/

namespace OMA.S_g_sq_sparse_halfspaces

/-- A probability distribution on `{0, 1}^n`. -/
def IsProbDist {n : ℕ} (D : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ ∑ x : Fin n → Bool, D x = 1

/-- Correlation (inner product) of two real-valued functions on `{0, 1}^n` under distribution
`D`. -/
noncomputable def corr {n : ℕ} (D f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, D x * f x * g x

/-- A `±1`-valued `r`-sparse halfspace on `{0, 1}^n`: determined by a linear threshold
function depending on at most `r` nonzero weights. -/
def IsSparseHalfspace {n : ℕ} (r : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (θ : ℝ),
    (Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card ≤ r ∧
    ∀ x : Fin n → Bool,
      f x = if θ ≤ ∑ i : Fin n, w i * (if x i then (1 : ℝ) else 0) then 1 else -1

/-- Feldman's problem: are there constants `a, b, C > 0` (independent of `n`, `r`, and
`D`) such that for all `n ≥ 2`, `1 ≤ r ≤ n`, and every probability distribution `D` on
`{0, 1}^n`, the statistical-query dimension of `r`-sparse halfspaces at correlation
`1 / (C * (r * log n)^a)` is at most `C * n^b`? (A proof of either this statement or its
negation resolves the problem.) -/
theorem main :
    ∃ (a b C : ℝ), 0 < a ∧ 0 < b ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ r : ℕ, 1 ≤ r → r ≤ n →
          ∀ D : (Fin n → Bool) → ℝ, IsProbDist D →
            ∀ S : Finset ((Fin n → Bool) → ℝ),
              (∀ f ∈ S, IsSparseHalfspace r f) →
              (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
                |corr D f g| ≤ 1 / (C * ((r : ℝ) * Real.log (n : ℝ)) ^ a)) →
              (S.card : ℝ) ≤ C * (n : ℝ) ^ b := by
  sorry

end OMA.S_g_sq_sparse_halfspaces
