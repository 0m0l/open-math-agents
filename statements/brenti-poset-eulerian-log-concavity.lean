import Mathlib

/-!
# Brenti’s log-concavity conjecture for poset Eulerian polynomials (naturally labeled posets)

Source: https://arxiv.org/abs/2410.00127 (Alexandersson and Jal, v3: Conjecture 5.2, which is
Brenti 1989, Conjecture 1.1), in the naturally labeled form posed on the problem page
https://lefttosolve.com/p/brenti-poset-eulerian-log-concavity

Let `n ≥ 1`, and let `P` be any partial order on `{1, …, n}` that is naturally labeled: if `i <_P j`
in the strict order of `P`, then `i < j` as integers. A linear extension of `P` is a permutation
`π = (π_1, …, π_n)` in which `i` occurs before `j` whenever `i <_P j`. For `0 ≤ k ≤ n - 1`, let
`a_k(P)` count the linear extensions with exactly `k` descents, where a descent is an index
`r ∈ {1, …, n - 1}` such that `π_{r+1} < π_r`. The poset Eulerian polynomial is
`W_P(t) = ∑_{k=0}^{n-1} a_k(P) t^k`. Is its coefficient sequence log-concave for every such `P`,
that is, does `a_k(P)^2 ≥ a_{k-1}(P) a_{k+1}(P)` hold for every `1 ≤ k ≤ n - 2`?

Conventions:
- The question is prove or disprove; main states the positive claim, as Brenti conjectured (main
  is the naturally labeled case of his conjecture; see Not stated here below).
- The ground set `{1, …, n}` is `Fin n`, the element `i : Fin n` standing for the integer `i + 1`.
  This shift preserves the order, so `i < j as integers` is `i < j` in `Fin n`, both for labels
  and for the values `π_r` compared in a descent.
- A partial order `P` on it is a relation `r : Fin n → Fin n → Prop` with Mathlib’s
  `IsPartialOrder (Fin n) r` (reflexive, transitive, antisymmetric). Its strict order is
  `StrictRel r i j`, that is `r i j ∧ i ≠ j`.
- A permutation is `π : Equiv.Perm (Fin n)`, read as the word `(π 0, π 1, …, π (n - 1))`.
  The value `i` sits at position `π.symm i`, so `i` occurs before `j` iff `π.symm i < π.symm j`.
- A descent of `π` is a position `p : Fin n` that has a next position `q` (`q.val = p.val + 1`,
  so `p.val + 1 < n`) with `π q < π p`. In the source’s 1-based indexing this is the index
  `r = p.val + 1 ∈ {1, …, n - 1}` with `π_{r+1} < π_r`. `des π` is the number of descents.
- `a r k` is the number (`Nat.card` of a finite subtype) of linear extensions of `r` with exactly
  `k` descents; it is defined for every `k : ℕ` and only `k ≤ n - 1` is used.
- The range `1 ≤ k ≤ n - 2` is written `1 ≤ k` and `k + 2 ≤ n`, avoiding truncated subtraction;
  `k - 1` is exact because `k ≥ 1`. The inequality is in `ℕ`, as `a_{k-1} a_{k+1} ≤ a_k ^ 2`.

Not stated here: Conjecture 5.2 of the source is stated for arbitrary labeled posets `(P, ω)` and
also asserts that `W_{P,ω}` has no internal zeros. The problem page poses only log-concavity for
naturally labeled `P`, which is what main states.

Credit: @cenyejinxi
-/

namespace OMA.S_brenti_poset_eulerian_log_concavity

/-- The strict order of a partial order `r` on `Fin n`: `i <_P j` iff `r i j` and `i ≠ j`. -/
def StrictRel {n : ℕ} (r : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  r i j ∧ i ≠ j

/-- `r` is naturally labeled: `i <_P j` in the strict order of `r` implies `i < j`. -/
def IsNaturallyLabeled {n : ℕ} (r : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, StrictRel r i j → i < j

/-- The permutation `π`, read as the word `(π 0, …, π (n - 1))`, is a linear extension
of `r`: whenever `i <_P j`, the value `i` occurs before the value `j`. -/
def IsLinearExtension {n : ℕ} (r : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, StrictRel r i j → π.symm i < π.symm j

/-- The number of descents of `π`: the positions `p` followed by a position `q = p + 1`
with `π q < π p`. -/
noncomputable def des {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {p : Fin n // ∃ q : Fin n, q.val = p.val + 1 ∧ π q < π p}

/-- `a_k(P)`: the number of linear extensions of `r` with exactly `k` descents, the coefficient
of `t ^ k` in the poset Eulerian polynomial `W_P(t)`. -/
noncomputable def a {n : ℕ} (r : Fin n → Fin n → Prop) (k : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // IsLinearExtension r π ∧ des π = k}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ r : Fin n → Fin n → Prop, IsPartialOrder (Fin n) r → IsNaturallyLabeled r →
        ∀ k : ℕ, 1 ≤ k → k + 2 ≤ n →
          a r (k - 1) * a r (k + 1) ≤ a r k ^ 2 := by
  sorry

end OMA.S_brenti_poset_eulerian_log_concavity
