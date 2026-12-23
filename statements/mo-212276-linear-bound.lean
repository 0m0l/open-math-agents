import Mathlib

/-!
# Linear colour bound for even-cycle constrained edge colourings of $K_n$ (MathOverflow 212276)

The question: is there a fixed constant $\beta > 1$ such that for every positive integer $n$ the
edges of the complete graph $K_n$ can be coloured with at most $\beta n$ colours so that every simple
even cycle of length $2t$ ($t \ge 2$) contains edges of at least $t + 1$ distinct colours?

The question asks whether such a constant exists; `main` states that it does, so a proof answers
yes and a disproof answers no.

A colouring of the edges of $K_n$ (vertex set `Fin n`) is a map `c : Sym2 (Fin n) → ℕ`; only its
values on the edges `s(u, v)` with `u ≠ v` matter, and the colours used are those values. A simple
cycle of length $2t$ is an injective sequence `v : Fin (2t) → Fin n`, with edges `s(v i, v (i + 1))`,
indices mod $2t$ (`finRotate`).

Source: https://mathoverflow.net/questions/212276 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/188629)
Credit: @heitorefernandes
-/

namespace OMA.S_mo_212276_linear_bound

/-- The number of colours that `c` uses on the edges of $K_n$. -/
noncomputable def coloursUsed {n : ℕ} (c : Sym2 (Fin n) → ℕ) : ℕ :=
  ((Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag).image c).card

/-- The number of distinct colours on the edges of the cycle `v`. -/
noncomputable def cycleColours {n t : ℕ} (c : Sym2 (Fin n) → ℕ) (v : Fin (2 * t) → Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * t))).image fun i => c s(v i, v (finRotate (2 * t) i))).card

/-- Some $\beta > 1$ allows, for every $n \ge 1$, an edge colouring of $K_n$ with at most $\beta n$
colours in which every simple cycle of length $2t$, $t \ge 2$, sees at least $t + 1$ colours. -/
theorem main :
    ∃ β : ℝ, 1 < β ∧ ∀ n : ℕ, 0 < n → ∃ c : Sym2 (Fin n) → ℕ,
      (coloursUsed c : ℝ) ≤ β * n ∧
        ∀ t : ℕ, 2 ≤ t → ∀ v : Fin (2 * t) → Fin n, Function.Injective v →
          t + 1 ≤ cycleColours c v := by
  sorry

end OMA.S_mo_212276_linear_bound
