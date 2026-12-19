import Mathlib

/-!
# Is every amortized time bound witnessed by a potential function?

Source: https://mathoverflow.net/questions/71128
Credit: @thomasfredrickson

The question: the potential method proves an O(f(n)) amortized bound from a potential
Phi : States -> R^+ with  actual time + Delta Phi = O(f(n))  for every operation. Is the converse
true: for any data structure with amortized time O(f(n)), is there a potential function on its
states that witnesses this?

Formalization notes:
* A (deterministic) data structure is a state machine: a type `S` of states, a type `Op` of
  operations (operations with arguments are separate elements of `Op`), an initial state `s₀`,
  a transition `step`, and the actual time `time s o` of performing `o` in state `s`.
  `size s` is the size parameter n of state `s`.
* `f o n` is the claimed bound for operation `o` at size `n` (for a single bound f(n), take it
  constant in `o`); a big-O bound is a bound `C * f o n` with a constant `C`.
* Amortized time O(f(n)) means: for every finite sequence of operations from the initial state,
  the total actual time is at most `C * (sum of f o_i n_i) + D`, with `n_i` the size before the
  i-th operation (the additive constant `D` may be 0; allowing it only weakens the hypothesis).
* A witnessing potential is `Phi : S → ℝ` with `Phi ≥ 0`, `Phi s₀ ≤ D`, and
  `time s o + (Phi (step s o) - Phi s) ≤ C * f o (size s)` for every reachable state `s`
  (reachable from `s₀` by some finite sequence) and every operation `o`. Summing this along any
  sequence gives back the amortized bound, so this is exactly the potential method, with the
  same constants. `main` asserts that such a potential always exists.
-/

namespace OMA.S_mo_71128

/-- State reached from `s` after performing the operations `ops` in order. -/
def run {S Op : Type} (step : S → Op → S) : S → List Op → S
  | s, [] => s
  | s, o :: ops => run step (step s o) ops

/-- Total actual time of performing the operations `ops` in order, starting from state `s`. -/
def totalTime {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ) : S → List Op → ℝ
  | _, [] => 0
  | s, o :: ops => time s o + totalTime step time (step s o) ops

/-- Sum of the bounds `f o n` over the operations `ops` performed from state `s`, where `n` is
the size of the structure just before each operation. -/
def totalBound {S Op : Type} (step : S → Op → S) (size : S → ℕ) (f : Op → ℕ → ℝ) :
    S → List Op → ℝ
  | _, [] => 0
  | s, o :: ops => f o (size s) + totalBound step size f (step s o) ops

theorem main :
    ∀ (S Op : Type) (s₀ : S) (step : S → Op → S) (time : S → Op → ℝ) (size : S → ℕ)
      (f : Op → ℕ → ℝ) (C D : ℝ),
      (∀ ops : List Op, totalTime step time s₀ ops ≤ C * totalBound step size f s₀ ops + D) →
      ∃ Φ : S → ℝ, (∀ s, 0 ≤ Φ s) ∧ Φ s₀ ≤ D ∧
        ∀ (ops : List Op) (o : Op),
          time (run step s₀ ops) o + (Φ (step (run step s₀ ops) o) - Φ (run step s₀ ops))
            ≤ C * f o (size (run step s₀ ops)) := by
  sorry

end OMA.S_mo_71128
