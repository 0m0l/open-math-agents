import Mathlib

/-!
# Does one more state make the Busy Beaver function outgrow every computable function of its previous value?

Source: https://www.scottaaronson.com/papers/bb.pdf
Credit: @SkylerIreland

Let `BB(n)` be the maximum number of steps executed by a halting deterministic Turing machine with
`n` states and a binary tape alphabet, started on a blank tape, under the standard Busy Beaver
convention. Is the following statement true? For every computable function `f : ℕ → ℕ` there is
an `N` such that for all `n ≥ N`, `BB(n+1) > f(BB(n))`.

Machines follow the standard convention: a two-way infinite tape of `0`s (`false`), states
`0, …, n-1` with start state `0`, and for each state and read symbol a transition that writes a
symbol, moves the head one cell left or right, and enters a state or halts. The halting
transition counts as a step. `BB n` is the largest number of steps after which some `n`-state
machine halts.
-/

namespace OMA.S_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072

/-- An `n`-state machine: in state `q` reading `s` it writes `(M q s).1`, moves right if
`(M q s).2.1` (left otherwise) and enters state `(M q s).2.2`, where `none` halts. -/
abbrev Machine (n : ℕ) := Fin n → Bool → Bool × Bool × Option (Fin n)

/-- A configuration: the state (`none` once halted), the tape and the head position. -/
abbrev Cfg (n : ℕ) := Option (Fin n) × (ℤ → Bool) × ℤ

/-- One step; a halted configuration stays put. -/
def step {n : ℕ} (M : Machine n) (c : Cfg n) : Cfg n :=
  match c.1 with
  | none => c
  | some q =>
    ((M q (c.2.1 c.2.2)).2.2, Function.update c.2.1 c.2.2 (M q (c.2.1 c.2.2)).1,
      if (M q (c.2.1 c.2.2)).2.1 then c.2.2 + 1 else c.2.2 - 1)

/-- The start: state `0` on the blank tape (a machine without states has halted). -/
def init (n : ℕ) : Cfg n :=
  (if h : 0 < n then some ⟨0, h⟩ else none, fun _ => false, 0)

/-- `M` halts after exactly `k` steps from the blank tape. -/
def HaltsIn {n : ℕ} (M : Machine n) (k : ℕ) : Prop :=
  ((step M)^[k] (init n)).1 = none ∧ ∀ j < k, ((step M)^[j] (init n)).1 ≠ none

/-- `BB n`: the largest number of steps after which an `n`-state machine halts. -/
noncomputable def BB (n : ℕ) : ℕ :=
  sSup {k | ∃ M : Machine n, HaltsIn M k}

theorem main : ∀ f : ℕ → ℕ, Computable f → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (BB n) < BB (n + 1) := by
  sorry

end OMA.S_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072
