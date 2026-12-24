import Mathlib

/-!
# P over the reals versus NP over the reals

Source: https://arxiv.org/abs/2107.07387
Credit: @nlhoahiep

Question, as the problem states it: "In the Blum–Shub–Smale model over the ordered field of reals
(unit-cost arithmetic and comparisons, real constants allowed), is P_R = NP_R?"

Conventions:
* A BSS machine over `ℝ` has a finite set of nodes `Fin n`; each node is one of: a computation node
  (replace the register `i` by `x j ∘ x k` for `∘` one of `+, −, ×, ÷`, or by a real constant), a
  branch node (continue at one of two nodes according to the sign of a register), a shift node
  (move the registers left or right by one), or the halting node. The state is a function
  `ℕ → ℝ` of registers, the input occupying positions `0, …, |x| − 1` with its length in a counter,
  as in the model's standard presentation; here a configuration is `(node, registers)` and `stepM`
  is one machine step.
* `AcceptsIn M x T` says the run from the input `x` reaches the halting node within `T` steps with
  the first register positive; the input is a finite sequence of reals (`Σ n, Fin n → ℝ`, written
  `RealWord`). A set `L` of real words is in `P_R` when a machine accepts exactly its elements
  within a polynomial number of steps in the length, and in `NP_R` when a machine accepts, in
  polynomial time, exactly the words with some witness of polynomially bounded length appended.
* Real constants are allowed: the constants appearing in the nodes are arbitrary reals.

`main` states `P_R = NP_R`. Its negation is `P_R ≠ NP_R`.
-/

namespace OMA.S_pr_vs_npr

/-- A finite sequence of reals. -/
abbrev RealWord := Σ n : ℕ, Fin n → ℝ

/-- A node of a BSS machine: `0`–`3` compute `x i := x j ∘ x k` for `∘` in `+, −, ×, ÷`, `4` sets
`x i := c`, `5` branches on the sign of `x i`, `6` shifts the registers, `7` halts. The fields are
the kind, the indices `i, j, k`, the constant, and the two successors. -/
abbrev Node := ℕ × ℕ × ℕ × ℕ × ℝ × ℕ × ℕ

/-- A BSS machine: its nodes. -/
abbrev Machine (n : ℕ) := Fin n → Node

/-- One step of the machine from the configuration `(v, x)`. -/
noncomputable def stepM {n : ℕ} (M : Machine n) (c : Fin n × (ℕ → ℝ)) : Fin n × (ℕ → ℝ) :=
  let nd := M c.1
  let x := c.2
  let i := nd.2.1
  let j := nd.2.2.1
  let k := nd.2.2.2.1
  let next : Fin n := if h : nd.2.2.2.2.2.1 < n then ⟨_, h⟩ else c.1
  let other : Fin n := if h : nd.2.2.2.2.2.2 < n then ⟨_, h⟩ else c.1
  match nd.1 with
  | 0 => (next, Function.update x i (x j + x k))
  | 1 => (next, Function.update x i (x j - x k))
  | 2 => (next, Function.update x i (x j * x k))
  | 3 => (next, Function.update x i (x j / x k))
  | 4 => (next, Function.update x i nd.2.2.2.2.1)
  | 5 => (if 0 ≤ x i then next else other, x)
  | 6 => (next, fun m => x (m + 1))
  | _ => c

/-- The initial configuration on the input `x`: its length in register `0`, then its entries. -/
noncomputable def initConfig {n : ℕ} (hn : 0 < n) (x : RealWord) : Fin n × (ℕ → ℝ) :=
  (⟨0, hn⟩, fun m => if m = 0 then (x.1 : ℝ) else if h : m - 1 < x.1 then x.2 ⟨m - 1, h⟩ else 0)

/-- The machine accepts `x` within `T` steps: it reaches a halting node with a positive first
register. -/
noncomputable def AcceptsIn {n : ℕ} (M : Machine n) (hn : 0 < n) (x : RealWord) (T : ℕ) : Prop :=
  ∃ m ≤ T, let c := (stepM M)^[m] (initConfig hn x); (M c.1).1 = 7 ∧ 0 < c.2 0

/-- The concatenation of two real words. -/
def catW (x y : RealWord) : RealWord :=
  ⟨x.1 + y.1, fun i => if h : (i : ℕ) < x.1 then x.2 ⟨i, h⟩ else
    y.2 ⟨(i : ℕ) - x.1, by omega⟩⟩

/-- `L` is in `P_R`. -/
def InPR (L : Set RealWord) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (M : Machine n) (p : Polynomial ℕ),
    ∀ x, x ∈ L ↔ AcceptsIn M hn x (p.eval x.1)

/-- `L` is in `NP_R`. -/
def InNPR (L : Set RealWord) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (M : Machine n) (p q : Polynomial ℕ),
    ∀ x, x ∈ L ↔ ∃ w : RealWord, w.1 ≤ q.eval x.1 ∧ AcceptsIn M hn (catW x w) (p.eval x.1)

/-- `P_R = NP_R`. -/
theorem main : ∀ L : Set RealWord, InPR L ↔ InNPR L := by
  sorry

end OMA.S_pr_vs_npr
