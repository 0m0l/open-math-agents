import Mathlib

/-!
# One-empty-stack ball sorting: does the normalised saving converge?

Source: https://github.com/test27818/ball-sort-asymptotics/blob/e6323f6d2c172b7c1622e734b780ac7a85a1d704/PROBLEM.md
Credit: @nlhoahiep

Question, as the problem states it: "Let n ≥ 1 be an integer. There are n+1 stacks, each of
capacity n+1. Initially one stack is empty and each of the other n stacks contains the same
sequence of ball colors (1, 2, …, n+1) from bottom to top. A move takes one ball from the top of a
nonempty stack and places it on top of a different stack with room for it. There is no color
restriction on a move. The goal is to have exactly n balls of one color on each stack, with each
color on exactly one stack. Any assignment of colors to stacks is allowed. Let T(n) be the minimum
number of moves to reach this goal. For n ≥ 2 put S(n) = 4n² − T(n),
G(n) = n^{7009/3716} (ln n)^{303/3716} and R_n = S(n)/G(n), where ln is the natural logarithm.
Question. Does R_n converge to a limit c ∈ (0,∞) as n tends to infinity through all integers?"

Conventions:
* Stacks and colors are both indexed by `Fin (n+1)`; a configuration lists each stack from bottom
  to top. Stack `0` starts empty; colors `1, …, n+1` are `0, …, n`.
* `ReachIn n k s t`: `t` is reached from `s` in exactly `k` moves. `T n` is the least `k` for which
  a goal configuration is reached in `k` moves (`sInf`; the goal is reachable).

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026

open Filter Topology

/-- A configuration: the contents of each of the `n+1` stacks, bottom to top. -/
abbrev Config (n : ℕ) := Fin (n + 1) → List (Fin (n + 1))

/-- The start: stack `0` empty, every other stack holds colors `0, 1, …, n` bottom to top. -/
def init (n : ℕ) : Config n :=
  fun i => if i = 0 then [] else List.finRange (n + 1)

/-- One move: the top ball of stack `i` goes on top of a different stack `j` with room. -/
def Move (n : ℕ) (s t : Config n) : Prop :=
  ∃ i j : Fin (n + 1), i ≠ j ∧ s i ≠ [] ∧ (s j).length < n + 1 ∧
    t = Function.update (Function.update s i (s i).dropLast) j (s j ++ [(s i).getLast!])

/-- `t` is reached from `s` in exactly `k` moves. -/
def ReachIn (n : ℕ) : ℕ → Config n → Config n → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, Move n s u ∧ ReachIn n k u t

/-- The goal: every stack holds exactly `n` balls of a single color, each color on one stack. -/
def Goal (n : ℕ) (t : Config n) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, t i = List.replicate n (σ i)

/-- `T(n)`: the minimum number of moves from the start to a goal configuration. -/
noncomputable def T (n : ℕ) : ℕ :=
  sInf {k | ∃ t, ReachIn n k (init n) t ∧ Goal n t}

/-- `R_n = (4n² − T(n)) / (n^{7009/3716} (ln n)^{303/3716})`. -/
noncomputable def R (n : ℕ) : ℝ :=
  (4 * (n : ℝ) ^ 2 - T n) /
    ((n : ℝ) ^ ((7009 : ℝ) / 3716) * Real.log n ^ ((303 : ℝ) / 3716))

/-- `R_n` converges to a finite positive limit. -/
theorem main : ∃ c : ℝ, 0 < c ∧ Tendsto R atTop (𝓝 c) := by
  sorry

end OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026
