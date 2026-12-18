import Mathlib

namespace OMA.S_arxiv_2010_14901

/-- Rational straight-line arithmetic, comparisons, and bounded sums.
The argument list supplies the stage, the accumulated numerator, and any loop indices. -/
inductive Expr where
  | num (q : ℚ) | var (j : ℕ)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | div (a b : Expr)
  | powTwo (a : Expr) | sum (bound term : Expr)
  | branch (left right yes no : Expr)

def eval (v : List ℚ) : Expr → ℚ
  | .num q => q
  | .var j => v[j]?.getD 0
  | .add a b => eval v a + eval v b
  | .sub a b => eval v a - eval v b
  | .mul a b => eval v a * eval v b
  | .div a b => eval v a / eval v b
  | .powTwo a => 2 ^ (⌊eval v a⌋₊)
  | .sum b f => ∑ j ∈ Finset.range (⌊eval v b⌋₊), eval ((j : ℚ) :: v) f
  | .branch a b c d => if eval v a ≤ eval v b then eval v c else eval v d

/-- A transition either returns a bit, updates the rational registers for the next
flip, or chooses between transitions by a rational comparison. -/
inductive Action where
  | ret (b : Bool)
  | next (registers : List Expr)
  | branch (a b : Expr) (yes no : Action)

def contribution (v : List ℚ) (reward : Bool → ℝ) (cont : List ℚ → ℝ) : Action → ℝ
  | .ret b => reward b
  | .next regs => cont (regs.map (eval v))
  | .branch a b yes no => if eval v a ≤ eval v b then contribution v reward cont yes
    else contribution v reward cont no

structure Sampler where
  initial : List ℚ
  transition : Bool → Action

/-- Probability of an output satisfying the predicate within the given number of fair flips. -/
noncomputable def mass (p : Sampler) (test : Bool → Bool) : ℕ → ℕ → List ℚ → ℝ
  | 0, _, _ => 0
  | fuel+1, k, s =>
    let value := contribution ((k : ℚ) :: s) (fun b => if test b then 1 else 0)
      (mass p test fuel (k+1))
    (value (p.transition false) + value (p.transition true)) / 2

theorem main : ∃ p : Sampler,
    Filter.Tendsto (fun n => mass p id n 0 p.initial) Filter.atTop (nhds Real.eulerMascheroniConstant) ∧
    Filter.Tendsto (fun n => mass p (fun _ => true) n 0 p.initial) Filter.atTop (nhds 1) ∧
    (∀ n : ℕ, 1 - mass p (fun _ => true) (n+1) 0 p.initial ≤ (1/2 : ℝ)^n) ∧
    (∀ m : ℕ, ∑ n ∈ Finset.range m, (1 - mass p (fun _ => true) n 0 p.initial) ≤ 3) := by sorry

end OMA.S_arxiv_2010_14901
