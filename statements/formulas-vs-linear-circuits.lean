import Mathlib

/-!
# Linear-size circuits but superpolynomial formulas?

Source: S. Jukna, Boolean Function Complexity, Springer 2012, Ch. 6; J. Håstad, The shrinkage
exponent of De Morgan formulas is 2, SIAM J. Comput. 27 (1998); A. Tal, Shrinkage of De Morgan
formulae by spectral techniques, FOCS 2014 (best formula lower bounds `≈ n³`).
Problem: https://lefttosolve.com/cs/p/formulas-vs-linear-circuits
Credit: @nlhoahiep

Is there a family of Boolean functions `fₙ` with De Morgan circuits of size `O(n)` but no De Morgan
formulas of size polynomial in `n`?

Conventions:
* Circuits are over the De Morgan basis: fan-in-2 AND and OR gates and fan-in-1 NOT gates; the
  constants `0` and `1` are available for free; the size is the number of gates. A circuit on `n`
  inputs is a list of gates; wire `i < n` is input `i`, wire `n` is the constant `false`, wire
  `n + 1` the constant `true`, and wire `n + 2 + k` is the output of gate `k`, whose own wires must
  be smaller than `n + 2 + k`. One wire is the output.
* A De Morgan formula has the constants and the literals `xᵢ`, `¬xᵢ` at its leaves and fan-in-2
  AND and OR gates inside; its size is the number of leaves.
* "No formulas of size polynomial in `n`": for all constants `c, k` some `fₙ` has no formula with
  at most `c (n + 1)^k` leaves.
* `main` states that such a family exists. Its negation answers the question too.
-/

namespace OMA.S_formulas_vs_linear_circuits

/-- A gate of a De Morgan circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `n` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ k : Fin C.gates.length, ∀ w ∈ C.gates[k].wires, w < n + 2 + k.val) ∧
    C.out < n + 2 + C.gates.length

/-- The values of all wires on input `x` (inputs, the constants `false` and `true`, gates). -/
def Circuit.wireValues (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])

/-- The output of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wireValues x).getD C.out false

/-- De Morgan formulas over variables `V`: constants and literals at the leaves, fan-in-2 AND and
OR gates inside (negations only at the leaves). -/
inductive Formula (V : Type)
  | const (b : Bool)
  | lit (v : V) (positive : Bool)
  | and (F G : Formula V)
  | or (F G : Formula V)

/-- The value of a formula at `x`. -/
def Formula.eval {V : Type} (x : V → Bool) : Formula V → Bool
  | .const b => b
  | .lit v pos => if pos then x v else !x v
  | .and F G => F.eval x && G.eval x
  | .or F G => F.eval x || G.eval x

/-- The size: the number of leaves. -/
def Formula.leaves {V : Type} : Formula V → ℕ
  | .const _ => 1
  | .lit _ _ => 1
  | .and F G => F.leaves + G.leaves
  | .or F G => F.leaves + G.leaves

/-- Some family of Boolean functions has linear-size De Morgan circuits but no polynomial-size
De Morgan formulas. (A proof of the negation answers the question too.) -/
theorem main : ∃ f : (n : ℕ) → (Fin n → Bool) → Bool,
    (∃ C : ℕ, ∀ n, ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ C * n ∧
      ∀ x : Fin n → Bool, K.eval (List.ofFn x) = f n x) ∧
    ∀ c k : ℕ, ∃ n, ∀ F : Formula (Fin n), (∀ x, F.eval x = f n x) → c * (n + 1) ^ k < F.leaves := by
  sorry

end OMA.S_formulas_vs_linear_circuits
