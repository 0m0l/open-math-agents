import Mathlib

/-!
# A polynomial-time function with no linear-size circuits

Source: https://eccc.weizmann.ac.il/report/2026/260/
Credit: @nlhoahiep

Question, as the problem states it: "Find one length-preserving function F computable in
deterministic polynomial time such that, for every constant C, infinitely many input lengths n need
more than C·n gates in any fan-in-2 Boolean circuit (all 16 binary gates allowed) computing F on
n-bit inputs."

Conventions:
* A fan-in-2 circuit on `n` inputs is a list of gates; gate `i` applies one of the 16 binary
  Boolean operations to two earlier values, where value `j < n` is the `j`-th input and value
  `n + i` is the output of gate `i`. An operation is `o : Fin 16`, read as its truth table:
  `applyOp o x y` is bit `2·x + y` of `o`. The outputs are a list of `n` value indices, so the
  circuit computes a length-preserving function. The size is the number of gates.
* `Computes C x y` says the circuit `C` on input `x` outputs `y`; `val` evaluates a value index.
* `F : List Bool → List Bool` is length-preserving (`(F x).length = x.length`) and computable in
  deterministic polynomial time, which is Mathlib's `Turing.TM2ComputableInPolyTime` on bit strings
  with every stack alphabet of the machine finite.
* "Infinitely many input lengths `n` need more than `C·n` gates" is: for every real `C` the set of
  `n` for which no circuit of size at most `C·n` computes `F` on all `n`-bit inputs is infinite
  (stated as `∀ N, ∃ n ≥ N`).

`main` states the positive answer (such an `F` exists). Its negation is the negative answer.
-/

namespace OMA.S_superlinear_circuit_lower_bound

open Turing

/-- The `o`-th binary Boolean operation, `o` read as a truth table. -/
def applyOp (o : Fin 16) (x y : Bool) : Bool := (o : ℕ).testBit (2 * x.toNat + y.toNat)

/-- A fan-in-2 circuit on `n` inputs with `n` outputs: the gates and the output value indices. -/
structure Circuit (n : ℕ) where
  /-- the gates: an operation and two earlier value indices -/
  gates : List (Fin 16 × ℕ × ℕ)
  /-- the value index of each output bit -/
  outs : List ℕ

/-- The value of index `j`: an input bit if `j < n`, else the output of gate `j - n`. -/
def val {n : ℕ} (C : Circuit n) (x : List Bool) : ℕ → Bool
  | j =>
    if j < n then x.getD j false
    else
      match C.gates[j - n]? with
      | none => false
      | some (o, a, b) =>
        if h : a < j ∧ b < j then applyOp o (val C x a) (val C x b) else false
  decreasing_by all_goals omega

/-- The circuit maps `x` to `y`. -/
def Computes {n : ℕ} (C : Circuit n) (x y : List Bool) : Prop :=
  y = C.outs.map (val C x)

/-- `F` is computed in polynomial time. -/
def PolyTime (F : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F,
    ∀ k, Finite (c.tm.Γ k)

/-- Some length-preserving polynomial-time function needs superlinear circuit size. -/
theorem main : ∃ F : List Bool → List Bool, PolyTime F ∧ (∀ x, (F x).length = x.length) ∧
    ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, ∀ c : Circuit n, (c.gates.length : ℝ) ≤ C * n →
      ∃ x : List Bool, x.length = n ∧ ¬ Computes c x (F x) := by
  sorry

end OMA.S_superlinear_circuit_lower_bound
