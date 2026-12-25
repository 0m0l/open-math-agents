import Mathlib

/-!
# One-way permutations from one-way functions

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @nlhoahiep

Question, as the problem states it: "Does the existence of a classical one-way function secure
against every nonuniform polynomial-size classical adversary imply the existence of an efficiently
generated public-key family of one-way permutations on full Boolean cubes, with the same adversary
convention? Require a bijection on the entire cube for every key the generator can output, and
negligible inversion probability averaged over an honestly generated public key and a uniform input.
No trapdoor is required."

Conventions:
* Strings are bit vectors `Fin n → Bool`, so "the full Boolean cube" is the whole of `Fin n → Bool`,
  and probabilities over a uniform input are counts over `Finset.univ` as rationals.
* "Efficiently computable" is Mathlib's `Turing.TM2ComputableInPolyTime` on bit strings
  (`PolyTime`), with every stack alphabet of the machine finite; `ofVec` and `toVec` move between a
  bit vector and a bit string.
* A nonuniform polynomial-size adversary is a family of fan-in-2 Boolean circuits over the 16 binary
  operations, one for each input length, of size at most `C·(n+2)^c` (`Adversary`); `run` evaluates
  one. This is the stated "nonuniform polynomial-size classical adversary" convention, used for both
  the assumption and the conclusion.
* "Negligible" is the usual quantifier: for every polynomial `q` the probability is at most `1/q(n)`
  from some length on. For the one-way function the probability is over a uniform input; for the
  permutation family it is over an honestly generated public key — the generator run on a uniform
  seed — and a uniform input, as the problem requires.
* The family is a map `P` from a public key and an input to an output, efficiently computable and a
  bijection on the whole cube for every key the generator can output.

`main` states the positive answer (one-way functions give such a family). Its negation is the
negative answer.
-/

namespace OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi

open Turing

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- A bit vector as a bit string. -/
def ofVec {n : ℕ} (x : Fin n → Bool) : List Bool := (List.finRange n).map x

/-- A bit string as a bit vector of length `n`. -/
def toVec (n : ℕ) (x : List Bool) : Fin n → Bool := fun i => x.getD i false

/-- The `o`-th binary Boolean operation, `o` read as a truth table. -/
def applyOp (o : Fin 16) (x y : Bool) : Bool := (o : ℕ).testBit (2 * x.toNat + y.toNat)

/-- A fan-in-2 circuit: the number of inputs, the gates and the output value indices. -/
structure Circuit where
  /-- the number of inputs -/
  n : ℕ
  /-- the gates: an operation and two earlier value indices -/
  gates : List (Fin 16 × ℕ × ℕ)
  /-- the value index of each output bit -/
  outs : List ℕ

/-- The value of index `j` on the input `x`. -/
def val (C : Circuit) (x : List Bool) : ℕ → Bool
  | j =>
    if j < C.n then x.getD j false
    else
      match C.gates[j - C.n]? with
      | none => false
      | some (o, a, b) =>
        if h : a < j ∧ b < j then applyOp o (val C x a) (val C x b) else false
  decreasing_by all_goals omega

/-- The circuit's output on `x`. -/
def run (C : Circuit) (x : List Bool) : List Bool := C.outs.map (val C x)

/-- A nonuniform polynomial-size adversary: one circuit per input length, of size `C·(n+2)^c`. -/
structure Adversary where
  /-- the circuit for each input length -/
  circ : ℕ → Circuit
  /-- the leading constant of the size bound -/
  C : ℕ
  /-- the exponent of the size bound -/
  c : ℕ
  /-- the size bound -/
  size : ∀ n, (circ n).gates.length ≤ C * (n + 2) ^ c

/-- `f` is a one-way function against nonuniform polynomial-size adversaries. -/
def IsOneWay (f : List Bool → List Bool) : Prop :=
  PolyTime f ∧
  ∀ A : Adversary, ∀ q : Polynomial ℕ, ∃ N, ∀ n ≥ N,
    (((Finset.univ : Finset (Fin n → Bool)).filter fun x =>
        f (run (A.circ (f (ofVec x)).length) (f (ofVec x))) = f (ofVec x)).card : ℚ) *
      ((q.eval n : ℕ) : ℚ) ≤ (Finset.univ : Finset (Fin n → Bool)).card

/-- `P` is an efficiently generated public-key family of one-way permutations on the full cubes,
with keys produced by the generator `G` on a uniform seed of length `seed n`. -/
def IsOWPFamily (G P : List Bool → List Bool) (seed : ℕ → ℕ) : Prop :=
  PolyTime G ∧ PolyTime P ∧
  -- for every key the generator can output, `P` is a bijection of the whole cube
  (∀ n : ℕ, ∀ s : Fin (seed n) → Bool,
    Function.Bijective fun x : Fin n → Bool =>
      toVec n (P (G (ofVec s) ++ [false, true] ++ ofVec x))) ∧
  -- inverting is negligible, averaged over an honest key and a uniform input
  ∀ A : Adversary, ∀ q : Polynomial ℕ, ∃ N, ∀ n ≥ N,
    ((((Finset.univ : Finset ((Fin (seed n) → Bool) × (Fin n → Bool))).filter fun p =>
        toVec n (P (G (ofVec p.1) ++ [false, true] ++
            run (A.circ (G (ofVec p.1) ++ [false, true] ++
              ofVec (toVec n (P (G (ofVec p.1) ++ [false, true] ++ ofVec p.2)))).length)
              (G (ofVec p.1) ++ [false, true] ++
                ofVec (toVec n (P (G (ofVec p.1) ++ [false, true] ++ ofVec p.2)))))) =
          toVec n (P (G (ofVec p.1) ++ [false, true] ++ ofVec p.2))).card : ℚ)) *
      ((q.eval n : ℕ) : ℚ) ≤ (Finset.univ : Finset ((Fin (seed n) → Bool) × (Fin n → Bool))).card

/-- One-way functions imply public-key families of one-way permutations on the full cubes. -/
theorem main : (∃ f, IsOneWay f) → ∃ (G P : List Bool → List Bool) (seed : ℕ → ℕ),
    IsOWPFamily G P seed := by
  sorry

end OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi
