import Mathlib

/-!
# PRGs for `AC0[⊕]` with subpolynomial seed

Source: N. Nisan, Pseudorandom bits for constant depth circuits, Combinatorica 11 (1991);
M. Braverman, Polylogarithmic independence fools AC0 circuits, J. ACM 57 (2010); S. Vadhan,
Pseudorandomness, Found. Trends Theor. Comput. Sci. 7 (2012).
Problem: https://lefttosolve.com/cs/p/prg-ac0-parity
Credit: @nlhoahiep

For every fixed depth `k`, is there an unconditional explicit generator with seed length
`m^{o(1)}` fooling all depth-`k` size-`m` `AC0[⊕]` circuits (AND, OR, NOT, PARITY gates) with
error `1/4`?

Conventions:
* An `AC0[⊕]` circuit on `m` inputs is a list of gates: AND, OR and PARITY of any finite list of
  earlier wires, and NOT of one earlier wire. Wire `i < m` is input `i`, wires `m` and `m + 1` are
  the constants `false` and `true`, and wire `m + 2 + j` is gate `j`; one wire is the output. The
  size is the number of gates, the depth the largest number of gates on a path to the output.
* For each depth `k` the generator gets `m` in unary (followed by `false`) and a seed of length
  `s(m)`, and outputs `m` bits; `s(m) = m^{o(1)}` means `s(m) ≤ m^ε` for all large `m`, for every
  `ε > 0`. Explicit means computable in deterministic polynomial time (Mathlib's
  `Turing.TM2ComputableInPolyTime`, finite stack alphabets).
* It fools a circuit with error `1/4` when the probabilities that the circuit outputs `true` on a
  uniformly random input and on the generator's output for a uniformly random seed differ by at
  most `1/4`. The generator must fool every circuit on `m` inputs of depth at most `k` with at
  most `m` gates.
* `main` states that such generators exist for every `k`. Its negation answers the question too.
-/

namespace OMA.S_prg_ac0_parity

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- A gate of an `AC0[⊕]` circuit, with the wires it reads. -/
inductive Gate
  | and (ws : List ℕ)
  | or (ws : List ℕ)
  | xor (ws : List ℕ)
  | not (w : ℕ)

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and ws => ws
  | .or ws => ws
  | .xor ws => ws
  | .not w => [w]

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and ws => ws.all fun w => v.getD w false
  | .or ws => ws.any fun w => v.getD w false
  | .xor ws => ws.foldr (fun w b => Bool.xor (v.getD w false) b) false
  | .not w => !v.getD w false

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `m` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (m : ℕ) : Prop :=
  (∀ j : Fin C.gates.length, ∀ w ∈ C.gates[j].wires, w < m + 2 + j.val) ∧
    C.out < m + 2 + C.gates.length

/-- The value of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])).getD C.out false

/-- The depth of the circuit on `m` inputs. -/
def Circuit.depth (C : Circuit) (m : ℕ) : ℕ :=
  (C.gates.foldl (fun d g => d ++ [(g.wires.map fun w => d.getD w 0).foldr max 0 + 1])
    (List.replicate (m + 2) 0)).getD C.out 0

/-- `k` in unary, followed by `false`. -/
def unary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- The fraction of `r ∈ {0,1}^t` with `P r`. -/
noncomputable def frac {t : ℕ} (P : (Fin t → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun r => P r = true).card : ℝ) / 2 ^ t

/-- For every depth `k`, an explicit generator with seed length `m^{o(1)}` fools all depth-`k`
size-`m` `AC0[⊕]` circuits with error `1/4`. (A proof of the negation answers the question
too.) -/
theorem main : ∀ k : ℕ, ∃ (G : List Bool → List Bool) (s : ℕ → ℕ), PolyTimeFun G ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m ≥ M₀, (s m : ℝ) ≤ (m : ℝ) ^ ε) ∧
    ∀ m : ℕ, (∀ r : Fin (s m) → Bool, (G (unary m ++ List.ofFn r)).length = m) ∧
      ∀ C : Circuit, C.Valid m → C.depth m ≤ k → C.gates.length ≤ m →
        |frac (fun r : Fin (s m) → Bool => C.eval (G (unary m ++ List.ofFn r))) -
            frac (fun x : Fin m → Bool => C.eval (List.ofFn x))| ≤ 1 / 4 := by
  sorry

end OMA.S_prg_ac0_parity
