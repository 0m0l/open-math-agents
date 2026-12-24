import Mathlib

/-!
# Learning Boolean juntas from uniform random examples

Source: E. Mossel, R. O'Donnell and R. Servedio, Learning functions of k relevant variables,
J. Comput. System Sci. 69 (2004), https://www.cs.cmu.edu/~odonnell/papers/juntas.pdf; G. Valiant,
Finding correlations in subquadratic time (2012); TCS500 catalogue,
https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/p/g-learn-juntas-uniform
Credit: @nlhoahiep

Question, as the source states it: "Can every k-junta on n variables be learned from uniform random
examples in time polynomial in n, 2ᵏ and 1/ε?"

Conventions:
* A `k`-junta on `n` variables is a function `f : (Fin n → Bool) → Bool` that depends on at most
  `k` of its variables: some set `S` of at most `k` coordinates determines `f`.
* Learning from uniform random examples (PAC learning under the uniform distribution, the model of
  Mossel–O'Donnell–Servedio): the learner receives `n`, `k` and the accuracy, and `m` examples
  `(x_j, f(x_j))` with `x_j` independent and uniform on `{0,1}^n`, plus `c` random coins; it outputs a
  hypothesis, a Boolean circuit on `n` inputs. It succeeds if the hypothesis disagrees with `f` on at
  most an `ε` fraction of `{0,1}^n`, and it must succeed with probability at least `2/3` over the
  examples and coins, for every `k`-junta `f`. (Any fixed confidence `1 - δ` gives the same notion up
  to a factor `log (1/δ)`, by repetition and hypothesis testing.) The hypothesis may be any circuit
  (improper learning), the usual reading.
* The accuracy is `ε = 1 / q` for an integer `q ≥ 1`.
* Time polynomial in `n`, `2^k` and `1/ε`: `m` and `c` are at most a polynomial in `n + 2^k + q`, and
  the learner is a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) whose input writes `n`, `2^k` and `q` in unary, then the
  examples, then the coins, so polynomial time in its input length is polynomial time in
  `n + 2^k + 1/ε`.
* Encoding: two-bit symbols `[true, d]` (digit `d`) and `[false, true]` (end of a group). The input is
  `n` digits `1`, end; `2^k` digits `1`, end; `q` digits `1`, end; then for each example the digits
  of `x_j (0), …, x_j (n-1), f(x_j)`, end; then the coins as digits.
* Circuits: De Morgan circuits as in the merged statement `mcsp-np-complete` (wire `i < n` is `x_i`,
  wire `n` is `false`, wire `n + 1` is `true`, wire `n + 2 + g` is gate `g`, gates read earlier
  wires). The output of the learner must be the encoding of a valid circuit: each gate is a tag
  (`[true, true]` and, `[true, false]` or, `[false, false]` not) followed by its wire numbers, each
  as `Nat.bits` digits and end; then end of group (not a gate tag, so the encoding is unambiguous)
  and the output wire as digits.

`main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_g_learn_juntas_uniform

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- `f` is a `k`-junta: at most `k` coordinates determine it. -/
def IsJunta {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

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

/-- The output of the circuit on the input `x` (inputs, then the constants `false`, `true`). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])).getD C.out false

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- End of a group. -/
def endGroup : List Bool := [false, true]

/-- A natural number in binary, then end of group. -/
def encodeNat (m : ℕ) : List Bool := (Nat.bits m).flatMap digit ++ endGroup

/-- Encoding of a gate. -/
def encodeGate : Gate → List Bool
  | .and i j => [true, true] ++ encodeNat i ++ encodeNat j
  | .or i j => [true, false] ++ encodeNat i ++ encodeNat j
  | .not i => [false, false] ++ encodeNat i

/-- Encoding of a circuit. -/
def encodeCircuit (C : Circuit) : List Bool :=
  C.gates.flatMap encodeGate ++ endGroup ++ (Nat.bits C.out).flatMap digit

/-- Unary encoding, then end of group. -/
def unary (m : ℕ) : List Bool := (List.replicate m true).flatMap digit ++ endGroup

/-- The learner's input: `n`, `2^k`, `q` in unary, the labelled examples, the coins. -/
def learnerInput {n m c : ℕ} (k q : ℕ) (f : (Fin n → Bool) → Bool)
    (xs : Fin m → Fin n → Bool) (r : Fin c → Bool) : List Bool :=
  unary n ++ unary (2 ^ k) ++ unary q ++
    (List.ofFn fun j => (List.ofFn (xs j) ++ [f (xs j)]).flatMap digit ++ endGroup).flatten ++
    (List.ofFn r).flatMap digit

/-- The output `y` is a valid circuit on `n` inputs that disagrees with `f` on at most a `1/q`
fraction of `{0,1}^n`. -/
def Good {n : ℕ} (q : ℕ) (f : (Fin n → Bool) → Bool) (y : List Bool) : Prop :=
  ∃ C : Circuit, y = encodeCircuit C ∧ C.Valid n ∧
    q * Nat.card {x : Fin n → Bool // C.eval (List.ofFn x) ≠ f x} ≤ 2 ^ n

/-- Every `k`-junta on `n` variables is learnable from uniform random examples in time polynomial
in `n`, `2^k` and `1/ε`. -/
theorem main :
    ∃ (L : List Bool → List Bool) (pm pc : Polynomial ℕ), PolyTimeFun L ∧
      ∀ (n k q : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ q → IsJunta k f →
        2 * 2 ^ (pm.eval (n + 2 ^ k + q) * n + pc.eval (n + 2 ^ k + q)) ≤
          3 * Nat.card {w : (Fin (pm.eval (n + 2 ^ k + q)) → Fin n → Bool) ×
              (Fin (pc.eval (n + 2 ^ k + q)) → Bool) //
            Good q f (L (learnerInput k q f w.1 w.2))} := by
  sorry

end OMA.S_g_learn_juntas_uniform
