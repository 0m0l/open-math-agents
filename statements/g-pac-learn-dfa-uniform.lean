import Mathlib

/-!
# PAC learning of finite automata under the uniform distribution

Source: https://vaclavrozhon.github.io/TCS500/
Reference: J. Carmosino, R. Impagliazzo, V. Kabanets, and A. Kolokolova,
"Learning Algorithms from Natural Proofs" / CONCUR 2019 (DOI: 10.4230/LIPIcs.CONCUR.2019.17).
Credit: @sbkoth

Open problem (TCS-5902): are deterministic finite automata (DFAs) improperly PAC-learnable in
polynomial time under the uniform distribution on strings of a fixed length?

Conventions:
* Target concepts are Mathlib `DFA (Fin q) (Fin s)` over alphabet size `q ≥ 1` with `s ≥ 1`
  states, evaluated on words of length `n ≥ 1` drawn independently and uniformly from
  `(Fin q)^n`.
* Improper hypotheses are Boolean circuits (`Circuit (n * q)`, lists of `const`/`input`/`not`/
  `and`/`or` gates referencing earlier gates) evaluated on the one-hot bit encoding `oneHot w`
  of a length-`n` word `w : Fin n → Fin q`.
* The learner `f : List Bool → List Bool` is computed by a polynomial-time Turing machine
  (`Turing.TM2ComputableInPolyTime` with finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`).
  Given parameters `(q, n, s, a, b)`, `m = p.eval (q + n + s + a + b)` i.i.d. uniform labeled
  examples, and `r = t.eval (q + n + s + a + b)` uniformly random coin bits (for fixed polynomials
  `p, t`), it must output the self-delimiting encoding `encCircuit C` of a circuit with uniform
  error at most `1 / a`, with confidence at least `1 - 1 / b`.
* Because `f` runs in time polynomial in its input length (which is polynomial in
  `q + n + s + a + b`), the emitted circuit automatically has polynomial size.
* `main` states the affirmative answer; a proof of either `main` or its negation resolves the
  problem.
-/

namespace OMA.S_g_pac_learn_dfa_uniform

/-- A gate in a straight-line Boolean circuit on `k` input bits; gate references index into
the list of previously computed gates (out-of-range references evaluate to `false`). -/
inductive Gate (k : ℕ) : Type
  | const (val : Bool) : Gate k
  | input (i : Fin k) : Gate k
  | not (g : ℕ) : Gate k
  | and (g₁ g₂ : ℕ) : Gate k
  | or (g₁ g₂ : ℕ) : Gate k

/-- A Boolean circuit on `k` input bits represented as a finite list of gates. -/
abbrev Circuit (k : ℕ) : Type := List (Gate k)

/-- Evaluate a single gate given input bits `x` and values of preceding gates `prev`. -/
def evalGate {k : ℕ} (x : Fin k → Bool) (prev : List Bool) : Gate k → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate a sequence of gates left-to-right, accumulating gate outputs. -/
def evalCircuitAux {k : ℕ} (x : Fin k → Bool) : List (Gate k) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalCircuitAux x rest (acc ++ [evalGate x acc g])

/-- Output bit of Boolean circuit `C` on input `x` (the last gate's value, or `false` if
empty). -/
def evalCircuit {k : ℕ} (C : Circuit k) (x : Fin k → Bool) : Bool :=
  (evalCircuitAux x C []).getLastD false

/-- One-hot encoding of a length-`n` word over `Fin q` as `n * q` Boolean bits. -/
def oneHot {q n : ℕ} (w : Fin n → Fin q) (p : Fin (n * q)) : Bool :=
  if hq : 0 < q then
    decide ((w ⟨p.val / q, (Nat.div_lt_iff_lt_mul hq).mpr p.isLt⟩).val = p.val % q)
  else false

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Prefix-free bit encoding of a single gate. -/
def encGate {k : ℕ} : Gate k → List Bool
  | .const v => [false, false, false, v]
  | .input i => [false, false, true] ++ encNat i.val
  | .not g => [false, true, false] ++ encNat g
  | .and g₁ g₂ => [false, true, true] ++ encNat g₁ ++ encNat g₂
  | .or g₁ g₂ => [true, false, false] ++ encNat g₁ ++ encNat g₂

/-- Self-delimiting bit encoding of a Boolean circuit. -/
def encCircuit {k : ℕ} (C : Circuit k) : List Bool :=
  C.flatMap (fun g => true :: encGate g) ++ [false]

/-- Self-delimiting bit encoding of the parameters `(q, n, s, a, b)` and `m` labeled
examples `(S i, y i)`. -/
def encodeInput {q n m : ℕ} (s a b : ℕ)
    (S : Fin m → Fin n → Fin q) (y : Fin m → Bool) : List Bool :=
  encNat q ++ encNat n ++ encNat s ++ encNat a ++ encNat b ++
    (List.ofFn (fun i : Fin m =>
      (List.ofFn (S i)).flatMap (fun ch => encNat ch.val) ++ [y i])).flatten

/-- Fraction of length-`n` words over `Fin q` on which circuit `C` disagrees with DFA
`M`. -/
noncomputable def uniformError {q n s : ℕ} (M : DFA (Fin q) (Fin s))
    (C : Circuit (n * q)) : ℝ :=
  letI := Classical.decPred (· ∈ M.accept)
  ((Finset.univ.filter (fun w : Fin n → Fin q =>
    evalCircuit C (oneHot w) ≠ decide (M.eval (List.ofFn w) ∈ M.accept))).card : ℝ) /
    (q : ℝ) ^ n

open Classical in
/-- Are DFAs improperly PAC-learnable in randomized polynomial time under the uniform
distribution on strings of a given length? (A proof of either this statement or its negation
resolves the problem.) -/
theorem main :
    ∃ (f : List Bool → List Bool) (p t : Polynomial ℕ),
      (∃ machine : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) f,
        ∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ q n s a b : ℕ, 1 ≤ q → 1 ≤ n → 1 ≤ s → 1 ≤ a → 1 ≤ b →
        ∀ M : DFA (Fin q) (Fin s),
          let m := p.eval (q + n + s + a + b)
          let r := t.eval (q + n + s + a + b)
          letI := Classical.decPred (· ∈ M.accept)
          (1 - (1 : ℝ) / b) * ((q : ℝ) ^ (m * n) * (2 : ℝ) ^ r) ≤
            ((Finset.univ.filter (fun pair : (Fin m → Fin n → Fin q) × (Fin r → Bool) =>
              ∃ C : Circuit (n * q),
                f (encodeInput s a b pair.1
                    (fun i => decide (M.eval (List.ofFn (pair.1 i)) ∈ M.accept))
                    ++ List.ofFn pair.2) = encCircuit C ∧
                uniformError M C ≤ (1 : ℝ) / a)).card : ℝ) := by
  sorry

end OMA.S_g_pac_learn_dfa_uniform
