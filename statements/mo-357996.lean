import Mathlib.Computability.TuringMachine.Computable

/-!
# A common exponent for amortized truth-table generation in P

The second question in MathOverflow 357996 asks whether there is a
single exponent c such that every polynomial-time Boolean function
has a truth-table generator with amortized running time o(n^c).
The author clarifies the little-o convention in the comments.

A generator receives n in unary and prints the truth table on n-bit
inputs in lexicographic order, with zero before one. Its total time
must be o(2^n * n^c), which is expressed by testing every reciprocal
positive integer as an error bound. The generator may depend on the
Boolean function.

https://mathoverflow.net/questions/357996/amortized-complexity-of-p
https://chen-lijie.github.io/documents/Lijie-Chen-thesis.pdf

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_357996

abbrev Word := List Bool

def wordsOfLength : ℕ → List Word
  | 0 => [[]]
  | n + 1 =>
    let shorter := wordsOfLength n
    shorter.map (fun word => false :: word) ++ shorter.map (fun word => true :: word)

def truthTable (f : Word → Bool) (n : ℕ) : Word :=
  (wordsOfLength n).map f

def encodeLength (n : ℕ) : Word :=
  List.replicate n true

def HasFiniteStackAlphabets (machine : Turing.FinTM2) : Prop :=
  ∀ stack : machine.K, Finite (machine.Γ stack)

def IsInP (f : Word → Bool) : Prop :=
  ∃ program : Turing.TM2ComputableInPolyTime id (fun bit => [bit]) f,
    HasFiniteStackAlphabets program.tm

def HasTruthTableTimeBound (f : Word → Bool) (exponent : ℕ) : Prop :=
  ∃ program : Turing.TM2ComputableInTime encodeLength id (truthTable f),
    HasFiniteStackAlphabets program.tm ∧
    ∀ multiplier : ℕ, 0 < multiplier → ∃ threshold : ℕ,
      ∀ n : ℕ, threshold ≤ n → multiplier * program.time n ≤ 2 ^ n * n ^ exponent

theorem main :
    ∃ exponent : ℕ, ∀ f : Word → Bool, IsInP f → HasTruthTableTimeBound f exponent := by
  sorry

end OMA.S_mo_357996
