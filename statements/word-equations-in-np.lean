import Mathlib

/-!
# Is satisfiability of word equations in NP?

Source: W. Plandowski, Satisfiability of word equations with constants is in PSPACE, J. ACM 51
(2004); A. Jeż, Recompression: a simple and powerful technique for word equations, J. ACM 63
(2016); https://gcc.episciences.org/17585/pdf.
Problem: https://lefttosolve.com/cs/p/word-equations-in-np
Credit: @nlhoahiep

A word equation over the alphabet `{a, b}` has two sides, each a finite string of letters and
variables. It is satisfiable if some assignment of words over `{a, b}` to the variables makes both
sides equal. Satisfiability is NP-hard and in PSPACE. Is it in NP?

Conventions:
* Letters are `Bool` (`a = false`, `b = true`); variables are `X i` for `i : ℕ`. A solution maps
  every variable to a word over `{a, b}`; it is applied to a side by replacing each variable by its
  word.
* Encoding: a natural number `m` is written self-delimiting (`code m`: the bits of `Nat.bits m`,
  each as `[true, b]`, then `[false, false]`). A letter `c` is `code 0 ++ [c]`, a variable `X i` is
  `code 1 ++ code i`; an equation `l = r` is `code l.length`, the symbols of `l`, then those of
  `r`. Bit strings that encode no equation are no-instances.
* `InNP L`: there are a polynomial `p` and a deterministic polynomial-time verifier `V` (Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool`, one output bit, finite stack alphabets) with
  `L x ↔ ∃ w, w.length ≤ p (x.length) ∧ V (pair x w) = true`, where `pair x w` doubles every bit
  of `x` (`b ↦ [true, b]`), then writes `[false, false]`, then `w`.
* `main` states that satisfiability of word equations is in NP. Its negation answers the
  question too.
-/

namespace OMA.S_word_equations_in_np

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- An instance and a certificate, as one bit string. -/
def pair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- `L` is in NP: polynomially short certificates checked in deterministic polynomial time. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ), PolyTimeBool V ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (pair x w) = true

/-- A symbol of a word equation: a letter of `{a, b}` or a variable. -/
inductive Sym
  | letter (c : Bool)
  | var (i : ℕ)

/-- Apply an assignment of words to the variables. -/
def subst (σ : ℕ → List Bool) (u : List Sym) : List Bool :=
  u.flatMap fun
    | .letter c => [c]
    | .var i => σ i

/-- The equation `l = r` has a solution over `{a, b}`. -/
def Satisfiable (l r : List Sym) : Prop :=
  ∃ σ : ℕ → List Bool, subst σ l = subst σ r

/-- Self-delimiting code of a natural number. -/
def code (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false]

/-- Code of a symbol. -/
def encodeSym : Sym → List Bool
  | .letter c => code 0 ++ [c]
  | .var i => code 1 ++ code i

/-- Code of an equation `l = r`. -/
def encode (l r : List Sym) : List Bool :=
  code l.length ++ l.flatMap encodeSym ++ r.flatMap encodeSym

/-- The language of satisfiable word equations. -/
def WordEqSat (x : List Bool) : Prop :=
  ∃ l r : List Sym, x = encode l r ∧ Satisfiable l r

/-- Satisfiability of word equations over `{a, b}` is in NP. (A proof of the negation answers
the question too.) -/
theorem main : InNP WordEqSat := by
  sorry

end OMA.S_word_equations_in_np
