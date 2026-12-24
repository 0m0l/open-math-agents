import Mathlib

/-!
# Deterministic FPTAS for counting DNF solutions

Source: TCS500 catalogue (TCS-1004),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Algorithms.lean#L66;
background: Karp, Luby and Madras, J. Algorithms 10 (1989) (randomized FPRAS); Gopalan, Meka and
Reingold, Computational Complexity 22 (2013) (deterministic quasi-polynomial time).
Problem: https://lefttosolve.com/cs/p/dnf-deterministic-relative-counting
Credit: @nlhoahiep

Question, as the source states it: "Is there a deterministic algorithm that, given a DNF formula φ
and ε, outputs the number of satisfying assignments of φ within factor 1±ε in time polynomial in
|φ| and 1/ε?"

Conventions:
* A DNF formula on `n` variables `x_0, …, x_{n-1}` is a list of terms, a term a list of literals
  `(i, b)` with `i < n` (the variable `x_i` if `b = true`, its negation if `b = false`). An
  assignment `a : Fin n → Bool` satisfies it if some term has all its literals true. `#φ` counts
  the satisfying assignments among the `2 ^ n` assignments.
* The accuracy is `ε = 1 / q` for an integer `q ≥ 2`, as in TCS-1004; every `ε ∈ (0, 1/2]` is
  within a factor `2` of such a value, so this changes nothing up to polynomial factors.
* Input encoding, with the two-bit symbols `[true, d]` (digit `d`), `[false, false]` (end of
  literal) and `[false, true]` (end of a group): `n` in unary (`n` digits `1`), end of group; `q` in
  unary, end of group; then the terms in order, each term its literals (the digit `b`, the digits of
  `Nat.bits i`, end of literal) followed by end of group. Writing `n` and `q` in unary makes time
  polynomial in the input length the same as time polynomial in `|φ|` (which includes the number of
  variables) and `1/ε`.
* Output: a nonnegative rational `z = u / v` with `v > 0`, encoded as the digits of `Nat.bits u`,
  end of group, the digits of `Nat.bits v`. It must satisfy `(1 - ε) #φ ≤ z ≤ (1 + ε) #φ`.
* Deterministic polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with
  finite stack alphabets; the machine computes a total function, whose values on strings that encode
  no instance do not matter.

`main` states the positive answer: such a deterministic algorithm exists. Its negation answers the
question too.
-/

namespace OMA.S_dnf_deterministic_relative_counting

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- A DNF formula: a list of terms, each a list of literals `(i, b)`. -/
abbrev DNF := List (List (ℕ × Bool))

/-- The number of assignments of `n` variables satisfying the DNF formula `φ`. -/
noncomputable def countSat (n : ℕ) (φ : DNF) : ℕ :=
  Nat.card {a : Fin n → Bool //
    ∃ t ∈ φ, ∀ l ∈ t, ∃ h : l.1 < n, a ⟨l.1, h⟩ = l.2}

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- End of a group. -/
def endGroup : List Bool := [false, true]

/-- Encoding of a literal. -/
def encodeLiteral (l : ℕ × Bool) : List Bool :=
  digit l.2 ++ (Nat.bits l.1).flatMap digit ++ [false, false]

/-- Encoding of an instance: `n` and `q` in unary, then the terms of `φ`. -/
def encodeInstance (n q : ℕ) (φ : DNF) : List Bool :=
  (List.replicate n true).flatMap digit ++ endGroup ++
    (List.replicate q true).flatMap digit ++ endGroup ++
    φ.flatMap (fun t => t.flatMap encodeLiteral ++ endGroup)

/-- Encoding of the nonnegative rational `u / v`. -/
def encodeRat (u v : ℕ) : List Bool :=
  (Nat.bits u).flatMap digit ++ endGroup ++ (Nat.bits v).flatMap digit

/-- A deterministic polynomial-time algorithm approximates the number of satisfying assignments
of every DNF formula within the factor `1 ± 1/q`. -/
theorem main :
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
        ∃ u v : ℕ, 0 < v ∧ g (encodeInstance n q φ) = encodeRat u v ∧
          (1 - 1 / (q : ℚ)) * countSat n φ ≤ (u : ℚ) / v ∧
          (u : ℚ) / v ≤ (1 + 1 / (q : ℚ)) * countSat n φ := by
  sorry

end OMA.S_dnf_deterministic_relative_counting
