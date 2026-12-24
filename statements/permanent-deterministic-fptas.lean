import Mathlib

/-!
# Deterministic FPTAS for the permanent of nonnegative matrices

Source: M. Jerrum, A. Sinclair and E. Vigoda, A polynomial-time approximation algorithm for the
permanent of a matrix with nonnegative entries, J. ACM 51 (2004) (randomized FPRAS);
N. Linial, A. Samorodnitsky and A. Wigderson, A deterministic strongly polynomial algorithm for
matrix scaling and approximate permanents, Combinatorica 20 (2000) (factor `eⁿ`);
https://arxiv.org/abs/2609.11049; https://arxiv.org/abs/2609.10516.
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Algorithms.lean#L70
Problem: https://lefttosolve.com/cs/p/permanent-deterministic-fptas
Credit: @nlhoahiep

Is there a deterministic algorithm that, given a nonnegative rational `n × n` matrix `A` and
`ε ∈ (0, 1)`, outputs a `(1 ± ε)`-approximation of `per(A)` in time polynomial in the input length
and `1 / ε`?

Conventions:
* The accuracy is given as `ε = 1 / m` with `m ≥ 2` written in unary, so "polynomial in the input
  length and `1 / ε`" is "polynomial in the length of the encoding". (Any `ε ∈ (0, 1)` can be
  rounded down to `1 / ⌈1 / ε⌉`, so this is the same question.) The output `p` must satisfy
  `(1 - ε) · per A ≤ p ≤ (1 + ε) · per A`.
* Encoding: a natural number `k` is written self-delimiting (`code k`: the bits of `Nat.bits k`,
  each as `[true, b]`, then `[false, false]`); an integer is its sign bit (`true` for negative)
  then `code` of its absolute value; a rational is its numerator then its denominator in lowest
  terms. An instance is `code n`, the entries of `A` row by row, then `m` in unary (`m` times
  `true`); the answer is the code of the rational `p`.
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with finite stack
  alphabets.
* `main` states that such an algorithm exists. Its negation answers the question too.
-/

namespace OMA.S_permanent_deterministic_fptas

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- Self-delimiting code of a natural number. -/
def code (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

/-- Code of an integer: sign bit, then absolute value. -/
def encodeInt (k : ℤ) : List Bool :=
  decide (k < 0) :: code k.natAbs

/-- Code of a rational: numerator, then denominator (lowest terms). -/
def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ code x.den

/-- Code of an instance: `n`, the entries of `A` row by row, then `m` in unary. -/
def encodeInstance (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) : List Bool :=
  code n ++ ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => encodeRat (A i j))
    ++ List.replicate m true

/-- A deterministic polynomial-time algorithm outputs, for every nonnegative rational matrix `A`
and every `m ≥ 2`, a `(1 ± 1/m)`-approximation of `per A`. (A proof of the negation answers the
question too.) -/
theorem main : ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (m : ℕ), (∀ i j, 0 ≤ A i j) → 2 ≤ m →
      ∃ p : ℚ, g (encodeInstance n A m) = encodeRat p ∧
        (1 - 1 / (m : ℚ)) * A.permanent ≤ p ∧ p ≤ (1 + 1 / (m : ℚ)) * A.permanent := by
  sorry

end OMA.S_permanent_deterministic_fptas
