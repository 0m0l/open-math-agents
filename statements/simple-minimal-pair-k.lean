import Mathlib

/-!
# Two complex sequences that are never complex at the same time

Source: https://arxiv.org/abs/2611.38265
Credit: @nlhoahiep

Question, as the problem states it: "K(s) is the length of the shortest self-delimiting program for
the word s, and x|n is the word of the first n bits of the infinite sequence x. Are there sequences
x and y and a constant c such that for every n at least one of K(x|n) ≤ K(n) + c and
K(y|n) ≤ K(n) + c holds, while neither x nor y has this property for all n alone (with any
constant)?"

Conventions:
* A self-delimiting machine is a partial computable map of bit strings (`Partrec`) whose domain is
  prefix-free and which produces every word; `K_f(s)` is the least length of an `f`-program for `s`.
  `K` is a universal prefix-free complexity when it is `K_f` for such an `f` and dominates every
  machine up to an additive constant (`IsUniversalK`); no construction of such a `K` is assumed,
  and `main` is stated for every one of them (they agree up to a constant, and the property asked
  about is constant-free).
* `x|n` (written `initSeg x n`) is the word of the first `n` bits of `x : ℕ → Bool`, and `K(n)` is `K` of `n` written in
  binary.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_simple_minimal_pair_k

/-- A self-delimiting (prefix-free) machine: a partial computable map of bit strings whose domain
is an antichain for the prefix order, and which produces every word. -/
def IsMachine (f : List Bool →. List Bool) : Prop :=
  Partrec f ∧ (∀ p q, p ≠ q → (f p).Dom → (f q).Dom → ¬ p <+: q) ∧ ∀ s, ∃ p, s ∈ f p

/-- `K_f(s)`: the length of a shortest `f`-program for `s`. -/
noncomputable def KM (f : List Bool →. List Bool) (s : List Bool) : ℕ :=
  sInf {l | ∃ p : List Bool, p.length = l ∧ s ∈ f p}

/-- `K` is a universal prefix-free complexity: it is `K_f` for a machine `f`, and it dominates
every machine up to an additive constant. -/
def IsUniversalK (K : List Bool → ℕ) : Prop :=
  (∃ f, IsMachine f ∧ K = KM f) ∧ ∀ g, IsMachine g → ∃ c, ∀ s, K s ≤ KM g s + c

/-- `n` in binary, least significant bit first (`K(n)` is `K` of this word). -/
def binary (n : ℕ) : List Bool := (List.range (Nat.size n)).map n.testBit

/-- The initial segment of `x` of length `n` (its first `n` bits). -/
def initSeg (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i

/-- `x` is "simple at every length" for `K`, up to some constant. -/
def IsSimple (K : List Bool → ℕ) (x : ℕ → Bool) : Prop :=
  ∃ c, ∀ n, K (initSeg x n) ≤ K (binary n) + c

/-- Two sequences that take turns at being simple, neither simple on its own. -/
theorem main : ∀ K : List Bool → ℕ, IsUniversalK K →
    ∃ (x y : ℕ → Bool) (c : ℕ),
      (∀ n, K (initSeg x n) ≤ K (binary n) + c ∨ K (initSeg y n) ≤ K (binary n) + c) ∧
      ¬ IsSimple K x ∧ ¬ IsSimple K y := by
  sorry

end OMA.S_simple_minimal_pair_k
