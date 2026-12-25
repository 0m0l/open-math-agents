import Mathlib

/-!
# The Weak Exponential Time Hypothesis

Source: https://doi.org/10.1007/BF02090776
Credit: @nlhoahiep

Question, as the problem states it: "Prove or refute the Weak Exponential Time Hypothesis
(variable-count Weak ETH): for no fixed constant ε ∈ (0,1) is there a deterministic algorithm
deciding 3-SAT on v variables in time 2^{O(v^{1−ε})} · poly(L), where L is the input length."

Conventions:
* A literal is a variable index with a sign (`ℕ × Bool`, `true` for positive), a clause a list of
  literals, and a 3-CNF formula a list of clauses of at most three literals each. `Sat` is
  satisfiability by an assignment of the variables.
* `v φ` is the number of variables, taken as one more than the largest index used, and the input is
  the bit string `encode φ`, whose length is the input length `L`: the clauses in order, each
  literal written as a variable index in binary of a fixed width and a sign.
* The algorithm is Mathlib's `FinTM2`, run with `TM2OutputsInTime` so that the number of steps is
  explicit, with every stack alphabet finite. "Deciding 3-SAT in time `2^{O(v^{1−ε})} · poly(L)`" is:
  constants `C, c` and, for every formula, an answer within `C · 2 ^ ⌈C · v ^ (1 − ε)⌉ · L ^ c`
  steps that is correct.

`main` states the hypothesis (no such algorithm for any `ε ∈ (0,1)`). Its negation is an algorithm
of that running time, which refutes it.
-/

namespace OMA.S_weak_exponential_time_hypothesis

open Turing

/-- A literal: a variable index and a sign (`true` positive). -/
abbrev Lit := ℕ × Bool

/-- A 3-CNF formula: clauses of at most three literals. -/
abbrev CNF := List (List Lit)

/-- The assignment satisfies the formula. -/
def Sat (φ : CNF) (a : ℕ → Bool) : Prop :=
  ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

/-- The formula is satisfiable. -/
def IsSat (φ : CNF) : Prop := ∃ a, Sat φ a

/-- The number of variables: one more than the largest index used. -/
def numVars (φ : CNF) : ℕ := ((φ.flatMap fun c => c.map Prod.fst).foldr max 0) + 1

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of a formula; its length is the input length `L`. -/
def encode (φ : CNF) : List Bool :=
  (φ.map fun c => List.replicate c.length true ++ [false] ++
    (c.map fun l => bitsOfNat (numVars φ + 1) l.1 ++ [l.2]).flatten).flatten

/-- The machine answers `b` on the encoded formula within `t` steps. -/
def AnswersIn (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (φ : CNF) (t : ℕ)
    (b : Bool) : Prop :=
  Nonempty (TM2OutputsInTime M ((encode φ).map e.invFun) (some ([b].map e'.invFun)) t)

/-- The Weak Exponential Time Hypothesis: 3-SAT has no such subexponential algorithm. -/
theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ¬ ∃ (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (C c : ℕ),
      (∀ k, Finite (M.Γ k)) ∧
      ∀ φ : CNF, (∀ cl ∈ φ, cl.length ≤ 3) →
        ∃ b : Bool,
          AnswersIn M e e' φ
            (C * 2 ^ ⌈(C : ℝ) * (numVars φ : ℝ) ^ (1 - ε)⌉₊ * (encode φ).length ^ c) b ∧
          (b = true ↔ IsSat φ) := by
  sorry

end OMA.S_weak_exponential_time_hypothesis
