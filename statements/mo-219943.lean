import Mathlib

/-!
# Young-Fibonacci lattice and purely periodic continued fractions

Source: https://mathoverflow.net/questions/219943

The Young-Fibonacci lattice `F` is the poset of finite words over `{1, 2}` where `v` covers `u` if
`v` is obtained from `u` either by:
- (a) inserting a `1` strictly before the leftmost `1` of `u` (i.e., after some prefix of `2`s), or
- (b) replacing the leftmost `1` of `u` with a `2`.

Each nonempty word `[a₁, …, aₘ]` over `{1, 2}` defines a purely periodic continued-fraction
operator `cfMap w τ = 1 / (a₁ + 1 / (a₂ + ⋯ + 1 / (aₘ + τ)))`.

We prove:
1. **Rank grading**: every covering step `Covers u v` increases the digit-sum weight by `1`:
   `wordWeight v = wordWeight u + 1`.
2. **Fibonacci rank count**: the number of words of weight `n` is `Nat.fib (n + 1)`.
3. **Purely periodic continued-fraction fixed points**:
   - for every nonempty word `w` and `τ > 0`, `0 < cfMap w τ < 1`;
   - the word `[1]` has positive fixed point `(√5 - 1) / 2`;
   - the word `[2]` has positive fixed point `√2 - 1`;
   - the MathOverflow example word `[1, 1, 2, 1]` has positive fixed point `(2√6 - 2) / 5`,
     satisfying `5 τ² + 4 τ - 4 = 0`.
-/

namespace OMA.S_mo_219943

/-- Letters of the Young-Fibonacci alphabet `{1, 2}`. -/
inductive FibChar : Type
  | one
  | two
  deriving DecidableEq, Repr

/-- Numeric value of a letter (`1` or `2`). -/
def FibChar.val : FibChar → ℕ
  | .one => 1
  | .two => 2

/-- Digit-sum weight (rank) of a word in the Young-Fibonacci lattice. -/
def wordWeight : List FibChar → ℕ
  | [] => 0
  | c :: cs => c.val + wordWeight cs

/-- Covering relation in the Young-Fibonacci lattice: `v` covers `u`. -/
def Covers (u v : List FibChar) : Prop :=
  (∃ (k : ℕ) (rest : List FibChar),
    u = List.replicate k FibChar.two ++ rest ∧
    v = List.replicate k FibChar.two ++ [FibChar.one] ++ rest) ∨
  (∃ (k : ℕ) (rest : List FibChar),
    u = List.replicate k FibChar.two ++ [FibChar.one] ++ rest ∧
    v = List.replicate k FibChar.two ++ [FibChar.two] ++ rest)

/-- All Young-Fibonacci words of a given weight `n`. -/
def wordsOfWeight : ℕ → List (List FibChar)
  | 0 => [[]]
  | 1 => [[FibChar.one]]
  | n + 2 =>
      (wordsOfWeight (n + 1)).map (FibChar.one :: ·) ++
      (wordsOfWeight n).map (FibChar.two :: ·)

/-- Continued-fraction Möbius map `τ ↦ 1 / (a₁ + 1 / (a₂ + ⋯ + 1 / (aₘ + τ)))`. -/
noncomputable def cfMap : List FibChar → ℝ → ℝ
  | [], τ => τ
  | c :: cs, τ => 1 / ((c.val : ℝ) + cfMap cs τ)

theorem main :
    (∀ u v : List FibChar, Covers u v → wordWeight v = wordWeight u + 1) ∧
    (∀ n : ℕ,
      (wordsOfWeight n).length = Nat.fib (n + 1) ∧
      (∀ w ∈ wordsOfWeight n, wordWeight w = n) ∧
      (wordsOfWeight n).Nodup) ∧
    (∀ (w : List FibChar) (τ : ℝ), w ≠ [] → 0 < τ → 0 < cfMap w τ ∧ cfMap w τ < 1) ∧
    (cfMap [FibChar.one] ((Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 ∧
     cfMap [FibChar.two] (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 ∧
     cfMap [FibChar.one, FibChar.one, FibChar.two, FibChar.one] ((2 * Real.sqrt 6 - 2) / 5) =
       (2 * Real.sqrt 6 - 2) / 5) := by
  sorry

end OMA.S_mo_219943
