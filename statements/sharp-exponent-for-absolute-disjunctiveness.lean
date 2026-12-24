import Mathlib

/-!
# Is the binary counting bound sharp for simultaneous word coverage in every base?

Source: https://lefttosolve.com/p/sharp-exponent-for-absolute-disjunctiveness (the question of
this community proposal, which sharpens https://mathoverflow.net/questions/501755)

Put c₀ = log 5 / log 4. Does there exist a single x ∈ [0, 1) such that for every pair of
integers b, n ≥ 2, the first ⌊b^(n c₀)⌋ fractional digits of x in base b contain every word in
{0, …, b − 1}^n as a contiguous block? The terminating expansion (followed by zeros) is used
when there is a choice. Leading zeros count, overlaps are allowed, and the entire block must lie
in the prefix.

The exponent c₀ is the binary counting bound: the four binary words of length 2 need at least
five digits, and 2^(2 c₀) = 5. The proposal asks whether the optimal exponent of
MathOverflow 501755 equals c₀ with a witness at the endpoint itself.

Conventions:
- The source asks a yes/no question and conjectures neither answer. main states the positive
  answer (some x works), so a disproof of main is the negative answer.
- x is a real number with 0 ≤ x < 1 (Set.Ico 0 1), so its fractional part is x itself.
- Digits are Mathlib's Real.digits x b : ℕ → Fin b, where Real.digits x b i is
  ⌊x * b^(i+1)⌋₊ mod b, the (i+1)-th digit after the point: indices start at 0. On [0, 1) this
  is the greedy expansion, which is the terminating one at b-adic rationals (1/2 in base 2 is
  0.1000…), as the source asks.
- A word of length n over {0, …, b − 1} is a function w : Fin n → Fin b with letters
  w 0, …, w (n − 1). All b^n words are quantified, including those that start with 0.
- The block starting at index j is the digits with indices j, …, j + n − 1. It lies in the
  first L digits iff j + n ≤ L. Each word gets its own start j, so blocks may overlap.
- L = ⌊b^(n c₀)⌋₊ uses the real power (Real.rpow) of the base b ≥ 2. As b^(n c₀) > 0, the
  natural floor is the usual floor. Real arithmetic is exact: L = 5 for b = n = 2 and L = 11
  for b = 2, n = 3, the deadlines 5 and 11 the proposal mentions.
- b and n are natural numbers with 2 ≤ b and 2 ≤ n. The instance binder [NeZero b] that
  Real.digits needs follows from 2 ≤ b and restricts nothing.

Not stated here: the proposal's supporting remarks (the compactness argument, the forced binary
start 01100010111 or its complement, an interval on which every constraint with b^n ≤ 49 holds,
and a feasibility estimate at exponent 32/25) are background, not part of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_sharp_exponent_for_absolute_disjunctiveness

/-- The binary counting bound `c₀ = log 5 / log 4`. -/
noncomputable def c₀ : ℝ := Real.log 5 / Real.log 4

theorem main :
    ∃ x : ℝ, x ∈ Set.Ico 0 1 ∧
      ∀ (b : ℕ) [NeZero b], 2 ≤ b → ∀ n : ℕ, 2 ≤ n → ∀ w : Fin n → Fin b,
        ∃ j : ℕ, j + n ≤ ⌊(b : ℝ) ^ ((n : ℝ) * c₀)⌋₊ ∧
          ∀ i : Fin n, Real.digits x b (j + (i : ℕ)) = w i := by
  sorry

end OMA.S_sharp_exponent_for_absolute_disjunctiveness
