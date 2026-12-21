import Mathlib

/-!
# Two elementary steps in the sketch of Betts' bound for the `S`-unit equation

Source: https://mathoverflow.net/questions/195574, answer (score 1), which sketches Betts' bound
`N(S) ≤ 8 · 6^s · 2^(4^s)` for the number `N(S)` of rational `S`-unit solutions of `x + y = 1`,
`s = |S|`, following Betts (Compositio Math. 159, 2023). The question (no accepted answer) asks
whether Kim's method bounds the number of solutions of the `S`-unit equation.

Stated here, the two elementary steps of that sketch:
1. "If `2 ∉ S`, both `x` and `y` reduce to `1` modulo `2`, so there are no solutions": for a set
   `S` of primes with `2 ∉ S`, there are no `S`-units `x, y ∈ ℚ` with `x + y = 1`. An `S`-unit is
   a nonzero rational whose numerator and denominator have all their prime factors in `S`
   (`IsSUnit`; `Rat.num`, `Rat.den` are the reduced numerator and denominator).
2. The closing arithmetic: for every `s : ℕ` and real `p` with `3 ≤ p ≤ 2^(s+1)` (the range
   Bertrand's postulate gives for the least prime outside `S`),
   `3^s (p - 2 + (p - 1)/log p) 2^(4^s + 1) ≤ 8 · 6^s · 2^(4^s)` (`Real.log` is the natural log).

Credit: @yhay81

Not stated: Betts' theorem itself (the Chabauty–Kim Selmer-scheme dimension count and the zero
estimate for Coleman algebraic functions), and the question's other topics.
-/

namespace OMA.S_mo_195574

/-- `x` is an `S`-unit of `ℚ`: nonzero, with all prime factors of its reduced numerator and
denominator in `S`. -/
def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p ∣ x.num.natAbs ∨ p ∣ x.den) → p ∈ S

theorem main :
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ∉ S →
      ∀ x y : ℚ, IsSUnit S x → IsSUnit S y → x + y ≠ 1) ∧
    (∀ (s : ℕ) (p : ℝ), 3 ≤ p → p ≤ 2 ^ (s + 1) →
      3 ^ s * (p - 2 + (p - 1) / Real.log p) * 2 ^ (4 ^ s + 1) ≤ 8 * 6 ^ s * 2 ^ (4 ^ s)) := by
  sorry

end OMA.S_mo_195574
