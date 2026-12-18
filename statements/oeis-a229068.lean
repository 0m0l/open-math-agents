import Mathlib

/-!
# A229068: Number of standard Young tableaux of n cells and height <= 12

Source: https://oeis.org/A229068
Credit: @Jakeybakeypants

`a(n)` is the number of standard Young tableaux with `n` cells and at most
`12` rows (1, 1, 2, 4, 10, 26, 76, 232, 764, 2620, 9496, ...).  Equivalently
(the standard bijection, recorded in the OEIS entries of this family),
`a(n)` is the number of words `w` of length `n` over the alphabet
`{a_1, ..., a_12}` such that every prefix `z` of `w` satisfies
`#(z, a_1) >= #(z, a_2) >= ... >= #(z, a_12)`; this description is used as
the definition below (the letter of position `t` is the row of the cell
containing `t`).

Conjecture (Vaclav Kotesovec, in the OEIS entry): for tableaux with height
`<= k`, `a(n) ~ k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * Product_{j=1..k} Gamma(j/2)`;
set `k = 12` for this sequence.

The asymptotic equivalence is stated as: the ratio of `a(n)` to the right
hand side tends to `1` as `n` tends to infinity.
-/

namespace OMA.S_oeis_a229068

open Filter

/-- The number of words of length `n` over `Fin 12` in which, for every
prefix, the count of letter `j` is at most the count of letter `i`
whenever `i ≤ j`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {w : Fin n → Fin 12 | ∀ m ≤ n, ∀ i j : Fin 12, i ≤ j →
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card}

/-- Kotesovec's conjecture with `k = 12`. -/
theorem main :
    Tendsto
      (fun n : ℕ => (a n : ℝ) /
        ((12 : ℝ) ^ n / Real.pi ^ ((12 : ℝ) / 2) *
          ((12 : ℝ) / (n : ℝ)) ^ ((12 : ℝ) * (12 - 1) / 4) *
          ∏ j ∈ Finset.Icc (1 : ℕ) 12, Real.Gamma ((j : ℝ) / 2)))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a229068
