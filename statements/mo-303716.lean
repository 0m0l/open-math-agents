import Mathlib

/-!
# MathOverflow 303716: Is Videla's solution of Hilbert's tenth problem for rational functions over field of characteristic 2 wrong?

Source: https://mathoverflow.net/questions/303716
Credit: @YevhenDiachenko0

The asker doubts Lemma 2.1 of Videla's paper: for a finite field F of characteristic 2 and
x in F(t), x lies in {t^(2^s) : s >= 1} iff there are u, v, w, s in F(t) with
x + t = u^2 + u, u = w^2 + t, x^(-1) + t^(-1) = v^2 + v, v = s^2 + t^(-1).
The question singles out this claim: the doubts are that the lemma, as quoted in the post, is false.
`main` states exactly that: the lemma does not hold for every finite field F of characteristic 2.
F(t) is `RatFunc F`, t is `RatFunc.X`; the inverse is Lean's field inverse (0⁻¹ = 0), which only
matters at x = 0. The title's wider question (the whole undecidability proof) is not formalized.
-/

namespace OMA.S_mo_303716

theorem main : ¬ ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (x : RatFunc F),
    (∃ n : ℕ, 1 ≤ n ∧ x = RatFunc.X ^ (2 ^ n)) ↔
    ∃ u v w s : RatFunc F, x + RatFunc.X = u ^ 2 + u ∧ u = w ^ 2 + RatFunc.X ∧
      x⁻¹ + RatFunc.X⁻¹ = v ^ 2 + v ∧ v = s ^ 2 + RatFunc.X⁻¹ := by
  sorry

end OMA.S_mo_303716
