import Mathlib

/-!
# Analytic Rank, Rank Inequality, and l-Primary Torsion for BSD

Source: https://mathoverflow.net/questions/238488 (question body and answers
noting that Tate-Milne gives `r_alg <= r_an`, so analytic rank `0` implies
algebraic rank `0`, Gross-Zagier gives `r_alg >= 1` for `r_an = 1` forcing
`r_alg = 1`, and finiteness of `Sha(A)[l^inf]` governs weak BSD).

This statement formalizes three exact foundational pillars:
1. **Rank inequality consequences:** for `r_alg r_an : ℕ` with `r_alg ≤ r_an`,
   `r_an = 0 → r_alg = 0`, and `r_an = 1 → 1 ≤ r_alg → r_alg = 1`.
2. **Analytic rank characterization:** if `L : ℂ → ℂ` satisfies
   `L s = (s - 1) ^ r * g s` with `g` analytic everywhere and `g 1 ≠ 0`, then
   `∀ k < r, iteratedDeriv k L 1 = 0` and `iteratedDeriv r L 1 = r! * g 1 ≠ 0`.
3. **Group-theoretic `l`-primary torsion core:** for an additive abelian group `S`
   and a prime `l`, if the `l`-torsion subgroup `{x : S // l • x = 0}` is trivial,
   then the entire `l`-primary subgroup `{x : S // ∃ k : ℕ, l ^ k • x = 0}` is trivial;
   and if `A` is a finite abelian group (`Fintype A`), then every element has finite
   order dividing `Fintype.card A` (the algebraic rank `0` torsion case).

What is not formalized: the Gross-Zagier formula, Yun-Zhang higher derivatives,
or Tate-Milne's theorem for abelian varieties over function fields.

Credit: @yhay81
-/

namespace OMA.S_mo_238488

theorem main : (∀ (r_alg r_an : ℕ), r_alg ≤ r_an → (r_an = 0 → r_alg = 0) ∧ (r_an = 1 → 1 ≤ r_alg → r_alg = 1)) ∧ (∀ (L g : ℂ → ℂ) (r : ℕ), (∀ z : ℂ, AnalyticAt ℂ g z) → (∀ s : ℂ, L s = (s - 1) ^ r * g s) → g 1 ≠ 0 → (∀ k < r, iteratedDeriv k L 1 = 0) ∧ iteratedDeriv r L 1 = (r.factorial : ℂ) * g 1 ∧ iteratedDeriv r L 1 ≠ 0) ∧ (∀ (S : Type) [AddCommGroup S] (l : ℕ), 0 < l → (∀ x : S, l • x = 0 → x = 0) → ∀ (x : S) (k : ℕ), (l ^ k) • x = 0 → x = 0) ∧ (∀ (A : Type) [AddCommGroup A] [Fintype A] (x : A), Fintype.card A • x = 0) := by sorry

end OMA.S_mo_238488
