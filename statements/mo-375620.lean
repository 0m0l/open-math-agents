import Mathlib

/-!
# Question regarding elementary symmetric functions

Source: https://mathoverflow.net/questions/375620
Credit: @Aryan-Poonacha
Ask: How to prove the following equalities?
$$\sum_{k\ge1}\sum_{\substack{J \subseteq \mathbb N \\ J = \{i_1,\dots,i_k\}}}\big((-1)^{k-1}\sum_{j=1}^{k}x_{i_j}\big) = x_1 + x_2 + \cdots = e_1.$$
Omitted: the following formula for higher elementary symmetric functions.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are my own.
I use integer coefficients with the coefficientwise topology (formal convergence).
Variable indices start at zero. The outer index k represents subset size k+1.
The right side is specified by its defining sum of all variables.
-/
namespace OMA.S_mo_375620

open scoped MvPowerSeries.WithPiTopology

abbrev Series := MvPowerSeries ℕ ℤ

noncomputable def term (k : ℕ) (J : {J : Finset ℕ // J.card = k + 1}) : Series :=
  ((-1 : ℤ)^k) • ∑ j ∈ J.val, MvPowerSeries.X j

theorem main :
    ∃ (inner : ℕ → Series) (e₁ : Series),
      (∀ k : ℕ, HasSum (term k) (inner k)) ∧ HasSum inner e₁ ∧
        HasSum (fun j : ℕ => (MvPowerSeries.X j : Series)) e₁ := by
  sorry

end OMA.S_mo_375620
