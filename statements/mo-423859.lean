import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/423859

An exact classification in which unimodality occurs: the rank sizes of finite
unions of symmetric saturated chains in ranks 0 through d. A chain beginning
in rank j ends in rank d-j, so c j counts its multiplicity and the displayed
sum counts exactly the chains meeting rank i. Multiplicities may be zero.
-/
namespace OMA.S_mo_423859

theorem main : ∀ (d : ℕ) (a : ℕ → ℕ),
    (∃ c : ℕ → ℕ, ∀ i ≤ d,
      a i = ∑ j ∈ Finset.range (min i (d-i) + 1), c j) ↔
    (∀ i ≤ d, a i = a (d-i)) ∧
      (∀ i, 2*(i+1) ≤ d → a i ≤ a (i+1)) := by
  sorry

end OMA.S_mo_423859
