import OMAStatements.S_mo_381453

/-!
Separate the RH-strength upper inequality from the elementary lower one.
For the latter use a two-piece bound on psi from a multinomial coefficient,
and a lower sum retaining only terms with floor quotient at most 36.
The upper inequality H3 remains open.
-/
namespace OMA.R_mo_381453_R1
open OMA.S_mo_381453 ArithmeticFunction Finset

def H1 : Prop :=
  ∀ x : ℕ, (∑ i ∈ Icc 1 x, vonMangoldt i) ≤
    (if x ≤ 400 then (27:ℝ)/25 else 31/25) * x

def H2 : Prop :=
  ∀ x : ℕ, 7 < x →
    (if x ≤ 400 then (27:ℝ)/25 else 31/25) * x <
      ((∑ i ∈ Icc 1 x, if x/i ≤ 36 then M (x/i)^2 else 0 : ℤ) : ℝ)

def H3 : Prop :=
  ∀ x : ℕ, 7 < x →
    ((∑ i ∈ Icc 1 x, M (x/i)^2 : ℤ) : ℝ) < Real.log x.factorial

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_381453.main := by
  intro small large upper x hx
  refine ⟨lt_of_lt_of_le ((small x).trans_lt (large x hx)) ?_,upper x hx⟩
  apply Int.cast_le.mpr
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact sq_nonneg _

end OMA.R_mo_381453_R1
