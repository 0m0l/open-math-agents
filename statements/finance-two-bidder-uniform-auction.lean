import Mathlib

/-!
# Two bidders, two uniform items: is a deterministic auction revenue-optimal?

Source: https://arxiv.org/abs/1404.2329
Credit: @SkylerIreland

Prove or disprove: `R_det = R*`, i.e. for two additive bidders with i.i.d. `U[0, 1]` values for two
items, lotteries cannot raise more revenue than deterministic dominant-strategy truthful auctions.
Bidders `i ∈ {1, 2}` have additive values `v_i = (v_{i1}, v_{i2})`; the four `v_{ij}` are
independent uniform on `[0, 1]`. A mechanism is a pair of bounded measurable maps
`x : [0, 1]^4 → [0, 1]^{2×2}`, `π : [0, 1]^4 → ℝ²` with `x_{1j}(v) + x_{2j}(v) ≤ 1` for both items
`j` and all `v`, such that for all `i`, true `v_i`, reports `w_i ∈ [0, 1]²` and `v_{-i}`:
(dominant-strategy truthfulness)
`∑_j v_{ij} x_{ij}(v_i, v_{-i}) - π_i(v_i, v_{-i}) ≥ ∑_j v_{ij} x_{ij}(w_i, v_{-i}) - π_i(w_i, v_{-i})`
and (ex-post individual rationality) `∑_j v_{ij} x_{ij}(v) - π_i(v) ≥ 0`. `R*` is the supremum of
`E[π_1(v) + π_2(v)]` over all such mechanisms and `R_det` the same over those with
`x_{ij}(v) ∈ {0, 1}`.

Bidders and items are `Fin 2` and `v i j` is the value of bidder `i` for item `j`. The maps are
given on all of `ℝ^4`, measurable there, with the conditions on the cube; the expectation is the
integral over the cube, which has volume `1`. The payment map is called `pay`.
-/

namespace OMA.S_finance_two_bidder_uniform_auction

open MeasureTheory

/-- Value profiles. -/
abbrev Profile := Fin 2 → Fin 2 → ℝ

/-- The cube `[0, 1]^4`. -/
def cube : Set Profile :=
  {v | ∀ i j, v i j ∈ Set.Icc (0 : ℝ) 1}

/-- `(x, pay)` is a mechanism. -/
def IsMechanism (x : Profile → Fin 2 → Fin 2 → ℝ) (pay : Profile → Fin 2 → ℝ) : Prop :=
  Measurable x ∧ Measurable pay ∧ (∃ M : ℝ, ∀ v ∈ cube, ∀ i, |pay v i| ≤ M) ∧
    ∀ v ∈ cube, (∀ i j, x v i j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, x v 0 j + x v 1 j ≤ 1) ∧
      (∀ i, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ Set.Icc (0 : ℝ) 1) →
        ∑ j, v i j * x (Function.update v i w) i j - pay (Function.update v i w) i ≤
          ∑ j, v i j * x v i j - pay v i) ∧
      ∀ i, 0 ≤ ∑ j, v i j * x v i j - pay v i

/-- The expected revenue. -/
noncomputable def revenue (pay : Profile → Fin 2 → ℝ) : ℝ :=
  ∫ v in cube, (pay v 0 + pay v 1)

/-- `R*`. -/
noncomputable def Rstar : ℝ :=
  sSup {r | ∃ x pay, IsMechanism x pay ∧ r = revenue pay}

/-- `R_det`. -/
noncomputable def Rdet : ℝ :=
  sSup {r | ∃ x pay, IsMechanism x pay ∧ (∀ v ∈ cube, ∀ i j, x v i j = 0 ∨ x v i j = 1) ∧
    r = revenue pay}

theorem main : Rdet = Rstar := by
  sorry

end OMA.S_finance_two_bidder_uniform_auction
