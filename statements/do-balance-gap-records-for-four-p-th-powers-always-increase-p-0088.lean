import Mathlib

/-!
# Do balance-gap records for four `p`-th powers always increase by one, for `p ≥ 4`?

Source: https://github.com/nmicic/four-square-balance/blob/v1.0.0/problems/four-like-powers-balance-record-jumps/README.md
Credit: @SkylerIreland

Fix an integer `p ≥ 2`. Let `R_p` be the set of positive integers `n` with a representation
`n = a^p + b^p + c^p + d^p`, `0 ≤ a ≤ b ≤ c ≤ d` integers. For `n ∈ R_p` let `M_p(n)` be the least
possible largest root `d`, and `L_p(n)` the least nonnegative integer `m` with `4 m^p ≥ n`. The
balance gap is `g_p(n) = M_p(n) - L_p(n)`. A (strict) record location is an `r ∈ R_p` with
`g_p(r) > g_p(k)` for every `k ∈ R_p` smaller than `r`; its height is `g_p(r)` (the first record is
at `1`, height `0`).

Revised question (N. Micic, 16 December 2026): prove or disprove that for every integer `p ≥ 4`,
if `r < s` are record locations with no record location strictly between them, then
`g_p(s) = g_p(r) + 1`. (False for `p = 2`: records at `224` and `384` have heights `4` and `6`;
false for `p = 3`, with a skip at height `2789`.)

The gap is taken in `ℤ` (it is never negative, as `n ≤ 4 d^p` for every representation).
-/

namespace OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088

/-- `n = a^p + b^p + c^p + d^p` with `0 ≤ a ≤ b ≤ c ≤ d`: a representation with largest root `d`. -/
def HasRep (p n d : ℕ) : Prop :=
  ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ n = a ^ p + b ^ p + c ^ p + d ^ p

/-- `n ∈ R_p`: `n` is a positive integer with such a representation. -/
def InR (p n : ℕ) : Prop := 0 < n ∧ ∃ d, HasRep p n d

/-- `M_p(n)`: the least possible largest root `d` of a representation of `n`. -/
noncomputable def M (p n : ℕ) : ℕ := sInf {d | HasRep p n d}

/-- `L_p(n)`: the least nonnegative integer `m` with `4 m^p ≥ n`. -/
noncomputable def L (p n : ℕ) : ℕ := sInf {m | n ≤ 4 * m ^ p}

/-- The balance gap `g_p(n) = M_p(n) - L_p(n)`. -/
noncomputable def gap (p n : ℕ) : ℤ := (M p n : ℤ) - (L p n : ℤ)

/-- A (strict) record location: `r ∈ R_p` with `g_p(r) > g_p(k)` for every `k ∈ R_p`, `k < r`. -/
def IsRecord (p r : ℕ) : Prop := InR p r ∧ ∀ k, InR p k → k < r → gap p k < gap p r

theorem main : ∀ p : ℕ, 4 ≤ p → ∀ r s : ℕ, r < s → IsRecord p r → IsRecord p s →
    (∀ t, r < t → t < s → ¬ IsRecord p t) → gap p s = gap p r + 1 := by
  sorry

end OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088
