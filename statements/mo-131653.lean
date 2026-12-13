import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Powers of `x + x⁹ + x²⁵ + ⋯` over `𝔽₂` have exponents in one class mod 8

Source: https://mathoverflow.net/questions/131653, question body, Remark 1: for `N = 1`, the space
`M` is spanned by the odd powers of `f = x + x⁹ + x²⁵ + x⁴⁹ + ⋯` in `ℤ/2[[x]]`, "and each such
power lies in some `M_i`", where `M_i` consists of the series all of whose exponents are
`≡ i (mod 8)`.

Conventions: `f = ∑_{j ≥ 0} x^{(2j+1)²}` as a `PowerSeries (ZMod 2)`; "an exponent appears in
`g`" means its coefficient in `g` is nonzero.

Stated here: for every `k` (odd or not), every exponent that appears in `f ^ k` is congruent to
`k` mod 8; in particular each odd power of `f` lies in `M_i` for `i = k mod 8`.

Credit: @yhay81

Not stated here: that the mod 2 reductions of level 1 modular forms in `M` are spanned by the odd
powers of `f`, and the question's main ask (whether `M₁, M₃, M₅, M₇` span `M` for odd `N`).
-/

namespace OMA.S_mo_131653

open scoped Classical in
/-- `f = x + x⁹ + x²⁵ + x⁴⁹ + ⋯ = ∑_{j ≥ 0} x^{(2j+1)²}` over `ℤ/2`. -/
noncomputable def f : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => if ∃ j : ℕ, m = (2 * j + 1) ^ 2 then 1 else 0

theorem main : ∀ k m : ℕ, PowerSeries.coeff m (f ^ k) ≠ 0 → m % 8 = k % 8 := by
  sorry

end OMA.S_mo_131653
