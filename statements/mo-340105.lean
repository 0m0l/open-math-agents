import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LaurentSeries

/-!
# Fontaine - Wintenberger field of norms and imperfect case

Source: https://mathoverflow.net/questions/340105

Given a complete discrete valued field `K` whose residue field `k` has prime characteristic `p`
and imperfectness degree `[k : k^p] = p^d` (with `0 < d` in the imperfect case), Scholl's field of
norms for a Kummer extension `K_∞ / K` is isomorphic to the formal Laurent series field
`k⸨X⸩` (`LaurentSeries k`).

The question asks whether, analogously to the perfect case, every finite separable field
extension `L` of `k⸨X⸩` can be written in the form `k_L⸨X'⸩` (`LaurentSeries kL`) as a
`k`-algebra for some finite separable extension `kL` of `k`.

Because every field `k` of characteristic `p` arises as the residue field of a complete discrete
valued field (such as `k⸨T⸩`, with any `p`-basis lifting to constant units), the question is
stated directly for `k` and `LaurentSeries k`.
-/

namespace OMA.S_mo_340105

/-- Claim that for every imperfect field `k` of prime characteristic `p` with `[k : k^p] = p^d`
(`0 < d`), every finite separable extension `L` of `k⸨X⸩` is `k`-algebra isomorphic to `kL⸨X'⸩`
for some finite separable extension `kL` of `k`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 0 < d →
      ∀ (k : Type) [Field k] [CharP k p],
        Module.finrank (frobenius k p).fieldRange k = p ^ d →
        ∀ (L : Type) [Field L] [Algebra (LaurentSeries k) L] [Algebra k L]
          [IsScalarTower k (LaurentSeries k) L]
          [FiniteDimensional (LaurentSeries k) L] [Algebra.IsSeparable (LaurentSeries k) L],
          ∃ (kL : Type) (_ : Field kL) (_ : Algebra k kL)
            (_ : FiniteDimensional k kL) (_ : Algebra.IsSeparable k kL),
            Nonempty (L ≃ₐ[k] LaurentSeries kL) := by
  sorry

end OMA.S_mo_340105
