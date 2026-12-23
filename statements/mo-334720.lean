import Mathlib

/-!
# Finite extensions of the formal Laurent series field C((t))
Source: https://mathoverflow.net/questions/334720

The hint in the question asks for all finite algebraic extensions of `C((t))`. We state the
classification: every finite field extension `L` of `C((t))` of degree `n` is isomorphic, as an
algebra over `C((t))`, to `C((t))[Y] / (Y^n - t)` (the field `C((t^(1/n)))`), and conversely
for every `n >= 1` the polynomial `Y^n - t` is irreducible, so there is exactly one extension of
each degree up to isomorphism. This is the input that makes the absolute Galois group of `C((t))`
equal to the profinite completion of `Z`, i.e. the same as the etale fundamental group of
`A^1 \ {0}` over `C`.
-/

open scoped LaurentSeries Polynomial

namespace OMA.S_mo_334720

/-- The uniformizer `t` of `C((t))`. -/
noncomputable abbrev tt : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ)

theorem main :
    (∀ n : ℕ, n ≠ 0 → Irreducible ((Polynomial.X : ℂ⸨X⸩[X]) ^ n - Polynomial.C tt)) ∧
    (∀ (L : Type) [Field L] [Algebra ℂ⸨X⸩ L] [FiniteDimensional ℂ⸨X⸩ L],
      Nonempty (L ≃ₐ[ℂ⸨X⸩]
        AdjoinRoot ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) - Polynomial.C tt))) := by
  sorry

end OMA.S_mo_334720
