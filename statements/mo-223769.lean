import Mathlib

/-!
# A line bundle on one fibre of a flat family need not extend to a neighbourhood
Source: https://mathoverflow.net/questions/223769

The asker: given a flat family `f : X -> T` and a vector bundle `F_t` on the fibre `X_t`, can `F_t` be
extended to a vector bundle on `f^{-1}(U)` for some open neighbourhood `U` of `t`?  The answer is no.

Counterexample (affine, total space the plane `Spec Q[x,y]`): `T = Spec Q[t]` and `f` is given by
`t = y^2 - x^3`.  The ring `B = Q[x][y]` is free over `Q[t]`, so `f` is flat, and the fibre over `t = 0`
is the cuspidal cubic `Spec (B / (y^2 - x^3))`, whose Picard group is non-trivial.  The claim: there is
an invertible module `M` (a line bundle) on the fibre such that for every principal open neighbourhood
`D(g)` of `0` (`g(0) ≠ 0`; every open neighbourhood of `0` contains one), `M` is not the restriction of
any invertible module on `f^{-1}(D(g)) = Spec (B_{g(t)})`.  Here `Bg` is any localization of `B` at
the element `g(t)` and `φ` any ring map `Bg -> Fib` compatible with the projection `B -> Fib`
(the restriction to the fibre).  Since the fibre has rank one, an extension as a vector bundle of any
rank is the same as an extension as a line bundle.
-/

namespace OMA.S_mo_223769

open Polynomial CommRing

/-- The total space: `B = Q[x][y]`, the polynomial ring in `y` over `Q[x]`; `x = C X`, `y = X`. -/
abbrev B : Type := Polynomial (Polynomial ℚ)

/-- The function `t = y^2 - x^3` on the total space. -/
noncomputable abbrev tt : B := (X : B) ^ 2 - C ((X : Polynomial ℚ) ^ 3)

/-- The coordinate ring of the fibre over `t = 0`: the cuspidal cubic. -/
abbrev Fib : Type := B ⧸ Ideal.span {tt}

theorem main : ∃ M : Pic Fib, ∀ g : Polynomial ℚ, g.eval 0 ≠ 0 →
    ∀ (Bg : Type) [CommRing Bg] [Algebra B Bg] [IsLocalization.Away (aeval tt g) Bg]
      (φ : Bg →+* Fib), φ.comp (algebraMap B Bg) = Ideal.Quotient.mk (Ideal.span {tt}) →
      ∀ N : Pic Bg, Pic.mapRingHom φ N ≠ M := by
  sorry

end OMA.S_mo_223769
