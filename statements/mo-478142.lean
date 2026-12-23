import Mathlib

/-!
# Is there anything like a Cech complex for calculating local cohomology over noncommutative rings?

Source: https://mathoverflow.net/questions/478142
Credit: @TeranUpchurch

Question (MathOverflow 478142): Is there anything like a Cech complex for
calculating local cohomology over noncommutative rings? The discussion on the
page recalls the commutative theory: for a commutative ring `R`, an ideal `I`,
and an `R`-module `M`, local cohomology `H_I^*(M)` is computed by the Cech
complex on generators of `I` tensored with `M`, and in degree zero
`H_I^0(M) = lim_n Hom_R(R/I^n, M)` (direct limit over the powers of `I`), a
definition confirmed in the comments to agree with the usual one under
Noetherian hypotheses.

Mathematical formulation and reading choices (all built directly from Mathlib):
* The statement below is the principal-ideal, degree-zero case of that
  commutative Cech computation, which is the algebraic mechanism at issue:
  for a commutative ring `R`, an element `a : R`, and an `R`-module `M`, the
  kernel of the localization map `M → M_a` at the powers of `a`
  (`LocalizedModule.mkLinearMap (Submonoid.powers a) M`) is the directed union
  of the annihilators of the powers of `a`,
  `⨆ n, ker (a^n • id)`, matching
  `lim_n Hom_R(R/(a^n), M) ≅ ⨆ n, {m : a^n • m = 0}`.
* Higher derived local cohomology, ideals needing several generators (higher
  Cech terms), general ideals, and the noncommutative setting of the title
  question are not formalized; nothing about them is claimed. Degenerate
  checks: if `a = 0` the union is all of `M` (the unit power `a^0 = 1` term is
  annihilator of `1`, and `a^1`-torsion already exhausts the kernel since
  localization at `0` is zero); if `a` is a unit both sides are `0`.
-/

namespace OMA.S_mo_478142

/-- MathOverflow 478142 (principal case of the commutative Cech computation of
`H^0` recalled on the page): the kernel of localization at the powers of `a`
is the directed union of the annihilators of the powers of `a`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (a : R) (M : Type) [AddCommGroup M] [Module R M],
      LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers a) M) =
        ⨆ n : ℕ, LinearMap.ker ((a ^ n) • (LinearMap.id : M →ₗ[R] M)) := by
  sorry

end OMA.S_mo_478142
