import Mathlib

/-!
# A morphism of vector bundles that vanishes on every fibre of a flat morphism
Source: https://mathoverflow.net/questions/139028

Setting (affine-local form, which is enough because vanishing of a sheaf map is a local
property on `X`): `f : X = Spec R -> Y = Spec S` is a flat morphism of noetherian affine schemes,
`U, V` are vector bundles on `X`, i.e. finite projective `R`-modules `P, Q`, and
`phi : P -> Q` is `R`-linear.  The restriction of `phi` to the scheme-theoretic fibre `X_y`
over `y = p` is the base change `kappa(p) tensor_S P -> kappa(p) tensor_S Q`
(here `kappa(p) tensor_S P` is the module of sections of `U|X_y`).

The asker asks whether `phi|X_y = 0` for all `y` forces `phi = 0`.

Answer proved here:
* (positive) if `R` is reduced, then yes (flatness and noetherianity are not even needed);
* (negative) in general no, already for `Y = X`, `f = id`: whenever the noetherian ring `R`
  is not reduced there is `phi : R -> R` (multiplication by a nonzero nilpotent) with
  `phi|X_y = 0` for all `y` but `phi != 0`.  Hence for `f = id` the conclusion holds exactly
  when `R` is reduced.
-/

open TensorProduct

namespace OMA.S_mo_139028

/-- `phi` restricts to zero on every scheme-theoretic fibre `Spec (kappa(p) tensor_S R)`,
i.e. `kappa(p) tensor_S P -> kappa(p) tensor_S Q` is zero for every prime `p` of `S`. -/
def FiberVanishes (S R P Q : Type*) [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower S R P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower S R Q]
    (φ : P →ₗ[R] Q) : Prop :=
  ∀ p : PrimeSpectrum S,
    LinearMap.baseChange p.asIdeal.ResidueField (φ.restrictScalars S) = 0

theorem main :
    (∀ (S R P Q : Type) [CommRing S] [CommRing R] [Algebra S R]
      [IsNoetherianRing S] [IsNoetherianRing R] [Module.Flat S R] [IsReduced R]
      [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower S R P]
      [Module.Finite R P] [Module.Projective R P]
      [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower S R Q]
      [Module.Finite R Q] [Module.Projective R Q]
      (φ : P →ₗ[R] Q), FiberVanishes S R P Q φ → φ = 0) ∧
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R], ¬ IsReduced R →
      ∃ φ : R →ₗ[R] R, FiberVanishes R R R R φ ∧ φ ≠ 0) := by
  sorry

end OMA.S_mo_139028
