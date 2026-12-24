import Mathlib

/-!
# Global characterization of modules locally free plus copies of the maximal ideal

Source: https://mathoverflow.net/questions/293277

Over a commutative Noetherian ring `R`, a finitely generated `R`-module `M` has the
property that for every maximal ideal `m`, the localization `M_m` is isomorphic over
`R_m` to a finite direct sum of copies of `R_m` and copies of the maximal ideal
`m R_m`, if and only if `M` embeds into a finitely generated projective `R`-module `P`
with semisimple cokernel `P / M` (equivalently, `M` fits into a short exact sequence
`0 → M → P → Q → 0` with `P` finitely generated projective and `Q` finitely generated
semisimple).
-/

namespace OMA.S_mo_293277

universe u

/-- At every maximal ideal `m` of `R`, the localization `M_m` is isomorphic over `R_m`
to a direct sum of finitely many copies of `R_m` and finitely many copies of the
maximal ideal `m R_m`. -/
def IsLocallyFreePlusMaximal (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal],
    ∃ a b : ℕ,
      Nonempty (LocalizedModule.AtPrime m M ≃ₗ[Localization.AtPrime m]
        (Fin a → Localization.AtPrime m) ×
        (Fin b → IsLocalRing.maximalIdeal (Localization.AtPrime m)))

/-- `M` embeds into a finitely generated projective `R`-module `P` with semisimple
cokernel `P / range f`. -/
def EmbedsInProjectiveWithSemisimpleCokernel (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
    Module.Finite R P ∧ Module.Projective R P ∧
    ∃ f : M →ₗ[R] P, Function.Injective f ∧
      IsSemisimpleModule R (P ⧸ LinearMap.range f)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      IsLocallyFreePlusMaximal R M ↔ EmbedsInProjectiveWithSemisimpleCokernel R M := by
  sorry

end OMA.S_mo_293277
