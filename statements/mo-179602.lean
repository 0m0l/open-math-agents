import Mathlib

/-!
# Image of the typenorm contains the squares

Source: https://mathoverflow.net/questions/179602

Given a cyclic CM-field `K` of degree 4 over `ℚ` (a cyclic Galois extension `K/ℚ` of degree 4
that is a totally imaginary quadratic extension of its totally real quadratic subfield `K₀`),
let `σ` be a generator of `Gal(K/ℚ)` and define the typenorm map `m : Cl(𝓞 K) → Cl(𝓞 K)`
by `m([I]) = [I · σ(I)]`. The question asks whether the image of `m` contains all squares
in `Cl(𝓞 K)`.
-/

open NumberField

namespace OMA.S_mo_179602

/-- The action of `σ ∈ Gal(K/ℚ)` on nonzero ideals of `𝓞 K`. -/
noncomputable def idealMap {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (I : nonZeroDivisors (Ideal (𝓞 K))) : nonZeroDivisors (Ideal (𝓞 K)) :=
  ⟨Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) I.1,
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp I.2
        ((Ideal.map_eq_bot_iff_of_injective
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).mp h)⟩

/-- The induced action of `σ ∈ Gal(K/ℚ)` on the ideal class group `Cl(𝓞 K)`,
sending `[I]` to `[σ(I)]` (independent of the choice of nonzero ideal representative). -/
noncomputable def galoisAct {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (c : ClassGroup (𝓞 K)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 (idealMap σ (ClassGroup.mk0_surjective c).choose)

/-- The typenorm map `m([I]) = [I · σ(I)]` on the ideal class group `Cl(𝓞 K)`. -/
noncomputable def typenorm {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (c : ClassGroup (𝓞 K)) : ClassGroup (𝓞 K) :=
  c * galoisAct σ c

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [NumberField.IsCMField K],
      Module.finrank ℚ K = 4 →
      ∀ (σ : K ≃ₐ[ℚ] K), Subgroup.zpowers σ = ⊤ →
        ∀ c : ClassGroup (𝓞 K), ∃ x : ClassGroup (𝓞 K), typenorm σ x = c ^ 2 := by
  sorry

end OMA.S_mo_179602
