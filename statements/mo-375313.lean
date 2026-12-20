import Mathlib

/-!
Source: https://mathoverflow.net/questions/375313

Let `K/k` be a finite Galois extension of number fields, with Galois group `G`
and unit group `U = (𝓞 K)ˣ`. The first cohomology group `H¹(G,U)` is isomorphic
to the group of Galois-invariant principal fractional ideals of `K`, modulo
the principal fractional ideals extended from `k`. This is the result from
Iwasawa's paper identified in the MathOverflow comment. It includes the case
of a Galois number field over `ℚ`.

We represent a nonzero principal fractional ideal by a generator in `Kˣ`
modulo multiplication by a unit of `𝓞 K`. Its Galois invariance means that
every conjugate of the generator differs from it by such a unit. The
cohomology group uses the usual multiplicative cocycles and coboundaries.
-/

namespace OMA.S_mo_375313

open groupCohomology
open scoped NumberField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

/-- The image of the ring-of-integers units in the field units. -/
def integralUnits : Subgroup Kˣ :=
  (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range

/-- The subgroup of multiplicative 1-cocycles taking values in integral units. -/
def unitCocycles : Subgroup ((K ≃ₐ[k] K) → Kˣ) where
  carrier := {f | IsMulCocycle₁ f ∧ ∀ σ, f σ ∈ integralUnits K}
  one_mem' := by
    refine ⟨fun g h => by simp, fun g => (integralUnits K).one_mem⟩
  mul_mem' := by
    rintro f g ⟨hf, hfU⟩ ⟨hg, hgU⟩
    refine ⟨?_, fun σ => (integralUnits K).mul_mem (hfU σ) (hgU σ)⟩
    intro σ τ
    change f (σ * τ) * g (σ * τ) = (σ • (f τ * g τ)) * (f σ * g σ)
    rw [hf σ τ, hg σ τ, smul_mul']
    ac_rfl
  inv_mem' := by
    rintro f ⟨hf, hfU⟩
    refine ⟨?_, fun σ => (integralUnits K).inv_mem (hfU σ)⟩
    intro σ τ
    change (f (σ * τ))⁻¹ = (σ • (f τ)⁻¹) * (f σ)⁻¹
    rw [hf σ τ, smul_inv', mul_inv_rev, mul_comm]

/-- The multiplicative coboundary of a field unit. -/
def delta : Kˣ →* ((K ≃ₐ[k] K) → Kˣ) where
  toFun x σ := (σ • x) / x
  map_one' := by ext σ; simp
  map_mul' x y := by
    funext σ
    change (σ • (x * y)) / (x * y) = ((σ • x) / x) * ((σ • y) / y)
    rw [smul_mul', mul_div_mul_comm]

/-- The generators of Galois-invariant principal fractional ideals.
The cocycle condition in this preimage holds for every field coboundary. -/
def invariantGenerators : Subgroup Kˣ := (unitCocycles k K).comap (delta k K)

/-- The coboundary of a generator of an invariant principal fractional ideal. -/
def invariantDelta : invariantGenerators k K →* unitCocycles k K :=
  (delta k K).subgroupComap (unitCocycles k K)

/-- The integral units among the invariant generators. -/
def integralGenerators : Subgroup (invariantGenerators k K) :=
  (integralUnits K).comap (invariantGenerators k K).subtype

/-- The invariant generators that come from nonzero elements of the base field. -/
def baseGenerators : Subgroup (invariantGenerators k K) :=
  (Units.map (algebraMap k K).toMonoidHom).range.comap (invariantGenerators k K).subtype

/-- The first cohomology of the integral units, in multiplicative form. -/
def unitH1 : Type :=
  unitCocycles k K ⧸ (integralGenerators k K).map (invariantDelta k K)

/-- Invariant principal fractional ideals modulo extended base principal ideals.
By the third isomorphism theorem, this quotient of generators first identifies
generators differing by integral units, then divides by extended base ideals. -/
def relativePrincipal : Type :=
  invariantGenerators k K ⧸ (integralGenerators k K ⊔ baseGenerators k K)

noncomputable instance : CommGroup (unitH1 k K) := by
  unfold unitH1
  infer_instance

noncomputable instance : CommGroup (relativePrincipal k K) := by
  unfold relativePrincipal
  infer_instance

theorem main : ∀ (k K : Type) [Field k] [Field K] [NumberField k] [NumberField K]
    [Algebra k K] [IsGalois k K], Nonempty (unitH1 k K ≃* relativePrincipal k K) := by
  sorry

end OMA.S_mo_375313
