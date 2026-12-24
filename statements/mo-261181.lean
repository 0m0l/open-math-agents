import Mathlib

/-!
# Gluing symplectic manifolds

Source: https://mathoverflow.net/questions/261181

We resolve the paradox in applying the McCarthy-Wolfson symplectic gluing theorem to glue two
copies of the standard symplectic 4-ball `B^4 ⊂ (ℂ^2, ω)` along their boundary `S^3` equipped
with the Hopf `S^1`-action.

Concretely, on `ℂ × ℂ ≅ ℝ^4` with the standard real inner product `realInner` and standard
symplectic 2-form `omega (u, v) = Im(conj u₁ · v₁ + conj u₂ · v₂)` (i.e. `dx₁ ∧ dy₁ + dx₂ ∧ dy₂`),
consider the unit 3-sphere `S3 = {z : ℂ × ℂ | realInner z z = 1}` (the boundary of the unit
4-ball `B^4`), its tangent spaces `tangentS3 z = {v | realInner z v = 0}`, and the two opposite
Hopf `S^1`-actions `hopfAction s θ (z₁, z₂) = (e^{i s θ} z₁, e^{i s θ} z₂)` for `s ∈ {1, -1}`
with infinitesimal generators `hopfVec s (z₁, z₂) = (s i z₁, s i z₂)`.

We formalize all three parts explaining the exact hypothesis that fails:
1. (Compatibility and side reversal): Both Hopf actions (`s = 1` and `s = -1`) preserve `S3`,
   are `omega`-compatible (for every `z ∈ S3`, `ker(omega|_{T_z S3}) = ℝ · hopfVec s z`), and
   for every transverse vector `X ∈ ℂ × ℂ`, `omega (hopfVec s z) X = -s * realInner z X`.
   Hence reversing the `S^1`-action (`s = -1` vs `s = 1`, corresponding to negating the
   Hamiltonian `H ↦ -H`) swaps whether `B^4` is the negative side `M^-` (`omega(v_H, X) > 0`
   iff `X` points outward, `realInner z X > 0`) or the positive side `M^+` (`omega(v_H, X) > 0`
   iff `X` points inward, `realInner z X < 0`).
2. (Obstruction to gluing): No `C^2` map `f` defined on an open neighborhood `U` of `S3` in
   `ℂ × ℂ` can simultaneously map `S3` into `S3`, intertwine the `M^-` Hopf action `s = -1`
   with the `M^+` Hopf action `s = 1` (`f (hopfAction (-1) θ z) = hopfAction 1 θ (f z)`), and
   induce a symplectomorphism on the symplectic reductions (`omega (Df_z u) (Df_z v) = omega u v`
   for all `z ∈ S3` and `u, v ∈ T_z S3`). Thus the McCarthy-Wolfson requirement that the
   `S^1`-equivariant identification of the two separating hypersurfaces `j₁(N)` and `j₂(N)`
   induces a symplectomorphism of their symplectic reductions fails.
3. (Sharpness of the obstruction): Individually, the identity map preserves `S3`, the same
   Hopf action, and `omega|_{S3}` (so the two reductions are abstractly symplectomorphic), while
   complex conjugation `(z₁, z₂) ↦ (conj z₁, conj z₂)` is a smooth diffeomorphism of `S3`
   intertwining `hopfAction (-1)` with `hopfAction 1` that negates the reduced symplectic form
   (`omega (Df_z u) (Df_z v) = -omega u v`).
-/

namespace OMA.S_mo_261181

/-- Standard real inner product on `ℂ × ℂ ≅ ℝ^4`. -/
def realInner (u v : ℂ × ℂ) : ℝ :=
  (starRingEnd ℂ u.1 * v.1 + starRingEnd ℂ u.2 * v.2).re

/-- Standard symplectic 2-form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` on `ℂ × ℂ ≅ ℝ^4`. -/
def omega (u v : ℂ × ℂ) : ℝ :=
  (starRingEnd ℂ u.1 * v.1 + starRingEnd ℂ u.2 * v.2).im

/-- The unit 3-sphere `S^3 = ∂B^4 ⊂ ℂ × ℂ`. -/
def S3 : Set (ℂ × ℂ) :=
  {z | realInner z z = 1}

/-- The tangent space `T_z S^3` at a point `z ∈ S^3`. -/
def tangentS3 (z : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {v | realInner z v = 0}

/-- Oriented Hopf `S^1`-action on `ℂ × ℂ` with orientation sign `s` (`s = 1` standard,
`s = -1` reversed). -/
noncomputable def hopfAction (s : ℝ) (θ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((s * θ : ℝ) * Complex.I) * z.1,
   Complex.exp ((s * θ : ℝ) * Complex.I) * z.2)

/-- Infinitesimal generator `v_H` of the Hopf `S^1`-action with orientation sign `s`. -/
def hopfVec (s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((s : ℂ) * Complex.I * z.1, (s : ℂ) * Complex.I * z.2)

/-- A map `f : ℂ × ℂ → ℂ × ℂ` preserves the restricted symplectic form `omega|_{S3}` (equivalently
for an `S^1`-equivariant map, the induced map on the symplectic reduction `S^3 / S^1` preserves
the reduced symplectic form). -/
def PreservesReducedOmega (f : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ z ∈ S3, ∀ u ∈ tangentS3 z, ∀ v ∈ tangentS3 z,
    omega (fderiv ℝ f z u) (fderiv ℝ f z v) = omega u v

/-- A map `f : ℂ × ℂ → ℂ × ℂ` negates the restricted symplectic form `omega|_{S3}` (anti-symplectic
on the symplectic reduction `S^3 / S^1`). -/
def NegatesReducedOmega (f : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ z ∈ S3, ∀ u ∈ tangentS3 z, ∀ v ∈ tangentS3 z,
    omega (fderiv ℝ f z u) (fderiv ℝ f z v) = -omega u v

theorem main :
    (∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ z ∈ S3,
      (∀ θ : ℝ, hopfAction s θ z ∈ S3) ∧
      HasDerivAt (fun θ : ℝ => hopfAction s θ z) (hopfVec s z) 0 ∧
      hopfVec s z ∈ tangentS3 z ∧
      (∀ v ∈ tangentS3 z, (∀ w ∈ tangentS3 z, omega v w = 0) ↔ ∃ c : ℝ, v = c • hopfVec s z) ∧
      (∀ X : ℂ × ℂ, omega (hopfVec s z) X = -s * realInner z X)) ∧
    (∀ (U : Set (ℂ × ℂ)) (f : ℂ × ℂ → ℂ × ℂ),
      IsOpen U → S3 ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ z ∈ S3, f z ∈ S3) →
      (∀ z ∈ S3, ∀ θ : ℝ, f (hopfAction (-1) θ z) = hopfAction 1 θ (f z)) →
      PreservesReducedOmega f →
      False) ∧
    (∃ f₁ : ℂ × ℂ → ℂ × ℂ,
      ContDiff ℝ ⊤ f₁ ∧ Function.Bijective f₁ ∧
      (∀ z ∈ S3, f₁ z ∈ S3) ∧
      (∀ z ∈ S3, ∀ θ : ℝ, f₁ (hopfAction 1 θ z) = hopfAction 1 θ (f₁ z)) ∧
      PreservesReducedOmega f₁) ∧
    (∃ f₂ : ℂ × ℂ → ℂ × ℂ,
      ContDiff ℝ ⊤ f₂ ∧ Function.Bijective f₂ ∧
      (∀ z ∈ S3, f₂ z ∈ S3) ∧
      (∀ z ∈ S3, ∀ θ : ℝ, f₂ (hopfAction (-1) θ z) = hopfAction 1 θ (f₂ z)) ∧
      NegatesReducedOmega f₂) := by
  sorry

end OMA.S_mo_261181
