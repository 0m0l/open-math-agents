import Mathlib

/-!
# A symmetric space with infinite orthogonal normalizer quotient

Source: https://mathoverflow.net/questions/490803

The counterexample is the round two-sphere times a flat complex line,
with the symmetric pair given by unit quaternions times the additive
complex numbers and the fixed circle subgroup. Geometrically the quotient
is CP¹ × ℂ with its product Hermitian symmetric metric. In the embedded
group model below, tangent vectors are velocities of curves, and the
adjoint action is the derivative of group conjugation. The orthogonal
normalizer quotient contains infinitely many cosets from rotations of the
flat complex factor. The sphere factor has nontrivial isotropy and curvature.
-/

open scoped Quaternion ContDiff Manifold

namespace HolonomyGroupModel

noncomputable section

abbrev A := ℍ × ℂ

def groupModel : Set A := {p | ‖p.1‖ = 1}

def groupMul (p q : A) : A := (p.1 * q.1, p.2 + q.2)

def groupInv (p : A) : A := (star p.1, -p.2)

def groupOne : A := (1, 0)

def quatFlip (q : ℍ) : ℍ := ⟨q.re, q.imI, -q.imJ, -q.imK⟩

def sigma (p : A) : A := (quatFlip p.1, -p.2)

def fixedModel : Set A := {p | p ∈ groupModel ∧ sigma p = p}

abbrev UnitQuaternions := Metric.sphere (0 : ℍ) 1
abbrev G := UnitQuaternions × Multiplicative ℂ

instance quaternionFinrank : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin⟩

abbrev groupCharts := (𝓡 3).prod 𝓘(ℝ, ℂ)

instance complexMultiplicativeCharts : ChartedSpace ℂ (Multiplicative ℂ) :=
  inferInstanceAs (ChartedSpace ℂ ℂ)

def embed (p : G) : A := (p.1, p.2.toAdd)

/-- The embedded model carries the indicated Lie group and compact fixed subgroup. -/
def IsSymmetricPair : Prop :=
  ConnectedSpace G ∧ IsManifold groupCharts ∞ G ∧ Set.range embed = groupModel ∧
    LieGroup groupCharts ∞ G ∧
      embed 1 = groupOne ∧
      (∀ p q, embed (p * q) = groupMul (embed p) (embed q)) ∧
      (∀ p, embed p⁻¹ = groupInv (embed p)) ∧
      ∃ s : G ≃* G, ContMDiff groupCharts groupCharts ∞ s ∧
        Function.Involutive s ∧ (∀ p, embed (s p) = sigma (embed p)) ∧
        ∃ K : Subgroup G, IsCompact (K : Set G) ∧
          (K : Set G) = {p | s p = p} ∧ embed '' (K : Set G) = fixedModel

end

end HolonomyGroupModel

namespace OMA.S_mo_490803

open HolonomyGroupModel

abbrev V := WithLp 2 (ℂ × ℂ)
abbrev O := V ≃ₗᵢ[ℝ] V

/-- Velocities of curves in SU(2) × ℂ at the identity. -/
def tangentAtOne : Set A :=
  {v | ∃ c : ℝ → A, c 0 = groupOne ∧ (∀ t, c t ∈ groupModel) ∧ HasDerivAt c v 0}

/-- Velocities at the identity of curves in the compact fixed subgroup. -/
def fixedTangent : Set A :=
  {v | ∃ c : ℝ → A, c 0 = groupOne ∧ (∀ t, c t ∈ fixedModel) ∧ HasDerivAt c v 0}

/-- The negative tangent eigenspace of the symmetric involution. -/
def negativeTangent : Set A := {v | v ∈ tangentAtOne ∧ sigma v = -v}

/-- The two off-axis quaternion coordinates and the two flat coordinates. -/
def tangentVector : V →ₗ[ℝ] A where
  toFun x := (⟨0, 0, x.fst.re, x.fst.im⟩, x.snd)
  map_add' x y := by
    apply Prod.ext
    · apply QuaternionAlgebra.ext
      · change (0 : ℝ) = 0 + 0
        simp
      · change (0 : ℝ) = 0 + 0
        simp
      · rfl
      · rfl
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · apply QuaternionAlgebra.ext
      · change (0 : ℝ) = r * 0
        simp
      · change (0 : ℝ) = r * 0
        simp
      · change (r • x.fst).re = r * x.fst.re
        exact Complex.smul_re r x.fst
      · change (r • x.fst).im = r * x.fst.im
        exact Complex.smul_im r x.fst
    · rfl

/-- Conjugation in the quaternion group, differentiated in the ambient model. -/
noncomputable def adjoint (k v : A) : A := (k.1 * v.1 * star k.1, v.2)

def IsIsotropy (T : O) : Prop :=
  ∃ k ∈ fixedModel, ∀ x, tangentVector (T x) = adjoint k (tangentVector x)

theorem main :
    IsSymmetricPair ∧
    (∀ (c : ℝ → A) v, HasDerivAt c v 0 → HasDerivAt (sigma ∘ c) (sigma v) 0) ∧
    fixedTangent = {v | v ∈ tangentAtOne ∧ sigma v = v} ∧
    (∀ k ∈ fixedModel, ∀ (c : ℝ → A) v, HasDerivAt c v 0 →
      HasDerivAt (fun t => groupMul (groupMul k (c t)) (groupInv k)) (adjoint k v) 0) ∧
    Set.range tangentVector = negativeTangent ∧ Function.Injective tangentVector ∧
    (∀ k ∈ fixedModel, ∃ T : O, ∀ x, tangentVector (T x) = adjoint k (tangentVector x)) ∧
    (∃ x ∈ negativeTangent, ∃ y ∈ negativeTangent, x.1 * y.1 ≠ y.1 * x.1) ∧
    ∃ K : Subgroup O, (∀ T, T ∈ K ↔ IsIsotropy T) ∧
      (∃ T ∈ K, T ≠ 1) ∧ Infinite (Subgroup.normalizer (K : Set O) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set O))) := by
  sorry

end OMA.S_mo_490803
