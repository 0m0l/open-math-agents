import Mathlib

/-!
MathOverflow 479070
Source: https://mathoverflow.net/questions/479070/blackboard-framing-for-embedded-surfaces
Credit: @asieke

Question: is every framed surface `Σ`, i.e. every link cobordism embedded in `ℝ³ × [0,1]` together
with a nowhere vanishing normal vector field, isotopic to a blackboard framed one, that is, one whose
framing lies in `ℝ² × [0,1]` for some plane `ℝ² ⊂ ℝ³`?

`main` is this question and nothing more. Its scope:
* Compactness: a link cobordism is compact, so `EmbeddedCobordism` is compact, and `main` says nothing about
  non-compact surfaces such as an open disk.
* Boundary: the boundary is `L₀ ∪ L₁`, where `Lᵢ = Σ ∩ (ℝ³ × {i})`, and the surface is transverse to the two
  slices there. An isotopy preserves the slices but may move the links inside them.

The accompanying proof contains further results, which are not part of `main` (namespace `OMA.Aux`):
* Diagrams, `diagram_iff`: a framed cobordism is isotopic to one whose framing is inherited from an immersed
  diagram (blackboard for `P = e^⊥`, and `e` is nowhere tangent) if and only if the surface is orientable. So for
  non-orientable surfaces this stronger criterion always fails, while `main` still holds.
* The open disk in the addendum of the question, `openDisk_version`: the interior (height `< 1`, i.e. `r² < 1`)
  of the neat disk `t = (1 + r²) / 2 ≤ 1`, with any framing that extends to a smooth nowhere zero field on the
  closed disk, can be moved by an ambient isotopy to a surface framed by an immersed diagram, in particular
  blackboard framed. `twist_openDisk_version` is the case of a framing modelled on the picture, whose
  projection vanishes exactly along one circle. Framings of the open disk without such an extension are not
  covered.
-/

open scoped ContDiff
open Set Filter Topology

namespace OMA.S_mo_479070

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `ℝ³ × ℝ`, containing the slab `ℝ³ × [0,1]`. The second component is the cobordism direction. -/
abbrev E : Type := R3 × ℝ

/-- The slab `ℝ³ × [0,1]`. -/
def slab : Set E := {x | 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- A smooth compact surface neatly embedded in `ℝ³ × [0,1]`, i.e. an embedded cobordism from the
link `L₀ = Σ ∩ (ℝ³ × {0})` to the link `L₁ = Σ ∩ (ℝ³ × {1})`. Near each of its points the surface is
the part inside the slab of a regular zero set of a smooth `ℝ²`-valued function `F`; at points of the
two boundary slices the zero set is transverse to the slice. The field `tangent` records the
tangent planes `T_x Σ = ker dF_x` (it is determined by the carrier at all points of the carrier).
The surface is not assumed to be orientable, connected or nonempty. -/
structure EmbeddedCobordism where
  carrier : Set E
  isCompact : IsCompact carrier
  subset_slab : carrier ⊆ slab
  tangent : E → Submodule ℝ E
  regular : ∀ x ∈ carrier, ∃ F : E → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ F ∧
    Function.Surjective (fderiv ℝ F x) ∧
    (∀ᶠ y in 𝓝 x, y ∈ carrier ↔ (F y = 0 ∧ y ∈ slab)) ∧
    (∀ᶠ y in 𝓝 x, y ∈ carrier → tangent y = LinearMap.ker (fderiv ℝ F y).toLinearMap) ∧
    ((x.2 = 0 ∨ x.2 = 1) → ∃ u ∈ tangent x, u.2 ≠ 0)

/-- The Euclidean inner product of `ℝ³ × ℝ = ℝ⁴`. -/
noncomputable def dot (u w : E) : ℝ := inner ℝ u.1 w.1 + u.2 * w.2

/-- A framing: a smooth normal vector field, i.e. a smooth vector field which at every point of the
surface is nonzero and orthogonal to the tangent plane. (A smooth field on the compact surface is the
restriction of a smooth field on the ambient space; only the values on the surface are relevant.) -/
structure EmbeddedCobordism.Framing (S : EmbeddedCobordism) where
  field : E → E
  smooth : ContDiff ℝ ∞ field
  ne_zero : ∀ x ∈ S.carrier, field x ≠ 0
  normal : ∀ x ∈ S.carrier, ∀ u ∈ S.tangent x, dot (field x) u = 0

/-- A smooth ambient isotopy of `ℝ³ × [0,1]` starting at the identity and preserving
the slab and each of its two boundary slices. -/
structure AmbientIsotopy where
  toFun : ℝ → E → E
  invFun : ℝ → E → E
  smooth_toFun : ContDiff ℝ ∞ (fun p : ℝ × E => toFun p.1 p.2)
  smooth_invFun : ContDiff ℝ ∞ (fun p : ℝ × E => invFun p.1 p.2)
  left_inv : ∀ s x, invFun s (toFun s x) = x
  right_inv : ∀ s x, toFun s (invFun s x) = x
  zero : ∀ x, toFun 0 x = x
  slab_iff : ∀ s x, toFun s x ∈ slab ↔ x ∈ slab
  bottom_iff : ∀ s x, (toFun s x).2 = 0 ↔ x.2 = 0
  top_iff : ∀ s x, (toFun s x).2 = 1 ↔ x.2 = 1

/-- A framed embedded cobordism. -/
structure FramedCobordism where
  surface : EmbeddedCobordism
  framing : surface.Framing

/-- Two framed cobordisms are isotopic if the time-one map `h` of an ambient isotopy of `ℝ³ × [0,1]`
carries the first surface onto the second one, its differential carries tangent planes to tangent
planes, and the framing is altered accordingly: the normal vector of the second surface at `h x` is
the orthogonal projection to the normal plane of the pushed normal vector `dh (v x)`, i.e. the two
differ by a tangent vector (the framing of `B` is orthogonal to the tangent planes by definition). -/
def FramedCobordism.Isotopic (A B : FramedCobordism) : Prop :=
  ∃ H : AmbientIsotopy, H.toFun 1 '' A.surface.carrier = B.surface.carrier ∧
    ∀ x ∈ A.surface.carrier,
      B.surface.tangent (H.toFun 1 x) =
        (A.surface.tangent x).map (fderiv ℝ (H.toFun 1) x).toLinearMap ∧
      B.framing.field (H.toFun 1 x) - fderiv ℝ (H.toFun 1) x (A.framing.field x) ∈
        B.surface.tangent (H.toFun 1 x)

/-- A framed cobordism is blackboard framed if its framing sits in `P × ℝ` for some plane
`P = e^⊥ ⊂ ℝ³`. This is the definition of the source; it makes sense for all surfaces. -/
def FramedCobordism.IsBlackboard (A : FramedCobordism) : Prop :=
  ∃ e : R3, e ≠ 0 ∧ ∀ x ∈ A.surface.carrier, inner ℝ e (A.framing.field x).1 = 0

/-- Every framed link cobordism in `ℝ³ × [0,1]` is isotopic to a blackboard framed one, i.e. to one whose
framing sits in `P × ℝ` for some plane `P ⊂ ℝ³`. There is no hypothesis on the surface (it may be
non-orientable) and nothing is claimed about the projection of the surface to `P × [0,1]`. -/
theorem main : ∀ A : FramedCobordism, ∃ B : FramedCobordism, A.Isotopic B ∧ B.IsBlackboard := by
  sorry

end OMA.S_mo_479070
