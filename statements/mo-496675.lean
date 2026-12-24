import Mathlib

/-!
# An O'Neill contraction that varies along a principal fibre

Source: https://mathoverflow.net/questions/496675
Book reference: Besse, *Einstein Manifolds*, §9.63 and Chapter 9(F).

The bundle is the trivial principal bundle over the Euclidean plane with group
the unit quaternions, `Sp(1)`, with any positive scale of its round bi-invariant
metric. The action is right multiplication in the group coordinate. The metric
and fields extend from the embedded manifold to `Ambient`. At a unit quaternion
the tangent vectors have quaternion component perpendicular to that quaternion,
by differentiation of the unit-sphere equation. The bracket of tangent fields
is computed by differentiating the ambient extensions along tangent vectors.

On each fibre the quaternion coordinate is an isometry to the scaled round
sphere. The projection onto the two real coordinates sends the two given
orthonormal horizontal fields to the standard basis of the Euclidean plane.
The Koszul pairing tests total geodesicity since the fundamental fields span
the vertical space and the horizontal fields span its metric complement.

This addresses assertions (1) and (2) in the question. With a fixed Lie-algebra
generator the two points compared are on one fibre. Conjugating the generator
by the same unit quaternion changes the contraction at the first point. The
contraction also fails to be a scalar multiple of the vertical metric there.
-/

open Metric VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace OMA.S_mo_496675

abbrev Q := Quaternion ℝ
abbrev Group := sphere (0 : Q) 1
abbrev Ambient := ℝ × ℝ × Q
abbrev Total := ℝ × ℝ × Group

instance : Fact (Module.finrank ℝ Q = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

def embedding (p : Total) : Ambient := (p.1, p.2.1, p.2.2)

def tangent (p V : Ambient) : Prop := ⟪p.2.2, V.2.2⟫ = 0

def axis : Q := ⟨0, 1, 0, 0⟩

def transverse : Q := ⟨0, 0, 1, 0⟩

def imaginary : Submodule ℝ Q where
  carrier := {u | u.re = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.re + y.re = 0; rw [hx, hy, add_zero]
  smul_mem' := by intro c x hx; change c * x.re = 0; rw [hx, mul_zero]

/-- The Lie bracket at the identity, obtained from the left-invariant fields
`q ↦ q * u` by differentiation. -/
def quatBracket (u v : Q) : Q := u * v - v * u

def verticalPart (p V : Ambient) : Ambient :=
  (0, 0, V.2.2 + (p.1 * V.2.1) • (axis * p.2.2))

def metric (s : ℝ) (p V W : Ambient) : ℝ :=
  V.1 * W.1 + V.2.1 * W.2.1 + s * ⟪(verticalPart p V).2.2, (verticalPart p W).2.2⟫

def hX (_ : Ambient) : Ambient := (1, 0, 0)

def hY (p : Ambient) : Ambient := (0, 1, -(p.1 • (axis * p.2.2)))

def horizontal (i : Fin 2) : Ambient → Ambient := if i = 0 then hX else hY

def fund (u : Q) (p : Ambient) : Ambient := (0, 0, p.2.2 * u)

def rightMul (q : Group) (p : Ambient) : Ambient := (p.1, p.2.1, p.2.2 * (q : Q))

def action (q : Group) (p : Total) : Total := (p.1, p.2.1, p.2.2 * q)

/-- Twice the horizontal pairing of the second fundamental form of the fibre
with `horizontal i`, written using the Koszul formula and fundamental fields. -/
def koszul (s : ℝ) (i : Fin 2) (p : Ambient) (u v : Q) : ℝ :=
  let H := horizontal i
  let U := fund u
  let V := fund v
  fderiv ℝ (fun x => metric s x (V x) (H x)) p (U p) +
    fderiv ℝ (fun x => metric s x (H x) (U x)) p (V p) -
      fderiv ℝ (fun x => metric s x (U x) (V x)) p (H p) -
        metric s p (U p) (lieBracket ℝ V H p) +
          metric s p (V p) (lieBracket ℝ H U p) + metric s p (H p) (lieBracket ℝ U V p)

def oneillHH (p : Ambient) (i j : Fin 2) : Ambient :=
  (1 / 2 : ℝ) • verticalPart p (lieBracket ℝ (horizontal i) (horizontal j) p)

def oneillHV (s : ℝ) (p : Ambient) (i : Fin 2) (u : Q) : Ambient :=
  ∑ j : Fin 2, (-metric s p (fund u p) (oneillHH p i j)) • horizontal j p

def contraction (s : ℝ) (p : Ambient) (u v : Q) : ℝ :=
  ∑ i : Fin 2, metric s p (oneillHV s p i u) (oneillHV s p i v)

/-- The specific bundle and metric satisfy the geometric conditions of the
question. `tangent` uses the ambient characterization of tangent vectors to
the unit sphere, and fibre tangents have both real base components zero. -/
structure Geometry (s : ℝ) : Prop where
  groupSmooth : LieGroup (𝓡 3) ∞ Group
  groupCompact : IsCompact (sphere (0 : Q) 1)
  groupConnected : IsConnected (sphere (0 : Q) 1)
  bracketRestriction : ∀ p u v, lieBracket ℝ (fund u) (fund v) p = fund (quatBracket u v) p
  bracketClosed : ∀ u v : Q, u ∈ imaginary → v ∈ imaginary → quatBracket u v ∈ imaginary
  bracketNonabelian : quatBracket axis transverse ≠ 0
  noProperNonzeroLieIdeals : ∀ W : Submodule ℝ Q, W ≤ imaginary →
    (∀ u v : Q, u ∈ W → v ∈ imaginary → quatBracket u v ∈ W) → W = ⊥ ∨ W = imaginary
  smooth : ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient => metric s z.1 z.2.1 z.2.2)
  symmetric : ∀ p V W, metric s p V W = metric s p W V
  additive : ∀ p V V' W, metric s p (V + V') W = metric s p V W + metric s p V' W
  homogeneous : ∀ p (c : ℝ) V W, metric s p (c • V) W = c * metric s p V W
  positive : ∀ p V, V ≠ 0 → 0 < metric s p V V
  rightInvariant : ∀ (p : Total) q V W,
    metric s (embedding (action q p)) (rightMul q V) (rightMul q W) = metric s (embedding p) V W
  verticalRound : ∀ p (V W : Q), metric s p (0, 0, V) (0, 0, W) = s * ⟪V, W⟫
  verticalLeftInvariant : ∀ (q : Group) p (V W : Q),
    metric s p (0, 0, (q : Q) * V) (0, 0, (q : Q) * W) = metric s p (0, 0, V) (0, 0, W)
  split : ∀ p V, V = V.1 • hX p + V.2.1 • hY p + verticalPart p V
  horizontalTangent : ∀ p i, tangent p (horizontal i p)
  verticalProjectionTangent : ∀ p V, tangent p V → tangent p (verticalPart p V)
  horizontalProjects : ∀ p i,
    ((horizontal i p).1, (horizontal i p).2.1) = if i = 0 then (1, 0) else (0, 1)
  horizontalOrtho : ∀ p i (V : Q), metric s p (horizontal i p) (0, 0, V) = 0
  horizontalOrthonormal : ∀ p i j,
    metric s p (horizontal i p) (horizontal j p) = if i = j then 1 else 0
  fundamentalTangent : ∀ p u, u.re = 0 → tangent p (fund u p)
  fundamentalSpans : ∀ (p : Total) (v : Q), tangent (embedding p) (0, 0, v) →
    ∃ u : Q, u.re = 0 ∧ fund u (embedding p) = (0, 0, v)
  fundamentalExponential : ∀ (u : Q) (_ : u.re = 0) (t : ℝ), NormedSpace.exp (t • u) ∈ sphere (0 : Q) 1
  fundamentalDerivative : ∀ (p : Ambient) (u : Q),
    HasDerivAt (fun t : ℝ => p.2.2 * NormedSpace.exp (t • u)) (fund u p).2.2 0
  totallyGeodesic : ∀ (p : Total) i u v, u.re = 0 → v.re = 0 → koszul s i (embedding p) u v = 0
  mixedAdjoint : ∀ p i j u,
    metric s p (oneillHV s p i u) (horizontal j p) = -metric s p (fund u p) (oneillHH p i j)

theorem main : ∀ s : ℝ, 0 < s → Geometry s ∧
    ∃ (p : Total) (q : Group) (u : Q), u.re = 0 ∧
      contraction s (embedding p) u u ≠ contraction s (embedding (action q p)) u u ∧
      (let v := (q : Q) * u * ((q⁻¹ : Group) : Q)
       v.re = 0 ∧ contraction s (embedding p) u u ≠ contraction s (embedding p) v v) ∧
      ¬ ∃ c : ℝ, ∀ v w : Q, v.re = 0 → w.re = 0 →
        contraction s (embedding p) v w = c * metric s (embedding p) (fund v (embedding p))
          (fund w (embedding p)) := by
  sorry

end OMA.S_mo_496675
