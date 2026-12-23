import Mathlib

/-!
# Explicit two-, three- and four-covering models from a rational point

Source: https://mathoverflow.net/questions/513896

For the short Weierstrass equation and a point P = (u,v) with v nonzero,
the functions 1, x, y, (y+v)/(x-u) give the model associated to 3(O)+(P).
The normalized coordinates represent the affine chart Z=1 and the two
points at infinity. The theorem also includes existence and uniqueness
of that normalization for every nonzero homogeneous solution.

Projection to x and t gives the plane cubic for 2(O)+(P). Completing the square in x gives the binary quartic
for (O)+(P). The covering map on the intersection of quadrics is Q ↦ 4Q−P. Over any field containing a fourth part of P
it becomes multiplication by four after a translation. The height formula
compares the canonical heights of Q and its image, using the parallelogram
identity. The Jacobian rows certify smoothness on every projective chart.
-/

namespace OMA.S_mo_513896

variable {K : Type} [Field K]

def curve (A B : K) : WeierstrassCurve.Affine K := ⟨0,0,0,A,B⟩

def originVec (K : Type) [Field K] : Fin 4 → K := ![0,0,1,0]
def markedVec (K : Type) [Field K] : Fin 4 → K := ![0,0,0,1]

def quadrics (A u v : K) (w : Fin 4 → K) : Prop :=
  w 3 * (w 1-u*w 0) = w 2*w 0+v*(w 0)^2 ∧
  w 3 * (w 2-v*w 0) = (w 1)^2+u*w 1*w 0+(u^2+A)*(w 0)^2

/-- Jacobian rows of the two homogeneous equations, in the order Z,X,Y,T. -/
def firstGradient (u v : K) (w : Fin 4 → K) : Fin 4 → K :=
  ![-u*w 3-w 2-2*v*w 0, w 3, -w 0, w 1-u*w 0]

def secondGradient (A u v : K) (w : Fin 4 → K) : Fin 4 → K :=
  ![-v*w 3-u*w 1-2*(u^2+A)*w 0, -2*w 1-u*w 0, w 3, w 2-v*w 0]

def normal (w : Fin 4 → K) : Prop := w 0 = 1 ∨ w = originVec K ∨ w = markedVec K

def model (A u v : K) := {w : Fin 4 → K // quadrics A u v w ∧ normal w}

/-- The affine parts of the degree-three plane model and the binary quartic. -/
def cubic (A u v x t : K) : Prop :=
  (x-u)*t^2-2*v*t = x^2+u*x+u^2+A

def quartic (A u v t z : K) : Prop :=
  z^2 = t^4-6*u*t^2-8*v*t-3*u^2-4*A

/-- The two points at infinity are distinguished by the original O and P. -/
inductive Compact (eqn : K → K → Prop) where
  | affine (x y : K) (h : eqn x y)
  | origin
  | marked

def affinePair {eqn : K → K → Prop} : Compact eqn → Option (K × K)
  | .affine x y _ => some (x,y)
  | .origin | .marked => none

def coordinateChanges {A u v : K} (toCubic : model A u v ≃ Compact (cubic A u v))
    (toQuartic : Compact (cubic A u v) ≃ Compact (quartic A u v)) : Prop :=
    (∀ w, w.val 0 = 1 → affinePair (toCubic w) = some (w.val 1,w.val 3)) ∧
    (∀ w, w.val = originVec K → toCubic w = .origin) ∧
    (∀ w, w.val = markedVec K → toCubic w = .marked) ∧
    toQuartic .origin = .origin ∧ toQuartic .marked = .marked ∧
    ∀ x t (h : cubic A u v x t),
      affinePair (toQuartic (.affine x t h)) = some (t,2*x+u-t^2)

noncomputable def coords (A B u v : K) (Q : (curve A B).Point) : Fin 4 → K := by
  classical
  exact match Q with
  | .zero => originVec K
  | .some x y _ =>
    if x = u then
      if y = v then markedVec K else ![1,x,y,(3*u^2+A)/(-2*v)]
    else ![1,x,y,(y+v)/(x-u)]

theorem main : ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (A B u v : K)
    [(curve A B).IsElliptic] (hP : (curve A B).Nonsingular u v), v ≠ 0 →
    (∀ w : Fin 4 → K, w ≠ 0 → quadrics A u v w →
      ∃! c : model A u v, ∃ a : K, a ≠ 0 ∧ w = a • c.val) ∧
    (∀ (c : model A u v) (a b : K),
      (∀ i, a*firstGradient u v c.val i + b*secondGradient A u v c.val i = 0) →
      a = 0 ∧ b = 0) ∧
    let P : (curve A B).Point := .some u v hP
    ∃ (encode : (curve A B).Point ≃ model A u v)
      (cover : model A u v → (curve A B).Point),
      (∀ Q, (encode Q).val = coords A B u v Q) ∧
      (∀ Q, cover (encode Q) = (4 : ℕ) • Q - P) ∧
      (∀ T, (4 : ℕ) • T = P → ∀ Q, cover (encode (Q+T)) = (4 : ℕ) • Q) ∧
      (∃ (toCubic : model A u v ≃ Compact (cubic A u v))
          (toQuartic : Compact (cubic A u v) ≃ Compact (quartic A u v))
          (cover₃ : Compact (cubic A u v) → (curve A B).Point)
          (cover₂ : Compact (quartic A u v) → (curve A B).Point),
        coordinateChanges toCubic toQuartic ∧
        ∀ Q, cover₃ (toCubic (encode Q)) = (3 : ℕ) • Q-P ∧
          cover₂ (toQuartic (toCubic (encode Q))) = (2 : ℕ) • Q-P) ∧
      (∀ (height : (curve A B).Point → ℝ), height 0 = 0 →
        (∀ X Y, height (X+Y)+height (X-Y) = 2*height X+2*height Y) →
        ∀ (n : ℕ) Q, height (n • Q-P) =
          (n : ℝ)*((n : ℝ)+1)*height Q+((n : ℝ)+1)*height P-(n : ℝ)*height (Q+P)) := by
  sorry

end OMA.S_mo_513896

