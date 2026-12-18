import Mathlib

/-!
# Explicit isomorphism E x E^(1) -> Weil restriction of E, and the induced involutions
Source: https://mathoverflow.net/questions/340012
Notation of the question: `K` plays the role of the quadratic extension `F_{p^2} = F_p(s)`, `s^2 = γ`,
`a = a0 + a1 s`, `b = b0 + b1 s`, and `E^(1)` has the conjugate coefficients `a0 - a1 s`, `b0 - b1 s`
(since `s^p = -s`). A point of `E x E^(1)` is `(x0, y0, x1, y1)`; a point of the affine model
`W ⊂ A^4` of the Weil restriction is `(u0, u1, v0, v1)` with `x0 = u0 + u1 s`, `y0 = v0 + v1 s`.

The claim (answering the first two bullets of the question), over any field `K` with `2 ≠ 0` and
`s ≠ 0`:
1. the explicit polynomial maps `toW` and `fromW` are mutually inverse bijections of `K^4`, and
   `(x0,y0,x1,y1)` lies on `E x E^(1)` iff `toW (x0,y0,x1,y1)` lies on the two equations of `W`
   (so they restrict to an isomorphism `E x E^(1) ≅ W` over `K`);
2. the involution `[-1]` of `E` (resp. `[-1]^(1)` of `E^(1)`) is, in the coordinates of `W`,
   `(u0,u1,v0,v1) ↦ (u0,u1,-s v1,-v0/s)` (resp. `(u0,u1,s v1,v0/s)`).
-/

namespace OMA.S_mo_340012

/-- The two equations of the affine model `W` of the question, `γ = s^2`. -/
def OnW {K : Type*} [Field K] (s a0 a1 b0 b1 : K) (p : K × K × K × K) : Prop :=
  p.2.2.1 ^ 2 + s ^ 2 * p.2.2.2 ^ 2
      = p.1 ^ 3 + 3 * s ^ 2 * p.1 * p.2.1 ^ 2 + a0 * p.1 + a1 * s ^ 2 * p.2.1 + b0 ∧
    2 * p.2.2.1 * p.2.2.2
      = s ^ 2 * p.2.1 ^ 3 + 3 * p.1 ^ 2 * p.2.1 + a0 * p.2.1 + a1 * p.1 + b1

/-- `(x0,y0,x1,y1)` lies on `E x E^(1)`. -/
def OnEE {K : Type*} [Field K] (s a0 a1 b0 b1 : K) (p : K × K × K × K) : Prop :=
  p.2.1 ^ 2 = p.1 ^ 3 + (a0 + a1 * s) * p.1 + (b0 + b1 * s) ∧
    p.2.2.2 ^ 2 = p.2.2.1 ^ 3 + (a0 - a1 * s) * p.2.2.1 + (b0 - b1 * s)

/-- `(x0,y0,x1,y1) ↦ (u0,u1,v0,v1)`. -/
def toW {K : Type*} [Field K] (s : K) (p : K × K × K × K) : K × K × K × K :=
  ((p.1 + p.2.2.1) / 2, (p.1 - p.2.2.1) / (2 * s), (p.2.1 + p.2.2.2) / 2, (p.2.1 - p.2.2.2) / (2 * s))

/-- `(u0,u1,v0,v1) ↦ (x0,y0,x1,y1)`. -/
def fromW {K : Type*} [Field K] (s : K) (q : K × K × K × K) : K × K × K × K :=
  (q.1 + q.2.1 * s, q.2.2.1 + q.2.2.2 * s, q.1 - q.2.1 * s, q.2.2.1 - q.2.2.2 * s)

theorem main : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 → ∀ s a0 a1 b0 b1 : K, s ≠ 0 →
    (∀ p, fromW s (toW s p) = p) ∧ (∀ q, toW s (fromW s q) = q) ∧
    (∀ p, OnEE s a0 a1 b0 b1 p ↔ OnW s a0 a1 b0 b1 (toW s p)) ∧
    (∀ q, OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q)) ∧
    (∀ x0 y0 x1 y1 : K,
      toW s (x0, -y0, x1, y1) =
        ((toW s (x0, y0, x1, y1)).1, (toW s (x0, y0, x1, y1)).2.1,
          -s * (toW s (x0, y0, x1, y1)).2.2.2, -(toW s (x0, y0, x1, y1)).2.2.1 / s)) ∧
    (∀ x0 y0 x1 y1 : K,
      toW s (x0, y0, x1, -y1) =
        ((toW s (x0, y0, x1, y1)).1, (toW s (x0, y0, x1, y1)).2.1,
          s * (toW s (x0, y0, x1, y1)).2.2.2, (toW s (x0, y0, x1, y1)).2.2.1 / s)) := by
  sorry

end OMA.S_mo_340012
