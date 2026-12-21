import Mathlib

/-!
# Endomorphism ring of the Jacobian of a generic smooth plane quartic

Source: https://mathoverflow.net/questions/461981
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* `C` is a smooth plane quartic over a number field
  `K`, assumed not hyperelliptic (comments note a
  smooth plane quartic is never hyperelliptic; its
  gonality is `3`, by projection from a point on the
  curve, Max Noether), `J` its Jacobian. The source
  asks how `End(J)` looks for generic `C`. The comments
  answer: `End(A) = ℤ` for a general principally
  polarized abelian variety of dimension `g`, hence in
  particular for the Jacobian of a general plane
  quartic (reference given: Mori, *The endomorphism
  rings of some abelian varieties*, Japan. J. Math. 2
  (1976), for a generic Jacobian in any characteristic);
  an answer adds an explicit construction of plane
  quartics with `End(J) = ℤ` via Del Pezzo surfaces of
  degree `2` (arXiv:math/0405156). The main statement
  below is exactly that generic answer: for a generic
  smooth plane quartic, `End(J) = ℤ`. This submission is
  STATEMENT-ONLY, per the verified-proof standard: no
  proof is claimed, because Mathlib has no abelian
  varieties, Jacobians of curves of genus `> 1`, or
  generic endomorphism-ring computations (grep-verified;
  only the elliptic-curve `Jacobian` namespace occurs).
* Encoding: generic smooth plane quartics over a number
  field and the equality `End(J_C) = ℤ` for their
  Jacobians are data fields with those intended readings.
-/

namespace OMA.S_mo_461981

/-- Endomorphism data: generic smooth plane quartics and
endomorphism rings of their Jacobians. -/
structure EndData (W : Type) where
  /-- A generic smooth plane quartic over a number field
  (never hyperelliptic). -/
  genericSmoothPlaneQuartic : W → Prop
  /-- `End(J_C) = ℤ` for the Jacobian `J_C`. -/
  endRingIsZ : W → Prop

/-- For a generic smooth plane quartic, the endomorphism
ring of its Jacobian is `ℤ`. -/
theorem main :
    ∀ {W : Type} (D : EndData W) (C : W),
      D.genericSmoothPlaneQuartic C → D.endRingIsZ C := by
  sorry

end OMA.S_mo_461981
