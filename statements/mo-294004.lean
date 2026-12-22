import Mathlib

/-!
Source: https://mathoverflow.net/questions/294004

For the unique short geodesic between two real two-planes, the question asks
for the initial velocity of the matrix of signed two-by-two minors. A choice
of orientation fixes the sign at the initial plane and is continued along
the curve. We use the standard principal-angle parametrization of Grassmann
geodesics: in paired principal orthonormal frames, the two columns rotate
at their respective principal angles. Ordering the angles loses no planes.
The angles are less than π/2, as permitted by the uniqueness assumption.
The formula endpointVelocity uses only the two minor matrices, through
matrix products, traces and scalar elementary functions. Repeated angles and
zero angles are allowed. The derivative is asserted for every matrix entry.
The formula sees the final plane only through its projector, so it does
not depend on how that plane is oriented. The side question about which
branch of mathematics studies this is not formalized.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_294004

open Matrix Real
open scoped Matrix

abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def minors {n : ℕ} (x y : V n) : M n := vecMulVec x y - vecMulVec y x

structure PrincipalFrames (n : ℕ) where
  x : V n
  y : V n
  u : V n
  v : V n
  α : ℝ
  β : ℝ
  angle_zero : 0 ≤ α
  angle_order : α ≤ β
  angle_short : β < π/2
  xx : x ⬝ᵥ x = 1
  yy : y ⬝ᵥ y = 1
  xy : x ⬝ᵥ y = 0
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  uv : u ⬝ᵥ v = 0
  xu : x ⬝ᵥ u = cos α
  yv : y ⬝ᵥ v = cos β
  xv : x ⬝ᵥ v = 0
  yu : y ⬝ᵥ u = 0

noncomputable def column {n : ℕ} (θ t : ℝ) (x u : V n) : V n :=
  fun i => cos (t*θ)*x i + sin (t*θ)/sin θ*(u i - cos θ*x i)

noncomputable def angleWeight (z : ℝ) : ℝ :=
  arccos (sqrt z) / (sqrt z * sqrt (1-z))

noncomputable def endpointVelocity {n : ℕ} (A B : M n) : M n :=
  let P := A*A.transpose
  let Q := B*B.transpose
  let T := P*Q
  let s := T.trace
  let d := sqrt (2*(T*T).trace-s^2)
  let z := (s+d)/2
  let w := (s-d)/2
  let m := (angleWeight z - angleWeight w)/(z-w)
  let K := (Q-T) * (angleWeight z • A + m • (T*A - z • A))
  K - K.transpose

theorem main : ∀ (n : ℕ) (F : PrincipalFrames n) (i j : Fin n),
    HasDerivAt (fun t : ℝ => minors (column F.α t F.x F.u)
      (column F.β t F.y F.v) i j)
      (endpointVelocity (minors F.x F.y) (minors F.u F.v) i j) 0 := by
  sorry

end OMA.S_mo_294004
