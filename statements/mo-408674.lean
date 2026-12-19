import Mathlib

/-!
# A pencil of nodal quartics degenerating to four planes

Source: https://mathoverflow.net/questions/408674, comment on the question. The comment gives the
pencil of quartic surfaces in `ℙ^3`
`Q_λ = (1 + 12λ) xyzt + λ (4λ (x+y+z+t)^2 + (xy+xz+xt+yz+yt+zt))^2`,
says it degenerates to the four planes `xyzt = 0` at `λ = 0`, and says its nodes are the
permutations of `(0:0:1:a)` with `4λ(a+1)^2 + a = 0` and of `(b:1:1:1)` with `4λb + 12λ + 1 = 0`.

Conventions: `P λ x y z t = 4λ(x+y+z+t)^2 + (xy+xz+xt+yz+yt+zt)`, so `Q λ = (1+12λ)xyzt + λ P^2`,
and `Qx`, `Qy`, `Qz`, `Qt` are its partial derivatives in `x, y, z, t`, written out
(`∂P/∂x = 8λ(x+y+z+t) + (y+z+t)`, and so on). A point is a singular point of the surface
`Q λ = 0` when `Q λ` and its four partial derivatives vanish there.

Stated here: (i) `Q 0 = xyzt`; (ii) for every `λ, a ∈ ℂ` with `4λ(a+1)^2 + a = 0`, the point
`(0,0,1,a)` is a singular point of `Q λ = 0`; (iii) for every `λ, b ∈ ℂ` with `4λb + 12λ + 1 = 0`,
the point `(b,1,1,1)` is a singular point of `Q λ = 0`.

Credit: @yhay81

Not stated: the other permutations of these points (singular as well, since `Q λ` is symmetric),
that the singular points are ordinary nodes, that there are exactly sixteen of them, and the
question's own ask about toric degenerations of Kummer surfaces.
-/

namespace OMA.S_mo_408674

/-- `4λ(x+y+z+t)^2 + e₂(x,y,z,t)`. -/
def P (l x y z t : ℂ) : ℂ :=
  4 * l * (x + y + z + t) ^ 2 + (x * y + x * z + x * t + y * z + y * t + z * t)

/-- The quartic `Q_λ = (1+12λ)xyzt + λ P^2`. -/
def Q (l x y z t : ℂ) : ℂ := (1 + 12 * l) * x * y * z * t + l * P l x y z t ^ 2

/-- `∂Q/∂x`. -/
def Qx (l x y z t : ℂ) : ℂ :=
  (1 + 12 * l) * y * z * t + 2 * l * P l x y z t * (8 * l * (x + y + z + t) + (y + z + t))

/-- `∂Q/∂y`. -/
def Qy (l x y z t : ℂ) : ℂ :=
  (1 + 12 * l) * x * z * t + 2 * l * P l x y z t * (8 * l * (x + y + z + t) + (x + z + t))

/-- `∂Q/∂z`. -/
def Qz (l x y z t : ℂ) : ℂ :=
  (1 + 12 * l) * x * y * t + 2 * l * P l x y z t * (8 * l * (x + y + z + t) + (x + y + t))

/-- `∂Q/∂t`. -/
def Qt (l x y z t : ℂ) : ℂ :=
  (1 + 12 * l) * x * y * z + 2 * l * P l x y z t * (8 * l * (x + y + z + t) + (x + y + z))

/-- `(x,y,z,t)` is a singular point of the surface `Q λ = 0`. -/
def Sing (l x y z t : ℂ) : Prop :=
  Q l x y z t = 0 ∧ Qx l x y z t = 0 ∧ Qy l x y z t = 0 ∧ Qz l x y z t = 0 ∧ Qt l x y z t = 0

theorem main :
    (∀ x y z t : ℂ, Q 0 x y z t = x * y * z * t) ∧
    (∀ l a : ℂ, 4 * l * (a + 1) ^ 2 + a = 0 → Sing l 0 0 1 a) ∧
    (∀ l b : ℂ, 4 * l * b + 12 * l + 1 = 0 → Sing l b 1 1 1) := by
  sorry

end OMA.S_mo_408674
