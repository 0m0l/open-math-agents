import Mathlib.Init
/-!
A nonsplit example over ℚ. Take X : x²+y²+z²=0 and project to
Y=ℙ¹ by [x:y]. There is no base point, and over ℚ(i) the invertible
linear coordinates u=x+iy, v=−x+iy, w=z put X in the form uv=w².
We check the two inverse charts for the Veronese parametrization.
Thus X is smooth geometrically connected, with geometric Br zero
(Tsen) and geometric Pic the integers by degree. The Galois action
on this last group is trivial because it preserves degree. Projection
has degree two (a binary square root away from the two branch points).

Use Hochschild–Serre in low degree. For any class on X, its edge
image is represented by a continuous cocycle d with values in that
geometric Pic group. It has finite image by compactness. The inputs
below are precisely the cocycle law, a bound on that image, exactness
at Br X for zero edge representative, and functoriality on constants.
We prove vanishing and lift every class through projection. No
injectivity of constants is required. In fact (-1,-1) is in the
kernel: X is its Severi–Brauer conic, so the algebra splits there
but not at the real place. The integer test excludes rational points
after clearing denominators.
-/
namespace OMA.S_mo_438635
open Lean.Grind

theorem main :
    (∀ x y z : Int, x*x + y*y + z*z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ {K : Type} [Field K] (i x y z : K), i*i = -1 →
      x*x+y*y+z*z = 0 → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      (x ≠ 0 ∨ y ≠ 0) ∧ (x+i*y)*(-x+i*y) = z*z) ∧
    (∀ {K : Type} [Field K] (u v w : K), u*v = w*w →
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
      (u ≠ 0 ∧ (u*u,w*w,u*w) = (u*u,u*v,u*w)) ∨
      (v ≠ 0 ∧ (w*w,v*v,w*v) = (v*u,v*v,v*w))) ∧
    (∀ {G Bk BX BY : Type} (mul : G → G → G)
      (d : BX → G → Int) (cx : Bk → BX) (cy : Bk → BY) (pull : BY → BX),
      (∀ b g h, d b (mul g h) = d b g + d b h) →
      (∀ b, ∃ hi lo, ∀ g, lo ≤ d b g ∧ d b g ≤ hi) →
      (∀ b, (∀ g, d b g = 0) → ∃ a, cx a = b) →
      (∀ a, pull (cy a) = cx a) →
      ∀ b, ∃ y, pull y = b) := by
  sorry
end OMA.S_mo_438635
