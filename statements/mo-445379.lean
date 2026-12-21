import Mathlib.Data.Real.Basic

/-!
MO 445379. Take the product of two square elliptic curves with ordered
integral coframe (dx₁,dy₁,dx₂,dy₂). Take α = dx₁ ∧ dx₂.
By Poincaré duality with supports, the kernel on any nonempty
Zariski open is the image of H₂ of its closed complement, generated
by the fundamental classes of the irreducible curves. Each is computed
on the corresponding normalization, so singular points cause no issue.

We separate α from *all* such sums in the explicit real period
presentation. A chart contribution to a period of a constant 2-form
uses the two columns of the real derivative from the normalization
and integration against a partition of unity weight. Only additivity
of integration at zero and the Cauchy–Riemann equations are needed.
The test form β = dx₁ ∧ dx₂ − dy₁ ∧ dy₂ gives a nonzero period
against α by the oriented exterior product on the four-torus.
We allow even arbitrary real weights and arbitrary chart domains.
-/

namespace OMA.S_mo_445379

noncomputable section

structure Tangent where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

structure Form where
  xy : ℝ
  xz : ℝ
  xw : ℝ
  yz : ℝ
  yw : ℝ
  zw : ℝ

def value (a : Form) (u v : Tangent) :=
  a.xy * (u.x*v.y-u.y*v.x) + a.xz * (u.x*v.z-u.z*v.x) +
  a.xw * (u.x*v.w-u.w*v.x) + a.yz * (u.y*v.z-u.z*v.y) +
  a.yw * (u.y*v.w-u.w*v.y) + a.zw * (u.z*v.w-u.w*v.z)

def cup (a b : Form) :=
  a.xy*b.zw - a.xz*b.yw + a.xw*b.yz + a.yz*b.xw - a.yw*b.xz + a.zw*b.xy

def alpha : Form := ⟨0,1,0,0,0,0⟩

structure Patch where
  U : Type
  u : U → Tangent
  v : U → Tangent
  cr : ∀ p, v p = ⟨-(u p).y, (u p).x, -(u p).w, (u p).z⟩
  integral : (U → ℝ) → ℝ
  zero : integral (fun _ => 0) = 0

def period (b : Form) : List Patch → ℝ
  | [] => 0
  | c :: l => c.integral (fun p => value b (c.u p) (c.v p)) + period b l

theorem main : ∀ l : List Patch, ¬ ∀ b : Form, cup alpha b = period b l := by
  sorry

end

end OMA.S_mo_445379
