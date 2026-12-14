import Mathlib

/-!
# Cylinder isotopy relative to its bases

Source: https://mathoverflow.net/questions/160322
Credit: @bufoproover

Let `X = S¹ × [0,1]` and let `K = S¹ × {0,1}` be its two bases. For a
nonnegative integer `n`, define `f_n : X → ℝ³` by
`f_n(φ,t) = (cos(φ + 2πnt), sin(φ + 2πnt), t)`, where `0 ≤ φ < 2π`
is the angular representative of a point of `S¹` and `0 ≤ t ≤ 1`.
In Lean the circle is the unit circle in `ℂ`, and the angle addition is
implemented by multiplication by `exp(2πnt i)`. The target has the usual
product topology on three real coordinates.

Is `f_n` isotopic to `f_0` relative to `K`? The expected answer is yes
exactly when `n` is even. An isotopy here is a jointly continuous map
`H : X × [0,1] → ℝ³` with `H(x,0) = f_n(x)` and `H(x,1) = f_0(x)`,
such that every time slice is a topological embedding and
`H(x,s) = f_n(x)` for every `x ∈ K` and every time `s ∈ [0,1]`.
-/

namespace OMA.S_mo_160322

open unitInterval

abbrev X := Circle × ↑unitInterval

def K : Set X := {x | x.2 = 0 ∨ x.2 = 1}

noncomputable def f (n : ℕ) (x : X) : ℝ × ℝ × ℝ :=
  let t : ℝ := ↑x.2
  let z : ℂ := ↑(x.1 * Circle.exp (2 * Real.pi * (n : ℝ) * t))
  (z.re, z.im, t)

def IsotopicRelBases (g h : X → ℝ × ℝ × ℝ) : Prop :=
  ∃ H : ContinuousMap (X × ↑unitInterval) (ℝ × ℝ × ℝ),
    (∀ x : X, H (x, 0) = g x) ∧
    (∀ x : X, H (x, 1) = h x) ∧
    (∀ s : ↑unitInterval, Topology.IsEmbedding (fun x : X => H (x, s))) ∧
    (∀ s : ↑unitInterval, Set.EqOn (fun x : X => H (x, s)) g K)

theorem main : ∀ n : ℕ, IsotopicRelBases (f n) (f 0) ↔ Even n := by
  sorry

end OMA.S_mo_160322
