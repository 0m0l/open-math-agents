import Mathlib

/-!
# Does the classical icosahedral magnetic molecule have exactly one magnetisation jump?

Source: C. Schröder, H.-J. Schmidt, J. Schnack and M. Luban, Metamagnetic phase transition of the
antiferromagnetic Heisenberg icosahedron, Phys. Rev. Lett. 94 (2005),
https://arxiv.org/abs/cond-mat/0501558
Problem: https://lefttosolve.com/p/heisenberg-icosahedron-single-metamagnetic-transition
Credit: @nlhoahiep

Question, as the source states it: "Let I=(V,E) be the graph of the regular icosahedron (12
vertices, 30 edges). For classical spins (unit vectors s_v∈S²⊂ℝ³) in a magnetic field h≥0 along
the unit vector e_z, the ground-state energy is
E(h)=min_{(s_v)∈(S²)^V} (∑_{uv∈E} s_u·s_v − h ∑_{v∈V} s_v·e_z).
Question. Is it true that E is differentiable at every h>0 except at exactly one point h_c, and that
2.938<h_c<2.939?"

Conventions:
* The icosahedron has vertices `Fin 12`, placed at the points `(0, ±1, ±φ)`, `(±1, ±φ, 0)`,
  `(±φ, 0, ±1)`, `φ = (1 + √5)/2` (the standard regular icosahedron); two vertices are joined by an
  edge when their distance is the edge length `2` (squared distance `4`), which gives its `30`
  edges. Each edge is counted once (pairs `u < v`).
* Spins are unit vectors of `EuclideanSpace ℝ (Fin 3)`; `e_z` is the third basis vector.
* The minimum is written as an infimum (`sInf`) of the energies of all configurations; it is
  attained since `(S²)^V` is compact, so this is the source's minimum.
* Differentiability is `DifferentiableAt ℝ` of `E : ℝ → ℝ` at `h`.

`main` states the positive answer. Its negation answers the question negatively.
-/

namespace OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

open BigOperators

/-- The golden ratio. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- The vertices of the regular icosahedron. -/
noncomputable def vertex : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 1, φ], !₂[0, 1, -φ], !₂[0, -1, φ], !₂[0, -1, -φ],
    !₂[1, φ, 0], !₂[1, -φ, 0], !₂[-1, φ, 0], !₂[-1, -φ, 0],
    !₂[φ, 0, 1], !₂[φ, 0, -1], !₂[-φ, 0, 1], !₂[-φ, 0, -1]]

/-- Two vertices are joined by an edge of the icosahedron (edge length `2`). -/
def IsEdge (u v : Fin 12) : Prop :=
  dist (vertex u) (vertex v) ^ 2 = 4

/-- The unit vector `e_z`. -/
noncomputable def ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The energy of the spin configuration `s` in the field `h`. -/
noncomputable def energy (h : ℝ) (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical exact
    (∑ u, ∑ v, if u < v ∧ IsEdge u v then inner ℝ (s u) (s v) else 0) -
      h * ∑ v, inner ℝ (s v) ez

/-- The ground-state energy `E(h)`. -/
noncomputable def groundEnergy (h : ℝ) : ℝ :=
  sInf {e | ∃ s : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖s v‖ = 1) ∧ e = energy h s}

/-- `E` is differentiable at every `h > 0` except at one `h_c ∈ (2.938, 2.939)`. -/
theorem main :
    ∃ hc : ℝ, 2.938 < hc ∧ hc < 2.939 ∧
      ∀ h : ℝ, 0 < h → (DifferentiableAt ℝ groundEnergy h ↔ h ≠ hc) := by
  sorry

end OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
