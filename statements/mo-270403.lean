import Mathlib

/-!
# A Cayley cycle contained in a Calabi–Yau threefold slice

Source: https://mathoverflow.net/questions/270403

Can a Cayley cycle in `CY₃ × T²` be a Kähler cycle of `CY₃`? We take the
existential reading from Robert Bryant's comment and take reduction to mean
containment in a constant `T²` slice. The ambient product has its induced
Spin(7) structure, with holonomy contained in Spin(7). We use the convention
that Calabi–Yau allows a parallel holomorphic volume form and reduced holonomy.

For existence, we use the square flat complex three-torus as `CY₃` and the
square flat complex one-torus as `T²`. In real covering coordinates paired as
`(x, y)`, the flat metric is Euclidean, the Kähler form is `∑ dx ∧ dy`, and the
holomorphic volume form is the wedge of the `dx + i dy` in coordinate order.
These constant tensors descend through the lattice translations. The Kähler
calibration in real dimension four is `ω²/2`, and the product Cayley calibration
is `ω²/2 + Re Ω` for the product Kähler and holomorphic volume forms.

The statement asks for a closed embedding of a flat complex two-torus into the
three-torus, whose lift to the real covers is linear and injective, and which
is Kähler calibrated. Its inclusion at zero in the last torus must be a closed
Cayley embedding. The linear lift gives its differential everywhere in the
flat covering charts, and evaluating the pulled back forms on the standard
positive frame suffices because they are top-degree forms on the domain.
-/

namespace OMA.S_mo_270403

abbrev Coord (n : ℕ) := Fin n → ℝ × ℝ
abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

def quotientPoint {n : ℕ} (x : Coord n) : Torus n :=
  fun i => (↑(x i).1, ↑(x i).2)

noncomputable def metric {n : ℕ} (u v : Coord n) : ℝ :=
  ∑ i, ((u i).1 * (v i).1 + (u i).2 * (v i).2)

noncomputable def kahler {n : ℕ} (u v : Coord n) : ℝ :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- Evaluation of half the square of a two-form on an ordered four-frame. -/
noncomputable def wedgeHalfSquare {V : Type} (ω : V → V → ℝ) (v : Fin 4 → V) : ℝ :=
  ω (v 0) (v 1) * ω (v 2) (v 3) - ω (v 0) (v 2) * ω (v 1) (v 3) +
    ω (v 0) (v 3) * ω (v 1) (v 2)

/-- The product Cayley four-form in the parallel frames of the two factors. -/
noncomputable def cayley (v : Fin 4 → Coord 3 × Coord 1) : ℝ :=
  wedgeHalfSquare (fun u w => kahler u.1 w.1 + kahler u.2 w.2) v +
    (Matrix.det (fun j k : Fin 4 =>
      let z := Fin.append (v j).1 (v j).2 k
      Complex.mk z.1 z.2)).re

/-- Euclidean four-volume is the square root of the Gram determinant. -/
noncomputable def volume {V : Type} (g : V → V → ℝ) (v : Fin 4 → V) : ℝ :=
  Real.sqrt (Matrix.det (fun j k : Fin 4 => g (v j) (v k)))

noncomputable def positiveFrame : Fin 4 → Coord 2 :=
  ![![(1, 0), (0, 0)], ![(0, 1), (0, 0)], ![(0, 0), (1, 0)], ![(0, 0), (0, 1)]]

theorem main :
    ∃ (j : Torus 2 → Torus 3) (L : Coord 2 →L[ℝ] Coord 3),
      Topology.IsClosedEmbedding j ∧
      Topology.IsClosedEmbedding (fun t => (j t, (0 : Torus 1))) ∧
      Function.Injective L ∧
      (∀ x, j (quotientPoint x) = quotientPoint (L x)) ∧
      wedgeHalfSquare kahler (fun i => L (positiveFrame i)) =
        volume metric (fun i => L (positiveFrame i)) ∧
      cayley (fun i => (L (positiveFrame i), 0)) =
        volume (fun (u v : Coord 3 × Coord 1) => metric u.1 v.1 + metric u.2 v.2)
          (fun i => (L (positiveFrame i), 0)) := by
  sorry

end OMA.S_mo_270403
