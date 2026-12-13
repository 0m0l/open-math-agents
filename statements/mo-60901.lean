import Mathlib

/-!
# The minimum projection of the normalized Boolean cube

Source: https://mathoverflow.net/questions/60901

We give the minimum for every dimension as a limit of explicit finite
expressions with a certified error bound. At resolution K = k+1 the only
scalars enumerated are -1, -1+1/K, ..., 1. Enumerate n-d grid vectors. For each normalized vertex, find the
closest linear combination with grid coefficients, then take the largest
of these distances. The least score among the choices of grid vectors
is the approximant. Coefficients for different vertices are minimized
independently. The bounds below determine the
minimum to any prescribed accuracy without an optimization over subspaces.
The zero vertex, normalized to zero, does not affect the projection maximum.

The singleton trace estimate and the equal-block construction come from
Samorodnitsky, Shkredov and Yekhanin, *Kolmogorov Width of Discrete
Linear Spaces*, CCC 2015, Lemma 3.1. They give the exact value when
n-d divides n and asymptotics for small codimension.
https://doi.org/10.4230/LIPIcs.CCC.2015.347

For necessity, singleton and two-coordinate vertices constrain the entries
of the complementary projection. Its nonnegative entries and constant
diagonal force the reciprocal of the diagonal to be an integer. Compare
Flor, *On groups of non-negative matrices*, Theorem 2, for the general
structure of nonnegative idempotents.
https://www.numdam.org/item/CM_1969__21_4_376_0/
-/

namespace OMA.S_mo_60901
open Module
open scoped BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Digit (k : ℕ) := Fin (2*(k+1)+1)

noncomputable def unitVertex {n : ℕ} (v : Vertex n) : E n :=
  let x : E n := WithLp.toLp 2 (fun i => if v i then (1:ℝ) else 0)
  ‖x‖⁻¹ • x

noncomputable def maximum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def minimum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

noncomputable def width (n d : ℕ) : ℝ :=
  sInf (Set.range (fun L : {W : Submodule ℝ (E n) // finrank ℝ W = d} =>
    maximum (fun v : Vertex n => ‖L.val.starProjection (unitVertex v)‖)))

noncomputable def value {k : ℕ} (i : Digit k) : ℝ := (i.val:ℝ) / (k+1) - 1

abbrev Table (n q k : ℕ) :=
  (Fin q → Fin n → Digit k) × (Vertex n → Fin q → Digit k)

noncomputable def gridVector {n k : ℕ} (v : Fin n → Digit k) : E n :=
  WithLp.toLp 2 (fun i => value (v i))

noncomputable def combination {n q k : ℕ} (t : Table n q k) (v : Vertex n) : E n :=
  ∑ j, value (t.2 v j) • gridVector (t.1 j)

noncomputable def grid (n d k : ℕ) : ℝ :=
  minimum (fun A : Fin (n-d) → Fin n → Digit k =>
    maximum (fun v : Vertex n => minimum (fun b : Fin (n-d) → Digit k =>
      ‖unitVertex v - ∑ j, value (b j) • gridVector (A j)‖)))

theorem main : ∀ n d : ℕ, 1 < d → d < n →
    (∀ k : ℕ, grid n d k - ((n-d:ℕ):ℝ) * (n+1) / (k+1) ≤ width n d ∧
      width n d ≤ grid n d k) ∧
    Filter.Tendsto (grid n d) Filter.atTop (nhds (width n d)) ∧
    (∃ L : Submodule ℝ (E n), finrank ℝ L = d ∧
      maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖) = width n d) ∧
    Real.sqrt ((d:ℝ)/n) ≤ width n d ∧
    (width n d = Real.sqrt ((d:ℝ)/n) ↔ n-d ∣ n) := by
  sorry

end OMA.S_mo_60901
