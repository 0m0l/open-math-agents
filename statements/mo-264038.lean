import Mathlib

/-!
# Product `ℓ¹`, `ℓ²`, and `ℓ^∞` Metrics on Products of Hyperbolic Planes

Source: https://mathoverflow.net/questions/264038 (question body on Dirichlet
domains for Hilbert modular varieties `PSL_2(ℤ_K)` acting on `(ℋ²)^r`; comment
`[1]` by Ian Agol suggesting the `ℓ¹`-sum Finsler metric and `ℓ^∞` sup metric
as alternatives to the `ℓ²` product Riemannian metric!).

This statement formalizes four exact metric-geometric pillars directly from
the question and comment `[1]`:

1. **Exact comparison chain between `ℓ^∞`, `ℓ²`, and `ℓ¹` product distances:**
   for any `r ≥ 1` and any nonnegative factor distances `d : Fin r → ℝ`
   (`∀ i, 0 ≤ d i`), letting
   `dInf := Finset.univ.sup' hne d`,
   `d2 := Real.sqrt (∑ i : Fin r, d i ^ 2)`,
   `d1 := ∑ i : Fin r, d i`,
   we have:
   **`dInf ≤ d2 ∧ d2 ≤ d1 ∧ d1 ≤ Real.sqrt r * d2 ∧ d2 ≤ Real.sqrt r * dInf ∧ d1 ≤ r * dInf`**!
2. **Product `ℓ¹` metric axioms (Ian Agol's `ℓ¹`-sum Finsler distance):**
   given any family of metrics `(X i, MetricSpace)` indexed by `Fin r`, the
   `ℓ¹` sum `D1 x y = ∑ i, dist (x i) (y i)` satisfies nonnegativity, identity
   of indiscernibles, symmetry, and the triangle inequality!
3. **Product `ℓ^∞` metric axioms:**
   for `r ≥ 1`, `DInf x y = Finset.univ.sup' hne (fun i ↦ dist (x i) (y i))`
   satisfies nonnegativity, identity of indiscernibles, symmetry, and the
   triangle inequality!
4. **Strict separation for Hilbert-Blumenthal surfaces (`r = 2`):**
   at `(d_0, d_1) = (1, 1)`, `dInf = 1 < d2 = √2 < d1 = 2` (so the `ℓ^∞`, `ℓ²`,
   and `ℓ¹` unit balls and Dirichlet bisectors are genuinely distinct!).

What is not formalized: Riemannian/Finsler path-metric equivalence, Dirichlet
domains of `PSL_2(ℤ_K)`, or Voronoi domains of `PGL_2(ℤ_K)`.

Credit: @yhay81
-/

namespace OMA.S_mo_264038

theorem main :
    (∀ (r : ℕ) (hr : 0 < r) (d : Fin r → ℝ),
      (∀ i : Fin r, 0 ≤ d i) →
      let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      let dInf : ℝ := Finset.univ.sup' hne d
      let d2 : ℝ := Real.sqrt (∑ i : Fin r, d i ^ 2)
      let d1 : ℝ := ∑ i : Fin r, d i
      dInf ≤ d2 ∧ d2 ≤ d1 ∧ d1 ≤ Real.sqrt r * d2 ∧
        d2 ≤ Real.sqrt r * dInf ∧ d1 ≤ (r : ℝ) * dInf) ∧
    (∀ (r : ℕ) (X : Fin r → Type) [∀ i, MetricSpace (X i)],
      let D1 : (∀ i, X i) → (∀ i, X i) → ℝ := fun x y ↦ ∑ i : Fin r, dist (x i) (y i)
      (∀ x y, 0 ≤ D1 x y) ∧
      (∀ x y, D1 x y = 0 ↔ x = y) ∧
      (∀ x y, D1 x y = D1 y x) ∧
      (∀ x y z, D1 x z ≤ D1 x y + D1 y z)) ∧
    (∀ (r : ℕ) (hr : 0 < r) (X : Fin r → Type) [∀ i, MetricSpace (X i)],
      let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      let DInf : (∀ i, X i) → (∀ i, X i) → ℝ :=
        fun x y ↦ Finset.univ.sup' hne (fun i ↦ dist (x i) (y i))
      (∀ x y, 0 ≤ DInf x y) ∧
      (∀ x y, DInf x y = 0 ↔ x = y) ∧
      (∀ x y, DInf x y = DInf y x) ∧
      (∀ x y z, DInf x z ≤ DInf x y + DInf y z)) ∧
    ((1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2) := by
  sorry

end OMA.S_mo_264038
