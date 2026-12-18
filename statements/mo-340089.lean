import Mathlib
/-! # Trilinear polarity from AG perspective
https://mathoverflow.net/questions/340089

The components of the representative in the three vertex lines normalize a covector. Its projective kernel contains the side points obtained by subtracting pairs of components (the harmonic conjugates of the corresponding traces), and its dual coordinates are given by the conics through the vertices.
-/
namespace OMA.S_mo_340089
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
noncomputable def conic (b : Basis (Fin 3) K V) (p : V) : V →ₗ[K] K :=
  let x := b.coord 0 p; let y := b.coord 1 p; let z := b.coord 2 p
  (y*z) • b.coord 0 + (z*x) • b.coord 1 + (x*y) • b.coord 2

theorem main : ∀ (b : Basis (Fin 3) K V) (p : V), (∀ i, b.coord i p ≠ 0) →
    ∃ f : V →ₗ[K] K, (∀ i, f ((b.coord i p) • b i) = 1) ∧
      (∀ g : V →ₗ[K] K, (∀ i, g ((b.coord i p) • b i) = 1) → g = f) ∧
      (∀ i j, (b.coord i p) • b i - (b.coord j p) • b j ∈ f.ker) ∧
      conic b p = (b.coord 0 p * b.coord 1 p * b.coord 2 p) • f ∧
      (∀ a : K, a ≠ 0 → (conic b (a • p)).ker = f.ker) := by sorry
end OMA.S_mo_340089
