import Mathlib
/-! # Cohomology classes of complex submanifolds
https://mathoverflow.net/questions/358573

Use Poincaré-dual coordinates: the six integers are the periods of the six coordinate two-forms on the oriented curve. Compute the fundamental-class integrals in finitely many lifted holomorphic parametrizations with partition-of-unity weights. -/
namespace OMA.S_mo_358573
open MeasureTheory Set Topology
abbrev V := ℂ × ℂ
abbrev T := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
def project (v : V) : T := (v.1.re, v.1.im, v.2.re, v.2.im)
def coord (v : V) : Fin 4 → ℝ := ![v.1.re, v.1.im, v.2.re, v.2.im]
def area (i j : Fin 4) (u v : V) : ℝ := coord u i * coord v j - coord v i * coord u j
noncomputable def tangent (f : ℂ → V) (z : ℂ) := deriv f z
/-- Local integration formula for the six periods of a compact embedded complex curve. -/
def CurvePeriods (a : Fin 4 × Fin 4 → ℤ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set ℂ) (f : Fin n → ℂ → V) (C : Set T) (g : (k : Fin n) → U k → C) (w : Fin n → C → ℝ),
    IsCompact C ∧ C.Nonempty ∧ (∀ k (z : U k), (g k z : T) = project (f k z)) ∧
    (∀ k, IsOpen (U k) ∧ DifferentiableOn ℂ (f k) (U k) ∧ (∀ z ∈ U k, tangent (f k) z ≠ 0) ∧ IsOpenEmbedding (g k)) ∧
    (∀ k, Continuous (w k) ∧ (∀ x, 0 ≤ w k x) ∧ tsupport (w k) ⊆ range (g k)) ∧ (∀ x, ∑ k, w k x = 1) ∧
    ∀ i j, i < j → (a (i,j) : ℝ) = ∑ k, ∫ z : U k, w k (g k z) * area i j (tangent (f k) z) (Complex.I • tangent (f k) z) ∂(volume.comap Subtype.val)
theorem main : ∀ a : Fin 4 × Fin 4 → ℤ, CurvePeriods a := by sorry
end OMA.S_mo_358573
