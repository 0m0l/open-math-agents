import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.Trace

/-!
# Sampling formulas for an orthonormal basis of a Peter–Weyl block
Source: https://mathoverflow.net/questions/378310/what-are-the-matrix-coefficients-associated-with-the-irreducible-representations
Credit: @Cameron-Lyons

The question asks in particular for an explicit orthonormal basis
of each A_π. We give two finite recipes using just values of scalar
functions, with no input basis of the representation. The first
uses one diagonal coefficient, e.g. a highest weight minor. It
gives individual matrix entries. The second uses just the character
and gives an orthonormal basis of linear combinations of entries.
Both apply also to disconnected groups. The dimension is d = χ(1).

For a scalar function p and sample points x, form the kernel matrix
H(g) with entries p(xₖ⁻¹ g xₗ). The sole test on the samples and
the change of coordinates c is c* H(1) c = 1. We use c i k for
the k-th entry of column i. For a diagonal coefficient use d points
and output √d c* H(g) c. For a character use d² points and output
the √d-scaled linear combinations of χ(xₖ⁻¹ g) below. We prove
that samples exist, that every passing choice works, and that the
outputs are orthonormal for Haar probability and span precisely A_π.
These are functions, prior to passing to a.e. equivalence classes.
-/

namespace OMA.S_mo_378310

open Function Set MeasureTheory Module
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]

def entry (p : G → ℂ) (x : I → G) (c : I → I → ℂ) (i j : I) (g : G) : ℂ :=
  ∑ k, ∑ l, conj (c i k) * c j l * p ((x k)⁻¹ * g * x l)

def test (p : G → ℂ) (x : I → G) (c : I → I → ℂ) : Prop :=
  ∀ i j, entry p x c i j 1 = if i = j then 1 else 0

def root (d : ℕ) : ℂ := (Real.sqrt (d : ℝ) : ℂ)

def columns (d : ℕ) (χ : G → ℂ) (x : I → G) (c : I → I → ℂ) (i : I) (g : G) : ℂ :=
  root d * ∑ k, conj (c i k) * χ ((x k)⁻¹ * g)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def coeff (π : G →* (E →ₗᵢ[ℂ] E)) (v w : E) (g : G) := ⟪v, π g w⟫_ℂ

def character (π : G →* (E →ₗᵢ[ℂ] E)) (g : G) : ℂ :=
  LinearMap.trace ℂ E (π g).toLinearMap

def blockSpace (π : G →* (E →ₗᵢ[ℂ] E)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ v w, f = coeff π v w}

def irreducible (π : G →* (E →ₗᵢ[ℂ] E)) : Prop :=
  ∀ v : E, v ≠ 0 → Submodule.span ℂ (range (fun g => π g v)) = ⊤

variable [MeasurableSpace G]

def basisFor (μ : Measure G) (π : G →* (E →ₗᵢ[ℂ] E)) (f : I → G → ℂ) : Prop :=
  (∀ i j, (∫ g, conj (f i g) * f j g ∂μ) = if i = j then 1 else 0) ∧
  Submodule.span ℂ (range f) = blockSpace π

theorem main : ∀ [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    [Nontrivial E] (π : G →* (E →ₗᵢ[ℂ] E))
    (hc : ∀ v, Continuous (fun g => π g v)) (hir : irreducible π)
    (hd : Fintype.card I = finrank ℂ E),
    ((∀ v : E, v ≠ 0 →
      let p := coeff π v v
      (∃ x : I → G, ∃ c, test p x c) ∧
      ∀ x : I → G, ∀ c, test p x c →
        (∃ b : OrthonormalBasis I ℂ E, ∀ i j, entry p x c i j = coeff π (b i) (b j)) ∧
        basisFor μ π (fun z : I × I => fun g => root (Fintype.card I) * entry p x c z.1 z.2 g))) ∧
    ((∃ x : I × I → G, ∃ c, test (character π) x c) ∧
      ∀ x : I × I → G, ∀ c, test (character π) x c →
        basisFor μ π (columns (Fintype.card I) (character π) x c)) := by
  sorry

end

end OMA.S_mo_378310
