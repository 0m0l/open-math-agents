import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Weakly norm-Euclidean octonion orders

Source: https://mathoverflow.net/questions/412019
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The supplemental question asks which new orders arise when the squared
distance bound is relaxed from < 1 to ≤ 1. We formulate the exhaustion
question for the double Hurwitz order: does it represent every new
unital order up to a rational octonion algebra automorphism?
-/

open scoped Quaternion

namespace OMA.S_mo_412019

abbrev Octonion (F : Type) [Zero F] [One F] [Neg F] := ℍ[F] × ℍ[F]

/-- Cayley–Dickson multiplication with doubling parameter −1. -/
def octMul {F : Type} [CommRing F] (x y : Octonion F) : Octonion F :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The quadratic norm of a real octonion. -/
noncomputable def normSq (x : Octonion ℝ) : ℝ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- Extends an octonion with rational coordinates to the real octonions. -/
def realify (x : Octonion ℚ) : Octonion ℝ :=
  (⟨x.1.re, x.1.imI, x.1.imJ, x.1.imK⟩, ⟨x.2.re, x.2.imI, x.2.imJ, x.2.imK⟩)

/-- An additive lattice of full rank that contains one and is closed under multiplication. -/
def IsOrder (O : AddSubgroup (Octonion ℚ)) : Prop :=
  Module.Finite ℤ O ∧ Submodule.span ℚ (O : Set (Octonion ℚ)) = ⊤ ∧ (1, 0) ∈ O ∧
    ∀ x ∈ O, ∀ y ∈ O, octMul x y ∈ O

/-- A Hurwitz integer has integral coordinates or all coordinates in 1/2 + ℤ. -/
def IsHurwitz (q : ℍ[ℚ]) : Prop :=
  ∃ (a b c d : ℤ) (t : ℚ), (t = 0 ∨ t = 1 / 2) ∧
    q = ⟨(a : ℚ) + t, (b : ℚ) + t, (c : ℚ) + t, (d : ℚ) + t⟩

/-- The non-strict bound gives only the double Hurwitz order beyond the strict case. -/
theorem main :
    ∀ O : AddSubgroup (Octonion ℚ), IsOrder O →
      (∀ x : Octonion ℝ, ∃ y ∈ O, normSq (x - realify y) ≤ 1) →
      (∃ x : Octonion ℝ, ∀ y ∈ O, 1 ≤ normSq (x - realify y)) →
      ∃ e : Octonion ℚ ≃ₗ[ℚ] Octonion ℚ,
        (∀ x y, e (octMul x y) = octMul (e x) (e y)) ∧
        ∀ x, x ∈ O ↔ IsHurwitz (e x).1 ∧ IsHurwitz (e x).2 := by
  sorry

end OMA.S_mo_412019
