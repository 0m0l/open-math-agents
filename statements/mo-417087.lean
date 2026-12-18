import Mathlib

/-!
# Algebraic characterisation of the end space of a proper geodesic space in terms of non-continuous functions

Source: https://mathoverflow.net/questions/417087

The question asks for (B_f(X)=C_f(X)+B_c(X)) and (C_c(X)=B_c(X)cap C_d(X)).
Both identities hold. Addition of sets is pointwise addition of functions.

A function in (C_f) is continuous and has finite image off some compact set.
A function in (C_c) is continuous and zero off some compact set.
A function in (B_f) is locally constant outside a compact subset, encoded as local constancy
on the complement subtype. A function in (B_c) is zero outside a compact subset.
The question and its Math Stack Exchange cross-post introduce (C_f) and (C_c) as
algebras of bounded continuous functions. The definition of (C_f) includes boundedness
explicitly. It follows from continuity on the compact witness and finiteness of the remaining
image, so either formulation gives the same algebra. The analogous argument with image
contained in ({0}) outside the witness gives boundedness for (C_c).

The question and cross-post leave (C_d) undefined. Section 2.21 of the cited Roe memoir,
https://doi.org/10.1090/memo/0497, defines (C_d) as the continuous functions locally
constant outside a compact set, and p. 15 states the corresponding identities in the Borel
setting. The second identity is also stated with (C_f) and with all continuous functions,
since these three intersections with (B_c) agree. Neither post has a posted answer.

The geodesic hypothesis is an isometric segment parametrized by distance between each pair
of points. Properness is Mathlib's `ProperSpace`. The theorem gives the two identities
underlying the canonical quotient comparison induced by inclusion.
-/

namespace OMA.S_mo_417087

open Set
open scoped Pointwise

/-- Continuous real functions with finite image outside some compact subset. -/
def Cf (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ Bornology.IsBounded (range f) ∧
    ∃ K : Set X, IsCompact K ∧ (f '' Kᶜ).Finite}

/-- Continuous real functions that are zero outside a compact subset. -/
def Cc (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0}

/-- Real functions that are locally constant outside a compact subset. -/
def Bf (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∃ K : Set X, IsCompact K ∧ IsLocallyConstant (fun x : ↥(Kᶜ) => f x)}

/-- Real functions that are zero outside a compact subset. -/
def Bc (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0}

/-- Roe's continuous real functions that are locally constant outside a compact subset. -/
def Cd (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ f ∈ Bf X}

theorem main : ∀ {X : Type*} [MetricSpace X] [ProperSpace X],
    (∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y) →
    Bf X = Cf X + Bc X ∧
      Cc X = Bc X ∩ Cd X ∧
      Cc X = Bc X ∩ Cf X ∧
      Cc X = Bc X ∩ {f | Continuous f} := by
  sorry

end OMA.S_mo_417087
