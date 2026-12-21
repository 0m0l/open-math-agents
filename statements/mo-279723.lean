import Mathlib

/-!
# Smooth invariants beyond stable orbits (MathOverflow 279723)

Compute the full invariant algebra for the time-orientation preserving Lorentz
group O⁺(1,1), including the spatial reflection. In null coordinates u,v the
quadratic invariant is uv and the group consists of positive reciprocal scalings
and these scalings followed by coordinate swap. Its two positive-product
sheets are distinguished by the sign of u. Nonpositive levels have only one
value for every continuous invariant, including the singular level by continuity.

The algebra is the fiber product of two smooth function rings over restriction
to the nonpositive half-line. The bijection uses restrictions to (1,s),(-1,-s),
so preserves pointwise ring operations. The converse includes smoothness at
the origin and along both light rays. The final identity exhibits integrality
of degree at most two over the stable algebra, and the last assertion refutes module finiteness.
The difference of the two sheets ranges over the ideal of smooth functions
vanishing on the nonpositive half-line. It cannot have finitely many generators
even allowing continuous coefficients, as their derivatives would give a
homogeneous linear differential system with zero initial values.
-/

namespace OMA.S_mo_279723

open scoped ContDiff

abbrev V := ℝ × ℝ

def invariant (f : V → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
  (∀ a : ℝ, 0 < a → ∀ u v : ℝ, f (a * u, v / a) = f (u, v)) ∧
  ∀ u v : ℝ, f (v, u) = f (u, v)

def branches (f : V → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s => f (1, s), fun s => f (-1, -s))

def compatible (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ ∞ p.1 ∧ ContDiff ℝ ∞ p.2 ∧ ∀ s ≤ 0, p.1 s = p.2 s

noncomputable def joinSheets (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : V) : ℝ :=
  if 0 < x.1 then p.1 (x.1 * x.2) else p.2 (x.1 * x.2)

theorem main :
    (∀ f, invariant f → compatible (branches f) ∧ joinSheets (branches f) = f) ∧
    (∀ p, compatible p → invariant (joinSheets p) ∧ branches (joinSheets p) = p) ∧
    (∀ f, invariant f → ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ x : V, f x ^ 2 - a (x.1 * x.2) * f x + b (x.1 * x.2) = 0) ∧
    (¬ ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (g i) ∧ ∀ t ≤ 0, g i t = 0) ∧
    ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t ≤ 0, h t = 0) →
      ∃ a : Fin n → ℝ → ℝ, (∀ i, Continuous (a i)) ∧
        ∀ t, h t = ∑ i, a i t * g i t) := by
  sorry

end OMA.S_mo_279723
