import Mathlib.Init
/-!
How restrictive is having a transverse measure? A compact smooth suspension
with no nonzero locally finite invariant transverse measure. Map the
genus-two surface group to projective transformations, sending the two
a generators to T:x↦x+4 and R:x↦−1/x and both b generators to identity.
Suspend on ℝℙ¹. On the compact complete transversal any such measure
would give a finite invariant measure. Already the four Borel arcs below
make that impossible. T fixes infinity with nonidentity germ, so the
example also illustrates the nontrivial holonomy issue.

Use homogeneous coordinates [u:v], over the reals or even ordered fields.
P is the finite half-line x≥−2, B=[−2,2), Q its complement in ℝℙ¹.
P splits as B and TP. The rotated strip R⁻¹B contains Q. We impose
additivity and monotonicity only for these Borel comparisons, with no
assumption of a measure on arbitrary subsets.
-/
namespace OMA.S_mo_271418
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K]

def P (u v : K) : Prop := (0<v ∧ -(v+v) ≤ u) ∨ (v<0 ∧ u ≤ -(v+v))
def TP (u v : K) : Prop := P (u-(v+v+v+v)) v
def B (u v : K) : Prop := (0<v ∧ -(v+v) ≤ u ∧ u<v+v) ∨ (v<0 ∧ u ≤ -(v+v) ∧ v+v<u)
def Q (u v : K) : Prop := (u ≠ 0 ∨ v ≠ 0) ∧ ¬ B u v
def RB (u v : K) : Prop := B (-v) u

theorem main : ∀ {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (μ : (K → K → Prop) → K),
    (∀ u v : K, P u v ↔ B u v ∨ TP u v) ∧
    (∀ u v : K, ¬(B u v ∧ TP u v)) ∧
    (∀ u v : K, Q u v → RB u v) ∧
    (((∀ u v : K, P u v ↔ B u v ∨ TP u v) →
       (∀ u v : K, ¬(B u v ∧ TP u v)) → μ P = μ B + μ TP) →
     ((∀ u v : K, Q u v → RB u v) → μ Q ≤ μ RB) →
     μ TP = μ P → μ RB = μ B → 0 ≤ μ Q → μ B + μ Q = 0) := by
  sorry
end OMA.S_mo_271418
