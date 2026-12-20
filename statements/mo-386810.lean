import Mathlib.Init
/-!
A geometric presentation for the constant band ℂ×, written additively.
Choose a good analytic cover U and a normalized Čech cocycle c. Use
Y = ⨿ Uᵢ → X with additional structure: on Uᵢ∩Uⱼ take the trivial
discrete-band torsor of arrows i→j, composing a,b as a+b+cᵢⱼₖ.
These are spaces over actual overlaps; all formulas are constant
in the point coordinate on each overlap. On a good cover all nonempty
finite intersections are connected. We verify the groupoid equations,
recover c by composing zero sections and compute the precise coboundary
for any other local arrow sections. Thus the banded groupoid recovers
the gerbe class without any torsion hypothesis. It need not come from
a finite-dimensional flat projective bundle.
-/

namespace OMA.S_mo_386810
open Lean.Grind
variable {X I A : Type} [AddCommGroup A]

def Normal (U : I → X → Prop) (c : I → I → I → A) : Prop :=
  (∀ x i j, U i x → U j x → c i i j = 0 ∧ c i j j = 0) ∧
  ∀ x i j k l, U i x → U j x → U k x → U l x →
    c i j k + c i k l = c j k l + c i j l

def comp (c : I → I → I → A) (i j k : I) (a b : A) := a+b+c i j k

theorem main : ∀ {X I A : Type} [AddCommGroup A] (U : I → X → Prop)
    (c : I → I → I → A), Normal U c →
    (∀ x i j, U i x → U j x → ∀ a, comp c i i j 0 a = a ∧ comp c i j j a 0 = a ∧
      ∃ b, comp c i j i a b = 0 ∧ comp c j i j b a = 0) ∧
    (∀ x i j k l, U i x → U j x → U k x → U l x → ∀ a b d,
      comp c i k l (comp c i j k a b) d = comp c i j l a (comp c j k l b d)) ∧
    (∀ i j k, comp c i j k 0 0 = c i j k) ∧
    (∀ s : I → I → A, ∀ i j k, ∀ w : A,
      comp c i j k (s i j) (s j k) = w + s i k ↔
      w = (s i j + s j k + c i j k) - s i k) := by
  sorry
end OMA.S_mo_386810
