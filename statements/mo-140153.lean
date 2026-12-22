import Mathlib

/-!
# Reconstructing complexes of sheaves from their cohomology sheaves

Source: https://mathoverflow.net/questions/140153
Credit: @samuelkahessay

Here is one choice of additional structure on the cohomology sheaves.
In each degree choose an epimorphism pᵢ : Zᵢ ⟶ Hᵢ. Independently for
each i choose an extension of ker(pᵢ₊₁) by Zᵢ. Each extension is an
ordinary short exact sequence of sheaves. No higher compatibility
conditions are imposed on this list of choices.

This works in any abelian category, in particular sheaves of abelian
groups or of modules on any space. For a prescribed stratification
one simply ranges over H consisting of constructible sheaves, since
constructibility in the derived category is a condition on cohomology.
Auxiliary terms need not be constructible. The classification allows
unbounded complexes and makes no finiteness claim about the choices.
-/

namespace OMA.S_mo_140153

open CategoryTheory Limits DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

structure Recipe (H : ℤ → C) where
  Z : ℤ → C
  p : ∀ i, Z i ⟶ H i
  epi : ∀ i, Epi (p i)
  T : ℤ → C
  inc : ∀ i, Z i ⟶ T i
  pr : ∀ i, T i ⟶ kernel (p (i+1))
  zero : ∀ i, inc i ≫ pr i = 0
  short : ∀ i, (ShortComplex.mk (inc i) (pr i) (zero i)).ShortExact

variable {H : ℤ → C}

noncomputable def Recipe.delta (D : Recipe H) (i : ℤ) : D.T i ⟶ D.T (i+1) :=
  D.pr i ≫ kernel.ι (D.p (i+1)) ≫ D.inc (i+1)

noncomputable def Recipe.splice (D : Recipe H) : CochainComplex C ℤ :=
  CochainComplex.of D.T D.delta (by
    intro i
    have h := D.zero (i+1)
    simp only [Recipe.delta,Category.assoc,reassoc_of% h,zero_comp,comp_zero])

/-- A single common refinement. This test only asks for maps of complexes
inducing isomorphisms on cohomology, with no derived morphisms as input. -/
def Common (D E : Recipe H) : Prop :=
  ∃ (F : Recipe H) (a : F.splice ⟶ D.splice) (b : F.splice ⟶ E.splice),
    QuasiIso a ∧ QuasiIso b

theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (H : ℤ → C),
    (∀ K : CochainComplex C ℤ, (∀ i, Nonempty (K.homology i ≅ H i)) ↔
      ∃ D : Recipe H, D.splice = K) ∧
    (∀ X : DerivedCategory C, (∀ i, Nonempty ((homologyFunctor C i).obj X ≅ H i)) ↔
      ∃ D : Recipe H, Nonempty (Q.obj D.splice ≅ X)) ∧
    (∀ D E : Recipe H, Nonempty (Q.obj D.splice ≅ Q.obj E.splice) ↔ Common D E) := by
  sorry

end OMA.S_mo_140153
