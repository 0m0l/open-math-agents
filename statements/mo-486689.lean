import Mathlib

/-!
# Abelian category containing both vector spaces and profinite vector spaces

Source: https://mathoverflow.net/questions/486689, asked by HJK.
Credit: @evnsnclr

For an arbitrary field k, is there an abelian category of which both the
category of all k-vector spaces and the category of profinite k-vector spaces
are full subcategories with the finite-dimensional spaces as their common
subcategory, and which is equivalent to its own opposite?

The opening definitions give `ModuleCat` over a field for B and give pro-objects
of finite-dimensional vector spaces for C, in the sense of the linked discussion
at https://mathoverflow.net/questions/455285. We represent C by the opposite of
`ModuleCat`, using the duality between B and C stated in the question. The field
and vector space carriers lie in the same arbitrary universe `u`.

In the existence question, containment as full subcategories is expressed by
fully faithful functors, so the subcategories are realized up to equivalence.
The sentence `Here, A = B ∩ C` is expressed by a natural isomorphism between
the two embeddings of A and by equality of its essential image with the
intersection of the two essential images. The inclusion of A into C sends a
finite-dimensional space to the constant pro-object on that space. In the
opposite-category presentation of C, this is the algebraic dual on objects
and the transpose on linear maps. HJK's endorsement of Tate vector spaces
also supports interpreting A as a shared subcategory
(https://mathoverflow.net/questions/486689#comment1268763_486689).
Self-duality is expressed by an equivalence with the opposite category.

Not stated here: The dualities in the setup are background.
The locally compact group example and the group scheme motivation concern
other categories.

Controls: Over the fields of orders 2 and 3, enumerated matrices for source
and target dimensions (0,0), (0,2), (1,2), (2,1), (2,2). The transpose gave a
bijection to matrices in the reverse direction. For dimension triples
(0,0,0), (1,2,1), (2,1,2), transposing the composite agreed with composing
the transposes in reverse order for every pair of matrices.
Appending the unique zero-to-zero morphism in the complementary product
factor left each hom-set count unchanged. The two zero-factor embeddings
send the one-dimensional space to dimension pairs (1,0) and (0,1), so
these embeddings fail the shared-subcategory condition.
-/

namespace OMA.S_mo_486689

open CategoryTheory

universe u

/-- Profinite vector spaces, presented via the duality with discrete vector spaces. -/
abbrev ProfiniteVect (k : Type u) [Field k] := (ModuleCat.{u} k)ᵒᵖ

/-- The constant pro-object inclusion in the opposite-category presentation. -/
def finiteToProfinite (k : Type u) [Field k] : FGModuleCat.{u} k ⥤ ProfiniteVect k where
  obj V := Opposite.op (ModuleCat.of k (Module.Dual k V))
  map f := (ModuleCat.ofHom f.hom.hom.dualMap).op
  map_id V := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    exact LinearMap.dualMap_id
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    rfl

theorem main : ∀ (k : Type u) [Field k],
    ∃ (D : Type (u + 1)) (cat : Category.{u} D),
      letI := cat
      Nonempty (Abelian D) ∧ Nonempty (D ≌ Dᵒᵖ) ∧
        ∃ (iB : ModuleCat.{u} k ⥤ D) (iC : ProfiniteVect k ⥤ D),
          Nonempty iB.FullyFaithful ∧ Nonempty iC.FullyFaithful ∧
          Nonempty ((ModuleCat.isFG.{u} k).ι ⋙ iB ≅ finiteToProfinite k ⋙ iC) ∧
          ∀ X : D, (iB.essImage X ∧ iC.essImage X) ↔
            ((ModuleCat.isFG.{u} k).ι ⋙ iB).essImage X := by
  sorry

end OMA.S_mo_486689

