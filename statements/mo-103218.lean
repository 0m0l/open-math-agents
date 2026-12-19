import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.Order.Preorder.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The last-vertex comparison need not admit a lift

Source: https://mathoverflow.net/questions/103218

This answers the explicit factorization question in the edit. The subdivision and the
categorification are Mathlib's actual subdivision and left adjoint to the nerve.
The last-vertex map is induced by taking maxima on the subdivisions of standard simplices.
-/

open CategoryTheory PartialOrder Opposite

namespace OMA.S_mo_103218

universe u v

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

private def exists_chainMax (s : NonemptyFiniteChains P) :
    ∃ m ∈ s.finset, ∀ x ∈ s.finset, x ≤ m := by
  obtain ⟨m, hm⟩ := s.finset.exists_maximal s.nonempty
  refine ⟨m, hm.1, ?_⟩
  intro x hx
  rcases s.comparable ⟨x, hx⟩ ⟨m, hm.1⟩ with h | h
  · exact h
  · exact hm.2 hx h

/-- The greatest member of a nonempty finite chain. -/
noncomputable def chainMax (s : NonemptyFiniteChains P) : P :=
  (exists_chainMax s).choose

def chainMax_mem (s : NonemptyFiniteChains P) : chainMax s ∈ s.finset :=
  (exists_chainMax s).choose_spec.1

def le_chainMax (s : NonemptyFiniteChains P) {x : P} (hx : x ∈ s.finset) :
    x ≤ chainMax s :=
  (exists_chainMax s).choose_spec.2 x hx

def chainMax_map (s : NonemptyFiniteChains P) (f : P →o Q) :
    chainMax (s.map f) = f (chainMax s) := by
  apply le_antisymm
  · obtain ⟨a, ha, hea⟩ := (NonemptyFiniteChains.mem_map_iff s f _).mp (chainMax_mem (s.map f))
    rw [← hea]
    exact f.monotone (le_chainMax s ha)
  · exact le_chainMax (s.map f) ((NonemptyFiniteChains.mem_map_iff s f _).mpr
      ⟨chainMax s, chainMax_mem s, rfl⟩)

/-- Taking the greatest member is monotone for inclusions of chains. -/
noncomputable def chainMaxHom (P : Type u) [PartialOrder P] : NonemptyFiniteChains P →o P where
  toFun := chainMax
  monotone' s t h :=
    le_chainMax t ((Finset.le_iff_subset.mp ((NonemptyFiniteChains.le_iff _ _).mp h)) (chainMax_mem s))

/-- The last-vertex operation on the finite-chain functor of partial orders. -/
noncomputable def maxNat : PartOrd.nonemptyFiniteChainsFunctor.{u} ⟶ 𝟭 PartOrd.{u} where
  app X := PartOrd.ofHom (chainMaxHom X)
  naturality X Y f := by
    apply PartOrd.ext
    intro s
    exact chainMax_map s f.hom

/-- The standard simplex is naturally the nerve of its ordered vertex set. -/
def stdNerveIso : SSet.stdSimplex.{0} ≅ SimplexCategory.toPartOrd.{0} ⋙ PartOrd.nerveFunctor :=
  NatIso.ofComponents (fun n ↦ SSet.stdSimplex.isoNerve n.len) (by
    intro n m f
    ext1 d
    apply ConcreteCategory.hom_ext _ _
    intro σ
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    rfl)

/-- On a standard simplex, send a nonempty face to its largest vertex. -/
noncomputable def standardLast : SimplexCategory.sd.{0} ⟶ SSet.stdSimplex.{0} :=
  Functor.whiskerLeft SimplexCategory.toPartOrd (Functor.whiskerRight maxNat PartOrd.nerveFunctor) ≫ stdNerveIso.inv

/-- The canonical last-vertex map from barycentric subdivision. -/
noncomputable def lastVertex : SSet.sd.{0} ⟶ 𝟭 SSet.{0} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv (𝟭 _) standardLast

noncomputable abbrev lastVertexAt (X : SSet.{0}) : SSet.sd.obj X ⟶ X := lastVertex.app X

/-- The double last-vertex map can fail to lift even an identity functor strictly. -/
theorem main : ∃ X : SSet.{0}, ¬ ∃ lift : SSet.hoFunctor.obj X ⟶
    SSet.hoFunctor.obj (SSet.sd.obj (SSet.sd.obj X)),
      lift ≫ SSet.hoFunctor.map (lastVertexAt (SSet.sd.obj X) ≫ lastVertexAt X) =
        𝟙 (SSet.hoFunctor.obj X) := by
  sorry

end OMA.S_mo_103218
