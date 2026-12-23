import OMAStatements.S_mo_346293
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Topology.Homotopy.Contractible

-- Credit: @AlAntonov

namespace OMA.R_mo_346293_R1

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_346293
open scoped Manifold ContDiff

/-- The exponential sequence of sheaves, expressed by its three objects and exactness. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
    ∃ S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)),
      S.ShortExact ∧
      Nonempty (S.X₁ ≅ (constantSheaf (Opens.grothendieckTopology (TopCat.of X))
        AddCommGrpCat).obj (AddCommGrpCat.of ℤ)) ∧
      Nonempty (S.X₂ ≅
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))) ∧
      Nonempty (S.X₃ ≅ holomorphicUnits d X)

/-- A cover with empty or contractible finite intersections acyclic for additive holomorphic functions. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
    ∃ C : Set (Opens X), sSup C = ⊤ ∧
      ∀ S : Finset (Opens X), S.Nonempty → (↑S : Set (Opens X)) ⊆ C →
        (IsEmpty ↥(S.inf id) ∨ ContractibleSpace ↥(S.inf id)) ∧
        ∀ k : ℕ, Subsingleton
          (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
            ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
              (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) (S.inf id))

/-- The constant integer sheaf has no higher cohomology on empty or contractible opens. -/
def H3 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]
    (U : Opens X), (IsEmpty ↥U ∨ ContractibleSpace ↥U) →
      ∀ k : ℕ, Subsingleton
        (((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℤ)).H' (k + 1) U)

private theorem H'_of_iso {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (e : F ≅ G) (U : Opens X) (n : ℕ) (h : Subsingleton (G.H' n U)) :
    Subsingleton (F.H' n U) := by
  let e' := ((Sheaf.cohomologyPresheafFunctor _ n).mapIso e).app (op U)
  exact e'.addCommGroupIsoToAddEquiv.injective.subsingleton

private theorem H'_quotient {X : TopCat.{0}} (U : Opens X)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact)
    (n : ℕ) (h₂ : Subsingleton (S.X₂.H' n U)) (h₁ : Subsingleton (S.X₁.H' (n + 1) U)) :
    Subsingleton (S.X₃.H' n U) := by
  let P : TopCat.Sheaf AddCommGrpCat.{0} X := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)
  change Subsingleton (Abelian.Ext P S.X₃ n)
  change Subsingleton (Abelian.Ext P S.X₂ n) at h₂
  change Subsingleton (Abelian.Ext P S.X₁ (n + 1)) at h₁
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ P hS x (n₁ := n + 1) rfl
    (h₁.elim _ 0)
  rw [h₂.elim y 0] at hy
  simpa using hy.symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_346293.main := by
  intro h1 h2 h3 d X _ _ _ _ _
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := h1 d X
  obtain ⟨C, hC, hInt⟩ := h2 d X
  refine ⟨C, hC, ?_⟩
  intro T hn ht k
  obtain ⟨hcontr, hadd⟩ := hInt T hn ht
  exact H'_of_iso e₃.symm (T.inf id) (k + 1)
    (H'_quotient (T.inf id) hS (k + 1)
      (H'_of_iso e₂ (T.inf id) (k + 1) (hadd k))
      (H'_of_iso e₁ (T.inf id) (k + 2) (h3 d X (T.inf id) hcontr (k + 1))))

end OMA.R_mo_346293_R1

