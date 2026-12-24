import OMAReductions.R_mo_346293_R1
import Mathlib.Analysis.Convex.Contractible

-- Reduction mo-346293.R1.H2.R1 of step mo-346293.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_346293_R1_H2_R1

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

private theorem mem_meet {X : Type} [TopologicalSpace X] (S : Finset (Opens X)) (x : X) :
    x ∈ (↑(S.inf id) : Set X) ↔ ∀ V ∈ S, x ∈ (V : Set X) := by
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
  exact Set.mem_iInter₂

/-- Work in a single chart chosen from the family. All witnesses for a point
of the intersection of the images lie in U, so injectivity identifies them. -/
private theorem convex_meet {d : ℕ} {X : Type} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (Fin d → ℂ)) (U : Opens X)
    (S : Finset (Opens X)) (hu : U ∈ S) (hs : (U : Set X) ⊆ e.source)
    (h : ∀ V ∈ S, Convex ℝ (e '' ((U : Set X) ∩ (V : Set X)))) :
    Convex ℝ (e '' (↑(S.inf id) : Set X)) := by
  have he : e '' (↑(S.inf id) : Set X) =
      ⋂ V ∈ S, e '' ((U : Set X) ∩ (V : Set X)) := by
    ext y
    rw [Set.mem_iInter₂]
    constructor
    · rintro ⟨x, hx, rfl⟩ V hV
      exact ⟨x, ⟨(mem_meet S x).mp hx U hu, (mem_meet S x).mp hx V hV⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, heq⟩ := hy U hu
      refine ⟨x, (mem_meet S x).mpr ?_, heq⟩
      intro V hV
      obtain ⟨w, hw, hw'⟩ := hy V hV
      have hwx : w = x := e.injOn (hs hw.1) (hs hx.1) (hw'.trans heq.symm)
      exact hwx ▸ hw.2
  rw [he]
  exact convex_iInter₂ h

/-- A geometric cover condition involving only pairs, including U = V. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
    ∃ C : Set (Opens X), sSup C = ⊤ ∧
      ∀ U ∈ C, ∃ x : X, (U : Set X) ⊆ (chartAt (Fin d → ℂ) x).source ∧
        ∀ V ∈ C, Convex ℝ (chartAt (Fin d → ℂ) x '' ((U : Set X) ∩ (V : Set X)))

/-- Local vanishing for one open with convex image, including the empty open. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]
    (U : Opens X) (x : X), (U : Set X) ⊆ (chartAt (Fin d → ℂ) x).source →
      Convex ℝ (chartAt (Fin d → ℂ) x '' (U : Set X)) →
      ∀ k : ℕ, Subsingleton
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) U)

theorem main : H1 → H2 → OMA.R_mo_346293_R1.H2 := by
  intro h₁ h₂ d X _ _ _ _ _
  obtain ⟨C, hC, hchart⟩ := h₁ d X
  refine ⟨C, hC, ?_⟩
  intro S hn hc
  obtain ⟨U, hu⟩ := hn
  obtain ⟨x, hs, hpair⟩ := hchart U (hc hu)
  let e := chartAt (Fin d → ℂ) x
  have hsub : (↑(S.inf id) : Set X) ⊆ e.source :=
    fun y hy => hs ((mem_meet S y).mp hy U hu)
  have hconv := convex_meet e U S hu hs (fun V hv => hpair V (hc hv))
  refine ⟨?_, h₂ d X (S.inf id) x hsub hconv⟩
  by_cases hne : (↑(S.inf id) : Set X).Nonempty
  · right
    exact (e.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mpr
      (hconv.contractibleSpace (hne.image e))
  · exact Or.inl (Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

end OMA.R_mo_346293_R1_H2_R1
