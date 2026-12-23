import Mathlib

/-!
# Sheaves of sections of smooth locally trivial fiber bundles

Source: https://mathoverflow.net/questions/485116/sheaves-and-fibre-bundles

This answers the necessary-and-sufficient-conditions question for smooth local
sections. For any fixed typical smooth fiber `F`, use restriction-compatible
local charts for a plain set-valued sheaf. Test both that change of chart at a
point depends only on the input value there and that the induced changes of
chart are jointly smooth. The bundle side uses local trivializations on its
total space, and sections on every open set, with their ordinary restrictions.
-/

namespace OMA.S_mo_485116

open Bundle CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens Set
open scoped Manifold ContDiff

noncomputable section

variable {B F EB EF HB HF : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace HB] [TopologicalSpace HF] [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [ChartedSpace HB B] [ChartedSpace HF F]
    (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF)

abbrev PlainSheaf (B : Type) [TopologicalSpace B] := TopCat.Sheaf (Type) (TopCat.of B)

abbrev SSec (S : PlainSheaf B) (U : Opens B) := S.presheaf.obj (op U)

def res (S : PlainSheaf B) {U V : Opens B} (h : V ≤ U) (s : SSec S U) : SSec S V :=
  S.presheaf.map (homOfLE h).op s

abbrev CV (U : Opens B) := C^∞⟮IB, U; IF, F⟯

def constV (U : Opens B) (v : F) : CV (F := F) IB IF U := ⟨fun _ ↦ v, contMDiff_const⟩

def restrictV {U V : Opens B} (h : V ≤ U) (f : CV (F := F) IB IF U) : CV (F := F) IB IF V :=
  ⟨f ∘ Set.inclusion h, f.contMDiff.comp (contMDiff_inclusion h)⟩

variable {IB IF}

/-- Coordinate charts of a plain set-valued sheaf, natural under restriction. -/
structure LocalCoordinates (S : PlainSheaf B) (IB : ModelWithCorners ℝ EB HB)
    (IF : ModelWithCorners ℝ EF HF) where
  Index : Type
  U : Index → Opens B
  chart : ∀ i : Index, ∀ V : Opens B, V ≤ U i → SSec S V ≃ CV (F := F) IB IF V
  cover : ∀ x : B, ∃ i : Index, x ∈ U i
  natural : ∀ i : Index, ∀ {V W : Opens B} (hV : V ≤ U i) (hW : W ≤ V) (s : SSec S V),
      chart i W (hW.trans hV) (res S hW s) =
        restrictV IB IF hW (chart i V hV s)

variable {S : PlainSheaf B} (L : LocalCoordinates (F := F) S IB IF)

def chartChange (i j : L.Index) (x : B) (v : F) : F := by
  classical
  exact if h : x ∈ L.U i ⊓ L.U j then
    L.chart j (L.U i ⊓ L.U j) inf_le_right
      ((L.chart i (L.U i ⊓ L.U j) inf_le_left).symm (constV IB IF _ v)) ⟨x,h⟩
  else v

/-- Order-zero compatibility at each point of each overlapping open. Transitions are computed
from the sheaf charts and constant sections, so there are no bundle maps among the input data. -/
def PointwiseCompatible : Prop :=
  ∀ i j : L.Index, ∀ (V : Opens B) (hi : V ≤ L.U i) (hj : V ≤ L.U j)
    (s : SSec S V) (x : V),
      L.chart j V hj s x = chartChange L i j x.1 (L.chart i V hi s x)

/-- Joint smoothness is tested on the transition determined by constant sections. -/
def SmoothChanges : Prop :=
  ∀ i j : L.Index, ContMDiffOn (IB.prod IF) IF ∞ (fun q : B × F ↦ chartChange L i j q.1 q.2)
    (((L.U i ⊓ L.U j : Opens B) : Set B) ×ˢ (Set.univ : Set F))

/-- A smooth atlas on the total space of a bundle of fibers `E`, given by actual
bundle trivializations. The overlap maps are the canonical maps of the trivializations. -/
structure SmoothBundleAtlas (E : B → Type) [TopologicalSpace (TotalSpace F E)]
    (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF) where
  Index : Type
  chart : Index → Trivialization F (π F E)
  cover : ∀ x : B, ∃ i : Index, x ∈ (chart i).baseSet
  smooth : ∀ i j, ContMDiffOn (IB.prod IF) IF ∞
    (fun p : B × F ↦ (chart i).coordChange (chart j) p.1 p.2)
    (((chart i).baseSet ∩ (chart j).baseSet) ×ˢ (Set.univ : Set F))

section ActualBundle

variable {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  (A : SmoothBundleAtlas (F := F) E IB IF)

abbrev actualChartOpen (i : A.Index) : Opens B := ⟨(A.chart i).baseSet,(A.chart i).open_baseSet⟩

/-- Smooth sections are dependent functions over the given open set. In each
bundle trivialization their fiber coordinate is a smooth map into `F`. -/
abbrev ActualSec (U : Opens B) :=
  {s : ∀ x : U, E x.1 //
    ∀ (i : A.Index) (V : Opens B) (hV : V ≤ U), V ≤ actualChartOpen A i →
      ContMDiff IB IF ∞ (fun x : V ↦ (A.chart i ⟨x.1, s ⟨x.1,hV x.2⟩⟩).2)}

def actualRes {U V : Opens B} (h : V ≤ U) (s : ActualSec A U) : ActualSec A V :=
  ⟨fun x ↦ s.1 ⟨x.1,h x.2⟩,fun i W hW hi ↦ s.2 i W (hW.trans h) hi⟩

def smoothSectionPresheaf : TopCat.Presheaf (Type) (TopCat.of B) where
  obj U := ActualSec A (unop U)
  map f := ↾(actualRes A (leOfHom f.unop))
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

end ActualBundle

/-- Characterization for plain set-valued sheaves and smooth locally trivial
bundles over a smooth manifold, with fixed typical fiber `F`. -/
theorem main :
    ∀ (S : PlainSheaf B) (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF),
    ∀ [IsManifold IB ∞ B] [IsManifold IF ∞ F],
    (∃ L : LocalCoordinates (F := F) S IB IF, PointwiseCompatible L ∧ SmoothChanges L) ↔
      ∃ (E : B → Type) (T : TopologicalSpace (TotalSpace F E)),
        letI := T
        ∃ A : SmoothBundleAtlas (F := F) E IB IF, Nonempty (S.presheaf ≅ smoothSectionPresheaf A) := by
  sorry

end
end OMA.S_mo_485116
