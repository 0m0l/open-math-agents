import OMAStatements.S_mo_369660

namespace OMA.S_mo_369660

private def sideTag (v : Boundary) : Tile :=
  if v.val % 7 == 1 || v.val % 7 == 3 || v.val % 7 == 5 then
    .triangle
  else
    .square

private theorem patchBoundaryTags :
    ∀ v : Boundary,
      incidentTiles patchFaces v.val (advance true v).val = [sideTag v] := by
  decide +kernel

private theorem boundaryTag_eq (v : Boundary) : boundaryTag v = some (sideTag v) := by
  simp [boundaryTag, uniqueTile, patchBoundaryTags v]

private def sideWedge (v : Boundary) : List Tile :=
  if v.val % 7 == 0 then [sideTag v]
  else [sideTag (advance false v), sideTag v]

private theorem oldWedge_eq : ∀ v : Boundary, oldWedge v = some (sideWedge v) := by
  decide +kernel

private theorem sideWedgeExtends :
    ∀ v : Boundary, ∃ triangleFirst : Bool,
      (vertexWord triangleFirst).take (sideWedge v).length = sideWedge v := by
  decide +kernel

private def picturedWord : List Tile :=
  [.square, .square, .triangle, .square, .square, .square,
   .square, .triangle, .square, .triangle, .square, .square]

private theorem picturedArc_eq : picturedArc = some picturedWord := by
  decide +kernel

private def ConsecutiveSquares (arc : List Tile) : Prop :=
  ∃ a b : Fin arc.length, b.val = a.val + 1 ∧
    arc.get a = .square ∧ arc.get b = .square

private instance (arc : List Tile) : Decidable (ConsecutiveSquares arc) := by
  unfold ConsecutiveSquares
  infer_instance

private theorem singleSquaresBySide :
    ∀ v : Boundary, ∀ triangleFirst : Bool,
      (vertexWord triangleFirst).take (sideWedge v).length = sideWedge v →
      ConsecutiveSquares (singleArc (sideWedge v) triangleFirst) := by
  decide +kernel

private theorem picturedSquares : ConsecutiveSquares picturedWord := by
  decide +kernel

private theorem adjacentCorners :
    ∀ triangleFirst : Bool, ∀ i : Fin 6,
      corner triangleFirst (nextCorner i) = .square →
      corner triangleFirst i = .triangle := by
  decide +kernel

private def sideEdgeTag (forward : Bool) (v : Boundary) : Tile :=
  sideTag (if forward then v else advance false v)

private theorem noSideTrianglePair :
    ∀ forward : Bool, ∀ v : Boundary,
      ¬ (sideEdgeTag forward v = .triangle ∧
        sideEdgeTag forward (advance forward v) = .triangle) := by
  decide +kernel

private theorem noBoundaryTrianglePair (forward : Bool) (v : Boundary) :
    ¬ (edgeTag forward v = some .triangle ∧
      edgeTag forward (advance forward v) = some .triangle) := by
  simpa only [edgeTag, boundaryTag_eq, sideEdgeTag, Option.some.injEq]
    using noSideTrianglePair forward v

private theorem squaresPreventFit (arc : List Tile) (forward : Bool) (start : Boundary)
    (squares : ConsecutiveSquares arc) : ¬ FitsClosedLinks arc forward start := by
  intro fits
  obtain ⟨a, b, next, squareA, squareB⟩ := squares
  obtain ⟨firstA, cornerA, oldA, newA⟩ := fits a
  obtain ⟨firstB, cornerB, oldB, newB⟩ := fits b
  have left : edgeTag forward (walk forward start a.val) = some .triangle :=
    oldA.symm.trans (congrArg some (adjacentCorners firstA cornerA (newA.trans squareA)))
  have right : edgeTag forward (walk forward start b.val) = some .triangle :=
    oldB.symm.trans (congrArg some (adjacentCorners firstB cornerB (newB.trans squareB)))
  rw [next] at right
  exact noBoundaryTrianglePair forward (walk forward start a.val) ⟨left, right⟩

theorem solution :
    (∀ v : Boundary, ∃ wedge : List Tile,
      oldWedge v = some wedge ∧
      (∃ triangleFirst : Bool, (vertexWord triangleFirst).take wedge.length = wedge) ∧
      ∀ triangleFirst forward : Bool, ∀ start : Boundary,
        (vertexWord triangleFirst).take wedge.length = wedge →
        ¬ FitsClosedLinks (singleArc wedge triangleFirst) forward start) ∧
    (∃ arc : List Tile, picturedArc = some arc ∧
      ∀ forward : Bool, ∀ start : Boundary, ¬ FitsClosedLinks arc forward start) := by
  constructor
  · intro v
    refine ⟨sideWedge v, oldWedge_eq v, sideWedgeExtends v, ?_⟩
    intro triangleFirst forward start agrees
    exact squaresPreventFit _ forward start (singleSquaresBySide v triangleFirst agrees)
  · refine ⟨picturedWord, picturedArc_eq, ?_⟩
    intro forward start
    exact squaresPreventFit _ forward start picturedSquares

end OMA.S_mo_369660

theorem OMA.solution : type_of% @OMA.S_mo_369660.main :=
  OMA.S_mo_369660.solution
