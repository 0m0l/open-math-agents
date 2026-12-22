import OMAStatements.S_mo_369660

open OMA.S_mo_369660

namespace OMA.P_mo_369660

open Tile

def fastTag (v : Boundary) : Option Tile :=
  some (if v.val % 7 % 2 = 0 then square else triangle)

set_option maxHeartbeats 10000000 in
lemma tag_correct : ∀ v : Boundary, boundaryTag v = fastTag v := by decide

def fastEdge (forward : Bool) (v : Boundary) : Option Tile :=
  fastTag (if forward then v else advance false v)

lemma edge_correct (forward : Bool) (v : Boundary) :
    edgeTag forward v = fastEdge forward v := tag_correct _

lemma corners_ne : ∀ (b : Bool) (i : Fin 6),
    corner b i ≠ corner b (nextCorner i) := by decide

def Mismatch (arc : List Tile) : Prop :=
  ∀ (forward : Bool) (start : Boundary), ∃ j : Fin arc.length,
    some (arc.get j) = fastEdge forward (walk forward start j.val)

lemma mismatch_no_fit {arc : List Tile} (h : Mismatch arc) (forward : Bool)
    (start : Boundary) : ¬ FitsClosedLinks arc forward start := by
  intro hf
  obtain ⟨j, hj⟩ := h forward start
  obtain ⟨b, i, h₁, h₂⟩ := hf j
  apply corners_ne b i
  apply Option.some.inj
  rw [h₁, edge_correct, ← hj, h₂]

set_option maxHeartbeats 10000000 in
lemma wedge_cases : ∀ v : Boundary,
    oldWedge v = some [square] ∨
    oldWedge v = some [square, triangle] ∨
    oldWedge v = some [triangle, square] := by decide

set_option maxHeartbeats 10000000 in
lemma mismatch_one : Mismatch (singleArc [square] false) := by
  unfold Mismatch
  decide

set_option maxHeartbeats 10000000 in
lemma mismatch_two : Mismatch (singleArc [square, triangle] false) := by
  unfold Mismatch
  decide

set_option maxHeartbeats 10000000 in
lemma mismatch_three : Mismatch (singleArc [triangle, square] true) := by
  unfold Mismatch
  decide

def pArc : List Tile :=
  [square, square, triangle, square, square, square, square,
   triangle, square, triangle, square, square]

lemma pictured_eq : picturedArc = some pArc := by decide

set_option maxHeartbeats 10000000 in
lemma mismatch_pictured : Mismatch pArc := by
  unfold Mismatch
  decide

end OMA.P_mo_369660

open OMA.P_mo_369660
open Tile

theorem OMA.solution : type_of% @OMA.S_mo_369660.main := by
  constructor
  · intro v
    rcases wedge_cases v with h | h | h
    · refine ⟨[square], h, ⟨false, rfl⟩, ?_⟩
      intro b f s hb
      cases b
      · exact mismatch_no_fit mismatch_one f s
      · contradiction
    · refine ⟨[square, triangle], h, ⟨false, rfl⟩, ?_⟩
      intro b f s hb
      cases b
      · exact mismatch_no_fit mismatch_two f s
      · contradiction
    · refine ⟨[triangle, square], h, ⟨true, rfl⟩, ?_⟩
      intro b f s hb
      cases b
      · contradiction
      · exact mismatch_no_fit mismatch_three f s
  · exact ⟨pArc, pictured_eq, mismatch_no_fit mismatch_pictured⟩
