import OMAStatements.S_mo_137246

open OMA.S_mo_137246

namespace OMA.P_mo_137246

def decode {v : ℕ} [NeZero v] (i : ℕ) : Dart v :=
  (Fin.ofNat v (i / 4), Fin.ofNat 4 (i % 4))

def encode {v : ℕ} (d : Dart v) : ℕ := 4 * d.1.val + d.2.val

def darts {v : ℕ} [NeZero v] (xs : List ℕ) : List (Dart v) := xs.map decode

def K : PlaneCircuit 9 where
  reverse d := decode ([34, 33, 17, 31, 26, 9, 8, 14, 6, 5, 25, 15, 22, 28, 7, 11, 27, 2, 32, 20, 19, 29, 12, 24, 23, 10, 4, 16, 13, 21, 35, 3, 18, 1, 0, 30].getD (encode d) 0)
  boundary F := darts ([[0, 35, 31], [1, 34], [2, 18, 33], [3, 28, 14, 4, 27, 17], [5, 10, 26], [6, 9], [7, 15, 8], [11, 12, 23, 25], [13, 29, 22], [16, 24, 20], [19, 21, 30, 32]].getD F.val [])
  circuit := darts [26, 6, 10, 27, 18, 34, 2, 19, 22, 14, 5, 11, 13, 30, 33, 3, 29, 23]

def L : PlaneCircuit 3 where
  reverse d := decode ([11, 10, 4, 7, 2, 9, 8, 3, 6, 5, 1, 0].getD (encode d) 0)
  boundary F := darts ([[0, 8, 7], [1, 11], [2, 5, 10], [3, 4], [6, 9]].getD F.val [])
  circuit := darts [2, 6, 10, 3, 5, 11]

def f : DartMap 9 3 where
  vertex x := Fin.ofNat 3 x.val
  port d := Fin.ofNat 4 ([0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 3, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0].getD (encode d) 0)


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma kPlane : K.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler PlaneCircuit.follows PlaneCircuit.listsAllDarts
    PlaneCircuit.edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h : ∀ (d : Dart 9) (F : Fin (9 + 2)),
        d ∈ K.circuit → ¬ ((d ∈ K.boundary F ∨ K.reverse d ∈ K.boundary F) ∧
          (K.straightStep d ∈ K.boundary F ∨ K.reverse (K.straightStep d) ∈ K.boundary F)) := by
      decide
    exact fun d hd F => h d F hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma lPlane : L.IsPlaneEuler := by
  unfold PlaneCircuit.IsPlaneEuler PlaneCircuit.follows PlaneCircuit.listsAllDarts
    PlaneCircuit.edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h : ∀ (d : Dart 3) (F : Fin (3 + 2)),
        d ∈ L.circuit → ¬ ((d ∈ L.boundary F ∨ L.reverse d ∈ L.boundary F) ∧
          (L.straightStep d ∈ L.boundary F ∨ L.reverse (L.straightStep d) ∈ L.boundary F)) := by
      decide
    exact fun d hd F => h d F hd

set_option maxHeartbeats 0 in
lemma hom : f.IsHom K L := by
  unfold DartMap.IsHom
  decide

lemma surj : Function.Surjective f.vertex := by
  unfold Function.Surjective
  decide

lemma repeats : f.repeatsCircuit K L 3 := by
  unfold DartMap.repeatsCircuit
  decide

lemma cardL : (L.faceVertices 1).card = 2 := by decide

lemma cardK : (K.faceVertices 7).card = 2 * 2 := by decide

lemma imageFace : (K.faceVertices 7).image f.vertex = L.faceVertices 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma noCommon : ¬ fourCommonVertices K := by
  unfold fourCommonVertices
  decide

end OMA.P_mo_137246

open OMA.P_mo_137246

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro h
  exact noCommon (h K L kPlane lPlane 3 (by decide) f hom surj repeats
    2 2 1 7 cardL cardK imageFace (by decide))
