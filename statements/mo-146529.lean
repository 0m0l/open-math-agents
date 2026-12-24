import Mathlib

/-!
# Heegaard genus of the hyperbolic dodecahedral space (is it 3 or 4?)

Source: https://mathoverflow.net/questions/146529
Credit: @qadmium
Conventions: arXiv:1702.08080 §3.1 (3π/5 twist), arXiv:2403.11659 §2.6 (splitting).
The polar of an icosahedron has the same face identifications as the hyperbolic model in the Klein ball. Each normal is outward, so opposite normals give inverse identifications. The block is a planar disk with g holes times an interval. The question asks for a splitting of genus three.
-/

namespace OMA.S_mo_146529

open Set

abbrev V := Fin 3 → ℝ

def FaceNormal (v : V) : Prop :=
  let φ := (1 + Real.sqrt 5) / 2
  ∃ a b : ℝ, (a = -1 ∨ a = 1) ∧ (b = -φ ∨ b = φ) ∧
    (v = ![0, a, b] ∨ v = ![b, 0, a] ∨ v = ![a, b, 0])

def solid : Set V := {x | ∀ v, FaceNormal v → dotProduct v x ≤ 1}

noncomputable def opposite (v x : V) : V :=
  let c := (dotProduct v v)⁻¹ • v
  let u := (Real.sqrt (dotProduct v v))⁻¹ • v
  let θ := 3 * Real.pi / 5
  (-c) + Real.cos θ • (x - c) + Real.sin θ • crossProduct u (x - c)

def FacePair (x y : solid) : Prop :=
  ∃ v, FaceNormal v ∧ dotProduct v x.val = 1 ∧ y.val = opposite v x.val

abbrev WeberSeifert := Quot FacePair

def block (g : ℕ) : Set V :=
  {x | x 0 ∈ Icc 0 (3 * (g : ℝ) + 1) ∧ x 1 ∈ Icc 0 3 ∧ x 2 ∈ Icc 0 1 ∧
    ∀ i : ℕ, i < g → ¬(x 0 ∈ Ioo (3 * (i : ℝ) + 1) (3 * (i : ℝ) + 2) ∧ x 1 ∈ Ioo 1 2)}

def Splits (X : Type) [TopologicalSpace X] (g : ℕ) : Prop :=
  let B : Set (block g) := {x | x.val ∈ frontier (block g)}
  ∃ f h : block g → X, Topology.IsEmbedding f ∧ Topology.IsEmbedding h ∧
    range f ∪ range h = univ ∧ range f ∩ range h = f '' B ∧ range f ∩ range h = h '' B

theorem main :
    Splits WeberSeifert 3 := by
  sorry

end OMA.S_mo_146529
