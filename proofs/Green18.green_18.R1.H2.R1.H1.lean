import OMAReductions.R_Green18_green_18_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
Solymosi's triangle argument for the counting form of the abelian corners theorem.
We use Mathlib's tripartite graph and triangle removal bound, as in the OMA
proof of the BMZ corners theorem. Commutativity identifies the two steps.
-/

namespace Green18Corners

open Finset SimpleGraph TripartiteFromTriangles

variable {G : Type*} [CommGroup G]

/-- Each point of the set labels a triangle by its row, column and product. -/
def triangleIndices (A : Finset (G × G)) : Finset (G × G × G) :=
  A.map ⟨fun (x, y) ↦ (x, y, x * y), by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl⟩

@[simp] lemma mem_triangleIndices {A : Finset (G × G)} {a b c : G} :
    (a, b, c) ∈ triangleIndices A ↔ (a, b) ∈ A ∧ c = a * b := by
  simp only [triangleIndices, Prod.ext_iff, mem_map, Prod.exists, eq_comm]
  exact ⟨fun ⟨_, _, h, rfl, rfl, he⟩ ↦ ⟨h, he⟩, fun h ↦ ⟨_, _, h.1, rfl, rfl, h.2⟩⟩

instance {A : Finset (G × G)} : ExplicitDisjoint (triangleIndices A) := by
  constructor <;> simp +contextual

lemma triangles_lower {α : ℝ} [Fintype G] [DecidableEq G] (A : Finset (G × G))
    (hA : α * (Fintype.card G : ℝ) ^ 2 ≤ A.card) :
    27 * triangleRemovalBound (α / 9) * (Fintype.card G : ℝ) ^ 3 ≤
      ((graph (triangleIndices A)).cliqueFinset 3).card := by
  have hfar : (graph (triangleIndices A)).FarFromTriangleFree (α / 9) := by
    apply farFromTriangleFree
    rw [triangleIndices, card_map]
    push_cast
    calc
      _ = α * (Fintype.card G : ℝ) ^ 2 := by ring
      _ ≤ _ := hA
  calc
    _ = triangleRemovalBound (α / 9) * (Fintype.card (G ⊕ G ⊕ G) : ℝ) ^ 3 := by
      simp only [Fintype.card_sum, Nat.cast_add]
      ring
    _ ≤ _ := hfar.le_card_cliqueFinset

variable [Fintype G] [DecidableEq G]

def allCorners (A : Finset (G × G)) : Finset (G × G × G) :=
  univ.filter fun ⟨x, y, g⟩ ↦ (x, y) ∈ A ∧ (g * x, y) ∈ A ∧ (x, g * y) ∈ A

lemma cliques_le_allCorners (A : Finset (G × G)) :
    ((graph (triangleIndices A)).cliqueFinset 3).card ≤ (allCorners A).card := by
  apply card_le_card_of_surjOn (fun (x, y, g) ↦ toTriangle (x, y, g * (x * y)))
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
    SimpleGraph.is3Clique_iff.1 (mem_cliqueFinset_iff.1 hs)
  obtain ⟨x, y, z, htri, hxy, hxz, hyz⟩ := graph_triple huv huw hvw
  simp only [Graph.in₀₁_iff, Graph.in₀₂_iff, Graph.in₁₂_iff, mem_triangleIndices] at hxy hxz hyz
  obtain ⟨_, hxy, _⟩ := hxy
  obtain ⟨y', hxy', hy'⟩ := hxz
  obtain ⟨x', hx'y, hx'⟩ := hyz
  let g := z / (x * y)
  have hg : g * (x * y) = z := div_mul_cancel ..
  have hgx : g * x = x' := mul_right_cancel (show (g * x) * y = x' * y by rwa [mul_assoc, hg])
  have hgy : g * y = y' := mul_left_cancel (show x * (g * y) = x * y' by rwa [mul_left_comm x g, hg])
  refine ⟨(x, y, g), ?_, ?_⟩
  · exact mem_filter.2 ⟨mem_univ _, hxy, hgx ▸ hx'y, hgy ▸ hxy'⟩
  · simpa only [hg, toTriangle_apply] using htri

private lemma count_allCorners {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) : (allCorners A).card = A.card + Green18.numNaiveCorners A := by
  rw [← card_filter_add_card_filter_not (fun p : G × G × G ↦ p.2.2 = 1)]
  congr 1
  · apply card_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, 1)) <;>
      simp [allCorners, Set.MapsTo, Set.LeftInvOn, Set.RightInvOn] <;> aesop
  · simp [allCorners, Green18.numNaiveCorners, filter_filter, and_comm]

/-- Dense subsets of the square of a sufficiently large finite abelian group
contain a positive proportion of nontrivial naive corners. -/
theorem abelian_corners : OMA.R_Green18_green_18_R1.H2 := by
  intro α hα
  let δ := triangleRemovalBound (α / 9)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  refine ⟨13 * δ, by positivity, ⌈1 / (14 * δ)⌉₊ + 1, ?_⟩
  intro G instG _ _ A habel hm hA
  let : CommGroup G := { instG with mul_comm := habel }
  have lower := triangles_lower A hA
  have upper := cliques_le_allCorners A
  rw [count_allCorners] at upper
  have counted : 27 * δ * (Fintype.card G : ℝ) ^ 3 ≤ A.card + (Green18.numNaiveCorners A : ℝ) :=
    lower.trans (by exact_mod_cast upper)
  have small : (A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
    exact_mod_cast A.card_le_univ.trans_eq (by simp [sq])
  have threshold : 1 / (14 * δ) ≤ (Fintype.card G : ℝ) := Nat.ceil_le.mp (by omega)
  have absorb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp threshold)
    (sq_nonneg (Fintype.card G : ℝ))
  linarith

end Green18Corners

theorem OMA.solution : OMA.R_Green18_green_18_R1_H2_R1.H1 := by
  intro α hα
  obtain ⟨c, hc, m₀, h⟩ := Green18Corners.abelian_corners α hα
  exact ⟨c, hc, m₀, fun G _ _ _ A habel _ ↦ h G A habel⟩
