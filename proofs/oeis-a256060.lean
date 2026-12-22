import OMAStatements.S_oeis_a256060

/-! Credit @zebramaster. Counterexample to the reported optimum in OEIS A256060. -/

open Set

namespace OMA.A256060Proof

open OMA.S_oeis_a256060

private def vertices : Fin 12 → Point :=
  ![(0, 0), (-3, -1), (-4, -2), (-5, -4), (-4, -7), (-3, -9),
    (-1, -10), (2, -10), (4, -9), (5, -6), (5, -3), (3, -1)]

private theorem distinct_vertices : Function.Injective vertices := by decide

private theorem next_ne (i : Fin 12) : next i ≠ i := by
  exact (by decide : ∀ i : Fin 12, next i ≠ i) i

private theorem no_two_edges_parallel :
    ∀ i j : Fin 12, i ≠ j → cross (edge vertices i) (edge vertices j) ≠ 0 := by decide

private theorem squared_lengths : ∀ i : Fin 12, normSq (edge vertices i) ≤ 10 := by decide

private theorem strict_side_check :
    ∀ i j : Fin 12, j ≠ i → j ≠ next i →
      0 < cross (edge vertices i) (vertices j - vertices i) := by decide

private theorem checked_area : twiceArea vertices = 155 := by decide

private def side (i : Fin 12) (p : RealPoint) : ℝ :=
  cross (realPoint (edge vertices i)) (p - realPoint (vertices i))

private theorem side_interpolate (i : Fin 12) (p q : RealPoint) (t : ℝ) :
    side i ((1 - t) • p + t • q) = (1 - t) * side i p + t * side i q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  change side i ((1 - t) * px + t * qx, (1 - t) * py + t * qy) =
    (1 - t) * side i (px, py) + t * side i (qx, qy)
  simp only [side, cross, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem side_at_start (i : Fin 12) : side i (realPoint (vertices i)) = 0 := by
  simp [side, cross]

private theorem side_at_end (i : Fin 12) : side i (realPoint (vertices (next i))) = 0 := by
  unfold side
  rw [show realPoint (vertices (next i)) - realPoint (vertices i) =
    realPoint (edge vertices i) by ext <;> simp [realPoint, edge]]
  simp [cross, mul_comm]

private theorem side_at_other (i j : Fin 12) (hji : j ≠ i) (hje : j ≠ next i) :
    0 < side i (realPoint (vertices j)) := by
  have h : side i (realPoint (vertices j)) =
      ((cross (edge vertices i) (vertices j - vertices i) : ℤ) : ℝ) := by
    unfold side cross realPoint
    simp
  rw [h]
  exact_mod_cast strict_side_check i j hji hje

private theorem nonnegative_side (i j : Fin 12) :
    0 ≤ side i (realPoint (vertices j)) := by
  by_cases hji : j = i
  · simp [hji, side_at_start]
  by_cases hje : j = next i
  · simp [hje, side_at_end]
  exact (side_at_other i j hji hje).le

private theorem side_on_edge (i : Fin 12) {p : RealPoint}
    (hp : p ∈ segmentInterior (realPoint (vertices i)) (realPoint (vertices (next i)))) :
    side i p = 0 := by
  rcases hp with ⟨t, ht, ht1, rfl⟩
  simp [side_interpolate, side_at_start, side_at_end]

private theorem realPoint_injective : Function.Injective realPoint := by
  intro p q h
  have h₁ : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h₂ : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem left_endpoint_not_interior {p q : RealPoint} (hne : p ≠ q) :
    p ∉ segmentInterior p q := by
  rintro ⟨t, ht, ht1, h⟩
  have he : t • (p - q) = 0 := calc
    _ = p - ((1 - t) • p + t • q) := by rw [sub_smul, one_smul, smul_sub]; abel
    _ = 0 := by rw [← h, sub_self]
  exact hne (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left ht.ne'))

private theorem segmentInterior_comm (p q : RealPoint) :
    segmentInterior p q = segmentInterior q p := by
  ext x
  constructor <;> rintro ⟨t, ht, ht1, hx⟩ <;>
    refine ⟨1 - t, sub_pos.mpr ht1, by linarith, ?_⟩ <;>
    rwa [show 1 - (1 - t) = t by ring, add_comm]

private theorem no_vertex_on_edge_interior (i j : Fin 12) :
    realPoint (vertices j) ∉ segmentInterior (realPoint (vertices i)) (realPoint (vertices (next i))) := by
  intro h
  have hs := side_on_edge i h
  by_cases hj : j = i ∨ j = next i
  · have hne : realPoint (vertices (next i)) ≠ realPoint (vertices i) :=
      fun he => next_ne i (distinct_vertices (realPoint_injective he))
    rcases hj with rfl | rfl
    · exact left_endpoint_not_interior hne.symm h
    · rw [segmentInterior_comm] at h
      exact left_endpoint_not_interior hne h
  · exact (side_at_other i j (fun hji => hj (Or.inl hji)) (fun hje => hj (Or.inr hje))).ne' hs

private theorem separated_edges (i j : Fin 12) (hij : i ≠ j) :
    Disjoint (segmentInterior (realPoint (vertices i)) (realPoint (vertices (next i))))
      (segmentInterior (realPoint (vertices j)) (realPoint (vertices (next j)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hz := side_on_edge i hp
  obtain ⟨t, ht, ht1, rfl⟩ := hq
  rw [side_interpolate] at hz
  have hcases : (j ≠ i ∧ j ≠ next i) ∨ (next j ≠ i ∧ next j ≠ next i) := by
    exact (by decide : ∀ i j : Fin 12, i ≠ j →
      (j ≠ i ∧ j ≠ next i) ∨ (next j ≠ i ∧ next j ≠ next i)) i j hij
  have hnonnegA := nonnegative_side i j
  have hnonnegB := nonnegative_side i (next j)
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hpos := mul_pos (sub_pos.mpr ht1) (side_at_other i j ha hb)
    have hnonneg := mul_nonneg ht.le hnonnegB
    linarith
  · have hpos := mul_pos ht (side_at_other i (next j) ha hb)
    have hnonneg := mul_nonneg (sub_pos.mpr ht1).le hnonnegA
    linarith

private theorem witness : Admissible 10 vertices ∧ 153 < twiceArea vertices := by
  exact ⟨⟨by decide, distinct_vertices, squared_lengths, no_two_edges_parallel,
    no_vertex_on_edge_interior, separated_edges⟩, by rw [checked_area]; decide⟩

end OMA.A256060Proof

open OMA.S_oeis_a256060 OMA.A256060Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256060.main) := by
  rcases witness with ⟨hw, ha⟩
  intro h
  apply (not_le_of_gt ha)
  apply (h (10 : Fin 17)).2
  apply mem_insert_of_mem
  refine ⟨12, vertices, ?_, rfl⟩
  rcases hw with ⟨hm, hinj, hlen, hpara, hclip, hsimple⟩
  exact ⟨hm, hinj, fun i => (hlen i).trans (by decide), hpara, hclip, hsimple⟩
