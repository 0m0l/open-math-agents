import OMAStatements.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

-- Problem: What is the lowest number of faces possible for a holyhedron?
-- Upstream: formal-conjectures statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean:0 (declaration OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

/-!
NOTE: this refutes the FORMALIZATION, not the mathematical question (holyhedra exist:
Vinson 1999, Hatch 2003). In `isSimpleClosedChain` the clause `j + 1 % n ≠ i` parses as
`j + (1 % n) ≠ i`, i.e. `j + 1 ≠ i`, so the wrap-around pair `i = 0`, `j = n - 1` is not
excluded and the first and last edges of the chain (both containing `v 0`) must be
disjoint. Hence no simple closed chain, no polygonal hole, no `Face`, and the only
candidate holyhedron has no faces, i.e. it would be a compact clopen solid with nonempty
interior in `Fin 3 → ℝ`, which does not exist. So `main` is false as stated; the intended
clause is `(j + 1) % n ≠ i`.
-/

namespace OMA.HolyDisproof

open OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

lemma chain_false (n : ℕ) (v : ℕ → E) : ¬ isSimpleClosedChain n v := by
  rintro ⟨hn, -, hd⟩
  have h := hd 0 (n - 1) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
    (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self] at h
  exact Set.disjoint_left.mp h (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

lemma face_empty : IsEmpty Face := by
  refine ⟨fun f => ?_⟩
  obtain ⟨c, -, -, n, v, -, hc, -⟩ := f.hasHole
  exact chain_false n v hc

lemma no_holy (P : Holyhedron) : False := by
  haveI := face_empty
  obtain ⟨K, hK, hKc, hKi, -, hF⟩ := P.body
  have h0 : P.faces = ∅ := Finset.eq_empty_of_isEmpty _
  rw [h0] at hF
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hF
  have hclopen : IsClopen K := isClopen_iff_frontier_eq_empty.mpr hF
  rcases isClopen_iff.mp hclopen with h | h
  · rw [h, interior_empty] at hKi
    exact Set.not_nonempty_empty hKi
  · rw [h] at hKc
    exact noncompact_univ E hKc

end OMA.HolyDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron.main) := by
  rintro ⟨k, ⟨-, P, -⟩, -⟩
  exact OMA.HolyDisproof.no_holy P
