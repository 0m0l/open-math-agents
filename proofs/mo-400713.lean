import OMAStatements.S_mo_400713
import Mathlib


open OMA.S_mo_400713 in
theorem OMA.trace_pos {α : Type*} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  have hA : ∀ i j, 0 < adjacency p t i j ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
    intro i j
    unfold adjacency
    split_ifs with h <;> simp [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.sum_pos_iff,
    Finset.mem_univ, true_and, CanonicallyOrderedAdd.mul_pos, hA, candidate, le_min_iff]
  constructor
  · rintro ⟨i, k, j, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩⟩
    exact ⟨i, j, k, h1, h3, h5, h2, h4, h6⟩
  · rintro ⟨i, j, k, h1, h3, h5, h2, h4, h6⟩
    exact ⟨i, k, j, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩⟩

open OMA.S_mo_400713 in
theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  refine ⟨fun t => OMA.trace_pos p t, fun hn => ?_⟩
  classical
  let S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1)
  have hS : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [S, Fin.ext_iff]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S (fun x => candidate p x.1 x.2.1 x.2.2) hS
  obtain ⟨i0, j0, k0⟩ := x
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have key : ∃ a b, a ≠ b ∧ dist (p a) (p b) = candidate p i0 j0 k0 := by
    unfold candidate
    rcases min_choice (dist (p i0) (p j0)) (min (dist (p j0) (p k0)) (dist (p k0) (p i0))) with h | h
    · exact ⟨i0, j0, h1, h.symm⟩
    · rw [h]
      rcases min_choice (dist (p j0) (p k0)) (dist (p k0) (p i0)) with h' | h'
      · exact ⟨j0, k0, h2, h'.symm⟩
      · exact ⟨k0, i0, h3, h'.symm⟩
  obtain ⟨a, b, hab, hd⟩ := key
  refine ⟨a, b, hab, fun t => ?_⟩
  show 0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔ _
  rw [OMA.trace_pos, hd]
  constructor
  · rintro ⟨i, j, k, hij, hjk, hki, ht⟩
    have := hmax (i, j, k) (by simp [S, hij, hjk, hki])
    exact ht.trans this
  · intro ht
    exact ⟨i0, j0, k0, h1, h2, h3, ht⟩
