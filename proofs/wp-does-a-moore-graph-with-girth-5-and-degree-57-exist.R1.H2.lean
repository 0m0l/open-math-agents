import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R1.H2 := by
  classical
  intro A _hSymm h01 hRow hConn v hEig i j
  let hne : (Finset.univ : Finset (Fin 3250)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let M : ℝ := Finset.univ.sup' hne v
  let S : Finset (Fin 3250) := Finset.univ.filter (fun k => v k = M)
  have hle : ∀ k : Fin 3250, v k ≤ M := fun k => Finset.le_sup' v (Finset.mem_univ k)
  have hS_ne : S.Nonempty := by
    rcases Finset.exists_mem_eq_sup' hne v with ⟨k, _, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by linarith⟩⟩
  have hS_univ : S = Finset.univ := by
    by_contra hS_ne_univ
    rcases hConn S hS_ne hS_ne_univ with ⟨u, huS, w, hwS, hAuw⟩
    have hvu : v u = M := (Finset.mem_filter.mp huS).2
    have hvw_ne : v w ≠ M := fun h => hwS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    have hvw_lt : v w < M := lt_of_le_of_ne (hle w) hvw_ne
    have hA_nonneg : ∀ k : Fin 3250, 0 ≤ A u k := by
      intro k
      rcases h01 u k with h | h <;> linarith
    have hterm_le : ∀ k ∈ (Finset.univ : Finset (Fin 3250)), A u k * v k ≤ A u k * M :=
      fun k _ => mul_le_mul_of_nonneg_left (hle k) (hA_nonneg k)
    have hterm_lt : A u w * v w < A u w * M := by
      rw [hAuw]
      linarith
    have hsum_lt : ∑ k : Fin 3250, A u k * v k < ∑ k : Fin 3250, A u k * M :=
      Finset.sum_lt_sum hterm_le ⟨w, Finset.mem_univ w, hterm_lt⟩
    have hsum_rhs : ∑ k : Fin 3250, A u k * M = 57 * M := by
      rw [← Finset.sum_mul, hRow u]
    rw [hEig u, hvu, hsum_rhs] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hall : ∀ k : Fin 3250, v k = M := by
    intro k
    have hk : k ∈ S := by rw [hS_univ]; exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hk).2
  rw [hall i, hall j]
