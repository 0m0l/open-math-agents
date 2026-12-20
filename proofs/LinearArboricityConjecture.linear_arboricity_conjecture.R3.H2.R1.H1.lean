import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

/-! A light edge can be reinserted even when the rest of the graph contains cycles. -/

namespace LinearArboricityPeeling

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

private theorem positive_ends {V : Type} [Finite V] {F : SimpleGraph V} {u v : V}
    (ne : u ≠ v) (path : F.Reachable u v) :
    0 < (F.neighborSet u).ncard ∧ 0 < (F.neighborSet v).ncard :=
  ⟨(Set.ncard_pos (s := F.neighborSet u)).mpr (path.nonempty_neighborSet_left ne),
    (Set.ncard_pos (s := F.neighborSet v)).mpr (path.nonempty_neighborSet_right ne)⟩

theorem extend_light : H1 := by
  intro V _ G k u v adj light dec
  classical
  obtain ⟨D, good, cover⟩ := dec
  have sizes (x : V) := sum_at D (fun i => (good i).2) cover x
  obtain ⟨uCount, vCount⟩ := deleted_endpoints adj
  have total : ∑ i, (((D i).neighborSet u).ncard + ((D i).neighborSet v).ncard) < 2 * k := by
    rw [Finset.sum_add_distrib, sizes, sizes]
    omega
  obtain ⟨i, small⟩ := scarce _ total
  have apart : ¬ (D i).Reachable u v := by
    intro path
    obtain ⟨_, _⟩ := positive_ends adj.ne path
    omega
  rw [← restore adj]
  exact insert_color D good cover i adj.ne (by simp) apart (by omega) (by omega)

/-- On the boundary (endpoint sum exactly `2k+2` before deletion), every color
of a nonextendible decomposition either saturates one end and misses the other,
or already contains a path between its two degree-one ends. -/
theorem tight_colors {V : Type} [Fintype V] {k : ℕ} (F : SimpleGraph V) {u v : V}
    (ne : u ≠ v) (D : Fin k → SimpleGraph V)
    (good : ∀ i, IsLinearForest (D i) ∧ D i ≤ F)
    (cover : ∀ a b, F.Adj a b ↔ ∃! i, (D i).Adj a b)
    (tight : (F.neighborSet u).ncard + (F.neighborSet v).ncard = 2 * k)
    (blocked : ∀ i, ¬ IsLinearForest (D i ⊔ edge u v)) (i : Fin k) :
    let a := ((D i).neighborSet u).ncard
    let b := ((D i).neighborSet v).ncard
    (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1 ∧ (D i).Reachable u v) := by
  classical
  let a (j : Fin k) := ((D j).neighborSet u).ncard
  let b (j : Fin k) := ((D j).neighborSet v).ncard
  have obstruction (j : Fin k) : 2 ≤ a j ∨ 2 ≤ b j ∨ (D j).Reachable u v := by
    by_contra! h
    exact blocked j (linear_insert (good j).1 ne h.2.2 (show a j ≤ 1 by omega) (show b j ≤ 1 by omega))
  have positive (j : Fin k) (path : (D j).Reachable u v) : 0 < a j ∧ 0 < b j :=
    positive_ends ne path
  have lower (j : Fin k) : 2 ≤ a j + b j := by
    rcases obstruction j with h | h | h
    · omega
    · omega
    · obtain ⟨_, _⟩ := positive j h
      omega
  have total : ∑ j, (a j + b j) = 2 * k := by
    rw [Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (sum_at D (fun j => (good j).2) cover u)
      (sum_at D (fun j => (good j).2) cover v)).trans tight
  have equal : a i + b i = 2 := by
    by_contra! diff
    have strict : (∑ _ : Fin k, 2) < ∑ j, (a j + b j) :=
      Finset.sum_lt_sum (fun j _ => lower j) ⟨i, Finset.mem_univ _, by have := lower i; omega⟩
    simp [total, Nat.mul_comm] at strict
  change (a i = 2 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 2) ∨ (a i = 1 ∧ b i = 1 ∧ _)
  rcases obstruction i with h | h | path
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · obtain ⟨_, _⟩ := positive i path
    exact Or.inr (Or.inr ⟨by omega, by omega, path⟩)

/-- When every nonempty subgraph has a nonisolated vertex of degree at most `d`,
any palette with `d + Δ ≤ 2k + 1` suffices. In particular this gives the conjectured
palette for all 2-degenerate graphs, and for 3-degenerate graphs of even maximum degree. -/
theorem sparse_decomposition {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k : ℕ) (budget : d + G.maxDegree ≤ 2 * k + 1)
    (sparse : ∀ F : SimpleGraph V, F ≤ G → F ≠ ⊥ →
      ∃ u, 0 < (F.neighborSet u).ncard ∧ (F.neighborSet u).ncard ≤ d) :
    HasLinearForestDecomposition G k := by
  classical
  suffices all : ∀ F : SimpleGraph V, F ≤ G → HasLinearForestDecomposition F k from all G le_rfl
  intro F
  induction F using (measure (fun H : SimpleGraph V => H.edgeSet.ncard)).wf.induction with
  | h F ih =>
    intro sub
    by_cases empty : F = ⊥
    · exact empty ▸ empty_decomposition k
    obtain ⟨u, pos, small⟩ := sparse F sub empty
    obtain ⟨v, adj⟩ := (Set.ncard_pos (s := F.neighborSet u)).mp pos
    have max : (F.neighborSet v).ncard ≤ G.maxDegree := by
      refine (Set.ncard_le_ncard (fun _ h => sub h : F.neighborSet v ⊆ G.neighborSet v)).trans ?_
      change (G.neighborSet v).ncard ≤ G.maxDegree
      rw [Set.ncard_eq_toFinset_card']
      exact G.degree_le_maxDegree v
    have smaller := delete_lt adj
    exact extend_light F k u v adj (by omega)
      (ih _ (Set.ncard_lt_ncard (edgeSet_strict_mono smaller)) (smaller.le.trans sub))

/-- The conjectured palette works at degeneracy two, and at degeneracy three for even Δ. -/
theorem sparse_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (range : d ≤ 2 ∨ d ≤ 3 ∧ Even G.maxDegree)
    (sparse : ∀ F : SimpleGraph V, F ≤ G → F ≠ ⊥ →
      ∃ u, 0 < (F.neighborSet u).ncard ∧ (F.neighborSet u).ncard ≤ d) :
    linearArboricity G ≤ (G.maxDegree + 2) / 2 := by
  apply Nat.sInf_le (s := {k | HasLinearForestDecomposition G k})
  apply sparse_decomposition G d _ _ sparse
  rcases range with h | ⟨h, t, ht⟩ <;> omega

end LinearArboricityPeeling

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1.H1 :=
  LinearArboricityPeeling.extend_light
