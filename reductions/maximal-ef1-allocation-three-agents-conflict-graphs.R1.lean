import OMAStatements.S_maximal_ef1_allocation_three_agents_conflict_graphs

-- Reduction maximal-ef1-allocation-three-agents-conflict-graphs.R1
-- Credit: @0m0l
-- Separate a graph-independent rank representation from a finite problem at each order.

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1

open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

-- Refine the strict comparisons of one observer. Ties may be broken.
def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin m → ℝ), (∀ g, 0 ≤ v g) →
    ∃ w : Fin m → ℕ,
      (∀ g, 1 ≤ w g ∧ w g ≤ Nat.factorial m) ∧
      Function.Injective (fun S : Finset (Fin m) => ∑ g ∈ S, w g) ∧
      ∀ S T : Finset (Fin m), (∑ g ∈ S, v g) < (∑ g ∈ T, v g) →
        (∑ g ∈ S, w g) < (∑ g ∈ T, w g)

-- Only finitely many profiles remain for each m. Comparisons are in the naturals.
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 1 ≤ w i g ∧ w i g ≤ Nat.factorial m) →
    (∀ i, Function.Injective (fun S : Finset (Fin m) => ∑ g ∈ S, w i g)) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, (∑ h ∈ (A j).erase g, w i h) ≤ (∑ h ∈ A i, w i h)

theorem main : H1 → H2 → type_of% @OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs.main := by
  intro hRep hAlloc m hm G v hv
  have hRows := fun i : Fin 3 => hRep m hm (v i) (hv i)
  let w : Fin 3 → Fin m → ℕ := fun i => Classical.choose (hRows i)
  have hwBound : ∀ i g, 1 ≤ w i g ∧ w i g ≤ Nat.factorial m :=
    fun i => (Classical.choose_spec (hRows i)).1
  have hwInj : ∀ i, Function.Injective (fun S : Finset (Fin m) => ∑ g ∈ S, w i g) :=
    fun i => (Classical.choose_spec (hRows i)).2.1
  obtain ⟨A, hA, hM, hE⟩ := hAlloc m hm G w hwBound hwInj
  refine ⟨A, hA, hM, ?_⟩
  intro i j
  rcases hE i j with hEmpty | ⟨g, hg, hle⟩
  · exact Or.inl hEmpty
  · refine Or.inr ⟨g, hg, ?_⟩
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge hle)
      ((Classical.choose_spec (hRows i)).2.2 (A i) ((A j).erase g) hlt)

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1
