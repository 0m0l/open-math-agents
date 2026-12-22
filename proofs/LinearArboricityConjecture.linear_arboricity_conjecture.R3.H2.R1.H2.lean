import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

/-! Each component of a decomposed graph may independently permute the colors of all
its edges. This aligns the unused degree capacity at the two ends of a deleted bridge. -/

namespace LinearArboricityBridge

open LinearArboricityConjecture SimpleGraph
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

variable {V : Type} {k : ℕ} {F : SimpleGraph V}

/-- At a vertex in component `C`, the new color `i` uses precisely the old edges
of color `π C i`. The component is constant along every edge. -/
def recolor (D : Fin k → SimpleGraph V) (sub : ∀ i, D i ≤ F)
    (π : F.ConnectedComponent → Equiv.Perm (Fin k)) (i : Fin k) : SimpleGraph V where
  Adj x y := (D (π (F.connectedComponentMk x) i)).Adj x y
  symm := ⟨fun x y h => by
    have same := ConnectedComponent.connectedComponentMk_eq_of_adj (sub _ h)
    rw [← same]
    exact h.symm⟩
  loopless := ⟨fun _ h => (D _).irrefl h⟩

theorem permute_components (D : Fin k → SimpleGraph V) (good : ∀ i, IsLinearForest (D i) ∧ D i ≤ F)
    (cover : ∀ a b, F.Adj a b ↔ ∃! i, (D i).Adj a b)
    (π : F.ConnectedComponent → Equiv.Perm (Fin k)) :
    let D' := recolor D (fun i => (good i).2) π
    (∀ i, IsLinearForest (D' i) ∧ D' i ≤ F) ∧ (∀ a b, F.Adj a b ↔ ∃! i, (D' i).Adj a b) := by
  classical
  let D' := recolor D (fun i => (good i).2) π
  have sub (i : Fin k) : D' i ≤ F := fun _ _ h => (good _).2 h
  constructor
  · intro i
    refine ⟨⟨?_, fun x => (good _).1.2 x⟩, sub i⟩
    intro x walk cycle
    let shade := π (F.connectedComponentMk x) i
    have edges : ∀ e, e ∈ walk.edges → e ∈ (D shade).edgeSet := by
      apply Sym2.ind
      intro a b along
      have old : (D (π (F.connectedComponentMk a) i)).Adj a b := walk.edges_subset_edgeSet along
      have first := walk.fst_mem_support_of_mem_edges along
      have same := ConnectedComponent.sound ((walk.takeUntil a first).reachable.mono (sub i))
      change (D (π (F.connectedComponentMk x) i)).Adj a b
      rwa [same]
    exact (good shade).1.1 (walk.transfer (D shade) edges) (cycle.transfer edges)
  · intro a b
    let p := π (F.connectedComponentMk a)
    constructor
    · intro h
      obtain ⟨j, hj, only⟩ := (cover a b).mp h
      refine ⟨p.symm j, ?_, ?_⟩
      · change (D (p (p.symm j))).Adj a b
        simpa using hj
      · intro i hi
        exact p.injective (by simpa using only (p i) hi)
    · rintro ⟨i, hi, _⟩
      exact sub i hi

theorem extend_bridge : H2 := by
  intro V _ G k u v adj bridge du dv dec
  classical
  let F := G.deleteEdges {s(u, v)}
  obtain ⟨D, good, cover⟩ := dec
  have spare (x : V) (capacity : (F.neighborSet x).ncard < 2 * k) :
      ∃ i, ((D i).neighborSet x).ncard ≤ 1 :=
    scarce _ ((sum_at D (fun i => (good i).2) cover x).trans_lt capacity)
  obtain ⟨uCount, vCount⟩ := deleted_endpoints adj
  obtain ⟨i, hi⟩ := spare u (by dsimp [F]; omega)
  obtain ⟨j, hj⟩ := spare v (by dsimp [F]; omega)
  have distinct : F.connectedComponentMk u ≠ F.connectedComponentMk v :=
    fun eq => isBridge_iff.mp bridge (ConnectedComponent.exact eq)
  let π (c : F.ConnectedComponent) : Equiv.Perm (Fin k) :=
    if c = F.connectedComponentMk v then Equiv.swap i j else Equiv.refl _
  let D' := recolor D (fun t => (good t).2) π
  obtain ⟨good', cover'⟩ := permute_components D good cover π
  rw [← restore adj]
  apply insert_color D' good' cover' i adj.ne (by simp)
  · exact fun path => isBridge_iff.mp bridge (path.mono (good' i).2)
  · change ((D (π (F.connectedComponentMk u) i)).neighborSet u).ncard ≤ 1
    simpa [π, distinct] using hi
  · change ((D (π (F.connectedComponentMk v) i)).neighborSet v).ncard ≤ 1
    simpa [π] using hj

end LinearArboricityBridge

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1.H2 :=
  LinearArboricityBridge.extend_bridge
