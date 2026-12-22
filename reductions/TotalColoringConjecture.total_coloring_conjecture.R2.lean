import FormalConjectures.Wikipedia.TotalColoringConjecture

/-!
Regular completion at a fixed degree preserves the total colouring problem.
At each round take two copies of the graph and join the copies of every vertex
whose degree is below the bound. A colouring of the doubled graph restricts
to a colouring of either copy. After at most the degree bound many rounds,
every vertex has the prescribed degree.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2

open SimpleGraph

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), Even d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), Odd d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

lemma totalColorable_of_injective_hom {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ} (h : H.TotalColorable k) :
    G.TotalColorable k := by
  obtain ⟨c, hc⟩ := h
  have hedge := SimpleGraph.Hom.mapEdgeSet.injective f hf
  have hmem {v : V} {e : G.edgeSet} (hve : v ∈ (e : Sym2 V)) :
      f v ∈ (f.mapEdgeSet e : Sym2 W) :=
    Sym2.mem_map.mpr ⟨v, hve, rfl⟩
  refine ⟨c ∘ Sum.map f f.mapEdgeSet, ?_, ?_, ?_⟩
  · exact fun u v huv => hc.1 _ _ (f.map_adj huv)
  · rintro e e' hne ⟨v, hv, hv'⟩
    exact hc.2.1 _ _ (hedge.ne hne) ⟨f v, hmem hv, hmem hv'⟩
  · exact fun v e hve => hc.2.2 _ _ (hmem hve)

private lemma color_from_regular (D : ℕ)
    (hreg : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree D → G.TotalColorable (D + 2)) :
    ∀ (t : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, D - t ≤ G.degree v ∧ G.degree v ≤ D) → G.TotalColorable (D + 2) := by
  intro t
  induction t with
  | zero =>
    intro V _ _ G _ hdeg
    apply hreg G
    intro v
    have hv := hdeg v
    omega
  | succ t ih =>
    intro V _ _ G _ hdeg
    let H : SimpleGraph (V × Bool) :=
      { Adj := fun u v => (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨
          (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ G.degree u.1 < D)
        symm := ⟨by
          intro u v h
          rcases h with ⟨hbit, hadj⟩ | ⟨hvert, hbit, hd⟩
          · exact Or.inl ⟨hbit.symm, hadj.symm⟩
          · exact Or.inr ⟨hvert.symm, Ne.symm hbit, hvert ▸ hd⟩⟩
        loopless := ⟨fun _ h => h.elim (fun ha => G.loopless.irrefl _ ha.2)
          (fun ha => ha.2.1 rfl)⟩ }
    let _ : DecidableRel H.Adj := Classical.decRel _
    have hdegree (v : V) (b : Bool) : H.degree (v, b) =
        G.degree v + (if G.degree v < D then 1 else 0) := by
      let lift : V ↪ V × Bool := ⟨fun w => (w, b), fun _ _ h => congrArg Prod.fst h⟩
      let old := (G.neighborFinset v).map lift
      have hmem (w : V) (c : Bool) : (w, c) ∈ old ↔ b = c ∧ G.Adj v w := by
        change (w, c) ∈ (G.neighborFinset v).map lift ↔ _
        rw [Finset.mem_map]
        constructor
        · rintro ⟨u, hu, he⟩
          change (u, b) = (w, c) at he
          obtain ⟨huw, hbc⟩ := Prod.mk.inj he
          exact ⟨hbc, huw ▸ (G.mem_neighborFinset v u).mp hu⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨w, (G.mem_neighborFinset v w).mpr hw, rfl⟩
      by_cases hv : G.degree v < D
      · have hset : H.neighborFinset (v, b) = insert (v, !b) old := by
          ext x
          obtain ⟨w, c⟩ := x
          rw [H.mem_neighborFinset, Finset.mem_insert, hmem]
          change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < D)) ↔
            (w, c) = (v, !b) ∨ (b = c ∧ G.Adj v w)
          cases b <;> cases c <;> simp [hv, eq_comm]
        have hnot : (v, !b) ∉ old := by
          rw [hmem]
          cases b <;> simp
        rw [if_pos hv, ← H.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot]
        simp [old]
      · have hset : H.neighborFinset (v, b) = old := by
          ext x
          obtain ⟨w, c⟩ := x
          rw [H.mem_neighborFinset, hmem]
          change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < D)) ↔ _
          simp [hv]
        rw [if_neg hv, ← H.card_neighborFinset_eq_degree, hset]
        simp [old]
    have hc := ih H (fun x => by
      obtain ⟨v, b⟩ := x
      rw [hdegree]
      have hv := hdeg v
      split <;> omega)
    let f : G →g H := ⟨fun v => (v, false), fun h => Or.inl ⟨rfl, h⟩⟩
    exact totalColorable_of_injective_hom f (fun _ _ h => congrArg Prod.fst h) hc

theorem main : H1 → H2 → type_of% @TotalColoringConjecture.total_coloring_conjecture := by
  intro h1 h2 V _ _ G _
  apply Nat.sInf_le (s := {k : ℕ | G.TotalColorable k})
  let D := G.maxDegree
  have hc : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree D → H.TotalColorable (D + 2) := by
    intro W _ _ H _ hreg
    exact (Nat.even_or_odd D).elim (fun he => h1 H D he hreg) (fun ho => h2 H D ho hreg)
  exact color_from_regular D hc D G (fun v => ⟨by simp, G.degree_le_maxDegree v⟩)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2
