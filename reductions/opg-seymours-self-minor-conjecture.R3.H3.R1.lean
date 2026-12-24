import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

/-!
# A cut vertex with infinitely many bounded-treewidth components

Mark the neighbors of the cut vertex in each induced piece. Georgakopoulos,
*On better-quasi-ordering under graph minors*, arXiv:2510.19285, Lemma 6.1,
establishes the marked-minor WQO for countable graphs of bounded treewidth.
An increasing subsequence can be shifted while fixing the cut vertex. A whole
piece is omitted. No bound on the numbers of vertices in the pieces is needed.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1

open OMA.S_opg_seymours_self_minor_conjecture

private theorem connected_image_subtype {V : Type*} {G : SimpleGraph V} {s : Set V}
    {t : Set s} (ht : ((G.induce s).induce t).Connected) :
    (G.induce (Subtype.val '' t)).Connected := by
  let f : (G.induce s).induce t →g G.induce (Subtype.val '' t) :=
    { toFun := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
      map_rel' := fun h => h }
  apply SimpleGraph.Connected.map f _ ht
  rintro ⟨x, y, hy, hxy⟩
  subst x
  exact ⟨⟨y, hy⟩, rfl⟩

theorem chain_model_of_injective {V : Type*} (G : SimpleGraph V) (z : V)
    (C : ℕ → Set V) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hmiss : ∃ i ∉ Set.range f, (C i).Nonempty)
    (hz : ∀ i, z ∉ C i)
    (hboundary : ∀ i ⦃v w⦄, v ∈ C i → G.Adj v w → w ∈ C i ∨ w = z)
    (hmodel : ∀ i, ∃ B : C i → Set (C (f i)), (∀ v, ((G.induce (C (f i))).induce (B v)).Connected) ∧
      (Pairwise fun u v => Disjoint (B u) (B v)) ∧
      (∀ u v, (G.induce (C i)).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, (G.induce (C (f i))).Adj x y) ∧
      ∀ v, G.Adj z v.val → ∃ w ∈ B v, G.Adj z w.val) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      (∀ v, (∀ i, v ∉ C i) → B v = {v}) ∧
      ∀ i ∉ Set.range f, ∀ x ∈ C i, ∀ v, x ∉ B v := by
  classical
  choose F hF using hmodel
  let B (v : V) : Set V :=
    if h : ∃ i, v ∈ C i then Subtype.val '' F (Classical.choose h) ⟨v, h.choose_spec⟩
    else {v}
  have unique {i j : ℕ} {v : V} (hi : v ∈ C i) (hj : v ∈ C j) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hC hij) hi hj
  have branchAt {i : ℕ} {v : V} (hv : v ∈ C i) :
      B v = Subtype.val '' F i ⟨v, hv⟩ := by
    have h : ∃ j, v ∈ C j := ⟨i, hv⟩
    have heq := unique h.choose_spec hv
    unfold B
    rw [dif_pos h]
    cases heq
    rfl
  have branchOutside (v : V) (hv : ∀ i, v ∉ C i) : B v = {v} := by
    have h : ¬ ∃ i, v ∈ C i := fun ⟨i, hi⟩ => hv i hi
    exact dif_neg h
  have branch_cases {v x : V} (hx : x ∈ B v) :
      (∃ i, v ∈ C i ∧ x ∈ C (f i)) ∨ ((∀ i, v ∉ C i) ∧ x = v) := by
    by_cases hv : ∃ i, v ∈ C i
    · obtain ⟨i, hi⟩ := hv
      rw [branchAt hi] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact Or.inl ⟨i, hi, y.property⟩
    · have ho : ∀ i, v ∉ C i := fun i hi => hv ⟨i, hi⟩
      exact Or.inr ⟨ho, Set.mem_singleton_iff.mp (branchOutside v ho ▸ hx)⟩
  have edge_from_chain {i : ℕ} {v w : V} (hv : v ∈ C i) (hvw : G.Adj v w) :
      ∃ x ∈ B v, ∃ y ∈ B w, G.Adj x y := by
    rcases hboundary i hv hvw with hw | hw
    · obtain ⟨x, hx, y, hy, hxy⟩ := (hF i).2.2.1 ⟨v, hv⟩ ⟨w, hw⟩ hvw
      exact ⟨x.val, branchAt hv ▸ ⟨x, hx, rfl⟩,
        y.val, branchAt hw ▸ ⟨y, hy, rfl⟩, hxy⟩
    · subst w
      obtain ⟨x, hx, hzx⟩ := (hF i).2.2.2 ⟨v, hv⟩ hvw.symm
      refine ⟨x.val, branchAt hv ▸ ⟨x, hx, rfl⟩, z, ?_, SimpleGraph.Adj.symm hzx⟩
      rw [branchOutside z hz]
      exact Set.mem_singleton z
  have omitted (i : ℕ) (hi : i ∉ Set.range f) (x : V) (hx : x ∈ C i) (v : V) :
      x ∉ B v := by
    intro hxv
    rcases branch_cases hxv with ⟨j, _, hxj⟩ | ⟨hv, rfl⟩
    · exact hi ⟨j, unique hxj hx⟩
    · exact hv i hx
  refine ⟨B, ⟨?_, ?_, ?_⟩, Or.inl ?_, branchOutside, omitted⟩
  · intro v
    by_cases hv : ∃ i, v ∈ C i
    · obtain ⟨i, hi⟩ := hv
      rw [branchAt hi]
      exact connected_image_subtype ((hF i).1 ⟨v, hi⟩)
    · rw [branchOutside v (fun i hi => hv ⟨i, hi⟩)]
      exact SimpleGraph.Connected.of_subsingleton
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hxv hxw
    rcases branch_cases hxv with ⟨i, hvi, hxi⟩ | ⟨hv, rfl⟩
    · rcases branch_cases hxw with ⟨j, hwj, hxj⟩ | ⟨hw, rfl⟩
      · have hij : i = j := hf (unique hxi hxj)
        subst j
        rw [branchAt hvi] at hxv
        rw [branchAt hwj] at hxw
        obtain ⟨a, ha, rfl⟩ := hxv
        obtain ⟨b, hb, hab⟩ := hxw
        have hsub : (⟨v, hvi⟩ : C i) ≠ ⟨w, hwj⟩ := fun e => hvw (congrArg Subtype.val e)
        exact Set.disjoint_left.mp ((hF i).2.1 hsub) ha (Subtype.ext hab ▸ hb)
      · exact hw (f i) hxi
    · rcases branch_cases hxw with ⟨j, _, hxj⟩ | ⟨_, hvw'⟩
      · exact hv (f j) hxj
      · exact hvw hvw'
  · intro v w hvw
    by_cases hv : ∃ i, v ∈ C i
    · obtain ⟨i, hi⟩ := hv
      exact edge_from_chain hi hvw
    · by_cases hw : ∃ i, w ∈ C i
      · obtain ⟨i, hi⟩ := hw
        obtain ⟨y, hy, x, hx, hyx⟩ := edge_from_chain hi hvw.symm
        exact ⟨x, hx, y, hy, hyx.symm⟩
      · refine ⟨v, ?_, w, ?_, hvw⟩
        · rw [branchOutside v (fun i hi => hv ⟨i, hi⟩)]
          exact Set.mem_singleton v
        · rw [branchOutside w (fun i hi => hw ⟨i, hi⟩)]
          exact Set.mem_singleton w
  · obtain ⟨i, hi, x, hx⟩ := hmiss
    exact ⟨x, omitted i hi x hx⟩

/-- Marked bounded-treewidth graphs admit a forward minor chain, by the
increasing-subsequence characterization of well-quasi-ordering. -/
def H1 : Prop :=
  ∀ (k : ℕ) (X : ℕ → Type) [∀ i, Countable (X i)] (G : (i : ℕ) → SimpleGraph (X i))
    (M : (i : ℕ) → Set (X i)), (∀ i, ∃ (I : Type) (T : SimpleGraph I) (bag : I → Finset (X i)), T.IsTree ∧
        (∀ t, (bag t).card ≤ k+1) ∧
        (∀ u v, (G i).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∃ s : ℕ ↪o ℕ, ∀ i, ∃ B : X (s i) → Set (X (s (i+1))), (∀ v, ((G (s (i+1))).induce (B v)).Connected) ∧
      (Pairwise fun u v => Disjoint (B u) (B v)) ∧
      (∀ u v, (G (s i)).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, (G (s (i+1))).Adj x y) ∧
      ∀ v, v ∈ M (s i) → ∃ w ∈ B v, w ∈ M (s (i+1))

/-- The mixed graph case with no infinite family of isolated pieces of a
common bounded treewidth attached through one vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ (z : V) (k : ℕ), ¬∃ C : ℕ → Set V,
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, (C i).Nonempty ∧ z ∉ C i) ∧
      (∀ i ⦃v w⦄, v ∈ C i → G.Adj v w → w ∈ C i ∨ w = z) ∧
      ∀ i, ∃ (I : Type) (T : SimpleGraph I) (bag : I → Finset (C i)), T.IsTree ∧
        (∀ t, (bag t).card ≤ k+1) ∧
        (∀ u v, (G.induce (C i)).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H3 := by
  intro wqo rest V _ _ G conn deg ray cover clique obstruction
  by_contra hno
  apply hno
  apply rest V G conn deg ray cover clique obstruction
  rintro z k ⟨C, hd, hn, hb, hw⟩
  obtain ⟨s, hs⟩ := wqo k (fun i => C i) (fun i => G.induce (C i))
    (fun i => {v : C i | G.Adj z v.val}) hw
  obtain ⟨B, hB, hp, _⟩ := chain_model_of_injective G z (fun i => C (s i)) Nat.succ
    Nat.succ_injective (fun _ _ h => hd (fun e => h (s.injective e)))
    ⟨0, fun ⟨_,h⟩ => Nat.succ_ne_zero _ h, (hn _).1⟩
    (fun i => (hn (s i)).2) (fun i _ _ hv he => hb (s i) hv he) hs
  exact hno ⟨B,hB,hp⟩

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1
