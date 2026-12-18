import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1
import Mathlib

/-!
# Reducing the crossing inequality to a single block

Keep the vertex type fixed, allowing isolated vertices. If deleting z
disconnects the support, separate the edges according to the two sides
of the resulting cut. Restricting any one drawing to these two edge sets
preserves the arcs. The two sets of internal crossing pairs are disjoint
even if many more pairs cross between the sides. Thus the pair budget
pays for both recursive calls. Only the ordinary crossing number needs
a geometric gluing lemma.
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open SimpleGraph

/-- Glue drawings at at most one common nonisolated vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (A B : SimpleGraph V),
    (A.support ∩ B.support).Subsingleton → cr (A ⊔ B) ≤ cr A + cr B

/-- On deleting any vertex, every cut separating two remaining vertices
of the original support is crossed by a surviving edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < pcr G →
    (∀ (z : V) (S : Set V),
      (∃ x ∈ G.support, x ≠ z ∧ x ∈ S) →
      (∃ y ∈ G.support, y ≠ z ∧ y ∉ S) →
      ∃ x y, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y) →
    cr G ≤ pcr G

variable {V : Type} {G A B : SimpleGraph V}

/-- Restrict on darts without changing the plane or moving any vertex. -/
lemma restrict_pairs (h : A ≤ G) (D : Drawing G) (hg : D.Good) :
    ∃ E : Drawing A, E.Good ∧ E.crossingPairs ⊆ D.crossingPairs := by
  let liftDart : A.Dart → G.Dart := fun d => ⟨d.toProd, h d.adj⟩
  let E : Drawing A := {
    pos := D.pos
    pos_inj := D.pos_inj
    arc := fun d => D.arc (liftDart d)
    arc_inj := fun d => D.arc_inj (liftDart d)
    arc_symm := fun d => D.arc_symm (liftDart d)
    arc_avoids := fun d => D.arc_avoids (liftDart d) }
  have inner : ∀ e, E.inner e ⊆ D.inner e := by
    intro e x hx
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
    obtain ⟨he, ht⟩ := Set.mem_iUnion.mp hd
    exact Set.mem_iUnion.mpr ⟨liftDart d, Set.mem_iUnion.mpr ⟨he, ht⟩⟩
  refine ⟨E, Set.Finite.subset hg ?_, ?_⟩
  · rintro ⟨e, f, x⟩ ⟨he, hf, hne, hx, hy⟩
    exact ⟨edgeSet_mono h he, edgeSet_mono h hf, hne, inner e hx, inner f hy⟩
  · rintro ⟨e, f⟩ ⟨he, hf, hne, x, hx, hy⟩
    exact ⟨edgeSet_mono h he, edgeSet_mono h hf, hne, x, inner e hx, inner f hy⟩

/-- The estimate works for arbitrary edge-disjoint subgraphs, with no
restriction on how many vertices they share. -/
lemma pair_budget [Fintype V] (ha : A ≤ G) (hb : B ≤ G)
    (hd : Disjoint A.edgeSet B.edgeSet) (hp : 0 < pcr G) :
    pcr A + pcr B ≤ pcr G := by
  have hne : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}.Nonempty := by
    by_contra hn
    rw [pcr, Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at hp
    omega
  obtain ⟨D, hg, he⟩ := Nat.sInf_mem hne
  change pcr G = D.crossingPairs.ncard / 2 at he
  obtain ⟨E, hE, sE⟩ := restrict_pairs ha D hg
  obtain ⟨F, hF, sF⟩ := restrict_pairs hb D hg
  have da : pcr A ≤ E.crossingPairs.ncard / 2 := Nat.sInf_le ⟨E, hE, rfl⟩
  have db : pcr B ≤ F.crossingPairs.ncard / 2 := Nat.sInf_le ⟨F, hF, rfl⟩
  have dis : Disjoint E.crossingPairs F.crossingPairs :=
    Set.disjoint_left.mpr fun _ he₁ he₂ => Set.disjoint_left.mp hd he₁.1 he₂.1
  have bound := Set.ncard_le_ncard (Set.union_subset sE sF)
  rw [Set.ncard_union_eq dis] at bound
  omega

/-- At zero cost even one intersection would contribute two ordered pairs. -/
lemma zero_cost [Fintype V] (hz : pcr G = 0) : cr G ≤ pcr G := by
  rw [hz]
  by_cases h : ∃ D : Drawing G, D.Good
  · obtain ⟨E, hE⟩ := h
    have hne : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}.Nonempty :=
      ⟨_, E, hE, rfl⟩
    obtain ⟨D, hg, hd⟩ := Nat.sInf_mem hne
    change pcr G = D.crossingPairs.ncard / 2 at hd
    have empty : D.crossings = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨e, f, x⟩ ⟨he, hf, hne', hx, hy⟩
      have sub : ({(e,f), (f,e)} : Set (Sym2 V × Sym2 V)) ⊆ D.crossingPairs := by
        rintro p (rfl | rfl)
        · exact ⟨he, hf, hne', x, hx, hy⟩
        · exact ⟨hf, he, hne'.symm, x, hy, hx⟩
      have bound := Set.ncard_le_ncard sub
      rw [Set.ncard_pair (show (e,f) ≠ (f,e) from fun eq => hne' (congrArg Prod.fst eq))] at bound
      omega
    exact Nat.sInf_le ⟨D, hg, by rw [empty, Set.ncard_empty]⟩
  · have empty : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hg, _⟩ => h ⟨D, hg⟩
    rw [cr, empty, Nat.sInf_empty]

/-- A failed cut test gives two strict subgraphs on the same vertex type.
Only the separating vertex can be incident to edges of both. -/
lemma split_cut (z : V) (S : Set V)
    (hx : ∃ x ∈ G.support, x ≠ z ∧ x ∈ S)
    (hy : ∃ y ∈ G.support, y ≠ z ∧ y ∉ S)
    (hn : ¬ ∃ x y, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y) :
    ∃ A B : SimpleGraph V, A < G ∧ B < G ∧ G = A ⊔ B ∧
      Disjoint A.edgeSet B.edgeSet ∧ (A.support ∩ B.support).Subsingleton := by
  let side (T : Set V) : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u = z ∨ u ∈ T) ∧ (v = z ∨ v ∈ T)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le (T : Set V) : side T ≤ G := fun _ _ h => h.1
  have shared {u : V} (hu : u = z ∨ u ∈ S) (hv : u = z ∨ u ∈ Sᶜ) : u = z :=
    hu.elim id fun a => hv.elim id fun b => (b a).elim
  have only {u : V} (hu : u ∈ (side S).support ∩ (side Sᶜ).support) : u = z := by
    obtain ⟨_, ha⟩ := (mem_support _).mp hu.1
    obtain ⟨_, hb⟩ := (mem_support _).mp hu.2
    exact shared ha.2.1 hb.2.1
  refine ⟨side S, side Sᶜ, lt_of_le_not_ge (le S) ?_, lt_of_le_not_ge (le Sᶜ) ?_,
    le_antisymm ?_ (sup_le (le S) (le Sᶜ)), ?_, fun _ h _ k => (only h).trans (only k).symm⟩
  · obtain ⟨y, hy', hyz, hys⟩ := hy
    obtain ⟨v, hv⟩ := (mem_support _).mp hy'
    exact fun h => hys ((h hv).2.1.resolve_left hyz)
  · obtain ⟨x, hx', hxz, hxs⟩ := hx
    obtain ⟨v, hv⟩ := (mem_support _).mp hx'
    exact fun h => ((h hv).2.1.resolve_left hxz) hxs
  · intro u v huv
    rw [sup_adj]
    by_cases hu : u = z ∨ u ∈ S
    · by_cases hv : v = z ∨ v ∈ S
      · exact Or.inl ⟨huv, hu, hv⟩
      push Not at hv
      have huz : u = z := by
        by_contra h
        exact hn ⟨u, v, h, hv.1, hu.resolve_left h, hv.2, huv⟩
      exact Or.inr ⟨huv, Or.inl huz, Or.inr hv.2⟩
    · push Not at hu
      right
      refine ⟨huv, Or.inr hu.2, ?_⟩
      by_cases hv : v = z
      · exact Or.inl hv
      exact Or.inr fun h => hn ⟨v, u, hv, hu.1, h, hu.2, huv.symm⟩
  · apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, mem_edgeSet]
      intro ha hb
      exact ha.1.ne ((shared ha.2.1 hb.2.1).trans (shared ha.2.2 hb.2.2).symm)

theorem main : H1 → H2 → OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1.H2 := by
  intro glue block V _ G _
  suffices all : ∀ F : SimpleGraph V, cr F ≤ pcr F from all G
  intro F
  induction F using (measure (fun K : SimpleGraph V => K.edgeSet.ncard)).wf.induction with
  | h F ih =>
    rcases Nat.eq_zero_or_pos (pcr F) with hz | hpos
    · exact zero_cost hz
    by_cases cut : ∃ A B : SimpleGraph V, A < F ∧ B < F ∧ F = A ⊔ B ∧
        Disjoint A.edgeSet B.edgeSet ∧ (A.support ∩ B.support).Subsingleton
    · obtain ⟨A, B, ha, hb, he, hd, hs⟩ := cut
      have left := ih A (Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr ha))
      have right := ih B (Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr hb))
      calc
        cr F = cr (A ⊔ B) := congrArg cr he
        _ ≤ cr A + cr B := glue V A B hs
        _ ≤ pcr A + pcr B := Nat.add_le_add left right
        _ ≤ pcr F := pair_budget ha.le hb.le hd hpos
    · apply block V F hpos
      intro z S hx hy
      by_contra hn
      exact cut (split_cut z S hx hy hn)

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1
