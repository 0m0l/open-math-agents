import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1

-- Reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2 of step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2
-- Credit: @kumagi

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open Finset
open scoped Classical

/-- Saturate by arcs while preserving asymmetry and exclusion of triangles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    ∃ H : Digraph V, (∀ x y, G.Adj x y → H.Adj x y) ∧
      (∀ x y, H.Adj x y → ¬ H.Adj y x) ∧
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) ∧
      (∀ x y, x ≠ y → ¬ H.Adj x y → ¬ H.Adj y x → ∃ z, H.Adj y z ∧ H.Adj z x)

/-- Only cyclic saturated digraphs with every rounded cut too expensive.
An acyclic side contributes zero, even if it has many missing pairs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ¬ G.Adj y x → ∃ z, G.Adj y z ∧ G.Adj z x) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      let cost := fun S : Finset V =>
        if ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ∈ S then
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card / 4
        else 0
      orderedNonEdges G / 4 < cost A + cost Aᶜ +
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

lemma short_free {V : Type} (G : Digraph V)
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    (∀ x y, G.Adj x y → ¬ G.Adj y x) ∧
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) := by
  have loop (x : V) (hx : G.Adj x x) : False :=
    h 1 (fun _ => x) (by decide) ⟨le_rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ => hx⟩
  have ne {x y : V} (he : G.Adj x y) : x ≠ y := by
    rintro rfl
    exact loop x he
  have asym (x y : V) (a : G.Adj x y) (b : G.Adj y x) : False := by
    apply h 2 ![x,y] (by decide)
    refine ⟨by decide,?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne a hij).elim | exact (ne b hij).elim
    · intro i
      fin_cases i
      · exact a
      · exact b
  refine ⟨asym,?_⟩
  intro x y z a b c
  apply h 3 ![x,y,z] (by decide)
  refine ⟨by decide,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (ne a hij).elim | exact (ne b hij).elim | exact (ne c hij).elim
            | exact (ne a hij.symm).elim | exact (ne b hij.symm).elim | exact (ne c hij.symm).elim
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c

/-- Adding a missing arc x → y is safe unless y already reaches x in two steps. -/
lemma saturate : H1 := by
  intro V inst G ha ht
  let ok := fun H : Digraph V =>
    (∀ x y, G.Adj x y → H.Adj x y) ∧
    (∀ x y, H.Adj x y → ¬ H.Adj y x) ∧
    (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x)
  let arcs := fun H : Digraph V => univ.filter (fun p : V × V => H.Adj p.1 p.2)
  let family := (univ : Finset (V × V)).powerset.filter
    (fun S => ∃ H, ok H ∧ arcs H = S)
  have mem (H : Digraph V) (ho : ok H) : arcs H ∈ family :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),H,ho,rfl⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image family card
    ⟨arcs G, mem G ⟨fun _ _ h => h, ha, ht⟩⟩
  obtain ⟨_,H,⟨ext,hA,hT⟩,rfl⟩ := mem_filter.mp hs
  refine ⟨H,ext,hA,hT,?_⟩
  intro x y ne hxy hyx
  by_contra! block
  let K : Digraph V := ⟨fun u v => H.Adj u v ∨ (u = x ∧ v = y)⟩
  have hok : ok K := by
    refine ⟨fun u v h => Or.inl (ext u v h), ?_, ?_⟩
    · intro a b hab hba
      change H.Adj a b ∨ (a = x ∧ b = y) at hab
      change H.Adj b a ∨ (b = x ∧ a = y) at hba
      rcases hab with hab|⟨rfl,rfl⟩ <;> rcases hba with hba|⟨h1,h2⟩ <;> grind
    · intro a b c hab hbc hca
      change H.Adj a b ∨ (a = x ∧ b = y) at hab
      change H.Adj b c ∨ (b = x ∧ c = y) at hbc
      change H.Adj c a ∨ (c = x ∧ a = y) at hca
      grind
  have arc_mem (L : Digraph V) (p : V × V) : p ∈ arcs L ↔ L.Adj p.1 p.2 := by
    simp [arcs]
  have sub : arcs H ⊆ arcs K := fun p hp =>
    (arc_mem K p).mpr (Or.inl ((arc_mem H p).mp hp))
  have lt : arcs H ⊂ arcs K := (ssubset_iff_of_subset sub).mpr
    ⟨(x,y),(arc_mem K _).mpr (Or.inr ⟨rfl,rfl⟩),
      fun h => hxy ((arc_mem H _).mp h)⟩
  exact (card_lt_card lt).not_ge (hmax _ (mem K hok))

/-- Forward closure on the cyclic index set propagates from any one index. -/
lemma propagate {m : ℕ} (P : Fin m → Prop)
    (h : ∀ i, P i → P (finRotate m i)) (i : Fin m) (hi : P i) (j : Fin m) : P j := by
  have := NeZero.of_pos i.pos
  have all (n : ℕ) : P ((finRotate m)^[n] i) := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h _ ih
  have hh := all (j-i).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at hh
  exact hh

/-- Count internal missing pairs without a factor-of-two conversion. -/
lemma missing_inside {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (A : Finset V) (H : Digraph ↥A) [DecidableRel H.Adj]
    (rel : ∀ x y : ↥A, H.Adj x y ↔ G.Adj x.val y.val) :
    orderedNonEdges H =
      ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card := by
  unfold orderedNonEdges
  apply card_bij (fun p _ => (p.1.val,p.2.val))
  · intro p hp
    obtain ⟨_,hne,hx,hy⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.property,p.2.property⟩,
      fun h => hne (Subtype.ext h), fun h => hx ((rel _ _).mpr h),
      fun h => hy ((rel _ _).mpr h)⟩
  · intro a _ b _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hm,hne,hx,hy⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    refine ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩),mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,rfl⟩
    · exact fun h => hne (congrArg Subtype.val h)
    · exact fun h => hx ((rel _ _).mp h)
    · exact fun h => hy ((rel _ _).mp h)

/-- Lift a feedback set from the induced digraph, using zero arcs when possible. -/
lemma inside {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (ha : ∀ x y, G.Adj x y → ¬ G.Adj y x)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V →
      (∀ x y, H.Adj x y → ¬ H.Adj y x) →
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) →
      ∃ F : Finset (W × W), (∀ p ∈ F, H.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → W), ¬ IsDirectedCycle (deleteArcs H F) c) ∧
        4 * F.card ≤ orderedNonEdges H)
    (A : Finset V) (hA : A.card < Fintype.card V) :
      let cost := fun S : Finset V =>
        if ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ∈ S then
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card / 4
        else 0
      ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ A) →
          ¬ IsDirectedCycle (deleteArcs G F) c) ∧ F.card ≤ cost A := by
  intro cost
  by_cases hcyc : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ∈ A
  · let H : Digraph ↥A := ⟨fun x y => G.Adj x.val y.val⟩
    let : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
    obtain ⟨F,hF,hn,hb⟩ := ih ↥A H (by rwa [Fintype.card_coe])
      (fun _ _ => ha _ _) (fun _ _ _ => ht _ _ _)
    let e := fun p : ↥A × ↥A => (p.1.val,p.2.val)
    refine ⟨F.image e,?_,?_,?_⟩
    · intro p hp
      obtain ⟨a,h,rfl⟩ := mem_image.mp hp
      exact hF a h
    · intro m c hc cy
      let d : Fin m → ↥A := fun i => ⟨c i,hc i⟩
      apply hn m d
      refine ⟨cy.1,fun _ _ h => cy.2.1 (congrArg Subtype.val h),?_⟩
      intro i
      exact ⟨(cy.2.2 i).1,fun h => (cy.2.2 i).2
        (mem_image.mpr ⟨(d i,d (finRotate m i)),h,rfl⟩)⟩
    · rw [missing_inside G A H (fun _ _ => Iff.rfl)] at hb
      apply card_image_le.trans
      simp only [cost, if_pos hcyc]
      omega
  · refine ⟨∅,by simp,?_,by simp⟩
    intro m c hc cy
    exact hcyc ⟨m,c,⟨cy.1,cy.2.1,fun i => (cy.2.2 i).1⟩,hc⟩


/-- Deleting all arcs from A to its complement confines every remaining cycle
to one side. Rounding is done before adding the internal costs. -/
lemma glue {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (ha : ∀ x y, G.Adj x y → ¬ G.Adj y x)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V →
      (∀ x y, H.Adj x y → ¬ H.Adj y x) →
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) →
      ∃ F : Finset (W × W), (∀ p ∈ F, H.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → W), ¬ IsDirectedCycle (deleteArcs H F) c) ∧
        4 * F.card ≤ orderedNonEdges H)
    (A : Finset V) (hne : A.Nonempty) (hne' : Aᶜ.Nonempty)
    (cheap :
      let cost := fun S : Finset V =>
        if ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ∈ S then
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card / 4
        else 0
      cost A + cost Aᶜ + ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤
        orderedNonEdges G / 4) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  obtain ⟨x,hx⟩ := hne'
  obtain ⟨F,hf,cf,bf⟩ := inside G ha ht ih A (card_lt_univ_of_notMem (mem_compl.mp hx))
  obtain ⟨J,hj,cj,bj⟩ := inside G ha ht ih Aᶜ ((card_compl_lt_iff_nonempty A).mpr hne)
  let K := (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)
  refine ⟨F ∪ J ∪ K,?_,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (mem_union.mp hp).elim (hf p) (hj p)
    · exact (mem_filter.mp hp).2
  · intro m c cy
    have step (i : Fin m) (hi : c i ∈ A) : c (finRotate m i) ∈ A := by
      by_contra hn
      exact (cy.2.2 i).2 (mem_union.mpr (Or.inr
        (mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_compl.mpr hn⟩,(cy.2.2 i).1⟩)))
    by_cases hit : ∃ i, c i ∈ A
    · obtain ⟨i,hi⟩ := hit
      apply cf m c (propagate (fun i => c i ∈ A) step i hi)
      exact ⟨cy.1,cy.2.1,fun j => ⟨(cy.2.2 j).1,fun h =>
        (cy.2.2 j).2 (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h))))⟩⟩
    · apply cj m c (fun i => mem_compl.mpr fun h => hit ⟨i,h⟩)
      exact ⟨cy.1,cy.2.1,fun j => ⟨(cy.2.2 j).1,fun h =>
        (cy.2.2 j).2 (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h))))⟩⟩
  · have h : (F ∪ J ∪ K).card ≤ orderedNonEdges G / 4 := by
      refine (card_union_le _ _).trans ?_
      exact (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add bf bj)) le_rfl).trans cheap
    omega

/-- Restrict a feedback set of a supergraph to the old arcs. -/
lemma restrict_solution {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (H : Digraph V) [DecidableRel H.Adj] (ext : ∀ x y, G.Adj x y → H.Adj x y)
    (sol : ∃ F : Finset (V × V), (∀ p ∈ F, H.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs H F) c) ∧
      4 * F.card ≤ orderedNonEdges H) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  obtain ⟨F,_,hf,hb⟩ := sol
  refine ⟨F.filter (fun p => G.Adj p.1 p.2),fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · intro m c cy
    apply hf m c
    refine ⟨cy.1,cy.2.1,?_⟩
    intro i
    exact ⟨ext _ _ (cy.2.2 i).1, fun h => (cy.2.2 i).2
      (mem_filter.mpr ⟨h,(cy.2.2 i).1⟩)⟩
  · refine (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (hb.trans ?_)
    apply card_le_card
    intro p hp
    obtain ⟨hu,hne,h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hu,hne,fun h => h1 (ext _ _ h), fun h => h2 (ext _ _ h)⟩


/-- Induct on vertex count. Saturation changes the arcs, not the vertices;
the recursive calls occur only after a proper split. -/
lemma induction_step (sat : H1) (res : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V = n →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V ft de G dr hn ha ht
    obtain ⟨H,ext,hA,hT,full⟩ := sat V G ha ht
    let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
    apply restrict_solution G H ext
    by_cases cyc : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle H c
    · by_contra fail
      apply fail
      apply res V H hA hT full cyc
      intro A hA1 hA2
      apply lt_of_not_ge
      intro cheap
      apply fail
      apply glue H hA hT _ A hA1 hA2 cheap
      intro W ft' de' J dj hj
      exact ih (Fintype.card W) (hj.trans_eq hn) W J rfl
    · refine ⟨∅,by simp,?_,by simp⟩
      intro m c cy
      exact cyc ⟨m,c,cy.1,cy.2.1,fun i => (cy.2.2 i).1⟩

/-- Cyclicity ensures that the residual problem really has a missing pair:
otherwise the adjacency relation is transitive. -/
lemma cycle_missing {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (ha : ∀ x y, G.Adj x y → ¬ G.Adj y x)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (cy : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) :
    0 < orderedNonEdges G := by
  obtain ⟨m,c,hm,_,hc⟩ := cy
  by_contra h
  have trans (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) : G.Adj x z := by
    by_contra hn
    have ne : x ≠ z := by
      rintro rfl
      exact ha _ _ hxy hyz
    apply h
    exact card_pos.mpr ⟨(x,z), mem_filter.mpr
      ⟨mem_univ _,ne,hn,ht x y z hxy hyz⟩⟩
  let j : Fin m := ⟨0,hm⟩
  have loop := propagate (fun i => G.Adj (c j) (c i))
    (fun i h => trans _ _ _ h (hc i)) (finRotate m j) (hc j) j
  exact ha _ _ loop loop

lemma necessary (sol : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H2) : H2 := by
  intro V ft de G dr ha ht _ cy _
  apply sol V G _ (cycle_missing G ha ht cy)
  intro m c hm hc
  have hp := hc.1
  interval_cases m
  · exact ha (c 0) (c 0) (hc.2.2 0) (hc.2.2 0)
  · exact ha (c 0) (c 1) (hc.2.2 0) (hc.2.2 1)
  · exact ht (c 0) (c 1) (c 2) (hc.2.2 0) (hc.2.2 1) (hc.2.2 2)

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H2 := by
  intro sat res V ft de G dr h _
  obtain ⟨ha,ht⟩ := short_free G h
  exact induction_step sat res _ V G rfl ha ht

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2
