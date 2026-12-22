-- Port: iso_decomposition, matching_iso and matchings_complements_iso from reductions/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H2.R1.lean
import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1


open SimpleGraph Multiset AlspachConjecture
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem q1 [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H)
    {m : Multiset ℕ} {C : Multiset (Cycle G)}
    (hc : IsCycleDecomposition G C) (hl : lengths C = m) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = m := by
  classical
  let z8 (c : Cycle G) : Cycle H :=
    ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩
  have mem (c : Cycle G) (a b : V) :
      s(f a, f b) ∈ (z8 c).edges ↔ s(a, b) ∈ c.edges := by
    change s(f a, f b) ∈ (c.walk.map f.toHom).edges ↔ _
    rw [Walk.edges_map]
    change Sym2.map f s(a, b) ∈ List.map (Sym2.map f) c.edges ↔ s(a, b) ∈ c.edges
    exact List.mem_map_of_injective (Sym2.map.injective f.injective)
  refine ⟨C.map z8, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨a, rfl⟩ := f.surjective x
      obtain ⟨b, rfl⟩ := f.surjective y
      intro he
      have z14 : H.Adj (f a) (f b) := H.mem_edgeFinset.mp he
      have z11 : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (f.map_rel_iff.mp z14)
      rw [Multiset.filter_map, Multiset.card_map]
      simpa [Function.comp_def, mem] using hc s(a, b) z11
  · have z15 (c : Cycle G) : (z8 c).length = c.length := Walk.length_map _ _
    simpa [lengths, Multiset.map_map, Function.comp_def, z15] using hl

open Finset

theorem q2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z2 : ∀ v, G.degree v = 1)
    {k : ℕ} (hk : G.edgeFinset.card = k) :
    ∃ M : SimpleGraph (Fin k × Bool),
      (∀ x y, M.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2) ∧ Nonempty (M ≃g G) := by
  let z0 : Fin k ≃ G.edgeFinset := (Finset.equivFinOfCardEq hk).symm
  let z3 (e : G.edgeFinset) : Bool ≃ e.val.toFinset :=
    finTwoEquiv.symm.trans (Finset.equivFinOfCardEq (G.card_toFinset_mem_edgeFinset e)).symm
  let f (p : Fin k × Bool) : V := (z3 (z0 p.1) p.2).val
  have z1 (p : Fin k × Bool) : (z0 p.1).val ∈ G.incidenceFinset (f p) :=
    (G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp (z0 p.1).property,
      Sym2.mem_toFinset.mp (z3 (z0 p.1) p.2).property⟩
  have z6 (x : V) : ∀ e ∈ G.incidenceFinset x, ∀ d ∈ G.incidenceFinset x, e = d := by
    apply card_le_one.mp
    rw [card_incidenceFinset_eq_degree,z2]
  have z12 : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have ie := z1 (i,a)
    rw [eq] at ie
    have z5 : (z0 i).val = (z0 j).val := z6 _ _ ie _ (z1 (j,b))
    have ij := z0.injective (Subtype.ext z5)
    subst j
    have ab := (z3 (z0 i)).injective (Subtype.ext eq)
    exact congrArg (Prod.mk i) ab
  have z13 : Function.Surjective f := by
    intro x
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [card_incidenceFinset_eq_degree,z2]; decide :
      0 < (G.incidenceFinset x).card)
    let E : G.edgeFinset := ⟨e,G.incidenceFinset_subset x he⟩
    obtain ⟨i,hi⟩ := z0.surjective E
    have hx : x ∈ (z0 i).val.toFinset := by
      rw [hi]
      exact Sym2.mem_toFinset.mpr ((G.mem_incidenceFinset _ _).mp he).2
    exact ⟨(i,(z3 (z0 i)).symm ⟨x,hx⟩),congrArg Subtype.val ((z3 (z0 i)).apply_symm_apply _)⟩
  let e := Equiv.ofBijective f ⟨z12,z13⟩
  refine ⟨G.comap e,?_,⟨SimpleGraph.Iso.comap e G⟩⟩
  intro p q
  change G.Adj (f p) (f q) ↔ _
  constructor
  · intro h
    have z9 : s(f p,f q) ∈ G.incidenceFinset (f p) :=
      (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_left_iff.mpr h)
    have z10 : s(f p,f q) ∈ G.incidenceFinset (f q) :=
      (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_right_iff.mpr h)
    have z4 : p.1 = q.1 := z0.injective (Subtype.ext
      ((z6 _ _ (z1 p) _ z9).trans (z6 _ _ z10 _ (z1 q))))
    exact ⟨z4,fun z5 => h.ne (congrArg f (Prod.ext z4 z5))⟩
  · rintro ⟨z4,z7⟩
    have ne : f p ≠ f q := fun z5 => z7 (congrArg Prod.snd (z12 z5))
    have hi := (G.mem_incidenceFinset _ _).mp (z1 p)
    have hj := (G.mem_incidenceFinset _ _).mp (z1 q)
    rw [← z4] at hj
    exact G.adj_of_mem_incidenceSet ne hi hj


theorem q3 {n : ℕ}
    (I J : (completeGraph (Fin n)).Subgraph) (hi : I.IsPerfectMatching)
    (hj : J.IsPerfectMatching) :
    Nonempty ((completeGraph (Fin n) \ I.spanningCoe) ≃g
      (completeGraph (Fin n) \ J.spanningCoe)) := by
  classical
  have z2 (T : (completeGraph (Fin n)).Subgraph) (ht : T.IsPerfectMatching)
      (v : Fin n) : T.spanningCoe.degree v = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp ht v)
  have card (T : (completeGraph (Fin n)).Subgraph) (ht : T.IsPerfectMatching) :
      T.spanningCoe.edgeFinset.card = n / 2 := by
    have h := T.spanningCoe.sum_degrees_eq_twice_card_edges
    simp only [z2 T ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    omega
  obtain ⟨A, ha, ⟨fa⟩⟩ := q2 I.spanningCoe (z2 I hi) (card I hi)
  obtain ⟨B, hb, ⟨fb⟩⟩ := q2 J.spanningCoe (z2 J hj) (card J hj)
  have z11 : A = B := by ext u v; exact (ha u v).trans (hb u v).symm
  subst B
  let f : I.spanningCoe ≃g J.spanningCoe := fa.symm.trans fb
  exact ⟨{ toEquiv := f.toEquiv
           map_rel_iff' := fun {a b} =>
             and_congr f.injective.ne_iff (not_congr f.map_rel_iff) }⟩


open scoped Classical in
theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H1 := by
  intro n a J I hJ hI R hR
  obtain ⟨C, hc, hl⟩ := hR
  letI : DecidableRel (SimpleGraph.completeGraph (Fin n) \ J.spanningCoe).Adj :=
    fun a b => Classical.propDecidable _
  obtain ⟨f⟩ := q3 J I hJ hI
  exact q1 f hc hl
