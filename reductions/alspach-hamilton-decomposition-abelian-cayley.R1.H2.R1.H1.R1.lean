import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1
open Finset SimpleGraph

/-!
A sieve for three spanning cycles. Delete an arbitrary selection of undirected
edges and a separate selection of pairs (color, vertex). The matrices start
with every entry one, including the diagonal. All three traces therefore count
unrestricted closed words subject only to the deletions.

Inclusion-exclusion forces each word to visit every vertex and the three words
together to traverse every required edge. There are exactly as many steps as
required edges, so no loop, repeated edge or edge outside the graph can occur.
We handle spanning inverse pairs directly. If every step is self-inverse,
subset sums show that only binary groups of ranks three to six remain.
-/

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma power_entry (A : Matrix V V ℤ) (n : ℕ) (x y : V) :
    (A ^ (n + 1)) x y =
      ∑ t : Fin n → V, ∏ i : Fin (n+1),
        A ((Fin.cons x t : Fin (n+1) → V) i) ((Fin.snoc t y : Fin (n+1) → V) i) := by
  induction n generalizing x with
  | zero =>
    simp
    change A x y = A x ((Fin.snoc default y : Fin 1 → V) (Fin.last 0))
    rw [Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro t _
    change _ = ∏ i : Fin (n+2), A ((Fin.cons x (Fin.cons z t) : Fin (n+2) → V) i)
      ((Fin.snoc (Fin.cons z t) y : Fin (n+2) → V) i)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma trace_words (A : Matrix V V ℤ) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (A ^ n) =
      ∑ t : Fin n → V, ∏ i, A (t i) (t (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)), Fintype.sum_prod_type]
    change ∑ x, (A ^ (n+1)) x x = _
    apply sum_congr rfl
    intro x _
    rw [power_entry]
    apply sum_congr rfl
    intro t _
    apply prod_congr rfl
    intro i _
    change A _ _ = A ((Fin.cons x t : Fin (n+1) → V) i) ((Fin.cons x t : Fin (n+1) → V) (finRotate (n+1) i))
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, finRotate_last, Fin.cons_zero]
    · have hr : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [Fin.snoc_castSucc, hr, Fin.cons_succ]

private lemma sieve {α β : Type} [DecidableEq α] [Fintype β]
    (U : Finset α) (used : β → Finset α) (w : Finset α → β → ℤ)
    (hw : ∀ D t, w D t = if Disjoint D (used t) then 1 else 0)
    (hs : (∑ D ∈ U.powerset, (-1 : ℤ)^D.card * ∑ t, w D t) ≠ 0) :
    ∃ t, U ⊆ used t := by
  simp only [mul_sum] at hs
  rw [sum_comm] at hs
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hs
  refine ⟨t, ?_⟩
  by_contra h
  have hne := Finset.nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp h)
  have hf : U.powerset.filter (fun D => Disjoint D (used t)) =
      (U \ used t).powerset := by
    apply Finset.ext
    intro D
    rw [mem_filter, mem_powerset, mem_powerset, Finset.disjoint_left]
    exact ⟨fun h _ hx => mem_sdiff.mpr ⟨h.1 hx, h.2 hx⟩,
      fun h => ⟨fun _ hx => (mem_sdiff.mp (h hx)).1, fun _ hx => (mem_sdiff.mp (h hx)).2⟩⟩
  apply ht
  simp only [hw, mul_ite, mul_one, mul_zero, ← sum_filter, hf]
  exact sum_powerset_neg_one_pow_card_of_nonempty hne

private lemma extract_words (E : Finset (Sym2 V)) (n : ℕ) (hn : 0 < n)
    (hs : (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ)^D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x,y) ∉ D ∧ Sum.inr (j,x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0) :
    ∃ t : Fin 3 → Fin n → V, (∀ j, Function.Surjective (t j)) ∧
      ∀ e ∈ E, ∃ j i, s(t j i, t j (finRotate n i)) = e := by
  let U := E.disjSum (univ : Finset (Fin 3 × V))
  let used (t : Fin 3 → Fin n → V) :=
    (univ.image fun p : Fin 3 × Fin n => s(t p.1 p.2, t p.1 (finRotate n p.2))).disjSum
      (univ.image fun p : Fin 3 × Fin n => (p.1, t p.1 p.2))
  let w (D : Finset (Sym2 V ⊕ Fin 3 × V)) (t : Fin 3 → Fin n → V) :=
    ∏ j, ∏ i, if Sum.inl s(t j i, t j (finRotate n i)) ∉ D ∧
      Sum.inr (j,t j i) ∉ D then (1 : ℤ) else 0
  have hw (D t) : w D t = if Disjoint D (used t) then 1 else 0 := by
    have hd : Disjoint D (used t) ↔ ∀ j i,
        Sum.inl s(t j i, t j (finRotate n i)) ∉ D ∧ Sum.inr (j,t j i) ∉ D := by
      rw [disjoint_comm, Finset.disjoint_left]
      constructor
      · intro h j i
        exact ⟨h (inl_mem_disjSum.mpr (mem_image.mpr ⟨(j,i), mem_univ _, rfl⟩)),
          h (inr_mem_disjSum.mpr (mem_image.mpr ⟨(j,i), mem_univ _, rfl⟩))⟩
      · rintro h (e | p) he
        · obtain ⟨⟨j,i⟩, _, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp he)
          exact (h j i).1
        · obtain ⟨⟨j,i⟩, _, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp he)
          exact (h j i).2
    simp only [w, Fintype.prod_ite_zero, prod_const_one, hd]
  have hx : (∑ D ∈ U.powerset, (-1 : ℤ)^D.card * ∑ t, w D t) ≠ 0 := by
    simp only [trace_words _ n hn, Fintype.prod_sum, Matrix.of_apply] at hs
    exact hs
  obtain ⟨t, ht⟩ := sieve U used w hw hx
  refine ⟨t, ?_, ?_⟩
  · intro j x
    obtain ⟨⟨k,i⟩, _, h⟩ := mem_image.mp
      (inr_mem_disjSum.mp (ht (inr_mem_disjSum.mpr (mem_univ (j,x)))))
    change (k, t k i) = (j,x) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨i, rfl⟩
  · intro e he
    obtain ⟨⟨j,i⟩, _, h⟩ := mem_image.mp
      (inl_mem_disjSum.mp (ht (inl_mem_disjSum.mpr he)))
    exact ⟨j,i,h⟩

omit [Fintype V] [DecidableEq V] in
private lemma lift_edges {H G : SimpleGraph V} (hle : H ≤ G) {a b : V} (p : H.Walk a b) :
    (p.mapLe hle).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih => exact congrArg (List.cons _) ih

private lemma lift_word (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (t : Fin n → V) (ht : Function.Bijective t)
    (e : Fin n → Sym2 V) (he : ∀ i, e i = s(t i,t (finRotate n i)))
    (hinj : Function.Injective e) (hsub : ∀ i, e i ∈ G.edgeSet) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsHamiltonianCycle ∧
      ∀ z, z ∈ c.edges ↔ ∃ i, e i = z := by
  let H := fromEdgeSet (Set.range e)
  have hle : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [show H = fromEdgeSet (Set.range e) from rfl, edgeSet_fromEdgeSet]
    rintro z ⟨⟨i,rfl⟩,_⟩
    exact hsub i
  have adj (i : Fin n) : H.Adj (t i) (t (finRotate n i)) := by
    have ha := hsub i
    rw [he, mem_edgeSet] at ha
    exact (fromEdgeSet_adj _).mpr ⟨⟨i, he i⟩, ha.ne⟩
  have hconn : H.Connected := by
    cases n with
    | zero => omega
    | succ n =>
      have hr (i : Fin (n+1)) : H.Reachable (t 0) (t i) := by
        induction i using Fin.induction with
        | zero => exact Reachable.refl _
        | succ i ih =>
          have h := adj i.castSucc
          rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h
          exact ih.trans h.reachable
      refine { preconnected := ?_, nonempty := ⟨t 0⟩ }
      intro x y
      obtain ⟨i,rfl⟩ := ht.2 x
      obtain ⟨j,rfl⟩ := ht.2 y
      exact (hr i).symm.trans (hr j)
  have hreg (x : V) : H.degree x = 2 := by
    obtain ⟨i,rfl⟩ := ht.2 x
    let b := (finRotate n).symm i
    have hb : finRotate n b = i := Equiv.apply_symm_apply _ _
    have ha := adj b
    rw [hb] at ha
    have hne : t (finRotate n i) ≠ t b := by
      intro h
      have hi : i = b := hinj (by rw [he, he, hb, h, Sym2.eq_swap])
      exact ha.ne (congrArg t hi.symm)
    rw [← card_neighborFinset_eq_degree]
    have eq : H.neighborFinset (t i) = {t (finRotate n i), t b} := by
      apply Finset.ext
      intro y
      rw [mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := ((fromEdgeSet_adj _).mp h).1
        rw [he, Sym2.eq_iff] at hj
        rcases hj with ⟨hji, hy⟩ | ⟨hy, hji⟩
        · rw [ht.1 hji] at hy
          exact Or.inl hy.symm
        · have hjb : j = b := (finRotate n).injective ((ht.1 hji).trans hb.symm)
          rw [hjb] at hy
          exact Or.inr hy.symm
      · rintro (rfl | rfl)
        · exact adj i
        · exact ha.symm
    rw [eq, card_pair hne]
  obtain ⟨a,c,hc,hcov⟩ := connected_two_regular_hamiltonian_cycle H hconn hreg
  refine ⟨a, c.mapLe hle, ?_, ?_⟩
  · obtain ⟨h₁,h₂⟩ := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hc
    exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨h₁.mapLe hle, (Walk.length_mapLe _ _).trans h₂⟩
  · intro z
    rw [lift_edges]
    constructor
    · intro hz
      have h := c.edges_subset_edgeSet hz
      rw [show H = fromEdgeSet (Set.range e) from rfl, edgeSet_fromEdgeSet] at h
      exact h.1
    · rintro ⟨i,rfl⟩
      apply hcov
      rw [he, mem_edgeSet]
      exact adj i

private lemma assemble (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 6) (hn : 0 < Fintype.card V)
    (hs : let E := G.edgeFinset
          let n := Fintype.card V
          (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ)^D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x,y) ∉ D ∧ Sum.inr (j,x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0) :
    ∃ (u : Fin 3 → V) (c : ∀ j, G.Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  let n := Fintype.card V
  obtain ⟨t, ht, hcov⟩ := extract_words G.edgeFinset n hn hs
  let e (p : Fin 3 × Fin n) := s(t p.1 p.2,t p.1 (finRotate n p.2))
  have hsub : G.edgeFinset ⊆ univ.image e := by
    intro z hz
    obtain ⟨j,i,h⟩ := hcov z hz
    exact mem_image.mpr ⟨(j,i),mem_univ _,h⟩
  have hcard : G.edgeFinset.card = (univ : Finset (Fin 3 × Fin n)).card := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, smul_eq_mul] at h
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold n
    omega
  have heq : G.edgeFinset = univ.image e :=
    eq_of_subset_of_card_le hsub (card_image_le.trans hcard.ge)
  have hi : Function.Injective e := by
    rw [heq] at hcard
    exact fun _ _ h => card_image_iff.mp hcard (mem_univ _) (mem_univ _) h
  have hcycle (j : Fin 3) : ∃ a : V, ∃ c : G.Walk a a, c.IsHamiltonianCycle ∧
      ∀ z, z ∈ c.edges ↔ ∃ i, e (j,i) = z := by
    apply lift_word G n hn (t j) ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨ht j, Fintype.card_fin _⟩) (fun i => e (j,i)) (fun _ => rfl)
    · exact fun _ _ h => (Prod.mk.inj (hi h)).2
    · intro i
      rw [← mem_edgeFinset, heq]
      exact mem_image.mpr ⟨(j,i), mem_univ _, rfl⟩
  choose u c hc using hcycle
  refine ⟨u, c, fun j => (hc j).1, ?_, ?_⟩
  · intro j k hjk z hj hk
    obtain ⟨i,hi'⟩ := (hc j).2 z |>.mp hj
    obtain ⟨l,hl⟩ := (hc k).2 z |>.mp hk
    exact hjk (Prod.mk.inj (hi (hi'.trans hl.symm))).1
  · intro z hz
    obtain ⟨j,i,h⟩ := hcov z (mem_edgeFinset.mpr hz)
    exact ⟨j, ((hc j).2 z).mpr ⟨i,h⟩⟩

/-- When each inverse pair spans, its two-regular graph already gives one cycle. -/
private lemma spanning_pairs {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (h0 : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hc : S.card = 6)
    (hfree : ∀ s ∈ S, -s ≠ s)
    (hall : ∀ s ∈ S, (cayley {s,-s}).Connected) :
    ∃ (u : Fin 3 → A) (c : ∀ j, (cayley S).Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges) := by
  let f := Fintype.equivFin A
  let P (s : A) := f s < f (-s)
  let R := S.filter P
  have flip (s : A) (h : s ∈ S) : P (-s) ↔ ¬ P s := by
    unfold P
    rw [neg_neg, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (fun e => hfree s h (f.injective e)))
  have he : R.card = (S.filter fun s => ¬ P s).card := by
    apply card_bij (fun s _ => -s)
    · intro s h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hs _ hm, fun h' => (flip s hm).mp h' hp⟩
    · exact fun _ _ _ _ h => neg_injective h
    · intro s h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      exact ⟨-s, mem_filter.mpr ⟨hs _ hm,(flip s hm).mpr hp⟩, neg_neg _⟩
  have hR : Fintype.card R = 3 := by
    have h := card_filter_add_card_filter_not (s := S) P
    rw [Fintype.card_coe, he]
    unfold R at he
    omega
  let b := (Fintype.equivFinOfCardEq hR).symm
  let T (j : Fin 3) : Finset A := {(b j).val, -(b j).val}
  have hb (j) := mem_filter.mp (b j).property
  have sub (j) : T j ⊆ S := by
    intro a ha
    simp only [T, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (hb j).1
    · exact hs _ (hb j).1
  have sym (j) : ∀ a ∈ T j, -a ∈ T j := by
    simp only [T, mem_insert, mem_singleton]
    rintro a (rfl | rfl) <;> simp
  have zero (j) : 0 ∉ T j := fun h => h0 (sub j h)
  have part (s : A) (h : s ∈ S) : ∃ j, s ∈ T j := by
    by_cases hP : P s
    · obtain ⟨j,hj⟩ := b.surjective ⟨s,mem_filter.mpr ⟨h,hP⟩⟩
      exact ⟨j, by simp [T,hj]⟩
    · obtain ⟨j,hj⟩ := b.surjective ⟨-s,mem_filter.mpr ⟨hs _ h,(flip s h).mpr hP⟩⟩
      exact ⟨j, by simp [T,hj]⟩
  have unique (j k) (s : A) (hj : s ∈ T j) (hk : s ∈ T k) : j = k := by
    have hn (i l) : (b i).val ≠ -(b l).val := by
      intro h
      have hp := (hb i).2
      rw [h] at hp
      exact (flip _ (hb l).1).mp hp (hb l).2
    apply b.injective
    apply Subtype.ext
    simp only [T, mem_insert, mem_singleton] at hj hk
    rcases hj with rfl | rfl <;> rcases hk with hh | hh
    · exact hh
    · exact (hn _ _ hh).elim
    · exact (hn _ _ hh.symm).elim
    · exact neg_injective hh
  have cycle (j : Fin 3) : ∃ a : A, ∃ c : (cayley S).Walk a a, c.IsHamiltonianCycle ∧
      ∀ z, z ∈ c.edges ↔ z ∈ (cayley (T j)).edgeSet := by
    have le : cayley (T j) ≤ cayley S := by
      intro x y h
      exact (cayley_adj_iff h0 hs x y).mpr (sub j ((cayley_adj_iff (zero j) (sym j) x y).mp h))
    obtain ⟨a,c,ham,cov⟩ := connected_two_regular_hamiltonian_cycle (cayley (T j))
      (hall _ (hb j).1) (fun x => (cayley_degree_eq (zero j) (sym j) x).trans
        (card_pair (hfree _ (hb j).1).symm))
    refine ⟨a,c.mapLe le,?_,fun z => ?_⟩
    · obtain ⟨h₁,h₂⟩ := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp ham
      exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨h₁.mapLe le, (Walk.length_mapLe _ _).trans h₂⟩
    · rw [lift_edges]
      exact ⟨fun h => c.edges_subset_edgeSet h, cov z⟩
  choose u c hh using cycle
  refine ⟨u,c,fun j => (hh j).1,?_,?_⟩
  · intro i j hij z
    induction z using Sym2.inductionOn with
    | _ x y =>
      rw [(hh i).2, (hh j).2, mem_edgeSet, mem_edgeSet,
        cayley_adj_iff (zero i) (sym i), cayley_adj_iff (zero j) (sym j)]
      exact fun hi hj => hij (unique i j _ hi hj)
  · intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet, cayley_adj_iff h0 hs]
      intro h
      obtain ⟨j,hj⟩ := part _ h
      exact ⟨j, ((hh j).2 _).mpr ((cayley_adj_iff (zero j) (sym j) x y).mpr hj)⟩

private lemma binary_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (h0 : 0 ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) (hc : S.card = 6)
    (hconn : (cayley S).Connected) (hinv : ∀ s ∈ S, -s = s) :
    Fintype.card A ≤ 64 ∧ ∀ x : A, -x = x := by
  have represent {x y : A} (p : (cayley S).Walk x y) :
      ∃ T ⊆ S, ∑ a ∈ T, a = y - x := by
    induction p with
    | nil => exact ⟨∅, empty_subset _, by simp⟩
    | @cons a b c hab _ ih =>
      obtain ⟨T,hT,ht⟩ := ih
      have hstep := (cayley_adj_iff h0 hsym a b).mp hab
      by_cases h : b - a ∈ T
      · refine ⟨T.erase (b-a), (erase_subset _ _).trans hT, ?_⟩
        have hsum := sum_erase_add _ (fun d : A => d) h
        rw [ht] at hsum
        calc
          _ = (c - b) - (b - a) := eq_sub_of_add_eq hsum
          _ = (c - b) + (b - a) := by rw [sub_eq_add_neg (c-b), hinv _ hstep]
          _ = _ := by abel
      · refine ⟨insert (b-a) T, insert_subset hstep hT, ?_⟩
        rw [sum_insert h, ht]
        abel
  have hsub : (univ : Finset A) ⊆ S.powerset.image (fun T => ∑ a ∈ T, a) := by
    intro y _
    obtain ⟨p⟩ := hconn.preconnected 0 y
    obtain ⟨T,hT,h⟩ := represent p
    exact mem_image.mpr ⟨T, mem_powerset.mpr hT, by simpa using h⟩
  have h := (card_le_card hsub).trans card_image_le
  rw [card_univ, card_powerset, hc] at h
  refine ⟨h, fun x => ?_⟩
  obtain ⟨p⟩ := hconn.preconnected 0 x
  obtain ⟨T,hT,ht⟩ := represent p
  rw [sub_zero] at ht
  rw [← ht, ← sum_neg_distrib]
  exact sum_congr rfl fun a ha => hinv a (hT ha)

private lemma binary_rank {r : ℕ} (d : Fin r → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, IsPrimePow (d i))
    (hn : 7 ≤ Fintype.card (∀ i, ZMod (d i)))
    (hb : Fintype.card (∀ i, ZMod (d i)) ≤ 64 ∧ ∀ x : (∀ i, ZMod (d i)), -x = x) :
    (∀ i, d i = 2) ∧ 3 ≤ r ∧ r ≤ 6 := by
  have htwo (i : Fin r) : d i = 2 := by
    have h : -(1 : ZMod (d i)) = 1 := congrFun (hb.2 (fun _ => 1)) i
    have hz : ((2 : ℕ) : ZMod (d i)) = 0 := by
      rw [Nat.cast_two, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp h
    exact le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      (hd i).one_lt
  have he : Fintype.card (∀ i, ZMod (d i)) = 2 ^ r := by
    rw [Fintype.card_pi]
    simp [ZMod.card, htwo]
  have hu := hb.1
  rw [he] at hn hu
  refine ⟨htwo, ?_, ?_⟩
  · by_contra! hs
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2 by omega)
    omega
  · by_contra! hs
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ r by omega)
    omega

/-- Three inverse pairs, at least one of which does not span. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    7 ≤ Fintype.card (∀ i, ZMod (d i)) →
    ∀ S : Finset (∀ i, ZMod (d i)), 0 ∉ S →
    (∀ s ∈ S, -s ∈ S) → S.card = 6 → (cayley S).Connected →
    (∀ s ∈ S, -s ≠ s) → (∃ s ∈ S, ¬ (cayley {s,-s}).Connected) →
    let V := ∀ i, ZMod (d i)
    let n := Fintype.card V
    let E := (cayley S).edgeFinset
    (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ)^D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x,y) ∉ D ∧ Sum.inr (j,x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0

/-- Both self-inverse and non-self-inverse steps. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    7 ≤ Fintype.card (∀ i, ZMod (d i)) →
    ∀ S : Finset (∀ i, ZMod (d i)), 0 ∉ S →
    (∀ s ∈ S, -s ∈ S) → S.card = 6 → (cayley S).Connected →
    (∃ s ∈ S, -s = s) → (∃ s ∈ S, -s ≠ s) →
    let V := ∀ i, ZMod (d i)
    let n := Fintype.card V
    let E := (cayley S).edgeFinset
    (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ)^D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x,y) ∉ D ∧ Sum.inr (j,x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0

/-- Only self-inverse steps, a bounded finite case. -/
def H3 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    7 ≤ Fintype.card (∀ i, ZMod (d i)) →
    ∀ S : Finset (∀ i, ZMod (d i)), 0 ∉ S →
    (∀ s ∈ S, -s ∈ S) → S.card = 6 → (cayley S).Connected →
    (∀ s ∈ S, -s = s) → (∀ i, d i = 2) → 3 ≤ r → r ≤ 6 →
    let V := ∀ i, ZMod (d i)
    let n := Fintype.card V
    let E := (cayley S).edgeFinset
    (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ)^D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x,y) ∉ D ∧ Sum.inr (j,x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1.H1 := by
  intro hp hm hb r d _ hd hn S h0 hs hc hconn
  by_cases h : ∀ s ∈ S, -s = s
  · apply assemble (cayley S) (fun x => (cayley_degree_eq h0 hs x).trans hc) (by omega)
    obtain ⟨ht, hl, hu⟩ := binary_rank d hd hn (binary_bound S h0 hs hc hconn h)
    exact hb r d hd hn S h0 hs hc hconn h ht hl hu
  push Not at h
  by_cases he : ∃ s ∈ S, -s = s
  · apply assemble (cayley S) (fun x => (cayley_degree_eq h0 hs x).trans hc) (by omega)
    exact hm r d hd hn S h0 hs hc hconn he h
  · have hf : ∀ s ∈ S, -s ≠ s := fun s hS eq => he ⟨s,hS,eq⟩
    by_cases hall : ∀ s ∈ S, (cayley {s,-s}).Connected
    · exact spanning_pairs S h0 hs hc hf hall
    push Not at hall
    apply assemble (cayley S) (fun x => (cayley_degree_eq h0 hs x).trans hc) (by omega)
    exact hp r d hd hn S h0 hs hc hconn hf hall

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1
