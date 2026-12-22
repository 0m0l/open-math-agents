import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2

/-!
# Replacing every edge of a cubic bridgeless graph by the Petersen graph cut at a spoke

Credit: @sturdy4days. This proves H2 of @Guria's reduction, PR #168807.
The construction follows G. Mazzuoccolo, *The equivalence of two conjectures
of Berge and Fulkerson*, J. Graph Theory 68 (2011), 125–128, doi:10.1002/jgt.20545.
See also @Guria's note #798134 on matching parity across the two exterior edges.

Each dart of the old graph indexes a pentagon. The reverse dart indexes the
other pentagon of the same Petersen graph. A numbering of the old vertices
selects the outer rim and the inner star. We replace the missing spoke by
two edges to the old endpoints. The proof of bridgelessness projects a cut
with at most one crossing edge to the original graph. For a perfect matching,
summing the five local equations on each pentagon shows that the two exterior
edges have the same indicator. This gives a perfect matching on the old graph.
-/

open SimpleGraph BergeFulkersonConjecture Finset
open scoped Classical

namespace PetersenReplacement

variable {V T : Type} {G : SimpleGraph V}

private abbrev Node (G : SimpleGraph V) := V ⊕ (G.Dart × Fin 5)

private def port (d : G.Dart) (i : Fin 5) : Node G := .inr (d, i)

private def across (d : G.Dart) (i : Fin 5) : Node G :=
  if i = 0 then .inl d.fst else port d.symm i

variable [Fintype V]

private noncomputable def stride (d : G.Dart) : Fin 5 :=
  if Fintype.equivFin V d.fst < Fintype.equivFin V d.snd then 1 else 2

private lemma strides (d : G.Dart) :
    (stride d = 1 ∧ stride d.symm = 2) ∨ (stride d = 2 ∧ stride d.symm = 1) := by
  have ne := (Fintype.equivFin V).injective.ne d.fst_ne_snd
  rcases lt_or_gt_of_ne ne with h | h
  · left
    simp [stride, h, not_lt_of_ge h.le, Dart.symm]
  · right
    simp [stride, h, not_lt_of_ge h.le, Dart.symm]

private lemma stride_cases (d : G.Dart) : stride d = 1 ∨ stride d = 2 :=
  (strides d).imp And.left And.left

private def linked : Node G → Node G → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (d,i) => i = 0 ∧ d.fst = x
  | .inr (d,i), y => y = across d i ∨ y = port d (i+stride d) ∨ y = port d (i-stride d)

private lemma linked_symm {x y : Node G} (h : linked x y) : linked y x := by
  rcases x with v | ⟨d,i⟩
  · rcases y with w | ⟨e,j⟩
    · exact h.elim
    · change j = 0 ∧ e.fst = v at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inl (by simp [across])
  · change y = across d i ∨ y = port d (i+stride d) ∨ y = port d (i-stride d) at h
    rcases h with rfl | rfl | rfl
    · by_cases hi : i = 0
      · subst i
        simp [across, linked]
      · rw [across, if_neg hi]
        exact Or.inl (by simp [across, hi, port])
    · exact Or.inr (Or.inr (by rw [add_sub_cancel_right]; rfl))
    · exact Or.inr (Or.inl (by rw [sub_add_cancel]; rfl))

omit [Fintype V] in
private lemma other {d : G.Dart} {i j : Fin 5} : across d i ≠ port d j := by
  by_cases h : i = 0
  · simp [across, h, port]
  · simp [across, h, port, Dart.symm_ne]

private lemma neighbors_distinct (d : G.Dart) (i : Fin 5) :
    i + stride d ≠ i ∧ i - stride d ≠ i ∧ i + stride d ≠ i - stride d := by
  have all : ∀ u : Fin 5, ∀ z : Fin 5, z = 1 ∨ z = 2 →
      u + z ≠ u ∧ u - z ≠ u ∧ u + z ≠ u - z := by decide
  exact all i _ (stride_cases d)

private lemma no_loop (x : Node G) : ¬ linked x x := by
  rcases x with v | ⟨d,i⟩
  · exact id
  · intro h
    rcases h with h | h | h
    · exact other h.symm
    · exact (neighbors_distinct d i).1 (congrArg Prod.snd (Sum.inr.inj h.symm))
    · exact (neighbors_distinct d i).2.1 (congrArg Prod.snd (Sum.inr.inj h.symm))

variable (f : Node G ≃ T)

private def replacement : SimpleGraph T where
  Adj x y := linked (f.symm x) (f.symm y)
  symm := ⟨fun {_ _} h => linked_symm h⟩
  loopless := ⟨fun x => no_loop (f.symm x)⟩

private lemma names (x y : Node G) : (replacement f).Adj (f x) (f y) ↔ linked x y := by
  simp [replacement]

private lemma port_neighbors (d : G.Dart) (i : Fin 5) (y : T) :
    (replacement f).Adj (f (port d i)) y ↔
      y = f (across d i) ∨ y = f (port d (i + stride d)) ∨ y = f (port d (i - stride d)) := by
  obtain ⟨x,rfl⟩ := f.surjective y
  simp only [names, f.injective.eq_iff]
  rfl

private lemma old_neighbors (v : V) (y : T) :
    (replacement f).Adj (f (.inl v)) y ↔
      ∃ d : G.Dart, d.fst = v ∧ y = f (port d 0) := by
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [names]
  rcases x with u | ⟨d,i⟩
  · simp [linked, port]
  · simp [linked, port, and_comm]

omit [Fintype V] in
private lemma port_inj {d e : G.Dart} {i j : Fin 5} (h : f (port d i) = f (port e j)) :
    d = e ∧ i = j := by simpa [port] using h

private lemma degree_old [Fintype T] [DecidableRel (replacement f).Adj]
    [DecidableRel G.Adj] (v : V) : (replacement f).degree (f (.inl v)) = G.degree v := by
  let m : G.neighborSet v → (replacement f).neighborSet (f (.inl v)) :=
    fun w => ⟨f (port (G := G) ⟨(v,w.val),w.property⟩ 0),
      (old_neighbors f v _).mpr ⟨⟨(v,w.val),w.property⟩,rfl,rfl⟩⟩
  have inj : Function.Injective m := by
    intro x y h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    exact congrArg (fun d : G.Dart => d.snd) (port_inj f h').1
  have surj : Function.Surjective m := by
    rintro ⟨y,hy⟩
    obtain ⟨d, rfl, rfl⟩ := (old_neighbors f v y).mp hy
    exact ⟨⟨d.snd,d.adj⟩,rfl⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective m ⟨inj,surj⟩).symm

private lemma degree_port [Fintype T] [DecidableEq T] [DecidableRel (replacement f).Adj]
    (d : G.Dart) (i : Fin 5) : (replacement f).degree (f (port d i)) = 3 := by
  have eq : (replacement f).neighborFinset (f (port d i)) =
      {f (across d i), f (port d (i + stride d)), f (port d (i - stride d))} := by
    ext y
    rw [mem_neighborFinset, port_neighbors]
    simp only [mem_insert,mem_singleton]
  rw [← card_neighborFinset_eq_degree, eq]
  have diff := (neighbors_distinct d i).2.2
  have h : port d (i + stride d) ≠ port d (i - stride d) := by simp [port, diff]
  simp [Finset.card_insert_of_notMem, h, other]

private lemma cubic [Fintype T] [DecidableEq T] [DecidableRel (replacement f).Adj]
    [DecidableEq V] [DecidableRel G.Adj] (h : IsCubic G) : IsCubic (replacement f) := by
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  rcases x with v | ⟨d,i⟩
  · exact (degree_old f v).trans (h v)
  · exact degree_port f d i

/-- A colouring which can change across only one named edge. -/
private def Sparse {X : Type} (K : SimpleGraph X) (c : X → Prop) (e : Sym2 X) : Prop :=
  ∀ x y, K.Adj x y → c x ≠ c y → s(x,y) = e

private lemma old_cut {X : Type} {K : SimpleGraph X} (br : K.IsBridgeless)
    {c : X → Prop} {x y : X} (edge : K.Adj x y) (h : Sparse K c s(x,y)) : c x = c y := by
  have reach : (K.deleteEdges {s(x,y)}).Reachable x y :=
    not_not.mp ((not_congr isBridge_iff).mp (br s(x,y) edge))
  have go {u v : X} (p : (K.deleteEdges {s(x,y)}).Walk u v) : c u = c v := by
    induction p with
    | nil => rfl
    | cons a _ ih =>
      refine Eq.trans ?_ ih
      by_contra bad
      obtain ⟨he,hne⟩ := deleteEdges_adj.mp a
      exact hne (h _ _ he bad)
  exact go reach.some

private lemma no_bridge {X : Type} {K : SimpleGraph X}
    (pass : ∀ (c : X → Prop) (e : Sym2 X), Sparse K c e →
      ∀ x y, K.Adj x y → c x = c y) : K.IsBridgeless := by
  rintro ⟨x,y⟩ he h
  let L := K.deleteEdges {s(x,y)}
  let c := L.Reachable x
  have hs : Sparse K c s(x,y) := by
    intro u v huv diff
    by_contra neq
    have path : L.Reachable u v := (deleteEdges_adj.mpr ⟨huv,neq⟩).reachable
    exact diff (propext ⟨fun a => a.trans path, fun b => b.trans path.symm⟩)
  exact (isBridge_iff.mp h) (Eq.mp (pass c _ hs x y he) (Reachable.rfl : c x))

private lemma on_pentagon {X : Type} {K : SimpleGraph X}
    {c : X → Prop} {e : Sym2 X} (h : Sparse K c e) (u : Fin 5 → X)
    (hu : Function.Injective u) (z : Fin 5) (hz : z = 1 ∨ z = 2)
    (edges : ∀ i, K.Adj (u i) (u (i+z))) (i : Fin 5) : c (u i) = c (u 0) := by
  have go (j : Fin 5) : c (u j) = c (u (j+z)) := by
    by_contra bad
    have he := h _ _ (edges j) bad
    have good (k : Fin 5) (hk : k ≠ j) : c (u k) = c (u (k+z)) := by
      by_contra b
      have eq := (h _ _ (edges k) b).trans he.symm
      rcases Sym2.eq_iff.mp eq with ⟨ha,_⟩ | ⟨ha,hb⟩
      · exact hk (hu ha)
      · have cyc : ∀ a b d : Fin 5, d = 1 ∨ d = 2 → a = b+d → a+d ≠ b := by decide
        exact cyc k j z hz (hu ha) (hu hb)
    have around : ∀ j z : Fin 5, z = 1 ∨ z = 2 →
        j+z ≠ j ∧ j+z+z ≠ j ∧ j+z+z+z ≠ j ∧ j+z+z+z+z ≠ j ∧ j+z+z+z+z+z = j := by decide
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := around j z hz
    exact bad ((good _ h₁).trans ((good _ h₂).trans ((good _ h₃).trans
      ((good _ h₄).trans (congrArg (fun k => c (u k)) h₅))))).symm
  have all : ∀ i z : Fin 5, z = 1 ∨ z = 2 →
      i = 0 ∨ i = 0+z ∨ i = 0+z+z ∨ i = 0+z+z+z ∨ i = 0+z+z+z+z := by decide
  symm
  rcases all i z hz with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact go _
  · exact (go _).trans (go _)
  · exact (go _).trans ((go _).trans (go _))
  · exact (go _).trans ((go _).trans ((go _).trans (go _)))

private lemma rim_adj (d : G.Dart) (i : Fin 5) :
    (replacement f).Adj (f (port d i)) (f (port d (i+stride d))) :=
  (port_neighbors f d i _).mpr (Or.inr (Or.inl rfl))

private lemma spoke_adj (d : G.Dart) (i : Fin 5) :
    (replacement f).Adj (f (port d i)) (f (across d i)) :=
  (port_neighbors f d i _).mpr (Or.inl rfl)

private lemma bridge_free (br : G.IsBridgeless) : (replacement f).IsBridgeless := by
  apply no_bridge
  intro c e h
  have rim (d : G.Dart) (i : Fin 5) : c (f (port d i)) = c (f (port d 0)) :=
    on_pentagon h (fun j => f (port d j)) (fun _ _ he => (port_inj f he).2) _
      (stride_cases d) (rim_adj f d) i
  have pair (d : G.Dart) : c (f (port d 0)) = c (f (port d.symm 0)) := by
    by_contra bad
    have at_slot (i : Fin 5) (hi : i ≠ 0) :
        s(f (port d i),f (port d.symm i)) = e := by
      have a := spoke_adj f d i
      rw [across, if_neg hi] at a
      exact h _ _ a (by rwa [rim d i,rim d.symm i])
    have eq := (at_slot 1 (by decide)).trans (at_slot 2 (by decide)).symm
    rcases Sym2.eq_iff.mp eq with ⟨a,_⟩ | ⟨a,_⟩
    all_goals exact (by decide : (1 : Fin 5) ≠ 2) (port_inj f a).2
  let extEdge (d : G.Dart) := s(f (port d 0),f (.inl d.fst))
  have crossing (d : G.Dart) (bad : c (f (.inl d.fst)) ≠ c (f (.inl d.snd))) :
      extEdge d = e ∨ extEdge d.symm = e := by
    have hd (u : G.Dart) (hne : c (f (port u 0)) ≠ c (f (.inl u.fst))) : extEdge u = e :=
      h _ _ (by simpa [across] using spoke_adj f u 0) hne
    by_cases hu : c (f (port d 0)) = c (f (.inl d.fst))
    · exact Or.inr (hd _ (fun a => bad (hu.symm.trans ((pair d).trans a))))
    · exact Or.inl (hd _ hu)
  have inj : Function.Injective extEdge := by
    intro d u hu
    rcases Sym2.eq_iff.mp hu with ⟨a,_⟩ | ⟨a,_⟩
    · exact (port_inj f a).1
    · exact (Sum.inr_ne_inl (f.injective a)).elim
  have old (d : G.Dart) : c (f (.inl d.fst)) = c (f (.inl d.snd)) := by
    by_contra bad
    have witness (u : G.Dart) (hu : c (f (.inl u.fst)) ≠ c (f (.inl u.snd))) :
        ∃ w, extEdge w = e ∧ w.edge = u.edge := by
      rcases crossing u hu with h₁ | h₁
      · exact ⟨u,h₁,rfl⟩
      · exact ⟨u.symm,h₁,u.edge_symm⟩
    obtain ⟨w,hw,hwd⟩ := witness d bad
    apply bad
    refine old_cut br (c := fun x => c (f (.inl x))) d.adj ?_
    intro x y hxy hne
    obtain ⟨v,hv,hve⟩ := witness ⟨(x,y),hxy⟩ hne
    exact hve.symm.trans ((congrArg Dart.edge (inj (hv.trans hw.symm))).trans hwd)
  have incident (d : G.Dart) : c (f (port d 0)) = c (f (.inl d.fst)) := by
    by_contra bad
    have crossing' (u : G.Dart) (hu : c (f (port u 0)) ≠ c (f (.inl u.fst))) : extEdge u = e :=
      h _ _ (by simpa [across] using spoke_adj f u 0) hu
    have diff : c (f (port d.symm 0)) ≠ c (f (.inl d.symm.fst)) :=
      fun a => bad ((pair d).trans (a.trans (old d).symm))
    exact d.symm_ne (inj ((crossing' _ diff).trans (crossing' _ bad).symm))
  intro x y edge
  obtain ⟨u,rfl⟩ := f.surjective x
  rcases u with v | ⟨d,i⟩
  · obtain ⟨d,rfl,rfl⟩ := (old_neighbors f v y).mp edge
    exact (incident d).symm
  · change c (f (port d i)) = c y
    rcases (port_neighbors f d i y).mp edge with rfl | rfl | rfl
    · by_cases z : i = 0
      · subst i
        simpa [across] using incident d
      · rw [across, if_neg z, rim d, rim d.symm, pair d]
    · exact (rim d i).trans (rim d _).symm
    · exact (rim d i).trans (rim d _).symm

private def spoke (d : G.Dart) (i : Fin 5) : (replacement f).edgeSet :=
  ⟨s(f (port d i), f (across d i)), spoke_adj f d i⟩

private noncomputable def rimEdge (d : G.Dart) (i : Fin 5) : (replacement f).edgeSet :=
  ⟨s(f (port d i), f (port d (i+stride d))), rim_adj f d i⟩

private lemma shared (d : G.Dart) {i : Fin 5} (hi : i ≠ 0) :
    spoke f d i = spoke f d.symm i := by
  apply Subtype.ext
  simp only [spoke, across, if_neg hi, Dart.symm_symm]
  exact Sym2.eq_swap

private noncomputable def pick {K : SimpleGraph T} (Q : K.Subgraph) (e : K.edgeSet) : ℕ :=
  if e.val ∈ Q.edgeSet then 1 else 0

private lemma one_incident {K : SimpleGraph T} {Q : K.Subgraph} (hq : Q.IsPerfectMatching)
    (x y u v : T) (a : y ≠ u) (b : y ≠ v) (g : u ≠ v)
    (all : ∀ w, K.Adj x w → w = y ∨ w = u ∨ w = v) :
    (if Q.Adj x y then 1 else 0) + (if Q.Adj x u then 1 else 0) +
      (if Q.Adj x v then 1 else 0) = 1 := by
  obtain ⟨w,hw,hu⟩ := Subgraph.isPerfectMatching_iff.mp hq x
  have iff (z : T) : Q.Adj x z ↔ z = w :=
    ⟨fun h => hu z h, fun h => h.symm ▸ hw⟩
  simp only [iff]
  rcases all w (Q.adj_sub hw) with rfl | rfl | rfl
  · simp [a.symm, b.symm]
  · simp [a, g.symm]
  · simp [b, g]

private lemma equation {Q : (replacement f).Subgraph} (hq : Q.IsPerfectMatching)
    (d : G.Dart) (i : Fin 5) :
    pick Q (spoke f d i) + pick Q (rimEdge f d i) +
      pick Q (rimEdge f d (i - stride d)) = 1 := by
  have diff := (neighbors_distinct d i).2.2
  have prev : Q.Adj (f (port d (i - stride d))) (f (port d i)) ↔
      Q.Adj (f (port d i)) (f (port d (i - stride d))) := Q.adj_comm _ _
  simp only [pick, spoke, rimEdge, Subgraph.mem_edgeSet, sub_add_cancel, prev]
  exact one_incident hq _ _ _ _ (f.injective.ne other) (f.injective.ne other)
    (fun h => diff (port_inj f h).2) (fun w => (port_neighbors f d i w).mp)

private lemma terminal {Q : (replacement f).Subgraph} (hq : Q.IsPerfectMatching)
    (d : G.Dart) :
    (spoke f d 0).val ∈ Q.edgeSet ↔ (spoke f d.symm 0).val ∈ Q.edgeSet := by
  let outer (u : G.Dart) := ∑ j : Fin 5, pick Q (rimEdge f u j)
  let inner (u : G.Dart) := ∑ j ∈ univ.erase (0 : Fin 5), pick Q (spoke f u j)
  have count (u : G.Dart) : pick Q (spoke f u 0) + inner u + 2 * outer u = 5 := by
    have h := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl (fun i _ => equation f hq u i)
    have hshift : (∑ i : Fin 5, pick Q (rimEdge f u (i - stride u))) =
        ∑ i : Fin 5, pick Q (rimEdge f u i) :=
      Equiv.sum_comp (Equiv.subRight (stride u)) (fun i => pick Q (rimEdge f u i))
    rw [sum_add_distrib, sum_add_distrib, hshift, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    dsimp [inner, outer]
    rw [add_sum_erase _ (fun i => pick Q (spoke f u i)) (mem_univ (0 : Fin 5)), two_mul, ← add_assoc]
    exact h
  have same : inner d = inner d.symm := by
    refine sum_congr rfl ?_
    intro j hj
    rw [shared f d (mem_erase.mp hj).1]
  have x := count d
  have y := count d.symm
  rw [same] at x
  unfold pick at x y
  split_ifs at x y <;> first | tauto | omega

/-- For arbitrary subgraphs, keep an old edge if *both* exterior edges occur. -/
private def project (Q : (replacement f).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj x y := ∃ d : G.Dart, d.fst = x ∧ d.snd = y ∧
    (spoke f d 0).val ∈ Q.edgeSet ∧ (spoke f d.symm 0).val ∈ Q.edgeSet
  adj_sub := by
    rintro _ _ ⟨d,rfl,rfl,_,_⟩
    exact d.adj
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    rintro x y ⟨d,rfl,rfl,h₁,h₂⟩
    exact ⟨d.symm,rfl,rfl,h₂,by rw [Dart.symm_symm]; exact h₁⟩

private lemma external_iff (Q : (replacement f).Subgraph) (d : G.Dart) :
    (spoke f d 0).val ∈ Q.edgeSet ↔ Q.Adj (f (.inl d.fst)) (f (port d 0)) := by
  simp [spoke, across, Subgraph.mem_edgeSet, Q.adj_comm (f (port d 0))]

private lemma projects {Q : (replacement f).Subgraph} (hq : Q.IsPerfectMatching)
    (d : G.Dart) : d.edge ∈ (project f Q).edgeSet ↔ (spoke f d 0).val ∈ Q.edgeSet := by
  constructor
  · rintro ⟨e,he,he',ha,_⟩
    have h : e = d := Dart.ext _ _ (Prod.ext he he')
    exact h ▸ ha
  · intro h
    exact ⟨d,rfl,rfl,h,(terminal f hq d).mp h⟩

private lemma project_perfect (Q : (replacement f).Subgraph) (hq : Q.IsPerfectMatching) :
    (project f Q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  obtain ⟨z,hz,hu⟩ := Subgraph.isPerfectMatching_iff.mp hq (f (.inl x))
  obtain ⟨d,rfl,rfl⟩ := (old_neighbors f x z).mp (Q.adj_sub hz)
  refine ⟨d.snd,(projects f hq d).mpr ((external_iff f Q d).mpr hz),?_⟩
  rintro y ⟨e,he,rfl,hw,_⟩
  have h := (external_iff f Q e).mp hw
  rw [he] at h
  exact congrArg (fun u : G.Dart => u.snd) (port_inj f (hu _ h)).1

private lemma orient (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ d : G.Dart, d.edge = e ∧ stride d = 1 ∧ stride d.symm = 2 := by
  obtain ⟨x,y⟩ := e
  let d : G.Dart := ⟨(x,y),he⟩
  rcases strides d with h | ⟨hs,ht⟩
  · exact ⟨d,rfl,h⟩
  · exact ⟨d.symm,d.edge_symm,ht,by rw [Dart.symm_symm]; exact hs⟩

private lemma spoke_weight {Q : (replacement f).Subgraph} (hq : Q.IsPerfectMatching)
    (d : G.Dart) (i : Fin 5) : pick Q (spoke f d i) = pick Q (spoke f d.symm i) := by
  by_cases hi : i = 0
  · subst i
    simp only [pick, terminal f hq d]
  · rw [shared f d hi]

end PetersenReplacement

open PetersenReplacement

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2.H2 := by
  intro V _ _ G _ hc hb
  let n := Fintype.card (Node G)
  let f : Node G ≃ Fin n := Fintype.equivFin _
  refine ⟨n,replacement f,cubic f hc,bridge_free f hb,project f,project_perfect f,?_⟩
  intro e he
  obtain ⟨d,rfl,h₁,h₂⟩ := orient e he
  refine ⟨spoke f d, rimEdge f d, rimEdge f d.symm, ?_⟩
  intro Q hq
  refine ⟨projects f hq d, ?_⟩
  intro i
  constructor
  · have h := equation f hq d i
    rw [h₁] at h
    exact h
  · have h := equation f hq d.symm i
    rw [h₂, ← spoke_weight f hq d i] at h
    exact h

