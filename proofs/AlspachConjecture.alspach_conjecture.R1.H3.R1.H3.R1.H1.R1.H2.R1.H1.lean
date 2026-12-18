import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

theorem squares_then_hams (odd : Odd n) (pairs : ConsecutivePairs n)
    (b q h : ℕ) (total : b+4*q+h = n/2) :
    Realizes (Circulant n (Finset.Icc (b+1) (n/2))) (rep (q*n) 4 + rep h n) := by
  obtain ⟨k,hk⟩ := odd
  have sq := square_blocks (n := n) b q (by omega)
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs total
  rw [← complement_interval _ (by omega)] at tail
  have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (n/2) =
      Finset.Icc (b+1) (n/2) := by ext; simp; omega
  have short : Short n (Finset.Icc (b+1) (n/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (n/2)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hj'
    omega
  exact union ▸ join_jumps (union.symm ▸ short) disj sq tail

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

theorem HamiltonRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (odd : Odd n) (pairs : ConsecutivePairs n)
    (R : HamiltonRow) (ok : R.valid N) (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n) := by
  rcases R with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [valid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [valid,labels,z] at ok sh nd ⊢
    rcases ok with eq|eq|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact distance_two_pair odd pairs a (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem MixedPlan.prefix_graph {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    (fun a ha => a.realizes order odd pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h q₀ h₀ : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (total : w+3*t+4*q+h = n/2) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨z,hz⟩ := odd
  have base := P.prefix_graph ⟨z,hz⟩ pairs order ok (by omega)
  have rest := squares_then_hams ⟨z,hz⟩ pairs b (q-q₀) (h-h₀) (by dsimp [b]; omega)
  let A := Finset.Icc 1 b \ jumps w
  let H := Finset.Icc (b+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have bound (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ b := by
    unfold jumps at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := by intro d hd; have := bound d hd; apply Finset.mem_Icc.mpr; dsimp [b] at this; omega
  have un : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have := bound d hd
      simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : Short n (U \ jumps w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := join_jumps (un.symm ▸ sh) dis base rest
  rw [un,available_graph ⟨z,hz⟩ _ sub] at full
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero] at full ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [← Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert full using 1; ac_rfl

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

theorem MixedPlan.with_triangle_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2)
    (block : TriangleBlock (w+3*s+2) m) : ∃ Q : MixedPlan, Q.Valid 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,?_,nq,nh,?_,qv,hv,?_,?_⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

namespace TwoHams

def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

end TwoHams

/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c4_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 1 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [⟨7,10,8,9⟩],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 1 0 4 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [],
      [⟨7,8⟩, ⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_2_19 : ∃ P : MixedPlan, P.Valid 19 4 1 0 2 := by
  refine ⟨⟨[⟨5,6,8⟩],
      [],
      [⟨7,9⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_3_21 : ∃ P : MixedPlan, P.Valid 21 4 1 0 3 := by
  refine ⟨⟨[⟨5,6,10⟩],
      [],
      [⟨7,9⟩, ⟨8,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 2 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩],
      [⟨9,13,10,12⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨6,7,13⟩],
      [],
      [⟨8,10⟩, ⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_2_25 : ∃ P : MixedPlan, P.Valid 25 4 2 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,10⟩],
      [],
      [⟨9,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_3_27 : ∃ P : MixedPlan, P.Valid 27 4 2 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,12⟩],
      [],
      [⟨9,10⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 3 1 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩],
      [⟨8,16,9,15⟩],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 3 0 4 := by
  refine ⟨⟨[⟨5,12,17⟩, ⟨6,10,16⟩, ⟨7,8,15⟩],
      [],
      [⟨9,11⟩, ⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_2_31 : ∃ P : MixedPlan, P.Valid 31 4 3 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,12⟩],
      [],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_3_33 : ∃ P : MixedPlan, P.Valid 33 4 3 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 4 1 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨6,15,21⟩, ⟨7,13,20⟩, ⟨8,11,19⟩],
      [⟨12,18,14,16⟩],
      [⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 4 0 4 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨6,13,19⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨10,12⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_2_37 : ∃ P : MixedPlan, P.Valid 37 4 4 0 2 := by
  refine ⟨⟨[⟨5,13,18⟩, ⟨6,11,17⟩, ⟨7,9,16⟩, ⟨8,14,15⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_3_39 : ∃ P : MixedPlan, P.Valid 39 4 4 0 3 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩, ⟨11,13,15⟩],
      [],
      [⟨8,9⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 1 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [⟨8,11,9,10⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 1 0 4 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [],
      [⟨8,9⟩, ⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_2_21 : ∃ P : MixedPlan, P.Valid 21 5 1 0 2 := by
  refine ⟨⟨[⟨5,7,9⟩],
      [],
      [⟨8,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_3_23 : ∃ P : MixedPlan, P.Valid 23 5 1 0 3 := by
  refine ⟨⟨[⟨5,7,11⟩],
      [],
      [⟨8,9⟩, ⟨10,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 2 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩],
      [⟨10,14,11,13⟩],
      [⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨7,8,15⟩],
      [],
      [⟨10,12⟩, ⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_2_27 : ∃ P : MixedPlan, P.Valid 27 5 2 0 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,10⟩],
      [],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_3_29 : ∃ P : MixedPlan, P.Valid 29 5 2 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,10,11⟩],
      [],
      [⟨9,13⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 3 1 2 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩],
      [⟨13,17,14,16⟩],
      [⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 3 0 4 := by
  refine ⟨⟨[⟨5,10,15⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨12,13⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_2_33 : ∃ P : MixedPlan, P.Valid 33 5 3 0 2 := by
  refine ⟨⟨[⟨5,11,16⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_3_35 : ∃ P : MixedPlan, P.Valid 35 5 3 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩, ⟨10,11,14⟩],
      [],
      [⟨13,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 4 1 2 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩],
      [⟨10,19,12,17⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 4 0 4 := by
  refine ⟨⟨[⟨5,16,21⟩, ⟨7,11,18⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [],
      [⟨13,14⟩, ⟨15,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_2_39 : ∃ P : MixedPlan, P.Valid 39 5 4 0 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨7,11,18⟩, ⟨8,15,16⟩, ⟨9,13,17⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_3_41 : ∃ P : MixedPlan, P.Valid 41 5 4 0 3 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩, ⟨11,13,17⟩],
      [],
      [⟨9,16⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 5 1 2 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,12,22⟩],
      [⟨11,17,13,15⟩],
      [⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 5 0 4 := by
  refine ⟨⟨[⟨5,19,24⟩, ⟨7,16,23⟩, ⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨14,15⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_2_45 : ∃ P : MixedPlan, P.Valid 45 5 5 0 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨7,14,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩, ⟨11,16,18⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_3_47 : ∃ P : MixedPlan, P.Valid 47 5 5 0 3 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩, ⟨12,16,19⟩],
      [],
      [⟨10,17⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 6 1 2 := by
  refine ⟨⟨[⟨5,24,29⟩, ⟨7,21,28⟩, ⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,12,23⟩],
      [⟨16,22,18,20⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 6 0 4 := by
  refine ⟨⟨[⟨5,22,27⟩, ⟨7,19,26⟩, ⟨8,13,21⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨15,17⟩, ⟨18,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_2_51 : ∃ P : MixedPlan, P.Valid 51 5 6 0 2 := by
  refine ⟨⟨[⟨5,20,25⟩, ⟨7,17,24⟩, ⟨8,15,23⟩, ⟨9,10,19⟩, ⟨11,18,22⟩, ⟨14,16,21⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_3_53 : ∃ P : MixedPlan, P.Valid 53 5 6 0 3 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,11,20⟩, ⟨10,13,23⟩, ⟨14,17,22⟩],
      [],
      [⟨12,19⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short4_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 1 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_1_0_2_19 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_1_0_3_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 2 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_2_0_2_25 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_2_0_3_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 3 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_3_0_2_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_3_0_3_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 4 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_4_0_2_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_4_0_3_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 1 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_1_0_2_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_1_0_3_23 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 2 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_2_0_2_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_2_0_3_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 3 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_3_0_2_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_3_0_3_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 4 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_4_0_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_4_0_3_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 5 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_5_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_5_0_2_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_5_0_3_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 6 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_6_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_6_0_2_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_6_0_3_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 4 ≤ w) (up : w ≤ 5) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
    · exact short4_1 odd pairs q h hh total exc extra
    · exact short4_2 odd pairs q h hh total exc extra
    · exact short4_3 odd pairs q h hh total exc extra
    · exact short4_4 odd pairs q h hh total exc extra
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact short5_1 odd pairs q h hh total exc extra
    · exact short5_2 odd pairs q h hh total exc extra
    · exact short5_3 odd pairs q h hh total exc extra
    · exact short5_4 odd pairs q h hh total exc extra
    · exact short5_5 odd pairs q h hh total exc extra
    · exact short5_6 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix4 -/
section
namespace TwoHams.MixedTable

private def triRow (x : ℕ) : TriangleRow :=
  ⟨(x >>> 16) &&& 255, (x >>> 8) &&& 255, x &&& 255⟩

private def τ (l : List ℕ) : List TriangleRow := l.map triRow

private def hamRow (x : ℕ) : HamiltonRow :=
  ⟨(x >>> 8) &&& 255, x &&& 255⟩

private def η (l : List ℕ) : List HamiltonRow := l.map hamRow

private def prefix4 : ℕ → MixedPlan
  | 0 => ⟨[],[],η [0x0506]⟩
  | 5 => ⟨τ [0x050e13, 0x060c12, 0x070d14, 0x080911, 0x0a0b15],[],η [0x0f10]⟩
  | 6 => ⟨τ [0x050e13, 0x061218, 0x071017, 0x080c14, 0x090d16, 0x0a0b15],[],η [0x0f11]⟩
  | 7 => ⟨τ [0x051116, 0x061319, 0x070d14, 0x080a12, 0x090f18, 0x0b101b, 0x0c0e1a],[],η [0x1517]⟩
  | 8 => ⟨τ [0x05181d, 0x060f15, 0x071219, 0x080b13, 0x09111a, 0x0a141e, 0x0c101c, 0x0d0e1b],[],η [0x1617]⟩
  | 9 => ⟨τ [0x051419, 0x06181e, 0x07151c, 0x08121a, 0x091720, 0x0a111b, 0x0b1621, 0x0c131f, 0x0d101d],[],η [0x0e0f]⟩
  | 10 => ⟨τ [0x051015, 0x061a20, 0x071d24, 0x08171f, 0x090d16, 0x0a1822, 0x0b111c, 0x0c121e, 0x0e1321, 0x0f1423],[],η [0x191b]⟩
  | 11 => ⟨τ [0x051b20, 0x061e24, 0x07181f, 0x08151d, 0x09111a, 0x0a121c, 0x0b0e19, 0x0c1622, 0x0d1421, 0x0f1726, 0x101323],[],η [0x2527]⟩
  | 12 => ⟨τ [0x051b20, 0x061319, 0x07232a, 0x08161e, 0x091c25, 0x0a151f, 0x0b1722, 0x0c1824, 0x0d1a27, 0x0e0f1d, 0x101121, 0x121426],[],η [0x2829]⟩
  | 14 => ⟨τ [0x05171c, 0x061a20, 0x072930, 0x08272f, 0x091821, 0x0a232d, 0x0b141f, 0x0c222e, 0x0d111e, 0x0e1d2b, 0x0f1b2a, 0x101525, 0x121628, 0x13192c],[],η [0x2426]⟩
  | 15 => ⟨τ [0x05292e, 0x06242a, 0x072027, 0x081a22, 0x092831, 0x0a2630, 0x0b212c, 0x0c1f2b, 0x0d111e, 0x0e0f1d, 0x102333, 0x121325, 0x141b2f, 0x15182d, 0x161c32],[],η [0x1719]⟩
  | 16 => ⟨τ [0x051c21, 0x062a30, 0x07181f, 0x08252d, 0x092b34, 0x0a2933, 0x0b1d28, 0x0c202c, 0x0d1926, 0x0e1624, 0x0f2231, 0x101727, 0x111223, 0x131b2e, 0x141e32, 0x151a2f],[],η [0x3536]⟩
  | 18 => ⟨τ [0x050a0f, 0x06292f, 0x072e35, 0x081820, 0x09323b, 0x0b2833, 0x0c1e2a, 0x0d2734, 0x0e1f2d, 0x102c3c, 0x112637, 0x12192b, 0x131d30, 0x142438, 0x15253a, 0x161b31, 0x172239, 0x1a1c36],[],η [0x2123]⟩
  | 19 => ⟨τ [0x052f34, 0x061117, 0x072b32, 0x082830, 0x091d26, 0x0a2731, 0x0b2e39, 0x0c1824, 0x0d1522, 0x0e2937, 0x0f2d3c, 0x102a3a, 0x121a2c, 0x132538, 0x141f33, 0x162036, 0x191c35, 0x1b233e, 0x1e213f],[],η [0x3b3d]⟩
  | 20 => ⟨τ [0x05292e, 0x063238, 0x07252c, 0x082830, 0x090c15, 0x0a353f, 0x0b333e, 0x0d2f3c, 0x0e2331, 0x0f2a39, 0x102434, 0x111c2d, 0x121426, 0x13182b, 0x16273d, 0x172037, 0x191d36, 0x1a213b, 0x1b1f3a, 0x1e2240],[],η [0x4142]⟩
  | 22 => ⟨τ [0x05353a, 0x061c22, 0x071e25, 0x082028, 0x093e47, 0x0a3741, 0x0b2b36, 0x0c1824, 0x0d3340, 0x0e2a38, 0x0f3443, 0x101121, 0x122d3f, 0x132f42, 0x14273b, 0x153146, 0x162339, 0x17263d, 0x192c45, 0x1a2e48, 0x1b2944, 0x1d1f3c],[],η [0x3032]⟩
  | 23 => ⟨τ [0x052d32, 0x06252b, 0x07282f, 0x08424a, 0x094049, 0x0a3e48, 0x0b3c47, 0x0c3a46, 0x0d3845, 0x0e3543, 0x0f1d2c, 0x102434, 0x112031, 0x121c2e, 0x131629, 0x14273b, 0x152a3f, 0x17263d, 0x181e36, 0x191a33, 0x1b304b, 0x1f2241, 0x212344],[],η [0x3739]⟩
  | 24 => ⟨τ [0x053439, 0x06353b, 0x07383f, 0x08242c, 0x09434c, 0x0a2d37, 0x0b3e49, 0x0e3341, 0x0f3c4b, 0x101121, 0x121729, 0x133144, 0x142236, 0x15253a, 0x163046, 0x182840, 0x192e47, 0x1a233d, 0x1b324d, 0x1c2642, 0x1d2b48, 0x1e2745, 0x1f2f4e, 0x202a4a],[],η [0x0c0d]⟩
  | 26 => ⟨τ [0x054146, 0x064e54, 0x07343b, 0x084b53, 0x094952, 0x0a3842, 0x0b2b36, 0x0c313d, 0x0d1623, 0x0e2533, 0x0f2d3c, 0x101222, 0x112f40, 0x13394c, 0x14263a, 0x15293e, 0x171e35, 0x18273f, 0x192a43, 0x1a3751, 0x1b2c47, 0x1c2844, 0x1d324f, 0x1f2e4d, 0x203050, 0x212445],[],η [0x484a]⟩
  | 27 => ⟨τ [0x054d52, 0x063e44, 0x073b42, 0x083840, 0x09434c, 0x0a4953, 0x0b2c37, 0x0c2d39, 0x0d4855, 0x0e4654, 0x0f303f, 0x104151, 0x111e2f, 0x122133, 0x133245, 0x141d31, 0x15364b, 0x163a50, 0x17253c, 0x181c34, 0x1a233d, 0x1f2b4a, 0x202747, 0x223557, 0x242a4e, 0x26294f, 0x282e56],[],η [0x191b]⟩
  | 28 => ⟨τ [0x05464b, 0x064248, 0x07080f, 0x090a13, 0x0b3f4a, 0x0c3743, 0x0d404d, 0x0e3b49, 0x104151, 0x111b2c, 0x123244, 0x14293d, 0x153045, 0x16384e, 0x17354c, 0x183e56, 0x193c55, 0x1a1f39, 0x1c334f, 0x1d3653, 0x1e3a58, 0x222e50, 0x232447, 0x252f54, 0x26345a, 0x272b52, 0x283159, 0x2a2d57],[],η [0x2021]⟩
  | 30 => ⟨τ [0x05474c, 0x061218, 0x074d54, 0x080c14, 0x092e37, 0x0a303a, 0x0b4b56, 0x0d3542, 0x0e4553, 0x0f3443, 0x103646, 0x113849, 0x133f52, 0x151c31, 0x16445a, 0x173950, 0x194059, 0x1a3e58, 0x1b415c, 0x1d324f, 0x1e1f3d, 0x202a4a, 0x212748, 0x223b5d, 0x233c5f, 0x242d51, 0x25294e, 0x262f55, 0x28335b, 0x2b2c57],[],η [0x5e60]⟩
  | 31 => ⟨τ [0x053d42, 0x063f45, 0x071c23, 0x08434b, 0x09323b, 0x0a555f, 0x0b4954, 0x0c525e, 0x0d505d, 0x0e2230, 0x0f4a59, 0x104757, 0x113344, 0x122a3c, 0x133548, 0x144c60, 0x152b40, 0x16384e, 0x17182f, 0x192d46, 0x1a3953, 0x1b1f3a, 0x1d3e5b, 0x1e314f, 0x203656, 0x214162, 0x243458, 0x25375c, 0x26274d, 0x282951, 0x2c2e5a],[],η [0x6163]⟩
  | 32 => ⟨τ [0x055f64, 0x06393f, 0x073037, 0x083b43, 0x092f38, 0x0a343e, 0x0b5762, 0x0c5561, 0x0d5360, 0x0e505e, 0x0f4d5c, 0x104a5a, 0x114758, 0x124052, 0x133c4f, 0x143d51, 0x15485d, 0x16455b, 0x172b42, 0x181e36, 0x191c35, 0x1a2c46, 0x1b2641, 0x1d2744, 0x1f3a59, 0x202e4e, 0x213354, 0x222a4c, 0x23284b, 0x242549, 0x292d56, 0x313263],[],η [0x6566]⟩
  | 34 => ⟨τ [0x05595e, 0x065f65, 0x075d64, 0x080d15, 0x093942, 0x0a5862, 0x0b121d, 0x0c4a56, 0x0e4553, 0x0f1a29, 0x105060, 0x114b5c, 0x13485b, 0x145266, 0x16364c, 0x172c43, 0x18374f, 0x192e47, 0x1b3f5a, 0x1c314d, 0x1e304e, 0x1f3251, 0x203454, 0x214667, 0x223557, 0x234063, 0x242549, 0x26446a, 0x273a61, 0x284169, 0x2a2b55, 0x2d3b68, 0x2f3d6c, 0x33386b],[],η [0x3c3e]⟩
  | 35 => ⟨τ [0x054e53, 0x064248, 0x07383f, 0x083e46, 0x09565f, 0x0a101a, 0x0b4a55, 0x0c5d69, 0x0d5b68, 0x0e5765, 0x0f2332, 0x11596a, 0x12394b, 0x13475a, 0x142c40, 0x152e43, 0x16374d, 0x173d54, 0x18445c, 0x191c35, 0x1b516c, 0x1d526f, 0x1e506e, 0x1f4c6b, 0x202141, 0x222749, 0x243a5e, 0x252a4f, 0x263c62, 0x28456d, 0x292f58, 0x2b3b66, 0x2d3360, 0x303464, 0x313667],[],η [0x6163]⟩
  | 36 => ⟨τ [0x054146, 0x063c42, 0x07484f, 0x08252d, 0x092730, 0x0a343e, 0x0b636e, 0x0c616d, 0x0d5f6c, 0x0e5c6a, 0x0f5968, 0x105666, 0x115364, 0x125062, 0x134d60, 0x14384c, 0x154055, 0x16354b, 0x172239, 0x18455d, 0x194e67, 0x1a3d57, 0x1b2f4a, 0x1c3f5b, 0x1d3754, 0x1e2644, 0x1f5170, 0x202949, 0x213152, 0x233b5e, 0x24476b, 0x28325a, 0x2a2e58, 0x2b3a65, 0x2c436f, 0x333669],[],η [0x7172]⟩
  | 38 => ⟨τ [0x053a3f, 0x06363c, 0x07676e, 0x086c74, 0x093b44, 0x0a4852, 0x0b6671, 0x0c636f, 0x0d4c59, 0x0e6472, 0x0f4554, 0x106878, 0x114657, 0x124355, 0x13586b, 0x145c70, 0x15354a, 0x16374d, 0x17566d, 0x185d75, 0x195069, 0x1a314b, 0x1b405b, 0x1c4e6a, 0x1d3451, 0x1e1f3d, 0x202141, 0x223e60, 0x234265, 0x252e53, 0x27385f, 0x284f77, 0x293962, 0x2a305a, 0x2b335e, 0x2c4773, 0x2d4976, 0x2f3261],[],η [0x2426]⟩
  | 39 => ⟨τ [0x053a3f, 0x06464c, 0x073b42, 0x081b23, 0x097079, 0x0a636d, 0x0b6c77, 0x0c3e4a, 0x0d6875, 0x0e6573, 0x0f6271, 0x105f6f, 0x11495a, 0x12596b, 0x135669, 0x145367, 0x155166, 0x164e64, 0x173950, 0x18526a, 0x194861, 0x1a3d57, 0x1c203c, 0x1d3855, 0x1e2d4b, 0x1f4160, 0x212c4d, 0x222547, 0x243054, 0x26355b, 0x273158, 0x28345c, 0x294f78, 0x2a446e, 0x2b335e, 0x2e2f5d, 0x324072, 0x36457b, 0x37437a],[],η [0x7476]⟩
  | 40 => ⟨τ [0x053035, 0x06767c, 0x076067, 0x084d55, 0x09424b, 0x0a535d, 0x0b6f7a, 0x0c6d79, 0x0d6673, 0x0e6270, 0x0f6574, 0x105464, 0x115263, 0x125c6e, 0x13596c, 0x14566a, 0x15687d, 0x162d43, 0x174a61, 0x182f47, 0x19243d, 0x1a5771, 0x1b3651, 0x1c3c58, 0x1d2946, 0x1e314f, 0x1f5f7e, 0x202545, 0x213a5b, 0x222a4c, 0x232b4e, 0x26385e, 0x27335a, 0x285078, 0x2c3f6b, 0x2e3b69, 0x324072, 0x344175, 0x37447b, 0x393e77],[],η [0x4849]⟩
  | 42 => ⟨τ [0x05666b, 0x06444a, 0x07636a, 0x08323a, 0x09525b, 0x0a747e, 0x0b7681, 0x0c3d49, 0x0d3845, 0x0e6d7b, 0x0f1b2a, 0x106575, 0x115d6e, 0x126072, 0x133e51, 0x14283c, 0x15182d, 0x16596f, 0x17344b, 0x194f68, 0x1a4761, 0x1c3955, 0x1d5a77, 0x1e5c7a, 0x1f4d6c, 0x205f7f, 0x215778, 0x223153, 0x235073, 0x245e82, 0x253f64, 0x264167, 0x27567d, 0x294069, 0x2b5883, 0x2c5480, 0x2e4371, 0x2f3362, 0x304c7c, 0x353b70, 0x364e84, 0x374279],[],η [0x4648]⟩
  | 43 => ⟨τ [0x055257, 0x06494f, 0x07151c, 0x083b43, 0x093942, 0x0a616b, 0x0b7883, 0x0c7682, 0x0d515e, 0x0e717f, 0x0f6e7d, 0x107787, 0x116879, 0x122d3f, 0x136275, 0x145f73, 0x167086, 0x17586f, 0x183d55, 0x19536c, 0x1a4d67, 0x1b334e, 0x1d506d, 0x1e4c6a, 0x1f5b7a, 0x204565, 0x214869, 0x224163, 0x23597c, 0x243c60, 0x25355a, 0x263056, 0x285c84, 0x2a4a74, 0x2b4772, 0x2c3864, 0x2e2f5d, 0x315485, 0x323466, 0x364b81, 0x37447b, 0x3a4680, 0x3e407e],[],η [0x2729]⟩
  | 44 => ⟨τ [0x055f64, 0x064d53, 0x07484f, 0x083b43, 0x09424b, 0x0a7d87, 0x0b7b86, 0x0c7985, 0x0d7784, 0x0e7482, 0x0f7180, 0x106e7e, 0x116b7c, 0x12687a, 0x136578, 0x146276, 0x156075, 0x165d73, 0x175b72, 0x18576f, 0x195069, 0x1a3a54, 0x1b516c, 0x1c3e5a, 0x1d4a67, 0x1e405e, 0x1f2746, 0x204161, 0x21496a, 0x223456, 0x233255, 0x24284c, 0x25294e, 0x262c52, 0x2a2f59, 0x2b315c, 0x2d3966, 0x2e3563, 0x305888, 0x333d70, 0x36376d, 0x38477f, 0x3c4581, 0x3f4483],[],η [0x898a]⟩
  | 46 => ⟨τ [0x05292e, 0x068288, 0x07373e, 0x082c34, 0x096972, 0x0a0c16, 0x0b535e, 0x0d626f, 0x0e7f8d, 0x0f6d7c, 0x105c6c, 0x117e8f, 0x12596b, 0x136477, 0x143549, 0x156e83, 0x175a71, 0x186078, 0x195770, 0x1a4d67, 0x1b445f, 0x1c304c, 0x1d2a47, 0x1e5876, 0x1f5b7a, 0x202646, 0x215273, 0x224163, 0x232d50, 0x246185, 0x25668b, 0x275d84, 0x285179, 0x2b6590, 0x2f4574, 0x315586, 0x324b7d, 0x335689, 0x363f75, 0x384f87, 0x394881, 0x3a548e, 0x3b407b, 0x3c4e8a, 0x3d4380, 0x424a8c],[],η [0x686a]⟩
  | 47 => ⟨τ [0x05393e, 0x06797f, 0x071a21, 0x08646c, 0x09444d, 0x0a4c56, 0x0b4a55, 0x0c828e, 0x0d808d, 0x0e6270, 0x0f7a89, 0x107787, 0x117485, 0x127183, 0x135c6f, 0x14596d, 0x15697e, 0x163046, 0x173c53, 0x18425a, 0x195f78, 0x1b607b, 0x1c4e6a, 0x1d2b48, 0x1e6e8c, 0x1f3857, 0x206b8b, 0x222345, 0x244165, 0x256388, 0x265076, 0x274b72, 0x282951, 0x2a2e58, 0x2c6793, 0x2d5481, 0x2f6190, 0x315e8f, 0x325284, 0x334073, 0x34497d, 0x355d92, 0x365b91, 0x374f86, 0x3a3b75, 0x3d3f7c, 0x43478a],[],η [0x6668]⟩
  | 50 => ⟨τ [0x05676c, 0x06656b, 0x079299, 0x081b23, 0x09434c, 0x0a5f69, 0x0b1924, 0x0c5c68, 0x0d7d8a, 0x0e5361, 0x0f6372, 0x108696, 0x111526, 0x126f81, 0x137b8e, 0x148397, 0x16798f, 0x17849b, 0x187088, 0x1a607a, 0x1c6682, 0x1d627f, 0x1e5573, 0x1f6e8d, 0x207898, 0x215677, 0x223254, 0x255b80, 0x272950, 0x283058, 0x2a527c, 0x2b6a95, 0x2c2d59, 0x2e2f5d, 0x313364, 0x344a7e, 0x35578c, 0x36376d, 0x383971, 0x3a3b75, 0x3c5e9a, 0x3d4e8b, 0x3e4b89, 0x3f5190, 0x404787, 0x414485, 0x425a9c, 0x454f94, 0x464d93, 0x484991],[],η [0x7476]⟩
  | 51 => ⟨τ [0x05565b, 0x06575d, 0x07555c, 0x085159, 0x09949d, 0x0a929c, 0x0b909b, 0x0c8e9a, 0x0d8c99, 0x0e8997, 0x0f8695, 0x108393, 0x118091, 0x127d8f, 0x137a8d, 0x14162a, 0x154b60, 0x17485f, 0x18465e, 0x196b84, 0x1a6882, 0x1b6681, 0x1c4561, 0x1d4f6c, 0x1e2c4a, 0x1f5a79, 0x204767, 0x216a8b, 0x226587, 0x236285, 0x246488, 0x25294e, 0x265076, 0x273c63, 0x284169, 0x2b4d78, 0x2d527f, 0x2e4977, 0x2f709f, 0x306e9e, 0x314374, 0x324c7e, 0x333f72, 0x343d71, 0x35386d, 0x36396f, 0x37538a, 0x3a427c, 0x3b407b, 0x3e5896, 0x445498],[],η [0x7375]⟩
  | 54 => ⟨τ [0x05a3a8, 0x065157, 0x079fa6, 0x08464e, 0x099ba4, 0x0a939d, 0x0b95a0, 0x0c929e, 0x0d8f9c, 0x0e8c9a, 0x0f8a99, 0x108898, 0x118596, 0x125264, 0x135669, 0x147d91, 0x154c61, 0x164a60, 0x178ba2, 0x184b63, 0x197089, 0x1a87a1, 0x1b6b86, 0x1c425e, 0x1d4865, 0x1e5876, 0x1f5c7b, 0x205f7f, 0x216f90, 0x227294, 0x23597c, 0x243e62, 0x2582a7, 0x265a80, 0x274067, 0x28456d, 0x29436c, 0x2a4f79, 0x2b3b66, 0x2c5581, 0x2d416e, 0x2e4775, 0x2f4978, 0x305383, 0x314d7e, 0x3273a5, 0x335b8e, 0x345084, 0x353c71, 0x36447a, 0x373d74, 0x383f77, 0x39548d, 0x3a5d97],[],η [0x686a]⟩
  | 58 => ⟨τ [0x059ea3, 0x06a0a6, 0x07abb2, 0x08a9b1, 0x098e97, 0x0a434d, 0x0b727d, 0x0c3f4b, 0x0d929f, 0x0e6674, 0x0f9baa, 0x10a4b4, 0x115f70, 0x128799, 0x13677a, 0x146e82, 0x15495e, 0x164258, 0x174a61, 0x188aa2, 0x194c65, 0x1a405a, 0x1b819c, 0x1c5975, 0x1d8fac, 0x1e91af, 0x1f7998, 0x204464, 0x214768, 0x227b9d, 0x236d90, 0x245276, 0x256085, 0x26456b, 0x276f96, 0x287fa7, 0x29416a, 0x2a86b0, 0x2b4873, 0x2c7ca8, 0x2d517e, 0x2e6c9a, 0x2f5483, 0x305d8d, 0x314677, 0x326294, 0x3380b3, 0x345084, 0x3578ad, 0x36568c, 0x375c93, 0x38538b, 0x394f88, 0x3a5b95, 0x3b4e89, 0x3c69a5, 0x3d71ae, 0x3e63a1],[],η [0x5557]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded4 (t : ℕ) (enough : t=0 ∨ 2*4-4<t) (small : ¬ grows 4 t) : Base 4 t := by
  have list : t=0 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=50 ∨ t=51 ∨ t=54 ∨ t=58 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix4 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

/- MixedPrefix5 -/
section
namespace TwoHams.MixedTable

private def prefix5 : ℕ → MixedPlan
  | 0 => ⟨[],[],η [0x0507]⟩
  | 7 => ⟨τ [0x051318, 0x070e15, 0x080f17, 0x09121b, 0x0a101a, 0x0b111c, 0x0c0d19],[],η [0x1416]⟩
  | 8 => ⟨τ [0x051419, 0x070f16, 0x08131b, 0x09151e, 0x0a121c, 0x0b0c17, 0x0d101d, 0x0e111f],[],η [0x181a]⟩
  | 9 => ⟨τ [0x05151a, 0x071219, 0x08171f, 0x09131c, 0x0a1620, 0x0b0d18, 0x0c0f1b, 0x0e1422, 0x101121],[],η [0x1d1e]⟩
  | 10 => ⟨τ [0x051419, 0x071d24, 0x081a22, 0x09151e, 0x0a1b25, 0x0b1823, 0x0c131f, 0x0d0f1c, 0x0e1220, 0x101121],[],η [0x1617]⟩
  | 11 => ⟨τ [0x051a1f, 0x07151c, 0x081e26, 0x091b24, 0x0a131d, 0x0b0d18, 0x0c1925, 0x0e1422, 0x0f1120, 0x101727, 0x121628],[],η [0x2123]⟩
  | 12 => ⟨τ [0x052328, 0x071d24, 0x08161e, 0x09212a, 0x0a1c26, 0x0b141f, 0x0c1b27, 0x0d1825, 0x0e1220, 0x0f1322, 0x101929, 0x111a2b],[],η [0x1517]⟩
  | 13 => ⟨τ [0x052126, 0x071219, 0x08232b, 0x092029, 0x0a151f, 0x0b111c, 0x0c1622, 0x0d1b28, 0x0e1e2c, 0x0f1827, 0x101d2d, 0x13172a, 0x141a2e],[],η [0x2425]⟩
  | 14 => ⟨τ [0x052c31, 0x072930, 0x082028, 0x091c25, 0x0a1d27, 0x0b232e, 0x0c131f, 0x0d111e, 0x0e1826, 0x0f1b2a, 0x101424, 0x12192b, 0x151a2f, 0x16172d],[],η [0x2122]⟩
  | 16 => ⟨τ [0x051f24, 0x071c23, 0x082d35, 0x092b34, 0x0a2c36, 0x0b2833, 0x0c1925, 0x0d2a37, 0x0e1826, 0x0f2231, 0x101727, 0x112132, 0x121d2f, 0x131629, 0x141a2e, 0x151b30],[],η [0x1e20]⟩
  | 17 => ⟨τ [0x053439, 0x071e25, 0x083038, 0x091f28, 0x0a2d37, 0x0b1c27, 0x0c2e3a, 0x0d2936, 0x0e2432, 0x0f1726, 0x101a2a, 0x111b2c, 0x122133, 0x13182b, 0x141d31, 0x152035, 0x16192f],[],η [0x2223]⟩
  | 18 => ⟨τ [0x05373c, 0x071b22, 0x08333b, 0x091f28, 0x0a1c26, 0x0b2f3a, 0x0c2c38, 0x0d2330, 0x0e2735, 0x0f2a39, 0x102131, 0x111829, 0x122b3d, 0x131a2d, 0x141e32, 0x15192e, 0x162036, 0x171d34],[],η [0x2425]⟩
  | 20 => ⟨τ [0x052328, 0x072229, 0x082a32, 0x091d26, 0x0a3741, 0x0b202b, 0x0c3642, 0x0d2e3b, 0x0e3543, 0x0f303f, 0x102d3d, 0x112f40, 0x122c3e, 0x13273a, 0x142539, 0x151f34, 0x161b31, 0x172138, 0x18243c, 0x191a33],[],η [0x1c1e]⟩
  | 21 => ⟨τ [0x05383d, 0x072027, 0x083b43, 0x09232c, 0x0a3741, 0x0b1f2a, 0x0c2430, 0x0d313e, 0x0e3442, 0x0f2635, 0x101e2e, 0x112839, 0x122133, 0x132d40, 0x141b2f, 0x151d32, 0x16293f, 0x17253c, 0x18223a, 0x192b44, 0x1a1c36],[],η [0x4546]⟩
  | 22 => ⟨τ [0x051c21, 0x071f26, 0x08272f, 0x09242d, 0x0a3640, 0x0b3a45, 0x0c3c48, 0x0d303d, 0x0e2b39, 0x0f3746, 0x103343, 0x112e3f, 0x122032, 0x133144, 0x143549, 0x15293e, 0x16253b, 0x171d34, 0x182a42, 0x192841, 0x1a1e38, 0x1b2c47],[],η [0x2223]⟩
  | 24 => ⟨τ [0x053d42, 0x07242b, 0x081e26, 0x093b44, 0x0a202a, 0x0b212c, 0x0c222e, 0x0d3e4b, 0x0e3c4a, 0x0f3948, 0x102535, 0x113647, 0x12283a, 0x133346, 0x142337, 0x151f34, 0x16293f, 0x17384f, 0x182d45, 0x192740, 0x1a2f49, 0x1b314c, 0x1c324e, 0x1d304d],[],η [0x4143]⟩
  | 25 => ⟨τ [0x054d52, 0x074a51, 0x084850, 0x09464f, 0x0a2933, 0x0b2b36, 0x0c3f4b, 0x0d2532, 0x0e2735, 0x0f2a39, 0x103e4e, 0x112f40, 0x123749, 0x133043, 0x14384c, 0x151f34, 0x163147, 0x172e45, 0x18233b, 0x19213a, 0x1a223c, 0x1b2641, 0x1c2844, 0x1d203d, 0x1e2442],[],η [0x2c2d]⟩
  | 26 => ⟨τ [0x052328, 0x074d54, 0x084b53, 0x094952, 0x0a4751, 0x0b414c, 0x0c2e3a, 0x0d222f, 0x0e3c4a, 0x0f3948, 0x102737, 0x113445, 0x122b3d, 0x132538, 0x142c40, 0x152136, 0x16293f, 0x173e55, 0x182a42, 0x192d46, 0x1a354f, 0x1b203b, 0x1c324e, 0x1d3350, 0x1e2644, 0x1f2443],[],η [0x3031]⟩
  | 28 => ⟨τ [0x054f54, 0x075158, 0x082a32, 0x094c55, 0x0a2e38, 0x0b3f4a, 0x0c424e, 0x0d2c39, 0x0e2d3b, 0x0f2b3a, 0x103040, 0x112233, 0x124557, 0x132336, 0x14465a, 0x153e53, 0x16354b, 0x173148, 0x182941, 0x19243d, 0x1a3c56, 0x1b3752, 0x1c3450, 0x1d2643, 0x1e2f4d, 0x1f2544, 0x202747, 0x212849],[],η [0x595b]⟩
  | 29 => ⟨τ [0x052429, 0x07272e, 0x08545c, 0x092831, 0x0a232d, 0x0b4d58, 0x0c4b57, 0x0d4855, 0x0e2b39, 0x0f4251, 0x102c3c, 0x112536, 0x12384a, 0x134356, 0x142a3e, 0x153b50, 0x163349, 0x173047, 0x183a52, 0x19354e, 0x1a405a, 0x1b344f, 0x1c415d, 0x1d2f4c, 0x1e3d5b, 0x1f3f5e, 0x202646, 0x213253, 0x223759],[],η [0x4445]⟩
  | 30 => ⟨τ [0x052c31, 0x072d34, 0x08575f, 0x09555e, 0x0a2630, 0x0b323d, 0x0c3541, 0x0d4b58, 0x0e3a48, 0x0f3342, 0x102e3e, 0x115061, 0x122436, 0x134d60, 0x143f53, 0x15394e, 0x16455b, 0x173b52, 0x183c54, 0x19445d, 0x1a3751, 0x1b2843, 0x1c405c, 0x1d2a47, 0x1e3856, 0x1f2b4a, 0x202f4f, 0x212546, 0x222749, 0x23294c],[],η [0x595a]⟩
  | 32 => ⟨τ [0x055257, 0x07373e, 0x08262e, 0x09434c, 0x0a5963, 0x0b5661, 0x0c5460, 0x0d2835, 0x0e2f3d, 0x0f2938, 0x104d5d, 0x112b3c, 0x123446, 0x13495c, 0x144b5f, 0x154055, 0x163248, 0x173a51, 0x184a62, 0x192c45, 0x1a2a44, 0x1b2742, 0x1c3f5b, 0x1d3653, 0x1e304e, 0x1f3150, 0x204767, 0x21395a, 0x222d4f, 0x233b5e, 0x244165, 0x253358],[],η [0x6466]⟩
  | 33 => ⟨τ [0x052b30, 0x076269, 0x082f37, 0x095e67, 0x0a5c66, 0x0b5964, 0x0c5763, 0x0d5461, 0x0e3442, 0x0f3645, 0x103141, 0x11495a, 0x124658, 0x13394c, 0x142a3e, 0x153d52, 0x164056, 0x173a51, 0x18273f, 0x194760, 0x1a4b65, 0x1b445f, 0x1c2c48, 0x1d3855, 0x1e3553, 0x1f3c5b, 0x204a6a, 0x212e4f, 0x223b5d, 0x232d50, 0x24294d, 0x254368, 0x26284e],[],η [0x3233]⟩
  | 34 => ⟨τ [0x052c31, 0x075158, 0x08636b, 0x09555e, 0x0a2a34, 0x0b2833, 0x0c5965, 0x0d5764, 0x0e2b39, 0x0f2938, 0x103a4a, 0x114f60, 0x123e50, 0x135669, 0x14495d, 0x15475c, 0x162e44, 0x17364d, 0x182d45, 0x19415a, 0x1a324c, 0x1b526d, 0x1c2f4b, 0x1d3754, 0x1e4e6c, 0x1f405f, 0x204868, 0x214667, 0x223f61, 0x233053, 0x244266, 0x253d62, 0x26355b, 0x27436a],[],η [0x3b3c]⟩
  | 36 => ⟨τ [0x055a5f, 0x072d34, 0x085961, 0x092e37, 0x0a646e, 0x0b2b36, 0x0c4551, 0x0d3340, 0x0e313f, 0x0f5867, 0x102c3c, 0x115465, 0x125668, 0x132f42, 0x145b6f, 0x153d52, 0x16576d, 0x175c73, 0x18465e, 0x194a63, 0x1a4862, 0x1b3853, 0x1c4e6a, 0x1d304d, 0x1e3250, 0x1f3e5d, 0x203555, 0x212a4b, 0x224769, 0x234f72, 0x244c70, 0x254166, 0x263a60, 0x27446b, 0x284971, 0x29436c],[],η [0x393b]⟩
  | 37 => ⟨τ [0x055a5f, 0x07686f, 0x08373f, 0x09333c, 0x0a2e38, 0x0b5e69, 0x0c6773, 0x0d3e4b, 0x0e5563, 0x0f3443, 0x103a4a, 0x112f40, 0x123042, 0x13586b, 0x146074, 0x15475c, 0x162b41, 0x17536a, 0x182c44, 0x193952, 0x1a3d57, 0x1b4661, 0x1c4965, 0x1d4562, 0x1e4866, 0x1f5170, 0x203656, 0x214d6e, 0x225476, 0x232d50, 0x244e72, 0x254c71, 0x264f75, 0x273259, 0x28355d, 0x293b64, 0x2a315b],[],η [0x6c6d]⟩
  | 38 => ⟨τ [0x057479, 0x077178, 0x086f77, 0x09424b, 0x0a6b75, 0x0b313c, 0x0c6672, 0x0d606d, 0x0e4553, 0x0f5d6c, 0x103343, 0x115869, 0x125567, 0x135265, 0x145064, 0x15374c, 0x164d63, 0x172d44, 0x182f47, 0x195a73, 0x1a304a, 0x1b3b56, 0x1c324e, 0x1d2c49, 0x1e3654, 0x1f4f6e, 0x203959, 0x214162, 0x22486a, 0x233e61, 0x243a5e, 0x255176, 0x26355b, 0x27385f, 0x28345c, 0x292e57, 0x2a4670, 0x2b3d68],[],η [0x3f40]⟩
  | 40 => ⟨τ [0x054247, 0x074c53, 0x08757d, 0x093b44, 0x0a717b, 0x0b6c77, 0x0c3c48, 0x0d6d7a, 0x0e6b79, 0x0f2f3e, 0x106676, 0x116e7f, 0x123143, 0x13374a, 0x143549, 0x155a6f, 0x16546a, 0x17384f, 0x184d65, 0x195069, 0x1a4660, 0x1b5873, 0x1c5672, 0x1d4b68, 0x1e4563, 0x1f5574, 0x205c7c, 0x213a5b, 0x224e70, 0x232e51, 0x244064, 0x25597e, 0x265278, 0x273057, 0x283961, 0x29345d, 0x2a3d67, 0x2b335e, 0x2c3662, 0x2d325f],[],η [0x3f41]⟩
  | 41 => ⟨τ [0x053338, 0x07747b, 0x08767e, 0x096f78, 0x0a3c46, 0x0b3641, 0x0c6975, 0x0d6c79, 0x0e717f, 0x0f5362, 0x107282, 0x116b7c, 0x124e60, 0x136d80, 0x145468, 0x154a5f, 0x163a50, 0x173f56, 0x184c64, 0x194059, 0x1a3751, 0x1b4863, 0x1c617d, 0x1d324f, 0x1e4967, 0x1f5877, 0x203d5d, 0x213152, 0x223557, 0x234b6e, 0x244266, 0x25395e, 0x262f55, 0x275a81, 0x28345c, 0x294770, 0x2a3b65, 0x2b305b, 0x2c3e6a, 0x2d4d7a, 0x2e4573],[],η [0x4344]⟩
  | 42 => ⟨τ [0x058085, 0x077279, 0x08373f, 0x094750, 0x0a757f, 0x0b6974, 0x0c5c68, 0x0d6d7a, 0x0e6e7c, 0x0f3b4a, 0x106b7b, 0x114152, 0x123c4e, 0x136578, 0x144357, 0x156176, 0x16495f, 0x176c83, 0x18344c, 0x193d56, 0x1a4d67, 0x1b6681, 0x1c3854, 0x1d405d, 0x1e6482, 0x1f4463, 0x204f6f, 0x213253, 0x223e60, 0x233659, 0x245a7e, 0x253055, 0x264b71, 0x273158, 0x28426a, 0x295b84, 0x2a4670, 0x2b335e, 0x2c517d, 0x2d3562, 0x2e4573, 0x2f4877],[],η [0x393a]⟩
  | 44 => ⟨τ [0x054e53, 0x073d44, 0x08737b, 0x093a43, 0x0a757f, 0x0b3b46, 0x0c3440, 0x0d7481, 0x0e7a88, 0x0f7786, 0x105d6d, 0x11394a, 0x123648, 0x13596c, 0x143549, 0x156378, 0x165c72, 0x174f66, 0x184c64, 0x19718a, 0x1a415b, 0x1b708b, 0x1c6b87, 0x1d607d, 0x1e6583, 0x1f6a89, 0x204262, 0x213354, 0x225e80, 0x233e61, 0x244b6f, 0x25577c, 0x263258, 0x27385f, 0x285a82, 0x29456e, 0x2a3f69, 0x2b3c67, 0x2c4d79, 0x2d517e, 0x2e5684, 0x2f4776, 0x305585, 0x313768],[],η [0x5052]⟩
  | 45 => ⟨τ [0x055257, 0x07868d, 0x088088, 0x09828b, 0x0a414b, 0x0b7f8a, 0x0c434f, 0x0d7885, 0x0e3846, 0x0f7281, 0x107787, 0x116d7e, 0x124759, 0x13677a, 0x145064, 0x154d62, 0x16657b, 0x175168, 0x18748c, 0x19354e, 0x1a637d, 0x1b3a55, 0x1c405c, 0x1d3b58, 0x1e4866, 0x1f5d7c, 0x203656, 0x215475, 0x224c6e, 0x235376, 0x246a8e, 0x255e83, 0x26345a, 0x274970, 0x283961, 0x295b84, 0x2a5f89, 0x2b446f, 0x2c4571, 0x2d3360, 0x2e3d6b, 0x2f4a79, 0x303c6c, 0x314273, 0x323769],[],η [0x3e3f]⟩
  | 46 => ⟨τ [0x058c91, 0x07383f, 0x08363e, 0x094049, 0x0a717b, 0x0b6873, 0x0c3a46, 0x0d3d4a, 0x0e7886, 0x0f7281, 0x107787, 0x113c4d, 0x126d7f, 0x136a7d, 0x144c60, 0x156b80, 0x16586e, 0x173950, 0x186c84, 0x19758e, 0x1a3b55, 0x1b425d, 0x1c4b67, 0x1d4764, 0x1e4563, 0x1f5170, 0x206989, 0x214465, 0x225476, 0x234366, 0x245f83, 0x25375c, 0x265379, 0x27486f, 0x28527a, 0x295982, 0x2a345e, 0x2b628d, 0x2c3561, 0x2d4f7c, 0x2e5785, 0x2f5b8a, 0x304e7e, 0x315a8b, 0x325688, 0x334174],[],η [0x8f90]⟩
  | 48 => ⟨τ [0x05888d, 0x075259, 0x08575f, 0x098b94, 0x0a8993, 0x0b8691, 0x0c808c, 0x0d818e, 0x0e4c5a, 0x0f7b8a, 0x103949, 0x117687, 0x123d4f, 0x138396, 0x146e82, 0x157085, 0x16697f, 0x17455c, 0x183850, 0x197c95, 0x1a415b, 0x1b748f, 0x1c4460, 0x1d4e6b, 0x1e4361, 0x1f3655, 0x206484, 0x215d7e, 0x224d6f, 0x233f62, 0x245175, 0x25587d, 0x26466c, 0x27537a, 0x284a72, 0x293a63, 0x2a6690, 0x2b3c67, 0x2c4773, 0x2d3b68, 0x2e4b79, 0x2f3e6d, 0x304878, 0x314071, 0x326597, 0x33376a, 0x345e92, 0x354277],[],η [0x5456]⟩
  | 49 => ⟨τ [0x05454a, 0x075960, 0x083c44, 0x098089, 0x0a505a, 0x0b7b86, 0x0c8894, 0x0d5f6c, 0x0e404e, 0x0f7d8c, 0x108797, 0x117384, 0x125d6f, 0x138598, 0x145367, 0x15768b, 0x167a90, 0x176b82, 0x183f57, 0x19516a, 0x1a3852, 0x1b3954, 0x1c4c68, 0x1d3e5b, 0x1e708e, 0x1f7796, 0x207999, 0x213d5e, 0x224163, 0x234265, 0x244d71, 0x25375c, 0x263b61, 0x27668d, 0x286991, 0x294972, 0x2a557f, 0x2b5883, 0x2c6e9a, 0x2d628f, 0x2e4674, 0x2f4f7e, 0x304878, 0x316495, 0x324375, 0x333a6d, 0x34568a, 0x35477c, 0x364b81],[],η [0x9293]⟩
  | 50 => ⟨τ [0x055a5f, 0x077f86, 0x08939b, 0x09424b, 0x0a8f99, 0x0b5762, 0x0c7480, 0x0d414e, 0x0e8391, 0x0f3e4d, 0x103f4f, 0x117c8d, 0x12798b, 0x137588, 0x14768a, 0x15859a, 0x16475d, 0x174960, 0x183951, 0x195972, 0x1a3c56, 0x1b7d98, 0x1c405c, 0x1d526f, 0x1e7e9c, 0x1f6d8c, 0x204c6c, 0x214a6b, 0x224365, 0x236689, 0x245377, 0x25698e, 0x267197, 0x275b82, 0x283b63, 0x295881, 0x2a507a, 0x2b4570, 0x2c6490, 0x2d4673, 0x2e3a68, 0x2f5584, 0x304878, 0x313d6e, 0x32386a, 0x335487, 0x345e92, 0x356196, 0x36679d, 0x37447b],[],η [0x9495]⟩
  | 52 => ⟨τ [0x058d92, 0x077077, 0x08959d, 0x09868f, 0x0a4953, 0x0b4a55, 0x0c94a0, 0x0d7c89, 0x0e515f, 0x0f8897, 0x104e5e, 0x114f60, 0x124456, 0x133a4d, 0x144559, 0x157b90, 0x164b61, 0x175067, 0x184058, 0x198099, 0x1a7e98, 0x1b819c, 0x1c87a3, 0x1d84a1, 0x1e6d8b, 0x1f3c5b, 0x206e8e, 0x213b5c, 0x224264, 0x236285, 0x243f63, 0x256c91, 0x26749a, 0x27658c, 0x28577f, 0x29729b, 0x2a6993, 0x2b527d, 0x2c4773, 0x2d75a2, 0x2e4876, 0x2f5483, 0x305a8a, 0x313e6f, 0x324678, 0x336b9e, 0x343d71, 0x356a9f, 0x364c82, 0x37437a, 0x384179, 0x395d96],[],η [0x6668]⟩
  | 53 => ⟨τ [0x05878c, 0x074047, 0x08575f, 0x099ba4, 0x0a959f, 0x0b4f5a, 0x0c3e4a, 0x0d909d, 0x0e7280, 0x0f8a99, 0x106070, 0x114859, 0x123b4d, 0x136679, 0x147a8e, 0x1591a6, 0x165e74, 0x17556c, 0x18536b, 0x19819a, 0x1a435d, 0x1b415c, 0x1c3c58, 0x1d4b68, 0x1e3d5b, 0x1f7796, 0x206585, 0x215071, 0x227ea0, 0x237fa2, 0x24789c, 0x257398, 0x266e94, 0x277ca3, 0x28769e, 0x29628b, 0x2a6993, 0x2b648f, 0x2c618d, 0x2d6a97, 0x2e3f6d, 0x2f6392, 0x305484, 0x314c7d, 0x325688, 0x334275, 0x345286, 0x354e83, 0x366fa5, 0x37447b, 0x385189, 0x394982, 0x3a67a1],[],η [0x4546]⟩
  | 54 => ⟨τ [0x054045, 0x078990, 0x089fa7, 0x09434c, 0x0a9ba5, 0x0b3c47, 0x0c96a2, 0x0d8592, 0x0e5d6b, 0x0f8d9c, 0x103d4d, 0x1197a8, 0x124658, 0x1393a6, 0x148094, 0x15889d, 0x16485e, 0x173e55, 0x18768e, 0x198aa3, 0x1a718b, 0x1b7a95, 0x1c5975, 0x1d6f8c, 0x1e4e6c, 0x1f5a79, 0x205070, 0x215677, 0x226587, 0x233f62, 0x244468, 0x255378, 0x266086, 0x275c83, 0x28426a, 0x29547d, 0x2a5781, 0x2b4974, 0x2c416d, 0x2d7ca9, 0x2e517f, 0x2f6998, 0x305282, 0x314a7b, 0x325f91, 0x334b7e, 0x345b8f, 0x354f84, 0x366ea4, 0x37639a, 0x386199, 0x3967a0, 0x3a649e, 0x3b66a1],[],η [0x7273]⟩
  | 56 => ⟨τ [0x056065, 0x07a1a8, 0x085058, 0x098891, 0x0a3e48, 0x0b5f6a, 0x0c99a5, 0x0d4451, 0x0e9caa, 0x0f8f9e, 0x104a5a, 0x118e9f, 0x124b5d, 0x1394a7, 0x14869a, 0x158398, 0x168197, 0x177e95, 0x184f67, 0x197992, 0x1a415b, 0x1b536e, 0x1c405c, 0x1d87a4, 0x1e90ae, 0x1f5978, 0x204969, 0x218cad, 0x2289ab, 0x237093, 0x244d71, 0x25557a, 0x264e74, 0x27456c, 0x28476f, 0x296d96, 0x2a5680, 0x2b628d, 0x2c5e8a, 0x2d7ca9, 0x2e5785, 0x2f73a2, 0x304676, 0x317bac, 0x325284, 0x33689b, 0x3472a6, 0x356ba0, 0x364c82, 0x37548b, 0x383f77, 0x39649d, 0x3a75af, 0x3b427d, 0x3c437f, 0x3d66a3],[],η [0x6163]⟩
  | 57 => ⟨τ [0x055257, 0x07555c, 0x08535b, 0x09616a, 0x0a454f, 0x0b4d58, 0x0c424e, 0x0d5966, 0x0ea0ae, 0x0f99a8, 0x104454, 0x118596, 0x128a9c, 0x138b9e, 0x14899d, 0x158fa4, 0x169ab0, 0x178198, 0x187f97, 0x196079, 0x1a7a94, 0x1b5d78, 0x1c435f, 0x1d4a67, 0x1e7d9b, 0x1f8dac, 0x2092b2, 0x217091, 0x225173, 0x233f62, 0x2482a6, 0x254c71, 0x265e84, 0x27658c, 0x286b93, 0x297ca5, 0x2a648e, 0x2b416c, 0x2c7eaa, 0x2d6895, 0x2e75a3, 0x2f4877, 0x307bab, 0x3180b1, 0x325688, 0x336ea1, 0x344074, 0x356da2, 0x365a90, 0x375087, 0x384b83, 0x3976af, 0x3a6fa9, 0x3b72ad, 0x3c639f, 0x3d4986, 0x3e69a7],[],η [0x4647]⟩
  | 58 => ⟨τ [0x05454a, 0x074e55, 0x085f67, 0x09444d, 0x0a4852, 0x0ba1ac, 0x0c7a86, 0x0da5b2, 0x0e6e7c, 0x0fa2b1, 0x109eae, 0x1198a9, 0x1296a8, 0x137689, 0x1493a7, 0x1591a6, 0x16778d, 0x17475e, 0x184058, 0x1992ab, 0x1a5670, 0x1b6580, 0x1c415d, 0x1d90ad, 0x1e5472, 0x1f506f, 0x208faf, 0x21496a, 0x225c7e, 0x235174, 0x24597d, 0x25668b, 0x268eb4, 0x2783aa, 0x287ba3, 0x295b84, 0x2a4b75, 0x2b85b0, 0x2c87b3, 0x2d6c99, 0x2e719f, 0x2f6d9c, 0x306b9b, 0x3173a4, 0x324678, 0x336497, 0x346094, 0x35578c, 0x364c82, 0x37538a, 0x38629a, 0x394f88, 0x3a639d, 0x3b5a95, 0x3c79b5, 0x3d427f, 0x3e4381, 0x3f61a0],[],η [0x6869]⟩
  | 60 => ⟨τ [0x057d82, 0x07b2b9, 0x08565e, 0x094f58, 0x0a515b, 0x0baab5, 0x0ca8b4, 0x0d5562, 0x0e5765, 0x0f9fae, 0x109cac, 0x119aab, 0x1297a9, 0x1394a7, 0x1492a6, 0x158fa4, 0x168da3, 0x178aa1, 0x1888a0, 0x19859e, 0x1a546e, 0x1b809b, 0x1c4460, 0x1d425f, 0x1e6381, 0x1f4b6a, 0x205070, 0x215374, 0x224668, 0x237fa2, 0x248baf, 0x2591b6, 0x264d73, 0x274a71, 0x286b93, 0x29527b, 0x2a5a84, 0x2b90bb, 0x2c8eba, 0x2d5986, 0x2e4775, 0x2f6998, 0x305c8c, 0x316c9d, 0x326799, 0x334578, 0x34487c, 0x356196, 0x366fa5, 0x377ab1, 0x385d95, 0x394e87, 0x3a4983, 0x3b437e, 0x3c77b3, 0x3d4c89, 0x3e72b0, 0x3f79b8, 0x406dad, 0x4176b7],[],η [0x6466]⟩
  | 61 => ⟨τ [0x05abb0, 0x07a2a9, 0x085f67, 0x09b4bd, 0x0a8a94, 0x0b737e, 0x0c5662, 0x0d8592, 0x0ea3b1, 0x0f4453, 0x109faf, 0x118fa0, 0x125466, 0x136c7f, 0x1498ac, 0x154b60, 0x16a6bc, 0x17a1b8, 0x18465e, 0x19a5be, 0x1a9db7, 0x1b4a65, 0x1c99b5, 0x1d526f, 0x1e9cba, 0x1f5877, 0x205b7b, 0x217091, 0x22486a, 0x234f72, 0x246387, 0x255176, 0x2690b6, 0x27476e, 0x284971, 0x296d96, 0x2a80aa, 0x2b5d88, 0x2c4d79, 0x2d7aa7, 0x2e84b2, 0x2f6b9a, 0x3089b9, 0x315586, 0x324375, 0x33689b, 0x346195, 0x35598e, 0x3678ae, 0x377cb3, 0x38457d, 0x3974ad, 0x3a81bb, 0x3b508b, 0x3c5793, 0x3d5a97, 0x3e4e8c, 0x3f69a8, 0x4064a4, 0x414c8d, 0x425c9e],[],η [0x8283]⟩
  | 62 => ⟨τ [0x05474c, 0x07a1a8, 0x08636b, 0x09444d, 0x0a6872, 0x0b5560, 0x0c4854, 0x0d4552, 0x0eb0be, 0x0f4a59, 0x108f9f, 0x116f80, 0x12aec0, 0x13a7ba, 0x14abbf, 0x155b70, 0x165369, 0x17a5bc, 0x189db5, 0x19617a, 0x1a7b95, 0x1ba6c1, 0x1c627e, 0x1d7390, 0x1e6482, 0x1f84a3, 0x2092b2, 0x217fa0, 0x229bbd, 0x2396b9, 0x2494b8, 0x255075, 0x2689af, 0x278ab1, 0x288eb6, 0x296a93, 0x2a83ad, 0x2b4b76, 0x2c5a86, 0x2d7daa, 0x2e6c9a, 0x2f5c8b, 0x305181, 0x3171a2, 0x325f91, 0x336699, 0x3478ac, 0x35679c, 0x36578d, 0x376da4, 0x387cb4, 0x39659e, 0x3a4e88, 0x3b6ea9, 0x3c77b3, 0x3d4f8c, 0x3e4987, 0x3f4685, 0x405898, 0x415697, 0x4279bb, 0x4374b7],[],η [0x5d5e]⟩
  | 65 => ⟨τ [0x05b9be, 0x075d64, 0x08727a, 0x09bdc6, 0x0a5b65, 0x0b4d58, 0x0cbbc7, 0x0db4c1, 0x0e8290, 0x0fb1c0, 0x106373, 0x1191a2, 0x125466, 0x135e71, 0x14a1b5, 0x159eb3, 0x169cb2, 0x17adc4, 0x1897af, 0x19a9c2, 0x1a92ac, 0x1baec9, 0x1c526e, 0x1d8aa7, 0x1e607e, 0x1f9bba, 0x205575, 0x215374, 0x228eb0, 0x2399bc, 0x24a6ca, 0x25789d, 0x266d93, 0x276188, 0x285981, 0x295a83, 0x2a709a, 0x2b628d, 0x2c6894, 0x2d4a77, 0x2e4e7c, 0x2f4c7b, 0x3095c5, 0x316fa0, 0x3279ab, 0x335689, 0x344b7f, 0x354f84, 0x36699f, 0x375087, 0x384880, 0x3986bf, 0x3a5c96, 0x3b6aa5, 0x3c6ca8, 0x3d67a4, 0x3e518f, 0x3f6baa, 0x4076b6, 0x415798, 0x42498b, 0x4385c8, 0x445fa3, 0x45478c, 0x467dc3],[],η [0xb7b8]⟩
  | 66 => ⟨τ [0x05555a, 0x07b6bd, 0x08c0c8, 0x09969f, 0x0a7e88, 0x0b5c67, 0x0c616d, 0x0d9daa, 0x0eb5c3, 0x0f5b6a, 0x104e5e, 0x114c5d, 0x12899b, 0x135063, 0x1493a7, 0x158fa4, 0x164a60, 0x174f66, 0x18627a, 0x19526b, 0x1a9eb8, 0x1ba9c4, 0x1c4864, 0x1db0cd, 0x1e87a5, 0x1faccb, 0x20a6c6, 0x216586, 0x22597b, 0x235679, 0x246c90, 0x258db2, 0x267da3, 0x27a0c7, 0x28a2ca, 0x296e97, 0x2a92bc, 0x2ba1cc, 0x2c85b1, 0x2d94c1, 0x2e81af, 0x2f5f8e, 0x3095c5, 0x3198c9, 0x32689a, 0x3375a8, 0x34578b, 0x354d82, 0x368cc2, 0x3780b7, 0x384b83, 0x39518a, 0x3a74ae, 0x3b4984, 0x3c71ad, 0x3d76b3, 0x3e5391, 0x3f7cbb, 0x407fbf, 0x4173b4, 0x4269ab, 0x4377ba, 0x44589c, 0x455499, 0x4678be, 0x4772b9],[],η [0x6f70]⟩
  | 69 => ⟨τ [0x056267, 0x07949b, 0x088088, 0x095059, 0x0aa3ad, 0x0bc1cc, 0x0cbeca, 0x0dc7d4, 0x0e5b69, 0x0f6e7d, 0x105d6d, 0x115263, 0x127a8c, 0x13bacd, 0x14586c, 0x155368, 0x166f85, 0x17a9c0, 0x18bbd3, 0x1999b2, 0x1ab6d0, 0x1b7c97, 0x1c6581, 0x1db5d2, 0x1e5573, 0x1f8dac, 0x208bab, 0x215475, 0x224f71, 0x23a2c5, 0x248aae, 0x25b0d5, 0x269dc3, 0x27afd6, 0x2889b1, 0x2993bc, 0x2aa7d1, 0x2ba4cf, 0x2c4c78, 0x2d90bd, 0x2e517f, 0x2f7baa, 0x3076a6, 0x316192, 0x3286b8, 0x3396c9, 0x34669a, 0x356095, 0x366ba1, 0x37578e, 0x3870a8, 0x394b84, 0x3a649e, 0x3b79b4, 0x3c8fcb, 0x3d91ce, 0x3e5e9c, 0x3f87c6, 0x4082c2, 0x4183c4, 0x425698, 0x4374b7, 0x445ca0, 0x455a9f, 0x465fa5, 0x4772b9, 0x4877bf, 0x496ab3, 0x4a7ec8],[],η [0x4d4e]⟩
  | 70 => ⟨τ [0x05ced3, 0x07bac1, 0x08c2ca, 0x09858e, 0x0abfc9, 0x0bccd7, 0x0cbcc8, 0x0db0bd, 0x0ec3d1, 0x0f7281, 0x10a9b9, 0x11b6c7, 0x125567, 0x135063, 0x14889c, 0x1598ad, 0x165f75, 0x175168, 0x1889a1, 0x199fb8, 0x1ab3cd, 0x1ba3be, 0x1c84a0, 0x1d627f, 0x1eb7d5, 0x1f5776, 0x205878, 0x214f70, 0x224c6e, 0x23597c, 0x246c90, 0x2582a7, 0x265379, 0x279dc4, 0x287199, 0x29547d, 0x2a6993, 0x2ba5d0, 0x2c86b2, 0x2d4d7a, 0x2ea4d2, 0x2f5d8c, 0x30a6d6, 0x315283, 0x326092, 0x3377aa, 0x347baf, 0x35568b, 0x366197, 0x377eb5, 0x388dc5, 0x3996cf, 0x3a5b95, 0x3b73ae, 0x3c8ac6, 0x3d65a2, 0x3e6dab, 0x3f9ad9, 0x4080c0, 0x415a9b, 0x425c9e, 0x4391d4, 0x4487cb, 0x456fb4, 0x464e94, 0x4774bb, 0x4864ac, 0x498fd8, 0x4a5ea8, 0x4b66b1],[],η [0x6a6b]⟩
  | 73 => ⟨τ [0x05c8cd, 0x07dae1, 0x08c3cb, 0x096069, 0x0ad4de, 0x0b535e, 0x0c5b67, 0x0d5d6a, 0x0e515f, 0x0f6473, 0x107686, 0x11cedf, 0x12bed0, 0x138396, 0x14bfd3, 0x15778c, 0x16596f, 0x17b3ca, 0x185a72, 0x19859e, 0x1ac2dc, 0x1baac5, 0x1ca8c4, 0x1d5774, 0x1ea3c1, 0x1f9bba, 0x209dbd, 0x216182, 0x22c0e2, 0x235578, 0x24bce0, 0x258db2, 0x264f75, 0x27b6dd, 0x2890b8, 0x297099, 0x2a7fa9, 0x2b507b, 0x2c84b0, 0x2d6b98, 0x2e6e9c, 0x2facdb, 0x3081b1, 0x318abb, 0x327daf, 0x336da0, 0x34a4d8, 0x3579ae, 0x367eb4, 0x37639a, 0x38a1d9, 0x398ec7, 0x3a5892, 0x3b6ca7, 0x3c66a2, 0x3d7ab7, 0x3e5694, 0x3f5493, 0x4095d5, 0x4191d2, 0x4287c9, 0x435c9f, 0x448bcf, 0x455297, 0x4665ab, 0x478fd6, 0x4871b9, 0x4988d1, 0x4a7cc6, 0x4b62ad, 0x4c80cc, 0x4d68b5, 0x4e89d7],[],η [0xa5a6]⟩
  | 74 => ⟨τ [0x058c91, 0x076970, 0x085b63, 0x09d2db, 0x0ad9e3, 0x0b5762, 0x0c606c, 0x0d7d8a, 0x0e5c6a, 0x0f8f9e, 0x10cfdf, 0x11cdde, 0x12c5d7, 0x13a8bb, 0x14cce0, 0x15a2b7, 0x16a0b6, 0x175a71, 0x18536b, 0x19abc4, 0x1a738d, 0x1ba7c2, 0x1c516d, 0x1d5d7a, 0x1ea9c7, 0x1fb2d1, 0x2095b5, 0x215576, 0x22c0e2, 0x2389ac, 0x245478, 0x25779c, 0x269dc3, 0x279fc6, 0x28b0d8, 0x29b3dc, 0x2a5e88, 0x2b5681, 0x2cb1dd, 0x2d527f, 0x2e7caa, 0x2f5f8e, 0x306494, 0x3175a6, 0x3282b4, 0x3396c9, 0x347baf, 0x355085, 0x369ad0, 0x3797ce, 0x389bd3, 0x3983bc, 0x3a5993, 0x3b86c1, 0x3c99d5, 0x3d66a3, 0x3e67a5, 0x3f65a4, 0x407ebe, 0x4179ba, 0x4298da, 0x4387ca, 0x4490d4, 0x4574b9, 0x4668ae, 0x4784cb, 0x4880c8, 0x4958a1, 0x4a6eb8, 0x4b8bd6, 0x4c61ad, 0x4d72bf, 0x4e6fbd, 0x4f92e1],[],η [0xe4e5]⟩
  | 77 => ⟨τ [0x05bcc1, 0x078990, 0x086e76, 0x09565f, 0x0aa6b0, 0x0b5560, 0x0cc8d4, 0x0d6a77, 0x0ebfcd, 0x0f7180, 0x10d3e3, 0x11c7d8, 0x12ccde, 0x13c4d7, 0x14d0e4, 0x158fa4, 0x16b9cf, 0x175c73, 0x18aac2, 0x197891, 0x1a6781, 0x1bb3ce, 0x1cd2ee, 0x1dc0dd, 0x1eacca, 0x1f99b8, 0x20c9e9, 0x215d7e, 0x225b7d, 0x23b2d5, 0x24c3e7, 0x255a7f, 0x26749a, 0x277ba2, 0x285e86, 0x29618a, 0x2a5882, 0x2b7ca7, 0x2c6b97, 0x2d84b1, 0x2e72a0, 0x2f5988, 0x30bded, 0x31aedf, 0x32baec, 0x33b5e8, 0x34578b, 0x35a5da, 0x366298, 0x379fd6, 0x388ec6, 0x39538c, 0x3a69a3, 0x3b83be, 0x3c7ab6, 0x3d64a1, 0x3e87c5, 0x3f5493, 0x409cdc, 0x4168a9, 0x426daf, 0x43a8eb, 0x4495d9, 0x4566ab, 0x4675bb, 0x479ee5, 0x4865ad, 0x499de6, 0x4a96e0, 0x4b6cb7, 0x4c85d1, 0x4d94e1, 0x4e8ddb, 0x4f9bea, 0x5092e2, 0x5163b4, 0x5279cb],[],η [0x6f70]⟩
  | 81 => ⟨τ [0x057378, 0x075c63, 0x08e2ea, 0x09eef7, 0x0aecf6, 0x0b9ca7, 0x0ce7f3, 0x0de4f1, 0x0ee1ef, 0x0fdeed, 0x106979, 0x116475, 0x12687a, 0x13d3e6, 0x14e5f9, 0x15cee3, 0x16596f, 0x17c9e0, 0x18c7df, 0x197b94, 0x1ac2dc, 0x1bbfda, 0x1cbcd8, 0x1dddfa, 0x1e7492, 0x1f84a3, 0x206787, 0x216b8c, 0x22d2f4, 0x23aacd, 0x2481a5, 0x256a8f, 0x26a2c8, 0x279fc6, 0x289dc5, 0x299ac3, 0x2a97c1, 0x2b95c0, 0x2c6c98, 0x2d90bd, 0x2e5d8b, 0x2f9bca, 0x3088b8, 0x31c4f5, 0x3282b4, 0x337eb1, 0x34b7eb, 0x35bbf0, 0x365b91, 0x3783ba, 0x387db5, 0x3980b9, 0x3a6ea8, 0x3b72ad, 0x3cb6f2, 0x3d619e, 0x3e93d1, 0x3fa9e8, 0x4060a0, 0x418ecf, 0x426daf, 0x4396d9, 0x4462a6, 0x45b3f8, 0x465ea4, 0x4777be, 0x4866ae, 0x4958a1, 0x4a8ad4, 0x4b65b0, 0x4c7fcb, 0x4d89d6, 0x4e8ddb, 0x4f86d5, 0x5099e9, 0x515aab, 0x5285d7, 0x535fb2, 0x547cd0, 0x5557ac, 0x5676cc],[],η [0x7071]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded5 (t : ℕ) (enough : t=0 ∨ 2*5-4<t) (small : ¬ grows 5 t) : Base 5 t := by
  have list : t=0 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=44 ∨ t=45 ∨ t=46 ∨ t=48 ∨ t=49 ∨ t=50 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=65 ∨ t=66 ∨ t=69 ∨ t=70 ∨ t=73 ∨ t=74 ∨ t=77 ∨ t=81 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix5 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded4 s enough small
      · exact MixedTable.bounded5 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
