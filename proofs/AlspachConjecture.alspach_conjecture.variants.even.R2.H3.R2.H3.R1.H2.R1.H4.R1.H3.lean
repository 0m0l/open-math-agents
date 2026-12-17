import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w s h : ℕ, 4≤w → w≤5 → 2≤h → w+5*s+h=n/2-1 → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → F w (r (0*n) 3+r (0*n) 4+r (s*n) 5+r h n)

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w s h : ℕ, 6≤w → w≤6 → 2≤h → w+5*s+h=n/2-1 → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → F w (r (0*n) 3+r (0*n) 4+r (s*n) 5+r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w s h : ℕ, 7≤w → w≤7 → 2≤h → w+5*s+h=n/2-1 → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → F w (r (0*n) 3+r (0*n) 4+r (s*n) 5+r h n)

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w s h : ℕ, 8≤w → w≤8 → 2≤h → w+5*s+h=n/2-1 → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → F w (r (0*n) 3+r (0*n) 4+r (s*n) 5+r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1.H3]
  intro first six seven eight n ev hn inst w s h lo hi
  by_cases low : w≤5
  · exact first n ev hn w s h lo low
  by_cases mid : w=6
  · exact six n ev hn w s h (by omega) (by omega)
  by_cases nextw : w=7
  · exact seven n ev hn w s h (by omega) (by omega)
  exact eight n ev hn w s h (by omega) hi

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1


namespace OMACombCase1

-- adapted from proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.lean by @aliuyar1234

/-! Even-order cycle decompositions. -/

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

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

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

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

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

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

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

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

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

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- PentagonTables -/
section
namespace TwoHams
namespace PentagonTable

def plan : ℕ → ℕ → PentagonPlan
  | 4, 0 => ⟨[],5,6⟩
  | 4, 1 => ⟨[⟨5,6,7,8,10⟩],9,11⟩
  | 4, 2 => ⟨[⟨5,7,8,9,11⟩, ⟨6,10,12,13,15⟩],14,16⟩
  | 4, 3 => ⟨[⟨5,8,16,11,18⟩, ⟨6,9,12,13,14⟩, ⟨7,10,17,15,19⟩],20,21⟩
  | 4, 4 => ⟨[⟨5,11,21,13,24⟩, ⟨6,8,22,17,19⟩, ⟨7,14,20,18,23⟩, ⟨9,10,12,15,16⟩],25,26⟩
  | 4, 5 => ⟨[⟨5,13,27,22,23⟩, ⟨6,14,16,15,21⟩, ⟨7,8,24,19,20⟩, ⟨9,11,25,17,28⟩,
      ⟨10,12,26,18,30⟩],29,31⟩
  | 4, 6 => ⟨[⟨5,6,32,21,22⟩, ⟨7,8,28,20,23⟩, ⟨9,12,31,19,33⟩, ⟨10,14,29,26,27⟩,
      ⟨11,15,16,18,24⟩, ⟨13,17,30,25,35⟩],34,36⟩
  | 4, 7 => ⟨[⟨5,17,26,21,27⟩, ⟨6,15,28,20,29⟩, ⟨7,13,30,19,31⟩, ⟨8,18,32,25,33⟩,
      ⟨9,16,34,24,35⟩, ⟨10,14,36,23,37⟩, ⟨11,12,38,22,39⟩],40,41⟩
  | 4, 8 => ⟨[⟨5,22,29,26,30⟩, ⟨6,19,31,24,32⟩, ⟨7,15,33,21,34⟩, ⟨8,13,35,20,36⟩,
      ⟨9,17,37,25,38⟩, ⟨10,14,39,23,40⟩, ⟨11,18,41,28,42⟩, ⟨12,16,43,27,44⟩],45,46⟩
  | 4, 9 => ⟨[⟨5,15,32,19,33⟩, ⟨6,20,34,25,35⟩, ⟨7,17,36,23,37⟩, ⟨8,22,38,29,39⟩,
      ⟨10,21,40,30,41⟩, ⟨11,18,42,28,43⟩, ⟨12,16,44,27,45⟩, ⟨13,14,46,26,47⟩,
      ⟨9,24,48,31,50⟩],49,51⟩
  | 4, 10 => ⟨[⟨5,16,35,20,36⟩, ⟨6,21,37,26,38⟩, ⟨7,18,39,24,40⟩, ⟨8,25,41,32,42⟩,
      ⟨10,22,43,31,44⟩, ⟨11,23,45,33,46⟩, ⟨12,19,47,30,48⟩, ⟨13,17,49,29,50⟩,
      ⟨14,15,51,28,52⟩, ⟨9,27,53,34,55⟩],54,56⟩
  | 4, 12 => ⟨[⟨5,35,41,39,42⟩, ⟨6,18,43,23,44⟩, ⟨7,20,45,26,46⟩, ⟨8,24,47,31,48⟩,
      ⟨9,22,49,30,50⟩, ⟨10,29,51,38,52⟩, ⟨11,27,53,37,54⟩, ⟨12,25,55,36,56⟩,
      ⟨13,28,57,40,58⟩, ⟨14,21,59,34,60⟩, ⟨15,19,61,33,62⟩, ⟨16,17,63,32,64⟩],65,66⟩
  | 4, 13 => ⟨[⟨5,22,44,26,45⟩, ⟨6,37,46,42,47⟩, ⟨7,24,48,30,49⟩, ⟨8,21,50,28,51⟩,
      ⟨10,23,52,32,53⟩, ⟨11,31,54,41,55⟩, ⟨12,29,56,40,57⟩, ⟨13,27,58,39,59⟩,
      ⟨14,25,60,38,61⟩, ⟨15,19,62,33,63⟩, ⟨16,20,64,35,65⟩, ⟨17,18,66,34,67⟩,
      ⟨9,36,68,43,70⟩],69,71⟩
  | 4, 14 => ⟨[⟨5,25,47,29,48⟩, ⟨6,23,49,28,50⟩, ⟨7,39,51,45,52⟩, ⟨9,22,53,30,54⟩,
      ⟨10,33,55,42,56⟩, ⟨11,24,57,34,58⟩, ⟨12,32,59,43,60⟩, ⟨13,26,61,38,62⟩,
      ⟨14,31,63,44,64⟩, ⟨15,27,65,41,66⟩, ⟨16,20,67,35,68⟩, ⟨17,21,69,37,70⟩,
      ⟨18,19,71,36,72⟩, ⟨8,40,73,46,75⟩],74,76⟩
  | 4, 16 => ⟨[⟨5,26,53,30,54⟩, ⟨6,44,55,49,56⟩, ⟨7,40,57,46,58⟩, ⟨8,43,59,50,60⟩,
      ⟨9,24,61,32,62⟩, ⟨10,27,63,36,64⟩, ⟨11,25,65,35,66⟩, ⟨12,31,67,42,68⟩,
      ⟨13,21,69,33,70⟩, ⟨14,38,71,51,72⟩, ⟨15,34,73,48,74⟩, ⟨16,37,75,52,76⟩,
      ⟨17,29,77,45,78⟩, ⟨18,22,79,39,80⟩, ⟨19,23,81,41,82⟩, ⟨20,28,83,47,84⟩],85,86⟩
  | 4, 17 => ⟨[⟨5,26,56,30,57⟩, ⟨7,27,58,33,59⟩, ⟨8,29,60,36,61⟩, ⟨9,45,62,53,63⟩,
      ⟨10,28,64,37,65⟩, ⟨11,44,66,54,67⟩, ⟨12,38,68,49,69⟩, ⟨13,35,70,47,71⟩,
      ⟨14,39,72,52,73⟩, ⟨15,32,74,46,75⟩, ⟨16,25,76,40,77⟩, ⟨17,34,78,50,79⟩,
      ⟨18,31,80,48,81⟩, ⟨19,23,82,41,83⟩, ⟨20,24,84,43,85⟩, ⟨21,22,86,42,87⟩,
      ⟨6,51,88,55,90⟩],89,91⟩
  | 4, 18 => ⟨[⟨5,34,59,38,60⟩, ⟨6,47,61,52,62⟩, ⟨7,24,63,30,64⟩, ⟨8,49,65,56,66⟩,
      ⟨9,27,67,35,68⟩, ⟨10,48,69,57,70⟩, ⟨11,31,71,41,72⟩, ⟨12,25,73,36,74⟩,
      ⟨13,43,75,55,76⟩, ⟨14,37,77,50,78⟩, ⟨15,26,79,40,80⟩, ⟨16,39,81,54,82⟩,
      ⟨17,29,83,45,84⟩, ⟨19,28,85,46,86⟩, ⟨20,32,87,51,88⟩, ⟨21,33,89,53,90⟩,
      ⟨22,23,91,44,92⟩, ⟨18,42,93,58,95⟩],94,96⟩
  | 4, 20 => ⟨[⟨5,31,65,35,66⟩, ⟨6,58,67,63,68⟩, ⟨7,49,69,55,70⟩, ⟨8,53,71,60,72⟩,
      ⟨9,48,73,56,74⟩, ⟨10,25,75,34,76⟩, ⟨11,26,77,36,78⟩, ⟨12,27,79,38,80⟩,
      ⟨13,40,81,52,82⟩, ⟨14,44,83,57,84⟩, ⟨15,37,85,51,86⟩, ⟨16,32,87,47,88⟩,
      ⟨17,29,89,45,90⟩, ⟨18,42,91,59,92⟩, ⟨19,28,93,46,94⟩, ⟨20,43,95,62,96⟩,
      ⟨21,30,97,50,98⟩, ⟨22,33,99,54,100⟩, ⟨23,39,101,61,102⟩, ⟨24,41,103,64,104⟩],105,106⟩
  | 4, 21 => ⟨[⟨5,37,68,41,69⟩, ⟨6,59,70,64,71⟩, ⟨7,32,72,38,73⟩, ⟨8,28,74,35,75⟩,
      ⟨9,58,76,66,77⟩, ⟨10,36,78,45,79⟩, ⟨11,55,80,65,81⟩, ⟨12,31,82,42,83⟩,
      ⟨13,51,84,63,85⟩, ⟨14,43,86,56,87⟩, ⟨15,46,88,60,89⟩, ⟨16,39,90,54,91⟩,
      ⟨18,30,92,47,93⟩, ⟨19,44,94,62,95⟩, ⟨20,29,96,48,97⟩, ⟨21,33,98,53,99⟩,
      ⟨22,40,100,61,101⟩, ⟨23,27,102,49,103⟩, ⟨24,34,104,57,105⟩, ⟨25,26,106,50,107⟩,
      ⟨17,52,108,67,110⟩],109,111⟩
  | 4, 24 => ⟨[⟨5,72,77,76,78⟩, ⟨6,69,79,74,80⟩, ⟨7,56,81,62,82⟩, ⟨8,45,83,52,84⟩,
      ⟨9,30,85,38,86⟩, ⟨10,66,87,75,88⟩, ⟨11,40,89,50,90⟩, ⟨12,35,91,46,92⟩,
      ⟨13,31,93,43,94⟩, ⟨14,57,95,70,96⟩, ⟨15,49,97,63,98⟩, ⟨16,29,99,44,100⟩,
      ⟨17,55,101,71,102⟩, ⟨18,51,103,68,104⟩, ⟨19,47,105,65,106⟩, ⟨20,42,107,61,108⟩,
      ⟨21,33,109,53,110⟩, ⟨22,39,111,60,112⟩, ⟨23,32,113,54,114⟩, ⟨24,36,115,59,116⟩,
      ⟨25,34,117,58,118⟩, ⟨26,48,119,73,120⟩, ⟨27,41,121,67,122⟩, ⟨28,37,123,64,124⟩],125,126⟩
  | 4, 25 => ⟨[⟨5,37,80,41,81⟩, ⟨6,72,82,77,83⟩, ⟨7,38,84,44,85⟩, ⟨8,39,86,46,87⟩,
      ⟨9,67,88,75,89⟩, ⟨10,40,90,49,91⟩, ⟨11,68,92,78,93⟩, ⟨12,42,94,53,95⟩,
      ⟨13,62,96,74,97⟩, ⟨14,63,98,76,99⟩, ⟨16,54,100,69,101⟩, ⟨17,36,102,52,103⟩,
      ⟨18,48,104,65,105⟩, ⟨19,43,106,61,107⟩, ⟨20,45,108,64,109⟩, ⟨21,50,110,70,111⟩,
      ⟨22,34,112,55,113⟩, ⟨23,51,114,73,115⟩, ⟨24,33,116,56,117⟩, ⟨25,47,118,71,119⟩,
      ⟨26,35,120,60,121⟩, ⟨27,31,122,57,123⟩, ⟨28,32,124,59,125⟩, ⟨29,30,126,58,127⟩,
      ⟨15,66,128,79,130⟩],129,131⟩
  | 4, 28 => ⟨[⟨5,33,89,37,90⟩, ⟨6,80,91,85,92⟩, ⟨7,77,93,83,94⟩, ⟨8,79,95,86,96⟩,
      ⟨9,76,97,84,98⟩, ⟨10,72,99,81,100⟩, ⟨11,49,101,59,102⟩, ⟨12,50,103,61,104⟩,
      ⟨13,44,105,56,106⟩, ⟨14,41,107,54,108⟩, ⟨15,73,109,87,110⟩, ⟨16,42,111,57,112⟩,
      ⟨17,35,113,51,114⟩, ⟨18,58,115,75,116⟩, ⟨19,53,117,71,118⟩, ⟨20,55,119,74,120⟩,
      ⟨21,45,121,65,122⟩, ⟨22,39,123,60,124⟩, ⟨23,48,125,70,126⟩, ⟨24,46,127,69,128⟩,
      ⟨25,64,129,88,130⟩, ⟨26,43,131,68,132⟩, ⟨27,36,133,62,134⟩, ⟨28,40,135,67,136⟩,
      ⟨29,38,137,66,138⟩, ⟨30,34,139,63,140⟩, ⟨31,52,141,82,142⟩, ⟨32,47,143,78,144⟩],145,146⟩
  | 4, 29 => ⟨[⟨5,43,92,47,93⟩, ⟨6,34,94,39,95⟩, ⟨7,51,96,57,97⟩, ⟨8,82,98,89,99⟩,
      ⟨9,78,100,86,101⟩, ⟨11,46,102,56,103⟩, ⟨12,63,104,74,105⟩, ⟨13,48,106,60,107⟩,
      ⟨14,75,108,88,109⟩, ⟨15,70,110,84,111⟩, ⟨16,35,112,50,113⟩, ⟨17,42,114,58,115⟩,
      ⟨18,59,116,76,117⟩, ⟨19,72,118,90,119⟩, ⟨20,52,120,71,121⟩, ⟨21,61,122,81,123⟩,
      ⟨22,66,124,87,125⟩, ⟨23,40,126,62,127⟩, ⟨24,44,128,67,129⟩, ⟨25,49,130,73,131⟩,
      ⟨26,55,132,80,133⟩, ⟨27,53,134,79,135⟩, ⟨28,37,136,64,137⟩, ⟨29,41,138,69,139⟩,
      ⟨30,36,140,65,141⟩, ⟨31,38,142,68,143⟩, ⟨32,54,144,85,145⟩, ⟨33,45,146,77,147⟩,
      ⟨10,83,148,91,150⟩],149,151⟩
  | 4, 32 => ⟨[⟨5,92,101,96,102⟩, ⟨6,61,103,66,104⟩, ⟨7,88,105,94,106⟩, ⟨8,45,107,52,108⟩,
      ⟨9,89,109,97,110⟩, ⟨10,56,111,65,112⟩, ⟨11,85,113,95,114⟩, ⟨12,38,115,49,116⟩,
      ⟨13,55,117,67,118⟩, ⟨14,50,119,63,120⟩, ⟨15,79,121,93,122⟩, ⟨16,83,123,98,124⟩,
      ⟨17,84,125,100,126⟩, ⟨18,60,127,77,128⟩, ⟨19,64,129,82,130⟩, ⟨20,71,131,90,132⟩,
      ⟨21,37,133,57,134⟩, ⟨22,78,135,99,136⟩, ⟨23,59,137,81,138⟩, ⟨24,39,139,62,140⟩,
      ⟨25,48,141,72,142⟩, ⟨26,43,143,68,144⟩, ⟨27,54,145,80,146⟩, ⟨28,46,147,73,148⟩,
      ⟨29,41,149,69,150⟩, ⟨30,47,151,76,152⟩, ⟨31,40,153,70,154⟩, ⟨32,44,155,75,156⟩,
      ⟨33,42,157,74,158⟩, ⟨34,58,159,91,160⟩, ⟨35,53,161,87,162⟩, ⟨36,51,163,86,164⟩],165,166⟩
  | 4, 36 => ⟨[⟨5,47,113,51,114⟩, ⟨6,53,115,58,116⟩, ⟨7,100,117,106,118⟩, ⟨8,64,119,71,120⟩,
      ⟨9,99,121,107,122⟩, ⟨10,56,123,65,124⟩, ⟨11,62,125,72,126⟩, ⟨12,52,127,63,128⟩,
      ⟨13,98,129,110,130⟩, ⟨14,55,131,68,132⟩, ⟨15,87,133,101,134⟩, ⟨16,93,135,108,136⟩,
      ⟨17,96,137,112,138⟩, ⟨18,42,139,59,140⟩, ⟨19,76,141,94,142⟩, ⟨20,92,143,111,144⟩,
      ⟨21,85,145,105,146⟩, ⟨22,88,147,109,148⟩, ⟨23,73,149,95,150⟩, ⟨24,67,151,90,152⟩,
      ⟨25,50,153,74,154⟩, ⟨26,79,155,104,156⟩, ⟨27,49,157,75,158⟩, ⟨28,70,159,97,160⟩,
      ⟨29,61,161,89,162⟩, ⟨30,57,163,86,164⟩, ⟨31,54,165,84,166⟩, ⟨32,60,167,91,168⟩,
      ⟨33,45,169,77,170⟩, ⟨34,69,171,102,172⟩, ⟨35,44,173,78,174⟩, ⟨36,48,175,83,176⟩,
      ⟨37,46,177,82,178⟩, ⟨38,66,179,103,180⟩, ⟨39,43,181,81,182⟩, ⟨40,41,183,80,184⟩],185,186⟩
  | 4, 40 => ⟨[⟨5,116,125,120,126⟩, ⟨6,109,127,114,128⟩, ⟨7,106,129,112,130⟩, ⟨8,103,131,110,132⟩,
      ⟨9,59,133,67,134⟩, ⟨10,53,135,62,136⟩, ⟨11,65,137,75,138⟩, ⟨12,57,139,68,140⟩,
      ⟨13,105,141,117,142⟩, ⟨14,64,143,77,144⟩, ⟨15,99,145,113,146⟩, ⟨16,104,147,119,148⟩,
      ⟨17,60,149,76,150⟩, ⟨18,107,151,124,152⟩, ⟨19,61,153,79,154⟩, ⟨20,50,155,69,156⟩,
      ⟨21,78,157,98,158⟩, ⟨22,101,159,122,160⟩, ⟨23,96,161,118,162⟩, ⟨24,74,163,97,164⟩,
      ⟨25,66,165,90,166⟩, ⟨26,83,167,108,168⟩, ⟨27,95,169,121,170⟩, ⟨28,45,171,72,172⟩,
      ⟨29,54,173,82,174⟩, ⟨30,73,175,102,176⟩, ⟨31,70,177,100,178⟩, ⟨32,63,179,94,180⟩,
      ⟨33,56,181,88,182⟩, ⟨34,51,183,84,184⟩, ⟨35,81,185,115,186⟩, ⟨36,58,187,93,188⟩,
      ⟨37,49,189,85,190⟩, ⟨38,55,191,92,192⟩, ⟨39,48,193,86,194⟩, ⟨40,52,195,91,196⟩,
      ⟨41,71,197,111,198⟩, ⟨42,46,199,87,200⟩, ⟨43,47,201,89,202⟩, ⟨44,80,203,123,204⟩],205,206⟩
  | 5, 0 => ⟨[],5,7⟩
  | 5, 1 => ⟨[⟨5,7,8,9,11⟩],10,12⟩
  | 5, 2 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩],16,17⟩
  | 5, 3 => ⟨[⟨5,7,20,14,18⟩, ⟨8,10,15,16,17⟩, ⟨9,11,12,13,19⟩],21,22⟩
  | 5, 4 => ⟨[⟨5,7,26,15,23⟩, ⟨8,9,24,20,21⟩, ⟨10,13,16,17,22⟩, ⟨11,12,14,18,19⟩],25,27⟩
  | 5, 5 => ⟨[⟨5,11,29,19,26⟩, ⟨7,9,31,23,24⟩, ⟨8,16,28,25,27⟩, ⟨10,13,15,18,20⟩,
      ⟨12,14,17,21,22⟩],30,32⟩
  | 5, 6 => ⟨[⟨5,13,33,21,30⟩, ⟨7,12,35,25,29⟩, ⟨8,9,31,22,26⟩, ⟨10,11,34,27,28⟩,
      ⟨14,15,18,23,24⟩, ⟨16,17,19,20,32⟩],36,37⟩
  | 5, 7 => ⟨[⟨5,10,40,25,30⟩, ⟨7,12,38,23,34⟩, ⟨8,14,37,27,32⟩, ⟨9,19,39,31,36⟩,
      ⟨11,20,33,29,35⟩, ⟨13,15,18,22,24⟩, ⟨16,17,21,26,28⟩],41,42⟩
  | 5, 8 => ⟨[⟨5,17,44,31,35⟩, ⟨7,12,40,29,30⟩, ⟨8,24,41,36,37⟩, ⟨9,11,43,25,38⟩,
      ⟨10,15,42,33,34⟩, ⟨13,19,22,26,28⟩, ⟨14,16,20,23,27⟩, ⟨18,21,39,32,46⟩],45,47⟩
  | 5, 9 => ⟨[⟨5,13,45,26,37⟩, ⟨7,14,47,27,41⟩, ⟨8,10,46,30,34⟩, ⟨9,16,49,36,38⟩,
      ⟨11,17,44,29,43⟩, ⟨12,23,25,28,32⟩, ⟨15,18,42,35,40⟩, ⟨19,21,24,31,33⟩,
      ⟨20,22,48,39,51⟩],50,52⟩
  | 5, 10 => ⟨[⟨5,16,54,28,47⟩, ⟨7,15,53,29,46⟩, ⟨8,17,50,30,45⟩, ⟨9,14,52,31,44⟩,
      ⟨10,13,51,32,42⟩, ⟨11,18,48,36,41⟩, ⟨12,19,43,34,40⟩, ⟨20,25,27,33,39⟩,
      ⟨21,23,49,38,55⟩, ⟨22,24,26,35,37⟩],56,57⟩
  | 5, 11 => ⟨[⟨5,17,59,30,51⟩, ⟨7,16,58,31,50⟩, ⟨8,18,55,32,49⟩, ⟨9,15,57,33,48⟩,
      ⟨10,19,52,34,47⟩, ⟨11,14,56,35,46⟩, ⟨12,20,53,40,45⟩, ⟨13,22,44,36,43⟩,
      ⟨21,27,54,42,60⟩, ⟨23,26,29,37,41⟩, ⟨24,25,28,38,39⟩],61,62⟩
  | 5, 12 => ⟨[⟨5,18,64,32,55⟩, ⟨7,17,63,33,54⟩, ⟨8,19,60,34,53⟩, ⟨9,16,62,35,52⟩,
      ⟨10,20,57,36,51⟩, ⟨11,15,61,37,50⟩, ⟨12,21,56,40,49⟩, ⟨13,14,59,38,48⟩,
      ⟨22,23,45,43,47⟩, ⟨24,30,31,39,46⟩, ⟨25,27,58,44,66⟩, ⟨26,28,29,41,42⟩],65,67⟩
  | 5, 13 => ⟨[⟨5,19,69,34,59⟩, ⟨7,18,68,35,58⟩, ⟨8,20,65,36,57⟩, ⟨9,17,67,37,56⟩,
      ⟨10,21,62,38,55⟩, ⟨11,16,66,39,54⟩, ⟨12,22,60,41,53⟩, ⟨13,15,64,40,52⟩,
      ⟨14,23,61,47,51⟩, ⟨24,25,45,44,50⟩, ⟨26,31,63,49,71⟩, ⟨27,30,33,42,48⟩,
      ⟨28,29,32,43,46⟩],70,72⟩
  | 5, 14 => ⟨[⟨5,20,74,36,63⟩, ⟨7,19,73,37,62⟩, ⟨8,21,70,38,61⟩, ⟨9,18,72,39,60⟩,
      ⟨10,22,67,40,59⟩, ⟨11,17,71,41,58⟩, ⟨12,23,64,42,57⟩, ⟨13,24,65,46,56⟩,
      ⟨14,15,69,43,55⟩, ⟨16,25,66,53,54⟩, ⟨26,27,44,45,52⟩, ⟨28,30,68,51,75⟩,
      ⟨29,33,35,47,50⟩, ⟨31,32,34,48,49⟩],76,77⟩
  | 5, 15 => ⟨[⟨5,21,78,38,66⟩, ⟨7,20,77,39,65⟩, ⟨8,22,74,40,64⟩, ⟨9,19,76,41,63⟩,
      ⟨10,23,71,42,62⟩, ⟨11,18,75,43,61⟩, ⟨12,24,68,44,60⟩, ⟨13,25,67,46,59⟩,
      ⟨14,16,73,45,58⟩, ⟨15,17,72,47,57⟩, ⟨26,27,55,52,56⟩, ⟨28,35,70,54,79⟩,
      ⟨29,36,37,49,53⟩, ⟨30,32,69,51,80⟩, ⟨31,33,34,48,50⟩],81,82⟩
  | 5, 16 => ⟨[⟨5,22,83,40,70⟩, ⟨7,21,82,41,69⟩, ⟨8,23,79,42,68⟩, ⟨9,20,81,43,67⟩,
      ⟨10,24,76,44,66⟩, ⟨11,19,80,45,65⟩, ⟨12,25,73,46,64⟩, ⟨13,26,71,47,63⟩,
      ⟨14,18,78,48,62⟩, ⟨15,27,72,53,61⟩, ⟨16,17,77,50,60⟩, ⟨28,30,55,54,59⟩,
      ⟨29,38,75,58,84⟩, ⟨31,36,39,49,57⟩, ⟨32,34,37,51,52⟩, ⟨33,35,74,56,86⟩],85,87⟩
  | 5, 17 => ⟨[⟨5,23,88,42,74⟩, ⟨7,22,87,43,73⟩, ⟨8,24,84,44,72⟩, ⟨9,21,86,45,71⟩,
      ⟨10,25,81,46,70⟩, ⟨11,20,85,47,69⟩, ⟨12,26,78,48,68⟩, ⟨13,27,76,49,67⟩,
      ⟨14,19,83,50,66⟩, ⟨15,28,75,53,65⟩, ⟨16,17,82,51,64⟩, ⟨18,29,77,61,63⟩,
      ⟨30,33,54,55,62⟩, ⟨31,38,80,60,89⟩, ⟨32,39,40,52,59⟩, ⟨34,36,79,58,91⟩,
      ⟨35,37,41,56,57⟩],90,92⟩
  | 5, 18 => ⟨[⟨5,22,91,43,75⟩, ⟨7,21,90,44,74⟩, ⟨8,23,87,45,73⟩, ⟨9,20,89,46,72⟩,
      ⟨10,24,84,47,71⟩, ⟨11,19,88,48,70⟩, ⟨12,25,82,50,69⟩, ⟨13,26,80,51,68⟩,
      ⟨14,27,78,52,67⟩, ⟨15,18,86,53,66⟩, ⟨16,28,76,55,65⟩, ⟨17,29,77,59,64⟩,
      ⟨30,38,49,54,63⟩, ⟨31,39,85,62,93⟩, ⟨32,40,81,61,92⟩, ⟨33,41,42,56,60⟩,
      ⟨34,35,83,58,94⟩, ⟨36,37,79,57,95⟩],96,97⟩
  | 5, 19 => ⟨[⟨5,23,96,45,79⟩, ⟨7,22,95,46,78⟩, ⟨8,24,93,48,77⟩, ⟨9,25,91,49,76⟩,
      ⟨10,21,94,50,75⟩, ⟨11,26,88,51,74⟩, ⟨12,27,86,52,73⟩, ⟨13,20,92,53,72⟩,
      ⟨14,28,83,54,71⟩, ⟨15,29,81,55,70⟩, ⟨16,19,90,56,69⟩, ⟨17,30,80,59,68⟩,
      ⟨18,31,82,64,67⟩, ⟨32,42,89,66,97⟩, ⟨33,43,87,65,98⟩, ⟨34,39,47,57,63⟩,
      ⟨35,41,44,58,62⟩, ⟨36,40,84,61,99⟩, ⟨37,38,85,60,100⟩],101,102⟩
  | 5, 20 => ⟨[⟨5,24,100,47,82⟩, ⟨7,23,99,48,81⟩, ⟨8,25,96,49,80⟩, ⟨9,22,98,50,79⟩,
      ⟨10,26,93,51,78⟩, ⟨11,21,97,52,77⟩, ⟨12,27,90,53,76⟩, ⟨13,28,88,54,75⟩,
      ⟨14,20,95,55,74⟩, ⟨15,29,85,56,73⟩, ⟨16,19,94,57,72⟩, ⟨17,30,83,59,71⟩,
      ⟨18,31,86,65,70⟩, ⟨32,34,63,60,69⟩, ⟨33,44,92,68,101⟩, ⟨35,43,91,67,102⟩,
      ⟨36,42,46,58,66⟩, ⟨37,41,89,64,103⟩, ⟨38,40,45,61,62⟩, ⟨39,84,87,104,106⟩],105,107⟩
  | 5, 21 => ⟨[⟨5,25,105,49,86⟩, ⟨7,24,104,50,85⟩, ⟨8,26,101,51,84⟩, ⟨9,23,103,52,83⟩,
      ⟨10,27,98,53,82⟩, ⟨11,22,102,54,81⟩, ⟨12,28,95,55,80⟩, ⟨13,29,93,56,79⟩,
      ⟨14,21,100,57,78⟩, ⟨15,30,90,58,77⟩, ⟨16,20,99,59,76⟩, ⟨17,31,87,60,75⟩,
      ⟨18,32,88,64,74⟩, ⟨19,33,89,68,73⟩, ⟨34,39,61,62,72⟩, ⟨35,45,97,71,106⟩,
      ⟨36,46,96,70,108⟩, ⟨37,47,48,63,69⟩, ⟨38,42,94,67,107⟩, ⟨40,43,92,66,109⟩,
      ⟨41,44,91,65,111⟩],110,112⟩
  | 5, 22 => ⟨[⟨5,26,110,51,90⟩, ⟨7,25,109,52,89⟩, ⟨8,27,106,53,88⟩, ⟨9,24,108,54,87⟩,
      ⟨10,28,103,55,86⟩, ⟨11,23,107,56,85⟩, ⟨12,29,100,57,84⟩, ⟨13,30,99,59,83⟩,
      ⟨14,31,97,60,82⟩, ⟨15,22,105,61,81⟩, ⟨16,32,94,62,80⟩, ⟨17,21,104,63,79⟩,
      ⟨18,33,91,64,78⟩, ⟨19,34,92,68,77⟩, ⟨20,35,93,72,76⟩, ⟨36,46,58,65,75⟩,
      ⟨37,47,101,74,111⟩, ⟨38,45,102,73,112⟩, ⟨39,48,50,66,71⟩, ⟨40,49,95,70,114⟩,
      ⟨41,43,98,69,113⟩, ⟨42,44,96,67,115⟩],116,117⟩
  | 5, 23 => ⟨[⟨5,27,114,53,93⟩, ⟨7,26,113,54,92⟩, ⟨8,28,110,55,91⟩, ⟨9,25,112,56,90⟩,
      ⟨10,29,107,57,89⟩, ⟨11,24,111,58,88⟩, ⟨12,30,104,59,87⟩, ⟨13,31,102,60,86⟩,
      ⟨14,23,109,61,85⟩, ⟨15,32,99,62,84⟩, ⟨16,22,108,63,83⟩, ⟨17,33,96,64,82⟩,
      ⟨18,34,94,65,81⟩, ⟨19,21,106,66,80⟩, ⟨20,35,95,71,79⟩, ⟨36,38,76,72,78⟩,
      ⟨37,50,105,77,115⟩, ⟨39,49,103,75,116⟩, ⟨40,51,52,69,74⟩, ⟨41,48,101,73,117⟩,
      ⟨42,46,100,70,118⟩, ⟨43,45,47,67,68⟩, ⟨44,97,98,119,120⟩],121,122⟩
  | 5, 24 => ⟨[⟨5,28,119,55,97⟩, ⟨7,27,118,56,96⟩, ⟨8,29,115,57,95⟩, ⟨9,26,117,58,94⟩,
      ⟨10,30,112,59,93⟩, ⟨11,25,116,60,92⟩, ⟨12,31,109,61,91⟩, ⟨13,32,107,62,90⟩,
      ⟨14,24,114,63,89⟩, ⟨15,33,104,64,88⟩, ⟨16,23,113,65,87⟩, ⟨17,34,101,66,86⟩,
      ⟨18,35,99,67,85⟩, ⟨19,22,111,68,84⟩, ⟨20,36,98,71,83⟩, ⟨21,37,100,76,82⟩,
      ⟨38,39,74,70,81⟩, ⟨40,50,110,80,120⟩, ⟨41,51,108,79,121⟩, ⟨42,52,53,69,78⟩,
      ⟨43,54,102,77,122⟩, ⟨44,48,106,75,123⟩, ⟨45,47,105,73,124⟩, ⟨46,49,103,72,126⟩],125,127⟩
  | 5, 25 => ⟨[⟨5,29,124,57,101⟩, ⟨7,28,123,58,100⟩, ⟨8,30,120,59,99⟩, ⟨9,27,122,60,98⟩,
      ⟨10,31,117,61,97⟩, ⟨11,26,121,62,96⟩, ⟨12,32,114,63,95⟩, ⟨13,33,112,64,94⟩,
      ⟨14,25,119,65,93⟩, ⟨15,34,109,66,92⟩, ⟨16,24,118,67,91⟩, ⟨17,35,106,68,90⟩,
      ⟨18,36,104,69,89⟩, ⟨19,23,116,70,88⟩, ⟨20,37,102,72,87⟩, ⟨21,38,103,76,86⟩,
      ⟨22,39,105,81,85⟩, ⟨40,46,71,73,84⟩, ⟨41,52,115,83,125⟩, ⟨42,53,113,82,126⟩,
      ⟨43,54,110,80,127⟩, ⟨44,55,108,79,128⟩, ⟨45,51,56,74,78⟩, ⟨47,48,111,77,129⟩,
      ⟨49,50,107,75,131⟩],130,132⟩
  | 5, 26 => ⟨[⟨5,30,129,59,105⟩, ⟨7,29,128,60,104⟩, ⟨8,31,125,61,103⟩, ⟨9,28,127,62,102⟩,
      ⟨10,32,122,63,101⟩, ⟨11,27,126,64,100⟩, ⟨12,33,119,65,99⟩, ⟨13,34,117,66,98⟩,
      ⟨14,35,116,68,97⟩, ⟨15,26,124,69,96⟩, ⟨16,36,113,70,95⟩, ⟨17,25,123,71,94⟩,
      ⟨18,37,110,72,93⟩, ⟨19,38,108,73,92⟩, ⟨20,24,121,74,91⟩, ⟨21,39,106,76,90⟩,
      ⟨22,40,107,80,89⟩, ⟨23,41,109,85,88⟩, ⟨42,53,67,75,87⟩, ⟨43,54,120,86,131⟩,
      ⟨44,52,118,84,130⟩, ⟨45,55,115,83,132⟩, ⟨46,56,57,77,82⟩, ⟨47,58,111,81,135⟩,
      ⟨48,50,114,79,133⟩, ⟨49,51,112,78,134⟩],136,137⟩
  | 5, 27 => ⟨[⟨5,31,133,61,108⟩, ⟨7,30,132,62,107⟩, ⟨8,32,129,63,106⟩, ⟨9,29,131,64,105⟩,
      ⟨10,33,126,65,104⟩, ⟨11,28,130,66,103⟩, ⟨12,34,123,67,102⟩, ⟨13,35,121,68,101⟩,
      ⟨14,27,128,69,100⟩, ⟨15,36,118,70,99⟩, ⟨16,26,127,71,98⟩, ⟨17,37,115,72,97⟩,
      ⟨18,38,113,73,96⟩, ⟨19,25,125,74,95⟩, ⟨20,39,110,75,94⟩, ⟨21,24,124,76,93⟩,
      ⟨22,40,109,79,92⟩, ⟨23,41,111,84,91⟩, ⟨42,43,88,83,90⟩, ⟨44,57,122,89,134⟩,
      ⟨45,58,119,87,135⟩, ⟨46,56,120,86,136⟩, ⟨47,55,60,77,85⟩, ⟨48,53,59,78,82⟩,
      ⟨49,52,117,81,137⟩, ⟨50,54,114,80,138⟩, ⟨51,112,116,139,140⟩],141,142⟩
  | 5, 28 => ⟨[⟨5,34,140,64,115⟩, ⟨7,33,139,65,114⟩, ⟨8,35,136,66,113⟩, ⟨9,32,138,67,112⟩,
      ⟨10,36,133,68,111⟩, ⟨11,31,137,69,110⟩, ⟨12,37,130,70,109⟩, ⟨13,38,128,71,108⟩,
      ⟨14,30,135,72,107⟩, ⟨15,39,125,73,106⟩, ⟨16,29,134,74,105⟩, ⟨17,40,122,75,104⟩,
      ⟨18,41,120,76,103⟩, ⟨19,28,132,77,102⟩, ⟨20,42,117,78,101⟩, ⟨21,27,131,79,100⟩,
      ⟨22,43,116,82,99⟩, ⟨23,26,129,80,98⟩, ⟨24,44,118,89,97⟩, ⟨25,45,119,93,96⟩,
      ⟨46,47,85,83,95⟩, ⟨48,60,127,94,141⟩, ⟨49,59,126,92,142⟩, ⟨50,61,123,91,143⟩,
      ⟨51,57,63,81,90⟩, ⟨52,56,124,88,144⟩, ⟨53,58,62,86,87⟩, ⟨54,55,121,84,146⟩],145,147⟩
  | 5, 29 => ⟨[⟨5,35,145,66,119⟩, ⟨7,34,144,67,118⟩, ⟨8,36,141,68,117⟩, ⟨9,33,143,69,116⟩,
      ⟨10,37,138,70,115⟩, ⟨11,32,142,71,114⟩, ⟨12,38,135,72,113⟩, ⟨13,39,133,73,112⟩,
      ⟨14,31,140,74,111⟩, ⟨15,40,130,75,110⟩, ⟨16,30,139,76,109⟩, ⟨17,41,127,77,108⟩,
      ⟨18,42,125,78,107⟩, ⟨19,29,137,79,106⟩, ⟨20,43,122,80,105⟩, ⟨21,44,121,82,104⟩,
      ⟨22,28,136,83,103⟩, ⟨23,45,120,86,102⟩, ⟨24,27,134,84,101⟩, ⟨25,46,123,94,100⟩,
      ⟨26,47,124,98,99⟩, ⟨48,53,81,85,97⟩, ⟨49,61,132,96,146⟩, ⟨50,62,131,95,148⟩,
      ⟨51,60,129,93,147⟩, ⟨52,63,64,87,92⟩, ⟨54,58,128,91,149⟩, ⟨55,59,65,89,90⟩,
      ⟨56,57,126,88,151⟩],150,152⟩
  | 5, 30 => ⟨[⟨5,53,142,97,103⟩, ⟨7,59,135,83,118⟩, ⟨8,22,147,72,105⟩, ⟨9,21,141,71,100⟩,
      ⟨10,14,146,69,101⟩, ⟨11,36,145,86,106⟩, ⟨12,34,148,73,121⟩, ⟨13,33,144,92,98⟩,
      ⟨15,66,132,104,109⟩, ⟨16,17,134,68,99⟩, ⟨18,52,140,94,116⟩, ⟨19,51,127,87,110⟩,
      ⟨20,65,138,111,112⟩, ⟨23,27,125,82,93⟩, ⟨24,30,129,75,108⟩, ⟨25,61,139,74,151⟩,
      ⟨26,43,137,89,117⟩, ⟨28,54,126,85,123⟩, ⟨29,49,130,88,120⟩, ⟨31,35,150,102,114⟩,
      ⟨32,45,143,107,113⟩, ⟨37,63,131,77,154⟩, ⟨38,46,133,95,122⟩, ⟨39,57,149,90,155⟩,
      ⟨40,50,76,70,96⟩, ⟨41,67,128,84,152⟩, ⟨42,56,136,81,153⟩, ⟨44,55,58,78,79⟩,
      ⟨47,60,64,80,91⟩, ⟨48,62,124,115,119⟩],156,157⟩
  | 5, 31 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,69,103,84,104⟩, ⟨17,63,105,79,106⟩,
      ⟨18,66,107,83,108⟩, ⟨19,67,109,85,110⟩, ⟨20,72,111,91,112⟩, ⟨21,60,113,80,114⟩,
      ⟨22,55,115,76,116⟩, ⟨23,73,117,95,118⟩, ⟨24,52,119,75,120⟩, ⟨25,53,121,77,122⟩,
      ⟨26,65,123,90,124⟩, ⟨27,48,125,74,126⟩, ⟨28,54,127,81,128⟩, ⟨29,70,129,98,130⟩,
      ⟨30,49,131,78,132⟩, ⟨31,64,133,94,134⟩, ⟨32,71,135,102,136⟩, ⟨33,61,137,93,138⟩,
      ⟨34,68,139,101,140⟩, ⟨35,62,141,96,142⟩, ⟨36,51,143,86,144⟩, ⟨37,56,145,92,146⟩,
      ⟨38,45,147,82,148⟩, ⟨39,50,149,88,150⟩, ⟨40,58,151,97,152⟩, ⟨41,59,153,99,154⟩,
      ⟨42,46,155,87,156⟩, ⟨43,47,157,89,158⟩, ⟨44,57,159,100,160⟩],161,162⟩
  | 5, 34 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,58,112,73,113⟩, ⟨17,66,114,82,115⟩,
      ⟨18,90,116,107,117⟩, ⟨19,86,118,104,119⟩, ⟨20,65,120,84,121⟩, ⟨21,69,122,89,123⟩,
      ⟨22,62,124,83,125⟩, ⟨23,70,126,92,127⟩, ⟨24,64,128,87,129⟩, ⟨25,56,130,80,131⟩,
      ⟨26,54,132,79,133⟩, ⟨27,74,134,100,135⟩, ⟨28,75,136,102,137⟩, ⟨29,67,138,95,139⟩,
      ⟨30,68,140,97,141⟩, ⟨31,78,142,108,143⟩, ⟨32,50,144,81,145⟩, ⟨33,71,146,103,147⟩,
      ⟨34,76,148,109,149⟩, ⟨35,77,150,111,151⟩, ⟨36,53,152,88,153⟩, ⟨37,49,154,85,155⟩,
      ⟨38,61,156,98,157⟩, ⟨39,72,158,110,159⟩, ⟨40,57,160,96,161⟩, ⟨41,51,162,91,163⟩,
      ⟨42,52,164,93,165⟩, ⟨43,59,166,101,167⟩, ⟨44,63,168,106,169⟩, ⟨45,55,170,99,171⟩,
      ⟨46,60,172,105,173⟩, ⟨47,48,174,94,175⟩],176,177⟩
  | 5, 38 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,79,124,94,125⟩, ⟨17,98,126,114,127⟩,
      ⟨18,75,128,92,129⟩, ⟨19,54,130,72,131⟩, ⟨20,103,132,122,133⟩, ⟨21,73,134,93,135⟩,
      ⟨22,70,136,91,137⟩, ⟨23,88,138,110,139⟩, ⟨24,78,140,101,141⟩, ⟨25,52,142,76,143⟩,
      ⟨26,60,144,85,145⟩, ⟨27,80,146,106,147⟩, ⟨28,63,148,90,149⟩, ⟨29,74,150,102,151⟩,
      ⟨30,53,152,82,153⟩, ⟨31,89,154,119,155⟩, ⟨32,64,156,95,157⟩, ⟨33,77,158,109,159⟩,
      ⟨34,84,160,117,161⟩, ⟨35,86,162,120,163⟩, ⟨36,61,164,96,165⟩, ⟨37,87,166,123,167⟩,
      ⟨38,81,168,118,169⟩, ⟨39,83,170,121,171⟩, ⟨40,58,172,97,173⟩, ⟨41,71,174,111,175⟩,
      ⟨42,67,176,108,177⟩, ⟨43,65,178,107,179⟩, ⟨44,56,180,99,181⟩, ⟨45,69,182,113,183⟩,
      ⟨46,55,184,100,185⟩, ⟨47,59,186,105,187⟩, ⟨48,57,188,104,189⟩, ⟨49,68,190,116,191⟩,
      ⟨50,66,192,115,193⟩, ⟨51,62,194,112,195⟩],196,197⟩
  | 5, 42 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,116,136,131,137⟩, ⟨17,117,138,133,139⟩,
      ⟨18,102,140,119,141⟩, ⟨19,59,142,77,143⟩, ⟨20,64,144,83,145⟩, ⟨21,66,146,86,147⟩,
      ⟨22,67,148,88,149⟩, ⟨23,85,150,107,151⟩, ⟨24,78,152,101,153⟩, ⟨25,71,154,95,155⟩,
      ⟨26,100,156,125,157⟩, ⟨27,96,158,122,159⟩, ⟨28,76,160,103,161⟩, ⟨29,92,162,120,163⟩,
      ⟨30,70,164,99,165⟩, ⟨31,82,166,112,167⟩, ⟨32,87,168,118,169⟩, ⟨33,61,170,93,171⟩,
      ⟨34,72,172,105,173⟩, ⟨35,60,174,94,175⟩, ⟨36,89,176,124,177⟩, ⟨37,98,178,134,179⟩,
      ⟨38,91,180,128,181⟩, ⟨39,97,182,135,183⟩, ⟨40,65,184,104,185⟩, ⟨41,68,186,108,187⟩,
      ⟨42,73,188,114,189⟩, ⟨43,90,190,132,191⟩, ⟨44,80,192,123,193⟩, ⟨45,62,194,106,195⟩,
      ⟨46,84,196,129,197⟩, ⟨47,69,198,115,199⟩, ⟨48,74,200,121,201⟩, ⟨49,79,202,127,203⟩,
      ⟨50,81,204,130,205⟩, ⟨51,63,206,113,207⟩, ⟨52,75,208,126,209⟩, ⟨53,57,210,109,211⟩,
      ⟨54,58,212,111,213⟩, ⟨55,56,214,110,215⟩],216,217⟩
  | _, _ => ⟨[],0,0⟩

end PentagonTable
end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (q:=0) (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

/- EvenPentagonCertificates -/
section
namespace TwoHams.EvenPentagons

private def trade (P : PentagonPlan) (remove : List ℕ) (insert : List PentagonRow) (u v : ℕ) : PentagonPlan :=
  ⟨(P.rows.zipIdx.filterMap fun (r,i) => if i∈remove then none else some r) ++ insert,u,v⟩

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else if w=6 ∧ s=0 then 4 else s

def bounded (w r : ℕ) := r ≤ PentagonTable.limit w ∨ r < seed w r ∨
  r-seed w r < 2*(w+5*seed w r+2)-1

private def plan (w r : ℕ) : PentagonPlan := match w,r with
  | 4,2 => trade (PentagonTable.plan 4 2) [0] [⟨5,8,14,11,16⟩] 7 9
  | 4,6 => trade (PentagonTable.plan 4 6) [2] [⟨9,12,34,19,36⟩] 31 33
  | 4,10 => trade (PentagonTable.plan 4 10) [9] [⟨9,27,54,34,56⟩] 53 55
  | 4,14 => trade (PentagonTable.plan 4 14) [13] [⟨8,40,74,46,76⟩] 73 75
  | 4,18 => trade (PentagonTable.plan 4 18) [17] [⟨18,42,94,58,96⟩] 93 95
  | 5,1 => trade (PentagonTable.plan 5 1) [0] [⟨5,8,10,11,12⟩] 7 9
  | 5,5 => trade (PentagonTable.plan 5 5) [0,1] [⟨9,19,26,24,30⟩,⟨11,23,29,31,32⟩] 5 7
  | 5,9 => trade (PentagonTable.plan 5 9) [0,1] [⟨13,41,45,47,52⟩,⟨14,26,37,27,50⟩] 5 7
  | 5,13 => trade (PentagonTable.plan 5 13) [0,4] [⟨5,59,70,62,72⟩,⟨10,38,55,34,69⟩] 19 21
  | 5,17 => trade (PentagonTable.plan 5 17) [0,3] [⟨5,42,88,45,90⟩,⟨9,71,86,74,92⟩] 21 23
  | 5,21 => trade (PentagonTable.plan 5 21) [0,1] [⟨24,50,85,49,110⟩,⟨25,86,105,104,112⟩] 5 7
  | 5,25 => trade (PentagonTable.plan 5 25) [17] [⟨40,46,130,84,132⟩] 71 73
  | 5,29 => trade (PentagonTable.plan 5 29) [0,2] [⟨5,68,145,66,152⟩,⟨8,36,141,35,150⟩] 117 119
  | _,_ => PentagonTable.plan w r

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plans4 (r : ℕ) (early : bounded 4 r) (e6 : ¬(4=6 ∧ r=0))
    (e8 : ¬(4=8 ∧ r=1)) : EvenPentagonPlan 4 r := by
  by_cases edited : r=2 ∨ r=6 ∨ r=10 ∨ r=14 ∨ r=18
  · refine ⟨plan 4 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases edited with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have list : r=0 ∨ r=1 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=12 ∨ r=13 ∨ r=16 ∨ r=17 ∨ r=20 ∨ r=21 ∨ r=24 ∨ r=25 ∨ r=28 ∨ r=29 ∨ r=32 ∨ r=36 ∨ r=40 := by
      simp only [bounded,seed,PentagonTable.limit] at early
      split_ifs at early <;> omega
    refine ⟨PentagonTable.plan 4 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plans5 (r : ℕ) (early : bounded 5 r) (e6 : ¬(5=6 ∧ r=0))
    (e8 : ¬(5=8 ∧ r=1)) : EvenPentagonPlan 5 r := by
  by_cases edited : r=1 ∨ r=5 ∨ r=9 ∨ r=13 ∨ r=17 ∨ r=21 ∨ r=25 ∨ r=29
  · refine ⟨plan 5 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases edited with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have list : r=0 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=30 ∨ r=31 ∨ r=34 ∨ r=38 ∨ r=42 := by
      simp only [bounded,seed,PentagonTable.limit] at early
      split_ifs at early <;> omega
    refine ⟨PentagonTable.plan 5 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem plans {w r : ℕ} (finite : ∀ s, bounded w s → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → EvenPentagonPlan w s) (lo : 4 ≤ w) (hi : w ≤ 8) (e6 : ¬(w=6 ∧ r=0))
    (e8 : ¬(w=8 ∧ r=1)) : EvenPentagonPlan w r := by
  by_cases b : bounded w r
  · exact finite r b e6 e8
  let s := seed w r
  have bound : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := by unfold bounded at b; dsimp [s]; omega
  have low : bounded w s := by
    left
    interval_cases w <;> simp [s,seed,PentagonTable.limit] <;> split_ifs <;> omega
  have p := finite s low (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs; omega)
    (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs <;> omega)
  have cong : (r-s)%4=(2*(w+5*s+2)-1)%4 := by
    dsimp [s,seed] at bound ⊢
    split_ifs at bound ⊢ <;> omega
  have all := p.extend (odd_langford_pentagons (by omega) bound.2 cong)
  simpa only [Nat.add_sub_of_le bound.1] using all

end TwoHams.EvenPentagons
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case1Proof : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H1]
  intro n ev hn inst w s h lo hi hh total e6 e8
  have finite (a : ℕ) (bd : EvenPentagons.bounded w a) (x : ¬(w=6 ∧ a=0)) (y : ¬(w=8 ∧ a=1)) : EvenPentagonPlan w a := by
    interval_cases w
    · exact EvenPentagons.plans4 a bd x y
    · exact EvenPentagons.plans5 a bd x y
  obtain ⟨P,valid,ok⟩ := EvenPentagons.plans finite (by omega) (by omega) e6 e8
  exact P.realizes_even ev hn valid ok hh total

end OMACombCase1


namespace OMACombCase2

-- adapted from proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H2.lean by @aliuyar1234

/-! Even-order cycle decompositions. -/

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

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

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

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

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

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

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

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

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

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- PentagonTables -/
section
namespace TwoHams
namespace PentagonTable

def plan : ℕ → ℕ → PentagonPlan
  | 6, 0 => ⟨[],6,8⟩
  | 6, 1 => ⟨[⟨6,8,9,10,13⟩],11,12⟩
  | 6, 2 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩],17,18⟩
  | 6, 3 => ⟨[⟨6,8,18,13,19⟩, ⟨9,12,17,16,22⟩, ⟨10,11,14,15,20⟩],21,23⟩
  | 6, 4 => ⟨[⟨6,12,16,15,19⟩, ⟨8,14,22,17,27⟩, ⟨9,11,23,18,25⟩, ⟨10,13,21,20,24⟩],26,28⟩
  | 6, 5 => ⟨[⟨6,8,27,19,22⟩, ⟨9,17,25,21,30⟩, ⟨10,11,26,18,29⟩, ⟨12,14,28,23,31⟩,
      ⟨13,15,16,20,24⟩],32,33⟩
  | 6, 6 => ⟨[⟨6,9,30,21,24⟩, ⟨8,19,33,25,35⟩, ⟨10,11,28,22,27⟩, ⟨12,17,31,26,34⟩,
      ⟨13,14,16,20,23⟩, ⟨15,18,32,29,36⟩],37,38⟩
  | 6, 7 => ⟨[⟨6,13,34,26,27⟩, ⟨8,19,36,23,40⟩, ⟨9,18,38,32,33⟩, ⟨10,12,31,24,29⟩,
      ⟨11,16,20,22,25⟩, ⟨14,21,37,30,42⟩, ⟨15,17,35,28,39⟩],41,43⟩
  | 6, 8 => ⟨[⟨6,11,38,24,31⟩, ⟨8,9,40,27,30⟩, ⟨10,14,33,28,29⟩, ⟨12,23,42,32,45⟩,
      ⟨13,17,43,36,37⟩, ⟨15,19,39,26,47⟩, ⟨16,21,41,34,44⟩, ⟨18,20,22,25,35⟩],46,48⟩
  | 6, 9 => ⟨[⟨6,11,45,26,36⟩, ⟨8,19,43,33,37⟩, ⟨9,12,46,27,40⟩, ⟨10,13,44,29,38⟩,
      ⟨14,18,47,28,51⟩, ⟨15,21,25,30,31⟩, ⟨16,22,42,39,41⟩, ⟨17,34,48,49,50⟩,
      ⟨20,23,24,32,35⟩],52,53⟩
  | 6, 10 => ⟨[⟨6,12,52,28,42⟩, ⟨8,20,49,33,44⟩, ⟨9,13,50,34,38⟩, ⟨10,11,48,29,40⟩,
      ⟨14,26,53,39,54⟩, ⟨15,24,47,30,56⟩, ⟨16,19,51,31,55⟩, ⟨17,21,46,41,43⟩,
      ⟨18,23,27,32,36⟩, ⟨22,25,35,37,45⟩],57,58⟩
  | 6, 11 => ⟨[⟨6,23,52,39,42⟩, ⟨8,14,58,33,47⟩, ⟨9,13,51,30,43⟩, ⟨10,17,54,40,41⟩,
      ⟨11,12,55,34,44⟩, ⟨15,21,36,35,37⟩, ⟨16,25,56,38,59⟩, ⟨18,26,50,46,48⟩,
      ⟨19,20,53,32,60⟩, ⟨22,28,57,45,62⟩, ⟨24,27,29,31,49⟩],61,63⟩
  | 6, 12 => ⟨[⟨6,22,62,40,50⟩, ⟨8,18,54,39,41⟩, ⟨9,16,60,42,43⟩, ⟨10,17,58,38,47⟩,
      ⟨11,19,56,35,51⟩, ⟨12,30,36,32,46⟩, ⟨13,28,63,37,67⟩, ⟨14,25,59,45,53⟩,
      ⟨15,31,55,49,52⟩, ⟨20,21,26,33,34⟩, ⟨23,24,61,44,64⟩, ⟨27,29,57,48,65⟩],66,68⟩
  | 6, 13 => ⟨[⟨6,30,68,48,56⟩, ⟨8,21,67,39,57⟩, ⟨9,17,60,42,44⟩, ⟨10,15,58,40,43⟩,
      ⟨11,31,65,53,54⟩, ⟨12,29,63,49,55⟩, ⟨13,35,62,41,69⟩, ⟨14,26,33,36,37⟩,
      ⟨16,19,66,50,51⟩, ⟨18,22,59,47,52⟩, ⟨20,24,64,38,70⟩, ⟨23,32,61,45,71⟩,
      ⟨25,27,28,34,46⟩],72,73⟩
  | 6, 14 => ⟨[⟨6,23,71,42,58⟩, ⟨8,20,70,48,50⟩, ⟨9,36,73,56,62⟩, ⟨10,28,68,51,55⟩,
      ⟨11,34,64,52,57⟩, ⟨12,31,33,37,39⟩, ⟨13,16,60,40,49⟩, ⟨14,25,67,47,59⟩,
      ⟨15,21,63,45,54⟩, ⟨17,19,66,41,61⟩, ⟨18,29,72,44,75⟩, ⟨22,30,65,43,74⟩,
      ⟨24,32,35,38,53⟩, ⟨26,27,69,46,76⟩],77,78⟩
  | 6, 15 => ⟨[⟨6,21,77,50,54⟩, ⟨8,23,76,51,56⟩, ⟨9,24,71,44,60⟩, ⟨10,36,67,48,65⟩,
      ⟨11,30,68,46,63⟩, ⟨12,20,75,45,62⟩, ⟨13,37,72,42,80⟩, ⟨14,34,73,55,66⟩,
      ⟨15,17,74,47,59⟩, ⟨16,18,61,43,52⟩, ⟨19,27,69,57,58⟩, ⟨22,26,33,40,41⟩,
      ⟨25,32,78,53,82⟩, ⟨28,29,31,39,49⟩, ⟨35,38,70,64,79⟩],81,83⟩
  | 6, 16 => ⟨[⟨6,20,78,48,56⟩, ⟨8,32,70,42,68⟩, ⟨9,34,77,54,66⟩, ⟨10,16,74,47,53⟩,
      ⟨11,12,79,43,59⟩, ⟨13,30,69,55,57⟩, ⟨14,19,73,46,60⟩, ⟨15,23,76,51,63⟩,
      ⟨17,24,82,40,83⟩, ⟨18,38,81,50,87⟩, ⟨21,29,72,58,64⟩, ⟨22,27,80,44,85⟩,
      ⟨25,45,75,61,84⟩, ⟨26,31,36,41,52⟩, ⟨28,33,71,65,67⟩, ⟨35,37,39,49,62⟩],86,88⟩
  | 6, 17 => ⟨[⟨6,18,84,46,62⟩, ⟨8,29,85,54,68⟩, ⟨9,20,88,47,70⟩, ⟨10,12,81,44,59⟩,
      ⟨11,21,77,53,56⟩, ⟨13,14,80,52,55⟩, ⟨15,60,79,64,90⟩, ⟨16,37,76,58,71⟩,
      ⟨17,24,82,51,72⟩, ⟨19,28,87,61,73⟩, ⟨22,32,41,45,50⟩, ⟨23,30,78,65,66⟩,
      ⟨25,40,83,57,91⟩, ⟨26,31,35,43,49⟩, ⟨27,34,75,67,69⟩, ⟨33,36,42,48,63⟩,
      ⟨38,39,86,74,89⟩],92,93⟩
  | 6, 18 => ⟨[⟨6,34,83,48,75⟩, ⟨8,17,86,50,61⟩, ⟨9,41,77,56,71⟩, ⟨10,30,80,52,68⟩,
      ⟨11,39,78,58,70⟩, ⟨12,33,90,66,69⟩, ⟨13,38,81,65,67⟩, ⟨14,35,87,44,92⟩,
      ⟨15,26,82,60,63⟩, ⟨16,28,85,55,74⟩, ⟨18,42,84,49,95⟩, ⟨19,20,88,54,73⟩,
      ⟨21,29,76,62,64⟩, ⟨22,32,91,51,94⟩, ⟨23,31,37,45,46⟩, ⟨24,27,89,47,93⟩,
      ⟨25,43,57,53,72⟩, ⟨36,40,79,59,96⟩],97,98⟩
  | 6, 19 => ⟨[⟨6,25,80,52,59⟩, ⟨8,36,85,50,79⟩, ⟨9,17,89,57,58⟩, ⟨10,37,96,68,75⟩,
      ⟨11,20,94,61,64⟩, ⟨12,22,84,48,70⟩, ⟨13,27,92,54,78⟩, ⟨14,31,81,49,77⟩,
      ⟨15,16,86,51,66⟩, ⟨18,30,82,63,67⟩, ⟨19,35,91,69,76⟩, ⟨21,39,87,73,74⟩,
      ⟨23,45,90,60,98⟩, ⟨24,38,56,46,72⟩, ⟨26,83,93,100,102⟩, ⟨28,40,44,47,65⟩,
      ⟨29,33,88,53,97⟩, ⟨32,42,43,55,62⟩, ⟨34,41,95,71,99⟩],101,103⟩
  | 6, 20 => ⟨[⟨6,25,100,61,70⟩, ⟨8,24,96,60,68⟩, ⟨9,13,93,57,58⟩, ⟨10,31,94,62,73⟩,
      ⟨11,21,98,59,71⟩, ⟨12,28,89,55,74⟩, ⟨14,44,86,64,80⟩, ⟨15,29,101,66,79⟩,
      ⟨16,36,99,48,103⟩, ⟨17,18,91,51,75⟩, ⟨19,54,92,63,102⟩, ⟨20,35,88,65,78⟩,
      ⟨22,27,87,67,69⟩, ⟨23,37,97,52,105⟩, ⟨26,47,85,77,81⟩, ⟨30,34,90,50,104⟩,
      ⟨32,38,95,82,83⟩, ⟨33,46,84,56,107⟩, ⟨39,40,42,49,72⟩, ⟨41,43,45,53,76⟩],106,108⟩
  | 6, 21 => ⟨[⟨6,27,99,51,81⟩, ⟨8,93,97,87,111⟩, ⟨9,33,98,55,85⟩, ⟨10,39,102,69,82⟩,
      ⟨11,15,95,59,62⟩, ⟨12,29,101,66,76⟩, ⟨13,35,100,73,75⟩, ⟨14,42,104,74,86⟩,
      ⟨16,19,106,52,89⟩, ⟨17,25,91,63,70⟩, ⟨18,38,107,54,109⟩, ⟨20,44,71,58,77⟩,
      ⟨21,37,94,72,80⟩, ⟨22,34,90,67,79⟩, ⟨23,31,92,68,78⟩, ⟨24,43,105,84,88⟩,
      ⟨26,47,96,61,108⟩, ⟨28,36,103,57,110⟩, ⟨30,40,50,56,64⟩, ⟨32,41,45,53,65⟩,
      ⟨46,48,49,60,83⟩],112,113⟩
  | 6, 22 => ⟨[⟨6,50,100,72,84⟩, ⟨8,28,106,68,74⟩, ⟨9,42,110,80,81⟩, ⟨10,107,111,113,115⟩,
      ⟨11,21,109,70,71⟩, ⟨12,46,94,59,93⟩, ⟨13,33,105,66,85⟩, ⟨14,29,103,67,79⟩,
      ⟨15,30,98,57,86⟩, ⟨16,25,104,54,91⟩, ⟨17,18,108,65,78⟩, ⟨19,41,96,64,92⟩,
      ⟨20,37,95,75,77⟩, ⟨22,26,97,62,83⟩, ⟨23,51,69,56,87⟩, ⟨24,44,47,55,60⟩,
      ⟨27,48,49,61,63⟩, ⟨31,32,99,73,89⟩, ⟨34,38,39,53,58⟩, ⟨35,36,101,82,90⟩,
      ⟨40,52,112,88,116⟩, ⟨43,45,102,76,114⟩],117,118⟩
  | 6, 23 => ⟨[⟨6,13,105,61,63⟩, ⟨8,46,114,79,89⟩, ⟨9,42,99,68,82⟩, ⟨10,40,104,74,80⟩,
      ⟨11,24,113,70,78⟩, ⟨12,36,116,71,93⟩, ⟨14,49,100,72,91⟩, ⟨15,29,110,73,81⟩,
      ⟨16,25,112,65,88⟩, ⟨17,31,103,57,94⟩, ⟨18,45,115,56,122⟩, ⟨19,51,107,59,118⟩,
      ⟨20,43,98,77,84⟩, ⟨21,34,106,66,95⟩, ⟨22,50,101,83,90⟩, ⟨23,26,87,67,69⟩,
      ⟨27,38,48,55,58⟩, ⟨28,52,102,86,96⟩, ⟨30,54,111,75,120⟩, ⟨32,53,108,76,117⟩,
      ⟨33,44,47,60,64⟩, ⟨35,37,109,62,119⟩, ⟨39,41,97,85,92⟩],121,123⟩
  | 6, 24 => ⟨[⟨6,105,117,101,127⟩, ⟨8,17,121,69,77⟩, ⟨9,29,120,76,82⟩, ⟨10,40,113,71,92⟩,
      ⟨11,14,112,65,72⟩, ⟨12,42,107,75,86⟩, ⟨13,35,118,67,99⟩, ⟨15,41,119,78,97⟩,
      ⟨16,51,114,85,96⟩, ⟨18,36,108,68,94⟩, ⟨19,27,115,66,95⟩, ⟨20,28,104,73,79⟩,
      ⟨21,23,116,62,98⟩, ⟨22,39,103,81,83⟩, ⟨24,49,56,59,70⟩, ⟨25,46,109,89,91⟩,
      ⟨26,45,47,58,60⟩, ⟨30,31,106,80,87⟩, ⟨32,34,122,63,125⟩, ⟨33,44,64,57,84⟩,
      ⟨37,43,55,61,74⟩, ⟨38,50,102,90,100⟩, ⟨48,54,110,88,124⟩, ⟨52,53,111,93,123⟩],126,128⟩
  | 6, 25 => ⟨[⟨6,23,120,58,91⟩, ⟨8,19,106,57,76⟩, ⟨9,35,105,66,83⟩, ⟨10,11,99,59,61⟩,
      ⟨12,29,116,65,92⟩, ⟨13,33,101,73,74⟩, ⟨14,21,118,63,90⟩, ⟨15,36,115,71,95⟩,
      ⟨16,39,97,75,77⟩, ⟨17,25,102,64,80⟩, ⟨18,26,110,70,84⟩, ⟨20,38,98,67,89⟩,
      ⟨22,37,100,72,87⟩, ⟨24,46,114,88,96⟩, ⟨27,28,104,78,81⟩, ⟨30,108,117,125,130⟩,
      ⟨31,109,111,124,127⟩, ⟨32,45,107,56,128⟩, ⟨34,54,119,85,122⟩, ⟨40,44,55,60,79⟩,
      ⟨41,47,103,62,129⟩, ⟨42,43,69,68,86⟩, ⟨48,50,121,93,126⟩, ⟨49,52,112,82,131⟩,
      ⟨51,53,113,94,123⟩],132,133⟩
  | 6, 26 => ⟨[⟨6,42,128,69,107⟩, ⟨8,9,118,67,68⟩, ⟨10,21,122,76,77⟩, ⟨11,47,117,86,89⟩,
      ⟨12,35,126,73,100⟩, ⟨13,16,120,66,83⟩, ⟨14,37,119,64,106⟩, ⟨15,19,116,70,80⟩,
      ⟨17,50,112,71,108⟩, ⟨18,48,130,61,135⟩, ⟨20,40,115,74,101⟩, ⟨22,31,127,84,96⟩,
      ⟨23,54,113,87,103⟩, ⟨24,53,121,62,136⟩, ⟨25,33,125,88,95⟩, ⟨26,60,111,93,104⟩,
      ⟨27,51,109,85,102⟩, ⟨28,30,131,91,98⟩, ⟨29,41,129,65,134⟩, ⟨32,44,110,92,94⟩,
      ⟨34,52,124,78,132⟩, ⟨36,79,123,105,133⟩, ⟨38,57,59,72,82⟩, ⟨39,43,114,97,99⟩,
      ⟨45,55,56,75,81⟩, ⟨46,49,58,63,90⟩],137,138⟩
  | 6, 27 => ⟨[⟨6,46,119,81,90⟩, ⟨8,42,129,73,106⟩, ⟨9,62,134,63,142⟩, ⟨10,39,130,84,95⟩,
      ⟨11,22,114,64,83⟩, ⟨12,37,113,71,91⟩, ⟨13,56,132,99,102⟩, ⟨14,16,116,68,78⟩,
      ⟨15,20,117,65,87⟩, ⟨17,26,122,72,93⟩, ⟨18,48,127,92,101⟩, ⟨19,44,128,88,103⟩,
      ⟨21,60,115,85,111⟩, ⟨23,29,124,66,110⟩, ⟨24,25,136,80,105⟩, ⟨27,47,123,89,108⟩,
      ⟨28,45,133,97,109⟩, ⟨30,33,131,82,112⟩, ⟨31,51,125,69,138⟩, ⟨32,58,126,77,139⟩,
      ⟨34,50,61,70,75⟩, ⟨35,38,121,96,98⟩, ⟨36,53,118,100,107⟩, ⟨40,59,120,79,140⟩,
      ⟨41,55,57,67,86⟩, ⟨43,49,76,74,94⟩, ⟨52,54,135,104,137⟩],141,143⟩
  | 6, 28 => ⟨[⟨6,46,135,92,95⟩, ⟨8,39,124,80,91⟩, ⟨9,16,121,71,75⟩, ⟨10,29,132,82,89⟩,
      ⟨11,53,120,69,115⟩, ⟨12,13,136,65,96⟩, ⟨14,51,137,99,103⟩, ⟨15,19,125,73,86⟩,
      ⟨17,28,127,84,88⟩, ⟨18,43,117,85,93⟩, ⟨20,24,133,83,94⟩, ⟨21,130,140,144,147⟩,
      ⟨22,64,128,102,112⟩, ⟨23,40,118,67,114⟩, ⟨25,47,139,104,107⟩, ⟨26,60,119,97,108⟩,
      ⟨27,55,129,98,113⟩, ⟨30,54,63,68,79⟩, ⟨31,33,72,66,70⟩, ⟨32,61,126,77,142⟩,
      ⟨34,42,141,101,116⟩, ⟨35,58,59,74,78⟩, ⟨36,49,134,109,110⟩, ⟨37,62,131,87,143⟩,
      ⟨38,50,123,100,111⟩, ⟨41,48,122,105,106⟩, ⟨44,56,57,76,81⟩, ⟨45,52,138,90,145⟩],146,148⟩
  | 6, 29 => ⟨[⟨6,49,135,85,105⟩, ⟨8,11,114,66,67⟩, ⟨9,61,119,78,111⟩, ⟨10,63,130,93,110⟩,
      ⟨12,26,115,71,82⟩, ⟨13,32,124,70,99⟩, ⟨14,30,131,74,101⟩, ⟨15,56,129,96,104⟩,
      ⟨16,43,138,97,100⟩, ⟨17,58,128,95,108⟩, ⟨18,22,121,80,81⟩, ⟨19,20,140,89,90⟩,
      ⟨21,44,113,87,91⟩, ⟨23,38,139,98,102⟩, ⟨24,62,134,75,145⟩, ⟨25,35,118,72,106⟩,
      ⟨27,28,125,86,94⟩, ⟨29,41,116,83,103⟩, ⟨31,33,112,69,107⟩, ⟨34,45,133,68,144⟩,
      ⟨36,126,136,148,150⟩, ⟨37,48,123,65,143⟩, ⟨39,60,132,84,147⟩, ⟨40,42,137,77,142⟩,
      ⟨46,51,55,64,88⟩, ⟨47,50,52,73,76⟩, ⟨53,117,127,146,151⟩, ⟨54,57,122,92,141⟩,
      ⟨59,79,120,109,149⟩],152,153⟩
  | 6, 30 => ⟨[⟨6,24,143,83,90⟩, ⟨8,56,127,88,103⟩, ⟨9,35,152,76,120⟩, ⟨10,129,136,119,156⟩,
      ⟨11,58,140,97,112⟩, ⟨12,54,147,100,113⟩, ⟨13,28,146,71,116⟩, ⟨14,22,131,72,95⟩,
      ⟨15,30,133,85,93⟩, ⟨16,33,150,73,126⟩, ⟨17,49,134,86,114⟩, ⟨18,66,149,80,153⟩,
      ⟨19,25,151,91,104⟩, ⟨20,27,138,84,101⟩, ⟨21,34,132,77,110⟩, ⟨23,53,137,96,117⟩,
      ⟨26,61,128,106,109⟩, ⟨29,47,144,105,115⟩, ⟨31,50,64,70,75⟩, ⟨32,40,139,89,122⟩,
      ⟨36,55,141,111,121⟩, ⟨37,46,148,107,124⟩, ⟨38,39,130,99,108⟩, ⟨41,65,135,118,123⟩,
      ⟨42,60,67,82,87⟩, ⟨43,92,145,125,155⟩, ⟨44,62,142,94,154⟩, ⟨45,51,57,74,79⟩,
      ⟨48,52,59,78,81⟩, ⟨63,68,69,98,102⟩],157,158⟩
  | 6, 31 => ⟨[⟨6,45,142,73,120⟩, ⟨8,55,140,85,118⟩, ⟨9,31,152,83,109⟩, ⟨10,43,153,79,127⟩,
      ⟨11,64,134,90,119⟩, ⟨12,27,146,84,101⟩, ⟨13,21,149,91,92⟩, ⟨14,25,157,96,100⟩,
      ⟨15,30,138,81,102⟩, ⟨16,18,137,82,89⟩, ⟨17,53,139,104,105⟩, ⟨19,20,154,76,117⟩,
      ⟨22,58,145,99,126⟩, ⟨23,52,136,98,113⟩, ⟨24,40,131,80,115⟩, ⟨26,44,156,103,123⟩,
      ⟨28,39,155,108,114⟩, ⟨29,54,132,86,129⟩, ⟨32,57,151,78,162⟩, ⟨33,67,69,75,94⟩,
      ⟨34,51,66,74,77⟩, ⟨35,36,148,97,122⟩, ⟨37,56,135,112,116⟩, ⟨38,60,133,107,124⟩,
      ⟨41,62,143,87,159⟩, ⟨42,61,150,95,158⟩, ⟨46,65,144,125,130⟩, ⟨47,59,147,93,160⟩,
      ⟨48,49,141,110,128⟩, ⟨50,63,70,72,111⟩, ⟨68,71,88,106,121⟩],161,163⟩
  | 6, 32 => ⟨[⟨6,23,150,77,102⟩, ⟨8,36,159,94,109⟩, ⟨9,60,154,92,131⟩, ⟨10,16,149,84,91⟩,
      ⟨11,72,137,103,117⟩, ⟨12,34,160,76,130⟩, ⟨13,71,147,108,123⟩, ⟨14,64,136,81,133⟩,
      ⟨15,45,143,99,104⟩, ⟨17,44,148,98,111⟩, ⟨18,31,157,86,120⟩, ⟨19,37,156,85,127⟩,
      ⟨20,42,135,97,100⟩, ⟨21,29,155,79,126⟩, ⟨22,49,141,93,119⟩, ⟨24,38,151,101,112⟩,
      ⟨25,66,138,114,115⟩, ⟨26,46,153,96,129⟩, ⟨27,68,145,106,134⟩, ⟨28,63,65,74,82⟩,
      ⟨30,51,83,75,89⟩, ⟨32,50,162,116,128⟩, ⟨33,41,140,90,124⟩, ⟨35,47,161,78,165⟩,
      ⟨39,62,158,95,164⟩, ⟨40,53,146,118,121⟩, ⟨43,58,142,80,163⟩, ⟨48,55,144,122,125⟩,
      ⟨52,54,139,113,132⟩, ⟨56,69,70,88,107⟩, ⟨57,67,73,87,110⟩, ⟨59,61,152,105,167⟩],166,168⟩
  | 6, 33 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,73,110,89,111⟩, ⟨18,67,112,84,113⟩,
      ⟨19,62,114,80,115⟩, ⟨20,60,116,79,117⟩, ⟨21,76,118,96,119⟩, ⟨22,78,120,99,121⟩,
      ⟨23,63,122,85,123⟩, ⟨24,59,124,82,125⟩, ⟨25,77,126,101,127⟩, ⟨26,69,128,94,129⟩,
      ⟨27,71,130,97,131⟩, ⟨28,75,132,102,133⟩, ⟨29,55,134,83,135⟩, ⟨30,61,136,90,137⟩,
      ⟨31,65,138,95,139⟩, ⟨32,74,140,105,141⟩, ⟨33,49,142,81,143⟩, ⟨34,70,144,103,145⟩,
      ⟨35,52,146,86,147⟩, ⟨36,56,148,91,149⟩, ⟨37,51,150,87,151⟩, ⟨38,72,152,109,153⟩,
      ⟨39,50,154,88,155⟩, ⟨40,53,156,92,157⟩, ⟨41,68,158,108,159⟩, ⟨42,66,160,107,161⟩,
      ⟨43,64,162,106,163⟩, ⟨44,57,164,100,165⟩, ⟨45,54,166,98,167⟩, ⟨46,48,168,93,169⟩,
      ⟨47,58,170,104,171⟩],172,173⟩
  | 6, 36 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,60,119,76,120⟩, ⟨18,68,121,85,122⟩,
      ⟨19,62,123,80,124⟩, ⟨20,74,125,93,126⟩, ⟨21,63,127,83,128⟩, ⟨22,69,129,90,130⟩,
      ⟨23,70,131,92,132⟩, ⟨24,66,133,89,134⟩, ⟨25,91,135,115,136⟩, ⟨26,81,137,106,138⟩,
      ⟨27,82,139,108,140⟩, ⟨28,71,141,98,142⟩, ⟨29,86,143,114,144⟩, ⟨30,88,145,117,146⟩,
      ⟨31,67,147,97,148⟩, ⟨32,78,149,109,150⟩, ⟨33,55,151,87,152⟩, ⟨34,77,153,110,154⟩,
      ⟨35,79,155,113,156⟩, ⟨37,59,157,95,158⟩, ⟨38,75,159,112,160⟩, ⟨39,73,161,111,162⟩,
      ⟨40,57,163,96,164⟩, ⟨41,54,165,94,166⟩, ⟨42,64,167,105,168⟩, ⟨43,65,169,107,170⟩,
      ⟨44,61,171,104,172⟩, ⟨45,72,173,116,174⟩, ⟨46,58,175,103,176⟩, ⟨47,56,177,102,178⟩,
      ⟨48,52,179,99,180⟩, ⟨49,53,181,101,182⟩, ⟨50,51,183,100,184⟩, ⟨36,84,185,118,187⟩],186,188⟩
  | 6, 40 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,66,131,82,132⟩, ⟨18,72,133,89,134⟩,
      ⟨19,81,135,99,136⟩, ⟨20,71,137,90,138⟩, ⟨21,83,139,103,140⟩, ⟨22,55,141,76,142⟩,
      ⟨23,74,143,96,144⟩, ⟨25,77,145,101,146⟩, ⟨26,63,147,88,148⟩, ⟨27,91,149,117,150⟩,
      ⟨28,100,151,127,152⟩, ⟨29,67,153,95,154⟩, ⟨30,69,155,98,156⟩, ⟨31,93,157,123,158⟩,
      ⟨32,94,159,125,160⟩, ⟨33,97,161,129,162⟩, ⟨34,87,163,120,164⟩, ⟨35,92,165,126,166⟩,
      ⟨36,86,167,121,168⟩, ⟨37,80,169,116,170⟩, ⟨38,85,171,122,172⟩, ⟨39,64,173,102,174⟩,
      ⟨40,79,175,118,176⟩, ⟨41,84,177,124,178⟩, ⟨42,78,179,119,180⟩, ⟨43,73,181,115,182⟩,
      ⟨44,61,183,104,184⟩, ⟨45,70,185,114,186⟩, ⟨46,68,187,113,188⟩, ⟨47,59,189,105,190⟩,
      ⟨48,65,191,112,192⟩, ⟨49,58,193,106,194⟩, ⟨50,62,195,111,196⟩, ⟨51,60,197,110,198⟩,
      ⟨52,56,199,107,200⟩, ⟨53,57,201,109,202⟩, ⟨54,75,203,128,204⟩, ⟨24,108,205,130,207⟩],206,208⟩
  | 6, 44 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,78,143,94,144⟩, ⟨18,68,145,85,146⟩,
      ⟨19,63,147,81,148⟩, ⟨20,76,149,95,150⟩, ⟨21,62,151,82,152⟩, ⟨22,84,153,105,154⟩,
      ⟨23,77,155,99,156⟩, ⟨24,113,157,136,158⟩, ⟨25,103,159,127,160⟩, ⟨26,79,161,104,162⟩,
      ⟨27,98,163,124,164⟩, ⟨28,83,165,110,166⟩, ⟨29,86,167,114,168⟩, ⟨30,59,169,88,170⟩,
      ⟨31,102,171,132,172⟩, ⟨32,92,173,123,174⟩, ⟨33,106,175,138,176⟩, ⟨34,107,177,140,178⟩,
      ⟨35,96,179,130,180⟩, ⟨37,101,181,137,182⟩, ⟨38,97,183,134,184⟩, ⟨39,87,185,125,186⟩,
      ⟨40,70,187,109,188⟩, ⟨41,93,189,133,190⟩, ⟨42,100,191,141,192⟩, ⟨43,89,193,131,194⟩,
      ⟨44,73,195,116,196⟩, ⟨45,67,197,111,198⟩, ⟨46,90,199,135,200⟩, ⟨47,80,201,126,202⟩,
      ⟨48,75,203,122,204⟩, ⟨49,91,205,139,206⟩, ⟨50,72,207,121,208⟩, ⟨51,65,209,115,210⟩,
      ⟨52,69,211,120,212⟩, ⟨53,60,213,112,214⟩, ⟨54,66,215,119,216⟩, ⟨55,64,217,118,218⟩,
      ⟨56,74,219,129,220⟩, ⟨57,61,221,117,222⟩, ⟨58,71,223,128,224⟩, ⟨36,108,225,142,227⟩],226,228⟩
  | _, _ => ⟨[],0,0⟩

end PentagonTable
end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (q:=0) (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

/- EvenPentagonCertificates -/
section
namespace TwoHams.EvenPentagons

private def trade (P : PentagonPlan) (remove : List ℕ) (insert : List PentagonRow) (u v : ℕ) : PentagonPlan :=
  ⟨(P.rows.zipIdx.filterMap fun (r,i) => if i∈remove then none else some r) ++ insert,u,v⟩

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else if w=6 ∧ s=0 then 4 else s

def bounded (w r : ℕ) := r ≤ PentagonTable.limit w ∨ r < seed w r ∨
  r-seed w r < 2*(w+5*seed w r+2)-1

private def plan (w r : ℕ) : PentagonPlan := match w,r with
  | 6,4 => trade (PentagonTable.plan 6 4) [2] [⟨9,11,26,18,28⟩] 23 25
  | 6,8 => trade (PentagonTable.plan 6 8) [0,1] [⟨6,27,38,31,40⟩,⟨8,24,46,30,48⟩] 9 11
  | 6,12 => trade (PentagonTable.plan 6 12) [1,2] [⟨16,18,42,8,68⟩,⟨9,39,66,54,60⟩] 41 43
  | 6,16 => trade (PentagonTable.plan 6 16) [2,4] [⟨12,34,79,59,66⟩,⟨43,54,77,86,88⟩] 9 11
  | 6,20 => trade (PentagonTable.plan 6 20) [0,12] [⟨6,25,61,22,70⟩,⟨27,87,100,106,108⟩] 67 69
  | 6,24 => trade (PentagonTable.plan 6 24) [0,7] [⟨6,97,126,101,128⟩,⟨15,41,127,78,105⟩] 117 119
  | 6,28 => trade (PentagonTable.plan 6 28) [0,6] [⟨6,51,103,14,146⟩,⟨46,95,99,92,148⟩] 135 137
  | 6,32 => trade (PentagonTable.plan 6 32) [0,16] [⟨6,114,150,102,168⟩,⟨66,77,138,115,166⟩] 23 25
  | 6,35 => ⟨[⟨12,59,120,70,121⟩,⟨14,58,124,71,125⟩,⟨16,57,128,72,129⟩,⟨18,56,132,73,133⟩,⟨21,54,138,74,139⟩,⟨23,53,142,75,143⟩,⟨25,52,146,76,147⟩,⟨27,51,150,77,151⟩,⟨29,50,154,78,155⟩,⟨31,49,158,79,159⟩,⟨33,48,162,80,163⟩,⟨35,47,166,81,167⟩,⟨19,64,134,82,135⟩,⟨38,46,172,83,173⟩,⟨40,45,176,84,177⟩,⟨42,44,180,85,181⟩,⟨37,55,170,91,171⟩,⟨30,68,156,97,157⟩,⟨32,67,160,98,161⟩,⟨34,66,164,99,165⟩,⟨36,65,168,100,169⟩,⟨39,63,174,101,175⟩,⟨41,62,178,102,179⟩,⟨43,61,182,103,183⟩,⟨11,95,118,105,119⟩,⟨13,94,122,106,123⟩,⟨15,93,126,107,127⟩,⟨17,92,130,108,131⟩,⟨20,90,136,109,137⟩,⟨22,89,140,110,141⟩,⟨24,88,144,111,145⟩,⟨26,87,148,112,149⟩,⟨28,86,152,113,153⟩,⟨8,10,104,6,116⟩,⟨9,69,96,60,114⟩],115,117⟩
  | 6,36 => trade (PentagonTable.plan 6 36) [35] [⟨36,84,186,118,188⟩] 185 187
  | 6,39 => ⟨[⟨12,65,132,76,133⟩,⟨14,64,136,77,137⟩,⟨16,63,140,78,141⟩,⟨18,62,144,79,145⟩,⟨20,61,148,80,149⟩,⟨23,59,154,81,155⟩,⟨25,58,158,82,159⟩,⟨27,57,162,83,163⟩,⟨29,56,166,84,167⟩,⟨31,55,170,85,171⟩,⟨33,54,174,86,175⟩,⟨35,53,178,87,179⟩,⟨37,52,182,88,183⟩,⟨39,51,186,89,187⟩,⟨21,70,150,90,151⟩,⟨42,50,192,91,193⟩,⟨44,49,196,92,197⟩,⟨46,48,200,93,201⟩,⟨41,60,190,100,191⟩,⟨34,74,176,107,177⟩,⟨36,73,180,108,181⟩,⟨38,72,184,109,185⟩,⟨40,71,188,110,189⟩,⟨43,69,194,111,195⟩,⟨45,68,198,112,199⟩,⟨47,67,202,113,203⟩,⟨11,105,130,115,131⟩,⟨13,104,134,116,135⟩,⟨15,103,138,117,139⟩,⟨17,102,142,118,143⟩,⟨19,101,146,119,147⟩,⟨22,99,152,120,153⟩,⟨24,98,156,121,157⟩,⟨26,97,160,122,161⟩,⟨28,96,164,123,165⟩,⟨30,95,168,124,169⟩,⟨32,94,172,125,173⟩,⟨6,106,128,114,126⟩,⟨8,10,66,9,75⟩],127,129⟩
  | 6,40 => trade (PentagonTable.plan 6 40) [39] [⟨24,108,206,130,208⟩] 205 207
  | 6,43 => ⟨[⟨12,71,144,82,145⟩,⟨14,70,148,83,149⟩,⟨16,69,152,84,153⟩,⟨18,68,156,85,157⟩,⟨20,67,160,86,161⟩,⟨22,66,164,87,165⟩,⟨25,64,170,88,171⟩,⟨27,63,174,89,175⟩,⟨29,62,178,90,179⟩,⟨31,61,182,91,183⟩,⟨33,60,186,92,187⟩,⟨35,59,190,93,191⟩,⟨37,58,194,94,195⟩,⟨39,57,198,95,199⟩,⟨41,56,202,96,203⟩,⟨43,55,206,97,207⟩,⟨23,76,166,98,167⟩,⟨46,54,212,99,213⟩,⟨48,53,216,100,217⟩,⟨50,52,220,101,221⟩,⟨45,65,210,109,211⟩,⟨38,80,196,117,197⟩,⟨40,79,200,118,201⟩,⟨42,78,204,119,205⟩,⟨44,77,208,120,209⟩,⟨47,75,214,121,215⟩,⟨49,74,218,122,219⟩,⟨51,73,222,123,223⟩,⟨11,115,142,125,143⟩,⟨13,114,146,126,147⟩,⟨15,113,150,127,151⟩,⟨17,112,154,128,155⟩,⟨19,111,158,129,159⟩,⟨21,110,162,130,163⟩,⟨24,108,168,131,169⟩,⟨26,107,172,132,173⟩,⟨28,106,176,133,177⟩,⟨30,105,180,134,181⟩,⟨32,104,184,135,185⟩,⟨34,103,188,136,189⟩,⟨36,102,192,137,193⟩,⟨6,116,140,124,138⟩,⟨8,10,72,9,81⟩],139,141⟩
  | 6,44 => trade (PentagonTable.plan 6 44) [43] [⟨36,108,226,142,228⟩] 225 227
  | 6,47 => ⟨[⟨12,77,156,88,157⟩,⟨14,76,160,89,161⟩,⟨16,75,164,90,165⟩,⟨18,74,168,91,169⟩,⟨20,73,172,92,173⟩,⟨22,72,176,93,177⟩,⟨24,71,180,94,181⟩,⟨27,69,186,95,187⟩,⟨29,68,190,96,191⟩,⟨31,67,194,97,195⟩,⟨33,66,198,98,199⟩,⟨35,65,202,99,203⟩,⟨37,64,206,100,207⟩,⟨39,63,210,101,211⟩,⟨41,62,214,102,215⟩,⟨43,61,218,103,219⟩,⟨45,60,222,104,223⟩,⟨47,59,226,105,227⟩,⟨25,82,182,106,183⟩,⟨50,58,232,107,233⟩,⟨52,57,236,108,237⟩,⟨54,56,240,109,241⟩,⟨49,70,230,118,231⟩,⟨42,86,216,127,217⟩,⟨44,85,220,128,221⟩,⟨46,84,224,129,225⟩,⟨48,83,228,130,229⟩,⟨51,81,234,131,235⟩,⟨53,80,238,132,239⟩,⟨55,79,242,133,243⟩,⟨11,125,154,135,155⟩,⟨13,124,158,136,159⟩,⟨15,123,162,137,163⟩,⟨17,122,166,138,167⟩,⟨19,121,170,139,171⟩,⟨21,120,174,140,175⟩,⟨23,119,178,141,179⟩,⟨26,117,184,142,185⟩,⟨28,116,188,143,189⟩,⟨30,115,192,144,193⟩,⟨32,114,196,145,197⟩,⟨34,113,200,146,201⟩,⟨36,112,204,147,205⟩,⟨38,111,208,148,209⟩,⟨40,110,212,149,213⟩,⟨6,126,152,134,150⟩,⟨8,10,78,9,87⟩],151,153⟩
  | 6,51 => ⟨[⟨12,83,168,94,169⟩,⟨14,82,172,95,173⟩,⟨16,81,176,96,177⟩,⟨18,80,180,97,181⟩,⟨20,79,184,98,185⟩,⟨22,78,188,99,189⟩,⟨24,77,192,100,193⟩,⟨26,76,196,101,197⟩,⟨29,74,202,102,203⟩,⟨31,73,206,103,207⟩,⟨33,72,210,104,211⟩,⟨35,71,214,105,215⟩,⟨37,70,218,106,219⟩,⟨39,69,222,107,223⟩,⟨41,68,226,108,227⟩,⟨43,67,230,109,231⟩,⟨45,66,234,110,235⟩,⟨47,65,238,111,239⟩,⟨49,64,242,112,243⟩,⟨51,63,246,113,247⟩,⟨27,88,198,114,199⟩,⟨54,62,252,115,253⟩,⟨56,61,256,116,257⟩,⟨58,60,260,117,261⟩,⟨53,75,250,127,251⟩,⟨46,92,236,137,237⟩,⟨48,91,240,138,241⟩,⟨50,90,244,139,245⟩,⟨52,89,248,140,249⟩,⟨55,87,254,141,255⟩,⟨57,86,258,142,259⟩,⟨59,85,262,143,263⟩,⟨11,135,166,145,167⟩,⟨13,134,170,146,171⟩,⟨15,133,174,147,175⟩,⟨17,132,178,148,179⟩,⟨19,131,182,149,183⟩,⟨21,130,186,150,187⟩,⟨23,129,190,151,191⟩,⟨25,128,194,152,195⟩,⟨28,126,200,153,201⟩,⟨30,125,204,154,205⟩,⟨32,124,208,155,209⟩,⟨34,123,212,156,213⟩,⟨36,122,216,157,217⟩,⟨38,121,220,158,221⟩,⟨40,120,224,159,225⟩,⟨42,119,228,160,229⟩,⟨44,118,232,161,233⟩,⟨6,136,164,144,162⟩,⟨8,10,84,9,93⟩],163,165⟩
  | 6,55 => ⟨[⟨12,89,180,100,181⟩,⟨14,88,184,101,185⟩,⟨16,87,188,102,189⟩,⟨18,86,192,103,193⟩,⟨20,85,196,104,197⟩,⟨22,84,200,105,201⟩,⟨24,83,204,106,205⟩,⟨26,82,208,107,209⟩,⟨28,81,212,108,213⟩,⟨31,79,218,109,219⟩,⟨33,78,222,110,223⟩,⟨35,77,226,111,227⟩,⟨37,76,230,112,231⟩,⟨39,75,234,113,235⟩,⟨41,74,238,114,239⟩,⟨43,73,242,115,243⟩,⟨45,72,246,116,247⟩,⟨47,71,250,117,251⟩,⟨49,70,254,118,255⟩,⟨51,69,258,119,259⟩,⟨53,68,262,120,263⟩,⟨55,67,266,121,267⟩,⟨29,94,214,122,215⟩,⟨58,66,272,123,273⟩,⟨60,65,276,124,277⟩,⟨62,64,280,125,281⟩,⟨57,80,270,136,271⟩,⟨50,98,256,147,257⟩,⟨52,97,260,148,261⟩,⟨54,96,264,149,265⟩,⟨56,95,268,150,269⟩,⟨59,93,274,151,275⟩,⟨61,92,278,152,279⟩,⟨63,91,282,153,283⟩,⟨11,145,178,155,179⟩,⟨13,144,182,156,183⟩,⟨15,143,186,157,187⟩,⟨17,142,190,158,191⟩,⟨19,141,194,159,195⟩,⟨21,140,198,160,199⟩,⟨23,139,202,161,203⟩,⟨25,138,206,162,207⟩,⟨27,137,210,163,211⟩,⟨30,135,216,164,217⟩,⟨32,134,220,165,221⟩,⟨34,133,224,166,225⟩,⟨36,132,228,167,229⟩,⟨38,131,232,168,233⟩,⟨40,130,236,169,237⟩,⟨42,129,240,170,241⟩,⟨44,128,244,171,245⟩,⟨46,127,248,172,249⟩,⟨48,126,252,173,253⟩,⟨6,146,176,154,174⟩,⟨8,10,90,9,99⟩],175,177⟩
  | _,_ => PentagonTable.plan w r

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plans6 (r : ℕ) (early : bounded 6 r) (e6 : ¬(6=6 ∧ r=0))
    (e8 : ¬(6=8 ∧ r=1)) : EvenPentagonPlan 6 r := by
  by_cases edited : r=4 ∨ r=8 ∨ r=12 ∨ r=16 ∨ r=20 ∨ r=24 ∨ r=28 ∨ r=32 ∨ r=35 ∨ r=36 ∨ r=39 ∨ r=40 ∨ r=43 ∨ r=44 ∨ r=47 ∨ r=51 ∨ r=55
  · refine ⟨plan 6 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases edited with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have list : r=1 ∨ r=2 ∨ r=3 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=33 := by
      simp only [bounded,seed,PentagonTable.limit] at early
      split_ifs at early <;> omega
    refine ⟨PentagonTable.plan 6 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem plans {w r : ℕ} (finite : ∀ s, bounded w s → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → EvenPentagonPlan w s) (lo : 4 ≤ w) (hi : w ≤ 8) (e6 : ¬(w=6 ∧ r=0))
    (e8 : ¬(w=8 ∧ r=1)) : EvenPentagonPlan w r := by
  by_cases b : bounded w r
  · exact finite r b e6 e8
  let s := seed w r
  have bound : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := by unfold bounded at b; dsimp [s]; omega
  have low : bounded w s := by
    left
    interval_cases w <;> simp [s,seed,PentagonTable.limit] <;> split_ifs <;> omega
  have p := finite s low (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs; omega)
    (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs <;> omega)
  have cong : (r-s)%4=(2*(w+5*s+2)-1)%4 := by
    dsimp [s,seed] at bound ⊢
    split_ifs at bound ⊢ <;> omega
  have all := p.extend (odd_langford_pentagons (by omega) bound.2 cong)
  simpa only [Nat.add_sub_of_le bound.1] using all

end TwoHams.EvenPentagons
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case2Proof : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H2]
  intro n ev hn inst w s h lo hi hh total e6 e8
  have finite (a : ℕ) (bd : EvenPentagons.bounded w a) (x : ¬(w=6 ∧ a=0)) (y : ¬(w=8 ∧ a=1)) : EvenPentagonPlan w a := by
    interval_cases w
    · exact EvenPentagons.plans6 a bd x y
  obtain ⟨P,valid,ok⟩ := EvenPentagons.plans finite (by omega) (by omega) e6 e8
  exact P.realizes_even ev hn valid ok hh total

end OMACombCase2


namespace OMACombCase3

-- Reused by lts-wiki: OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H3 states the same proposition as OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3,
-- solved in proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H3.lean (LTS 46a8ec2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46a8ec253e07c0e5272ef27311b2b7180b4480b3/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H3.lean (via LTS Wiki)

/-! Even-order cycle decompositions. -/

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

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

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

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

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

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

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

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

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

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- PentagonTables -/
section
namespace TwoHams
namespace PentagonTable

def plan : ℕ → ℕ → PentagonPlan
  | 7, 0 => ⟨[],8,9⟩
  | 7, 1 => ⟨[⟨8,9,10,13,14⟩],11,12⟩
  | 7, 2 => ⟨[⟨8,11,13,14,18⟩, ⟨9,10,12,15,16⟩],17,19⟩
  | 7, 3 => ⟨[⟨8,11,18,14,23⟩, ⟨9,10,17,16,20⟩, ⟨12,13,15,19,21⟩],22,24⟩
  | 7, 4 => ⟨[⟨8,13,23,20,24⟩, ⟨9,11,21,16,25⟩, ⟨10,12,15,18,19⟩, ⟨14,17,22,26,27⟩],28,29⟩
  | 7, 5 => ⟨[⟨8,16,28,21,31⟩, ⟨9,11,27,23,24⟩, ⟨10,14,26,20,30⟩, ⟨12,13,15,18,22⟩,
      ⟨17,19,25,29,32⟩],33,34⟩
  | 7, 6 => ⟨[⟨8,11,30,22,27⟩, ⟨9,12,32,25,28⟩, ⟨10,18,29,23,34⟩, ⟨13,15,33,26,35⟩,
      ⟨14,17,31,24,38⟩, ⟨16,19,21,20,36⟩],37,39⟩
  | 7, 7 => ⟨[⟨8,10,38,27,29⟩, ⟨9,12,33,26,28⟩, ⟨11,19,37,24,43⟩, ⟨13,16,35,23,41⟩,
      ⟨14,22,36,32,40⟩, ⟨15,20,21,25,31⟩, ⟨17,18,34,30,39⟩],42,44⟩
  | 7, 8 => ⟨[⟨8,20,38,32,34⟩, ⟨9,22,41,25,47⟩, ⟨10,11,35,26,30⟩, ⟨12,18,43,27,46⟩,
      ⟨13,23,42,33,45⟩, ⟨14,19,40,36,37⟩, ⟨15,21,24,29,31⟩, ⟨16,17,39,28,44⟩],48,49⟩
  | 7, 9 => ⟨[⟨8,18,45,32,39⟩, ⟨9,12,44,30,35⟩, ⟨10,19,42,33,38⟩, ⟨11,26,46,34,49⟩,
      ⟨13,20,48,40,41⟩, ⟨14,22,24,29,31⟩, ⟨15,16,47,28,50⟩, ⟨17,21,25,27,36⟩,
      ⟨23,37,43,51,52⟩],53,54⟩
  | 7, 10 => ⟨[⟨8,46,47,45,56⟩, ⟨9,13,52,30,44⟩, ⟨10,14,49,35,38⟩, ⟨11,26,39,33,43⟩,
      ⟨12,16,48,36,40⟩, ⟨15,20,28,29,34⟩, ⟨17,22,50,31,58⟩, ⟨18,24,27,32,37⟩,
      ⟨19,25,53,42,55⟩, ⟨21,23,51,41,54⟩],57,59⟩
  | 7, 11 => ⟨[⟨8,15,57,38,42⟩, ⟨9,22,51,37,45⟩, ⟨10,23,54,43,44⟩, ⟨11,28,56,32,63⟩,
      ⟨12,19,50,33,48⟩, ⟨13,24,53,41,49⟩, ⟨14,20,58,31,61⟩, ⟨16,30,40,39,47⟩,
      ⟨17,26,52,35,60⟩, ⟨18,25,27,34,36⟩, ⟨21,29,55,46,59⟩],62,64⟩
  | 7, 12 => ⟨[⟨8,11,56,37,38⟩, ⟨9,13,55,36,41⟩, ⟨10,18,60,39,49⟩, ⟨12,31,40,35,48⟩,
      ⟨14,16,63,42,51⟩, ⟨15,25,27,33,34⟩, ⟨17,57,58,65,67⟩, ⟨19,20,54,46,47⟩,
      ⟨21,23,59,50,53⟩, ⟨22,24,62,44,64⟩, ⟨26,30,32,43,45⟩, ⟨28,29,61,52,66⟩],68,69⟩
  | 7, 13 => ⟨[⟨8,29,47,36,48⟩, ⟨9,30,49,38,50⟩, ⟨10,25,51,34,52⟩, ⟨11,27,53,37,54⟩,
      ⟨12,24,55,35,56⟩, ⟨13,32,57,44,58⟩, ⟨14,33,59,46,60⟩, ⟨15,31,61,45,62⟩,
      ⟨16,28,63,43,64⟩, ⟨17,26,65,42,66⟩, ⟨18,22,67,39,68⟩, ⟨19,23,69,41,70⟩,
      ⟨20,21,71,40,72⟩],73,74⟩
  | 7, 14 => ⟨[⟨8,32,50,39,51⟩, ⟨9,28,52,36,53⟩, ⟨10,25,54,34,55⟩, ⟨11,30,56,40,57⟩,
      ⟨12,26,58,37,59⟩, ⟨14,35,60,48,61⟩, ⟨15,33,62,47,63⟩, ⟨16,31,64,46,65⟩,
      ⟨17,29,66,45,67⟩, ⟨18,27,68,44,69⟩, ⟨19,23,70,41,71⟩, ⟨20,24,72,43,73⟩,
      ⟨21,22,74,42,75⟩, ⟨13,38,76,49,78⟩],77,79⟩
  | 7, 15 => ⟨[⟨8,27,53,34,54⟩, ⟨9,33,55,41,56⟩, ⟨10,31,57,40,58⟩, ⟨11,29,59,39,60⟩,
      ⟨13,26,61,38,62⟩, ⟨14,37,63,50,64⟩, ⟨15,35,65,49,66⟩, ⟨16,36,67,51,68⟩,
      ⟨17,32,69,48,70⟩, ⟨18,30,71,47,72⟩, ⟨19,28,73,46,74⟩, ⟨20,24,75,43,76⟩,
      ⟨21,25,77,45,78⟩, ⟨22,23,79,44,80⟩, ⟨12,42,81,52,83⟩],82,84⟩
  | 7, 16 => ⟨[⟨8,28,56,35,57⟩, ⟨9,34,58,42,59⟩, ⟨10,27,60,36,61⟩, ⟨11,43,62,53,63⟩,
      ⟨12,30,64,41,65⟩, ⟨13,32,66,44,67⟩, ⟨14,38,68,51,69⟩, ⟨15,40,70,54,71⟩,
      ⟨16,37,72,52,73⟩, ⟨17,39,74,55,75⟩, ⟨18,33,76,50,77⟩, ⟨19,31,78,49,79⟩,
      ⟨20,29,80,48,81⟩, ⟨21,25,82,45,83⟩, ⟨22,26,84,47,85⟩, ⟨23,24,86,46,87⟩],88,89⟩
  | 7, 18 => ⟨[⟨9,30,62,38,63⟩, ⟨10,32,64,41,65⟩, ⟨11,34,66,44,67⟩, ⟨12,35,68,46,69⟩,
      ⟨13,33,70,45,71⟩, ⟨14,47,72,60,73⟩, ⟨15,43,74,57,75⟩, ⟨16,39,76,54,77⟩,
      ⟨17,37,78,53,79⟩, ⟨18,42,80,59,81⟩, ⟨19,40,82,58,83⟩, ⟨20,29,84,48,85⟩,
      ⟨21,36,86,56,87⟩, ⟨22,31,88,52,89⟩, ⟨23,27,90,49,91⟩, ⟨24,28,92,51,93⟩,
      ⟨25,26,94,50,95⟩, ⟨8,55,96,61,98⟩],97,99⟩
  | 7, 19 => ⟨[⟨8,27,65,34,66⟩, ⟨9,37,67,45,68⟩, ⟨10,38,69,47,70⟩, ⟨12,31,71,42,72⟩,
      ⟨13,36,73,48,74⟩, ⟨14,49,75,62,76⟩, ⟨15,43,77,57,78⟩, ⟨16,46,79,61,80⟩,
      ⟨17,40,81,56,82⟩, ⟨18,35,83,52,84⟩, ⟨19,41,85,59,86⟩, ⟨20,44,87,63,88⟩,
      ⟨21,30,89,50,90⟩, ⟨22,39,91,60,92⟩, ⟨23,32,93,54,94⟩, ⟨24,28,95,51,96⟩,
      ⟨25,29,97,53,98⟩, ⟨26,33,99,58,100⟩, ⟨11,55,101,64,103⟩],102,104⟩
  | 7, 20 => ⟨[⟨8,40,68,47,69⟩, ⟨9,31,70,39,71⟩, ⟨10,34,72,43,73⟩, ⟨11,52,74,62,75⟩,
      ⟨12,55,76,66,77⟩, ⟨13,49,78,61,79⟩, ⟨14,51,80,64,81⟩, ⟨15,32,82,46,83⟩,
      ⟨16,30,84,45,85⟩, ⟨17,37,86,53,87⟩, ⟨18,48,88,65,89⟩, ⟨19,41,90,59,91⟩,
      ⟨20,44,92,63,93⟩, ⟨21,38,94,58,95⟩, ⟨22,29,96,50,97⟩, ⟨23,35,98,57,99⟩,
      ⟨24,33,100,56,101⟩, ⟨25,36,102,60,103⟩, ⟨26,42,104,67,105⟩, ⟨27,28,106,54,107⟩],108,109⟩
  | 7, 22 => ⟨[⟨8,41,74,48,75⟩, ⟨9,35,76,43,77⟩, ⟨10,57,78,66,79⟩, ⟨11,36,80,46,81⟩,
      ⟨12,34,82,45,83⟩, ⟨14,55,84,68,85⟩, ⟨15,53,86,67,87⟩, ⟨16,50,88,65,89⟩,
      ⟨17,31,90,47,91⟩, ⟨18,37,92,54,93⟩, ⟨19,42,94,60,95⟩, ⟨20,51,96,70,97⟩,
      ⟨21,52,98,72,99⟩, ⟨22,40,100,61,101⟩, ⟨23,49,102,71,103⟩, ⟨24,33,104,56,105⟩,
      ⟨25,39,106,63,107⟩, ⟨26,44,108,69,109⟩, ⟨27,38,110,64,111⟩, ⟨28,32,112,59,113⟩,
      ⟨29,30,114,58,115⟩, ⟨13,62,116,73,118⟩],117,119⟩
  | 7, 23 => ⟨[⟨8,51,77,58,78⟩, ⟨9,40,79,48,80⟩, ⟨10,37,81,46,82⟩, ⟨11,34,83,44,84⟩,
      ⟨12,57,85,68,86⟩, ⟨14,36,87,49,88⟩, ⟨15,31,89,45,90⟩, ⟨16,47,91,62,92⟩,
      ⟨17,59,93,75,94⟩, ⟨18,53,95,70,96⟩, ⟨19,55,97,73,98⟩, ⟨20,52,99,71,100⟩,
      ⟨21,54,101,74,102⟩, ⟨22,39,103,60,104⟩, ⟨23,50,105,72,106⟩, ⟨24,43,107,66,108⟩,
      ⟨25,32,109,56,110⟩, ⟨26,38,111,63,112⟩, ⟨27,41,113,67,114⟩, ⟨28,42,115,69,116⟩,
      ⟨29,33,117,61,118⟩, ⟨30,35,119,64,120⟩, ⟨13,65,121,76,123⟩],122,124⟩
  | 7, 24 => ⟨[⟨8,66,80,73,81⟩, ⟨9,56,82,64,83⟩, ⟨10,70,84,79,85⟩, ⟨11,41,86,51,87⟩,
      ⟨12,63,88,74,89⟩, ⟨13,65,90,77,91⟩, ⟨14,32,92,45,93⟩, ⟨15,43,94,57,95⟩,
      ⟨16,38,96,53,97⟩, ⟨17,34,98,50,99⟩, ⟨18,42,100,59,101⟩, ⟨19,40,102,58,103⟩,
      ⟨20,49,104,68,105⟩, ⟨21,35,106,55,107⟩, ⟨22,46,108,67,109⟩, ⟨23,54,110,76,111⟩,
      ⟨24,37,112,60,113⟩, ⟨25,47,114,71,115⟩, ⟨26,36,116,61,117⟩, ⟨27,52,118,78,119⟩,
      ⟨28,48,120,75,121⟩, ⟨29,44,122,72,123⟩, ⟨30,33,124,62,125⟩, ⟨31,39,126,69,127⟩],128,129⟩
  | 7, 26 => ⟨[⟨8,48,86,55,87⟩, ⟨9,43,88,51,89⟩, ⟨11,71,90,81,91⟩, ⟨12,73,92,84,93⟩,
      ⟨13,70,94,82,95⟩, ⟨14,45,96,58,97⟩, ⟨15,36,98,50,99⟩, ⟨16,44,100,59,101⟩,
      ⟨17,40,102,56,103⟩, ⟨18,62,104,79,105⟩, ⟨19,42,106,60,107⟩, ⟨20,53,108,72,109⟩,
      ⟨21,54,110,74,111⟩, ⟨22,46,112,67,113⟩, ⟨23,61,114,83,115⟩, ⟨24,57,116,80,117⟩,
      ⟨25,52,118,76,119⟩, ⟨26,38,120,63,121⟩, ⟨27,49,122,75,123⟩, ⟨28,37,124,64,125⟩,
      ⟨29,41,126,69,127⟩, ⟨30,39,128,68,129⟩, ⟨31,35,130,65,131⟩, ⟨32,47,132,78,133⟩,
      ⟨33,34,134,66,135⟩, ⟨10,77,136,85,138⟩],137,139⟩
  | 7, 27 => ⟨[⟨8,46,89,53,90⟩, ⟨9,48,91,56,92⟩, ⟨10,75,93,84,94⟩, ⟨11,73,95,83,96⟩,
      ⟨13,37,97,49,98⟩, ⟨14,51,99,64,100⟩, ⟨15,36,101,50,102⟩, ⟨16,65,103,80,104⟩,
      ⟨17,69,105,85,106⟩, ⟨18,54,107,71,108⟩, ⟨19,63,109,81,110⟩, ⟨20,42,111,61,112⟩,
      ⟨21,39,113,59,114⟩, ⟨22,41,115,62,116⟩, ⟨23,55,117,77,118⟩, ⟨24,44,119,67,120⟩,
      ⟨25,52,121,76,122⟩, ⟨26,57,123,82,124⟩, ⟨27,60,125,86,126⟩, ⟨28,45,127,72,128⟩,
      ⟨29,38,129,66,130⟩, ⟨30,58,131,87,132⟩, ⟨31,40,133,70,134⟩, ⟨32,43,135,74,136⟩,
      ⟨33,47,137,79,138⟩, ⟨34,35,139,68,140⟩, ⟨12,78,141,88,143⟩],142,144⟩
  | 7, 30 => ⟨[⟨8,85,98,92,99⟩, ⟨9,47,100,55,101⟩, ⟨11,40,102,50,103⟩, ⟨12,82,104,93,105⟩,
      ⟨13,49,106,61,107⟩, ⟨14,51,108,64,109⟩, ⟨15,48,110,62,111⟩, ⟨16,79,112,94,113⟩,
      ⟨17,42,114,58,115⟩, ⟨18,63,116,80,117⟩, ⟨19,65,118,83,119⟩, ⟨20,57,120,76,121⟩,
      ⟨21,66,122,86,123⟩, ⟨22,74,124,95,125⟩, ⟨23,69,126,91,127⟩, ⟨24,67,128,90,129⟩,
      ⟨25,54,130,78,131⟩, ⟨26,56,132,81,133⟩, ⟨27,44,134,70,135⟩, ⟨28,41,136,68,137⟩,
      ⟨29,59,138,87,139⟩, ⟨30,43,140,72,141⟩, ⟨31,45,142,75,143⟩, ⟨32,46,144,77,145⟩,
      ⟨33,52,146,84,147⟩, ⟨34,38,148,71,149⟩, ⟨35,39,150,73,151⟩, ⟨36,53,152,88,153⟩,
      ⟨37,60,154,96,155⟩, ⟨10,89,156,97,158⟩],157,159⟩
  | 7, 31 => ⟨[⟨8,90,101,97,102⟩, ⟨10,87,103,96,104⟩, ⟨11,85,105,95,106⟩, ⟨12,49,107,60,108⟩,
      ⟨13,61,109,73,110⟩, ⟨14,86,111,99,112⟩, ⟨15,42,113,56,114⟩, ⟨16,48,115,63,116⟩,
      ⟨17,53,117,69,118⟩, ⟨18,59,119,76,120⟩, ⟨19,47,121,65,122⟩, ⟨20,43,123,62,124⟩,
      ⟨21,54,125,74,126⟩, ⟨22,70,127,91,128⟩, ⟨23,58,129,80,130⟩, ⟨24,71,131,94,132⟩,
      ⟨25,68,133,92,134⟩, ⟨26,64,135,89,136⟩, ⟨27,57,137,83,138⟩, ⟨28,45,139,72,140⟩,
      ⟨29,39,141,67,142⟩, ⟨30,55,143,84,144⟩, ⟨31,52,145,82,146⟩, ⟨32,50,147,81,148⟩,
      ⟨33,66,149,98,150⟩, ⟨34,46,151,79,152⟩, ⟨35,44,153,78,154⟩, ⟨36,40,155,75,156⟩,
      ⟨37,41,157,77,158⟩, ⟨38,51,159,88,160⟩, ⟨9,93,161,100,163⟩],162,164⟩
  | 7, 34 => ⟨[⟨8,45,110,52,111⟩, ⟨9,98,112,106,113⟩, ⟨10,66,114,75,115⟩, ⟨11,64,116,74,117⟩,
      ⟨12,97,118,108,119⟩, ⟨13,84,120,96,121⟩, ⟨14,46,122,59,123⟩, ⟨15,49,124,63,125⟩,
      ⟨16,85,126,100,127⟩, ⟨17,83,128,99,129⟩, ⟨18,51,130,68,131⟩, ⟨20,42,132,61,133⟩,
      ⟨21,53,134,73,135⟩, ⟨22,65,136,86,137⟩, ⟨23,72,138,94,139⟩, ⟨24,47,140,70,141⟩,
      ⟨25,67,142,91,143⟩, ⟨26,82,144,107,145⟩, ⟨27,77,146,103,147⟩, ⟨28,60,148,87,149⟩,
      ⟨29,76,150,104,151⟩, ⟨30,50,152,79,153⟩, ⟨31,71,154,101,155⟩, ⟨32,58,156,89,157⟩,
      ⟨33,48,158,80,159⟩, ⟨34,55,160,88,161⟩, ⟨35,56,162,90,163⟩, ⟨36,43,164,78,165⟩,
      ⟨37,69,166,105,167⟩, ⟨38,44,168,81,169⟩, ⟨39,57,170,95,171⟩, ⟨40,54,172,93,173⟩,
      ⟨41,62,174,102,175⟩, ⟨19,92,176,109,178⟩],177,179⟩
  | 7, 35 => ⟨[⟨8,49,113,56,114⟩, ⟨9,44,115,52,116⟩, ⟨10,46,117,55,118⟩, ⟨11,88,119,98,120⟩,
      ⟨12,58,121,69,122⟩, ⟨13,92,123,104,124⟩, ⟨14,61,125,74,126⟩, ⟨15,91,127,105,128⟩,
      ⟨16,51,129,66,130⟩, ⟨17,59,131,75,132⟩, ⟨18,67,133,84,134⟩, ⟨19,89,135,107,136⟩,
      ⟨20,43,137,62,138⟩, ⟨21,57,139,77,140⟩, ⟨22,73,141,94,142⟩, ⟨23,80,143,102,144⟩,
      ⟨24,85,145,108,146⟩, ⟨25,87,147,111,148⟩, ⟨26,76,149,101,150⟩, ⟨27,45,151,71,152⟩,
      ⟨28,72,153,99,154⟩, ⟨29,81,155,109,156⟩, ⟨30,68,157,97,158⟩, ⟨31,60,159,90,160⟩,
      ⟨32,65,161,96,162⟩, ⟨33,78,163,110,164⟩, ⟨34,50,165,83,166⟩, ⟨36,47,167,82,168⟩,
      ⟨37,70,169,106,170⟩, ⟨38,63,171,100,172⟩, ⟨39,48,173,86,174⟩, ⟨40,64,175,103,176⟩,
      ⟨41,53,177,93,178⟩, ⟨42,54,179,95,180⟩, ⟨35,79,181,112,183⟩],182,184⟩
  | 7, 38 => ⟨[⟨8,113,122,120,123⟩, ⟨9,107,124,115,125⟩, ⟨10,60,126,69,127⟩, ⟨11,62,128,72,129⟩,
      ⟨12,67,130,78,131⟩, ⟨13,96,132,108,133⟩, ⟨14,58,134,71,135⟩, ⟨15,102,136,116,137⟩,
      ⟨16,48,138,63,139⟩, ⟨18,64,140,81,141⟩, ⟨19,99,142,117,143⟩, ⟨20,100,144,119,145⟩,
      ⟨21,46,146,66,147⟩, ⟨22,90,148,111,149⟩, ⟨23,83,150,105,151⟩, ⟨24,57,152,80,153⟩,
      ⟨25,73,154,97,155⟩, ⟨26,76,156,101,157⟩, ⟨27,65,158,91,159⟩, ⟨28,87,160,114,161⟩,
      ⟨29,70,162,98,163⟩, ⟨30,55,164,84,165⟩, ⟨31,79,166,109,167⟩, ⟨32,54,168,85,169⟩,
      ⟨33,50,170,82,171⟩, ⟨34,77,172,110,173⟩, ⟨35,52,174,86,175⟩, ⟨36,68,176,103,177⟩,
      ⟨37,59,178,95,179⟩, ⟨38,75,180,112,181⟩, ⟨39,56,182,94,183⟩, ⟨40,49,184,88,185⟩,
      ⟨41,53,186,93,187⟩, ⟨42,51,188,92,189⟩, ⟨43,47,190,89,191⟩, ⟨44,61,192,104,193⟩,
      ⟨45,74,194,118,195⟩, ⟨17,106,196,121,198⟩],197,199⟩
  | 7, 42 => ⟨[⟨8,74,134,81,135⟩, ⟨9,50,136,58,137⟩, ⟨10,61,138,70,139⟩, ⟨11,121,140,131,141⟩,
      ⟨12,57,142,68,143⟩, ⟨13,116,144,128,145⟩, ⟨14,62,146,75,147⟩, ⟨15,83,148,97,149⟩,
      ⟨16,117,150,132,151⟩, ⟨17,114,152,130,153⟩, ⟨18,52,154,69,155⟩, ⟨19,111,156,129,157⟩,
      ⟨21,67,158,87,159⟩, ⟨22,98,160,119,161⟩, ⟨23,82,162,104,163⟩, ⟨24,73,164,96,165⟩,
      ⟨25,65,166,89,167⟩, ⟨26,51,168,76,169⟩, ⟨27,92,170,118,171⟩, ⟨28,79,172,106,173⟩,
      ⟨29,85,174,113,175⟩, ⟨30,94,176,123,177⟩, ⟨31,71,178,101,179⟩, ⟨32,77,180,108,181⟩,
      ⟨33,80,182,112,183⟩, ⟨34,91,184,124,185⟩, ⟨35,88,186,122,187⟩, ⟨36,72,188,107,189⟩,
      ⟨37,84,190,120,191⟩, ⟨38,90,192,127,193⟩, ⟨39,55,194,93,195⟩, ⟨40,86,196,125,197⟩,
      ⟨41,63,198,103,199⟩, ⟨42,54,200,95,201⟩, ⟨43,60,202,102,203⟩, ⟨44,56,204,99,205⟩,
      ⟨45,66,206,110,207⟩, ⟨46,64,208,109,209⟩, ⟨47,59,210,105,211⟩, ⟨48,53,212,100,213⟩,
      ⟨49,78,214,126,215⟩, ⟨20,115,216,133,218⟩],217,219⟩
  | 7, 46 => ⟨[⟨8,66,146,73,147⟩, ⟨9,69,148,77,149⟩, ⟨10,87,150,96,151⟩, ⟨11,134,152,144,153⟩,
      ⟨12,129,154,140,155⟩, ⟨13,106,156,118,157⟩, ⟨15,56,158,70,159⟩, ⟨16,64,160,79,161⟩,
      ⟨17,126,162,142,163⟩, ⟨18,124,164,141,165⟩, ⟨19,71,166,89,167⟩, ⟨20,104,168,123,169⟩,
      ⟨21,110,170,130,171⟩, ⟨22,107,172,128,173⟩, ⟨23,54,174,76,175⟩, ⟨24,98,176,121,177⟩,
      ⟨25,103,178,127,179⟩, ⟨26,97,180,122,181⟩, ⟨27,68,182,94,183⟩, ⟨28,57,184,84,185⟩,
      ⟨29,58,186,86,187⟩, ⟨30,91,188,120,189⟩, ⟨31,83,190,113,191⟩, ⟨32,112,192,143,193⟩,
      ⟨33,105,194,137,195⟩, ⟨34,82,196,115,197⟩, ⟨35,65,198,99,199⟩, ⟨36,55,200,90,201⟩,
      ⟨37,81,202,117,203⟩, ⟨38,63,204,100,205⟩, ⟨39,78,206,116,207⟩, ⟨40,62,208,101,209⟩,
      ⟨41,74,210,114,211⟩, ⟨42,95,212,136,213⟩, ⟨43,60,214,102,215⟩, ⟨44,92,216,135,217⟩,
      ⟨45,67,218,111,219⟩, ⟨46,93,220,138,221⟩, ⟨47,85,222,131,223⟩, ⟨48,72,224,119,225⟩,
      ⟨49,61,226,109,227⟩, ⟨50,59,228,108,229⟩, ⟨51,75,230,125,231⟩, ⟨52,88,232,139,233⟩,
      ⟨53,80,234,132,235⟩, ⟨14,133,236,145,238⟩],237,239⟩
  | _, _ => ⟨[],0,0⟩

end PentagonTable
end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (q:=0) (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

/- EvenPentagonCertificates -/
section
namespace TwoHams.EvenPentagons

private def trade (P : PentagonPlan) (remove : List ℕ) (insert : List PentagonRow) (u v : ℕ) : PentagonPlan :=
  ⟨(P.rows.zipIdx.filterMap fun (r,i) => if i∈remove then none else some r) ++ insert,u,v⟩

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else if w=6 ∧ s=0 then 4 else s

def bounded (w r : ℕ) := r ≤ PentagonTable.limit w ∨ r < seed w r ∨
  r-seed w r < 2*(w+5*seed w r+2)-1

private def plan (w r : ℕ) : PentagonPlan := match w,r with
  | 7,3 => trade (PentagonTable.plan 7 3) [0,1] [⟨8,14,18,17,23⟩,⟨10,16,20,22,24⟩] 9 11
  | 7,7 => trade (PentagonTable.plan 7 7) [0,1] [⟨8,9,26,10,33⟩,⟨12,28,42,38,44⟩] 27 29
  | 7,11 => trade (PentagonTable.plan 7 11) [0,10] [⟨8,21,55,38,46⟩,⟨15,29,62,42,64⟩] 57 59
  | 7,15 => trade (PentagonTable.plan 7 15) [14] [⟨12,42,82,52,84⟩] 81 83
  | 7,19 => trade (PentagonTable.plan 7 19) [18] [⟨11,55,102,64,104⟩] 101 103
  | 7,23 => trade (PentagonTable.plan 7 23) [22] [⟨13,65,122,76,124⟩] 121 123
  | 7,27 => trade (PentagonTable.plan 7 27) [26] [⟨12,78,142,88,144⟩] 141 143
  | 7,31 => trade (PentagonTable.plan 7 31) [30] [⟨9,93,162,100,164⟩] 161 163
  | 7,35 => trade (PentagonTable.plan 7 35) [34] [⟨35,79,182,112,184⟩] 181 183
  | _,_ => PentagonTable.plan w r

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plans7 (r : ℕ) (early : bounded 7 r) (e6 : ¬(7=6 ∧ r=0))
    (e8 : ¬(7=8 ∧ r=1)) : EvenPentagonPlan 7 r := by
  by_cases edited : r=3 ∨ r=7 ∨ r=11 ∨ r=15 ∨ r=19 ∨ r=23 ∨ r=27 ∨ r=31 ∨ r=35
  · refine ⟨plan 7 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases edited with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have list : r=0 ∨ r=1 ∨ r=2 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=16 ∨ r=18 ∨ r=20 ∨ r=22 ∨ r=24 ∨ r=26 ∨ r=30 ∨ r=34 ∨ r=38 ∨ r=42 ∨ r=46 := by
      simp only [bounded,seed,PentagonTable.limit] at early
      split_ifs at early <;> omega
    refine ⟨PentagonTable.plan 7 r,PentagonPlan.valid_of_check ?_,?_⟩ <;> rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem plans {w r : ℕ} (finite : ∀ s, bounded w s → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → EvenPentagonPlan w s) (lo : 4 ≤ w) (hi : w ≤ 8) (e6 : ¬(w=6 ∧ r=0))
    (e8 : ¬(w=8 ∧ r=1)) : EvenPentagonPlan w r := by
  by_cases b : bounded w r
  · exact finite r b e6 e8
  let s := seed w r
  have bound : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := by unfold bounded at b; dsimp [s]; omega
  have low : bounded w s := by
    left
    interval_cases w <;> simp [s,seed,PentagonTable.limit] <;> split_ifs <;> omega
  have p := finite s low (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs; omega)
    (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs <;> omega)
  have cong : (r-s)%4=(2*(w+5*s+2)-1)%4 := by
    dsimp [s,seed] at bound ⊢
    split_ifs at bound ⊢ <;> omega
  have all := p.extend (odd_langford_pentagons (by omega) bound.2 cong)
  simpa only [Nat.add_sub_of_le bound.1] using all

end TwoHams.EvenPentagons
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case3Proof : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H3]
  intro n ev hn inst w s h lo hi hh total e6 e8
  have finite (a : ℕ) (bd : EvenPentagons.bounded w a) (x : ¬(w=6 ∧ a=0)) (y : ¬(w=8 ∧ a=1)) : EvenPentagonPlan w a := by
    interval_cases w
    · exact EvenPentagons.plans7 a bd x y
  obtain ⟨P,valid,ok⟩ := EvenPentagons.plans finite (by omega) (by omega) e6 e8
  exact P.realizes_even ev hn valid ok hh total

end OMACombCase3


namespace OMACombCase4

/-! Difference partitions for even-order cycle decompositions.

Balanced quintuples of differences yield pentagons by translation. The two
other differences in the initial interval yield Hamilton cycles, and the
upper interval supplies the remaining Hamilton cycles and a perfect matching.

The cycle constructions, Hamilton decompositions and Langford extension are
from AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H3.
-/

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

private theorem empty_jumps : Realizes (Circulant n ∅) 0 := by
  classical
  refine ⟨0, ?_, by simp [lengths]⟩
  intro e he
  obtain ⟨_,h,_⟩ := (circulant_edge_iff (by simp [Short]) _).mp (mem_edgeFinset.mp he)
  simp at h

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

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using empty_jumps (n := n)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams
end

/- Completing the upper interval -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem complete_prefix_even {n b w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + rep h n) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,matching,tail⟩ := upper_including_zero even hn sum
  rw [complement_interval b (by omega)] at matching tail
  let G := completeGraph (Fin n) \ J.spanningCoe
  have incl : B ≤ G := by
    intro x y he
    exact ⟨he.ne, fun hm => (matching hm).2 he⟩
  have rest : Realizes (G \ B) (rep h n) := by
    convert tail using 1
    ext x y
    change ((x≠y ∧ ¬J.Adj x y) ∧ ¬B.Adj x y) ↔ ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y)
    tauto
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base rest
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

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
  | nil => simpa [rep] using empty_jumps (n := n)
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

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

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

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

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

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

namespace TwoHams.WidthEight

/-- At the bottom of the interval, each balanced row gives five signed
differences for a pentagon, and the final two differences give two Hamilton cycles. -/
private def plan : ℕ → PentagonPlan
  | 0 => ⟨[],9,10⟩
  | 2 => ⟨[⟨9,12,14,15,20⟩, ⟨10,11,13,16,18⟩],17,19⟩
  | 3 => ⟨[⟨9,10,19,18,20⟩, ⟨11,13,14,16,22⟩, ⟨12,15,17,21,23⟩],24,25⟩
  | 4 => ⟨[⟨9,10,17,13,23⟩, ⟨11,15,18,19,25⟩, ⟨12,21,22,27,28⟩, ⟨14,16,20,24,26⟩],29,30⟩
  | 5 => ⟨[⟨9,13,20,12,30⟩, ⟨10,18,26,22,32⟩, ⟨11,15,25,23,28⟩, ⟨14,16,21,24,27⟩,
      ⟨17,19,29,31,34⟩],33,35⟩
  | 6 => ⟨[⟨9,16,28,22,31⟩, ⟨10,12,34,26,30⟩, ⟨11,17,33,21,40⟩, ⟨13,15,18,14,32⟩,
      ⟨19,23,25,29,38⟩, ⟨20,24,27,35,36⟩],37,39⟩
  | 7 => ⟨[⟨9,14,19,18,24⟩, ⟨10,32,38,37,43⟩, ⟨11,29,41,39,42⟩, ⟨12,13,30,15,40⟩,
      ⟨16,20,25,28,33⟩, ⟨17,22,26,31,34⟩, ⟨21,23,27,35,36⟩],44,45⟩
  | 8 => ⟨[⟨9,17,21,10,37⟩, ⟨11,24,35,32,38⟩, ⟨12,18,33,22,41⟩, ⟨13,29,45,43,44⟩,
      ⟨14,23,36,25,48⟩, ⟨15,20,34,27,42⟩, ⟨16,19,39,28,46⟩, ⟨26,30,31,40,47⟩],49,50⟩
  | 9 => ⟨[⟨9,30,41,33,47⟩, ⟨10,23,31,22,42⟩, ⟨11,19,48,29,49⟩, ⟨12,26,36,24,50⟩,
      ⟨13,35,43,45,46⟩, ⟨14,17,25,18,38⟩, ⟨15,21,52,34,54⟩, ⟨16,28,44,37,51⟩,
      ⟨20,27,32,39,40⟩],53,55⟩
  | 10 => ⟨[⟨9,23,40,30,42⟩, ⟨10,13,48,15,56⟩, ⟨11,16,47,35,39⟩, ⟨12,29,36,19,58⟩,
      ⟨14,25,41,26,54⟩, ⟨17,22,53,43,49⟩, ⟨18,32,51,46,55⟩, ⟨20,21,24,28,37⟩,
      ⟨27,31,44,50,52⟩, ⟨33,34,38,45,60⟩],57,59⟩
  | 11 => ⟨[⟨9,45,49,44,59⟩, ⟨10,14,52,35,41⟩, ⟨11,33,50,43,51⟩, ⟨12,17,57,26,60⟩,
      ⟨13,16,53,28,54⟩, ⟨15,19,37,24,47⟩, ⟨18,22,56,34,62⟩, ⟨20,27,58,42,63⟩,
      ⟨21,32,38,36,55⟩, ⟨23,29,40,31,61⟩, ⟨25,30,39,46,48⟩],64,65⟩
  | 12 => ⟨[⟨9,20,36,13,52⟩, ⟨10,46,48,37,67⟩, ⟨11,31,60,47,55⟩, ⟨12,44,63,54,65⟩,
      ⟨14,26,30,29,41⟩, ⟨15,22,49,27,59⟩, ⟨16,33,64,56,57⟩, ⟨17,18,58,43,50⟩,
      ⟨19,32,45,34,62⟩, ⟨21,25,28,23,51⟩, ⟨24,35,40,38,61⟩, ⟨39,42,53,66,68⟩],69,70⟩
  | 13 => ⟨[⟨9,11,30,21,29⟩, ⟨10,25,65,37,63⟩, ⟨12,34,62,41,67⟩, ⟨13,15,51,35,44⟩,
      ⟨14,46,59,45,74⟩, ⟨16,43,61,50,70⟩, ⟨17,39,64,54,66⟩, ⟨18,42,56,48,68⟩,
      ⟨19,24,69,52,60⟩, ⟨20,47,53,49,71⟩, ⟨22,23,31,36,40⟩, ⟨26,27,33,28,58⟩,
      ⟨32,38,57,55,72⟩],73,75⟩
  | 14 => ⟨[⟨9,22,38,29,40⟩, ⟨10,26,60,25,71⟩, ⟨11,45,51,32,75⟩, ⟨12,18,65,21,74⟩,
      ⟨13,15,69,41,56⟩, ⟨14,19,47,37,43⟩, ⟨16,42,64,49,73⟩, ⟨17,24,78,57,62⟩,
      ⟨20,27,36,31,52⟩, ⟨23,33,58,48,66⟩, ⟨28,35,53,55,61⟩, ⟨30,39,70,67,72⟩,
      ⟨34,50,59,63,80⟩, ⟨44,46,54,68,76⟩],77,79⟩
  | 15 => ⟨[⟨9,35,72,43,73⟩, ⟨10,37,82,46,83⟩, ⟨11,32,74,42,75⟩, ⟨12,30,78,41,79⟩,
      ⟨13,28,80,40,81⟩, ⟨14,36,70,49,71⟩, ⟨15,25,76,39,77⟩, ⟨16,38,68,53,69⟩,
      ⟨17,31,64,47,65⟩, ⟨18,34,66,51,67⟩, ⟨19,27,62,45,63⟩, ⟨20,33,60,52,61⟩,
      ⟨21,24,58,44,59⟩, ⟨22,29,56,50,57⟩, ⟨23,26,54,48,55⟩],84,85⟩
  | 16 => ⟨[⟨9,34,85,42,86⟩, ⟨10,35,87,44,88⟩, ⟨11,38,75,48,76⟩, ⟨12,43,83,54,84⟩,
      ⟨13,27,77,39,78⟩, ⟨14,40,79,53,80⟩, ⟨15,31,81,45,82⟩, ⟨16,26,69,41,70⟩,
      ⟨17,36,71,52,72⟩, ⟨18,30,67,47,68⟩, ⟨19,32,73,50,74⟩, ⟨20,37,65,56,66⟩,
      ⟨21,29,63,49,64⟩, ⟨22,25,61,46,62⟩, ⟨23,33,59,55,60⟩, ⟨24,28,57,51,58⟩],89,90⟩
  | 17 => ⟨[⟨9,34,92,41,94⟩, ⟨10,48,84,57,85⟩, ⟨11,33,86,43,87⟩, ⟨12,31,82,42,83⟩,
      ⟨13,35,80,47,81⟩, ⟨14,39,78,52,79⟩, ⟨15,44,88,58,89⟩, ⟨16,40,90,55,91⟩,
      ⟨17,37,72,53,73⟩, ⟨18,29,74,46,75⟩, ⟨19,36,76,54,77⟩, ⟨20,26,70,45,71⟩,
      ⟨21,30,66,50,67⟩, ⟨22,38,68,59,69⟩, ⟨23,27,64,49,65⟩, ⟨24,28,62,51,63⟩,
      ⟨25,32,60,56,61⟩],93,95⟩
  | 18 => ⟨[⟨9,49,98,56,100⟩, ⟨10,39,91,48,92⟩, ⟨11,34,87,44,88⟩, ⟨12,29,81,40,82⟩,
      ⟨13,30,93,42,94⟩, ⟨14,37,85,50,86⟩, ⟨15,46,95,60,96⟩, ⟨16,43,79,58,80⟩,
      ⟨17,35,89,51,90⟩, ⟨18,45,75,62,76⟩, ⟨19,41,73,59,74⟩, ⟨20,36,77,55,78⟩,
      ⟨21,27,71,47,72⟩, ⟨22,31,83,52,84⟩, ⟨23,32,69,54,70⟩, ⟨24,38,67,61,68⟩,
      ⟨25,33,65,57,66⟩, ⟨26,28,63,53,64⟩],97,99⟩
  | 20 => ⟨[⟨9,59,95,67,96⟩, ⟨10,55,97,64,98⟩, ⟨11,37,103,47,104⟩, ⟨12,52,107,63,108⟩,
      ⟨13,36,93,48,94⟩, ⟨14,33,89,46,90⟩, ⟨15,42,99,56,100⟩, ⟨16,38,101,53,102⟩,
      ⟨17,41,105,57,106⟩, ⟨18,43,91,60,92⟩, ⟨19,32,87,50,88⟩, ⟨20,30,85,49,86⟩,
      ⟨21,34,81,54,82⟩, ⟨22,45,83,66,84⟩, ⟨23,29,77,51,78⟩, ⟨24,39,79,62,80⟩,
      ⟨25,44,75,68,76⟩, ⟨26,40,73,65,74⟩, ⟨27,35,71,61,72⟩, ⟨28,31,69,58,70⟩],109,110⟩
  | 21 => ⟨[⟨9,34,112,41,114⟩, ⟨10,59,100,68,101⟩, ⟨11,55,108,65,109⟩, ⟨12,36,96,47,97⟩,
      ⟨13,54,104,66,105⟩, ⟨14,39,106,52,107⟩, ⟨15,48,110,62,111⟩, ⟨16,45,92,60,93⟩,
      ⟨17,51,102,67,103⟩, ⟨18,46,90,63,91⟩, ⟨19,32,94,50,95⟩, ⟨20,30,88,49,89⟩,
      ⟨21,37,98,57,99⟩, ⟨22,35,86,56,87⟩, ⟨23,31,84,53,85⟩, ⟨24,38,82,61,83⟩,
      ⟨25,40,80,64,81⟩, ⟨26,33,76,58,77⟩, ⟨27,44,78,70,79⟩, ⟨28,42,74,69,75⟩,
      ⟨29,43,72,71,73⟩],113,115⟩
  | 22 => ⟨[⟨9,37,118,44,120⟩, ⟨10,63,103,72,104⟩, ⟨11,58,105,68,106⟩, ⟨12,38,99,49,100⟩,
      ⟨13,57,113,69,114⟩, ⟨14,43,115,56,116⟩, ⟨15,41,111,55,112⟩, ⟨16,39,109,54,110⟩,
      ⟨17,31,95,47,96⟩, ⟨18,35,97,52,98⟩, ⟨19,53,107,71,108⟩, ⟨20,45,101,64,102⟩,
      ⟨21,50,93,70,94⟩, ⟨22,46,91,67,92⟩, ⟨23,51,89,73,90⟩, ⟨24,36,87,59,88⟩,
      ⟨25,42,85,66,86⟩, ⟨26,40,81,65,82⟩, ⟨27,48,79,74,80⟩, ⟨28,34,83,61,84⟩,
      ⟨29,32,77,60,78⟩, ⟨30,33,75,62,76⟩],117,119⟩
  | 24 => ⟨[⟨9,46,111,54,112⟩, ⟨10,58,119,67,120⟩, ⟨11,68,107,78,108⟩, ⟨12,64,117,75,118⟩,
      ⟨13,61,103,73,104⟩, ⟨14,35,125,48,126⟩, ⟨15,39,115,53,116⟩, ⟨16,65,101,80,102⟩,
      ⟨17,36,113,52,114⟩, ⟨18,40,121,57,122⟩, ⟨19,37,123,55,124⟩, ⟨20,41,99,60,100⟩,
      ⟨21,50,127,70,128⟩, ⟨22,51,105,72,106⟩, ⟨23,44,109,66,110⟩, ⟨24,56,95,79,96⟩,
      ⟨25,38,97,62,98⟩, ⟨26,49,91,74,92⟩, ⟨27,33,93,59,94⟩, ⟨28,42,89,69,90⟩,
      ⟨29,43,85,71,86⟩, ⟨30,34,87,63,88⟩, ⟨31,47,83,77,84⟩, ⟨32,45,81,76,82⟩],129,130⟩
  | 25 => ⟨[⟨9,74,132,81,134⟩, ⟨10,46,130,55,131⟩, ⟨11,37,128,47,129⟩, ⟨12,68,112,79,113⟩,
      ⟨13,60,116,72,117⟩, ⟨14,39,108,52,109⟩, ⟨15,56,126,70,127⟩, ⟨16,61,124,76,125⟩,
      ⟨17,57,118,73,119⟩, ⟨18,34,104,51,105⟩, ⟨19,36,120,54,121⟩, ⟨20,43,122,62,123⟩,
      ⟨21,44,114,64,115⟩, ⟨22,42,110,63,111⟩, ⟨23,49,100,71,101⟩, ⟨24,59,98,82,99⟩,
      ⟨25,53,102,77,103⟩, ⟨26,58,106,83,107⟩, ⟨27,41,96,67,97⟩, ⟨28,38,94,65,95⟩,
      ⟨29,50,92,78,93⟩, ⟨30,40,90,69,91⟩, ⟨31,45,88,75,89⟩, ⟨32,35,86,66,87⟩,
      ⟨33,48,84,80,85⟩],133,135⟩
  | 26 => ⟨[⟨9,37,138,44,140⟩, ⟨10,60,117,69,118⟩, ⟨11,36,103,46,104⟩, ⟨12,61,135,72,136⟩,
      ⟨13,63,127,75,128⟩, ⟨14,64,129,77,130⟩, ⟨15,39,111,53,112⟩, ⟨16,67,115,82,116⟩,
      ⟨17,41,119,57,120⟩, ⟨18,66,133,83,134⟩, ⟨19,38,113,56,114⟩, ⟨20,59,131,78,132⟩,
      ⟨21,35,101,55,102⟩, ⟨22,49,123,70,124⟩, ⟨23,62,121,84,122⟩, ⟨24,42,125,65,126⟩,
      ⟨25,47,105,71,106⟩, ⟨26,43,107,68,108⟩, ⟨27,50,109,76,110⟩, ⟨28,52,99,79,100⟩,
      ⟨29,58,95,86,96⟩, ⟨30,45,97,74,98⟩, ⟨31,51,93,81,94⟩, ⟨32,54,91,85,92⟩,
      ⟨33,48,89,80,90⟩, ⟨34,40,87,73,88⟩],137,139⟩
  | 28 => ⟨[⟨9,77,139,85,140⟩, ⟨10,55,143,64,144⟩, ⟨11,66,141,76,142⟩, ⟨12,41,115,52,116⟩,
      ⟨13,74,145,86,146⟩, ⟨14,37,109,50,110⟩, ⟨15,68,135,82,136⟩, ⟨16,48,127,63,128⟩,
      ⟨17,44,125,60,126⟩, ⟨18,71,133,88,134⟩, ⟨19,69,123,87,124⟩, ⟨20,42,119,61,120⟩,
      ⟨21,39,111,59,112⟩, ⟨22,70,129,91,130⟩, ⟨23,43,147,65,148⟩, ⟨24,67,137,90,138⟩,
      ⟨25,38,113,62,114⟩, ⟨26,54,131,79,132⟩, ⟨27,58,117,84,118⟩, ⟨28,46,121,73,122⟩,
      ⟨29,53,107,81,108⟩, ⟨30,51,105,80,106⟩, ⟨31,45,103,75,104⟩, ⟨32,47,99,78,100⟩,
      ⟨33,40,101,72,102⟩, ⟨34,56,97,89,98⟩, ⟨35,49,95,83,96⟩, ⟨36,57,93,92,94⟩],149,150⟩
  | 29 => ⟨[⟨9,39,152,46,154⟩, ⟨10,64,144,73,145⟩, ⟨11,75,150,85,151⟩, ⟨12,83,114,94,115⟩,
      ⟨13,45,140,57,141⟩, ⟨14,40,124,53,125⟩, ⟨15,38,146,52,147⟩, ⟨16,66,136,81,137⟩,
      ⟨17,51,132,67,133⟩, ⟨18,60,134,77,135⟩, ⟨19,43,126,61,127⟩, ⟨20,74,138,93,139⟩,
      ⟨21,48,130,68,131⟩, ⟨22,70,112,91,113⟩, ⟨23,56,142,78,143⟩, ⟨24,65,120,88,121⟩,
      ⟨25,47,122,71,123⟩, ⟨26,54,116,79,117⟩, ⟨27,69,148,95,149⟩, ⟨28,62,118,89,119⟩,
      ⟨29,58,128,86,129⟩, ⟨30,63,110,92,111⟩, ⟨31,42,108,72,109⟩, ⟨32,59,104,90,105⟩,
      ⟨33,55,106,87,107⟩, ⟨34,49,102,82,103⟩, ⟨35,50,100,84,101⟩, ⟨36,41,98,76,99⟩,
      ⟨37,44,96,80,97⟩],153,155⟩
  | 30 => ⟨[⟨9,39,158,46,160⟩, ⟨10,52,143,61,144⟩, ⟨11,49,151,59,152⟩, ⟨12,83,145,94,146⟩,
      ⟨13,80,141,92,142⟩, ⟨14,82,129,95,130⟩, ⟨15,72,123,86,124⟩, ⟨16,40,153,55,154⟩,
      ⟨17,42,137,58,138⟩, ⟨18,68,127,85,128⟩, ⟨19,70,139,88,140⟩, ⟨20,45,155,64,156⟩,
      ⟨21,69,147,89,148⟩, ⟨22,60,131,81,132⟩, ⟨23,65,125,87,126⟩, ⟨24,56,133,79,134⟩,
      ⟨25,50,149,74,150⟩, ⟨26,66,117,91,118⟩, ⟨27,47,119,73,120⟩, ⟨28,51,135,78,136⟩,
      ⟨29,43,121,71,122⟩, ⟨30,48,111,77,112⟩, ⟨31,54,113,84,114⟩, ⟨32,67,115,98,116⟩,
      ⟨33,44,107,76,108⟩, ⟨34,63,109,96,110⟩, ⟨35,41,105,75,106⟩, ⟨36,62,103,97,104⟩,
      ⟨37,57,101,93,102⟩, ⟨38,53,99,90,100⟩],157,159⟩
  | 32 => ⟨[⟨9,95,151,103,152⟩, ⟨10,81,161,90,162⟩, ⟨11,69,165,79,166⟩, ⟨12,89,163,100,164⟩,
      ⟨13,43,121,55,122⟩, ⟨14,54,145,67,146⟩, ⟨15,73,153,87,154⟩, ⟨16,84,167,99,168⟩,
      ⟨17,48,131,64,132⟩, ⟨18,85,157,102,158⟩, ⟨19,78,159,96,160⟩, ⟨20,57,143,76,144⟩,
      ⟨21,51,135,71,136⟩, ⟨22,83,155,104,156⟩, ⟨23,53,141,75,142⟩, ⟨24,42,119,65,120⟩,
      ⟨25,44,123,68,124⟩, ⟨26,63,147,88,148⟩, ⟨27,60,149,86,150⟩, ⟨28,45,127,72,128⟩,
      ⟨29,46,129,74,130⟩, ⟨30,41,117,70,118⟩, ⟨31,47,133,77,134⟩, ⟨32,49,137,80,138⟩,
      ⟨33,50,139,82,140⟩, ⟨34,61,113,94,114⟩, ⟨35,58,115,92,116⟩, ⟨36,66,125,101,126⟩,
      ⟨37,62,111,98,112⟩, ⟨38,56,109,93,110⟩, ⟨39,59,107,97,108⟩, ⟨40,52,105,91,106⟩],169,170⟩
  | 33 => ⟨[⟨9,90,172,97,174⟩, ⟨10,55,156,64,157⟩, ⟨11,46,132,56,133⟩, ⟨12,48,134,59,135⟩,
      ⟨13,87,166,99,167⟩, ⟨14,53,148,66,149⟩, ⟨15,92,168,106,169⟩, ⟨16,89,158,104,159⟩,
      ⟨17,70,154,86,155⟩, ⟨18,76,150,93,151⟩, ⟨19,45,128,63,129⟩, ⟨20,72,162,91,163⟩,
      ⟨21,80,164,100,165⟩, ⟨22,54,146,75,147⟩, ⟨23,60,160,82,161⟩, ⟨24,42,124,65,125⟩,
      ⟨25,71,152,95,153⟩, ⟨26,44,140,69,141⟩, ⟨27,68,144,94,145⟩, ⟨28,58,170,85,171⟩,
      ⟨29,77,138,105,139⟩, ⟨30,50,142,79,143⟩, ⟨31,73,126,103,127⟩, ⟨32,47,136,78,137⟩,
      ⟨33,51,130,83,131⟩, ⟨34,74,120,107,121⟩, ⟨35,67,122,101,123⟩, ⟨36,49,118,84,119⟩,
      ⟨37,52,116,88,117⟩, ⟨38,61,114,98,115⟩, ⟨39,43,112,81,113⟩, ⟨40,57,110,96,111⟩,
      ⟨41,62,108,102,109⟩],173,175⟩
  | 34 => ⟨[⟨9,52,178,59,180⟩, ⟨10,91,173,100,174⟩, ⟨11,48,137,58,138⟩, ⟨12,88,169,99,170⟩,
      ⟨13,53,147,65,148⟩, ⟨14,47,133,60,134⟩, ⟨15,94,161,108,162⟩, ⟨16,82,171,97,172⟩,
      ⟨17,89,165,105,166⟩, ⟨18,67,167,84,168⟩, ⟨19,51,135,69,136⟩, ⟨20,55,145,74,146⟩,
      ⟨21,73,153,93,154⟩, ⟨22,80,155,101,156⟩, ⟨23,56,175,78,176⟩, ⟨24,83,157,106,158⟩,
      ⟨25,72,163,96,164⟩, ⟨26,85,151,110,152⟩, ⟨27,64,159,90,160⟩, ⟨28,43,131,70,132⟩,
      ⟨29,49,139,77,140⟩, ⟨30,66,141,95,142⟩, ⟨31,57,149,87,150⟩, ⟨32,44,143,75,144⟩,
      ⟨33,71,129,103,130⟩, ⟨34,76,125,109,126⟩, ⟨35,45,127,79,128⟩, ⟨36,46,121,81,122⟩,
      ⟨37,50,123,86,124⟩, ⟨38,61,119,98,120⟩, ⟨39,54,115,92,116⟩, ⟨40,68,117,107,118⟩,
      ⟨41,62,113,102,114⟩, ⟨42,63,111,104,112⟩],177,179⟩
  | 36 => ⟨[⟨9,99,167,107,168⟩, ⟨10,84,179,93,180⟩, ⟨11,102,137,112,138⟩, ⟨12,60,173,71,174⟩,
      ⟨13,47,181,59,182⟩, ⟨14,49,175,62,176⟩, ⟨15,50,185,64,186⟩, ⟨16,91,155,106,156⟩,
      ⟨17,56,169,72,170⟩, ⟨18,94,143,111,144⟩, ⟨19,65,165,83,166⟩, ⟨20,69,187,88,188⟩,
      ⟨21,48,177,68,178⟩, ⟨22,92,139,113,140⟩, ⟨23,52,183,74,184⟩, ⟨24,82,147,105,148⟩,
      ⟨25,61,171,85,172⟩, ⟨26,70,163,95,164⟩, ⟨27,51,161,77,162⟩, ⟨28,89,145,116,146⟩,
      ⟨29,75,159,103,160⟩, ⟨30,80,133,109,134⟩, ⟨31,57,151,87,152⟩, ⟨32,79,135,110,136⟩,
      ⟨33,46,157,78,158⟩, ⟨34,81,141,114,142⟩, ⟨35,67,153,101,154⟩, ⟨36,73,149,108,150⟩,
      ⟨37,54,131,90,132⟩, ⟨38,63,127,100,128⟩, ⟨39,66,129,104,130⟩, ⟨40,76,125,115,126⟩,
      ⟨41,58,121,98,122⟩, ⟨42,45,123,86,124⟩, ⟨43,55,119,97,120⟩, ⟨44,53,117,96,118⟩],189,190⟩
  | 37 => ⟨[⟨9,54,192,61,194⟩, ⟨10,78,188,87,189⟩, ⟨11,55,150,65,151⟩, ⟨12,107,190,118,191⟩,
      ⟨13,93,184,105,185⟩, ⟨14,100,176,113,177⟩, ⟨15,96,186,110,187⟩, ⟨16,97,178,112,179⟩,
      ⟨17,70,168,86,169⟩, ⟨18,46,138,63,139⟩, ⟨19,51,146,69,147⟩, ⟨20,90,170,109,171⟩,
      ⟨21,60,148,80,149⟩, ⟨22,98,182,119,183⟩, ⟨23,89,180,111,181⟩, ⟨24,56,166,79,167⟩,
      ⟨25,49,142,73,143⟩, ⟨26,58,152,83,153⟩, ⟨27,75,174,101,175⟩, ⟨28,57,154,84,155⟩,
      ⟨29,48,140,76,141⟩, ⟨30,66,160,95,161⟩, ⟨31,64,164,94,165⟩, ⟨32,77,162,108,163⟩,
      ⟨33,72,172,104,173⟩, ⟨34,52,156,85,157⟩, ⟨35,82,144,116,145⟩, ⟨36,68,158,103,159⟩,
      ⟨37,81,136,117,137⟩, ⟨38,62,132,99,133⟩, ⟨39,53,134,91,135⟩, ⟨40,67,130,106,131⟩,
      ⟨41,74,128,114,129⟩, ⟨42,47,126,88,127⟩, ⟨43,50,124,92,125⟩, ⟨44,59,122,102,123⟩,
      ⟨45,71,120,115,121⟩],193,195⟩
  | 38 => ⟨[⟨9,110,198,117,200⟩, ⟨10,112,149,121,150⟩, ⟨11,47,141,57,142⟩, ⟨12,55,163,66,164⟩,
      ⟨13,104,193,116,194⟩, ⟨14,109,195,122,196⟩, ⟨15,99,155,113,156⟩, ⟨16,92,153,107,154⟩,
      ⟨17,53,177,69,178⟩, ⟨18,98,181,115,182⟩, ⟨19,52,175,70,176⟩, ⟨20,67,173,86,174⟩,
      ⟨21,74,187,94,188⟩, ⟨22,64,171,85,172⟩, ⟨23,80,191,102,192⟩, ⟨24,82,189,105,190⟩,
      ⟨25,72,183,96,184⟩, ⟨26,62,151,87,152⟩, ⟨27,71,159,97,160⟩, ⟨28,54,167,81,168⟩,
      ⟨29,65,179,93,180⟩, ⟨30,59,169,88,170⟩, ⟨31,49,145,79,146⟩, ⟨32,58,165,89,166⟩,
      ⟨33,51,147,83,148⟩, ⟨34,68,161,101,162⟩, ⟨35,77,157,111,158⟩, ⟨36,73,185,108,186⟩,
      ⟨37,84,143,120,144⟩, ⟨38,63,139,100,140⟩, ⟨39,76,137,114,138⟩, ⟨40,56,133,95,134⟩,
      ⟨41,78,135,118,136⟩, ⟨42,50,129,91,130⟩, ⟨43,48,131,90,132⟩, ⟨44,60,127,103,128⟩,
      ⟨45,75,125,119,126⟩, ⟨46,61,123,106,124⟩],197,199⟩
  | 40 => ⟨[⟨9,56,175,64,176⟩, ⟨10,60,181,69,182⟩, ⟨11,51,189,61,190⟩, ⟨12,98,197,109,198⟩,
      ⟨13,62,207,74,208⟩, ⟨14,84,203,97,204⟩, ⟨15,111,153,125,154⟩, ⟨16,107,157,122,158⟩,
      ⟨17,94,191,110,192⟩, ⟨18,50,205,67,206⟩, ⟨19,108,145,126,146⟩, ⟨20,57,173,76,174⟩,
      ⟨21,59,183,79,184⟩, ⟨22,96,163,117,164⟩, ⟨23,83,171,105,172⟩, ⟨24,55,193,78,194⟩,
      ⟨25,80,201,104,202⟩, ⟨26,66,195,91,196⟩, ⟨27,101,147,127,148⟩, ⟨28,93,159,120,160⟩,
      ⟨29,71,179,99,180⟩, ⟨30,92,199,121,200⟩, ⟨31,58,185,88,186⟩, ⟨32,85,167,116,168⟩,
      ⟨33,70,177,102,178⟩, ⟨34,54,187,87,188⟩, ⟨35,52,165,86,166⟩, ⟨36,89,155,124,156⟩,
      ⟨37,77,169,113,170⟩, ⟨38,82,161,119,162⟩, ⟨39,90,149,128,150⟩, ⟨40,75,151,114,152⟩,
      ⟨41,63,143,103,144⟩, ⟨42,65,139,106,140⟩, ⟨43,81,141,123,142⟩, ⟨44,72,137,115,138⟩,
      ⟨45,68,135,112,136⟩, ⟨46,73,133,118,134⟩, ⟨47,49,131,95,132⟩, ⟨48,53,129,100,130⟩],209,210⟩
  | 42 => ⟨[⟨9,119,218,126,220⟩, ⟨10,121,185,130,186⟩, ⟨11,57,169,67,170⟩, ⟨12,105,203,116,204⟩,
      ⟨13,53,157,65,158⟩, ⟨14,90,201,103,202⟩, ⟨15,83,207,97,208⟩, ⟨16,64,181,79,182⟩,
      ⟨17,55,159,71,160⟩, ⟨18,51,153,68,154⟩, ⟨19,52,149,70,150⟩, ⟨20,106,213,125,214⟩,
      ⟨21,56,171,76,172⟩, ⟨22,113,193,134,194⟩, ⟨23,58,165,80,166⟩, ⟨24,72,205,95,206⟩,
      ⟨25,91,187,115,188⟩, ⟨26,74,215,99,216⟩, ⟨27,88,209,114,210⟩, ⟨28,60,197,87,198⟩,
      ⟨29,84,195,112,196⟩, ⟨30,89,199,118,200⟩, ⟨31,92,189,122,190⟩, ⟨32,100,211,131,212⟩,
      ⟨33,77,173,109,174⟩, ⟨34,96,179,129,180⟩, ⟨35,86,191,120,192⟩, ⟨36,75,175,110,176⟩,
      ⟨37,66,177,102,178⟩, ⟨38,61,161,98,162⟩, ⟨39,94,163,132,164⟩, ⟨40,69,183,108,184⟩,
      ⟨41,93,151,133,152⟩, ⟨42,63,155,104,156⟩, ⟨43,85,167,127,168⟩, ⟨44,81,147,124,148⟩,
      ⟨45,73,143,117,144⟩, ⟨46,78,145,123,146⟩, ⟨47,82,141,128,142⟩, ⟨48,54,139,101,140⟩,
      ⟨49,59,137,107,138⟩, ⟨50,62,135,111,136⟩],217,219⟩
  | 44 => ⟨[⟨9,67,223,75,224⟩, ⟨10,63,221,72,222⟩, ⟨11,58,227,68,228⟩, ⟨12,114,179,125,180⟩,
      ⟨13,59,217,71,218⟩, ⟨14,69,219,82,220⟩, ⟨15,64,225,78,226⟩, ⟨16,100,197,115,198⟩,
      ⟨17,80,215,96,216⟩, ⟨18,66,211,83,212⟩, ⟨19,102,201,120,202⟩, ⟨20,108,173,127,174⟩,
      ⟨21,74,213,94,214⟩, ⟨22,116,193,137,194⟩, ⟨23,54,209,76,210⟩, ⟨24,56,205,79,206⟩,
      ⟨25,109,155,133,156⟩, ⟨26,105,167,130,168⟩, ⟨27,61,207,87,208⟩, ⟨28,85,203,112,204⟩,
      ⟨29,110,161,138,162⟩, ⟨30,88,187,117,188⟩, ⟨31,89,189,119,190⟩, ⟨32,93,195,124,196⟩,
      ⟨33,99,175,131,176⟩, ⟨34,106,165,139,166⟩, ⟨35,101,171,135,172⟩, ⟨36,91,181,126,182⟩,
      ⟨37,104,169,140,170⟩, ⟨38,55,199,92,200⟩, ⟨39,98,159,136,160⟩, ⟨40,95,157,134,158⟩,
      ⟨41,57,183,97,184⟩, ⟨42,81,191,122,192⟩, ⟨43,90,163,132,164⟩, ⟨44,86,185,129,186⟩,
      ⟨45,84,177,128,178⟩, ⟨46,73,153,118,154⟩, ⟨47,77,151,123,152⟩, ⟨48,60,149,107,150⟩,
      ⟨49,65,147,113,148⟩, ⟨50,62,145,111,146⟩, ⟨51,53,143,103,144⟩, ⟨52,70,141,121,142⟩],229,230⟩
  | 46 => ⟨[⟨9,68,238,75,240⟩, ⟨10,63,171,72,172⟩, ⟨11,116,229,126,230⟩, ⟨12,121,221,132,222⟩,
      ⟨13,125,235,137,236⟩, ⟨14,104,231,117,232⟩, ⟨15,56,163,70,164⟩, ⟨16,123,219,138,220⟩,
      ⟨17,115,223,131,224⟩, ⟨18,65,179,82,180⟩, ⟨19,55,161,73,162⟩, ⟨20,57,173,76,174⟩,
      ⟨21,81,209,101,210⟩, ⟨22,113,233,134,234⟩, ⟨23,107,225,129,226⟩, ⟨24,87,215,110,216⟩,
      ⟨25,59,169,83,170⟩, ⟨26,64,199,89,200⟩, ⟨27,60,175,86,176⟩, ⟨28,97,227,124,228⟩,
      ⟨29,112,217,140,218⟩, ⟨30,93,207,122,208⟩, ⟨31,84,213,114,214⟩, ⟨32,69,193,100,194⟩,
      ⟨33,62,187,94,188⟩, ⟨34,106,211,139,212⟩, ⟨35,77,203,111,204⟩, ⟨36,61,167,96,168⟩,
      ⟨37,99,205,135,206⟩, ⟨38,108,201,145,202⟩, ⟨39,67,191,105,192⟩, ⟨40,91,195,130,196⟩,
      ⟨41,79,197,119,198⟩, ⟨42,103,189,144,190⟩, ⟨43,85,181,127,182⟩, ⟨44,66,177,109,178⟩,
      ⟨45,58,165,102,166⟩, ⟨46,98,183,143,184⟩, ⟨47,74,185,120,186⟩, ⟨48,71,159,118,160⟩,
      ⟨49,88,157,136,158⟩, ⟨50,92,155,141,156⟩, ⟨51,78,153,128,154⟩, ⟨52,95,151,146,152⟩,
      ⟨53,90,149,142,150⟩, ⟨54,80,147,133,148⟩],237,239⟩
  | 48 => ⟨[⟨9,130,231,138,232⟩, ⟨10,124,225,133,226⟩, ⟨11,75,207,85,208⟩, ⟨12,63,175,74,176⟩,
      ⟨13,91,221,103,222⟩, ⟨14,128,223,141,224⟩, ⟨15,129,235,143,236⟩, ⟨16,134,233,149,234⟩,
      ⟨17,86,211,102,212⟩, ⟨18,65,185,82,186⟩, ⟨19,117,227,135,228⟩, ⟨20,73,191,92,192⟩,
      ⟨21,120,239,140,240⟩, ⟨22,80,205,101,206⟩, ⟨23,123,237,145,238⟩, ⟨24,58,169,81,170⟩,
      ⟨25,90,215,114,216⟩, ⟨26,127,229,152,230⟩, ⟨27,125,243,151,244⟩, ⟨28,95,241,122,242⟩,
      ⟨29,59,171,87,172⟩, ⟨30,121,245,150,246⟩, ⟨31,96,247,126,248⟩, ⟨32,76,209,107,210⟩,
      ⟨33,79,203,111,204⟩, ⟨34,67,179,100,180⟩, ⟨35,113,219,147,220⟩, ⟨36,109,217,144,218⟩,
      ⟨37,70,189,106,190⟩, ⟨38,57,167,94,168⟩, ⟨39,66,201,104,202⟩, ⟨40,60,181,99,182⟩,
      ⟨41,72,195,112,196⟩, ⟨42,78,199,119,200⟩, ⟨43,68,183,110,184⟩, ⟨44,62,173,105,174⟩,
      ⟨45,98,193,142,194⟩, ⟨46,71,197,116,198⟩, ⟨47,69,187,115,188⟩, ⟨48,61,177,108,178⟩,
      ⟨49,83,213,131,214⟩, ⟨50,88,165,137,166⟩, ⟨51,89,163,139,164⟩, ⟨52,97,161,148,162⟩,
      ⟨53,84,159,136,160⟩, ⟨54,93,157,146,158⟩, ⟨55,64,155,118,156⟩, ⟨56,77,153,132,154⟩],249,250⟩
  | 50 => ⟨[⟨9,133,258,140,260⟩, ⟨10,65,195,74,196⟩, ⟨11,75,199,85,200⟩, ⟨12,111,253,122,254⟩,
      ⟨13,142,245,154,246⟩, ⟨14,77,215,90,216⟩, ⟨15,136,243,150,244⟩, ⟨16,76,207,91,208⟩,
      ⟨17,102,249,118,250⟩, ⟨18,130,241,147,242⟩, ⟨19,70,189,88,190⟩, ⟨20,67,197,86,198⟩,
      ⟨21,129,251,149,252⟩, ⟨22,124,247,145,248⟩, ⟨23,131,255,153,256⟩, ⟨24,61,175,84,176⟩,
      ⟨25,119,233,143,234⟩, ⟨26,69,205,94,206⟩, ⟨27,71,185,97,186⟩, ⟨28,79,219,106,220⟩,
      ⟨29,59,187,87,188⟩, ⟨30,99,239,128,240⟩, ⟨31,114,235,144,236⟩, ⟨32,103,237,134,238⟩,
      ⟨33,105,227,137,228⟩, ⟨34,62,177,95,178⟩, ⟨35,89,229,123,230⟩, ⟨36,120,231,155,232⟩,
      ⟨37,96,223,132,224⟩, ⟨38,104,213,141,214⟩, ⟨39,78,211,116,212⟩, ⟨40,68,191,107,192⟩,
      ⟨41,117,225,157,226⟩, ⟨42,98,221,139,222⟩, ⟨43,109,209,151,210⟩, ⟨44,115,217,158,218⟩,
      ⟨45,83,201,127,202⟩, ⟨46,63,179,108,180⟩, ⟨47,80,203,126,204⟩, ⟨48,66,183,113,184⟩,
      ⟨49,64,181,112,182⟩, ⟨50,72,193,121,194⟩, ⟨51,60,173,110,174⟩, ⟨52,101,171,152,172⟩,
      ⟨53,73,167,125,168⟩, ⟨54,82,169,135,170⟩, ⟨55,92,165,146,166⟩, ⟨56,93,163,148,164⟩,
      ⟨57,100,161,156,162⟩, ⟨58,81,159,138,160⟩],257,259⟩
  | 54 => ⟨[⟨9,92,278,99,280⟩, ⟨10,71,273,80,274⟩, ⟨11,77,263,87,264⟩, ⟨12,82,275,93,276⟩,
      ⟨13,156,201,168,202⟩, ⟨14,78,271,91,272⟩, ⟨15,138,225,152,226⟩, ⟨16,85,267,100,268⟩,
      ⟨17,105,257,121,258⟩, ⟨18,102,255,119,256⟩, ⟨19,145,217,163,218⟩, ⟨20,69,269,88,270⟩,
      ⟨21,112,253,132,254⟩, ⟨22,73,265,94,266⟩, ⟨23,137,223,159,224⟩, ⟨24,147,205,170,206⟩,
      ⟨25,141,187,165,188⟩, ⟨26,133,199,158,200⟩, ⟨27,140,189,166,190⟩, ⟨28,126,211,153,212⟩,
      ⟨29,136,185,164,186⟩, ⟨30,125,215,154,216⟩, ⟨31,120,221,150,222⟩, ⟨32,117,219,148,220⟩,
      ⟨33,65,261,97,262⟩, ⟨34,70,247,103,248⟩, ⟨35,67,259,101,260⟩, ⟨36,83,251,118,252⟩,
      ⟨37,86,249,122,250⟩, ⟨38,109,235,146,236⟩, ⟨39,68,245,106,246⟩, ⟨40,110,237,149,238⟩,
      ⟨41,90,239,130,240⟩, ⟨42,128,203,169,204⟩, ⟨43,115,213,157,214⟩, ⟨44,64,233,107,234⟩,
      ⟨45,98,241,142,242⟩, ⟨46,84,243,129,244⟩, ⟨47,81,229,127,230⟩, ⟨48,96,227,143,228⟩,
      ⟨49,114,197,162,198⟩, ⟨50,75,231,124,232⟩, ⟨51,111,195,161,196⟩, ⟨52,104,209,155,210⟩,
      ⟨53,108,207,160,208⟩, ⟨54,63,193,116,194⟩, ⟨55,113,183,167,184⟩, ⟨56,89,191,144,192⟩,
      ⟨57,95,181,151,182⟩, ⟨58,66,179,123,180⟩, ⟨59,76,177,134,178⟩, ⟨60,72,175,131,176⟩,
      ⟨61,79,173,139,174⟩, ⟨62,74,171,135,172⟩],277,279⟩
  | 58 => ⟨[⟨9,80,298,87,300⟩, ⟨10,90,251,99,252⟩, ⟨11,83,243,93,244⟩, ⟨12,78,231,89,232⟩,
      ⟨13,147,287,159,288⟩, ⟨14,84,235,97,236⟩, ⟨15,163,293,177,294⟩, ⟨16,100,263,115,264⟩,
      ⟨17,70,207,86,208⟩, ⟨18,153,275,170,276⟩, ⟨19,127,295,145,296⟩, ⟨20,69,205,88,206⟩,
      ⟨21,141,291,161,292⟩, ⟨22,113,283,134,284⟩, ⟨23,154,267,176,268⟩, ⟨24,79,215,102,216⟩,
      ⟨25,124,271,148,272⟩, ⟨26,137,281,162,282⟩, ⟨27,116,277,142,278⟩, ⟨28,133,269,160,270⟩,
      ⟨29,68,203,96,204⟩, ⟨30,72,213,101,214⟩, ⟨31,143,289,173,290⟩, ⟨32,76,221,107,222⟩,
      ⟨33,146,285,178,286⟩, ⟨34,77,219,110,220⟩, ⟨35,104,261,138,262⟩, ⟨36,117,273,152,274⟩,
      ⟨37,130,279,166,280⟩, ⟨38,75,217,112,218⟩, ⟨39,81,211,119,212⟩, ⟨40,92,259,131,260⟩,
      ⟨41,140,245,180,246⟩, ⟨42,126,249,167,250⟩, ⟨43,123,257,165,258⟩, ⟨44,125,265,168,266⟩,
      ⟨45,128,253,172,254⟩, ⟨46,73,209,118,210⟩, ⟨47,135,239,181,240⟩, ⟨48,67,201,114,202⟩,
      ⟨49,109,255,157,256⟩, ⟨50,122,237,171,238⟩, ⟨51,129,247,179,248⟩, ⟨52,98,233,149,234⟩,
      ⟨53,106,223,158,224⟩, ⟨54,103,241,156,242⟩, ⟨55,85,225,139,226⟩, ⟨56,120,227,175,228⟩,
      ⟨57,108,229,164,230⟩, ⟨58,94,197,151,198⟩, ⟨59,74,199,132,200⟩, ⟨60,91,195,150,196⟩,
      ⟨61,95,193,155,194⟩, ⟨62,121,191,182,192⟩, ⟨63,82,189,144,190⟩, ⟨64,111,187,174,188⟩,
      ⟨65,105,185,169,186⟩, ⟨66,71,183,136,184⟩],297,299⟩
  | 62 => ⟨[⟨9,173,318,180,320⟩, ⟨10,179,315,188,316⟩, ⟨11,167,303,177,304⟩, ⟨12,105,269,116,270⟩,
      ⟨13,170,313,182,314⟩, ⟨14,181,299,194,300⟩, ⟨15,119,275,133,276⟩, ⟨16,78,223,93,224⟩,
      ⟨17,169,293,185,294⟩, ⟨18,174,311,191,312⟩, ⟨19,80,241,98,242⟩, ⟨20,87,247,106,248⟩,
      ⟨21,108,281,128,282⟩, ⟨22,90,253,111,254⟩, ⟨23,74,217,96,218⟩, ⟨24,148,301,171,302⟩,
      ⟨25,88,243,112,244⟩, ⟨26,140,295,165,296⟩, ⟨27,81,227,107,228⟩, ⟨28,141,297,168,298⟩,
      ⟨29,104,257,132,258⟩, ⟨30,123,289,152,290⟩, ⟨31,84,233,114,234⟩, ⟨32,147,285,178,286⟩,
      ⟨33,144,307,176,308⟩, ⟨34,159,305,192,306⟩, ⟨35,156,287,190,288⟩, ⟨36,127,309,162,310⟩,
      ⟨37,139,291,175,292⟩, ⟨38,146,277,183,278⟩, ⟨39,120,283,158,284⟩, ⟨40,122,273,161,274⟩,
      ⟨41,73,231,113,232⟩, ⟨42,102,255,143,256⟩, ⟨43,82,229,124,230⟩, ⟨44,92,251,135,252⟩,
      ⟨45,86,235,130,236⟩, ⟨46,72,215,117,216⟩, ⟨47,99,263,145,264⟩, ⟨48,79,239,126,240⟩,
      ⟨49,115,279,163,280⟩, ⟨50,137,265,186,266⟩, ⟨51,110,259,160,260⟩, ⟨52,103,267,154,268⟩,
      ⟨53,77,221,129,222⟩, ⟨54,131,271,184,272⟩, ⟨55,71,213,125,214⟩, ⟨56,83,225,138,226⟩,
      ⟨57,97,245,153,246⟩, ⟨58,136,261,193,262⟩, ⟨59,76,219,134,220⟩, ⟨60,91,249,150,250⟩,
      ⟨61,89,237,149,238⟩, ⟨62,94,211,155,212⟩, ⟨63,95,207,157,208⟩, ⟨64,109,209,172,210⟩,
      ⟨65,100,205,164,206⟩, ⟨66,101,201,166,202⟩, ⟨67,85,203,151,204⟩, ⟨68,75,199,142,200⟩,
      ⟨69,121,197,189,198⟩, ⟨70,118,195,187,196⟩],317,319⟩
  | 66 => ⟨[⟨9,130,338,137,340⟩, ⟨10,194,237,203,238⟩, ⟨11,192,225,202,226⟩, ⟨12,81,329,92,330⟩,
      ⟨13,171,265,183,266⟩, ⟨14,80,311,93,312⟩, ⟨15,75,333,89,334⟩, ⟨16,191,229,206,230⟩,
      ⟨17,106,327,122,328⟩, ⟨18,156,269,173,270⟩, ⟨19,172,263,190,264⟩, ⟨20,79,323,98,324⟩,
      ⟨21,77,319,97,320⟩, ⟨22,87,321,108,322⟩, ⟨23,83,315,105,316⟩, ⟨24,95,325,118,326⟩,
      ⟨25,96,331,120,332⟩, ⟨26,175,223,200,224⟩, ⟨27,131,303,157,304⟩, ⟨28,101,317,128,318⟩,
      ⟨29,86,313,114,314⟩, ⟨30,82,335,111,336⟩, ⟨31,94,305,124,306⟩, ⟨32,162,251,193,252⟩,
      ⟨33,102,309,134,310⟩, ⟨34,126,297,159,298⟩, ⟨35,136,295,170,296⟩, ⟨36,139,279,174,280⟩,
      ⟨37,161,257,197,258⟩, ⟨38,164,235,201,236⟩, ⟨39,144,285,182,286⟩, ⟨40,129,287,168,288⟩,
      ⟨41,127,283,167,284⟩, ⟨42,140,255,181,256⟩, ⟨43,154,241,196,242⟩, ⟨44,104,307,147,308⟩,
      ⟨45,155,233,199,234⟩, ⟨46,142,273,187,274⟩, ⟨47,119,277,165,278⟩, ⟨48,151,231,198,232⟩,
      ⟨49,115,293,163,294⟩, ⟨50,99,299,148,300⟩, ⟨51,135,271,185,272⟩, ⟨52,133,261,184,262⟩,
      ⟨53,100,289,152,290⟩, ⟨54,90,281,143,282⟩, ⟨55,112,291,166,292⟩, ⟨56,103,301,158,302⟩,
      ⟨57,113,275,169,276⟩, ⟨58,123,267,180,268⟩, ⟨59,91,253,149,254⟩, ⟨60,145,243,204,244⟩,
      ⟨61,117,259,177,260⟩, ⟨62,125,247,186,248⟩, ⟨63,76,249,138,250⟩, ⟨64,132,245,195,246⟩,
      ⟨65,141,227,205,228⟩, ⟨66,85,239,150,240⟩, ⟨67,110,221,176,222⟩, ⟨68,121,219,188,220⟩,
      ⟨69,78,215,146,216⟩, ⟨70,84,217,153,218⟩, ⟨71,109,213,179,214⟩, ⟨72,107,211,178,212⟩,
      ⟨73,88,209,160,210⟩, ⟨74,116,207,189,208⟩],337,339⟩
  | 70 => ⟨[⟨9,205,358,212,360⟩, ⟨10,193,259,202,260⟩, ⟨11,91,313,101,314⟩, ⟨12,83,291,94,292⟩,
      ⟨13,203,235,215,236⟩, ⟨14,82,325,95,326⟩, ⟨15,199,241,213,242⟩, ⟨16,152,305,167,306⟩,
      ⟨17,191,257,207,258⟩, ⟨18,116,333,133,334⟩, ⟨19,85,347,103,348⟩, ⟨20,88,329,107,330⟩,
      ⟨21,190,239,210,240⟩, ⟨22,102,351,123,352⟩, ⟨23,86,323,108,324⟩, ⟨24,181,275,204,276⟩,
      ⟨25,154,335,178,336⟩, ⟨26,184,249,209,250⟩, ⟨27,87,317,113,318⟩, ⟨28,92,315,119,316⟩,
      ⟨29,183,261,211,262⟩, ⟨30,147,311,176,312⟩, ⟨31,129,303,159,304⟩, ⟨32,146,301,177,302⟩,
      ⟨33,174,267,206,268⟩, ⟨34,81,331,114,332⟩, ⟨35,122,343,156,344⟩, ⟨36,105,353,140,354⟩,
      ⟨37,89,299,125,300⟩, ⟨38,138,345,175,346⟩, ⟨39,120,355,158,356⟩, ⟨40,97,319,136,320⟩,
      ⟨41,117,339,157,340⟩, ⟨42,121,337,162,338⟩, ⟨43,172,243,214,244⟩, ⟨44,130,307,173,308⟩,
      ⟨45,126,293,170,294⟩, ⟨46,96,321,141,322⟩, ⟨47,155,255,201,256⟩, ⟨48,149,279,196,280⟩,
      ⟨49,139,289,187,290⟩, ⟨50,93,309,142,310⟩, ⟨51,144,281,194,282⟩, ⟨52,131,287,182,288⟩,
      ⟨53,145,297,197,298⟩, ⟨54,165,247,218,248⟩, ⟨55,109,327,163,328⟩, ⟨56,106,349,161,350⟩,
      ⟨57,124,341,180,342⟩, ⟨58,111,295,168,296⟩, ⟨59,128,283,186,284⟩, ⟨60,84,273,143,274⟩,
      ⟨61,100,277,160,278⟩, ⟨62,110,285,171,286⟩, ⟨63,127,269,189,270⟩, ⟨64,132,263,195,264⟩,
      ⟨65,134,265,198,266⟩, ⟨66,135,271,200,272⟩, ⟨67,150,245,216,246⟩, ⟨68,118,251,185,252⟩,
      ⟨69,98,253,166,254⟩, ⟨70,148,237,217,238⟩, ⟨71,99,233,169,234⟩, ⟨72,137,229,208,230⟩,
      ⟨73,79,227,151,228⟩, ⟨74,80,231,153,232⟩, ⟨75,90,225,164,226⟩, ⟨76,104,223,179,224⟩,
      ⟨77,112,221,188,222⟩, ⟨78,115,219,192,220⟩],357,359⟩
  | _ => ⟨[],0,0⟩

/-- The starting size puts the remaining number of rows in the congruence
class required by the Langford pairing. -/
private def seed (r : ℕ) : ℕ :=
  let s := (19-r%4)%4
  if s=1 then 5 else s

private def canExtend (r : ℕ) : Prop :=
  seed r ≤ r ∧ 2*(8+5*seed r+2)-1 ≤ r-seed r

private instance (r : ℕ) : Decidable (canExtend r) := by
  unfold canExtend
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem initial_certificates : ∀ r : Fin 71,
    ¬canExtend r.val → r.val ≠ 1 → (plan r.val).check 8 r.val ∧ (plan r.val).EvenPair := by
  decide +kernel

private theorem initial_plans (r : ℕ) (early : ¬canExtend r) (ne : r ≠ 1) :
    EvenPentagonPlan 8 r := by
  have bound : r < 71 := by
    simp only [canExtend, seed] at early
    split_ifs at early <;> omega
  obtain ⟨checked, pair⟩ := initial_certificates ⟨r, bound⟩ early ne
  exact ⟨plan r, PentagonPlan.valid_of_check checked, pair⟩

/-- A Langford block covers the new differences above the initial partition. -/
theorem plans (r : ℕ) (ne : r ≠ 1) : EvenPentagonPlan 8 r := by
  by_cases long : canExtend r
  · let s := seed r
    have initial : ¬canExtend s := by
      have small : s ≤ 5 := by dsimp [s, seed]; split_ifs <;> omega
      intro impossible
      unfold canExtend at impossible
      omega
    have notOne : s ≠ 1 := by dsimp [s, seed]; split_ifs <;> omega
    have cong : (r-s)%4 = (2*(8+5*s+2)-1)%4 := by
      have le := long.1
      dsimp [s, seed] at le ⊢
      split_ifs at le ⊢ <;> omega
    have all := (initial_plans s initial notOne).extend
      (odd_langford_pentagons (d:=8+5*s+2) (m:=r-s) (by omega) long.2 cong)
    have sum : s + (r-s) = r := Nat.add_sub_of_le long.1
    simpa only [sum] using all
  · exact initial_plans r long ne

end TwoHams.WidthEight

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case4Proof :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4]
  intro n even hn inst w s h lo hi hh total _ excluded
  obtain rfl : w = 8 := by omega
  obtain ⟨P, valid, pair⟩ := WidthEight.plans s (fun e => excluded ⟨rfl, e⟩)
  exact P.realizes_even even hn valid pair hh total

end OMACombCase4


theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1.H3 :=
  OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.main OMACombCase1.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case1Proof OMACombCase2.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case2Proof OMACombCase3.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case3Proof OMACombCase4.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_case4Proof
