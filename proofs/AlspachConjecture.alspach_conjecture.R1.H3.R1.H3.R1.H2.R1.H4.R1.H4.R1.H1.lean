import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib
-- adapted from proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H2.R1.H4.R1.H4.R1.H1.lean by @xor2k

/-! Hamilton decompositions of the width-six complement.

On vertices of each parity the jumps 6 and 8 give two Hamilton cycles on half the vertices.
Deleting the same edge from the two copies of each cycle and joining their endpoints across
the parity classes gives two spanning cycles. The cuts can be chosen in disjoint intervals
of the cyclic order. For odd half-order the unused edges form a matching. For even half-order
they combine with the other next-to-diameter matching to make a third Hamilton cycle.

The consecutive-jump decomposition and graph assembly lemmas are from
AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H2.R1.H4.R1.H1.
The odd-order switching and layering argument is from
AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H1.R1.H1.R1.H4.
-/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace WidthSix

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

end WidthSix
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace WidthSix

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

end WidthSix
end

section
namespace WidthSix
variable {n : ℕ} [NeZero n]

abbrev rep (k d : ℕ) := Multiset.replicate k d

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

end WidthSix
end

/- SmallSpec -/
section
namespace WidthSix

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end WidthSix
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace WidthSix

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
end WidthSix
end

/- SheetLift -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- CyclicLayers -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- CoreSwitch -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- LayerTransport -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- TorusBase -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- LayerCoordinates -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- EvenCayleySeeds -/
section
namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- EvenSheet -/
section
namespace WidthSix.Cayley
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

end WidthSix.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace WidthSix.Cayley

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

end WidthSix.Cayley
end

/- EvenConsecutive -/
section
namespace WidthSix.Cayley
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

end WidthSix.Cayley
end

/- EvenTails -/
section
open SimpleGraph
namespace WidthSix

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

end WidthSix
end

/- CoreSwitch -/
section
namespace WidthSix.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

omit [Finite X] in
private theorem two_sites (x y z : X) (h : x ≠ y) :
    bit (decide (z=x ∨ z=y)) = bit (decide (z=x))+bit (decide (z=y)) := by
  by_cases a : z=x <;> by_cases b : z=y <;> simp_all [bit]

private theorem opposite (p : Bool) : bit (!p) + bit p=1 := by cases p <;> rfl

theorem switched (a b : Equiv.Perm X) (oa : OneOrbit a) (ob : OneOrbit b) (x : X)
    (na : x ≠ a x) (nb : x ≠ b x) (comm : a (b x)=b (a x))
    (awayA : ∃ y, y ≠ x ∧ y ≠ a x) (awayB : ∃ y, y ≠ x ∧ y ≠ b x) :
    ∃ C : Coloring a b, (∀ k, ∃ y, C.ca y=k) ∧ (∀ k, ∃ y, C.cb y=k) := by
  let H y := !(decide (y=x ∨ y=b x))
  let V y := decide (y=x ∨ y=a x)
  refine ⟨⟨H,V,?_,?_⟩,?_,?_⟩
  · intro y
    have pre (f : Equiv.Perm X) (z) : f.symm y=z ↔ y=f z := by
      rw [← f.injective.eq_iff (a:=f.symm y) (b:=z),Equiv.apply_symm_apply]
    have f := opposite (decide (y=x ∨ y=b x))
    have g := opposite (decide (a.symm y=x ∨ a.symm y=b x))
    change bit (!(decide (y=x ∨ y=b x))) + bit (!(decide (a.symm y=x ∨ a.symm y=b x))) +
      bit (decide (y=x ∨ y=a x)) + bit (decide (b.symm y=x ∨ b.symm y=a x))=2
    simp only [pre,comm] at g ⊢
    rw [two_sites x (b x) y nb] at f
    rw [two_sites (a x) (b (a x)) y (by simpa [← comm] using nb)] at g
    rw [two_sites x (a x) y na,two_sites (b x) (b (a x)) y (by simpa using na)]
    omega
  · intro k P h v
    cases k
    · apply switch_connected b a ob x P
      · intro y hx ha
        exact v y (by simp [V,hx,ha])
      · exact h x (by simp [H])
    · apply switch_connected a b oa x P
      · intro y hx hb
        exact h y (by simp [H,hx,hb])
      · exact v x (by simp [V])
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,h,n⟩ := awayB
      exact ⟨y,by simp [H,h,n]⟩
  · intro k
    cases k
    · obtain ⟨y,h,n⟩ := awayA
      exact ⟨y,by simp [V,h,n]⟩
    · exact ⟨x,by simp [V]⟩

omit [DecidableEq X] in
theorem layered_coloring {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (C : Coloring a b) (ha : ∀ k, ∃ x, C.ca x=k) (hb : ∀ k, ∃ x, C.cb x=k)
    {r s : ℕ} (ro : Odd r) (so : Odd s) :
    ∃ _ : Coloring (layer s (by obtain ⟨i,hi⟩ := so; omega) (along r b))
      (along s (layer r (by obtain ⟨i,hi⟩ := ro; omega) a)), True := by
  obtain ⟨i,hi⟩ := ro
  obtain ⟨j,hj⟩ := so
  have hr : 0<r := by omega
  have hs : 0<s := by omega
  obtain ⟨T,keep⟩ := (C.single ha).more (by decide) ob (s:=r) (by omega)
  let D := T.coloring hr
  have bd (k) : ∃ p, D.swap.ca p=k := by
    obtain ⟨x,h⟩ := hb k
    exact ⟨(⟨0,hr⟩,x),(keep 0 (by decide) x).trans h⟩
  obtain ⟨U,_⟩ := (D.swap.single bd).more (by decide) (layer_oneOrbit hr oa) (s:=s) (by omega)
  exact ⟨U.coloring hs,trivial⟩

end WidthSix.Cayley
end


namespace WidthSix
open SimpleGraph AlspachConjecture
open scoped Classical

private theorem odd_base {n : ℕ} [NeZero n] (odd : Odd n) (hn : 9 ≤ n) :
    Realizes (Circulant n {3,4}) (rep 2 n) := by
  let s := Nat.gcd 3 n
  let k := n / s
  let a := 3 / s
  have sp : 0 < s := Nat.gcd_pos_of_pos_left _ (by decide)
  have ss : s ∣ 3 := Nat.gcd_dvd_left _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have sk : s*k = n := by dsimp [k]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel sn
  have sa : s*a = 3 := by dsimp [a]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel ss
  have sl : s ≤ 3 := Nat.le_of_dvd (by decide) ss
  have hk : 3 ≤ k := by
    have := Nat.mul_le_mul_right k sl
    omega
  have so := odd.of_dvd_nat sn
  have ko := odd.of_dvd_nat (show k ∣ n from ⟨s,by rw [← sk,Nat.mul_comm]⟩)
  let : NeZero k := ⟨by omega⟩
  have ua : a.Coprime k := Nat.coprime_div_gcd_div_gcd sp
  have ub : Nat.Coprime 4 k := by
    have co : Nat.Coprime 2 k :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => (Nat.not_even_iff_odd.mpr ko) (even_iff_two_dvd.mpr h))
    exact co.pow_left 2
  have nonzero (d : ℕ) (u : d.Coprime k) : (0 : Fin k) ≠ Cayley.move d 0 := by
    simp only [Cayley.move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin k)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl k)
    rw [u.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away (y : Fin k) : ∃ z, z ≠ 0 ∧ z ≠ y := by
    let S : Finset (Fin k) := {0,y}
    have h : S.card < (Finset.univ : Finset (Fin k)).card := by
      have := Finset.card_insert_le (0 : Fin k) {y}
      simpa [S] using (show (insert (0 : Fin k) {y} : Finset (Fin k)).card < k by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨C,ha,hb⟩ := Cayley.switched (Cayley.move a) (Cayley.move 4)
    (Cayley.move_oneOrbit ua) (Cayley.move_oneOrbit ub) 0 (nonzero a ua) (nonzero 4 ub)
    (by simp [Cayley.move,add_comm]) (away _) (away _)
  obtain ⟨D,_⟩ := Cayley.layered_coloring (Cayley.move_oneOrbit ua) (Cayley.move_oneOrbit ub)
    C ha hb (r:=1) (s:=s) (by decide) so
  obtain ⟨f,v,u⟩ := Cayley.coordinate_equiv (r:=1) (b:=4) (d:=3) (by decide) sp
    (by simpa using sk) sa (by decide)
  have inv {g : Equiv.Perm (Fin s × Fin 1 × Fin k)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact Cayley.extraction (d:=3) (by decide) (by omega) (D.pull f.symm (inv v) (inv u))

/-- The properties of a spanning cycle used when joining two copies along a deleted edge. -/
private structure SpanningCycle {V : Type*} (A : SimpleGraph V) : Prop where
  degree : ∀ x, (A.neighborSet x).ncard = 2
  cut : ∀ p q, A.Adj p q → (A.deleteEdges {s(p,q)}).Preconnected

private theorem cycle_spanning {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : Cycle G) (h : c.length = Fintype.card V) :
    SpanningCycle c.walk.toSubgraph.spanningCoe := by
  let A := c.walk.toSubgraph.spanningCoe
  have hc : c.walk.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨c.isCycle,h⟩
  have hv (x : V) : x ∈ c.walk.toSubgraph.verts :=
    c.walk.mem_verts_toSubgraph.mpr (hc.mem_support x)
  let f : c.walk.toSubgraph.coe →g A := ⟨Subtype.val, fun h => h⟩
  have conn : A.Connected := Connected.mk
    (fun x y => (c.walk.toSubgraph_connected ⟨x,hv x⟩ ⟨y,hv y⟩).map f) (nonempty := ⟨c.base⟩)
  refine ⟨fun x => c.isCycle.ncard_neighborSet_toSubgraph_eq_two (hc.mem_support x), ?_⟩
  intro p q hpq
  have incl : ∀ e ∈ c.walk.edges, e ∈ A.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y => exact Walk.adj_toSubgraph_iff_mem_edges.mpr
  let walk := c.walk.transfer A incl
  have iscyc : walk.IsCycle := c.isCycle.transfer incl
  have hed : s(p,q) ∈ walk.edges := by
    simpa [walk] using Walk.adj_toSubgraph_iff_mem_edges.mp hpq
  exact (conn.connected_delete_edge_of_not_isBridge
    (fun he => he.notMem_edges_of_isCycle iscyc hed)).preconnected

private theorem base_colors {m : ℕ} [NeZero m] (hm : 9 ≤ m) :
    ∃ A B : SimpleGraph (Fin m), SpanningCycle A ∧ SpanningCycle B ∧
      ∀ x y, ((Circulant m {3,4}).Adj x y ↔ A.Adj x y ∨ B.Adj x y) ∧
        ¬ (A.Adj x y ∧ B.Adj x y) := by
  have real : Realizes (Circulant m {3,4}) (rep 2 m) := by
    by_cases h : Even m
    · exact Cayley.consecutive_hamilton_even h 3 (by decide) (by omega)
    · exact odd_base (Nat.not_even_iff_odd.mp h) hm
  obtain ⟨C,dec,ls⟩ := real
  have card : C.card=2 := by simpa [lengths,rep] using congrArg Multiset.card ls
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp card
  have each (z : Cycle (Circulant m {3,4})) (hz : z ∈ ({c,d} : Multiset _)) :
      z.length = Fintype.card (Fin m) := by
    have zmem : z.length ∈ lengths ({c,d} : Multiset _) :=
      Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    rw [ls] at zmem
    simpa [rep] using zmem
  refine ⟨_,_,cycle_spanning c (each c (by simp)),cycle_spanning d (each d (by simp)),?_⟩
  intro x y
  change ((_ : Prop) ↔ (c.walk.toSubgraph.Adj x y ∨ d.walk.toSubgraph.Adj x y)) ∧
    ¬ (c.walk.toSubgraph.Adj x y ∧ d.walk.toSubgraph.Adj x y)
  simp only [Walk.adj_toSubgraph_iff_mem_edges]
  have hc : s(x,y) ∈ c.walk.edges → (Circulant m {3,4}).Adj x y :=
    fun h => c.walk.edges_subset_edgeSet h
  have hd : s(x,y) ∈ d.walk.edges → (Circulant m {3,4}).Adj x y :=
    fun h => d.walk.edges_subset_edgeSet h
  have unique' (h : (Circulant m {3,4}).Adj x y) :
      (s(x,y) ∈ c.walk.edges ∨ s(x,y) ∈ d.walk.edges) ∧
      ¬ (s(x,y) ∈ c.walk.edges ∧ s(x,y) ∈ d.walk.edges) := by
    have e := dec s(x,y) (mem_edgeFinset.mpr h)
    change ((Multiset.cons c {d}).filter fun z => s(x,y) ∈ z.walk.edges).card = 1 at e
    rw [Multiset.filter_cons, Multiset.filter_singleton] at e
    by_cases ec : s(x,y) ∈ c.walk.edges <;> by_cases ed : s(x,y) ∈ d.walk.edges <;>
      simp_all
  tauto

end WidthSix

namespace WidthSix
open SimpleGraph
open scoped Classical

variable {V : Type*}

private def sheets (A : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := x.2 = y.2 ∧ A.Adj x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => A.loopless.irrefl _ h.2⟩

private def vertical (P : V → Prop) : SimpleGraph (V × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ x.1 = y.1 ∧ P x.1
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.1.symm,h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def endpoints (p q i : V) : Prop := i=p ∨ i=q

private def splice (A : SimpleGraph V) (p q : V) :=
  sheets (A.deleteEdges {s(p,q)}) ⊔ vertical (endpoints p q)

private theorem splice_ham [Fintype V] [DecidableEq V] [Nonempty V] {A : SimpleGraph V}
    (ha : SpanningCycle A) {p q : V} (hpq : A.Adj p q) :
    Realizes (splice A p q) {Fintype.card (V × Bool)} := by
  classical
  let G := splice A p q
  apply connected_two_regular G
  · intro ⟨i,b⟩ ⟨j,c⟩
    let row (d : Bool) : A.deleteEdges {s(p,q)} →g G :=
      ⟨fun x => (x,d), fun h => Or.inl ⟨rfl,h⟩⟩
    have in_row (x y : V) (d : Bool) : G.Reachable (x,d) (y,d) :=
      (ha.cut p q hpq x y).map (row d)
    by_cases h : b=c
    · subst c
      exact in_row i j b
    · have cross : G.Adj (p,b) (p,c) := Or.inr ⟨h,rfl,Or.inl rfl⟩
      exact (in_row i p b).trans (cross.reachable.trans (in_row p j c))
  · intro ⟨i,b⟩
    let replacement (j : V) : V × Bool :=
      if s(i,j)=s(p,q) then (i,!b) else (j,b)
    have inj : Function.Injective replacement := by
      intro x y he
      simp only [replacement] at he
      split_ifs at he with hx hy hy <;> grind [Sym2.eq_iff, hpq.ne, Bool.not_eq_self]
    have neighbors (y : V × Bool) :
        G.Adj (i,b) y ↔ ∃ j, A.Adj i j ∧ replacement j = y := by
      rcases y with ⟨j,c⟩
      change ((b=c ∧ (A.deleteEdges {s(p,q)}).Adj i j) ∨
        (b≠c ∧ i=j ∧ endpoints p q i)) ↔ _
      simp only [deleteEdges_adj, Set.mem_singleton_iff, endpoints]
      constructor
      · rintro (⟨rfl,hj,e⟩ | ⟨h,rfl,e⟩)
        · exact ⟨j,hj,by simp only [replacement,if_neg e]⟩
        · have hb : (!b) = c := by cases b <;> cases c <;> simp_all
          rcases e with rfl | rfl
          · exact ⟨q,hpq,by simp only [replacement,if_pos rfl,hb]⟩
          · exact ⟨p,hpq.symm,by simp only [replacement,if_pos (Sym2.eq_swap),hb]⟩
      · rintro ⟨x,hx,e⟩
        simp only [replacement] at e
        split at e
        · rename_i h
          have h' := Sym2.eq_iff.mp h
          cases e
          exact Or.inr ⟨by cases b <;> decide,rfl,h'.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)⟩
        · rename_i h
          cases e
          exact Or.inl ⟨rfl,hx,h⟩
    obtain ⟨u,v,ne,hs⟩ := Set.ncard_eq_two.mp (ha.degree i)
    refine Set.ncard_eq_two.mpr ⟨replacement u,replacement v,inj.ne ne,?_⟩
    ext y
    rw [mem_neighborSet,neighbors]
    have hi (j : V) : A.Adj i j ↔ j=u ∨ j=v := by
      rw [← mem_neighborSet,hs]
      simp
    simp [hi, eq_comm]

end WidthSix

namespace WidthSix
open SimpleGraph
open scoped Classical

variable {V : Type*}

private def mateGraph (f : V → V) (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) :
    SimpleGraph V where
  Adj x y := f x = y
  symm := ⟨fun x _ h => h ▸ inv x⟩
  loopless := ⟨free⟩

private def matchingSubgraph (f : V → V) (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) :
    (completeGraph V).Subgraph where
  verts := Set.univ
  Adj := (mateGraph f inv free).Adj
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := (mateGraph f inv free).symm

private theorem matchingSubgraph_perfect (f : V → V)
    (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) :
    (matchingSubgraph f inv free).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨f x,rfl,fun y h => (show f x = y from h).symm⟩

private def patch [DecidableEq V] (p q r s : V) (x : V × Bool) : V × Bool :=
  if x.1 = p then (q,x.2) else if x.1=q then (p,x.2) else
  if x.1=r then (s,x.2) else if x.1=s then (r,x.2) else (x.1,!x.2)

private theorem patch_inv [DecidableEq V] {p q r s : V} (ne : [p,q,r,s].Nodup) :
    Function.Involutive (patch p q r s) := by
  rintro ⟨i,b⟩
  simp only [patch]
  split_ifs <;> simp_all [List.nodup_cons]

private theorem patch_free [DecidableEq V] {p q r s : V} (ne : [p,q,r,s].Nodup) (x : V × Bool) :
    patch p q r s x ≠ x := by
  rcases x with ⟨i,b⟩
  unfold patch
  split_ifs <;> simp_all [List.nodup_cons] <;> grind

private theorem patch_iff [DecidableEq V] {p q r s : V} (ne : [p,q,r,s].Nodup)
    (x y : V × Bool) :
    patch p q r s x = y ↔
      (x.2 = y.2 ∧ (s(x.1,y.1) = s(p,q) ∨ s(x.1,y.1) = s(r,s))) ∨
      (x.2 ≠ y.2 ∧ x.1 = y.1 ∧ ¬ endpoints p q x.1 ∧ ¬ endpoints r s x.1) := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  simp only [Sym2.eq_iff]
  cases b <;> cases c <;> simp only [patch, endpoints] <;>
    split_ifs <;> simp_all [List.nodup_cons] <;> grind

variable {m : ℕ}

private def next (i : Fin m) : Fin m :=
  ⟨if i.val+1 < m then i.val+1 else 0, by have := i.isLt; split <;> omega⟩

private def prev (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m-1 else i.val-1, by have := i.isLt; split <;> omega⟩

private theorem next_prev (i : Fin m) : next (prev i) = i := by
  have := i.isLt
  apply Fin.ext
  simp only [next,prev]
  split_ifs <;> simp_all <;> omega

private theorem prev_next (i : Fin m) : prev (next i) = i := by
  have := i.isLt
  apply Fin.ext
  simp only [next,prev]
  split_ifs <;> simp_all <;> omega

private theorem next_ne (hm : 2 ≤ m) (i : Fin m) : next i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  have := i.isLt
  simp only [next] at e
  split_ifs at e <;> omega

private def diagonal (x : Fin m × Bool) : Fin m × Bool :=
  if x.2 then (prev x.1,false) else (next x.1,true)

private theorem diagonal_inv : Function.Involutive (@diagonal m) := by
  rintro ⟨i,b⟩
  cases b <;> simp [diagonal, next_prev, prev_next]

private theorem diagonal_free (x : Fin m × Bool) : diagonal x ≠ x := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [diagonal]

private def zigzag {p q r s : Fin m} (ne : [p,q,r,s].Nodup) : SimpleGraph (Fin m × Bool) :=
  mateGraph diagonal diagonal_inv diagonal_free ⊔ mateGraph (patch p q r s) (patch_inv ne) (patch_free ne)

private theorem zigzag_adj {p q r s : Fin m} (ne : [p,q,r,s].Nodup) (x y : Fin m × Bool) :
    (zigzag ne).Adj x y ↔ diagonal x = y ∨ patch p q r s x = y := Iff.rfl

private theorem zigzag_connected {m : ℕ} [NeZero m] (hm : 9 ≤ m) {r s : Fin m}
    (hr : 3 < r.val) (hrs : r.val < s.val) (ne : [(0 : Fin m),3,r,s].Nodup) :
    (zigzag ne).Preconnected := by
  let G := zigzag ne
  have qval : (3 : Fin m).val = 3 := Nat.mod_eq_of_lt (show 3 < m by omega)
  suffices span : ∀ (P : Fin m × Bool → Prop),
      (∀ x y, G.Adj x y → (P x ↔ P y)) → ∀ x y, P x ↔ P y by
    intro x y
    apply (span (G.Reachable x) ?_ x y).mp Reachable.rfl
    intro a b hab
    exact ⟨fun h => h.trans hab.reachable,fun h => h.trans hab.symm.reachable⟩
  intro P step
  let Q (i : Fin m) := P (i,true)
  have diag (i : Fin m) : P (i,false) ↔ Q (next i) :=
    step _ _ (Or.inl rfl)
  have patch_edge (x y : Fin m × Bool) :
      ((x.2 = y.2 ∧ (s(x.1,y.1) = s((0 : Fin m),3) ∨ s(x.1,y.1) = s(r,s))) ∨
      (x.2 ≠ y.2 ∧ x.1 = y.1 ∧ ¬ endpoints 0 3 x.1 ∧ ¬ endpoints r s x.1)) →
      (P x ↔ P y) := fun h => step _ _ (Or.inr ((patch_iff ne x y).mpr h))
  have vertical_step (i : Fin m)
      (h0 : i ≠ 0) (h3 : i ≠ 3) (hir : i ≠ r) (his : i ≠ s) : Q i ↔ Q (next i) :=
    (patch_edge (i,true) (i,false) (Or.inr ⟨by change true ≠ false; decide,rfl,by simp [endpoints,h0,h3],
      by simp [endpoints,hir,his]⟩)).trans (diag i)
  have segment (i j : Fin m) (hij : i.val ≤ j.val)
      (avoid : ∀ a : Fin m, i.val ≤ a.val → a.val < j.val → a ≠ 0 ∧ a ≠ 3 ∧ a ≠ r ∧ a ≠ s) :
      Q i ↔ Q j := by
    have chain (k : ℕ) (h : i.val + k ≤ j.val) :
        Q i ↔ Q ⟨i.val+k,lt_of_le_of_lt h j.isLt⟩ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        let a : Fin m := ⟨i.val+k,by have := j.isLt; omega⟩
        have h₁ : a.val + 1 < m := by have := j.isLt; dsimp [a]; omega
        have eq : next a = ⟨i.val+(k+1),lt_of_le_of_lt h j.isLt⟩ := by
          apply Fin.ext
          simp [next, h₁, a]
          omega
        obtain ⟨h0,h3,hr',hs'⟩ := avoid a (by dsimp [a]; omega) (by dsimp [a]; omega)
        exact (ih (by omega)).trans (eq ▸ vertical_step a h0 h3 hr' hs')
    simpa [show i.val + (j.val-i.val) = j.val by omega] using chain (j.val-i.val) (by omega)
  have low : Q (0 : Fin m) ↔ Q 3 :=
    patch_edge (0,true) (3,true) (Or.inl ⟨rfl,Or.inl rfl⟩)
  have low' : Q (next (0 : Fin m)) ↔ Q (next 3) :=
    (diag 0).symm.trans ((patch_edge (0,false) (3,false) (Or.inl ⟨rfl,Or.inl rfl⟩)).trans (diag 3))
  have high : Q r ↔ Q s :=
    patch_edge (r,true) (s,true) (Or.inl ⟨rfl,Or.inr rfl⟩)
  have high' : Q (next r) ↔ Q (next s) :=
    (diag r).symm.trans ((patch_edge (r,false) (s,false) (Or.inl ⟨rfl,Or.inr rfl⟩)).trans (diag s))
  have n0 : (next (0 : Fin m)).val = 1 := by simp [next, show 1 < m by omega]
  have n3 : (next (3 : Fin m)).val = 4 := by
    change (if (3 : Fin m).val + 1 < m then (3 : Fin m).val + 1 else 0) = 4
    rw [qval, if_pos (by omega)]
  have nr : (next r).val = r.val+1 := by simp [next,show r.val + 1 < m by have := s.isLt; omega]
  have interval (i j : Fin m) (hij : i.val ≤ j.val)
      (avoid : ∀ a : Fin m, i.val ≤ a.val → a.val < j.val →
        a.val ≠ 0 ∧ a.val ≠ 3 ∧ a.val ≠ r.val ∧ a.val ≠ s.val) : Q i ↔ Q j := by
    apply segment i j hij
    intro a ha hj
    obtain ⟨hz,hq,hr',hs'⟩ := avoid a ha hj
    exact ⟨fun e => hz (by rw [e,Fin.val_zero]),
      fun e => hq ((congrArg Fin.val e).trans qval),
      fun e => hr' (congrArg Fin.val e),fun e => hs' (congrArg Fin.val e)⟩
  have one_to_zero : Q (next (0 : Fin m)) ↔ Q 0 :=
    (interval _ 3 (by omega) (by intro a ha hj; omega)).trans low.symm
  have four_to_zero : Q (next (3 : Fin m)) ↔ Q 0 :=
    low'.symm.trans one_to_zero
  have r_to_zero : Q r ↔ Q 0 :=
    (interval (next 3) r (by omega) (by intro a ha hj; omega)).symm.trans four_to_zero
  have s_to_zero : Q s ↔ Q 0 := high.symm.trans r_to_zero
  have nr_to_zero : Q (next r) ↔ Q 0 :=
    (interval (next r) s (by omega) (by intro a ha hj; omega)).trans s_to_zero
  have allQ (i : Fin m) : Q i ↔ Q 0 := by
    by_cases h0 : i=0
    · subst i; rfl
    have hi0 : 0 < i.val := by
      by_contra! h
      apply h0
      apply Fin.ext
      rw [Fin.val_zero]
      omega
    by_cases h3 : i.val ≤ 3
    · exact (interval i 3 (by omega) (by intro a ha hj; omega)).trans low.symm
    by_cases hi : i.val ≤ r.val
    · exact (interval i r hi (by intro a ha hj; omega)).trans r_to_zero
    by_cases hj : i.val ≤ s.val
    · exact (interval i s hj (by intro a ha hj'; omega)).trans s_to_zero
    have ns : (next s).val = s.val+1 := by simp [next,show s.val + 1 < m by have := i.isLt; omega]
    exact (interval (next s) i (by omega) (by intro a ha hj'; omega)).symm.trans
      (high'.symm.trans nr_to_zero)
  have all (x : Fin m × Bool) : P x ↔ Q 0 := by
    rcases x with ⟨i,b⟩
    cases b
    · exact (diag i).trans (allQ _)
    · exact allQ i
  exact fun x y => (all x).trans (all y).symm

private theorem zigzag_ham {m : ℕ} [NeZero m] (hm : 9 ≤ m) {r s : Fin m}
    (hr : 3 < r.val) (hrs : r.val < s.val) (ne : [(0 : Fin m),3,r,s].Nodup) :
    Realizes (zigzag ne) {2*m} := by
  have main := connected_two_regular (zigzag ne) (zigzag_connected hm hr hrs ne)
    (degree := by
      intro x
      refine Set.ncard_eq_two.mpr ⟨diagonal x,patch 0 3 r s x,?_,?_⟩
      · intro e
        have h := (patch_iff ne x (diagonal x)).mp e.symm
        rcases x with ⟨i,b⟩
        have n : prev i ≠ i := by
          intro h
          exact next_ne (by omega) i ((congrArg next h).symm.trans (next_prev i))
        cases b <;>
          simp [diagonal,(next_ne (by omega : 2 ≤ m) i).symm,n.symm] at h
      · ext y
        simp only [mem_neighborSet, zigzag_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto)
  simpa [Nat.mul_comm] using main

end WidthSix

namespace WidthSix
open SimpleGraph
open scoped Classical

private theorem edge_above_three {m : ℕ} (hm : 9 ≤ m) {B : SimpleGraph (Fin m)}
    (hB : SpanningCycle B) : ∃ r s : Fin m, 3 < r.val ∧ r.val < s.val ∧ B.Adj r s := by
  classical
  by_contra! h
  let L : Finset (Fin m) := Finset.univ.filter (fun i => i.val < 4)
  let U : Finset (Fin m) := Lᶜ
  have lu (i : Fin m) : i ∈ L ↔ i.val < 4 := by simp [L]
  have uu (i : Fin m) : i ∈ U ↔ 3 < i.val := by simp [U, L]; omega
  have lc : L.card=4 := by
    dsimp [L]
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have uc : U.card=m-4 := by simp [U, Finset.card_compl, lc]
  have deg (i) : (B.neighborFinset i).card=2 := by
    rw [← Set.ncard_coe_finset, coe_neighborFinset]
    exact hB.degree i
  have both (i j : Fin m) (hi : 3 < i.val) (hj : 3 < j.val) : ¬ B.Adj i j := by
    intro e
    rcases lt_trichotomy i.val j.val with hl | he | hl
    · exact h i j hi hl e
    · exact e.ne (Fin.ext he)
    · exact h j i hj hl e.symm
  have above (x : Fin m) (hx : x ∈ U) : 2 ≤ (L.bipartiteAbove B.Adj x).card := by
    rw [← deg x]
    apply Finset.card_le_card
    intro y hy
    have e : B.Adj x y := by simpa using hy
    rw [Finset.mem_bipartiteAbove]
    exact ⟨(lu y).mpr (by by_contra! n; exact both x y ((uu x).mp hx) (by omega) e),e⟩
  have below (y : Fin m) (_ : y ∈ L) : (U.bipartiteBelow B.Adj y).card ≤ 2 := by
    rw [← deg y]
    apply Finset.card_le_card
    intro x hx
    rw [mem_neighborFinset]
    rw [Finset.mem_bipartiteBelow] at hx
    exact hx.2.symm
  have cnt := Finset.card_nsmul_le_card_nsmul (R:=ℕ) B.Adj above below
  have cnt' : (m-4)*2 ≤ 4*2 := by simpa [nsmul_eq_mul, lc, uc] using cnt
  omega

private theorem base_switches {m : ℕ} [NeZero m] (hm : 9 ≤ m) :
    ∃ (A B : SimpleGraph (Fin m)) (r s : Fin m),
      SpanningCycle A ∧ SpanningCycle B ∧ A.Adj 0 3 ∧ B.Adj r s ∧
      3 < r.val ∧ r.val < s.val ∧
      ∀ i j, ((Circulant m {3,4}).Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧
        ¬ (A.Adj i j ∧ B.Adj i j) := by
  obtain ⟨A,B,hA,hB,part⟩ := base_colors hm
  have link : (Circulant m {3,4}).Adj (0 : Fin m) 3 := by
    have hv : (3 : ℕ) % m = 3 := Nat.mod_eq_of_lt (by omega)
    change ((0 : Fin m) ≠ 3 ∧ (((0 : Fin m)-3).val ∈ ({3,4} : Finset ℕ) ∨
      ((3 : Fin m)-0).val ∈ ({3,4} : Finset ℕ)))
    refine ⟨fun h => ?_, Or.inr (by simp [hv])⟩
    have e := congrArg Fin.val h
    simp [hv] at e
  rcases (part 0 3).1.mp link with e | e
  · obtain ⟨r,s,hr,hrs,h⟩ := edge_above_three hm hB
    exact ⟨A,B,r,s,hA,hB,e,h,hr,hrs,part⟩
  · obtain ⟨r,s,hr,hrs,h⟩ := edge_above_three hm hA
    exact ⟨B,A,r,s,hB,hA,e,h,hr,hrs,fun i j => by have := part i j; tauto⟩

private def circularDistance {n : ℕ} (d : ℕ) (x y : Fin n) : Prop :=
  x.val+d=y.val ∨ y.val+d=x.val ∨ x.val+(n-d)=y.val ∨ y.val+(n-d)=x.val

private theorem jump_eq_distance {n d : ℕ} [NeZero n] (hd : 0 < d) (hb : 2*d ≤ n) (x y : Fin n) :
    jump x y = d ↔ circularDistance d x y := by
  unfold jump circularDistance
  have := x.isLt
  have := y.isLt
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have : x.val < y.val := h
    simp only [min_def]
    split <;> omega
  · simp
    omega
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have : y.val < x.val := h
    simp only [min_def]
    split <;> omega

private theorem single_distance {n d : ℕ} [NeZero n] (hd : 0 < d) (hb : 2*d ≤ n) (x y : Fin n) :
    (Circulant n {d}).Adj x y ↔ circularDistance d x y := by
  rw [adj_iff_jump (S := {d}) (by simp; omega), Finset.mem_singleton, jump_eq_distance hd hb]

private theorem pair_distance {n d e : ℕ} [NeZero n] (hd : 0 < d) (he : 0 < e)
    (hdn : 2*d ≤ n) (hen : 2*e ≤ n) (x y : Fin n) :
    (Circulant n {d,e}).Adj x y ↔ circularDistance d x y ∨ circularDistance e x y := by
  have sub : ({d,e} : Finset ℕ) ⊆ Finset.Icc 1 (n/2) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply Finset.mem_Icc.mpr
    omega
  rw [adj_iff_jump sub, Finset.mem_insert, Finset.mem_singleton,
    jump_eq_distance hd hdn, jump_eq_distance he hen]

private def wrap {m : ℕ} (t : ℕ) (h : t < 4*m) : Fin (2*m) :=
  ⟨if t < 2*m then t else t-2*m, by split <;> omega⟩

private def encode {m a : ℕ} (ha : a ≤ m) (x : Fin m × Bool) : Fin (2*m) :=
  wrap (2*x.1.val + if x.2 then a else 0) (by
    have := x.1.isLt
    split <;> omega)

private theorem encode_false {m a : ℕ} (ha : a ≤ m) (i : Fin m) :
    (encode ha (i,false)).val = 2*i.val := by
  have hi := i.isLt
  change (if 2*i.val+0 < 2*m then 2*i.val+0 else 2*i.val+0-2*m) = 2*i.val
  simp [show 2*i.val < 2*m by omega]

private theorem encode_true {m a : ℕ} (ha : a ≤ m) (i : Fin m) :
    (encode ha (i,true)).val = if 2*i.val+a < 2*m then 2*i.val+a else 2*i.val+a-2*m := rfl

private theorem encode_injective {m a : ℕ} (ha : a ≤ m) (ho : a%2=1) :
    Function.Injective (encode ha) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have h := Fin.ext_iff.mp e
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;>
    simp only [encode_false, encode_true] at h <;>
    simp [Fin.ext_iff] <;> (try split_ifs at h) <;> omega

private noncomputable def coordinates {m a : ℕ} (ha : a ≤ m) (ho : a%2=1) :
    Fin m × Bool ≃ Fin (2*m) :=
  Equiv.ofBijective (encode ha) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨encode_injective ha ho,by simp [Nat.mul_comm]⟩)

private theorem encode_step {m a d : ℕ} (ha : a ≤ m) (ho : a%2=1) (hd : 2*d ≤ m)
    (x y : Fin m × Bool) :
    circularDistance (2*d) (encode ha x) (encode ha y) ↔
      x.2=y.2 ∧ circularDistance d x.1 y.1 := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;>
    simp [circularDistance, encode_false, encode_true] <;>
    (try split_ifs) <;> omega

private theorem encode_sheets {m a : ℕ} [NeZero m] [NeZero (2*m)] (hm : 9 ≤ m)
    (ha : a ≤ m) (ho : a%2=1) (x y : Fin m × Bool) :
    (Circulant (2*m) {6,8}).Adj (encode ha x) (encode ha y) ↔
      (sheets (Circulant m {3,4})).Adj x y := by
  change _ ↔ x.2 = y.2 ∧ (Circulant m {3,4}).Adj x.1 y.1
  rw [pair_distance (by decide) (by decide) (by omega) (by omega),
    pair_distance (by decide) (by decide) (by omega) (by omega)]
  rw [show (6 : ℕ) = 2*3 by decide, show (8 : ℕ) = 2*4 by decide,
    encode_step ha ho (by omega), encode_step ha ho (by omega)]
  tauto

private theorem encode_odd {m : ℕ} [NeZero (2*m)] (hm : 9 ≤ m) (ho : m%2=1)
    (x y : Fin m × Bool) :
    (Circulant (2*m) {m}).Adj (encode (le_refl m) x) (encode (le_refl m) y) ↔
      x.2≠y.2 ∧ x.1=y.1 := by
  rw [single_distance (by omega) (by omega)]
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;>
    simp [circularDistance, encode_false, encode_true, Fin.ext_iff] <;>
    (try split_ifs) <;> omega

private theorem encode_even {m : ℕ} [NeZero (2*m)] (hm : 9 ≤ m) (he : m%2=0)
    (x y : Fin m × Bool) :
    (Circulant (2*m) {m-1}).Adj (encode (show m - 1 ≤ m by omega) x) (encode (show m - 1 ≤ m by omega) y) ↔
      (x.2≠y.2 ∧ x.1=y.1) ∨ diagonal x=y := by
  rw [single_distance (by omega) (by omega)]
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;>
    simp [circularDistance, encode_false, encode_true, diagonal, prev, next, Fin.ext_iff] <;>
    (try split_ifs) <;> omega

end WidthSix

namespace WidthSix
open SimpleGraph
open scoped Classical

variable {V : Type*}

private theorem join_sup [Fintype V] [DecidableEq V] {A B : SimpleGraph V} {a b : Multiset ℕ}
    (disj : ∀ x y, ¬ (A.Adj x y ∧ B.Adj x y)) (ha : Realizes A a) (hb : Realizes B b) :
    Realizes (A ⊔ B) (a+b) := by
  apply join le_sup_left le_sup_right ?_ ha hb
  intro e
  induction e using Sym2.ind with
  | h x y =>
    change (A.Adj x y ∨ B.Adj x y) → (B.Adj x y ↔ ¬ A.Adj x y)
    have := disj x y
    tauto

private theorem cut_edge_adj {A : SimpleGraph V} {p q i j : V} (h : A.Adj p q)
    (e : s(i,j) = s(p,q)) : A.Adj i j := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact h.symm

set_option maxHeartbeats 1500000 in
private theorem switch_partition [DecidableEq V] {D A B : SimpleGraph V} {p q r s : V}
    (ha : A.Adj p q) (hb : B.Adj r s) (ne : [p,q,r,s].Nodup)
    (part : ∀ i j, (D.Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧ ¬(A.Adj i j ∧ B.Adj i j))
    (x y : V × Bool) :
    let a := (splice A p q).Adj x y
    let b := (splice B r s).Adj x y
    let c := patch p q r s x = y
    ((sheets D ⊔ vertical (fun _ => True)).Adj x y ↔ a ∨ b ∨ c) ∧
    ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c) := by
  dsimp only
  rw [patch_iff ne x y]
  simp only [splice, sup_adj, sheets, vertical, deleteEdges_adj, Set.mem_singleton_iff, and_true]
  have aa : s(x.1,y.1) = s(p,q) → A.Adj x.1 y.1 := cut_edge_adj ha
  have bb : s(x.1,y.1) = s(r,s) → B.Adj x.1 y.1 := cut_edge_adj hb
  have e := (part x.1 y.1).2
  have dis : ¬ (endpoints p q x.1 ∧ endpoints r s x.1) := by
    simp only [endpoints, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at ne ⊢
    grind
  rw [(part x.1 y.1).1]
  by_cases same : x.2 = y.2 <;> simp only [same, true_and, false_and, false_or] <;> tauto

private theorem circ_union {n : ℕ} [NeZero n] (S T : Finset ℕ) :
    Circulant n (S ∪ T) = Circulant n S ⊔ Circulant n T := by
  ext i j
  change (i ≠ j ∧ ((i-j).val ∈ S ∪ T ∨ (j-i).val ∈ S ∪ T)) ↔
    ((i ≠ j ∧ ((i-j).val ∈ S ∨ (j-i).val ∈ S)) ∨
      (i ≠ j ∧ ((i-j).val ∈ T ∨ (j-i).val ∈ T)))
  simp only [Finset.mem_union]
  tauto

private theorem circ_disjoint {n : ℕ} [NeZero n] {S T : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (n/2)) (hT : T ⊆ Finset.Icc 1 (n/2))
    (sep : Disjoint S T) (x y : Fin n) :
    ¬ ((Circulant n S).Adj x y ∧ (Circulant n T).Adj x y) := by
  rw [adj_iff_jump hS,adj_iff_jump hT]
  exact fun h => Finset.disjoint_left.mp sep h.1 h.2

/-- Pair the consecutive differences in an interval of even size. -/
private theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ :=
      Finset.Icc_eq_empty_of_lt (by omega)
    rw [empty]
    refine ⟨0, ?_, by simp [rep, AlspachConjecture.lengths]⟩
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have h := mem_edgeFinset.mp he
      change x ≠ y ∧ ((x-y).val ∈ (∅ : Finset ℕ) ∨ (y-x).val ∈ (∅ : Finset ℕ)) at h
      simp at h
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    let B : Finset ℕ := {d,d+1}
    have cover : A ∪ B = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext k
      simp only [A,B,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have sa : A ⊆ Finset.Icc 1 (n/2) := by
      intro k hk
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk
      apply Finset.mem_Icc.mpr
      omega
    have sb : B ⊆ Finset.Icc 1 (n/2) := by
      intro k hk
      simp only [B,d,Finset.mem_insert,Finset.mem_singleton] at hk
      apply Finset.mem_Icc.mpr
      omega
    have sep : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro k ka kb
      have := (Finset.mem_Icc.mp ka).2
      simp only [B,d,Finset.mem_insert,Finset.mem_singleton] at kb
      omega
    have dec := join_sup (circ_disjoint sa sb sep) (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [← circ_union, cover] at dec
    simpa only [rep, ← Multiset.replicate_add, Nat.mul_succ] using dec

private theorem diagonal_separate {m : ℕ} (hm : 2 ≤ m) {x y : Fin m × Bool}
    (e : diagonal x=y) : x.2≠y.2 ∧ x.1≠y.1 := by
  subst y
  rcases x with ⟨i,b⟩
  have np : prev i ≠ i := by
    intro h
    exact next_ne hm i ((congrArg next h).symm.trans (next_prev i))
  cases b
  · exact ⟨by change false ≠ true; decide, (next_ne hm i).symm⟩
  · exact ⟨by change true ≠ false; decide, np.symm⟩

private theorem ordered_nodup {m : ℕ} [NeZero m] (hm : 9 ≤ m) {r s : Fin m}
    (hr : 3 < r.val) (hrs : r.val < s.val) : [(0 : Fin m),3,r,s].Nodup := by
  have h3 : (3 : Fin m).val = 3 := Nat.mod_eq_of_lt (show 3 < m by omega)
  have a : (0 : Fin m) < 3 := by
    change (0 : Fin m).val < (3 : Fin m).val
    rw [Fin.val_zero,h3]
    decide
  have b : (3 : Fin m) < r := by
    change (3 : Fin m).val < r.val
    rwa [h3]
  have c : r < s := hrs
  simp [List.nodup_cons,a.ne,b.ne,c.ne,(a.trans b).ne,(b.trans c).ne,
    (a.trans (b.trans c)).ne]

private theorem odd_core {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 9 ≤ m) (ho : m%2=1) :
    ∃ J : (completeGraph (Fin (2*m))).Subgraph,
      J.IsPerfectMatching ∧ J.spanningCoe ≤ Circulant (2*m) ({6,8} ∪ {m}) ∧
      Realizes (Circulant (2*m) ({6,8} ∪ {m}) \ J.spanningCoe) (rep 2 (2*m)) := by
  obtain ⟨A,B,r,s,hA,hB,ea,eb,hr,hrs,part⟩ := base_switches hm
  have ne := ordered_nodup hm hr hrs
  let e := coordinates (le_refl m) ho
  let f (z : Fin (2*m)) := e (patch 0 3 r s (e.symm z))
  have inv : Function.Involutive f := by
    intro z
    dsimp only [f]
    rw [e.symm_apply_apply, patch_inv ne (e.symm z), e.apply_symm_apply]
  have free (z) : f z ≠ z := by
    intro he
    have h := e.injective (he.trans (e.apply_symm_apply z).symm)
    exact patch_free ne _ h
  let J := matchingSubgraph f inv free
  let G := Circulant (2*m) ({6,8} ∪ {m})
  have gAdj (x y : Fin m × Bool) : G.Adj (e x) (e y) ↔
      (sheets (Circulant m {3,4}) ⊔ vertical (fun _ => True)).Adj x y := by
    change (Circulant (2*m) ({6,8} ∪ {m})).Adj _ _ ↔ _
    rw [circ_union,sup_adj]
    change ((Circulant (2*m) {6,8}).Adj (encode (le_refl m) x) (encode (le_refl m) y) ∨
      (Circulant (2*m) {m}).Adj (encode (le_refl m) x) (encode (le_refl m) y)) ↔ _
    rw [encode_sheets hm _ ho,encode_odd hm ho]
    simp [sup_adj, vertical]
  have jAdj (x y : Fin m × Bool) : J.spanningCoe.Adj (e x) (e y) ↔ patch 0 3 r s x = y := by
    change f (e x) = e y ↔ _
    simp [f,e.injective.eq_iff]
  have hp := switch_partition ea eb ne part
  refine ⟨J,matchingSubgraph_perfect ..,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    intro hj
    exact (gAdj x y).mpr ((hp x y).1.mpr (Or.inr (Or.inr ((jAdj x y).mp hj))))
  · have a : Realizes (splice A 0 3) {2*m} := by
      simpa [Nat.mul_comm] using splice_ham hA ea
    have b : Realizes (splice B r s) {2*m} := by
      simpa [Nat.mul_comm] using splice_ham hB eb
    have both := join_sup (fun x y => (hp x y).2.1) a b
    have iso : (splice A 0 3 ⊔ splice B r s) ≃g (G \ J.spanningCoe) := {
      toEquiv := e
      map_rel_iff' := by
        intro x y
        change (G.Adj (e x) (e y) ∧ ¬ J.spanningCoe.Adj (e x) (e y)) ↔
          ((splice A 0 3).Adj x y ∨ (splice B r s).Adj x y)
        rw [gAdj,jAdj,(hp x y).1]
        have := (hp x y).2
        tauto }
    change Realizes (G \ J.spanningCoe) (rep 2 (2*m))
    have lens : rep 2 (2*m) = ({2*m} : Multiset ℕ) + {2*m} := by
      simpa only [Multiset.replicate_one] using Multiset.replicate_add 1 1 (2*m)
    rw [lens]
    exact relabel iso both

private theorem even_core {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 9 ≤ m) (he : m%2=0) :
    Realizes (Circulant (2*m) ({6,8} ∪ {m-1})) (rep 3 (2*m)) := by
  obtain ⟨A,B,r,s,hA,hB,ea,eb,hr,hrs,part⟩ := base_switches hm
  have ne := ordered_nodup hm hr hrs
  have hp := switch_partition ea eb ne part
  let e := coordinates (show m - 1 ≤ m by omega) (show (m-1)%2=1 by omega)
  have a : Realizes (splice A 0 3) {2*m} := by
    simpa [Nat.mul_comm] using splice_ham hA ea
  have b : Realizes (splice B r s) {2*m} := by
    simpa [Nat.mul_comm] using splice_ham hB eb
  have c := zigzag_ham hm hr hrs ne
  have both := join_sup (fun x y => (hp x y).2.1) a b
  have noDiagonal (x y : Fin m × Bool) (h : diagonal x=y) :
      ¬ (sheets (Circulant m {3,4}) ⊔ vertical (fun _ => True)).Adj x y := by
    have sep := diagonal_separate (by omega : 2 ≤ m) h
    change ¬ ((x.2=y.2 ∧ _) ∨ (x.2≠y.2 ∧ x.1=y.1 ∧ True))
    tauto
  have all := join_sup (fun x y => by
    rw [sup_adj,zigzag_adj]
    have h := hp x y
    have hd := noDiagonal x y
    tauto) both c
  have iso : ((splice A 0 3 ⊔ splice B r s) ⊔ zigzag ne) ≃g
      (Circulant (2*m) ({6,8} ∪ {m-1})) := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      rw [circ_union]
      let le : m - 1 ≤ m := Nat.sub_le m 1
      change ((Circulant (2*m) {6,8}).Adj (encode le x) (encode le y) ∨
        (Circulant (2*m) {m-1}).Adj (encode le x) (encode le y)) ↔
        (((splice A 0 3).Adj x y ∨ (splice B r s).Adj x y) ∨ (zigzag ne).Adj x y)
      rw [encode_sheets hm le (by omega),encode_even hm he,zigzag_adj]
      have h := (hp x y).1
      change ((sheets (Circulant m {3,4})).Adj x y ∨
        (x.2≠y.2 ∧ x.1=y.1 ∧ True)) ↔ _ at h
      tauto }
  have lens : rep 3 (2*m) = ({2*m} : Multiset ℕ) + {2*m} + {2*m} := by
    change rep ((1+1)+1) (2*m) = _
    simp only [rep, Multiset.replicate_add, Multiset.replicate_one]
  rw [lens]
  exact relabel iso all

end WidthSix

namespace WidthSix
open SimpleGraph
open scoped Classical

variable {m : ℕ}

private theorem supported {S : Finset ℕ} (h : ∀ d ∈ S, 1 ≤ d ∧ d ≤ m) :
    S ⊆ Finset.Icc 1 (2*m/2) := by
  intro d hd
  have := h d hd
  apply Finset.mem_Icc.mpr
  omega

variable [NeZero (2*m)]

private theorem all_jumps (x y : Fin (2*m)) :
    x ≠ y → 1 ≤ jump x y ∧ jump x y ≤ m := by
  intro hxy
  unfold jump
  have := x.isLt
  have := y.isLt
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have : x.val < y.val := h
    simp only [min_def]
    split <;> omega
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have : y.val < x.val := h
    simp only [min_def]
    split <;> omega

private def remaining (m : ℕ) : Finset ℕ := {6} ∪ Finset.Icc 8 m

private theorem remaining_complement (hm : 9 ≤ m) :
    Circulant (2*m) (remaining m) = (Circulant (2*m) (jumps 6))ᶜ := by
  have j6 : jumps 6 = insert 7 (Finset.Icc 1 5) := by simp [jumps]
  have sj : jumps 6 ⊆ Finset.Icc 1 (2*m/2) := by
    apply supported
    rw [j6]
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_Icc] at hd
    omega
  have sr : remaining m ⊆ Finset.Icc 1 (2*m/2) := by
    apply supported
    intro d hd
    simp only [remaining, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hd
    omega
  ext x y
  change (Circulant (2*m) (remaining m)).Adj x y ↔
    x ≠ y ∧ ¬ (Circulant (2*m) (jumps 6)).Adj x y
  by_cases ne : x=y
  · subst y
    simp
  have b := all_jumps x y ne
  rw [adj_iff_jump sr, adj_iff_jump sj, j6]
  simp only [remaining, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem diameter_perfect (hm : 9 ≤ m) :
    ∃ J : (completeGraph (Fin (2*m))).Subgraph,
      J.IsPerfectMatching ∧ J.spanningCoe = Circulant (2*m) {m} := by
  let f (x : Fin (2*m)) : Fin (2*m) :=
    ⟨if x.val < m then x.val+m else x.val-m,by have := x.isLt; split <;> omega⟩
  have iv : Function.Involutive f := by
    intro x
    apply Fin.ext
    have := x.isLt
    simp only [f]
    split_ifs <;> omega
  have fr (x) : f x ≠ x := by
    intro h
    have e := Fin.ext_iff.mp h
    have := x.isLt
    change (if x.val < m then x.val+m else x.val-m)=x.val at e
    split_ifs at e <;> omega
  refine ⟨matchingSubgraph f iv fr, matchingSubgraph_perfect ..,?_⟩
  ext x y
  change f x = y ↔ (Circulant (2*m) {m}).Adj x y
  rw [single_distance (by omega) (by omega), Fin.ext_iff]
  have := x.isLt
  have := y.isLt
  simp only [f,circularDistance]
  split_ifs <;> omega

private theorem append_tail (hm : 9 ≤ m) {J : (completeGraph (Fin (2*m))).Subgraph}
    (hJ : J.IsPerfectMatching) {S T : Finset ℕ} (hs : S ∪ T = remaining m) (dis : Disjoint S T)
    (matchIn : J.spanningCoe ≤ Circulant (2*m) S) {k l : ℕ}
    (core : Realizes (Circulant (2*m) S \ J.spanningCoe) (rep k (2*m)))
    (tail : Realizes (Circulant (2*m) T) (rep l (2*m))) :
    ∃ J : (completeGraph (Fin (2*m))).Subgraph, J.IsPerfectMatching ∧
      Circulant (2*m) (jumps 6) ≤ completeGraph (Fin (2*m)) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin (2*m)) \ J.spanningCoe) \ Circulant (2*m) (jumps 6))
        (rep (k+l) (2*m)) := by
  let A := Circulant (2*m) S
  let B := Circulant (2*m) T
  let C := Circulant (2*m) (jumps 6)
  have both : A ⊔ B = Cᶜ := by
    change Circulant (2*m) S ⊔ Circulant (2*m) T = _
    rw [← circ_union, hs, remaining_complement hm]
  have in_bound : S ∪ T ⊆ Finset.Icc 1 (2*m/2) := by
    rw [hs]
    apply supported
    intro d hd
    simp only [remaining, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hd
    omega
  have sBound : S ⊆ Finset.Icc 1 (2*m/2) :=
    fun d hd => in_bound (Finset.mem_union.mpr (Or.inl hd))
  have tBound : T ⊆ Finset.Icc 1 (2*m/2) :=
    fun d hd => in_bound (Finset.mem_union.mpr (Or.inr hd))
  have ab := circ_disjoint sBound tBound dis
  have sep (x y : Fin (2*m)) : (A ⊔ B).Adj x y ↔ x ≠ y ∧ ¬ C.Adj x y := by
    rw [both]
    rfl
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    refine ⟨he.ne,fun hj => ?_⟩
    exact ((sep x y).mp (Or.inl (matchIn hj))).2 he
  · have eq : ((completeGraph (Fin (2*m)) \ J.spanningCoe) \ C) =
        (A \ J.spanningCoe) ⊔ B := by
      ext x y
      change ((x≠y ∧ ¬ J.spanningCoe.Adj x y) ∧ ¬ C.Adj x y) ↔
        (A.Adj x y ∧ ¬ J.spanningCoe.Adj x y) ∨ B.Adj x y
      have hh := sep x y
      change (A.Adj x y ∨ B.Adj x y) ↔ _ at hh
      have e := ab x y
      have j : J.spanningCoe.Adj x y → A.Adj x y := fun hj => matchIn hj
      tauto
    change Realizes ((completeGraph _ \ J.spanningCoe) \ C) _
    rw [eq, rep, Multiset.replicate_add]
    exact join_sup (fun x y h => ab x y ⟨h.1.1,h.2⟩) core tail

private theorem finish (hm : 9 ≤ m) [NeZero m] :
    ∃ J : (completeGraph (Fin (2*m))).Subgraph, J.IsPerfectMatching ∧
      Circulant (2*m) (jumps 6) ≤ completeGraph (Fin (2*m)) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin (2*m)) \ J.spanningCoe) \ Circulant (2*m) (jumps 6))
        (rep (m-7) (2*m)) := by
  have pairs := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  by_cases he : m%2=0
  · have h10 : 10 ≤ m := by omega
    let S₀ : Finset ℕ := {6,8} ∪ {m-1}
    let S := S₀ ∪ {m}
    let t := (m-10)/2
    let T := Finset.Icc (8+1) (8+2*t)
    have ht : 8+2*t=m-2 := by dsimp [t]; omega
    have count : 3+2*t=m-7 := by omega
    obtain ⟨J,hJ,je⟩ := diameter_perfect hm
    have sc : S₀ ⊆ Finset.Icc 1 (2*m/2) := by
      apply supported
      intro d hd
      simp only [S₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    have sd : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by apply supported; simp; omega
    have disj : Disjoint S₀ {m} := by
      rw [Finset.disjoint_singleton_right]
      simp only [S₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have eq : Circulant (2*m) S \ J.spanningCoe = Circulant (2*m) S₀ := by
      rw [je, show S = S₀ ∪ {m} from rfl, circ_union]
      ext x y
      change (((Circulant (2*m) S₀).Adj x y ∨ (Circulant (2*m) {m}).Adj x y) ∧
        ¬ (Circulant (2*m) {m}).Adj x y) ↔ (Circulant (2*m) S₀).Adj x y
      have := circ_disjoint sc sd disj x y
      tauto
    have core : Realizes (Circulant (2*m) S \ J.spanningCoe) (rep 3 (2*m)) := by
      rw [eq]
      exact even_core hm he
    have incl : J.spanningCoe ≤ Circulant (2*m) S := by
      rw [je, show S = S₀ ∪ {m} from rfl, circ_union]
      exact le_sup_right
    have split : S ∪ T = remaining m := by
      ext d
      simp only [S,S₀,T,remaining,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ht]
      omega
    have sep : Disjoint S T := by
      rw [Finset.disjoint_left]
      simp only [S,S₀,T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ht]
      intro d hd htail
      omega
    rw [← count]
    exact append_tail hm hJ split sep incl core (even_interval_hams pairs 8 t (by omega))
  · have ho : m%2=1 := by omega
    let S : Finset ℕ := {6,8} ∪ {m}
    let t := (m-9)/2
    let T := Finset.Icc (8+1) (8+2*t)
    have ht : 8+2*t=m-1 := by dsimp [t]; omega
    have count : 2+2*t=m-7 := by omega
    obtain ⟨J,hJ,incl,core⟩ := odd_core hm ho
    have split : S ∪ T = remaining m := by
      ext d
      simp only [S,T,remaining,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ht]
      omega
    have sep : Disjoint S T := by
      rw [Finset.disjoint_left]
      simp only [S,T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ht]
      intro d hd htail
      omega
    rw [← count]
    exact append_tail hm hJ split sep incl core (even_interval_hams pairs 8 t (by omega))

end WidthSix

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1]
  intro n even hn inst h hh total
  obtain ⟨m,hm⟩ := even
  have nEq : n = 2*m := by omega
  clear hm
  subst n
  have mBound : 9 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  have hEq : h = m-7 := by omega
  subst h
  simp only [Nat.zero_mul, Multiset.replicate_zero, Multiset.zero_add]
  exact WidthSix.finish mBound
