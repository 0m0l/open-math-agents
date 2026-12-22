import OMAReductions.R_mo_42187_R1
import Mathlib

/-!
# MO 42187, R1, H2

The contractible edge argument, minimal parent construction, and upper bounds
below are adapted from @vovakirdan's proposed reduction (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/pull/279929
File: reductions/mo-42187.R1.H2.R1.lean, commit 09731af85538ae13ed60e4ce2c6f77df2e32403d
This file does not assume that reduction or its three hypotheses.
-/

namespace OMA.P_mo_42187_R1_H2
namespace Parent

open SimpleGraph OMA.S_mo_42187 Finset
open scoped Classical

lemma propagate {V : Type} {G : SimpleGraph V} {s : Set V} (h : (G.induce s).Connected)
    (p : V → Prop) (closed : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → p u → p v)
    (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ s) (px : p x) : p y := by
  have H (z : s) : (G.induce s).Reachable ⟨x,hx⟩ z → p z.val := by
    intro path
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact px
    | @tail a b _ e ih => exact closed _ a.property _ b.property (induce_adj.mp e) ih
  exact H ⟨y,hy⟩ (h.preconnected _ _)

lemma open_edge {V : Type} {G : SimpleGraph V} {s : Set V}
    (h : (G.induce s).Connected) (p : V → Prop) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (u : p x) (v : ¬ p y) :
    ∃ a ∈ s, ∃ b ∈ s, G.Adj a b ∧ p a ∧ ¬ p b := by
  by_contra! no
  exact v (propagate h p (fun a ha b hb e pa => no a ha b hb e pa) x hx y hy u)

lemma via_closed {V : Type} {G : SimpleGraph V} {s : Set V} (ne : s.Nonempty)
    (all : ∀ p : V → Prop, (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → p u → p v) →
       ∀ x ∈ s, ∀ y ∈ s, p x → p y) : (G.induce s).Connected := by
  refine (connected_iff _).mpr ⟨?_,ne.to_subtype⟩
  intro x y
  let p (u : V) := ∃ h : u ∈ s, (G.induce s).Reachable x ⟨u,h⟩
  have valid (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ s)
      (e : G.Adj u v) (pu : p u) : p v := by
    obtain ⟨t,r⟩ := pu
    exact ⟨hv,r.trans (SimpleGraph.Adj.reachable (induce_adj.mpr e))⟩
  obtain ⟨_,r⟩ := all p valid _ x.property _ y.property ⟨x.property,Reachable.refl x⟩
  exact r

lemma spare {n : ℕ} (T : Finset (Fin n)) (h : T.card < n) :
    ((T : Set (Fin n))ᶜ).Nonempty := by
  obtain ⟨i,_,e⟩ := exists_mem_notMem_of_card_lt_card
    (t:=univ) (show T.card < (univ : Finset (Fin n)).card by simpa)
  exact ⟨i,e⟩

lemma min_degree {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G) (x : Fin n) :
    3 ≤ G.degree x := by
  by_contra! bad
  let S := G.neighborFinset x
  have b : S.card ≤ 2 := by rw [show S.card = G.degree x from card_neighborFinset_eq_degree _ _]; omega
  have bound : (insert x S).card < n := by
    have := card_insert_le x S
    have := h.1
    omega
  obtain ⟨y,hy⟩ := spare (insert x S) bound
  simp only [Set.mem_compl_iff,mem_coe,mem_insert,not_or] at hy
  have xn : x ∉ S := by simp [S]
  obtain ⟨a,_,v,hv,e,rfl,_⟩ := open_edge (h.2 S b) (· = x)
    (x:=x) (y:=y) xn hy.2 rfl hy.1
  exact hv ((mem_neighborFinset _ _ _).mpr e)

lemma fragment {n : ℕ} {G : SimpleGraph (Fin n)} {x y z t : Fin n}
    (bad : ¬ (G.induce (({x,y,z} : Set (Fin n))ᶜ)).Connected)
    (ht : t ≠ x ∧ t ≠ y ∧ t ≠ z) :
    let side (A : Finset (Fin n)) (x y z : Fin n) :=
      A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧
      (∃ t ∉ A, t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
      ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A ∨ b=x ∨ b=y ∨ b=z
    ∃ A, side A x y z ∧ t ∉ A := by
  intro side
  let s := ({x,y,z} : Set (Fin n))ᶜ
  have ts : t ∈ s := by simp [s,ht.1,ht.2.1,ht.2.2]
  let r : s := ⟨t,ts⟩
  let A := univ.filter fun v => ∃ a : v ∈ s, ¬ (G.induce s).Reachable r ⟨v,a⟩
  have outside : t ∉ A := by
    intro h
    obtain ⟨_,u⟩ := (mem_filter.mp h).2
    exact u (Reachable.refl r)
  have nonempty : A.Nonempty := by
    by_contra e
    apply bad
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨r,?_⟩
    intro v
    by_contra p
    exact e ⟨v.val,mem_filter.mpr ⟨mem_univ _,v.property,p⟩⟩
  have loc (v : Fin n) (h : v ∈ A) : v ∈ s := (mem_filter.mp h).2.choose
  refine ⟨A,⟨nonempty,fun h => ?_,fun h => ?_,fun h => ?_,⟨t,outside,ht⟩,?_⟩,outside⟩
  · simpa [s] using loc _ h
  · simpa [s] using loc _ h
  · simpa [s] using loc _ h
  intro a ha b u
  by_cases e : b ∈ s
  · left
    obtain ⟨p,q⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,e,fun f => ?_⟩
    exact q (f.trans (SimpleGraph.Adj.reachable (induce_adj.mpr u.symm)))
  · right
    simpa only [s,Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff] using e

lemma touch_third {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G) :
    let side (A : Finset (Fin n)) (x y z : Fin n) :=
      A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧
      (∃ t ∉ A, t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
      ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A ∨ b=x ∨ b=y ∨ b=z
    ∀ A x y z, side A x y z → ∃ a ∈ A, G.Adj a z := by
  rintro side A x y z ⟨⟨i,hi⟩,u,v,_,⟨j,hj,b,c,_⟩,closed⟩
  have H := h.2 {x,y} (by simpa using
    (card_insert_le x ({y} : Finset (Fin n))))
  have xi : i ≠ x := fun e => u (e ▸ hi)
  have yi : i ≠ y := fun e => v (e ▸ hi)
  obtain ⟨a,_,t,ht,e,p,q⟩ := open_edge H (· ∈ A) (x:=i) (y:=j)
    (by simp [xi,yi]) (by simp [b,c]) hi hj
  simp only [Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or] at ht
  have eq := (closed a p t e).resolve_left q
  exact ⟨a,p,((eq.resolve_left ht.1).resolve_left ht.2) ▸ e⟩

/-- A side of the second separation avoiding both ends of the old edge
must be contained in the first side. Otherwise its difference from the
first side is already separated by deleting only z and w. -/
lemma shrink_side {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G) :
    let side (A : Finset (Fin n)) (x y z : Fin n) :=
      A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧
      (∃ t ∉ A, t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
      ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A ∨ b=x ∨ b=y ∨ b=z
    ∀ A T x y z a w, side A x y z → side T a z w → a ∈ A → a ≠ z → a ≠ w →
      x ∉ T → y ∉ T → T ⊂ A := by
  intro side A T x y z a w A0 T0 m az aw bx by'
  obtain ⟨_,_,_,_,_,cA⟩ := A0
  obtain ⟨_,ea,ez,ew,_,cT⟩ := T0
  have C := h.2 {z,w} (by simpa using card_insert_le z ({w}:Finset (Fin n)))
  refine ⟨?_,fun sub => ea (sub m)⟩
  intro i hi
  by_contra no
  have iz : i ≠ z := fun e => ez (e ▸ hi)
  have iw : i ≠ w := fun e => ew (e ▸ hi)
  obtain ⟨u,_,v,hv,edge,⟨ut,ua⟩,nv⟩ :=
    open_edge C (fun t => t ∈ T ∧ t ∉ A) (x:=i) (y:=a)
      (by simp [iz,iw]) (by simp [az,aw]) ⟨hi,no⟩ (fun e => e.2 m)
  simp only [Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or] at hv
  have av : v ∉ A := by
    intro va
    rcases cA v va u edge.symm with r|rfl|rfl|rfl
    · exact ua r
    · exact bx ut
    · exact by' ut
    · exact ez ut
  rcases cT u ut v edge with r|rfl|rfl|rfl
  · exact nv ⟨r,av⟩
  · exact av m
  · exact hv.1 rfl
  · exact hv.2 rfl

lemma avoid_old_edge {n : ℕ} {G : SimpleGraph (Fin n)} {x y z a w : Fin n}
    (xy : G.Adj x y) (ax : a ≠ x) (ay : a ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (bad : ¬ (G.induce (({a,z,w} : Set (Fin n))ᶜ)).Connected) :
    let side (A : Finset (Fin n)) (x y z : Fin n) :=
      A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧
      (∃ t ∉ A, t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
      ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A ∨ b=x ∨ b=y ∨ b=z
    ∃ T, side T a z w ∧ x ∉ T ∧ y ∉ T := by
  intro side
  by_cases t : w=x
  · obtain ⟨T,u,v⟩ := fragment (t:=y) bad ⟨ay.symm,zy.symm,by rw [t]; exact xy.ne.symm⟩
    exact ⟨T,u,by rw [← t]; exact u.2.2.2.1,v⟩
  obtain ⟨T,u,v⟩ := fragment (t:=x) bad ⟨ax.symm,zx.symm,Ne.symm t⟩
  refine ⟨T,u,v,?_⟩
  intro r
  rcases u.2.2.2.2.2 y r x xy.symm with e|e|e|e
  · exact v e
  · exact ax e.symm
  · exact zx e.symm
  · exact t e.symm

/-- Tutte's contractible-edge property, in deletion form.
Among all separating triples containing an edge choose the smallest
separated side. Its attachment to the third vertex gives the edge. -/
theorem contractible_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsThreeConnected G) (hn : 5 ≤ n) :
    ∃ x y, G.Adj x y ∧ ∀ z, z ≠ x → z ≠ y →
      (G.induce (({x,y,z} : Set (Fin n))ᶜ)).Connected := by
  by_contra! no
  let side (A : Finset (Fin n)) (x y z : Fin n) :=
    A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧
    (∃ t ∉ A, t ≠ x ∧ t ≠ y ∧ t ≠ z) ∧
    ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A ∨ b=x ∨ b=y ∨ b=z
  let small (A : Finset (Fin n)) :=
    ∃ x y z, G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ side A x y z
  let F := univ.filter small
  have ne : F.Nonempty := by
    let x : Fin n := ⟨0,by omega⟩
    have d := min_degree h x
    obtain ⟨y,xy⟩ := (degree_pos_iff_exists_adj G x).mp (by omega : 0 < G.degree x)
    obtain ⟨z,zx,zy,bad⟩ := no x y xy
    have size : ({x,y,z} : Finset (Fin n)).card < n := by
      have a := card_insert_le x ({y,z} : Finset (Fin n))
      have b := card_insert_le y ({z} : Finset (Fin n))
      rw [card_singleton] at b
      omega
    obtain ⟨t,t0⟩ := spare _ size
    simp only [Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or] at t0
    obtain ⟨A,u,_⟩ := fragment bad t0
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,x,y,z,xy,zx,zy,u⟩⟩
  obtain ⟨A,u,lb⟩ := exists_min_image F Finset.card ne
  obtain ⟨x,y,z,xy,zx,zy,A0⟩ := (mem_filter.mp u).2
  obtain ⟨a,ma,az⟩ := touch_third h A x y z A0
  have ax : a ≠ x := fun e => A0.2.1 (e ▸ ma)
  have ay : a ≠ y := fun e => A0.2.2.1 (e ▸ ma)
  obtain ⟨w,wa,wz,bad⟩ := no a z az
  obtain ⟨T,T0,xt,yt⟩ := avoid_old_edge xy ax ay zx zy bad
  have sub := shrink_side h A T x y z a w A0 T0 ma az.ne wa.symm xt yt
  exact (card_lt_card sub).not_ge (lb T (mem_filter.mpr
    ⟨mem_univ _,a,z,w,az,wa,wz,T0⟩))

lemma push_connected {V : Type} {G : SimpleGraph V} {s t : Set V} (f : V → V)
    (h : (G.induce t).Connected) (inside : s ⊆ t) (toS : ∀ i ∈ t, f i ∈ s)
    (fix : ∀ i ∈ s, f i = i) : ((G.map f).induce s).Connected := by
  obtain ⟨i⟩ := h.nonempty
  refine via_closed ⟨f i, toS i i.property⟩ ?_
  intro p hp a ha b hb pa
  have move (u : V) (hu : u ∈ t) (v : V) (hv : v ∈ t) (e : G.Adj u v)
      (z : p (f u)) : p (f v) := by
    by_cases q : f u = f v
    · rwa [← q]
    exact hp _ (toS u hu) _ (toS v hv) (map_adj_apply' e q) z
  have fa : p (f a) := by rwa [fix a ha]
  have z := propagate h (fun u => p (f u)) move _ (inside ha) _ (inside hb) fa
  rwa [fix b hb] at z

lemma union_small {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G) {x y : Fin n}
    (ct : ∀ z, z ≠ x → z ≠ y → (G.induce (({x,y,z} : Set (Fin n))ᶜ)).Connected)
    (S : Finset (Fin n)) (size : S.card ≤ 2) (m : x ∈ S) :
    (G.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected := by
  by_cases small : (insert y S).card ≤ 2
  · exact h.2 _ small
  have v : ({x,y} : Finset (Fin n)).card < (insert y S).card := by
    have := card_insert_le x ({y} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card v
  simp only [mem_insert,mem_singleton,not_or] at nz
  have t := (mem_insert.mp hz).resolve_left nz.2
  have e : ({x,z} : Finset (Fin n)) = S := by
    apply eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr t))
    rw [card_insert_of_notMem (by simpa using Ne.symm nz.1 : x ∉ ({z} : Finset (Fin n))),
      card_singleton]
    exact size
  have eq : ((↑(insert y S)) : Set (Fin n)) = {x,y,z} := by
    rw [← e]
    ext a
    simp only [mem_coe,mem_insert,mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rw [eq]
  exact ct z nz.1 nz.2

theorem contract_good {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G) {x y : Fin n}
    (xy : G.Adj x y)
    (ct : ∀ z, z ≠ x → z ≠ y → (G.induce (({x,y,z} : Set (Fin n))ᶜ)).Connected) :
    let f (z : Fin n) := if z=y then x else z
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good (G.map f) := by
  intro f good S size
  let s := ((↑(insert y S)) : Set (Fin n))ᶜ
  have fix (i) (hi : i ∈ s) : f i = i := by
    have u : i ∉ insert y S := hi
    simp only [mem_insert,not_or] at u
    exact if_neg u.1
  by_cases a : x ∈ S
  · exact push_connected f (union_small h ct S size a) (Set.Subset.refl _)
      (fun i hi => (fix i hi).symm ▸ hi) fix
  have le := (card_le_card (erase_subset y S)).trans size
  apply push_connected f (h.2 _ le) _ _ fix
  · intro i hi
    change i ∉ insert y S at hi
    simp only [mem_insert,not_or] at hi
    exact fun he => hi.2 (mem_erase.mp he).2
  · intro i hi
    change i ∉ S.erase y at hi
    change f i ∉ insert y S
    by_cases z : i=y
    · simp [f,z,xy.ne,a]
    · have t : i ∉ S := fun u => hi (mem_erase.mpr ⟨z,u⟩)
      simp [f,z,t]

lemma stays {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (dx : 3 ≤ G.degree x) (dy : 3 ≤ G.degree y)
    (S : Finset (Fin n)) (size : S.card ≤ 2) (hit : x ∈ S ∨ y ∈ S)
    (p : Fin n → Prop)
    (hp : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → p i → p j)
    (a : Fin n) (ha : a ∉ S) :
    ∃ b ∉ S, b ≠ x ∧ b ≠ y ∧ (p a ↔ p b) := by
  by_cases e : a=x ∨ a=y
  · have d : 3 ≤ (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree]
      rcases e with rfl|rfl <;> assumption
    obtain ⟨b,t,u⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (G.neighborFinset a).card by omega)
    have h := (mem_neighborFinset ..).mp t
    have ne := h.ne
    refine ⟨b,u,?_,?_,hp a ha b u h,hp b u a ha h.symm⟩ <;> grind
  · exact ⟨a,ha,(not_or.mp e).1,(not_or.mp e).2,Iff.rfl⟩

/-- A split lifts 3-connectivity if the new endpoints are joined
and each has degree at least three. -/
theorem lift_split {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)} {x y : Fin n}
    (xy : G.Adj x y) (dx : 3 ≤ G.degree x) (dy : 3 ≤ G.degree y) :
    let f (z : Fin n) := if z=y then x else z
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good (G.map f) → IsThreeConnected G := by
  intro f good h
  refine ⟨hn,?_⟩
  intro S size
  apply via_closed (spare S (by omega))
  intro p hp a ha b hb pa
  change a ∉ S at ha
  change b ∉ S at hb
  have move : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → p i → p j := hp
  by_cases hit : x ∈ S ∨ y ∈ S
  · let U := insert x ((S.erase x).erase y)
    have small : U.card ≤ 2 := by
      have l := card_insert_le x ((S.erase x).erase y)
      have t := card_le_card (erase_subset x S)
      have z := card_le_card (erase_subset y (S.erase x))
      unfold U
      rcases hit with a|a
      · rw [card_erase_of_mem a] at z
        omega
      · have mem := mem_erase.mpr ⟨xy.ne.symm,a⟩
        rw [card_erase_of_mem mem] at l
        omega
    let W := ((↑(insert y U)) : Set (Fin n))ᶜ
    have loc (v : Fin n) : v ∈ W ↔ v ∉ S ∧ v ≠ x ∧ v ≠ y := by
      simp only [W,U,Set.mem_compl_iff,mem_coe,mem_insert,mem_erase]
      tauto
    have closed : ∀ i ∈ W, ∀ j ∈ W, (G.map f).Adj i j → p i → p j := by
      intro i hi j hj e pi
      obtain ⟨u,v,_⟩ := (loc i).mp hi
      obtain ⟨r,s,_⟩ := (loc j).mp hj
      obtain ⟨_,i',j',a',rfl,rfl⟩ := e
      have d (k) (e : f k ≠ x) : f k = k := by
        by_cases q : k=y
        · exact (e (if_pos q)).elim
        · exact if_neg q
      have adj : G.Adj (f i') (f j') := by rw [d _ v,d _ s]; exact a'
      exact move _ u _ r adj pi
    obtain ⟨i,u,v,w,pi⟩ := stays dx dy S size hit p move a ha
    obtain ⟨j,r,s,t,pj⟩ := stays dx dy S size hit p move b hb
    exact pj.mpr (propagate (h U small) p closed i ((loc _).mpr ⟨u,v,w⟩)
      j ((loc _).mpr ⟨r,s,t⟩) (pi.mp pa))
  · obtain ⟨nx,ny⟩ := not_or.mp hit
    let W := ((↑(insert y S)) : Set (Fin n))ᶜ
    have equiv (v : Fin n) : p (f v) ↔ p v := by
      by_cases a : v = y
      · rw [a,show f y = x from if_pos rfl]
        exact ⟨move _ nx _ ny xy,move _ ny _ nx xy.symm⟩
      · rw [show f v = v from if_neg a]
    have loc (v) : f v ∈ W ↔ v ∉ S := by
      by_cases a : v=y
      · simp [W,f,a,xy.ne,nx,ny]
      · simp [W,f,a]
    have closed : ∀ i ∈ W, ∀ j ∈ W, (G.map f).Adj i j → p i → p j := by
      rintro _ u _ v ⟨_,i,j,adj,rfl,rfl⟩ pi
      exact (equiv j).mpr (move _ ((loc i).mp u) _ ((loc j).mp v) adj ((equiv i).mp pi))
    exact (equiv b).mp (propagate (h S size) p closed _ ((loc _).mpr ha)
      _ ((loc _).mpr hb) ((equiv a).mpr pa))

lemma good_of_le {n : ℕ} (y : Fin n) (H K : SimpleGraph (Fin n)) (sub : H ≤ K) :
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good H → good K := by
  intro good h S hs
  have t := h S hs
  refine via_closed (by
    obtain ⟨i⟩ := t.nonempty
    exact ⟨i,i.property⟩) ?_
  intro p hp a ha b hb pa
  exact propagate t p (fun u hu v hv e => hp u hu v hv (sub e)) a ha b hb pa

lemma after_delete {n : ℕ} {G : SimpleGraph (Fin n)} {x u v : Fin n}
    (h : 3 ≤ G.degree x) (hi : x = u ∨ x = v → 4 ≤ G.degree x) :
    3 ≤ (G.deleteEdges {s(u,v)}).degree x := by
  let K := G.deleteEdges {s(u,v)}
  rw [← card_neighborFinset_eq_degree] at h hi ⊢
  by_cases e : x = u ∨ x = v
  · let t := if x=u then v else u
    have sub : G.neighborFinset x ⊆ insert t (K.neighborFinset x) := by
      intro i g
      have a := (mem_neighborFinset ..).mp g
      by_cases q : i = t
      · exact mem_insert.mpr (Or.inl q)
      refine mem_insert.mpr (Or.inr ((mem_neighborFinset ..).mpr ?_))
      apply deleteEdges_adj.mpr
      refine ⟨a,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      unfold t at q
      split at q <;> grind
    have b := (card_le_card sub).trans (card_insert_le t _)
    have p := hi e
    change 3 ≤ (K.neighborFinset x).card
    omega
  · refine h.trans (card_le_card ?_)
    intro i g
    apply (mem_neighborFinset ..).mpr
    apply deleteEdges_adj.mpr
    refine ⟨(mem_neighborFinset ..).mp g,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    tauto

lemma essential {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G)
    (mi : ∀ K, K < G → ¬ IsThreeConnected K)
    {x y u v : Fin n} (xy : G.Adj x y) (uv : G.Adj u v)
    (other : s(x,y) ≠ s(u,v))
    (dx : x = u ∨ x = v → 4 ≤ G.degree x)
    (dy : y = u ∨ y = v → 4 ≤ G.degree y)
    (H : SimpleGraph (Fin n)) :
    let f (z : Fin n) := if z=y then x else z
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good H → ¬ H ≤ (G.deleteEdges {s(u,v)}).map f := by
  intro f good gh sub
  let K := G.deleteEdges {s(u,v)}
  have dec : K < G := by
    refine lt_of_le_not_ge (fun _ _ g => (deleteEdges_adj.mp g).1) ?_
    intro z
    exact (deleteEdges_adj.mp (z uv)).2 rfl
  have kept : K.Adj x y := deleteEdges_adj.mpr ⟨xy,other⟩
  apply mi K dec
  refine lift_split h.1 kept ?_ ?_ (good_of_le y H _ sub gh)
  · convert! after_delete (min_degree h x) dx using 2
  · convert! after_delete (min_degree h y) dy using 2

/-- An indispensable projected edge has a unique lift, up to orientation. -/
lemma unique_lift {V : Type} (G H : SimpleGraph V) (f : V → V) {u v : V}
    (inside : H ≤ G.map f)
    (bad : ¬H ≤ (G.deleteEdges {s(u,v)}).map f) :
    H.Adj (f u) (f v) ∧ ∀ a b, G.Adj a b → f a = f u → f b = f v →
      s(a,b) = s(u,v) := by
  let K := G.deleteEdges {s(u,v)}
  obtain ⟨i,j,hij,no⟩ : ∃ i j, H.Adj i j ∧ ¬(K.map f).Adj i j := by
    by_contra! h
    exact bad (fun _ _ e => h _ _ e)
  obtain ⟨ne,a,b,e,ea,eb⟩ := inside hij
  have eq : s(a,b) = s(u,v) := by
    by_contra q
    exact no ⟨ne,a,b,deleteEdges_adj.mpr ⟨e,q⟩,ea,eb⟩
  have m : H.Adj (f u) (f v) ∧ ¬(K.map f).Adj (f u) (f v) := by
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [ea,eb]; exact ⟨hij,no⟩
    · rw [ea,eb]; exact ⟨hij.symm,fun h => no h.symm⟩
  refine ⟨m.1,?_⟩
  intro c d h hc hd
  by_contra q
  exact m.2 ⟨m.1.ne,c,d,deleteEdges_adj.mpr ⟨h,q⟩,hc,hd⟩

theorem restrictions {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsThreeConnected G)
    (mi : ∀ K, K < G → ¬ IsThreeConnected K)
    {x y : Fin n} (xy : G.Adj x y) (H : SimpleGraph (Fin n)) :
    let f (z : Fin n) := if z=y then x else z
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good H → H ≤ G.map f →
    (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → H.Adj a b) ∧
    (4 ≤ G.degree x → ∀ a, a ≠ x → a ≠ y → G.Adj x a → H.Adj x a ∧ ¬ G.Adj y a) ∧
    (4 ≤ G.degree y → ∀ a, a ≠ x → a ≠ y → G.Adj y a → H.Adj x a ∧ ¬ G.Adj x a) := by
  intro f good gh sub
  have d := xy.ne
  have ex : f x = x := if_neg d
  have ey : f y = x := if_pos rfl
  have kept (u v) (uv : G.Adj u v) (other : s(x,y) ≠ s(u,v))
      (dx : x = u ∨ x = v → 4 ≤ G.degree x)
      (dy : y = u ∨ y = v → 4 ≤ G.degree y) :=
    unique_lift G H f sub (essential h mi xy uv other dx dy H gh)
  refine ⟨?_,?_,?_⟩
  · intro a b ax ay bx by' ab
    have e := (kept a b ab (by rw [Ne,Sym2.eq_iff]; grind)
      (by grind) (by grind)).1
    rwa [show f a = a from if_neg ay,show f b = b from if_neg by'] at e
  · intro dx a ax ay e
    obtain ⟨c,u⟩ := kept x a e (by rw [Ne,Sym2.eq_iff]; grind)
      (fun _ => dx) (by grind)
    refine ⟨?_,?_⟩
    · rwa [ex,show f a = a from if_neg ay] at c
    · intro w
      have t := Sym2.eq_iff.mp (u y a w (ey.trans ex.symm) rfl)
      grind
  · intro dy a ax ay e
    obtain ⟨c,u⟩ := kept y a e (by rw [Ne,Sym2.eq_iff]; grind)
      (by grind) (fun _ => dy)
    refine ⟨?_,?_⟩
    · rwa [ey,show f a = a from if_neg ay] at c
    · intro w
      have t := Sym2.eq_iff.mp (u x a w (ex.trans ey.symm) rfl)
      grind

lemma minimal_parent {n : ℕ} (K : SimpleGraph (Fin n)) (y : Fin n) :
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    good K → ∃ H, H ≤ K ∧ good H ∧ ∀ J, J < H → ¬ good J := by
  intro good g
  let _ : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  let s := {H : SimpleGraph (Fin n) | H ≤ K ∧ good H}
  have e : s.Nonempty := ⟨K,le_rfl,g⟩
  obtain ⟨H,⟨sub,ok⟩,mi⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite s) e
  exact ⟨H,sub,ok,fun J lt hj => lt.not_ge (mi ⟨lt.le.trans sub,hj⟩ lt.le)⟩

/-- A vertex split from a smaller minimal graph. The unused index y
in the parent is isolated and is omitted in all connectivity tests. -/
theorem parent_exists {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 5 ≤ n)
    (h : IsThreeConnected G) (mi : ∀ J, J < G → ¬ IsThreeConnected J) :
    ∃ x y, G.Adj x y ∧
    let f (z : Fin n) := if z=y then x else z
    let good (K : SimpleGraph (Fin n)) := ∀ S : Finset (Fin n), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin n))ᶜ)).Connected
    ∃ H, H ≤ G.map f ∧ good H ∧ (∀ J, J < H → ¬ good J) ∧
    (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → H.Adj a b) ∧
    (4 ≤ G.degree x → ∀ a, a ≠ x → a ≠ y → G.Adj x a → H.Adj x a ∧ ¬ G.Adj y a) ∧
    (4 ≤ G.degree y → ∀ a, a ≠ x → a ≠ y → G.Adj y a → H.Adj x a ∧ ¬ G.Adj x a) := by
  obtain ⟨x,y,e,t⟩ := contractible_edge h hn
  refine ⟨x,y,e,?_⟩
  intro f good
  have g : good (G.map f) := contract_good h e t
  obtain ⟨H,u,v,w⟩ := minimal_parent _ _ g
  exact ⟨H,u,v,w,restrictions h mi e H v u⟩

lemma good_of_three {n : ℕ} (y : Fin (n+1)) (P : SimpleGraph (Fin n)) :
    let good (K : SimpleGraph (Fin (n+1))) := ∀ S : Finset (Fin (n+1)), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin (n+1)))ᶜ)).Connected
    IsThreeConnected P → good (P.map y.succAboveEmb) := by
  intro good h S hs
  let e := y.succAboveEmb
  let T := univ.filter (fun i => e i ∈ S)
  have size : T.card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) hs
    exact fun i hi => (mem_filter.mp hi).2
  let W := (↑(insert y S) : Set (Fin (n+1)))ᶜ
  have loc (i) : e i ∈ W ↔ i ∉ T := by
    have d : e i ≠ y := Fin.succAbove_ne y i
    simp [W,T,d]
  have eN := h.1
  apply via_closed (spare _ ((card_insert_le _ _).trans_lt (by omega)))
  intro p hp a ha b hb pa
  have left (i) (hi : i ∈ W) : ∃ t, e t = i := by
    have u : i ∉ insert y S := hi
    exact Fin.exists_succAbove_eq (show i ≠ y from fun z => u (mem_insert.mpr (.inl z)))
  obtain ⟨i,rfl⟩ := left a ha
  obtain ⟨j,rfl⟩ := left b hb
  have closed (x) (hx : x ∉ T) (z) (hz : z ∉ T) (g : P.Adj x z)
      (u : p (e x)) : p (e z) :=
    hp _ ((loc _).mpr hx) _ ((loc _).mpr hz) (map_adj_apply.mpr g) u
  exact propagate (h.2 T size) (fun u => p (e u)) closed i ((loc _).mp ha)
    j ((loc _).mp hb) pa

lemma three_of_good {n : ℕ} (hn : 4 ≤ n) (y : Fin (n+1))
    (K : SimpleGraph (Fin (n+1))) :
    let good (K : SimpleGraph (Fin (n+1))) := ∀ S : Finset (Fin (n+1)), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin (n+1)))ᶜ)).Connected
    good K → IsThreeConnected (K.comap y.succAboveEmb) := by
  intro good h
  let e := y.succAboveEmb
  refine ⟨hn,?_⟩
  intro S hs
  apply via_closed (spare S (by omega))
  intro p hp a ha b hb pa
  let T := S.image e
  let W := (↑(insert y T) : Set (Fin (n+1)))ᶜ
  have loc (i) : e i ∈ W ↔ i ∉ S := by
    have d : e i ≠ y := Fin.succAbove_ne y i
    simp only [W,T,Set.mem_compl_iff,mem_coe,mem_insert,d,false_or]
    simp [mem_image,e.injective.eq_iff]
  let q (j : Fin (n+1)) := ∃ i, e i = j ∧ p i
  have closed (x) (hx : x ∈ W) (z) (hz : z ∈ W) (g : K.Adj x z) (u : q x) : q z := by
    obtain ⟨i,rfl,r⟩ := u
    have d : z ≠ y := by
      intro t
      exact hz (mem_insert.mpr (.inl t))
    obtain ⟨j,rfl⟩ : ∃ j, e j = z := Fin.exists_succAbove_eq d
    exact ⟨j,rfl,hp i ((loc _).mp hx) j ((loc _).mp hz) g r⟩
  obtain ⟨i,eq,u⟩ := propagate (h T (card_image_le.trans hs)) q closed
    _ ((loc _).mpr ha) _ ((loc _).mpr hb) ⟨a,rfl,pa⟩
  exact e.injective eq ▸ u

lemma smaller_minimal {n : ℕ} (hn : 4 ≤ n) (y : Fin (n+1)) (K : SimpleGraph (Fin (n+1))) :
    let good (K : SimpleGraph (Fin (n+1))) := ∀ S : Finset (Fin (n+1)), S.card ≤ 2 →
      (K.induce ((↑(insert y S) : Set (Fin (n+1)))ᶜ)).Connected
    good K → ∃ P : SimpleGraph (Fin n), IsThreeConnected P ∧
      (∀ J, J < P → ¬ IsThreeConnected J) ∧ P.map y.succAboveEmb ≤ K := by
  intro good h
  let e := y.succAboveEmb
  let _ : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  let U := K.comap e
  let s := {P | P ≤ U ∧ IsThreeConnected P}
  have ne : s.Nonempty := ⟨U,le_rfl,three_of_good hn y K h⟩
  obtain ⟨P,⟨sub,ok⟩,mi⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite s) ne
  exact ⟨P,ok,fun J lt hj => lt.not_ge (mi ⟨lt.le.trans sub,hj⟩ lt.le),
    (map_le_iff_le_comap e P K).mpr sub⟩

/-- The parent has strictly smaller order and is itself minimal.
An old edge outside the split is unchanged. At an endpoint of degree
above three, every incident external edge is exclusive and is the
lift of a required parent edge. -/
theorem smaller_parent {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin (n+1)))
    (h : IsThreeConnected G) (mi : ∀ J, J < G → ¬ IsThreeConnected J) :
    ∃ x y, G.Adj x y ∧
    let f (z : Fin (n+1)) := if z=y then x else z
    ∃ P : SimpleGraph (Fin n), IsThreeConnected P ∧
    (∀ K, K < P → ¬ IsThreeConnected K) ∧
    let H := P.map y.succAboveEmb
    H ≤ G.map f ∧
    (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → H.Adj a b) ∧
    (4 ≤ G.degree x → ∀ a, a ≠ x → a ≠ y → G.Adj x a → H.Adj x a ∧ ¬ G.Adj y a) ∧
    (4 ≤ G.degree y → ∀ a, a ≠ x → a ≠ y → G.Adj y a → H.Adj x a ∧ ¬ G.Adj x a) := by
  obtain ⟨x,y,e,t⟩ := contractible_edge h (by omega)
  refine ⟨x,y,e,?_⟩
  intro f
  obtain ⟨P,p,q,u⟩ := smaller_minimal hn y (G.map f) (contract_good h e t)
  exact ⟨P,p,q,u,restrictions h mi e _ (good_of_three y P p) u⟩

/-- Sufficient local conditions in the other direction. -/
theorem from_parent {n : ℕ} (P : SimpleGraph (Fin n)) (g : IsThreeConnected P)
    (G : SimpleGraph (Fin (n+1))) (x y : Fin (n+1)) (e : G.Adj x y)
    (dx : 3 ≤ G.degree x) (dy : 3 ≤ G.degree y)
    (sub : P.map y.succAboveEmb ≤ G.map (fun v => if v=y then x else v)) :
    IsThreeConnected G :=
  lift_split (by have := g.1; omega) e dx dy (good_of_le y _ _ sub (good_of_three y P g))

/-- The graph on four vertices terminating the recursive construction. -/
theorem four_complete (G : SimpleGraph (Fin 4)) (g : IsThreeConnected G) :
    G = ⊤ := by
  apply top_unique
  intro i j ij
  have ne : i ≠ j := ij
  by_contra no
  have u : G.neighborFinset i ⊆ (univ.erase i).erase j := by
    intro a ha
    have e := (mem_neighborFinset ..).mp ha
    exact mem_erase.mpr ⟨fun h => no (h ▸ e),
      mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩⟩
  have d := (min_degree g i).trans ((card_neighborFinset_eq_degree G i).ge.trans
    (card_le_card u))
  have p := mem_erase.mpr ⟨ne.symm,mem_univ j⟩
  rw [card_erase_of_mem p,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at d
  omega

lemma pair_code {n : ℕ} (S : Finset (Fin n)) (h : S.card ≤ 2) :
    ∃ a b : Fin (n+1), ∀ i : Fin n, i ∈ S ↔ i.val = a.val ∨ i.val = b.val := by
  by_cases e : S = ∅
  · exact ⟨Fin.last n,Fin.last n,fun i => by simp [e,(i.isLt).ne]⟩
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e
  have t := card_erase_of_mem ha
  by_cases z : S.erase a = ∅
  · refine ⟨a.castSucc,a.castSucc,fun i => ?_⟩
    rw [← insert_erase ha,z]
    simp [Fin.ext_iff]
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr z
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
  have size : (S.erase a).card = 1 := by omega
  obtain ⟨c,hc⟩ := card_eq_one.mp size
  refine ⟨a.castSucc,c.castSucc,fun i => ?_⟩
  rw [← insert_erase ha,hc]
  simp [Fin.ext_iff]

/-- A rank decreasing on paths to one root for every pair of deletions.
The value n stands for no deletion. Certificates contain four-bit ranks. -/
theorem rank_certificate (n M code : ℕ) (hn : 4 ≤ n) :
    let G := SimpleGraph.fromRel (fun i j : Fin n => M.testBit (n*i.val+j.val) = true)
    let rank (a b : Fin (n+1)) (i : Fin n) :=
      (code >>> (4 * (((n+1)*a.val+b.val)*n+i.val))) &&& 15
    (∀ a b : Fin (n+1), ∃ r : Fin n, r.val ≠ a.val ∧ r.val ≠ b.val ∧
      ∀ i : Fin n, i.val ≠ a.val → i.val ≠ b.val → i ≠ r →
        ∃ j : Fin n, j.val ≠ a.val ∧ j.val ≠ b.val ∧ i ≠ j ∧
          M.testBit (n*i.val+j.val) = true ∧ rank a b j < rank a b i) →
    IsThreeConnected G := by
  intro G rank ok
  refine ⟨hn,?_⟩
  intro S hs
  obtain ⟨a,b,t⟩ := pair_code S hs
  obtain ⟨r,u,v,f⟩ := ok a b
  have hr : r ∉ S := fun h => ((t r).mp h).elim u v
  apply via_closed ⟨r,hr⟩
  intro p hp x hx y hy px
  have conn (i : Fin n) (hi : i ∉ S) : p i ↔ p r := by
    induction d : rank a b i using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases ri : i=r
      · rw [ri]
      have h := mt (t i).mpr hi
      obtain ⟨j,ja,jb,ij,e,lt⟩ := f i (not_or.mp h).1 (not_or.mp h).2 ri
      have hj : j ∉ S := fun z => ((t j).mp z).elim ja jb
      have g : G.Adj i j := ⟨ij,Or.inl e⟩
      exact Iff.trans ⟨hp i hi j hj g,hp j hj i hi g.symm⟩
        (ih _ (d ▸ lt) j hj rfl)
  exact (conn y hy).mpr ((conn x hx).mp px)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win7 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 7 => (0xf21c68b618aa : ℕ).testBit (7*i.val+j.val) = true)) := by
  apply rank_certificate 7 0xf21c68b618aa 0x2121210012121020212102101210212031021210102131200211320001212100121210002121001012100120310012101001312000113200202121000212102021210200121030203102021010203120020132002101210010121020012102101210210031021010102101200210330021203100120310302031021003102120310212001021303002110200212101001210102021010210101021200102121010213100021130002131200013120020312002101200213030021310002131200121100021132000113200201320021033002110200211300012110002113200 (by decide)
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win8 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 8 => (0x70a2c18c16194926 : ℕ).testBit (8*i.val+j.val) = true)) := by
  apply rank_certificate 8 0x70a2c18c16194926 0x221221100212211020122110320221102210211022120110221320102212210021221200021221100212211000122110020221100210211002120110021320100212210001221200201221100012211020122110300221102010211020120110201320102012210030421200320221100202211030022110320221103200211032020110320320103402210021021200221021100210211020102110320021102210211022100110221020102210210021201200221201100212011020120110320201102210011022120110221300102212010021230400221320100213201020132010320320102210201022130010221320102213400021221000221221000212210020122100340221002210210022120100221340002212210023311000212212000122120030421200210212002120120021230400212210002331100021221200 (by decide)
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win9 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 9 => (0xf082c4a236003a2898a8 : ℕ).testBit (9*i.val+j.val) = true)) := by
  apply rank_certificate 9 0xf082c4a236003a2898a8 0x213121220013121220203121220210121220213031220213101220213120230213121020213121200221321100013121220013121220003121220010121220013041220013101220013120230013121020013121200021321100203121220003121220203121220200121220403041220203101220203120540203121020203121200201321100210121220010121220200121220210121220210031220210101220210120230210121020210121200320441100213031220013041220403041220210031220213031220213001220213030230213031020213031200221021100213101220013101220203101220210101220213001220213101220213100230213101020213101200221301100213120230013120230203120540210120230213030230213100230213120230213120040213120200221320100213121020013121020203121020210121020213031020213101020213120040213121020213121000231321000213121200013121200203121200210121200213031200213101200213120200213121000213121200213331000221321100021321100201321100320441100221021100221301100221320100231321000213331000221321100 (by decide)
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win10 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 10 => (0x7023081a0946124184922144a : ℕ).testBit (10*i.val+j.val) = true)) := by
  apply rank_certificate 10 0x7023081a0946124184922144a 0x2321231210032123121020212312102301231210332023121023210312102321201210232143021023212310102331231400231332410003212312100321231210002123121003012312100320231210042103121003212012100421430210032123101003512314000315324100202123121000212312102021231210200123121030202312102021031210202120121020214302102021231010203123140020133241002301231210030123121020012312102301231210430023121023010312102301201210230143021023012310102301231400430532410033202312100320231210302023121043002312103320231210342003121033202012103420430210332023101043502314002310324100232103121004210312102021031210230103121034200312102321031210232100121023210302102321041010233104140023130241002321201210032120121020212012102301201210332020121023210012102321201210232140021023212010102331201400231340410023214302100421430210202143021023014302103420430210232103021023214002102321430210232144001023314404002313320100232123101003212310102021231010230123101033202310102321041010232120101023214400102321231010233123100023134440002331231400035123140020312314002301231400435023140023310414002331201400233144040023312310002331231400221321300023133241000315324100201332410043053241002310324100231302410023134041002313320100231344400022132130002313324100 (by decide)
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win11 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 11 => (0xf02064428836000d02544484494094 : ℕ).testBit (11*i.val+j.val) = true)) := by
  apply rank_certificate 11 0xf02064428836000d02544484494094 0x223122131300231221313020312213130220122131303240421313022310213130223120131402231240314022312210130233122130302231221310022132121300023122131300231221313000312213130020122131300240521313002410213130023120131400231240314002312210130043122130300231221310002132121300203122131300031221313020312213130200122131305040521313020310213130203120151402031250514020312210130203122130302031221310020132121300220122131300201221313020012213130220122131303200421313022010213130220120131402201240314022012210130230122130302201221310032044121300324042131300240521313050405213130320042131303240421313032400213130324040131403240440314032404210130544052130303240421310022102121300223102131300241021313020310213130220102131303240021313022310213130223100131402231040314022310210130233102130302231021310022130121300223120131400231201314020312015140220120131403240401314022310013140223120131402231200314022312010140233120140402231201310022132041300223124031400231240314020312505140220124031403240440314022310403140223120031402231240314022312500140233125040402231240310022132101300223122101300231221013020312210130220122101303240421013022310210130223120101402231250014022312210130233122100302231221010023132120300233122130300431221303020312213030230122130305440521303023310213030233120140402331250404023312210030233122130302331221300022132121000223122131000231221310020312213100220122131003240421310022310213100223120131002231240310022312210100233122130002231221310021333212000221321213000213212130020132121300320441213002210212130022130121300221320413002213210130023132120300221321210002133321200022132121300 (by decide)
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma win12 : IsThreeConnected (SimpleGraph.fromRel
    (fun i j : Fin 12 => (0x700a20c108c014218140a2050260190a8054 : ℕ).testBit (12*i.val+j.val) = true)) := by
  apply rank_certificate 12 0x700a20c108c014218140a2050260190a8054 0x332221312130032221312130302221312130340221312130332021312130332201312130332440312130332221012130344221302130332221410130332221414030332221312100323212131200032221312130032221312130002221312130040221312130032021312130032201312130032540312130032221012130045221302130032221410130032221414030032221312100023212131200302221312130002221312130302221312130300221312130302021312130302201312130302440312130302221012130304221302130302221410130302221414030302221312100304212131200340221312130040221312130300221312130340221312130540021312130340201312130540540312130340221012130340221302130340221410130340221414030340221312100320212131200332021312130032021312130302021312130540021312130332021312130332001312130332040312130332021012130545021302130332021410130332021414030332021312100323012131200332201312130032201312130302201312130340201312130332001312130332201312130332400312130332201012130344201302130332201410150332201415050332201312100323405131200332440312130032540312130302440312130540540312130332040312130332400312130332440312130332440012130545540302130332450410150332450415050332450312100323210131200332221012130032221012130302221012130340221012130332021012130332201012130332440012130332221012130344221002130332221010130332221014030332221012100344212031200344221302130045221302130304221302130340221302130545021302130344201302130545540302130344221002130344221302130344221400130344221404030344221302100323212101200332221410130032221410130302221410130340221410130332021410130332201410150332450410150332221010130344221400130332221410130332221410030332221410100323212140500332221414030032221414030302221414030340221414030332021414030332201415050332450415050332221014030344221404030332221410030332221414030332221415000323212141000332221312100032221312100302221312100340221312100332021312100332201312100332450312100332221012100344221302100332221410100332221415000332221312100332455211000323212131200023212131200304212131200320212131200323012131200323405131200323210131200344212031200323212101200323212140500323212141000332455211000323212131200 (by decide)
  decide +kernel

lemma count_bits :
    let count := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun u => if u.testBit 0 then 1 else 0)
      (fun i a u => if u = 0 then 0 else
        a (u &&& ((1 <<< (2^i))-1)) + a (u >>> (2^i)))
    ∀ m x, count m x = ((range (2^m)).filter fun i => x.testBit i).card := by
  intro count m
  induction m with
  | zero =>
    intro x
    change (if x.testBit 0 then 1 else 0) = _
    rw [card_filter]
    simp only [pow_zero,sum_range_one]
  | succ m ih =>
    intro x
    by_cases z : x=0
    · subst x
      change (if (0:ℕ) = 0 then (0:ℕ) else _) = _
      simp
    change (if x=0 then 0 else count m (x &&& ((1 <<< (2^m))-1)) +
      count m (x >>> (2^m))) = _
    rw [if_neg z,ih,ih,card_filter,card_filter,card_filter,pow_succ,mul_two,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have l := mem_range.mp hi
      simp only [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        decide_eq_true l,Bool.and_true]
    · apply sum_congr rfl
      intro i hi
      simp only [Nat.testBit_shiftRight]

lemma code_bound :
    let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
    ∀ X m, code X m < 2^m := by
  intro code X m
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    change code X m + (if X m then 2^m else 0) < _
    rw [pow_succ]
    split <;> omega

lemma code_unique :
    let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
    ∀ X Y m, code X m = code Y m → ∀ i < m, X i = Y i := by
  intro code X Y m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro eq i hi
    have a : code X m < 2^m := code_bound X m
    have b : code Y m < 2^m := code_bound Y m
    change code X m + (if X m then 2^m else 0) =
      code Y m + (if Y m then 2^m else 0) at eq
    have e : X m = Y m := by
      cases h : X m <;> cases k : Y m <;> simp [h,k] at eq ⊢ <;> omega
    rw [e] at eq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih (Nat.add_right_cancel eq) _ lt
    · exact e

lemma slot_valid :
    let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
    let slot (j : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => if i=j then (((1:ℕ) <<< (2^i))-1) <<< (2^i)
        else prev ||| (prev <<< (2^i)))
    ∀ X m j, j < m → X j = true → (slot j m).testBit (code X m) = true := by
  intro code slot X m
  induction m with
  | zero => intro j h; omega
  | succ m ih =>
    intro j lt e
    have b : code X m < 2^m := code_bound X m
    change (if m=j then (((1:ℕ) <<< (2^m))-1) <<< (2^m) else
      slot j m ||| (slot j m <<< (2^m))).testBit
        (code X m + if X m then 2^m else 0) = true
    by_cases eq : m=j
    · subst j
      simp [e,Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,b]
    rw [if_neg eq,Nat.testBit_or]
    have a := ih j (by omega) e
    cases t : X m <;> simp [a,Nat.testBit_shiftLeft]

lemma weight_valid :
    let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
    let weight := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun i prev d => if d=0 then prev 0 else prev d ||| (prev (d-1) <<< (2^i)))
    ∀ X m d, ((range m).filter fun i => X i).card ≤ d →
      (weight m d).testBit (code X m) = true := by
  intro code weight X m
  induction m with
  | zero =>
    intro d _
    change (1:ℕ).testBit 0 = true
    decide
  | succ m ih =>
    intro d h
    change (if d=0 then weight m 0 else
        weight m d ||| (weight m (d-1) <<< (2^m))).testBit
      (code X m + if X m then 2^m else 0) = true
    rw [range_add_one,filter_insert] at h
    have ne : m ∉ (range m).filter (fun i => X i) :=
      fun hm => (lt_irrefl _) (mem_range.mp (mem_filter.mp hm).1)
    by_cases v : X m = true
    · rw [if_pos v,card_insert_of_notMem ne] at h
      have u := ih (d-1) (by omega)
      rw [if_neg (by omega : d ≠ 0),if_pos v,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp [u]
    · rw [if_neg v] at h
      rw [if_neg v,add_zero]
      have t := ih d h
      split
      · subst d; exact t
      · rw [Nat.testBit_or,t]; rfl

lemma tree_code_bound {n : ℕ} (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    {m : ℕ} (a b : ℕ → Fin n)
    (inj : ∀ i < m, ∀ j < m, a i = a j → b i = b j → i=j)
    (ord : ∀ i < m, a i < b i) :
    let X (i : ℕ) := decide (T.Adj (a i) (b i))
    ((range m).filter fun i => X i).card ≤ n-1 := by
  intro X
  have t := ht.card_edgeFinset
  rw [Fintype.card_fin] at t
  refine le_trans (card_le_card_of_injOn (t:=T.edgeFinset) (fun i => s(a i,b i)) ?_ ?_)
    (by omega)
  · intro i hi
    exact mem_edgeFinset.mpr (show T.Adj (a i) (b i) from of_decide_eq_true (mem_filter.mp hi).2)
  · intro i hi j hj eq
    have u := mem_range.mp (mem_filter.mp hi).1
    have v := mem_range.mp (mem_filter.mp hj).1
    rcases Sym2.eq_iff.mp eq with ⟨e,f⟩|⟨e,f⟩
    · exact inj i u j v e f
    · have r := ord i u
      rw [e,f] at r
      exact ((ord j v).not_ge r.le).elim

lemma connected_crossing {n : ℕ} {T : SimpleGraph (Fin n)} (h : T.Connected)
    (S : Finset (Fin n)) (a : S.Nonempty) (b : S.card < n) :
    ∃ i ∈ S, ∃ j ∉ S, T.Adj i j := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := spare S b
  by_contra! no
  have P (y) : T.Reachable i y → y ∈ S := by
    intro path
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact u
    | @tail x y _ e ih =>
      by_contra ny
      exact no x ih y ny e
  exact v (P j (h.preconnected _ _))

lemma reach_all {n : ℕ} {T : SimpleGraph (Fin n)} (h : T.Connected)
    (root : Fin n) (B : ℕ → Fin n → Prop) (start : B 0 root)
    (keep : ∀ i x, B i x → B (i+1) x)
    (move : ∀ i x y, T.Adj x y → B i x → B (i+1) y) :
    ∀ x, B (n-1) x := by
  let S (i : ℕ) := univ.filter (B i)
  have mem (i x) : x ∈ S i ↔ B i x := by simp [S]
  have size (i) (hi : i < n) : i < (S i).card := by
    induction i with
    | zero => exact card_pos.mpr ⟨root,(mem 0 _).mpr start⟩
    | succ i ih =>
      have t := ih (by omega)
      have sub : S i ⊆ S (i+1) := by
        intro x hx
        exact (mem _ x).mpr (keep i x ((mem _ x).mp hx))
      by_cases q : (S i).card < n
      · obtain ⟨x,hx,y,hy,e⟩ := connected_crossing h (S i) (card_pos.mp (by omega)) q
        have m := (mem (i+1) y).mpr (move i x y e ((mem i x).mp hx))
        have v := card_lt_card (show S i ⊂ S (i+1) from ⟨sub,fun z => hy (z m)⟩)
        omega
      exact hi.trans_le ((le_of_not_gt q).trans (card_le_card sub))
  intro x
  apply (mem _ _).mp
  by_contra z
  have t := card_lt_univ_of_notMem z
  rw [Fintype.card_fin] at t
  have := size (n-1) (by omega)
  omega

lemma spread_valid (l u : ℕ) (z : ℕ → ℕ) (k : ℕ) :
    let w := Nat.rec (motive := fun _ => ℕ) u (fun i t => t ||| z i)
    (u.testBit k = true ∨ ∃ i < l, (z i).testBit k = true) → (w l).testBit k = true := by
  intro w
  induction l with
  | zero =>
    rintro (h|⟨i,p,_⟩)
    · exact h
    · omega
  | succ l ih =>
    intro h
    change (w l ||| z l).testBit k = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases h with t|⟨i,p,v⟩
    · exact Or.inl (ih (Or.inl t))
    rcases Nat.lt_succ_iff_lt_or_eq.mp p with q|rfl
    · exact Or.inl (ih (Or.inr ⟨i,q,v⟩))
    · exact Or.inr v

lemma track {n : ℕ} [NeZero n] {G T : SimpleGraph (Fin n)} (sub : T ≤ G)
    (ht : T.IsTree) (m : ℕ) (a b : ℕ → Fin n)
    (cover : ∀ i j, G.Adj i j → ∃ k < m, (a k=i ∧ b k=j) ∨ (a k=j ∧ b k=i)) :
    let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
    let slot (j : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => if i=j then (((1:ℕ) <<< (2^i))-1) <<< (2^i)
        else prev ||| (prev <<< (2^i)))
    let spread (m : ℕ) (u : ℕ) (z : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ)
      u (fun i t => t ||| z i) m
    let R := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun i => if i.val=0 then (1 <<< (2^m))-1 else 0)
      (fun _ prev i => spread m (prev i) (fun j =>
        if a j=i then slot j m &&& prev (b j)
        else if b j=i then slot j m &&& prev (a j) else 0))
    let X (i : ℕ) := decide (T.Adj (a i) (b i))
    ∀ v, (R (n-1) v).testBit (code X m) = true := by
  intro code slot spread R X
  let k := code X m
  let B (i : ℕ) (v : Fin n) := (R i v).testBit k = true
  let Z (t : ℕ) (v : Fin n) (j : ℕ) :=
    if a j=v then slot j m &&& R t (b j)
    else if b j=v then slot j m &&& R t (a j) else 0
  have E (t : ℕ) (v : Fin n) : R (t+1) v = spread m (R t v) (Z t v) := rfl
  have start : B 0 0 := by
    change (if (0:Fin n).val=0 then (1 <<< (2^m))-1 else 0).testBit k = true
    rw [if_pos (by simp),Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_bound X m)
  have keep (t : ℕ) (x) (hx : B t x) : B (t+1) x := by
    unfold B
    rw [E]
    exact spread_valid _ _ _ _ (Or.inl hx)
  have move (t : ℕ) (x y) (e : T.Adj x y) (hx : B t x) : B (t+1) y := by
    obtain ⟨j,l,w⟩ := cover x y (sub e)
    have jt : T.Adj (a j) (b j) := by
      rcases w with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
      · exact e
      · exact e.symm
    have tok : (slot j m).testBit k = true := slot_valid X m j l (decide_eq_true jt)
    unfold B at hx ⊢
    rw [E]
    apply spread_valid _ _ _ _
    right
    refine ⟨j,l,?_⟩
    unfold Z
    rcases w with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q,if_neg e.ne,if_pos rfl,Nat.testBit_and,tok,hx]; rfl
    · rw [p,q,if_pos rfl,Nat.testBit_and,tok,hx]; rfl
  exact reach_all ht.connected 0 B start keep move

lemma encoded_sub {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (a b : ℕ → Fin n)
    (cover : ∀ i j, G.Adj i j → ∃ k < m, (a k=i ∧ b k=j) ∨ (a k=j ∧ b k=i)) (A D : SimpleGraph (Fin n)) (sub : A ≤ G)
    (eq : ∀ i < m, decide (A.Adj (a i) (b i)) = decide (D.Adj (a i) (b i))) :
    A ≤ D := by
  intro x y e
  obtain ⟨k,hk,h⟩ := cover x y (sub e)
  have z := eq k hk
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q,decide_eq_true e] at z
    exact of_decide_eq_true z.symm
  · rw [p,q,decide_eq_true e.symm] at z
    exact (show D.Adj y x from of_decide_eq_true z.symm).symm

/-- Parallel upper bound for spanning-tree count. The k-th bit refers
to the subset k of the indexed edges. An injection suffices: every
spanning tree survives the weight and reachability filters. -/
theorem upper (n m : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (a b : ℕ → Fin n)
    (cover : ∀ i j, G.Adj i j → ∃ k < m, (a k=i ∧ b k=j) ∨ (a k=j ∧ b k=i))
    (inj : ∀ i < m, ∀ j < m, a i = a j → b i = b j → i=j)
    (ord : ∀ i < m, a i < b i) :
    let slot (j : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => if i=j then (((1:ℕ) <<< (2^i))-1) <<< (2^i)
        else prev ||| (prev <<< (2^i)))
    let weight := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun i prev d => if d=0 then prev 0 else prev d ||| (prev (d-1) <<< (2^i)))
    let spread (m : ℕ) (u : ℕ) (z : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ)
      u (fun i t => t ||| z i) m
    let R := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun i => if i.val=0 then (1 <<< (2^m))-1 else 0)
      (fun _ prev i => spread m (prev i) (fun j =>
        if a j=i then slot j m &&& prev (b j)
        else if b j=i then slot j m &&& prev (a j) else 0))
    let reduce := Nat.rec (motive := fun _ => ℕ)
      (weight m (n-1)) (fun i z => z &&& R (n-1) (Fin.ofNat n i))
    let count := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun u => if u.testBit 0 then 1 else 0)
      (fun i a u => if u = 0 then 0 else
        a (u &&& ((1 <<< (2^i))-1)) + a (u >>> (2^i)))
    spanTreeCount G ≤ count m (reduce n) := by
  intro slot weight spread R reduce count
  let code (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => prev + if X i then 2^i else 0)
  let X (T : SimpleGraph (Fin n)) (i : ℕ) := decide (T.Adj (a i) (b i))
  let C (T) := code (X T) m
  let V := (range (2^m)).filter fun i => (reduce n).testBit i = true
  have E : count m (reduce n) = V.card := count_bits m (reduce n)
  rw [E,← Set.ncard_coe_finset]
  unfold spanTreeCount
  apply Set.ncard_le_ncard_of_injOn C
  · intro T ht
    obtain ⟨le,t⟩ := ht
    have H (v) : (R (n-1) v).testBit (C T) = true := track le t m a b cover v
    have U (i : ℕ) : (reduce i).testBit (C T) = true := by
      induction i with
      | zero => exact weight_valid (X T) m (n-1) (tree_code_bound T t a b inj ord)
      | succ i ih =>
        change (reduce i &&& R (n-1) (Fin.ofNat n i)).testBit (C T) = true
        rw [Nat.testBit_and,ih,H]
        rfl
    exact mem_filter.mpr ⟨mem_range.mpr (code_bound _ _),U n⟩
  · intro T ht S hs eq
    have u := code_unique (X T) (X S) m eq
    exact le_antisymm (encoded_sub G m a b cover T S ht.1 u)
      (encoded_sub G m a b cover S T hs.1 (fun i hi => (u i hi).symm))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap7 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 7 => (0xf21c68b618aa : ℕ).testBit (7*i.val+j.val) = true)) ≤ 209 := by
  refine le_trans (upper 7 11 _
    (fun i => Fin.ofNat 7 (((0x54322211000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 7 (((0x66664354531:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap8 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 8 => (0x70a2c18c16194926 : ℕ).testBit (8*i.val+j.val) = true)) ≤ 336 := by
  refine le_trans (upper 8 12 _
    (fun i => Fin.ofNat 8 (((0x655432211000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 8 (((0x776744363521:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap9 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 9 => (0xf082c4a236003a2898a8 : ℕ).testBit (9*i.val+j.val) = true)) ≤ 928 := by
  refine le_trans (upper 9 14 _
    (fun i => Fin.ofNat 9 (((0x76544422111000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 9 (((0x88886573632753:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap10 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 10 => (0x7023081a0946124184922144a : ℕ).testBit (10*i.val+j.val) = true)) ≤ 1445 := by
  refine le_trans (upper 10 15 _
    (fun i => Fin.ofNat 10 (((0x876544332211000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 10 (((0x999885657472631:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap11 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 11 => (0xf02064428836000d02544484494094 : ℕ).testBit (11*i.val+j.val) = true)) ≤ 3965 := by
  refine le_trans (upper 11 17 _
    (fun i => Fin.ofNat 11 (((0x98766643322111000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 11 (((0xaaaa8759594853742:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma cap12 : spanTreeCount (SimpleGraph.fromRel
    (fun i j : Fin 12 => (0x700a20c108c014218140a2050260190a8054 : ℕ).testBit (12*i.val+j.val) = true)) ≤ 6000 := by
  refine le_trans (upper 12 18 _
    (fun i => Fin.ofNat 12 (((0xa99876654322111000:ℕ) >>> (4*i)) &&& 15))
    (fun i => Fin.ofNat 12 (((0xbbab887a9543753642:ℕ) >>> (4*i)) &&& 15)) ?_ ?_ ?_) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem examples (n : ℕ) (lo : 6 ≤ n) (hi : n ≤ 11) :
    ∃ J : SimpleGraph (Fin (n+1)), IsThreeConnected J ∧ spanTreeCount J ≤
      (if n=6 then 209 else if n=7 then 336 else if n=8 then 928 else
      if n=9 then 1445 else if n=10 then 3965 else 6000) := by
  interval_cases n
  · exact ⟨_,win7,cap7⟩
  · exact ⟨_,win8,cap8⟩
  · exact ⟨_,win9,cap9⟩
  · exact ⟨_,win10,cap10⟩
  · exact ⟨_,win11,cap11⟩
  · exact ⟨_,win12,cap12⟩

end Parent
end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187 Finset
open scoped Classical

/-! Lower certificates. A bit surviving the filters determines a distinct tree. -/
namespace Certificate

def slot (j : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i prev => if i=j then (((1:ℕ) <<< (2^i))-1) <<< (2^i)
    else prev ||| (prev <<< (2^i)))

def weight := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
  (fun i prev d => if d=0 then prev 0 else prev d ||| (prev (d-1) <<< (2^i)))

def spread (m u : ℕ) (z : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) u (fun i t => t ||| z i) m

theorem readSlot (j m k : ℕ) (hj : j < m) (h : (slot j m).testBit k = true) :
    k < 2^m ∧ k.testBit j = true := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    change (if m=j then (((1:ℕ) <<< (2^m))-1) <<< (2^m)
      else slot j m ||| (slot j m <<< (2^m))).testBit k = true at h
    rw [pow_succ]
    by_cases e : m=j
    · subst j
      rw [if_pos rfl,Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      refine ⟨by omega, ?_⟩
      conv => lhs; arg 1; rw [← Nat.add_sub_of_le h.1]
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h.2]
      rfl
    have lt : j < m := by omega
    rw [if_neg e,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with p|⟨l,p⟩
    · obtain ⟨u,b⟩ := ih k lt p
      exact ⟨by omega,b⟩
    · obtain ⟨u,b⟩ := ih _ lt p
      refine ⟨by omega, ?_⟩
      conv => lhs; arg 1; rw [← Nat.add_sub_of_le l]
      rw [Nat.testBit_two_pow_add_gt lt,b]

theorem readWeight (m d k : ℕ) (h : (weight m d).testBit k = true) :
    k < 2^m ∧ ((range m).filter fun i => k.testBit i).card ≤ d := by
  induction m generalizing d k with
  | zero =>
    change (1 : ℕ).testBit k = true at h
    have z : k = 0 := by
      by_contra hz
      have l : 1 < 2^k := Nat.one_lt_two_pow hz
      simp [Nat.testBit_lt_two_pow l] at h
    simp [z]
  | succ m ih =>
    change (if d=0 then weight m 0 else
      weight m d ||| (weight m (d-1) <<< (2^m))).testBit k = true at h
    rw [pow_succ,range_add_one,filter_insert]
    have low (p : (weight m d).testBit k = true) :
        k < 2^m ∧ ((range m).filter fun i => k.testBit i).card ≤ d := ih d k p
    by_cases l : k < 2^m
    · have p : (weight m d).testBit k = true := by
        split at h
        · subst d; exact h
        · simpa [Nat.testBit_shiftLeft,Nat.not_le.mpr l] using h
      rw [if_neg (by simp [Nat.testBit_lt_two_pow l])]
      exact ⟨by omega,(low p).2⟩
    have nd : d ≠ 0 := by
      intro z
      subst d
      rw [if_pos rfl] at h
      exact l (low h).1
    rw [if_neg nd,Nat.testBit_or,Bool.or_eq_true] at h
    have p := h.resolve_left (fun t => l (low t).1)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at p
    obtain ⟨u,b⟩ := ih (d-1) (k-2^m) p.2
    have he : ((range m).filter fun i => k.testBit i) =
        ((range m).filter fun i => (k-2^m).testBit i) := by
      apply filter_congr
      intro i hi
      have eq := Nat.testBit_two_pow_add_gt (mem_range.mp hi) (k-2^m)
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt l)] at eq
      rw [eq]
    refine ⟨by omega, ?_⟩
    rw [he]
    split
    · exact (card_insert_le _ _).trans (by omega)
    · omega

theorem readSpread (m u : ℕ) (z : ℕ → ℕ) (k : ℕ)
    (h : (spread m u z).testBit k = true) :
    u.testBit k = true ∨ ∃ i < m, (z i).testBit k = true := by
  induction m with
  | zero => exact Or.inl h
  | succ m ih =>
    change (spread m u z ||| z m).testBit k = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with p|p
    · rcases ih p with t|⟨i,l,t⟩
      · exact .inl t
      · exact .inr ⟨i,by omega,t⟩
    · exact .inr ⟨m,by omega,p⟩

variable {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n)

def reach := Nat.rec (motive := fun _ => Fin n → ℕ)
  (fun i => if i.val=0 then (1 <<< (2^m))-1 else 0)
  (fun _ prev i => spread m (prev i) (fun j =>
    if a j=i then slot j m &&& prev (b j)
    else if b j=i then slot j m &&& prev (a j) else 0))

/-- A shorter search can omit trees but cannot add any. The certificate
needs only a lower bound, so we stop once the indicated radii suffice.
The checks below still establish each strict cutoff by kernel reduction. -/
def rounds (n m : ℕ) :=
  if n = 12 then 9
  else if n = 11 ∧ 18 ≤ m then 8
  else if n = 10 ∧ m = 18 then 6
  else n-1

def survivors := Nat.rec (motive := fun _ => ℕ)
  (weight m (n-1)) (fun i z => z &&& reach m a b (rounds n m) (Fin.ofNat n i))

def value :=
  let count := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun u => if u.testBit 0 then 1 else 0)
    (fun i t u => if u = 0 then 0 else
      t (u &&& ((1 <<< (2^i))-1)) + t (u >>> (2^i)))
  count m (survivors m a b n)

omit [NeZero n] in
def model (e : Fin n ≃ Fin n) (k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v =>
    ∃ j < m, k.testBit j = true ∧ e (a j) = u ∧ e (b j) = v

variable (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
  (edges : ∀ i < m, G.Adj (e (a i)) (e (b i)))

include edges in
theorem path (k t : ℕ) (v : Fin n) (h : (reach m a b t v).testBit k = true) :
    (model m a b e k).Reachable (e 0) (e v) := by
  induction t generalizing v with
  | zero =>
    change (if v.val=0 then (1 <<< (2^m))-1 else 0).testBit k = true at h
    split at h
    · rename_i z
      have hv : v = 0 := Fin.ext z
      rw [hv]
    · simp at h
  | succ t ih =>
    let z (j : ℕ) := if a j=v then slot j m &&& reach m a b t (b j)
      else if b j=v then slot j m &&& reach m a b t (a j) else 0
    rcases readSpread m (reach m a b t v) z k h with p|⟨j,hj,p⟩
    · exact ih v p
    dsimp only [z] at p
    have link (s : (slot j m).testBit k = true) :
        (model m a b e k).Adj (e (a j)) (e (b j)) :=
      ⟨(edges j hj).ne, Or.inl ⟨j,hj,(readSlot j m k hj s).2,rfl,rfl⟩⟩
    split at p
    · rename_i va
      rw [Nat.testBit_and,Bool.and_eq_true] at p
      rw [← va]
      exact (ih _ p.2).trans (link p.1).symm.reachable
    split at p
    · rename_i vb
      rw [Nat.testBit_and,Bool.and_eq_true] at p
      rw [← vb]
      exact (ih _ p.2).trans (link p.1).reachable
    · simp at p

theorem readSurvivors (k i : ℕ) (h : (survivors m a b i).testBit k = true) :
    (weight m (n-1)).testBit k = true ∧
    ∀ j < i, (reach m a b (rounds n m) (Fin.ofNat n j)).testBit k = true := by
  induction i with
  | zero => exact ⟨h,fun _ p => by omega⟩
  | succ i ih =>
    change (survivors m a b i &&& reach m a b (rounds n m) (Fin.ofNat n i)).testBit k = true at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨u,w⟩ := ih h.1
    refine ⟨u, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l|rfl
    · exact w j l
    · exact h.2

include edges in
theorem tree (k : ℕ) (h : (survivors m a b n).testBit k = true) :
    model m a b e k ≤ G ∧ (model m a b e k).IsTree := by
  obtain ⟨u,w⟩ := readSurvivors m a b k n h
  have all (v : Fin n) : (model m a b e k).Reachable (e 0) v := by
    obtain ⟨x,rfl⟩ := e.surjective v
    apply path m a b G e edges k (rounds n m) x
    have eq : Fin.ofNat n x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    rw [← eq]
    exact w x.val x.isLt
  have hc : (model m a b e k).Connected :=
    ((model m a b e k).connected_iff_exists_forall_reachable).mpr ⟨e 0,all⟩
  constructor
  · intro i j adj
    rcases adj with ⟨_,⟨s,hs,_,rfl,rfl⟩|⟨s,hs,_,rfl,rfl⟩⟩
    · exact edges s hs
    · exact (edges s hs).symm
  refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  let S := (range m).filter fun j => k.testBit j
  let I := S.image fun j => s(e (a j),e (b j))
  have hs : (model m a b e k).edgeSet ⊆ (I : Set (Sym2 (Fin n))) := by
    intro z
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet]
      rintro ⟨_,⟨j,l,t,rfl,rfl⟩|⟨j,l,t,rfl,rfl⟩⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr l,t⟩,rfl⟩
      · rw [Sym2.eq_swap]
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr l,t⟩,rfl⟩
  have hi : I.card ≤ n-1 := card_image_le.trans (readWeight m (n-1) k u).2
  have hcard := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at hcard
  rw [Nat.card_coe_set_eq,Nat.card_fin]
  have := NeZero.ne n
  omega

include edges in
theorem lower (inj : ∀ i < m, ∀ j < m,
    ((a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j)) → i=j) :
    value m a b ≤ spanTreeCount G := by
  let V := (range (2^m)).filter fun k => (survivors m a b n).testBit k
  have E : value m a b = V.card := Parent.count_bits m (survivors m a b n)
  rw [E,← Set.ncard_coe_finset]
  unfold spanTreeCount
  apply Set.ncard_le_ncard_of_injOn (model m a b e)
  · intro k hk
    exact tree m a b G e edges k (mem_filter.mp hk).2
  · intro k hk l hl eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have read (p : ℕ) : (model m a b e p).Adj (e (a i)) (e (b i)) ↔ p.testBit i = true := by
        constructor
        · rintro ⟨_,⟨j,hj,t,u,v⟩|⟨j,hj,t,u,v⟩⟩
          · rwa [← inj j hj i hi (.inl ⟨e.injective u,e.injective v⟩)]
          · rwa [← inj j hj i hi (.inr ⟨e.injective u,e.injective v⟩)]
        · intro p'
          exact ⟨(edges i hi).ne,.inl ⟨i,hi,p',rfl,rfl⟩⟩
      apply Bool.eq_iff_iff.mpr
      rw [← read,← read,eq]
    · have bnd : (2:ℕ)^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((mem_range.mp (mem_filter.mp hk).1).trans_le bnd),
        Nat.testBit_lt_two_pow ((mem_range.mp (mem_filter.mp hl).1).trans_le bnd)]

theorem finiteLower {r : ℕ} [NeZero r] (A B : Fin r → Fin n)
    (h : ∀ j, G.Adj (e (A j)) (e (B j)))
    (uniq : ∀ i j, ((A i = A j ∧ B i = B j) ∨ (A i = B j ∧ B i = A j)) → i=j) :
    value r (fun i => A (Fin.ofNat r i)) (fun i => B (Fin.ofNat r i)) ≤ spanTreeCount G := by
  refine lower _ _ _ G e (fun _ _ => h _) ?_
  intro i hi j hj eq
  have t := congrArg Fin.val (uniq _ _ eq)
  simpa [Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using t

end Certificate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma split7 (G : SimpleGraph (Fin 7)) (e : Fin 7 ≃ Fin 7)
    (h : ∀ j : Fin 11, G.Adj (e (![0,0,1,1,1,2,2,2,6,6,6] j)) (e (![4,5,3,4,5,3,4,5,0,3,1] j))) :
    209 < spanTreeCount G := by
  have t := Certificate.finiteLower G e ![0,0,1,1,1,2,2,2,6,6,6] ![4,5,3,4,5,3,4,5,0,3,1] h (by decide +kernel)
  have c : Certificate.value 11 (fun i => (![0,0,1,1,1,2,2,2,6,6,6] : Fin 11 → Fin 7) (Fin.ofNat _ i))
      (fun i => (![4,5,3,4,5,3,4,5,0,3,1] : Fin 11 → Fin 7) (Fin.ofNat _ i)) = 231 := by decide +kernel
  rw [c] at t
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma splitR7 (G : SimpleGraph (Fin 7)) (e : Fin 7 ≃ Fin 7)
    (h : ∀ j : Fin 11, G.Adj (e (![0,0,1,1,1,2,2,2,6,6,6] j)) (e (![4,5,3,4,5,3,4,5,0,3,4] j))) :
    209 < spanTreeCount G := by
  have t := Certificate.finiteLower G e ![0,0,1,1,1,2,2,2,6,6,6] ![4,5,3,4,5,3,4,5,0,3,4] h (by decide +kernel)
  have c : Certificate.value 11 (fun i => (![0,0,1,1,1,2,2,2,6,6,6] : Fin 11 → Fin 7) (Fin.ofNat _ i))
      (fun i => (![4,5,3,4,5,3,4,5,0,3,4] : Fin 11 → Fin 7) (Fin.ofNat _ i)) = 231 := by decide +kernel
  rw [c] at t
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
lemma spareSame7 (G : SimpleGraph (Fin 7)) (e : Fin 7 ≃ Fin 7)
    (h : ∀ j : Fin 12, G.Adj (e (![0,0,1,1,1,2,2,2,6,6,6,0] j)) (e (![4,5,3,4,5,3,4,5,0,1,2,3] j))) :
    209 < spanTreeCount G := by
  have t := Certificate.finiteLower G e ![0,0,1,1,1,2,2,2,6,6,6,0] ![4,5,3,4,5,3,4,5,0,1,2,3] h (by decide +kernel)
  have c : Certificate.value 12 (fun i => (![0,0,1,1,1,2,2,2,6,6,6,0] : Fin 12 → Fin 7) (Fin.ofNat _ i))
      (fun i => (![4,5,3,4,5,3,4,5,0,1,2,3] : Fin 12 → Fin 7) (Fin.ofNat _ i)) = 432 := by decide +kernel
  rw [c] at t
  omega

end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open OMA.S_mo_42187 OMA.R_mo_42187_R1 SimpleGraph Finset

section SmallOrder

private abbrev PrV := Fin 3 × Fin 2

private abbrev prGraph : SimpleGraph PrV :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))

private instance : DecidableRel prGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)))

/-- When the branch sets are as numerous as the vertices, every branch is
a singleton and the minor is a spanning copy of the smaller graph. -/
private lemma spanning_minor {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : HasMinor G H)
    (hs : Fintype.card V ≤ Fintype.card W) :
    ∃ e : W ≃ V, ∀ x y, H.Adj x y → G.Adj (e x) (e y) := by
  obtain ⟨f,c,d,t⟩ := h
  choose a ha using fun w => (c w).1
  have ia : Function.Injective a := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (d _ _ hn) (ha i) (he.symm ▸ ha j)
  have ba := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨ia,le_antisymm (Fintype.card_le_of_injective a ia) hs⟩
  have single : ∀ i x, x ∈ f i → x = a i := by
    intro i x hx
    obtain ⟨j,rfl⟩ := ba.2 x
    by_cases h : j = i
    · rw [h]
    exact (Set.disjoint_left.mp (d _ _ h) (ha j) hx).elim
  refine ⟨Equiv.ofBijective a ba, ?_⟩
  intro i j e
  obtain ⟨x,hx,y,hy,adj⟩ := t i j e
  rw [single _ _ hx,single _ _ hy] at adj
  exact adj

/-- Deleting at most two vertices leaves a vertical pair that meets both
triangles. This proves connectivity in arbitrary coordinates. -/
private lemma prism_three {n : ℕ} (hn : 4 ≤ n) (e : Fin n ≃ PrV) :
    IsThreeConnected (prGraph.comap e) := by
  refine ⟨hn,?_⟩
  intro S hS
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image (fun v => (e v).1)).card < (univ : Finset (Fin 3)).card by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (by omega))
  let D := (↑S : Set (Fin n))ᶜ
  let u : Fin 2 → D := fun i => ⟨e.symm (j,i), fun h =>
    hj (mem_image.mpr ⟨_,h,by simp⟩)⟩
  have eu (i) : e (u i).val = (j,i) := e.apply_symm_apply _
  have r (i) : ((prGraph.comap e).induce D).Reachable (u 0) (u i) := by
    by_cases h : (0 : Fin 2) = i
    · rw [h]
    apply SimpleGraph.Adj.reachable
    change prGraph.Adj (e (u 0).val) (e (u i).val)
    rw [eu,eu]
    exact Or.inr ⟨h,rfl⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨u 0,fun x => ?_⟩
  let i := (e x.val).2
  by_cases h : j = (e x.val).1
  · have he : u i = x := Subtype.ext (e.injective (by rw [eu,h]))
    exact he ▸ r i
  refine (r i).trans (SimpleGraph.Adj.reachable ?_)
  change prGraph.Adj (e (u i).val) (e x.val)
  rw [eu]
  exact Or.inl ⟨h,rfl⟩

private lemma no_K33_in_prism {n : ℕ} (e : Fin n ≃ PrV) (hn : n ≤ 6) :
    ¬ HasMinor (prGraph.comap e) K33 := by
  intro h
  obtain ⟨f,hf⟩ := spanning_minor h (by simpa using hn)
  have few : ∀ a b : PrV, a ≠ b →
      (univ.filter fun x => prGraph.Adj a x ∧ prGraph.Adj b x).card ≤ 2 := by
    decide +kernel
  let r : Fin 3 → Fin 6 := fun i => ⟨i.val+3,by omega⟩
  have ri : Function.Injective r := fun _ _ h =>
    Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val 6) h))
  let g : Fin 3 → PrV := fun i => e (f (r i))
  have ig : Function.Injective g := e.injective.comp (f.injective.comp ri)
  have ne : e (f 0) ≠ e (f 1) := fun h => (by decide : (0 : Fin 6) ≠ 1) (f.injective (e.injective h))
  have sub : univ.image g ⊆ univ.filter (fun x =>
      prGraph.Adj (e (f 0)) x ∧ prGraph.Adj (e (f 1)) x) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have t : ∀ j, K33.Adj 0 (r j) ∧ K33.Adj 1 (r j) := by
      simp [K33, SimpleGraph.fromRel, r]
    exact mem_filter.mpr ⟨mem_univ _,hf _ _ (t i).1,hf _ _ (t i).2⟩
  have bad := (card_le_card sub).trans (few _ _ ne)
  rw [card_image_of_injective _ ig, card_univ, Fintype.card_fin] at bad
  contradiction

/-- A minor of order m uses at least m vertices, plus one for each
branch that is not a singleton. -/
private lemma many_singletons {V I : Type} [Fintype V] [Fintype I]
    (f : I → Set V) (c : ∀ i, (f i).Nonempty) (d : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ a : I → V, Function.Injective a ∧ (∀ i, a i ∈ f i) ∧ ∃ B : Finset I,
      Fintype.card I + B.card ≤ Fintype.card V ∧ ∀ i ∉ B, ∀ x ∈ f i, x = a i := by
  classical
  choose a ha using c
  have inj : ∀ g : I → V, (∀ i, g i ∈ f i) → Function.Injective g := by
    intro g hg i j eq
    by_contra n
    exact Set.disjoint_left.mp (d _ _ n) (hg i) (eq.symm ▸ hg j)
  let B := univ.filter fun i => ∃ y ∈ f i, y ≠ a i
  have he : ∀ i, ∃ y ∈ f i, i ∈ B → y ≠ a i := by
    intro i
    by_cases h : i ∈ B
    · obtain ⟨y,hy,ny⟩ := (mem_filter.mp h).2
      exact ⟨y,hy,fun _ => ny⟩
    exact ⟨_,ha i,fun h' => (h h').elim⟩
  choose b hb nb using he
  have hd : Disjoint (univ.image a) (B.image b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx'
    by_cases h : i = j
    · subst j
      exact nb _ hj eq
    exact Set.disjoint_left.mp (d _ _ h) (ha i) (eq ▸ hb j)
  refine ⟨a,inj _ ha,ha,B,?_,?_⟩
  · have h := card_le_univ (univ.image a ∪ B.image b)
    rw [card_union_of_disjoint hd,card_image_of_injective _ (inj _ ha),
      card_image_of_injective _ (inj _ hb),card_univ] at h
    exact h
  · intro i hi x hx
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,x,hx,h⟩)

/-- Two singleton branches in a K₅ minor violate edge-minimality.
Upon removing at most two vertices, one of the other three branches
still connects the endpoints of the omitted edge. -/
lemma no_five_small {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) (hn : n ≤ 8) :
    ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) := by
  classical
  rintro ⟨f,c,d,t⟩
  obtain ⟨a,ia,ha,B,hB,sing⟩ := many_singletons f (fun i => (c i).1) d
  rw [Fintype.card_fin,Fintype.card_fin] at hB
  have big : 1 < Bᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp big
  have edge : ∀ k ∉ B, ∀ l, k ≠ l → ∃ z ∈ f l, G.Adj (a k) z := by
    intro k hk l h
    obtain ⟨x,hx,y,hy,e⟩ := t k l ((top_adj k l).mpr h)
    rw [sing _ hk _ hx] at e
    exact ⟨y,hy,e⟩
  obtain ⟨b,hb,e⟩ := edge i (mem_compl.mp hi) j hij
  rw [sing _ (mem_compl.mp hj) _ hb] at e
  let K := G.deleteEdges {s(a i,a j)}
  have lt : K < G := by
    refine ⟨fun _ _ h => (deleteEdges_adj.mp h).1, ?_⟩
    intro h
    exact (deleteEdges_adj.mp (h (a i) (a j) e)).2 rfl
  apply hm K lt
  refine ⟨h3.1,?_⟩
  intro S hS
  let D := (↑S : Set (Fin n))ᶜ
  have good : ∃ k, k ≠ i ∧ k ≠ j ∧ f k ⊆ D := by
    by_contra hn'
    let I := ({i,j} : Finset (Fin 5))ᶜ
    have h : ∀ k : I, ∃ x ∈ f k.val, x ∈ S := by
      intro k
      have hv := k.property
      simp only [I,mem_compl,mem_insert,mem_singleton,not_or] at hv
      by_contra bad
      exact hn' ⟨k,hv.1,hv.2,fun x hx hSx => bad ⟨x,hx,hSx⟩⟩
    choose w hw hwS using h
    have iw : Function.Injective w := by
      intro k l eq
      by_contra ne
      exact Set.disjoint_left.mp (d k l (fun e => ne (Subtype.ext e))) (hw k) (eq.symm ▸ hw l)
    have bd : (univ.image w).card ≤ S.card := card_le_card (by
      intro y hy
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact hwS k)
    rw [card_image_of_injective _ iw,card_univ,Fintype.card_coe] at bd
    have hi' : I.card = 3 := by simp [I,card_compl,hij]
    omega
  obtain ⟨k,ki,kj,sub⟩ := good
  have keep : ∀ z ∈ f k, ∀ x, G.Adj x z → K.Adj x z := by
    intro z hz x adj
    have ni : z ≠ a i := fun he => Set.disjoint_left.mp (d _ _ ki) hz (he.symm ▸ ha i)
    have nj : z ≠ a j := fun he => Set.disjoint_left.mp (d _ _ kj) hz (he.symm ▸ ha j)
    apply deleteEdges_adj.mpr
    exact ⟨adj,by simp [ni,nj]⟩
  have detour : ∀ (u v : D), u.val = a i → v.val = a j → (K.induce D).Reachable u v := by
    intro u v hu hv
    obtain ⟨x,hx,ex⟩ := edge i (mem_compl.mp hi) k ki.symm
    obtain ⟨y,hy,ey⟩ := edge j (mem_compl.mp hj) k kj.symm
    rw [← hu] at ex
    rw [← hv] at ey
    let inc : G.induce (f k) →g K.induce D :=
      ⟨fun z => ⟨z.val,sub z.property⟩,fun {p q} e => keep _ q.property _ e⟩
    have ux : (K.induce D).Adj u ⟨x,sub hx⟩ := keep _ hx _ ex
    have vy : (K.induce D).Adj v ⟨y,sub hy⟩ := keep _ hy _ ey
    have path := ((c k).2.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map inc
    exact (ux.reachable.trans path).trans vy.reachable.symm
  have conn := h3.2 S hS
  let : Nonempty D := conn.nonempty
  refine ⟨fun x y => ?_⟩
  have path : (G.induce D).Reachable x y := conn x y
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact Reachable.rfl
  | @tail u v _ uv ih =>
    apply ih.trans
    by_cases h : s(u.val,v.val) = s(a i,a j)
    · rcases Sym2.eq_iff.mp h with h | h
      · exact detour _ _ h.1 h.2
      · exact (detour _ _ h.2 h.1).symm
    exact SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨uv,h⟩)

/-- With at most six vertices the prism minor is spanning. Minimality then
forces equality with the prism, which has neither forbidden minor. -/
lemma small_excluded {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) (hnp : ¬ IsPlanar G)
    (hp : HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)))) :
    7 ≤ n := by
  by_contra! h
  have hn : n ≤ 6 := by omega
  obtain ⟨e,he⟩ := spanning_minor hp (by simpa [Fintype.card_prod] using hn)
  have le : prGraph.comap e.symm ≤ G := by
    intro x y hxy
    simpa using he (e.symm x) (e.symm y) hxy
  have eq := le.eq_or_lt.resolve_right (fun h => hm _ h (prism_three h3.1 e.symm))
  apply hnp
  refine ⟨no_five_small G h3 hm (by omega), ?_⟩
  rw [← eq]
  exact no_K33_in_prism e.symm hn

end SmallOrder
section SevenVertices
open scoped Classical

private structure Seven where
  l : Fin 3 → Fin 7
  r : Fin 3 → Fin 7
  z : Fin 7
  il : Function.Injective l
  ir : Function.Injective r
  sep : ∀ i j, l i ≠ r j
  zl : ∀ i, z ≠ l i
  zr : ∀ j, z ≠ r j

private def Seven.flip (T : Seven) : Seven where
  l := T.r
  r := T.l
  z := T.z
  il := T.ir
  ir := T.il
  sep i j := (T.sep j i).symm
  zl := T.zr
  zr := T.zl

private def Seven.perm (T : Seven) (p q : Equiv.Perm (Fin 3)) : Seven where
  l := fun i => T.l (p i)
  r := fun j => T.r (q j)
  z := T.z
  il := T.il.comp p.injective
  ir := T.ir.comp q.injective
  sep i j := T.sep (p i) (q j)
  zl i := T.zl (p i)
  zr j := T.zr (q j)

private def Seven.fn (T : Seven) : Fin 7 → Fin 7 :=
  ![T.l 0,T.l 1,T.l 2,T.r 0,T.r 1,T.r 2,T.z]

private noncomputable def Seven.e (T : Seven) : Equiv.Perm (Fin 7) := by
  refine Equiv.ofBijective T.fn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩)
  have u (i j) := (T.sep i j).symm
  have v (i) := (T.zl i).symm
  have w (j) := (T.zr j).symm
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [fn, T.il.eq_iff,T.ir.eq_iff,T.sep,T.zl,T.zr,u,v,w] at h ⊢

private lemma Seven.cover (T : Seven) (y : Fin 7) :
    (∃ i, y = T.l i) ∨ (∃ j, y = T.r j) ∨ y = T.z := by
  obtain ⟨i,rfl⟩ := T.e.surjective y
  fin_cases i
  · exact .inl ⟨0,rfl⟩
  · exact .inl ⟨1,rfl⟩
  · exact .inl ⟨2,rfl⟩
  · exact .inr (.inl ⟨0,rfl⟩)
  · exact .inr (.inl ⟨1,rfl⟩)
  · exact .inr (.inl ⟨2,rfl⟩)
  · exact .inr (.inr rfl)

private lemma perm_two (i k : Fin 3) (n : i ≠ k) :
    ∃ p : Equiv.Perm (Fin 3), p 0 = i ∧ p 1 = k := by
  let t := Equiv.swap 0 i
  have hn : t.symm k ≠ 0 := fun eq => n (by
    rw [← t.apply_symm_apply k,eq]
    simp [t])
  refine ⟨(Equiv.swap 1 (t.symm k)).trans t, ?_, by simp⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) hn.symm]
  simp [t]

private lemma all_on_one_side (G : SimpleGraph (Fin 7)) (T : Seven)
    (deg : ∀ v, 3 ≤ G.degree v) (hr : ¬ ∃ j, G.Adj T.z (T.r j)) :
    ∀ i, G.Adj T.z (T.l i) := by
  have sub : G.neighborFinset T.z ⊆ univ.image T.l := by
    intro y hy
    have ey := (mem_neighborFinset G T.z y).mp hy
    rcases T.cover y with ⟨i,rfl⟩ | ⟨j,rfl⟩ | rfl
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · exact (hr ⟨j,ey⟩).elim
    · exact (ey.ne rfl).elim
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ T.il,card_univ,Fintype.card_fin,card_neighborFinset_eq_degree]
    exact deg T.z)
  intro i
  exact (mem_neighborFinset G T.z _).mp (eq.symm ▸ (mem_image.mpr ⟨i,mem_univ _,rfl⟩ :
    T.l i ∈ univ.image T.l))

private lemma mixed_seven (G : SimpleGraph (Fin 7)) (T : Seven)
    (deg : ∀ v, 3 ≤ G.degree v) (i j : Fin 3)
    (cross : ∀ a b, a ≠ i ∨ b ≠ j → G.Adj (T.l a) (T.r b))
    (hl : G.Adj T.z (T.l i)) (hr : G.Adj T.z (T.r j)) : 209 < spanTreeCount G := by
  have ord : ({T.l i,T.r j} : Finset (Fin 7)).card < (G.neighborFinset T.z).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by simp [T.sep]) (deg _)
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card ord
  have ew := (mem_neighborFinset _ _ _).mp hw
  simp only [mem_insert,mem_singleton,not_or] at nw
  have align (p q : Equiv.Perm (Fin 3)) (hp : p 0 = i) (hq : q 0 = j) :
      (∀ a b, a ≠ 0 ∨ b ≠ 0 → G.Adj ((T.perm p q).l a) ((T.perm p q).r b)) ∧
      G.Adj T.z ((T.perm p q).l 0) ∧ G.Adj T.z ((T.perm p q).r 0) := by
    refine ⟨fun a b h => cross _ _ ?_, ?_, ?_⟩
    · simpa only [← hp,← hq,p.injective.ne_iff,q.injective.ne_iff] using h
    · simpa [Seven.perm,hp] using hl
    · simpa [Seven.perm,hq] using hr
  rcases T.cover w with ⟨k,rfl⟩ | ⟨k,rfl⟩ | rfl
  · obtain ⟨p,hp,hk⟩ := perm_two i k (fun e => nw.1 (congrArg T.l e.symm))
    let q := Equiv.swap 0 j
    obtain ⟨a,b,c⟩ := align p q hp (by simp [q])
    have d : G.Adj T.z ((T.perm p q).l 1) := by simpa [Seven.perm,hk] using ew
    apply split7 G (T.perm p q).e
    intro x
    fin_cases x
    · exact a 0 1 (by decide)
    · exact a 0 2 (by decide)
    · exact a 1 0 (by decide)
    · exact a 1 1 (by decide)
    · exact a 1 2 (by decide)
    · exact a 2 0 (by decide)
    · exact a 2 1 (by decide)
    · exact a 2 2 (by decide)
    · exact b
    · exact c
    · exact d
  · obtain ⟨q,hq,hk⟩ := perm_two j k (fun e => nw.2 (congrArg T.r e.symm))
    let p := Equiv.swap 0 i
    obtain ⟨a,b,c⟩ := align p q (by simp [p]) hq
    have d : G.Adj T.z ((T.perm p q).r 1) := by simpa [Seven.perm,hk] using ew
    apply splitR7 G (T.perm p q).e
    intro x
    fin_cases x
    · exact a 0 1 (by decide)
    · exact a 0 2 (by decide)
    · exact a 1 0 (by decide)
    · exact a 1 1 (by decide)
    · exact a 1 2 (by decide)
    · exact a 2 0 (by decide)
    · exact a 2 1 (by decide)
    · exact a 2 2 (by decide)
    · exact b
    · exact c
    · exact d
  · exact (ew.ne rfl).elim

private lemma same_seven (G : SimpleGraph (Fin 7)) (T : Seven)
    (deg : ∀ v, 3 ≤ G.degree v) (hr : ¬ ∃ j, G.Adj T.z (T.r j))
    (cross : ∀ a b, G.Adj (T.l a) (T.r b)) : 209 < spanTreeCount G := by
  have d := all_on_one_side G T deg hr
  apply spareSame7 G T.e
  intro x
  fin_cases x
  · exact cross 0 1
  · exact cross 0 2
  · exact cross 1 0
  · exact cross 1 1
  · exact cross 1 2
  · exact cross 2 0
  · exact cross 2 1
  · exact cross 2 2
  · exact d 0
  · exact d 1
  · exact d 2
  · exact cross 0 0

private lemma full_seven (G : SimpleGraph (Fin 7)) (T : Seven)
    (deg : ∀ v, 3 ≤ G.degree v)
    (cross : ∀ a b, G.Adj (T.l a) (T.r b)) : 209 < spanTreeCount G := by
  by_cases hl : ∃ i, G.Adj T.z (T.l i)
  · by_cases hr : ∃ j, G.Adj T.z (T.r j)
    · obtain ⟨i,hi⟩ := hl
      obtain ⟨j,hj⟩ := hr
      exact mixed_seven G T deg i j (fun a b _ => cross a b) hi hj
    exact same_seven G T deg hr cross
  exact same_seven G T.flip deg hl (fun a b => (cross b a).symm)

private lemma reorder_K33 (i : Fin 6) :
    ∃ l r : Fin 3 → Fin 6, l 0 = i ∧ Function.Injective l ∧ Function.Injective r ∧
      (∀ x y, l x ≠ r y) ∧ ∀ x y, K33.Adj (l x) (r y) := by
  let l : Fin 6 → Fin 3 → Fin 6 := ![![0,1,2],![1,0,2],![2,0,1],![3,4,5],![4,3,5],![5,3,4]]
  let r : Fin 6 → Fin 3 → Fin 6 := ![![3,4,5],![3,4,5],![3,4,5],![0,1,2],![0,1,2],![0,1,2]]
  have H : ∀ a, l a 0 = a ∧ (∀ x y, l a x = l a y → x = y) ∧
      (∀ x y, r a x = r a y → x = y) ∧ (∀ x y, l a x ≠ r a y) ∧
      ∀ x y, K33.Adj (l a x) (r a y) := by
    simp only [K33, SimpleGraph.fromRel]
    decide +kernel +revert
  obtain ⟨h0,hl,hr,sep,adj⟩ := H i
  exact ⟨l i,r i,h0,fun {_ _} => hl _ _,fun {_ _} => hr _ _,sep,adj⟩

private lemma branch_repeats (f : Fin 6 → Set (Fin 7))
    (d : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (a : Fin 6 → Fin 7) (ia : Function.Injective a) (ha : ∀ i, a i ∈ f i)
    (i : Fin 6) (x : Fin 3 → Fin 7) (hx : ∀ j, x j ∈ f i) :
    ∃ v ∈ f i, ∃ j : Fin 3, ∀ k ≠ j, x k = v := by
  have noninj : ¬ Function.Injective x := by
    intro inj
    have h : Disjoint (univ.image x) ((univ.erase i).image a) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      obtain ⟨l,hl,eq⟩ := mem_image.mp hy'
      exact Set.disjoint_left.mp (d _ _ (mem_erase.mp hl).1) (ha l) (eq.symm ▸ hx k)
    have b := card_le_univ (univ.image x ∪ (univ.erase i).image a)
    rw [card_union_of_disjoint h,card_image_of_injective _ inj,card_image_of_injective _ ia,
      card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin] at b
    contradiction
  by_cases e01 : x 0 = x 1
  · refine ⟨_,hx 0,2,?_⟩
    intro k hk
    fin_cases k
    · rfl
    · exact e01.symm
    · exact (hk rfl).elim
  by_cases e02 : x 0 = x 2
  · refine ⟨_,hx 0,1,?_⟩
    intro k hk
    fin_cases k
    · rfl
    · exact (hk rfl).elim
    · exact e02.symm
  by_cases e12 : x 1 = x 2
  · refine ⟨_,hx 1,0,?_⟩
    intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · rfl
    · exact e12.symm
  apply (noninj ?_).elim
  intro p q h
  fin_cases p <;> fin_cases q
  · rfl
  · exact (e01 h).elim
  · exact (e02 h).elim
  · exact (e01 h.symm).elim
  · rfl
  · exact (e12 h).elim
  · exact (e02 h.symm).elim
  · exact (e12 h.symm).elim
  · rfl

/-- A K₃,₃ minor on seven vertices can have at most one nonsingleton
branch. Two of its three incident edges meet the same vertex. The
remaining edge is direct or goes through the seventh vertex. -/
lemma seven_lower (G : SimpleGraph (Fin 7)) (h3 : IsThreeConnected G)
    (hm : ∀ H : SimpleGraph (Fin 7), H < G → ¬ IsThreeConnected H) (hnp : ¬ IsPlanar G) :
    209 < spanTreeCount G := by
  have hk : HasMinor G K33 := by
    by_contra ht
    exact hnp ⟨no_five_small G h3 hm (by decide),ht⟩
  obtain ⟨f,c,d,t⟩ := hk
  obtain ⟨a,ia,ha,B,hB,sing⟩ := many_singletons f (fun k => (c k).1) d
  rw [Fintype.card_fin,Fintype.card_fin] at hB
  obtain ⟨i,hi⟩ : ∃ i, ∀ k : Fin 6, k ≠ i → k ∉ B := by
    by_cases ne : B.Nonempty
    · obtain ⟨i,hi⟩ := ne
      exact ⟨i,fun k h hk => h (card_le_one_iff.mp (by omega : B.card ≤ 1) hk hi)⟩
    exact ⟨0,fun k _ hk => ne ⟨k,hk⟩⟩
  obtain ⟨L,R,h0,iL,iR,sep,adj⟩ := reorder_K33 i
  have nr (k) : R k ≠ i := h0 ▸ (sep 0 k).symm
  let r := fun k => a (R k)
  have cross (b k) : ∃ y ∈ f (L b), G.Adj y (r k) := by
    obtain ⟨y,hy,w,hw,e⟩ := t _ _ (adj b k)
    rw [sing _ (hi _ (nr k)) _ hw] at e
    exact ⟨y,hy,e⟩
  have from_i (k) : ∃ y ∈ f i, G.Adj y (r k) := h0 ▸ cross 0 k
  choose x hx ex using from_i
  obtain ⟨v,hv,j,rep⟩ := branch_repeats f d a ia ha i x hx
  let l := fun b : Fin 3 => if b = 0 then v else a (L b)
  have hl (b) : l b ∈ f (L b) := by
    by_cases h : b = 0
    · simpa [l,h,h0] using hv
    simpa [l,h] using ha (L b)
  have il : Function.Injective l := by
    intro b b' eq
    by_contra ne
    exact Set.disjoint_left.mp (d _ _ (iL.ne ne)) (hl b) (eq.symm ▸ hl b')
  have lr (b k) : l b ≠ r k := fun eq =>
    Set.disjoint_left.mp (d _ _ (sep b k)) (hl b) (eq.symm ▸ ha (R k))
  have bd : (univ.image l ∪ univ.image r).card < (univ : Finset (Fin 7)).card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [card_image_of_injective _ il,card_image_of_injective _ (show Function.Injective r from ia.comp iR),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    decide
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card bd
  let T : Seven := ⟨l,r,z,il,ia.comp iR,lr,
    fun b eq => hz (mem_union.mpr (.inl (mem_image.mpr ⟨b,mem_univ _,eq.symm⟩))),
    fun k eq => hz (mem_union.mpr (.inr (mem_image.mpr ⟨k,mem_univ _,eq.symm⟩)))⟩
  have l0 : T.l 0 = v := rfl
  have apart (b k) (h : b ≠ 0 ∨ k ≠ j) : G.Adj (T.l b) (T.r k) := by
    by_cases hb : b = 0
    · subst b
      rw [l0,← rep k (h.resolve_left (not_not.mpr rfl))]
      exact ex k
    obtain ⟨y,hy,e⟩ := cross b k
    have nL : L b ≠ i := h0 ▸ iL.ne hb
    rw [sing _ (hi _ nL) _ hy] at e
    change G.Adj (l b) (r k)
    simpa [l,hb] using e
  by_cases direct : G.Adj v (r j)
  · apply full_seven G T (Parent.min_degree h3)
    intro b k
    by_cases he : b = 0 ∧ k = j
    · rw [he.1,he.2,l0]
      exact direct
    exact apart b k (not_and_or.mp he)
  have uniq : ∀ y ∈ f i, y ≠ v → y = T.z := by
    intro y hy ne
    rcases T.cover y with ⟨b,eq⟩ | ⟨k,eq⟩ | eq
    · have hb : b ≠ 0 := fun e => ne (by rw [eq,e,l0])
      have nL : L b ≠ i := h0 ▸ iL.ne hb
      exact (Set.disjoint_left.mp (d _ _ nL) (hl b) (show T.l b ∈ f i from eq ▸ hy)).elim
    · exact (Set.disjoint_left.mp (d _ _ (nr k)) (ha (R k)) (show T.r k ∈ f i from eq ▸ hy)).elim
    · exact eq
  have ne : x j ≠ v := fun eq => direct (eq ▸ ex j)
  have rz := ex j
  rw [uniq _ (hx j) ne] at rz
  obtain ⟨u,_,w,hw,e,hu,nw⟩ := Parent.open_edge (c i).2 (fun y => y = v)
    hv (hx j) rfl ne
  rw [hu,uniq _ hw nw] at e
  exact mixed_seven G T (Parent.min_degree h3) 0 j apart (l0.symm ▸ e.symm) rz

end SevenVertices
end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187 Finset
open scoped Classical

namespace Generation

/-- Keep N \ S on the first vertex. Move S to the second vertex, adding
only enough neighbors to bring its external degree up to two. -/
def Move {V : Type} [DecidableEq V] (N A B : Finset V) : Prop :=
  ∃ S ⊆ N, 2 * S.card ≤ N.card ∧ A = N \ S ∧ S ⊆ B ∧ B.card = max 2 S.card

lemma move_of_large {V : Type} [DecidableEq V] (N A B : Finset V)
    (cover : N ⊆ A ∪ B) (sub : A ⊆ N) (lb : 2 ≤ B.card) (le : B.card ≤ A.card)
    (excl : 3 ≤ B.card → B ⊆ N \ A) :
    Move N A B := by
  have s : N \ A ⊆ B := by
    intro v hv
    obtain ⟨l,k⟩ := mem_sdiff.mp hv
    exact (mem_union.mp (cover l)).resolve_left k
  have le' := card_le_card s
  have eq := card_sdiff_add_card_eq_card sub
  refine ⟨N \ A,sdiff_subset,by omega,?_,s,?_⟩
  · ext v
    simp only [mem_sdiff]
    exact ⟨fun t => ⟨sub t,fun h => h.2 t⟩,fun t => by_contra fun h => t.2 ⟨t.1,h⟩⟩
  · by_cases big : 3 ≤ B.card
    · have := card_le_card (excl big)
      omega
    · omega

theorem orient {V : Type} [DecidableEq V] (N A B : Finset V)
    (hn : 3 ≤ N.card) (a : 2 ≤ A.card) (b : 2 ≤ B.card)
    (cov : N ⊆ A ∪ B)
    (ax : 3 ≤ A.card → A ⊆ N \ B) (bx : 3 ≤ B.card → B ⊆ N \ A) :
    Move N A B ∨ Move N B A := by
  have rev : N ⊆ B ∪ A := by rwa [union_comm]
  by_cases ab : A.card < B.card
  · exact .inr (move_of_large N B A rev ((bx (by omega)).trans sdiff_subset) a ab.le ax)
  by_cases ba : B.card < A.card
  · exact .inl (move_of_large N A B cov ((ax (by omega)).trans sdiff_subset) b ba.le bx)
  by_cases ha : A ⊆ N
  · exact .inl (move_of_large N A B cov ha b (by omega) bx)
  have small : A.card = 2 := by
    by_contra h
    exact ha ((ax (by omega)).trans sdiff_subset)
  have hb : B ⊆ N := by
    by_contra h
    have sa : (N ∩ A).card < A.card := by
      by_contra! z
      exact ha ((eq_of_subset_of_card_le inter_subset_right z) ▸
        (show N ∩ A ⊆ N from inter_subset_left))
    have sb : (N ∩ B).card < B.card := by
      by_contra! z
      exact h ((eq_of_subset_of_card_le inter_subset_right z) ▸
        (show N ∩ B ⊆ N from inter_subset_left))
    have z : N ⊆ (N ∩ A) ∪ (N ∩ B) := by
      intro v hv
      rcases mem_union.mp (cov hv) with l|r
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hv,l⟩))
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hv,r⟩))
    have := (card_le_card z).trans (card_union_le _ _)
    omega
  exact .inr (move_of_large N B A rev hb a (by omega) ax)

noncomputable def outside {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :=
  (G.neighborFinset x).erase y

lemma outside_card {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} (e : G.Adj x y) :
    (outside G x y).card = G.degree x - 1 := by
  unfold outside
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr e),card_neighborFinset_eq_degree]

lemma outside_mem {n : ℕ} {G : SimpleGraph (Fin n)} {x y a : Fin n} :
    a ∈ outside G x y ↔ a ≠ y ∧ G.Adj x a := by
  simp [outside]

/-- Up to interchanging the split endpoints this is precisely a local
construction using a subset of at most half the parent neighborhood. -/
def Child {n : ℕ} (P : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (n+1))) : Prop :=
  ∃ x y, G.Adj x y ∧
    let H := P.map y.succAboveEmb
    let N := H.neighborFinset x
    let A := outside G x y
    let B := outside G y x
    (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → (G.Adj a b ↔ H.Adj a b)) ∧
    (Move N A B ∨ Move N B A)

theorem has_parent {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin (n+1)))
    (h : IsThreeConnected G) (mi : ∀ J, J < G → ¬ IsThreeConnected J) :
    ∃ P : SimpleGraph (Fin n), IsThreeConnected P ∧
    (∀ J, J < P → ¬ IsThreeConnected J) ∧ Child P G := by
  obtain ⟨x,y,xy,P,p,q,sub,old,u,v⟩ := Parent.smaller_parent hn G h mi
  let H := P.map y.succAboveEmb
  let N := H.neighborFinset x
  let A := outside G x y
  let B := outside G y x
  let f (z : Fin (n+1)) := if z=y then x else z
  have unique {a i} (ax : a ≠ x) (e : f i = a) : i = a := by
    unfold f at e
    split at e
    · exact (ax e.symm).elim
    · exact e
  have large : 3 ≤ N.card := by
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq xy.ne
    have ie : y.succAboveEmb i = x := hi
    refine (Parent.min_degree p i).trans ?_
    rw [← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn y.succAboveEmb _ y.succAboveEmb.injective.injOn
    intro j hj
    change y.succAboveEmb j ∈ H.neighborFinset x
    rw [mem_neighborFinset,← ie]
    exact map_adj_apply.mpr ((mem_neighborFinset _ _ _).mp hj)
  have cov : N ⊆ A ∪ B := by
    intro a ha
    have ed : H.Adj x a := (mem_neighborFinset _ _ _).mp ha
    have ay : a ≠ y := by
      obtain ⟨i,j,_,_,hj⟩ := (SimpleGraph.map_adj y.succAboveEmb P x a).mp ed
      exact hj ▸ Fin.succAbove_ne y j
    obtain ⟨_,i,j,ej,hi,hj⟩ := sub ed
    have ja := unique ed.ne.symm hj
    subst j
    apply mem_union.mpr
    by_cases t : i=y
    · subst i
      exact Or.inr (outside_mem.mpr ⟨ed.ne.symm,ej⟩)
    · simp only [if_neg t] at hi
      subst i
      exact Or.inl (outside_mem.mpr ⟨ay,ej⟩)
  refine ⟨P,p,q,x,y,xy,?_,?_⟩
  · intro a b ax ay bx by'
    refine ⟨old a b ax ay bx by',fun e => ?_⟩
    obtain ⟨_,i,j,ij,t,w⟩ := sub e
    rw [unique ax t,unique bx w] at ij
    exact ij
  · apply orient N A B large
    · rw [show A.card = G.degree x - 1 from outside_card xy]
      have := Parent.min_degree h x
      omega
    · rw [show B.card = G.degree y - 1 from outside_card xy.symm]
      have := Parent.min_degree h y
      omega
    · exact cov
    · intro d a ha
      rw [show A.card = G.degree x - 1 from outside_card xy] at d
      obtain ⟨ay,xa⟩ := outside_mem.mp ha
      obtain ⟨l,r⟩ := u (by omega) a xa.ne.symm ay xa
      exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr l,fun t => r (outside_mem.mp t).2⟩
    · intro d a ha
      rw [show B.card = G.degree y - 1 from outside_card xy.symm] at d
      obtain ⟨ax,ya⟩ := outside_mem.mp ha
      obtain ⟨l,r⟩ := v (by omega) a ax ya.ne.symm ya
      exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr l,fun t => r (outside_mem.mp t).2⟩

/-- A genuine induction principle over exactly the three split types.
The closure test needs to handle only children surviving the minimality test. -/
theorem complete (C : ∀ n, SimpleGraph (Fin n) → Prop) (base : C 4 ⊤)
    (step : ∀ n, 4 ≤ n → n < 12 → ∀ P : SimpleGraph (Fin n), C n P →
      ∀ G : SimpleGraph (Fin (n+1)), Child P G → IsThreeConnected G →
      (∀ J, J < G → ¬ IsThreeConnected J) → C (n+1) G)
    (n : ℕ) (bound : n ≤ 12) (G : SimpleGraph (Fin n)) (h : IsThreeConnected G)
    (mi : ∀ J, J < G → ¬ IsThreeConnected J) : C n G := by
  have low := h.1
  induction n,low using Nat.le_induction with
  | base => rwa [Parent.four_complete G h]
  | succ n hn ih =>
    obtain ⟨P,p,q,r⟩ := has_parent hn G h mi
    exact step n hn bound P (ih (by omega) P p q) G r h mi

end Generation
end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2.Certificate
open SimpleGraph OMA.S_mo_42187 Finset

/-! Read every 16th bit in parallel. Since 2^16 ≡ 1 mod 65535,
taking a remainder never overestimates the number of set bits in a lane. -/
def stripe := Nat.rec (motive := fun _ => ℕ) 1
  (fun i v => if i < 4 then v else v ||| (v <<< (2^i)))

theorem stripe_ok (m k : ℕ) (h : (stripe m).testBit k = true) : 16 ∣ k := by
  induction m generalizing k with
  | zero =>
    change (1 : ℕ).testBit k = true at h
    by_cases z : k = 0
    · simp [z]
    · have l : 1 < 2^k := Nat.one_lt_two_pow z
      simp [Nat.testBit_lt_two_pow l] at h
  | succ m ih =>
    change (if m < 4 then stripe m else stripe m ||| (stripe m <<< (2^m))).testBit k = true at h
    split at h
    · exact ih k h
    · rename_i hm
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with p|⟨le,p⟩
      · exact ih k p
      have l : 16 ∣ (2:ℕ)^m := pow_dvd_pow 2 (show 4 ≤ m by omega)
      have t := dvd_add l (ih _ p)
      rwa [Nat.add_sub_of_le le] at t

lemma lane_bound (x : ℕ) (h : ∀ i ∈ x.bitIndices, 16 ∣ i) :
    x % 65535 ≤ x.bitIndices.toFinset.card := by
  have r : (x.bitIndices.map (fun i => 2 ^ i)).sum ≡
      (x.bitIndices.map (fun _ => 1)).sum [MOD 65535] := by
    apply Nat.ModEq.listSum_map
    intro i hi
    obtain ⟨j,rfl⟩ := h i hi
    rw [pow_mul]
    simpa only [one_pow] using (show 2 ^ 16 ≡ 1 [MOD 65535] by decide).pow j
  have e : (x.bitIndices.map (fun _ => (1:ℕ))).sum = x.bitIndices.length := by simp
  rw [e,Nat.sum_map_two_pow_bitIndices] at r
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  exact (show x % 65535 ≤ x.bitIndices.length % 65535 from r.le).trans (Nat.mod_le _ _)

def lanes (m x d : ℕ) := (x >>> d) &&& stripe m

def quick (m x : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun d acc => acc + lanes m x d % 65535) 16

lemma quick_le (m x : ℕ) (b : ∀ k, x.testBit k = true → k < 2^m) :
    quick m x ≤ ((range (2^m)).filter fun k => x.testBit k).card := by
  let S (d) := (lanes m x d).bitIndices.toFinset
  have bit (d i : ℕ) (hi : i ∈ S d) : x.testBit (i+d) = true ∧ 16 ∣ i := by
    have h := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
    rw [lanes,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
    exact ⟨by simpa [add_comm] using h.1,stripe_ok m i h.2⟩
  have bound (d : ℕ) : lanes m x d % 65535 ≤ (S d).card :=
    lane_bound _ (fun i hi => (bit d i (List.mem_toFinset.mpr hi)).2)
  have add (r : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
      (fun d acc => acc + lanes m x d % 65535) r ≤ ∑ d ∈ range r, (S d).card := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      rw [sum_range_succ]
      exact Nat.add_le_add ih (bound r)
  refine (add 16).trans ?_
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z : Σ _d : ℕ, ℕ => z.2 + z.1)
  · rintro ⟨d,i⟩ hi
    have p := (bit d i (mem_sigma.mp hi).2).1
    exact mem_filter.mpr ⟨mem_range.mpr (b _ p),p⟩
  · rintro ⟨d,i⟩ hi ⟨e,j⟩ hj eq
    change i+d = j+e at eq
    have l : d < 16 := mem_range.mp (mem_sigma.mp hi).1
    have u : e < 16 := mem_range.mp (mem_sigma.mp hj).1
    have h := (bit d i (mem_sigma.mp hi).2).2
    have g := (bit e j (mem_sigma.mp hj).2).2
    have de : d = e := by omega
    have ij : i = j := by omega
    subst e j
    rfl

theorem quick_lower {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) :
    quick m (survivors m a b n) ≤ value m a b := by
  have E : value m a b =
      ((range (2^m)).filter fun k => (survivors m a b n).testBit k).card :=
    Parent.count_bits m (survivors m a b n)
  rw [E]
  exact quick_le _ _ fun k h => (readWeight m _ _ (readSurvivors m a b k n h).1).1

end OMA.P_mo_42187_R1_H2.Certificate

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187

namespace Census

/-- One byte per undirected edge. The high nibble is its smaller endpoint. -/
def left (n : ℕ) [NeZero n] (c j : ℕ) := Fin.ofNat n ((c >>> (8*j+4)) &&& 15)
def right (n : ℕ) [NeZero n] (c j : ℕ) := Fin.ofNat n ((c >>> (8*j)) &&& 15)

def Contains {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (w : ℕ × ℕ) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i < w.1, G.Adj (e (left n w.2 i)) (e (right n w.2 i))

end Census

theorem through_seven (n : ℕ) (G : SimpleGraph (Fin n)) (bound : n ≤ 7)
    (h : IsThreeConnected G) (mi : ∀ J, J < G → ¬ IsThreeConnected J)
    (np : ¬ IsPlanar G)
    (pr : HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)))) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
  have lo := small_excluded G h mi np pr
  obtain rfl : n = 7 := by omega
  exact ⟨_,Parent.win7,Parent.cap7.trans_lt (seven_lower G h mi np)⟩

/-- Numeric cutoffs for the concrete competitors of orders 7 through 12. -/
def threshold (n : ℕ) := if n=7 then 209 else if n=8 then 336 else if n=9 then 928 else
  if n=10 then 1445 else if n=11 then 3965 else 6000

theorem competitor (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 12) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J ≤ threshold n := by
  cases n with
  | zero => omega
  | succ n =>
    simpa only [threshold,Nat.succ.injEq] using Parent.examples n (by omega) (by omega)

end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187
namespace Triangle

/-- Contract a set of at most three vertices, each with at most one
neighbour outside the set. Only edge containment in the target is needed. -/
structure Collapse {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  p : V → W
  o : W
  few : ∀ a b c d, p a = o → p b = o → p c = o → p d = o → a ≠ b → a ≠ c → b ≠ c →
    d = a ∨ d = b ∨ d = c
  inj : ∀ a b, p a ≠ o → p a = p b → a = b
  edge : ∀ a b, G.Adj a b → p a ≠ p b → H.Adj (p a) (p b)
  unique : ∀ a b c, p a = o → p b ≠ o → p c ≠ o → G.Adj a b → G.Adj a c → b = c

structure Model {V I : Type} (G : SimpleGraph V) (K : SimpleGraph I) where
  f : I → Set V
  conn : ∀ i, (G.induce (f i)).Connected
  disj : ∀ i j, i ≠ j → Disjoint (f i) (f j)
  link : ∀ i j, K.Adj i j → ∃ u ∈ f i, ∃ v ∈ f j, G.Adj u v

variable {V W I : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph I}
  (C : Collapse G H) (M : Model G K)

lemma Model.ne (i : I) : (M.f i).Nonempty := by
  obtain ⟨x,hx⟩ := (M.conn i).nonempty.some
  exact ⟨x,hx⟩

lemma Model.apart {i j : I} (h : i ≠ j) {u v : V} (hu : u ∈ M.f i) (hv : v ∈ M.f j) :
    u ≠ v := fun e => Set.disjoint_left.mp (M.disj i j h) hu (e.symm ▸ hv)

def Hit (i : I) := ∃ u ∈ M.f i, C.p u = C.o
def Lone (i : I) := ∀ u ∈ M.f i, ∀ v ∈ M.f i, C.p u = C.o → C.p v = C.o → u = v
def Outside (i : I) := ∃ u ∈ M.f i, C.p u ≠ C.o
def part (c i : I) : Set W := {w | ∃ u ∈ M.f i, C.p u = w ∧ (i = c ∨ w ≠ C.o)}

lemma extra {i j k : I} (one : Lone C M i) (e : K.Adj i j) (f : K.Adj i k)
    (n : j ≠ k) (x : ¬ Hit C M j) (y : ¬ Hit C M k) : Outside C M i := by
  obtain ⟨a,ha,b,hb,ab⟩ := M.link _ _ e
  obtain ⟨u,hu,v,hv,uv⟩ := M.link _ _ f
  by_cases ea : C.p a = C.o
  · by_cases eu : C.p u = C.o
    · have eq := one _ ha _ hu ea eu
      subst u
      exact (M.apart n hb hv (C.unique _ _ _ ea (fun h => x ⟨b,hb,h⟩)
        (fun h => y ⟨v,hv,h⟩) ab uv)).elim
    exact ⟨u,hu,eu⟩
  exact ⟨a,ha,ea⟩

lemma internal {i : I} (h : Hit C M i) (o : Outside C M i) :
    ∃ a ∈ M.f i, ∃ b ∈ M.f i, G.Adj a b ∧ C.p a = C.o ∧ C.p b ≠ C.o := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := o
  exact Parent.open_edge (M.conn i) (fun x => C.p x = C.o) ha hb ea eb

lemma boundary {c i : I} (h : Hit C M i) (o : Outside C M i) :
    ∃ w ∈ part C M c i, H.Adj C.o w := by
  obtain ⟨a,_,b,hb,ab,ea,eb⟩ := internal C M h o
  refine ⟨C.p b,⟨b,hb,rfl,Or.inr eb⟩,?_⟩
  rw [← ea]
  exact C.edge _ _ ab (fun e => eb (e.symm.trans ea))

lemma part_ne (c i : I) (o : i ≠ c → Outside C M i) : (part C M c i).Nonempty := by
  by_cases eq : i = c
  · obtain ⟨u,hu⟩ := M.ne i
    exact ⟨C.p u,u,hu,rfl,.inl eq⟩
  obtain ⟨u,hu,nu⟩ := o eq
  exact ⟨C.p u,u,hu,rfl,.inr nu⟩

lemma part_conn (c i : I) (s : i ≠ c → Lone C M i) (o : i ≠ c → Outside C M i) :
    (H.induce (part C M c i)).Connected := by
  apply Parent.via_closed (part_ne C M c i o)
  intro P cl x hx y hy px
  obtain ⟨u,hu,rfl,gu⟩ := hx
  obtain ⟨v,hv,rfl,gv⟩ := hy
  let good := fun a => i = c ∨ C.p a ≠ C.o
  let Q := fun a => (good a → P (C.p a)) ∧
    (¬ good a → ∀ b ∈ M.f i, G.Adj a b → good b → P (C.p b))
  have prop : ∀ a ∈ M.f i, ∀ b ∈ M.f i, G.Adj a b → Q a → Q b := by
    intro a ha b hb ab qa
    constructor
    · intro gb
      by_cases ga : good a
      · by_cases eq : C.p a = C.p b
        · exact eq ▸ qa.1 ga
        exact cl _ ⟨_,ha,rfl,ga⟩ _ ⟨_,hb,rfl,gb⟩ (C.edge _ _ ab eq) (qa.1 ga)
      exact qa.2 ga _ hb ab gb
    intro nb d hd bd gd
    have nc : i ≠ c := fun eq => nb (.inl eq)
    have eb : C.p b = C.o := Classical.byContradiction fun e => nb (.inr e)
    have na : C.p a ≠ C.o := fun ea => ab.ne (s nc _ ha _ hb ea eb)
    have e := C.unique _ _ _ eb na (gd.resolve_left nc) ab.symm bd
    exact e ▸ qa.1 (.inr na)
  have qu : Q u := ⟨fun _ => px,fun h => (h gu).elim⟩
  exact (Parent.propagate (M.conn i) Q prop u hu v hv qu).1 gv

lemma part_disj (c i j : I) (n : i ≠ j) : Disjoint (part C M c i) (part C M c j) := by
  apply Set.disjoint_left.mpr
  intro w hi hj
  obtain ⟨u,hu,rfl,gu⟩ := hi
  obtain ⟨v,hv,e,gv⟩ := hj
  have eq : C.p u = C.o := Classical.byContradiction fun h => M.apart n hu hv (C.inj _ _ h e.symm)
  exact n ((gu.resolve_right (not_not.mpr eq)).trans
    (gv.resolve_right (not_not.mpr eq)).symm)

lemma endpoint {c i j : I} (one : i ≠ c → Lone C M i) (out : i ≠ c → Outside C M i)
    (n : i ≠ j) {a b : V} (ha : a ∈ M.f i) (hb : b ∈ M.f j) (ab : G.Adj a b)
    (e : C.p a ≠ C.p b) : C.p a ∈ part C M c i := by
  refine ⟨a,ha,rfl,or_iff_not_imp_left.mpr fun nc ea => ?_⟩
  obtain ⟨u,hu,v,hv,uv,eu,ev⟩ := internal C M ⟨a,ha,ea⟩ (out nc)
  have eq := one nc _ hu _ ha eu ea
  subst u
  exact M.apart n hv hb (C.unique _ _ _ ea ev (fun h => e (ea.trans h.symm)) uv ab)

lemma part_link (c : I) (one : ∀ i, i ≠ c → Lone C M i)
    (out : ∀ i, i ≠ c → Outside C M i)
    {i j : I} (e : K.Adj i j) (safe : Hit C M i → Hit C M j → i = c ∨ j = c) :
    ∃ u ∈ part C M c i, ∃ v ∈ part C M c j, H.Adj u v := by
  obtain ⟨a,ha,b,hb,ab⟩ := M.link _ _ e
  by_cases eq : C.p a = C.p b
  · have ea : C.p a = C.o := Classical.byContradiction fun h => ab.ne (C.inj _ _ h eq)
    have eb := eq.symm.trans ea
    rcases safe ⟨_,ha,ea⟩ ⟨_,hb,eb⟩ with hi|hj
    · obtain ⟨v,hv,ov⟩ := boundary C M (c:=c) ⟨b,hb,eb⟩ (out j (hi ▸ e.ne.symm))
      exact ⟨C.o,⟨_,ha,ea,.inl hi⟩,v,hv,ov⟩
    obtain ⟨u,hu,ou⟩ := boundary C M (c:=c) ⟨a,ha,ea⟩ (out i (hj ▸ e.ne))
    exact ⟨u,hu,C.o,⟨_,hb,eb,.inl hj⟩,ou.symm⟩
  exact ⟨_,endpoint C M (one i) (out i) e.ne ha hb ab eq,
    _,endpoint C M (one j) (out j) e.ne.symm hb ha ab.symm (Ne.symm eq), C.edge _ _ ab eq⟩

def Triple := ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Hit C M i ∧ Hit C M j ∧ Hit C M k

def Central (c : I) := ∀ i j, K.Adj i j → Hit C M i → Hit C M j → i = c ∨ j = c

lemma reduce_at (c : I) (one : ∀ i, i ≠ c → Lone C M i) (safe : Central C M c)
    (wide : ∀ i : I, ∃ j k, j ≠ c ∧ k ≠ c ∧ j ≠ k ∧ K.Adj i j ∧ K.Adj i k) :
    HasMinor H K := by
  have out (i) (n : i ≠ c) : Outside C M i := by
    by_cases h : Hit C M i
    · obtain ⟨j,k,nj,nk,njk,ej,ek⟩ := wide i
      exact extra C M (one i n) ej ek njk
        (fun t => nj ((safe i j ej h t).resolve_left n))
        (fun t => nk ((safe i k ek h t).resolve_left n))
    obtain ⟨u,hu⟩ := M.ne i
    exact ⟨u,hu,fun eq => h ⟨u,hu,eq⟩⟩
  exact ⟨part C M c, fun i => ⟨part_ne C M c i (out i),part_conn C M c i (one i) (out i)⟩,
    part_disj C M c,fun i j e => part_link C M c one out e (safe i j e)⟩

lemma no_triple [Nonempty I] (h : ¬ Triple C M) :
    ∃ c, (∀ i, i ≠ c → Lone C M i) ∧ Central C M c := by
  by_cases all : ∀ i, Lone C M i
  · by_cases hit : ∃ i, Hit C M i
    · obtain ⟨c,hc⟩ := hit
      refine ⟨c,fun i _ => all i,fun i j e hi hj => ?_⟩
      by_contra! n
      exact h ⟨i,j,c,e.ne,n.1,n.2,hi,hj,hc⟩
    exact ⟨Classical.arbitrary I,fun i _ => all i,fun i _ _ hi _ => (hit ⟨i,hi⟩).elim⟩
  obtain ⟨c,hc⟩ := not_forall.mp all
  unfold Lone at hc
  push Not at hc
  obtain ⟨a,ha,b,hb,ea,eb,nab⟩ := hc
  refine ⟨c,?_,fun i j e hi hj => ?_⟩
  · intro i n u hu v hv eu ev
    rcases C.few _ _ _ _ ea eb ev eu nab (M.apart n.symm ha hv) (M.apart n.symm hb hv)
      with e|e|e
    · exact (M.apart n hu ha e).elim
    · exact (M.apart n hu hb e).elim
    · exact e
  · by_contra! n
    exact h ⟨i,j,c,e.ne,n.1,n.2,hi,hj,a,ha,ea⟩

lemma triple_info {i j k : I} (n : i ≠ j) (m : i ≠ k) (l : j ≠ k)
    (hi : Hit C M i) (hj : Hit C M j) (hk : Hit C M k) :
    (∀ t, Lone C M t) ∧ (∀ t, Hit C M t → t = i ∨ t = j ∨ t = k) := by
  obtain ⟨a,ha,ea⟩ := hi
  obtain ⟨b,hb,eb⟩ := hj
  obtain ⟨d,hd,ed⟩ := hk
  have which (t : I) (x : V) (hx : x ∈ M.f t) (ex : C.p x = C.o) :
      (t = i ∧ x = a) ∨ (t = j ∧ x = b) ∨ (t = k ∧ x = d) := by
    rcases C.few _ _ _ _ ea eb ed ex (M.apart n ha hb) (M.apart m ha hd) (M.apart l hb hd)
      with h|h|h
    · exact .inl ⟨Classical.byContradiction fun ne => M.apart ne hx ha h,h⟩
    · exact .inr (.inl ⟨Classical.byContradiction fun ne => M.apart ne hx hb h,h⟩)
    · exact .inr (.inr ⟨Classical.byContradiction fun ne => M.apart ne hx hd h,h⟩)
  constructor
  · intro t u hu v hv eu ev
    have hu' := which _ _ hu eu
    have hv' := which _ _ hv ev
    grind
  · rintro t ⟨x,hx,ex⟩
    have ht := which _ _ hx ex
    grind

lemma central_of_nonedge (i j k : I) (e : ¬ K.Adj j k)
    (cover : ∀ t, Hit C M t → t = i ∨ t = j ∨ t = k) : Central C M i := by
  intro x y xy hx hy
  have xne := xy.ne
  have yx := xy.symm
  have cx := cover x hx
  have cy := cover y hy
  grind

include C in
lemma bipartite (h : HasMinor G K33) : HasMinor H K33 := by
  obtain ⟨f,hf,d,t⟩ := h
  let M' : Model G K33 := ⟨f,fun i => (hf i).2,d,t⟩
  have wide : ∀ c i : Fin 6, ∃ j k, j ≠ c ∧ k ≠ c ∧ j ≠ k ∧ K33.Adj i j ∧ K33.Adj i k := by
    simp only [K33,SimpleGraph.fromRel]
    decide +kernel
  by_cases tr : Triple C M'
  · obtain ⟨i,j,k,n,m,l,hi,hj,hk⟩ := tr
    obtain ⟨one,cover⟩ := triple_info C M' n m l hi hj hk
    have miss : ¬ K33.Adj j k ∨ ¬ K33.Adj i k ∨ ¬ K33.Adj i j := by
      simp only [K33,SimpleGraph.fromRel]
      omega
    rcases miss with e|e|e
    · exact reduce_at C M' i (fun t _ => one t) (central_of_nonedge C M' i j k e cover) (wide i)
    · apply reduce_at C M' j (fun t _ => one t) _ (wide j)
      apply central_of_nonedge C M' j i k e
      intro t ht
      have := cover t ht
      grind
    apply reduce_at C M' k (fun t _ => one t) _ (wide k)
    apply central_of_nonedge C M' k i j e
    intro t ht
    have := cover t ht
    grind
  obtain ⟨c,one,safe⟩ := no_triple C M' tr
  exact reduce_at C M' c one safe (wide c)

/-- Three distinct branches of a complete minor meet the triangle.
They connect both remaining branches to the contracted vertex, yielding
a K₃,₃ model in the target. -/
lemma complete_triple (N : Model G (⊤ : SimpleGraph (Fin 5))) (tr : Triple C N) :
    HasMinor H K33 := by
  obtain ⟨i,j,k,n,m,l,hi,hj,hk⟩ := tr
  obtain ⟨one,cover⟩ := triple_info C N n m l hi hj hk
  have left : ∀ a b d : Fin 5, ∃ u v, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ d ∧
      v ≠ a ∧ v ≠ b ∧ v ≠ d := by decide +kernel
  obtain ⟨u,v,uv,ui,uj,uk,vi,vj,vk⟩ := left i j k
  have nu : ¬ Hit C N u := fun h => by have := cover u h; grind
  have nv : ¬ Hit C N v := fun h => by have := cover v h; grind
  have out (t) : Outside C N t := by
    by_cases ht : Hit C N t
    · exact extra C N (one t)
        ((top_adj t u).mpr (fun e => nu (e ▸ ht)))
        ((top_adj t v).mpr (fun e => nv (e ▸ ht))) uv nu nv
    obtain ⟨a,ha⟩ := N.ne t
    exact ⟨a,ha,fun e => ht ⟨a,ha,e⟩⟩
  let r : Fin 5 → Fin 5 := ![i,j,k,u,v]
  have ir : Function.Injective r := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp [r] at eq ⊢ <;> grind
  have hr : ∀ x : Fin 5, Hit C N (r x) ↔ x.val < 3 := by
    intro x
    fin_cases x <;> simp [r,hi,hj,hk,nu,nv]
  let q := part C N u
  have omitO (t) : C.o ∉ q t := by
    rintro ⟨a,ha,ea,eq|ne⟩
    · subst t
      exact nu ⟨a,ha,ea⟩
    · exact ne rfl
  let F : Fin 6 → Set W := fun x =>
    if h : x.val < 5 then q (r ⟨x.val,h⟩) else {C.o}
  have cross (x y : Fin 6) (hx : x.val < 3) (hy : 3 ≤ y.val) :
      ∃ a ∈ F x, ∃ b ∈ F y, H.Adj a b := by
    let x' : Fin 5 := ⟨x.val,by omega⟩
    have xt := (hr x').mpr hx
    simp only [F,dif_pos (show x.val < 5 by omega)]
    by_cases yl : y.val < 5
    · rw [dif_pos yl]
      let y' : Fin 5 := ⟨y.val,yl⟩
      have ne : x' ≠ y' := fun eq => by
        have eq' : x.val = y.val := congrArg (@Fin.val 5) eq
        omega
      exact part_link C N u (fun t _ => one t) (fun t _ => out t)
        ((top_adj _ _).mpr (ir.ne ne)) (fun _ yt => (Nat.not_lt.mpr hy ((hr y').mp yt)).elim)
    rw [dif_neg yl]
    obtain ⟨a,ha,ea⟩ := boundary C N (c:=u) xt (out (r x'))
    exact ⟨a,ha,C.o,rfl,ea.symm⟩
  refine ⟨F,?_,?_,?_⟩
  · intro x
    let ok := fun S : Set W => S.Nonempty ∧ (H.induce S).Connected
    change ok (F x)
    unfold F
    by_cases hx : x.val < 5
    · rw [dif_pos hx]
      unfold ok
      exact ⟨part_ne C N u _ (fun _ => out _),part_conn C N u _
        (fun _ => one _) (fun _ => out _)⟩
    · rw [dif_neg hx]
      unfold ok
      refine ⟨⟨C.o,rfl⟩,Parent.via_closed ⟨C.o,rfl⟩ ?_⟩
      intro P _ a ha b hb h
      change a = C.o at ha
      change b = C.o at hb
      exact (ha.trans hb.symm) ▸ h
  · intro x y ne
    unfold F
    split
    next hx =>
      split
      next hy =>
        exact part_disj C N u _ _ (ir.ne (fun e => ne (Fin.ext (congrArg (@Fin.val 5) e))))
      next => exact Set.disjoint_singleton_right.mpr (omitO _)
    next hx =>
      split
      next => exact Set.disjoint_singleton_left.mpr (omitO _)
      next hy => exact (ne (Fin.ext (by omega))).elim
  · intro x y e
    rcases e with ⟨_,⟨hx,hy⟩|⟨hy,hx⟩⟩
    · exact cross x y hx hy
    obtain ⟨a,ha,b,hb,ab⟩ := cross y x hy hx
    exact ⟨b,hb,a,ha,ab.symm⟩

lemma planar {n m : ℕ} {A : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
    (D : Collapse A B) (p : IsPlanar B) : IsPlanar A := by
  refine ⟨?_,fun h => p.2 (bipartite D h)⟩
  rintro ⟨f,hf,d,t⟩
  let N : Model A (⊤ : SimpleGraph (Fin 5)) := ⟨f,fun i => (hf i).2,d,t⟩
  by_cases tr : Triple D N
  · exact p.2 (complete_triple D N tr)
  obtain ⟨c,one,safe⟩ := no_triple D N tr
  apply p.1
  apply reduce_at D N c one safe
  have wide : ∀ a i : Fin 5, ∃ j k, j ≠ a ∧ k ≠ a ∧ j ≠ k ∧
      (⊤ : SimpleGraph (Fin 5)).Adj i j ∧ (⊤ : SimpleGraph (Fin 5)).Adj i k := by
    simp only [top_adj]
    decide +kernel
  exact wide c

def Safe (n a : ℕ) := ∀ (A : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n),
  (∀ i j, A.Adj (e i) (e j) ↔ a.testBit (n*i.val+j.val) = true) → IsPlanar A

lemma step {n a : ℕ} (m b : ℕ) (p : Fin n → Fin m) (o : Fin m)
    (few : ∀ x, p x = o → ∀ y, p y = o → x ≠ y → ∀ z, p z = o → x ≠ z → y ≠ z →
      ∀ w, p w = o → w = x ∨ w = y ∨ w = z)
    (inj : ∀ x y, p x ≠ o → p x = p y → x = y)
    (edge : ∀ x y, a.testBit (n*x.val+y.val) = true → p x ≠ p y →
      b.testBit (m*(p x).val+(p y).val) = true)
    (unq : ∀ x, p x = o → ∀ y, p y ≠ o → a.testBit (n*x.val+y.val) = true →
      ∀ z, p z ≠ o → a.testBit (n*x.val+z.val) = true → y = z)
    (valid : (∀ x : Fin m, b.testBit (m*x.val+x.val) ≠ true) ∧
      ∀ x y : Fin m, b.testBit (m*x.val+y.val) = true → b.testBit (m*y.val+x.val) = true)
    (prev : Safe m b) : Safe n a := by
  intro A e h
  let B : SimpleGraph (Fin m) := {
    Adj := fun x y => b.testBit (m*x.val+y.val) = true
    symm := ⟨valid.2⟩
    loopless := ⟨valid.1⟩ }
  have pb := prev B (Equiv.refl _) (fun _ _ => Iff.rfl)
  apply planar _ pb
  refine ⟨fun i => p (e.symm i),o,?_,?_,?_,?_⟩
  · intro x y z w ex ey ez ew xy xz yz
    exact (few _ ex _ ey (e.symm.injective.ne xy) _ ez (e.symm.injective.ne xz)
      (e.symm.injective.ne yz) _ ew).imp (fun h => e.symm.injective h)
        (Or.imp (fun h => e.symm.injective h) (fun h => e.symm.injective h))
  · intro x y ne eq
    exact e.symm.injective (inj _ _ ne eq)
  · intro x y xy ne
    exact edge _ _ ((h (e.symm x) (e.symm y)).mp (by simpa)) ne
  · intro x y z ex ny nz xy xz
    exact e.symm.injective (unq _ ex _ ny ((h (e.symm x) (e.symm y)).mp (by simpa))
      _ nz ((h (e.symm x) (e.symm z)).mp (by simpa)))

lemma base {n a : ℕ} (small : n ≤ 5)
    (noncomplete : n = 5 → ∃ i j : Fin n, i ≠ j ∧ a.testBit (n*i.val+j.val) ≠ true) :
    Safe n a := by
  intro A e h
  have bound {k : ℕ} {B : SimpleGraph (Fin k)} (r : HasMinor A B) :
      ∃ f : Fin k → Fin n, Function.Injective f ∧
        (n ≤ k → ∀ i j, B.Adj i j → A.Adj (f i) (f j)) := by
    obtain ⟨g,c,d,t⟩ := r
    choose f hf using fun i => (c i).1
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact Set.disjoint_left.mp (d _ _ ne) (hf i) (eq.symm ▸ hf j)
    refine ⟨f,inj,fun le => ?_⟩
    have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) (by simpa)⟩).2
    have single (i x) (hx : x ∈ g i) : x = f i := by
      obtain ⟨j,rfl⟩ := sur x
      by_cases eq : j = i
      · rw [eq]
      exact (Set.disjoint_left.mp (d _ _ eq) (hf j) hx).elim
    intro i j adj
    obtain ⟨x,hx,y,hy,xy⟩ := t _ _ adj
    rw [single _ _ hx,single _ _ hy] at xy
    exact xy
  constructor
  · intro r
    obtain ⟨f,inj,adj⟩ := bound r
    have le : 5 ≤ n := by simpa using Fintype.card_le_of_injective f inj
    obtain ⟨i,j,ne,hij⟩ := noncomplete (le_antisymm small le)
    have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simp [le_antisymm small le]⟩).2
    obtain ⟨x,hx⟩ := sur (e i)
    obtain ⟨y,hy⟩ := sur (e j)
    apply hij
    apply (h i j).mp
    rw [← hx,← hy]
    exact adj small x y ((top_adj _ _).mpr (fun eq => ne (e.injective
      (hx.symm.trans ((congrArg f eq).trans hy)))))
  · intro r
    obtain ⟨f,inj,_⟩ := bound r
    have le : 6 ≤ n := by simpa using Fintype.card_le_of_injective f inj
    omega

end Triangle

set_option maxHeartbeats 1600000 in
lemma planar8 (G : SimpleGraph (Fin 8)) (e : Fin 8 ≃ Fin 8)
    (h : ∀ i j, G.Adj (e i) (e j) ↔ Nat.testBit 516032874559476960
      (8*i.val+j.val) = true) : IsPlanar G := by
  have valid : Triangle.Safe 8 516032874559476960 := by
    refine Triangle.step 6 30661846362 ![5,0,1,2,3,5,5,4] 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 4 31710 ![3,3,0,1,3,2] 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    exact Triangle.base (by decide) (by decide +kernel)
  exact valid G e h

set_option maxHeartbeats 1600000 in
lemma planar9 (G : SimpleGraph (Fin 9)) (e : Fin 9 ≃ Fin 9)
    (h : ∀ i j, G.Adj (e i) (e j) ↔ Nat.testBit 71011626988187544654272
      (9*i.val+j.val) = true) : IsPlanar G := by
  have valid : Triangle.Safe 9 71011626988187544654272 := by
    refine Triangle.step 7 92892439387248 ![0,1,2,3,6,6,6,4,5] 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 5 12300188 ![4,0,1,2,4,3,4] 4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    exact Triangle.base (by decide) (by decide +kernel)
  exact valid G e h

set_option maxHeartbeats 1600000 in
lemma planar10 (G : SimpleGraph (Fin 10)) (e : Fin 10 ≃ Fin 10)
    (h : ∀ i j, G.Adj (e i) (e j) ↔ Nat.testBit 26155423012644084863748899712
      (10*i.val+j.val) = true) : IsPlanar G := by
  have valid : Triangle.Safe 10 26155423012644084863748899712 := by
    refine Triangle.step 8 2741444387469314160 ![0,7,1,2,3,7,7,4,5,6] 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 6 28514237724 ![5,0,1,2,5,5,3,4] 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 4 31710 ![3,0,3,3,1,2] 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    exact Triangle.base (by decide) (by decide +kernel)
  exact valid G e h

set_option maxHeartbeats 1600000 in
lemma planar11 (G : SimpleGraph (Fin 11)) (e : Fin 11 ≃ Fin 11)
    (h : ∀ i j, G.Adj (e i) (e j) ↔ Nat.testBit 19532639190389262749182573857228544
      (11*i.val+j.val) = true) : IsPlanar G := by
  have valid : Triangle.Safe 11 19532639190389262749182573857228544 := by
    refine Triangle.step 9 89864199440297586004416 ![0,1,2,3,8,4,5,8,8,6,7] 8
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 7 165033897499760 ![0,1,2,3,6,6,6,4,5] 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 5 12300188 ![4,0,1,2,3,4,4] 4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    exact Triangle.base (by decide) (by decide +kernel)
  exact valid G e h

set_option maxHeartbeats 1600000 in
lemma planar12 (G : SimpleGraph (Fin 12)) (e : Fin 12 ≃ Fin 12)
    (h : ∀ i j, G.Adj (e i) (e j) ↔ Nat.testBit 136797833121660222803047511377582098746880
      (12*i.val+j.val) = true) : IsPlanar G := by
  have valid : Triangle.Safe 12 136797833121660222803047511377582098746880 := by
    refine Triangle.step 10 108954519331455097850478903744 ![0,1,9,2,3,9,4,9,5,6,7,8] 9
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 8 5948137494206915640 ![0,7,1,2,7,7,3,4,5,6] 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 6 30765888342 ![5,0,1,5,5,2,3,4] 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    refine Triangle.step 4 31710 ![3,3,3,0,1,2] 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_
    exact Triangle.base (by decide) (by decide +kernel)
  exact valid G e h

end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187

namespace Packed
open Census Certificate

/-- Check the normalized undirected edge keys in one pass. -/
def key {n : ℕ} (a b : ℕ → Fin n) (i : ℕ) : ℕ :=
  16 * (a i).val + (b i).val

def sorted {n : ℕ} (a b : ℕ → Fin n) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i prev =>
    prev && decide ((a i).val < (b i).val) &&
    decide (i = 0 ∨ key a b (i-1) < key a b i)

lemma sorted_at {n m : ℕ} {a b : ℕ → Fin n} (h : sorted a b m = true) :
    ∀ i < m, (a i).val < (b i).val ∧ (i = 0 ∨ key a b (i-1) < key a b i) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    change (sorted a b m && decide ((a m).val < (b m).val) &&
      decide (m = 0 ∨ key a b (m-1) < key a b m)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih h.1.1 i lt
    · exact ⟨h.1.2,h.2⟩

lemma unique {n m : ℕ} {a b : ℕ → Fin n} (h : sorted a b m = true) :
    ∀ i < m, ∀ j < m, ((a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j)) → i=j := by
  have inc (i j : ℕ) (ij : i < j) (hj : j < m) : key a b i < key a b j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := ((sorted_at h (j+1) hj).2.resolve_left (by omega))
      rw [Nat.add_sub_cancel] at step
      rcases Nat.lt_succ_iff_lt_or_eq.mp ij with lt|rfl
      · exact (ih lt (by omega)).trans step
      · exact step
  intro i hi j hj eq
  rcases eq with ⟨p,q⟩|⟨p,q⟩
  · have e : key a b i = key a b j := by rw [key,key,p,q]
    rcases lt_trichotomy i j with x|x|x
    · exact ((inc i j x hj).ne e).elim
    · exact x
    · exact ((inc j i x hi).ne e.symm).elim
  · have u := (sorted_at h i hi).1
    rw [p,q] at u
    exact (u.not_ge (sorted_at h j hj).1.le).elim

/-- Normalize indices before table lookup, so that the kernel can reuse
values at the same vertex or edge supplied by different expressions. -/
def atNat {α : Type} (f : ℕ → α) (i : ℕ) :=
  Nat.rec (motive := fun _ => α) (f 0) (fun j _ => f (j+1)) i

def atVertex {n : ℕ} [NeZero n] (f : Fin n → ℕ) (i : Fin n) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun x _ => f (Fin.ofNat n (x+1))) i.val

def links {n : ℕ} (a b : ℕ → Fin n) (v : Fin n) := Nat.rec (motive := fun _ => List (ℕ × Fin n)) []
  fun j r => if Nat.beq (a j).val v.val then (j,b j) :: r else if Nat.beq (b j).val v.val then (j,a j) :: r else r

def advance {n : ℕ} [NeZero n] (m : ℕ) (f : Fin n → ℕ) (acc : ℕ) : List (ℕ × Fin n) → ℕ :=
  List.rec (motive := fun _ => ℕ) acc fun p _ r => Nat.lor r (Nat.land (atNat (fun j => slot j m) p.1) (atVertex f p.2))

def hop {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) := Nat.rec (motive := fun _ => Fin n → ℕ)
  (fun i => if i.val=0 then (1 <<< (2^m))-1 else 0)
  (fun _ f i => advance m f (f i) (links a b i m))

def tally {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) (k : ℕ) :=
  quick m <| Nat.rec (motive := fun _ => ℕ) (weight m (n-1))
    (fun i z => Nat.land z (atVertex (hop m a b k) (Fin.ofNat n i))) n


theorem atNat_eq {α : Type} (f : ℕ → α) (i : ℕ) : atNat f i = f i := by
  cases i <;> rfl

theorem atVertex_eq {n : ℕ} [NeZero n] (f : Fin n → ℕ) (i : Fin n) :
    atVertex f i = f i := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => rfl
  | succ i =>
    change f (Fin.ofNat n (i+1)) = _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hi)

lemma advance_eq {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) (f : Fin n → ℕ)
    (v : Fin n) (k : ℕ) :
    advance m f (f v) (links a b v k) = spread k (f v) (fun j =>
      if a j = v then slot j m &&& f (b j)
      else if b j = v then slot j m &&& f (a j) else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pa : (Nat.beq (a k).val v.val = true) ↔ a k = v := by simp [Fin.ext_iff]
    have pb : (Nat.beq (b k).val v.val = true) ↔ b k = v := by simp [Fin.ext_iff]
    let tail := links a b v k
    let z := fun j => if a j = v then slot j m &&& f (b j)
      else if b j = v then slot j m &&& f (a j) else 0
    change advance m f (f v) (if Nat.beq (a k).val v.val then (k,b k)::tail
      else if Nat.beq (b k).val v.val then (k,a k)::tail else tail) =
        spread k (f v) z ||| z k
    have cons (u : Fin n) : advance m f (f v) ((k,u)::tail) =
        spread k (f v) z ||| (slot k m &&& f u) := by
      change advance m f (f v) (links a b v k) |||
        (atNat (fun j => slot j m) k &&& atVertex f u) = _
      rw [ih,atNat_eq,atVertex_eq]
    by_cases ha : a k = v
    · rw [if_pos (pa.mpr ha)]
      simpa only [z,if_pos ha] using cons (b k)
    rw [if_neg (mt pa.mp ha)]
    by_cases hb : b k = v
    · rw [if_pos (pb.mpr hb)]
      simpa only [z,if_neg ha,if_pos hb] using cons (a k)
    rw [if_neg (mt pb.mp hb)]
    simpa only [z,tail,if_neg ha,if_neg hb,Nat.or_zero] using ih

lemma hop_eq {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) (k : ℕ) :
    hop m a b k = reach m a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change advance m (hop m a b k) (hop m a b k i) (links a b i m) = _
    rw [ih,advance_eq]
    rfl

lemma tally_eq {n : ℕ} [NeZero n] (m : ℕ) (a b : ℕ → Fin n) :
    tally m a b (rounds n m) = quick m (survivors m a b n) := by
  unfold tally
  simp only [atVertex_eq,hop_eq]
  rfl

def testPacked (n : ℕ) [NeZero n] (t : ℕ) (w : ℕ × ℕ) : Bool :=
  let a := left n w.2
  let b := right n w.2
  atNat (fun m => sorted a b m && decide (t < tally m a b (rounds n m))) w.1

theorem bound (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (t m c : ℕ)
    (ok : testPacked n t (m,c) = true) (h : Census.Contains G (m,c)) :
    t < spanTreeCount G := by
  obtain ⟨e,edges⟩ := h
  simp only [testPacked, atNat_eq, tally_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (ok.2.trans_le (quick_lower m _ _)).trans_le
    (lower m _ _ G e edges (unique ok.1))

end Packed
end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2
open SimpleGraph OMA.S_mo_42187 Finset
open scoped Classical

namespace Generation

/-! Lift parent trees across a split. A tag distinguishes one compulsory
edge at the new vertex. Every unchanged edge of the tree is compulsory too. -/
namespace Lift

variable {n : ℕ}

structure Split (P : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (n+1))) where
  f : Fin n ↪ Fin (n+1)
  r : Fin (n+1)
  z : Fin (n+1)
  S : Finset (Fin (n+1))
  miss : ∀ a, f a ≠ z
  cover : ∀ b, b ≠ z → ∃ a, f a = b
  pair : G.Adj z r
  moved : S ⊆ outside G z r
  size : (outside G z r).card = max 2 S.card
  kept : ∀ a b, (P.map f).Adj a b →
    G.Adj a b ∨ (a = r ∧ b ∈ S) ∨ (b = r ∧ a ∈ S)

variable {P : SimpleGraph (Fin n)} {G : SimpleGraph (Fin (n+1))}

namespace Split
variable (d : Split P G)

noncomputable def tags := insert d.r (outside G d.z d.r \ d.S)

lemma tag_mem {i} (hi : i ∈ d.tags) : G.Adj d.z i := by
  rcases mem_insert.mp hi with eq|h
  · exact eq.symm ▸ d.pair
  · exact (outside_mem.mp (mem_sdiff.mp h).1).2

lemma tag_away {i} (hi : i ∈ d.tags) : i ∉ d.S := by
  rcases mem_insert.mp hi with eq|h
  · exact fun t => (outside_mem.mp (d.moved t)).1 eq
  · exact (mem_sdiff.mp h).2

lemma tags_card : d.tags.card = 1 + (2 - d.S.card) := by
  have h : d.r ∉ outside G d.z d.r \ d.S :=
    fun hr => (outside_mem.mp (mem_sdiff.mp hr).1).1 rfl
  rw [tags,card_insert_of_notMem h,card_sdiff_of_subset d.moved,d.size]
  omega

lemma tag_small {i} (hi : i ∈ d.tags) (hr : i ≠ d.r) : d.S.card ≤ 1 := by
  have k := card_lt_card (show d.S ⊂ outside G d.z d.r from
    ⟨d.moved,fun l => d.tag_away hi (l (mem_sdiff.mp ((mem_insert.mp hi).resolve_left hr)).1)⟩)
  rw [d.size] at k
  omega

lemma miss_adj (T : SimpleGraph (Fin n)) (a) : ¬ (T.map d.f).Adj d.z a := by
  rintro ⟨_,u,_,_,h,_⟩
  exact d.miss u h

lemma conn {T : SimpleGraph (Fin n)} {W : SimpleGraph (Fin (n+1))}
    (ht : T.Connected)
    (go : ∀ a b, T.Adj a b → W.Reachable (d.f a) (d.f b))
    (join : ∃ v, v ≠ d.z ∧ W.Reachable d.z v) : W.Connected := by
  obtain ⟨v,vz,q⟩ := join
  obtain ⟨a,rfl⟩ := d.cover v vz
  refine W.connected_iff_exists_forall_reachable.mpr ⟨d.z,fun b => ?_⟩
  by_cases bz : b = d.z
  · exact bz.symm ▸ Reachable.rfl
  obtain ⟨b,rfl⟩ := d.cover b bz
  clear bz
  apply q.trans
  have p := ht a b
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact Reachable.rfl
  | tail _ e ih => exact ih.trans (go _ _ e)

lemma edge_sub {V : Type} {L : SimpleGraph V} {v w} (adj : L.Adj v w) :
    edge v w ≤ L := by
  intro a b h
  rcases (edge_adj _ _ _ _ |>.mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact adj
  · exact adj.symm

lemma edge_self {V : Type} {v w : V} (h : v ≠ w) : (edge v w).Adj v w :=
  (edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,h⟩

lemma mapped_card {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (T : SimpleGraph V) (f : V ↪ W) :
    Nat.card (T.map f).edgeSet = Nat.card T.edgeSet := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card,
    ← edgeFinset_card,card_edgeFinset_map]

lemma leaf_tree (T : SimpleGraph (Fin n)) (ht : T.IsTree) (i) (zi : d.z ≠ i) :
    ((T.map d.f) ⊔ edge d.z i).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · apply d.conn ht.connected
    · intro a b e
      exact Adj.reachable (show ((T.map d.f) ⊔ edge d.z i).Adj (d.f a) (d.f b)
        from .inl (map_adj_apply.mpr e))
    · exact ⟨i,zi.symm,Adj.reachable (.inr (edge_self zi))⟩
  · have card := ht.card_edgeFinset
    rw [Fintype.card_fin] at card
    rw [Nat.card_fin,Nat.card_eq_fintype_card,← edgeFinset_card,
      card_edgeFinset_sup_edge _ (d.miss_adj T i) zi]
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,mapped_card]
    rw [edgeFinset_card,← Nat.card_eq_fintype_card] at card
    rw [card]

noncomputable def trunk (T : SimpleGraph (Fin n)) (i : Fin (n+1)) :=
  (T.map d.f ⊓ G) ⊔ edge d.z i

noncomputable def transfer (T : SimpleGraph (Fin n)) :=
  SimpleGraph.fromRel fun a b => a = d.z ∧ b ∈ d.S ∧ (T.map d.f).Adj d.r b

noncomputable def room (T : SimpleGraph (Fin n)) (i : Fin (n+1)) :=
  d.trunk T i ⊔ d.transfer T ⊔ edge d.z d.r

lemma room_sub (T : SimpleGraph (Fin n)) {i} (hi : i ∈ d.tags) : d.room T i ≤ G := by
  refine sup_le (sup_le (sup_le inf_le_right (edge_sub (d.tag_mem hi))) ?_) (edge_sub d.pair)
  intro a b h
  rcases h with ⟨_,⟨rfl,m,_⟩|⟨rfl,m,_⟩⟩
  · exact (outside_mem.mp (d.moved m)).2
  · exact (outside_mem.mp (d.moved m)).2.symm

lemma room_conn (T : SimpleGraph (Fin n)) (sub : T ≤ P) (ht : T.IsTree)
    (i : Fin (n+1)) : (d.room T i).Connected := by
  have link : (d.room T i).Reachable d.z d.r :=
    Adj.reachable (.inr (edge_self d.pair.ne))
  have via (b) (hb : b ∈ d.S) (t : (T.map d.f).Adj d.r b) :
      (d.room T i).Reachable d.r b := by
    apply link.symm.trans
    have ne := (outside_mem.mp (d.moved hb)).2.ne
    exact Adj.reachable (.inl (.inr ⟨ne,.inl ⟨rfl,hb,t⟩⟩))
  apply d.conn ht.connected _ ⟨d.r,d.pair.ne.symm,link⟩
  intro a b e
  have t : (T.map d.f).Adj (d.f a) (d.f b) := map_adj_apply.mpr e
  rcases d.kept (d.f a) (d.f b) (map_adj_apply.mpr (sub e)) with k|⟨u,v⟩|⟨u,v⟩
  · exact Adj.reachable (.inl (.inl (.inl ⟨t,k⟩)))
  · rw [u] at t ⊢
    exact via _ v t
  · rw [u] at t ⊢
    exact (via _ v t.symm).symm

lemma exists_lift (T : SimpleGraph (Fin n)) (sub : T ≤ P) (ht : T.IsTree)
    {i} (hi : i ∈ d.tags) :
    ∃ W, d.trunk T i ≤ W ∧ W ≤ d.room T i ∧ W.IsTree := by
  apply (d.room_conn T sub ht i).exists_isTree_le_of_le_of_isAcyclic
  · exact le_sup_left.trans le_sup_left
  · exact (d.leaf_tree T ht i (d.tag_mem hi).ne).isAcyclic.anti
      (sup_le_sup_right inf_le_left _)

lemma mark {T : SimpleGraph (Fin n)} {i j : Fin (n+1)} (hi : i ∈ d.tags)
    (h : (d.room T j).Adj d.z i) : i = d.r ∨ i = j := by
  have pivot (k) (h : (edge d.z k).Adj d.z i) : i = k := by
    rcases (edge_adj .. |>.mp h).1 with t|t
    · exact t.2
    · exact (h.ne t.2.symm).elim
  rcases h with ((⟨e,_⟩|e)|e)|e
  · exact (d.miss_adj T i e).elim
  · exact .inr (pivot j e)
  · rcases e with ⟨_,t|t⟩
    · exact (d.tag_away hi t.2.1).elim
    · exact ((d.tag_mem hi).ne t.1.symm).elim
  · exact .inl (pivot d.r e)

lemma mark_unique {T U : SimpleGraph (Fin n)} {i j} (hi : i ∈ d.tags) (hj : j ∈ d.tags)
    (tu : d.trunk T i ≤ d.room U j) (ut : d.trunk U j ≤ d.room T i) : i = j := by
  have a := d.mark hi (tu (.inr (edge_self (d.tag_mem hi).ne)))
  have b := d.mark hj (ut (.inr (edge_self (d.tag_mem hj).ne)))
  exact a.elim (fun e => b.elim (fun f => e.trans f.symm) Eq.symm) id

lemma old_of_trunk {T U : SimpleGraph (Fin n)} {i j}
    (tu : d.trunk T i ≤ d.room U j) {a b}
    (t : T.Adj a b) (g : G.Adj (d.f a) (d.f b)) : U.Adj a b := by
  have h : (d.room U j).Adj (d.f a) (d.f b) :=
    tu (.inl ⟨map_adj_apply.mpr t,g⟩)
  have pivot (k) (h : (edge d.z k).Adj (d.f a) (d.f b)) : False := by
    rcases (edge_adj .. |>.mp h).1 with e|e
    · exact d.miss a e.1
    · exact d.miss b e.2
  rcases h with ((⟨e,_⟩|e)|e)|e
  · exact map_adj_apply.mp e
  · exact (pivot _ e).elim
  · rcases e with ⟨_,v|v⟩
    · exact (d.miss a v.1).elim
    · exact (d.miss b v.1).elim
  · exact (pivot _ e).elim

lemma missing {T U : SimpleGraph (Fin n)} {i j}
    (tu : d.trunk T i ≤ d.room U j) (sub : T ≤ P) (h : ¬ T ≤ U) :
    ∃ w ∈ d.S, (T.map d.f).Adj d.r w ∧ ¬ (U.map d.f).Adj d.r w := by
  by_contra no
  apply h
  intro a b e
  rcases d.kept (d.f a) (d.f b) (map_adj_apply.mpr (sub e)) with ok|⟨u,v⟩|⟨u,v⟩
  · exact d.old_of_trunk tu e ok
  · apply (map_adj_apply (f := d.f)).mp
    have t : (T.map d.f).Adj (d.f a) (d.f b) := map_adj_apply.mpr e
    rw [u] at t ⊢
    exact by_contra fun w => no ⟨_,v,t,w⟩
  · apply Adj.symm
    apply (map_adj_apply (f := d.f)).mp
    have t : (T.map d.f).Adj (d.f b) (d.f a) := map_adj_apply.mpr e.symm
    rw [u] at t ⊢
    exact by_contra fun w => no ⟨_,v,t,w⟩

lemma small_unique {T U : SimpleGraph (Fin n)} {i j}
    (tu : d.trunk T i ≤ d.room U j) (ut : d.trunk U j ≤ d.room T i)
    (sub : T ≤ P) (sub' : U ≤ P) (ht : T.IsTree) (hu : U.IsTree)
    (small : d.S.card ≤ 1) : T = U := by
  by_cases a : T ≤ U
  · exact (isTree_iff_minimal_connected.mp hu).eq_of_le ht.connected a
  by_cases b : U ≤ T
  · exact ((isTree_iff_minimal_connected.mp ht).eq_of_le hu.connected b).symm
  obtain ⟨x,hx,tx,_⟩ := d.missing tu sub a
  obtain ⟨y,hy,_,ty⟩ := d.missing ut sub' b
  have eq := card_le_one.mp small x hx y hy
  exact (ty (eq ▸ tx)).elim

lemma project : ∃ q : Fin (n+1) → Fin n, (∀ a, q (d.f a) = a) ∧ q d.z = q d.r := by
  have cover : ∀ b, ∃ a, d.f a = if b = d.z then d.r else b := by
    intro b
    split
    · exact d.cover d.r d.pair.ne.symm
    · exact d.cover _ ‹_›
  choose q hq using cover
  refine ⟨q,fun a => d.f.injective ?_,d.f.injective ?_⟩
  · rw [hq,if_neg (d.miss a)]
  · rw [hq,if_pos rfl,hq,if_neg d.pair.ne.symm]

lemma project_room (T : SimpleGraph (Fin n)) {q : Fin (n+1) → Fin n}
    (qf : ∀ a, q (d.f a) = a) (zr : q d.z = q d.r) :
    (d.room T d.r).map q ≤ T := by
  have proj (a b) (t : (T.map d.f).Adj a b) : T.Adj (q a) (q b) := by
    rcases t with ⟨_,u,v,s,rfl,rfl⟩
    rwa [qf,qf]
  rintro _ _ ⟨ne,a,b,t,rfl,rfl⟩
  have pivot (e : (edge d.z d.r).Adj a b) : False := by
    rcases (edge_adj .. |>.mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ne zr
    · exact ne zr.symm
  rcases t with ((⟨e,_⟩|e)|e)|e
  · exact proj _ _ e
  · exact (pivot e).elim
  · rcases e with ⟨_,⟨rfl,_,t⟩|⟨rfl,_,t⟩⟩
    · rw [zr]
      exact proj _ _ t
    · rw [zr]
      exact (proj _ _ t).symm
  · exact (pivot e).elim

lemma project_conn {W : SimpleGraph (Fin (n+1))} (h : W.Connected)
    {q : Fin (n+1) → Fin n} (qf : ∀ a, q (d.f a) = a) : (W.map q).Connected := by
  have go (a b) (r : W.Reachable a b) : (W.map q).Reachable (q a) (q b) := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact Reachable.rfl
    | @tail a b _ e ih =>
      by_cases eq : q a = q b
      · rwa [← eq]
      exact ih.trans (map_adj_apply' e eq).reachable
  let _ : Nonempty (Fin n) := ⟨q d.z⟩
  refine ⟨fun a b => ?_⟩
  simpa only [qf] using go (d.f a) (d.f b) (h _ _)

lemma big_unique {T U : SimpleGraph (Fin n)} {W : SimpleGraph (Fin (n+1))}
    (wt : W ≤ d.room T d.r) (wu : W ≤ d.room U d.r)
    (ht : T.IsTree) (hu : U.IsTree) (hw : W.IsTree) : T = U := by
  obtain ⟨q,qf,zr⟩ := d.project
  have c := d.project_conn hw.connected qf
  have h {D : SimpleGraph (Fin n)} (s : W ≤ d.room D d.r) : W.map q ≤ D := by
    rintro _ _ ⟨ne,a,b,e,rfl,rfl⟩
    exact d.project_room D qf zr ⟨ne,a,b,s e,rfl,rfl⟩
  exact ((isTree_iff_minimal_connected.mp ht).eq_of_le c (h wt)).symm.trans
    ((isTree_iff_minimal_connected.mp hu).eq_of_le c (h wu))

theorem lower : (1 + (2 - d.S.card)) * spanTreeCount P ≤ spanTreeCount G := by
  let A := {T : SimpleGraph (Fin n) | T ≤ P ∧ T.IsTree}
  let B := {W : SimpleGraph (Fin (n+1)) | W ≤ G ∧ W.IsTree}
  let D := ↥(d.tags : Set (Fin (n+1))) × ↥A
  have lift (a : D) : ∃ w : ↥B,
      d.trunk a.2.val a.1.val ≤ w.val ∧ w.val ≤ d.room a.2.val a.1.val := by
    obtain ⟨u,l,h,t⟩ := d.exists_lift a.2.val a.2.property.1 a.2.property.2 a.1.property
    exact ⟨⟨u,h.trans (d.room_sub _ a.1.property),t⟩,l,h⟩
  choose J spec using lift
  have inj : Function.Injective J := by
    rintro ⟨⟨i,hi⟩,⟨T,t,ht⟩⟩ ⟨⟨j,hj⟩,⟨U,u,hu⟩⟩ eq
    obtain ⟨a,b⟩ := spec (⟨i,hi⟩,⟨T,t,ht⟩)
    obtain ⟨c,e⟩ := spec (⟨j,hj⟩,⟨U,u,hu⟩)
    have w := (J (⟨j,hj⟩,⟨U,u,hu⟩)).property.2
    rw [eq] at a b
    have tu := a.trans e
    have ut := c.trans b
    have ij : i = j := d.mark_unique hi hj tu ut
    subst j
    have same : T = U := by
      by_cases hr : i = d.r
      · subst i
        exact d.big_unique b e ht hu w
      exact d.small_unique tu ut t u ht hu (d.tag_small hi hr)
    subst U
    rfl
  have count := Nat.card_le_card_of_injective J inj
  unfold D at count
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    Set.ncard_coe_finset,d.tags_card] at count
  exact count

end Split

/-- Regard either endpoint as the new vertex, using a permutation fixing all
the other vertices. The split record can also be used to relabel a child. -/
noncomputable def expose (P : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (n+1)))
    (x y : Fin (n+1))
    (old : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (G.Adj a b ↔ (P.map y.succAboveEmb).Adj a b))
    (S : Finset (Fin (n+1))) (o : Equiv.Perm (Fin (n+1)))
    (fix : ∀ a, a ≠ x → a ≠ y → o a = a)
    (xy : G.Adj (o x) (o y))
    (ha : outside G (o x) (o y) = (P.map y.succAboveEmb).neighborFinset x \ S)
    (hb : S ⊆ outside G (o y) (o x))
    (hc : (outside G (o y) (o x)).card = max 2 S.card) :
    Split P G where
  f := y.succAboveEmb.trans o.toEmbedding
  r := o x
  z := o y
  S := S
  miss i := o.injective.ne (Fin.succAbove_ne y i)
  cover b h := by
    have neq : o.symm b ≠ y := fun e => h ((o.symm_apply_eq.mp e))
    obtain ⟨a,aq⟩ := Fin.exists_succAbove_eq neq
    exact ⟨a,o.eq_symm_apply.mp aq⟩
  pair := xy.symm
  moved := hb
  size := hc
  kept := by
    let H := P.map y.succAboveEmb
    have at_root (a : Fin (n+1)) (ay : a ≠ y) (e : H.Adj x a) :
        G.Adj (o x) (o a) ∨ o a ∈ S := by
      rw [fix a e.ne.symm ay]
      by_cases s : a ∈ S
      · exact .inr s
      have m : a ∈ outside G (o x) (o y) := by
        rw [ha]
        exact mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,s⟩
      exact .inl (outside_mem.mp m).2
    have lift (a b) (ay : a ≠ y) (by' : b ≠ y) (e : H.Adj a b) :
        G.Adj (o a) (o b) ∨ (o a = o x ∧ o b ∈ S) ∨ (o b = o x ∧ o a ∈ S) := by
      by_cases ax : a = x
      · subst a
        exact (at_root b by' e).imp_right fun m => .inl ⟨rfl,m⟩
      by_cases bx : b = x
      · subst b
        exact (at_root a ay e.symm).elim (fun t => .inl t.symm) (fun m => .inr (.inr ⟨rfl,m⟩))
      apply Or.inl
      rw [fix a ax ay,fix b bx by']
      exact (old a b ax ay bx by').mpr e
    rintro _ _ ⟨_,u,v,e,rfl,rfl⟩
    exact lift (y.succAboveEmb u) (y.succAboveEmb v) (Fin.succAbove_ne y u)
      (Fin.succAbove_ne y v) (map_adj_apply.mpr e)

end Lift

/-- The number of choices of compulsory edge is one plus the number of
neighbors added to the smaller part of the split. -/
theorem move_lower {n : ℕ} (P : SimpleGraph (Fin n)) (G : SimpleGraph (Fin (n+1)))
    (x y : Fin (n+1)) (xy : G.Adj x y)
    (old : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (G.Adj a b ↔ (P.map y.succAboveEmb).Adj a b))
    (S : Finset (Fin (n+1))) (_sub : S ⊆ (P.map y.succAboveEmb).neighborFinset x)
    (orient :
      let N := (P.map y.succAboveEmb).neighborFinset x
      let A := outside G x y
      let B := outside G y x
      (A = N \ S ∧ S ⊆ B ∧ B.card = max 2 S.card) ∨
      (B = N \ S ∧ S ⊆ A ∧ A.card = max 2 S.card)) :
    (1 + (2 - S.card)) * spanTreeCount P ≤ spanTreeCount G := by
  rcases orient with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact (Lift.expose P G x y old S (Equiv.refl _) (fun _ _ _ => rfl) xy a b c).lower
  · let o := Equiv.swap x y
    have ox : o x = y := Equiv.swap_apply_left _ _
    have oy : o y = x := Equiv.swap_apply_right _ _
    have fix (i) (ix : i ≠ x) (iy : i ≠ y) : o i = i := Equiv.swap_apply_of_ne_of_ne ix iy
    exact (Lift.expose P G x y old S o fix (by rw [ox,oy]; exact xy.symm)
      (by rw [ox,oy]; exact a) (by rw [ox,oy]; exact b) (by rw [ox,oy]; exact c)).lower

end Generation
end OMA.P_mo_42187_R1_H2

namespace OMA.P_mo_42187_R1_H2.Cover
open SimpleGraph OMA.S_mo_42187 Finset
open Census Certificate

def edge (n M i j : ℕ) := M.testBit (n*i+j)

def board (n : ℕ) [NeZero n] (w : ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j r =>
    let x := (left n w.2 j).val
    let y := (right n w.2 j).val
    r ||| (1 <<< (n*x+y)) ||| (1 <<< (n*y+x))) w.1

theorem board_spec (n : ℕ) [NeZero n] (m c : ℕ) (i j : Fin n) :
    edge n (board n (m,c)) i j = true ↔
      ∃ k < m, (left n c k = i ∧ right n c k = j) ∨
              (left n c k = j ∧ right n c k = i) := by
  have pair (x y : Fin n) : n*x.val + y.val = n*i.val + j.val ↔ x=i ∧ y=j := by
    constructor
    · intro eq
      have h := congrArg (· % n) eq
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt j.isLt] at h
      have t : y = j := Fin.ext h
      subst y
      exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (Nat.add_right_cancel eq)),rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl
  induction m with
  | zero => simp [edge,board]
  | succ m ih =>
    change (board n (m,c) ||| (1 <<< (n*(left n c m).val+(right n c m).val)) |||
      (1 <<< (n*(right n c m).val+(left n c m).val))).testBit (n*i.val+j.val) = true ↔ _
    unfold edge at ih
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq,pair, ih]
    constructor
    · rintro ((⟨k,l,p⟩|p)|p)
      · exact ⟨k,by omega,p⟩
      · exact ⟨m,by omega,.inl p⟩
      · exact ⟨m,by omega,.inr p.symm⟩
    · rintro ⟨k,l,p⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
      · exact .inl (.inl ⟨k,h,p⟩)
      · exact p.elim (fun x => .inl (.inr x)) (fun x => .inr x.symm)

def full (n : ℕ) := (1 <<< (2^n))-1

def touch (n M j : ℕ) := spread n 0 fun i =>
  if edge n M i j then slot i n else 0

def boundary (n M j : ℕ) := touch n M j &&& (full n ^^^ slot j n)

def tally (n M : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ)
  (fun d => if d=0 then full n else 0)
  (fun j prev d => if d=0 then full n else
    prev d ||| (boundary n M j &&& prev (d-1)))

def strong (n M : ℕ) : Bool :=
  let nonempty := spread n 0 fun j => slot j n
  let missing := spread n 0 fun j => full n ^^^ (slot j n ||| touch n M j)
  decide (((nonempty &&& missing) &&& tally n M n 3) = (nonempty &&& missing))

def mask (X : ℕ → Bool) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i prev => prev + if X i then 2^i else 0)

lemma mask_bit (X : ℕ → Bool) (n j : ℕ) (h : j < n) :
    (mask X n).testBit j = X j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l : mask X n < 2^n := Parent.code_bound _ _
    change (mask X n + if X n then 2^n else 0).testBit j = X j
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with t|rfl
    · split
      · rw [add_comm,Nat.testBit_two_pow_add_gt t,ih t]
      · exact ih t
    · cases e : X j
      · exact Nat.testBit_lt_two_pow l
      · rw [if_pos rfl,add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l]; rfl

lemma slot_bit (X : ℕ → Bool) (n j : ℕ) (h : j < n) :
    (slot j n).testBit (mask X n) = X j := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun t => (mask_bit X n j h).symm.trans (readSlot j n _ h t).2,
    fun t => Parent.slot_valid X n j h t⟩

lemma full_bit (X : ℕ → Bool) (n : ℕ) :
    (full n).testBit (mask X n) = true := by
  rw [full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact Parent.code_bound X n

lemma touch_read (n M j : ℕ) (X : ℕ → Bool)
    (h : (touch n M j).testBit (mask X n) = true) :
    ∃ i < n, X i = true ∧ edge n M i j = true := by
  unfold touch at h
  rcases readSpread _ _ _ _ h with t|⟨i,l,t⟩
  · simp at t
  · split at t
    · rw [slot_bit X n i l] at t
      exact ⟨i,l,t,by assumption⟩
    · simp at t

lemma tally_read (n M k : ℕ) (S : Finset ℕ)
    (b : ∀ j < n, (boundary n M j).testBit k = true → j ∈ S)
    (r d : ℕ) (l : r ≤ n) (t : (tally n M r d).testBit k = true) :
    d ≤ (S.filter (· < r)).card := by
  induction r generalizing d with
  | zero =>
    change (if d=0 then full n else 0).testBit k = true at t
    split at t
    · omega
    · simp at t
  | succ r ih =>
    change (if d=0 then full n else tally n M r d |||
      (boundary n M r &&& tally n M r (d-1))).testBit k = true at t
    split at t
    · omega
    rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at t
    have sub : S.filter (· < r) ⊆ S.filter (· < r+1) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
    rcases t with t|⟨a,t⟩
    · exact (ih d (by omega) t).trans (card_le_card sub)
    · have strict : S.filter (· < r) ⊂ S.filter (· < r+1) := by
        refine ⟨sub,fun bad => ?_⟩
        have := bad (show r ∈ S.filter (· < r+1) from
          mem_filter.mpr ⟨b _ l a,by omega⟩)
        exact lt_irrefl _ (mem_filter.mp this).2
      have := card_lt_card strict
      have := ih (d-1) (by omega) t
      omega

lemma three (n M : ℕ) (hn : 4 ≤ n) (ok : strong n M = true)
    (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (sub : ∀ i j : Fin n, edge n M i.val j.val = true → G.Adj (e i) (e j)) :
    IsThreeConnected G := by
  refine ⟨hn,fun S hs => Parent.via_closed (Parent.spare S (by omega)) ?_⟩
  intro p hp x hx y hy px
  by_contra ny
  classical
  let X (i : ℕ) := if hi : i < n then decide (e ⟨i,hi⟩ ∉ S ∧ p (e ⟨i,hi⟩)) else false
  let k := mask X n
  have eq (i : Fin n) : X i.val = true ↔ e i ∉ S ∧ p (e i) := by simp [X]
  have hit (j : Fin n) (t : (touch n M j.val).testBit k = true) (h : e j ∉ S) :
      p (e j) := by
    obtain ⟨i,l,a,d⟩ := touch_read n M j.val X t
    obtain ⟨u,v⟩ := (eq ⟨i,l⟩).mp a
    exact hp _ u _ h (sub ⟨i,l⟩ j d) v
  let T := S.image (fun z => (e.symm z).val)
  have bd (j : ℕ) (hj : j < n) (t : (boundary n M j).testBit k = true) : j ∈ T := by
    rw [boundary,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,full_bit,
      slot_bit X n j hj] at t
    have u : e ⟨j,hj⟩ ∈ S := by
      by_contra z
      have a := (eq ⟨j,hj⟩).mpr ⟨z,hit ⟨j,hj⟩ t.1 z⟩
      have : X j = true := a
      simp [this] at t
    exact mem_image.mpr ⟨e ⟨j,hj⟩,u,by simp⟩
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have a : (spread n 0 (fun z => slot z n)).testBit k = true :=
    Parent.spread_valid _ _ _ _ (.inr ⟨i.val,i.isLt,
      (slot_bit X n _ i.isLt).trans ((eq i).mpr ⟨hx,px⟩)⟩)
  have b : (spread n 0 (fun z => full n ^^^ (slot z n ||| touch n M z))).testBit k = true := by
    apply Parent.spread_valid
    refine .inr ⟨j.val,j.isLt,?_⟩
    have nothit : (touch n M j.val).testBit k ≠ true := fun t => ny (hit j t hy)
    have no : X j.val ≠ true := fun t => ny ((eq j).mp t).2
    rw [Nat.testBit_xor,Nat.testBit_or,full_bit,slot_bit X n _ j.isLt,
      Bool.eq_false_iff.mpr no,Bool.eq_false_iff.mpr nothit]
    rfl
  have zz := congrArg (fun u : ℕ => u.testBit k) (of_decide_eq_true ok)
  simp only [Nat.testBit_and,a,b] at zz
  have t : (tally n M n 3).testBit k = true := by simpa using zz
  have := (tally_read n M k T bd n 3 le_rfl t).trans
    ((card_filter_le _ _).trans (show T.card ≤ S.card from card_image_le))
  omega

def Matches {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) (M : ℕ) : Prop :=
  ∀ i j : Fin n, G.Adj (e i) (e j) ↔ edge n M i.val j.val = true

theorem force {n : ℕ} [NeZero n] (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (mi : ∀ J, J < G → ¬ IsThreeConnected J)
    (w : ℕ × ℕ) (hw : Contains G w) (good : strong n (board n w) = true) :
    ∃ e, Matches G e (board n w) := by
  obtain ⟨m,c⟩ := w
  obtain ⟨e,h⟩ := hw
  let M := board n (m,c)
  let R (u v : Fin n) := edge n M (e.symm u).val (e.symm v).val = true
  have fits (i j : Fin n) : R (e i) (e j) ↔ edge n M i.val j.val = true := by simp [R]
  have needed (i j : Fin n) (a : edge n M i.val j.val = true) : G.Adj (e i) (e j) := by
    rcases (board_spec n m c i j).mp a with ⟨k,l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact h k l
    · exact (h k l).symm
  have sym (i j : Fin n) (a : edge n M i.val j.val = true) : edge n M j.val i.val = true := by
    obtain ⟨k,l,p⟩ := (board_spec n m c i j).mp a
    exact (board_spec n m c j i).mpr ⟨k,l,p.symm⟩
  let H := SimpleGraph.fromRel R
  have exactH : Matches H e M := by
    intro i j
    constructor
    · rintro ⟨_,a|a⟩
      · exact (fits i j).mp a
      · exact sym j i ((fits j i).mp a)
    · intro t
      exact ⟨(needed i j t).ne,.inl ((fits i j).mpr t)⟩
  have le : H ≤ G := by
    intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact (needed i j) ∘ (exactH i j).mp
  have eq := le.eq_or_lt.resolve_right fun z => mi H z
    (three n M hn good H e (fun i j => (exactH i j).mpr))
  exact ⟨e,eq ▸ exactH⟩

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open SimpleGraph OMA.S_mo_42187 Finset

def neighbors (n M : ℕ) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => edge n M v.val i.val)

def Positioned {n : ℕ} (P : SimpleGraph (Fin n)) (M : ℕ)
    (G : SimpleGraph (Fin (n+1))) : Prop :=
  ∃ (v : Fin n) (S B : Finset (Fin n)) (e : Fin (n+1) ≃ Fin (n+1)),
    S ⊆ neighbors n M v ∧ 2*S.card ≤ (neighbors n M v).card ∧
    S ⊆ B ∧ v ∉ B ∧ B.card = max 2 S.card ∧
    (1 + (2 - S.card)) * spanTreeCount P ≤ spanTreeCount G ∧
    (∀ i j : Fin n, edge n M i.val j.val = true →
        ¬ ((i=v ∧ j ∈ S) ∨ (j=v ∧ i ∈ S)) →
          G.Adj (e i.castSucc) (e j.castSucc)) ∧
    (∀ i ∈ insert v B, G.Adj (e i.castSucc) (e (Fin.last n)))

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open OMA.S_mo_42187 SimpleGraph Finset
open Census

structure Act where
  v : ℕ
  cut : ℕ
  star : ℕ

def unitBit (i : ℕ) := 1 <<< i
def threeBits (i j k : ℕ) := unitBit i ||| unitBit j ||| unitBit k
def triple (i j k : ℕ) : Act := ⟨0,0,threeBits i j k⟩
def subdiv (i j k : ℕ) : Act := ⟨i,unitBit j,threeBits i j k⟩
def divide (i s : ℕ) : Act := ⟨i,s,unitBit i ||| s⟩

def triples (n : ℕ) : List Act :=
  (List.range n).flatMap fun i =>
    (List.range i).flatMap fun j => (List.range j).map fun k => triple i j k

def subs (n M : ℕ) : List Act :=
  (List.range n).flatMap fun i =>
    (List.range i).flatMap fun j =>
      if edge n M i j then
        ((List.range n).filter fun k => k != i && k != j).map fun k => subdiv i j k
      else []

def powers : List ℕ → List (ℕ × ℕ)
  | [] => [(0,0)]
  | i :: is =>
    let p := powers is
    p ++ p.map fun a => (a.1 + 1, unitBit i ||| a.2)

def cuts (n M : ℕ) : List Act :=
  (List.range n).flatMap fun i =>
    let l := (List.range n).filter fun j => edge n M i j
    if l.length < 4 then [] else
      ((powers l).filter fun a => 2 ≤ a.1 && 2*a.1 ≤ l.length).map fun a => divide i a.2

def actions (n M t : ℕ) : List Act :=
  (if t < 2000 then triples n else []) ++
  (if t < 3000 then subs n M else []) ++ cuts n M

/-- Edges of a labeled split before any further deletions. -/
def actEdge (n M : ℕ) (d : Act) (i j : ℕ) : Bool :=
  if i = n then (if j=n then false else d.star.testBit j) else
  if j = n then d.star.testBit i else
  edge n M i j && !((i == d.v && d.cut.testBit j) || (j == d.v && d.cut.testBit i))

lemma bit_unit (i j : ℕ) : (unitBit i).testBit j = decide (i=j) := by
  rw [unitBit,Nat.one_shiftLeft,Nat.testBit_two_pow]

lemma bit_three (i j k u : ℕ) :
    (threeBits i j k).testBit u = true ↔ u=i ∨ u=j ∨ u=k := by
  simp only [threeBits,Nat.testBit_or,bit_unit,Bool.or_eq_true,decide_eq_true_eq]
  tauto

lemma powers_mem (l : List ℕ) (S : Finset ℕ) (h : ∀ k ∈ S, k ∈ l) :
    ∃ c : ℕ, (S.card,c) ∈ powers l ∧ (∀ k, c.testBit k = true ↔ k ∈ S) := by
  induction l generalizing S with
  | nil =>
    have e : S = ∅ := eq_empty_of_forall_notMem (fun k hk => by simpa using h k hk)
    exact ⟨0,by simp [powers,e],by simp [e]⟩
  | cons i l ih =>
    by_cases s : i ∈ S
    · have t (k) (hk : k ∈ S.erase i) : k ∈ l := by
        obtain ⟨ne,hk⟩ := mem_erase.mp hk
        exact (List.mem_cons.mp (h k hk)).resolve_left ne
      obtain ⟨c,hc,b⟩ := ih (S.erase i) t
      refine ⟨unitBit i ||| c,?_,?_⟩
      · rw [powers]
        apply List.mem_append.mpr
        exact .inr (List.mem_map.mpr ⟨_,hc,Prod.ext (card_erase_add_one s) rfl⟩)
      · intro k
        simp only [Nat.testBit_or,bit_unit,Bool.or_eq_true,decide_eq_true_eq,b,mem_erase]
        grind
    · have t (k) (hk : k ∈ S) : k ∈ l := by
        exact (List.mem_cons.mp (h k hk)).resolve_left (fun z => s (z ▸ hk))
      obtain ⟨c,hc,b⟩ := ih S t
      exact ⟨c,by rw [powers]; exact List.mem_append.mpr (.inl hc),b⟩

lemma mem_triples {n : ℕ} (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d ∈ triples n, d.cut = 0 ∧
      ∀ k : Fin n, d.star.testBit k.val = true ↔ k=a ∨ k=b ∨ k=c := by
  have good (i j k : Fin n) (ij : j < i) (jk : k < j)
      (per : ∀ x, x=i ∨ x=j ∨ x=k ↔ x=a ∨ x=b ∨ x=c) :
      ∃ d ∈ triples n, d.cut = 0 ∧
        ∀ x : Fin n, d.star.testBit x.val = true ↔ x=a ∨ x=b ∨ x=c := by
    refine ⟨triple i j k,List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr ij,
      List.mem_map.mpr ⟨k.val,List.mem_range.mpr jk,rfl⟩⟩⟩,rfl,?_⟩
    intro x
    simpa only [triple,bit_three,Fin.val_inj] using (per x)
  by_cases h : a < b
  · by_cases r : b < c
    · exact good c b a r h (by grind)
    by_cases t : a < c
    · exact good b c a (by omega) t (by grind)
    · exact good b a c h (by omega) (by grind)
  · by_cases r : a < c
    · exact good c a b r (by omega) (by grind)
    by_cases t : b < c
    · exact good a c b (by omega) t (by grind)
    · exact good a b c (by omega) (by omega) (by grind)

lemma mem_subs {n M : ℕ} (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f : edge n M a b = true) (g : edge n M b a = true) :
    ∃ d ∈ subs n M,
      (∀ k : Fin n, d.star.testBit k.val = true ↔ k=a ∨ k=b ∨ k=c) ∧
      (∀ i j : Fin n, (i.val = d.v ∧ d.cut.testBit j.val = true) ∨
                        (j.val = d.v ∧ d.cut.testBit i.val = true) ↔
          (i=a ∧ j=b) ∨ (j=a ∧ i=b)) := by
  have good (u v : Fin n) (lt : v < u) (e : edge n M u v = true)
      (uc : u ≠ c) (vc : v ≠ c) : subdiv u v c ∈ subs n M := by
    apply List.mem_flatMap.mpr
    refine ⟨u.val,List.mem_range.mpr u.isLt,List.mem_flatMap.mpr
      ⟨v.val,List.mem_range.mpr lt,?_⟩⟩
    rw [if_pos e]
    exact List.mem_map.mpr ⟨c.val,List.mem_filter.mpr
      ⟨List.mem_range.mpr c.isLt,by simp [Fin.val_inj,Ne.symm uc,Ne.symm vc]⟩,rfl⟩
  rcases lt_or_gt_of_ne ab with l|l
  · refine ⟨_,good b a l g bc ac,?_,?_⟩
    · intro k
      simp only [subdiv,bit_three,Fin.val_inj]
      tauto
    · intro i j
      simp only [subdiv,bit_unit,decide_eq_true_eq,Fin.val_inj]
      grind
  · refine ⟨_,good a b l f ac bc,?_,?_⟩
    · intro k
      simp only [subdiv,bit_three,Fin.val_inj]
    · intro i j
      simp only [subdiv,bit_unit,decide_eq_true_eq,Fin.val_inj]
      grind

lemma mem_cuts {n M : ℕ} (a : Fin n) (S : Finset (Fin n))
    (sub : S ⊆ neighbors n M a) (l : 2 ≤ S.card) (hi : 2*S.card ≤ (neighbors n M a).card) :
    ∃ r : ℕ, divide a r ∈ cuts n M ∧ (∀ k : Fin n, r.testBit k = true ↔ k ∈ S) := by
  let U := (List.range n).filter fun j => edge n M a j
  have ne (k : Fin n) (hk : k ∈ neighbors n M a) : k.val ∈ U :=
    List.mem_filter.mpr ⟨List.mem_range.mpr k.isLt,(mem_filter.mp hk).2⟩
  have len : (neighbors n M a).card ≤ U.length := by
    refine le_trans (card_le_card_of_injOn (t:=U.toFinset) Fin.val ?_
      Fin.val_injective.injOn) (List.toFinset_card_le U)
    exact fun k hk => List.mem_toFinset.mpr (ne k hk)
  have t : ∀ k ∈ S.image Fin.val, k ∈ U := by
    intro k hk
    obtain ⟨i,s,rfl⟩ := mem_image.mp hk
    exact ne i (sub s)
  obtain ⟨r,hr,b⟩ := powers_mem U _ t
  rw [card_image_of_injective _ Fin.val_injective] at hr
  refine ⟨r,List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,?_⟩,?_⟩
  · change divide a r ∈ (if U.length < 4 then [] else _)
    rw [if_neg (by omega : ¬ U.length < 4)]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hr,by
      simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨l,hi.trans len⟩⟩,rfl⟩
  · intro k
    rw [b]
    simp [Fin.val_inj]

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open SimpleGraph OMA.S_mo_42187 Finset Generation
open scoped Classical

variable {n : ℕ} {P : SimpleGraph (Fin n)} {M : ℕ} {G : SimpleGraph (Fin (n+1))}

/-- Transfer the split to the label order of the parent certificate.
Appending the new endpoint to the embedding gives the child labelling. -/
lemma place_split (d : Lift.Split P G) (f : Fin n ≃ Fin n) (matchP : Matches P f M)
    (sub : d.S ⊆ (P.map d.f).neighborFinset d.r)
    (half : 2 * d.S.card ≤ ((P.map d.f).neighborFinset d.r).card) :
    Positioned P M G := by
  let g := f.toEmbedding.trans d.f
  have miss (i) : g i ≠ d.z := d.miss _
  have cover (a) (h : a ≠ d.z) : ∃ i, g i = a := by
    obtain ⟨b,hb⟩ := d.cover a h
    exact ⟨f.symm b,show d.f (f (f.symm b)) = a by rw [f.apply_symm_apply,hb]⟩
  obtain ⟨v,root⟩ := cover d.r d.pair.ne.symm
  let take (A : Finset (Fin (n+1))) := univ.filter fun i => g i ∈ A
  have read (A i) : i ∈ take A ↔ g i ∈ A := by simp [take]
  have size (A) (h : d.z ∉ A) : (take A).card = A.card := by
    have eq : (take A).map g = A := by
      ext a
      rw [mem_map]
      constructor
      · rintro ⟨i,k,rfl⟩
        exact (read A i).mp k
      · intro k
        obtain ⟨i,rfl⟩ := cover a (fun e => h (e ▸ k))
        exact ⟨i,(read A _).mpr k,rfl⟩
    rw [← card_map (f := g) (s := take A),eq]
  let N := (P.map d.f).neighborFinset d.r
  let B := outside G d.z d.r
  have nz : d.z ∉ N :=
    fun h => d.miss_adj P d.r ((mem_neighborFinset ..).mp h).symm
  have bz : d.z ∉ B :=
    fun h => (outside_mem.mp h).2.ne rfl
  have nread : take N = neighbors n M v := by
    ext i
    simp only [read,neighbors,mem_filter,mem_univ,true_and]
    change g i ∈ (P.map d.f).neighborFinset d.r ↔ _
    rw [mem_neighborFinset,← root]
    exact map_adj_apply.trans (matchP v i)
  have ns : (neighbors n M v).card = N.card := by rw [← nread,size N nz]
  have ss : (take d.S).card = d.S.card := size _ (fun h => nz (sub h))
  have bs : (take B).card = B.card := size _ bz
  have new : d.z ∉ Set.range g := by
    rintro ⟨i,h⟩
    exact miss i h
  let e' := Fin.Embedding.snoc g new
  let e := Equiv.ofBijective e' ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨e'.injective,rfl⟩)
  have old (i : Fin n) : e i.castSucc = g i := Fin.Embedding.snoc_castSucc (x := g) (ha := new) (i := i)
  have last : e (Fin.last n) = d.z := Fin.Embedding.snoc_last (x := g) (ha := new)
  refine ⟨v,take d.S,take B,e,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← nread]
    exact fun i h => (read N i).mpr (sub ((read _ i).mp h))
  · rw [ss,ns]
    exact half
  · exact fun i h => (read B i).mpr (d.moved ((read _ i).mp h))
  · exact fun h => (outside_mem.mp ((read B v).mp h)).1 root
  · rw [ss,bs]
    exact d.size
  · rw [ss]
    exact d.lower
  · intro i j h no
    rw [old,old]
    have a : (P.map d.f).Adj (g i) (g j) := map_adj_apply.mpr ((matchP i j).mpr h)
    rcases d.kept _ _ a with e|⟨p,q⟩|⟨p,q⟩
    · exact e
    · exact (no (.inl ⟨g.injective (p.trans root.symm),(read _ _).mpr q⟩)).elim
    · exact (no (.inr ⟨g.injective (p.trans root.symm),(read _ _).mpr q⟩)).elim
  · intro i h
    rw [old,last]
    rcases mem_insert.mp h with rfl|b
    · rw [root]
      exact d.pair.symm
    · exact (outside_mem.mp ((read B _).mp b)).2.symm

lemma place_move (f : Fin n ≃ Fin n) (matchP : Matches P f M)
    (x y : Fin (n+1))
    (old : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (G.Adj a b ↔ (P.map y.succAboveEmb).Adj a b))
    (o : Equiv.Perm (Fin (n+1)))
    (fix : ∀ a, a ≠ x → a ≠ y → o a = a)
    (xy : G.Adj (o x) (o y))
    (move : Move ((P.map y.succAboveEmb).neighborFinset x)
      (outside G (o x) (o y)) (outside G (o y) (o x))) :
    Positioned P M G := by
  obtain ⟨S,sub,half,a,b,c⟩ := move
  let d := Lift.expose P G x y old S o fix xy a b c
  let H := P.map y.succAboveEmb
  have stay (w) (t : H.Adj x w) : o w = w := by
    apply fix w t.ne.symm
    rintro rfl
    rcases t with ⟨_,_,j,_,_,e⟩
    exact Fin.succAbove_ne _ _ e
  have step (w) : (P.map d.f).Adj d.r (o w) ↔ H.Adj x w := by
    change (P.map (o ∘ y.succAboveEmb)).Adj (o x) (o w) ↔ _
    rw [← SimpleGraph.map_map]
    exact map_adj_apply (f := o.toEmbedding)
  have eq : (P.map d.f).neighborFinset d.r = H.neighborFinset x := by
    ext w
    rw [mem_neighborFinset,mem_neighborFinset]
    constructor
    · obtain ⟨w,rfl⟩ := o.surjective w
      intro h
      have p := (step w).mp h
      rwa [stay w p]
    · intro h
      have p := (step w).mpr h
      rwa [stay w h] at p
  exact place_split d f matchP (by rw [eq]; exact sub) (by rw [eq]; exact half)

theorem position {n : ℕ} (P : SimpleGraph (Fin n)) (M : ℕ) (G : SimpleGraph (Fin (n+1)))
    (f : Fin n ≃ Fin n) (matchP : Matches P f M) (ch : Generation.Child P G) :
    Positioned P M G := by
  obtain ⟨x,y,xy,old,split⟩ := ch
  rcases split with a|b
  · exact place_move f matchP x y old (Equiv.refl _) (fun _ _ _ => rfl) xy a
  · let o := Equiv.swap x y
    have ox : o x = y := Equiv.swap_apply_left _ _
    have oy : o y = x := Equiv.swap_apply_right _ _
    have fix (i) (ix : i ≠ x) (iy : i ≠ y) : o i = i := Equiv.swap_apply_of_ne_of_ne ix iy
    exact place_move f matchP x y old o fix (by rw [ox,oy]; exact xy.symm)
      (by rw [ox,oy]; exact b)

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open OMA.S_mo_42187 SimpleGraph Finset

/-- A positioned child contains one of the listed expansions. The tree
count restricts the parent when the new vertex takes at most one edge. -/
theorem act_mem {n : ℕ} (P : SimpleGraph (Fin n)) (M : ℕ) (G : SimpleGraph (Fin (n+1)))
    (f : Fin n ≃ Fin n) (mp : Matches P f M) (ch : Positioned P M G)
    (t : ℕ) (lt : t < spanTreeCount P) (cap : spanTreeCount G ≤ 6000) :
    ∃ d ∈ actions n M t, ∃ e : Fin (n+1) ≃ Fin (n+1), ∀ i j : Fin (n+1),
      actEdge n M d i.val j.val = true → G.Adj (e i) (e j) := by
  obtain ⟨v,S,B,e,sv,hi,sb,vb,cb,growth,old,fresh⟩ := ch
  have build (d : Act) (hd : d ∈ actions n M t)
      (star : ∀ i : Fin n, d.star.testBit i.val = true → i ∈ insert v B)
      (cut : ∀ i j : Fin n, (i = v ∧ j ∈ S) ∨ (j = v ∧ i ∈ S) →
        (i.val = d.v ∧ d.cut.testBit j.val = true) ∨
        (j.val = d.v ∧ d.cut.testBit i.val = true)) :
      ∃ d ∈ actions n M t, ∃ e : Fin (n+1) ≃ Fin (n+1), ∀ i j : Fin (n+1),
        actEdge n M d i.val j.val = true → G.Adj (e i) (e j) := by
    refine ⟨d,hd,e,?_⟩
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [actEdge]
      | cast j =>
        simp only [actEdge,Fin.val_last,Fin.val_castSucc,if_pos,if_neg j.isLt.ne]
        exact fun h => (fresh _ (star j h)).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [actEdge,Fin.val_last,Fin.val_castSucc,if_neg i.isLt.ne,if_pos]
        exact fun h => fresh _ (star i h)
      | cast j =>
        simp only [actEdge,Fin.val_castSucc,if_neg i.isLt.ne,if_neg j.isLt.ne,
          Bool.and_eq_true,Bool.not_eq_true']
        rintro ⟨adj,no⟩
        apply old i j adj
        intro h
        have h' := cut i j h
        have yes : ((i.val == d.v && d.cut.testBit j.val) ||
            (j.val == d.v && d.cut.testBit i.val)) = true := by simpa using h'
        exact Bool.noConfusion (yes.symm.trans no)
  by_cases zero : S.card = 0
  · have b : t < 2000 := by
      rw [zero] at growth
      norm_num at growth
      omega
    obtain ⟨i,j,hi',hj',ne⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
    obtain ⟨d,hd,_,star⟩ := mem_triples v i j
      (fun h => vb (h.symm ▸ hi')) (fun h => vb (h.symm ▸ hj')) ne
    refine build d (by simp [actions,b,hd]) ?_ ?_
    · intro k hk
      rcases (star k).mp hk with rfl|rfl|rfl <;> simp [hi',hj']
    · simp [card_eq_zero.mp zero]
  by_cases one : S.card = 1
  · have b : t < 3000 := by
      rw [one] at growth
      norm_num at growth
      omega
    obtain ⟨i,si⟩ := card_eq_one.mp one
    have mem : i ∈ S := si.symm ▸ mem_singleton_self i
    have vi : v ≠ i := fun h => vb (h.symm ▸ sb mem)
    obtain ⟨j,hj,ns⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < B.card by omega)
    have ij : i ≠ j := fun h => ns (h ▸ mem)
    have a : edge n M v i = true := (mem_filter.mp (sv mem)).2
    have a' := (mp i v).mp ((mp v i).mpr a).symm
    obtain ⟨d,hd,star,cut⟩ := mem_subs v i j vi (fun h => vb (h.symm ▸ hj)) ij a a'
    refine build d (by simp [actions,b,hd]) ?_ ?_
    · intro k hk
      have bi := sb mem
      rcases (star k).mp hk with rfl|rfl|rfl <;> simp [bi,hj]
    · intro x y h
      apply (cut x y).mpr
      simpa [si] using h
  obtain ⟨r,hr,bit⟩ := mem_cuts v S sv (by omega) hi
  refine build (divide v r) (by simp [actions,hr]) ?_ ?_
  · intro i h
    simp only [divide,Nat.testBit_or,bit_unit,Bool.or_eq_true,decide_eq_true_eq,
      Fin.val_inj,bit] at h
    exact mem_insert.mpr (h.imp Eq.symm (fun t => sb t))
  · intro i j h
    simpa only [divide,Fin.val_inj,bit] using h

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open SimpleGraph OMA.S_mo_42187 Census Certificate Packed

def winner : ℕ → ℕ
  | 8 => 516032874559476960
  | 9 => 71011626988187544654272
  | 10 => 26155423012644084863748899712
  | 11 => 19532639190389262749182573857228544
  | 12 => 136797833121660222803047511377582098746880
  | _ => 0

lemma winner_ok {n : ℕ} (lo : 8 ≤ n) (hi : n ≤ 12)
    (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) (h : Matches G e (winner n)) :
    IsPlanar G := by
  interval_cases n
  · exact planar8 G e h
  · exact planar9 G e h
  · exact planar10 G e h
  · exact planar11 G e h
  · exact planar12 G e h

/-- A row has a 5-bit size, a 13-bit strict lower cutoff, and up to 19 edges. -/
def row (bank i : ℕ) := Nat.land (Nat.shiftRight bank (Nat.mul 172 i)) ((1 <<< 172)-1)
def cutoff (r : ℕ) := (r >>> 5) &&& 8191
def word (r : ℕ) := (r &&& 31, r >>> 18)

def valid (n : ℕ) [NeZero n] (r : ℕ) : Bool :=
  let t := cutoff r
  let w := word r
  testPacked n t w && (decide (6000 ≤ t) ||
    (strong n (board n w) && (decide (n < 8) || decide (threshold n ≤ t) ||
      decide (board n w = winner n))))

def Holds {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (bank size : ℕ) : Prop :=
  ∃ i < size, Contains G (word (row bank i))

theorem decode {n : ℕ} [NeZero n] (r : ℕ) (hn : 4 ≤ n) (ok : valid n r = true)
    (G : SimpleGraph (Fin n)) (mi : ∀ J, J < G → ¬ IsThreeConnected J)
    (cap : spanTreeCount G ≤ 6000) (hit : Contains G (word r)) :
    cutoff r < 6000 ∧ cutoff r < spanTreeCount G ∧
      (∃ e, Matches G e (board n (word r))) ∧
      (8 ≤ n → spanTreeCount G ≤ threshold n → board n (word r) = winner n) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have b := Packed.bound n G (cutoff r) (word r).1 (word r).2 ok.1 hit
  have l := b.trans_le cap
  have k := ok.2.resolve_left (by omega)
  exact ⟨l,b,force hn G mi _ hit k.1,fun hn' h =>
    k.2.resolve_left (by rintro (h|h) <;> omega)⟩

def allU (k : ℕ) (p : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && p i) k

theorem allU_at {k : ℕ} {p : ℕ → Bool} (ok : allU k p = true) :
    ∀ i < k, p i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    change (allU k p && p k) = true at ok
    rw [Bool.and_eq_true] at ok
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact ih ok.1 i h
    · exact ok.2

def perm (n : ℕ) [NeZero n] (c j : ℕ) : Fin n := Fin.ofNat n ((c >>> (4*j)) &&& 15)

def onto (n : ℕ) [NeZero n] (c : ℕ) :=
  decide (spread n 0 (fun j => 1 <<< (perm n c j).val) = (1 <<< n)-1)

theorem onto_get (n : ℕ) [NeZero n] (c : ℕ) (ok : onto n c = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i, e i = perm n c i.val := by
  let f : Fin n → Fin n := fun i => perm n c i.val
  have h : Function.Surjective f := by
    intro j
    have t : (spread n 0 (fun i => 1 <<< (perm n c i).val)).testBit j.val = true := by
      rw [of_decide_eq_true ok,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      exact j.isLt
    rcases readSpread _ _ _ _ t with q|⟨i,hi,q⟩
    · simp at q
    · rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at q
      exact ⟨⟨i,hi⟩,Fin.ext q⟩
  exact ⟨Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp h),fun _ => rfl⟩

/-- The record consists of a target index and an integer encoding a
permutation. The onto test validates the resulting map independently. -/
def width (n : ℕ) := if n < 8 then 20 else if n=8 then 25 else if n=9 then 30
  else if n=10 then 36 else 35

def switches (n u : ℕ) :=
  let pair := Nat.rec (motive := fun _ => ℕ × ℕ) (0xba9876543210,u)
    (fun i p =>
      let j := Nat.mod p.2 (i+1)
      let di := Nat.mul 4 i
      let dj := Nat.mul 4 j
      let z := Nat.land (Nat.xor (Nat.shiftRight p.1 di) (Nat.shiftRight p.1 dj)) 15
      (Nat.xor (Nat.xor p.1 (Nat.shiftLeft z di)) (Nat.shiftLeft z dj),
        Nat.div p.2 (i+1))) n
  pair.1

def ix (n u : ℕ) := Nat.land u (Nat.sub (Nat.shiftLeft 1 (width n)) 1)
def codeAt (n size u : ℕ) := switches (n+1) (Nat.div (ix n u) size)

/-- Test the image of an edge directly on packed endpoints. Using Boolean
branches here avoids building equality proofs for every edge of every split. -/
def edgeAt (n M : ℕ) (d : Act) (i j : ℕ) : Bool :=
  bif Nat.beq i n then (bif Nat.beq j n then false else d.star.testBit j)
  else bif Nat.beq j n then d.star.testBit i
  else M.testBit (Nat.add (Nat.mul n i) j) &&
    !((i == d.v && d.cut.testBit j) || (j == d.v && d.cut.testBit i))

lemma edgeAt_eq (n M : ℕ) (d : Act) (i j : ℕ) :
    edgeAt n M d i j = actEdge n M d i j := by
  simp only [edgeAt, actEdge, Bool.cond_eq_ite, Nat.beq_eq]
  rfl

/-- Extract an endpoint or its image without constructing intermediate
elements of Fin. This is definitionally the value of Fin.ofNat. -/
def labelAt (n data offset : ℕ) :=
  Nat.mod (Nat.land (Nat.shiftRight data offset) 15) n

/-- A certificate supplies the index of a spanning subgraph of the
child, together with an embedding in the child's vertex labels. -/
def one (n M bank size : ℕ) (d : Act) (u : ℕ) : Bool :=
  let j := Nat.mod (ix n u) size
  let w := word (row bank j)
  let c := codeAt n size u
  let image := fun k => labelAt (n+1) c (Nat.mul 4 (labelAt (n+1) w.2 k))
  decide (j < size) && onto (n+1) c &&
    allU w.1 (fun i => edgeAt n M d
      (image (Nat.add (Nat.mul 8 i) 4)) (image (Nat.mul 8 i)))

theorem one_ok (n M bank size : ℕ) (d : Act) (u : ℕ) (ok : one n M bank size d u = true)
    (G : SimpleGraph (Fin (n+1))) (e : Fin (n+1) ≃ Fin (n+1))
    (fits : ∀ i j : Fin (n+1), actEdge n M d i.val j.val = true → G.Adj (e i) (e j)) :
    Holds G bank size := by
  simp only [one,edgeAt_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨p,a⟩ := onto_get (n+1) (codeAt n size u) ok.1.2
  refine ⟨_,ok.1.1,p.trans e,fun i hi => ?_⟩
  simp only [Equiv.trans_apply,a]
  exact fits _ _ (allU_at ok.2 i hi)

def review (n M bank size : ℕ) : List Act → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ rec' u => one n M bank size d u && rec' (u >>> width n))

lemma review_ok (n M bank size : ℕ) (ds : List Act) (u : ℕ)
    (ok : review n M bank size ds u = true) :
    ∀ d ∈ ds, ∃ v : ℕ, one n M bank size d v = true := by
  induction ds generalizing u with
  | nil => simp
  | cons d ds ih =>
    change (one n M bank size d u && review n M bank size ds (u >>> width n)) = true at ok
    rw [Bool.and_eq_true] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨u,ok.1⟩
    · exact ih _ ok.2 _ h

def step (n : ℕ) [NeZero n] (r bank size data : ℕ) :=
  let M := board n (word r)
  review n M bank size (actions n M (cutoff r)) data

def passes (n : ℕ) [NeZero n] (b i k : ℕ) :=
  allU k fun j => valid n (row b (i+j))

def Covered (n : ℕ) [NeZero n] (src tgt count i k : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i+k → cutoff (row src j) < 6000 →
    ∃ u, step n (row src j) tgt count u = true

def Accepted (n : ℕ) [NeZero n] (b i k : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i+k → valid n (row b j) = true

theorem acceptRange {n : ℕ} [NeZero n] {b i k : ℕ} (h : passes n b i k = true) :
    Accepted n b i k := by
  intro j l u
  have h' : valid n (row b (i+(j-i))) = true := allU_at h (j-i) (by omega)
  rwa [Nat.add_sub_of_le l] at h'

theorem acceptJoin {n : ℕ} [NeZero n] {b i k l : ℕ} (h : Accepted n b i k)
    (h' : Accepted n b (i+k) l) : Accepted n b i (k+l) := by
  intro j a d
  by_cases u : j < i+k
  · exact h j a u
  · exact h' j (by omega) (by omega)

theorem coverJoin {n : ℕ} [NeZero n] {src tgt count i k l : ℕ}
    (h : Covered n src tgt count i k) (h' : Covered n src tgt count (i+k) l) :
    Covered n src tgt count i (k+l) := by
  intro j a d
  by_cases u : j < i+k
  · exact h j a u
  · exact h' j (by omega) (by omega)

def chunk (n : ℕ) [NeZero n] (src tgt count i k : ℕ) (U : ℕ → ℕ) :=
  allU k fun j =>
    let r := row src (i+j)
    decide (6000 ≤ cutoff r) || step n r tgt count (U j)

theorem coverRange {n : ℕ} [NeZero n] {src tgt count i k : ℕ} (U : ℕ → ℕ)
    (h : chunk n src tgt count i k U = true) : Covered n src tgt count i k := by
  intro j a d t
  have u := allU_at (k:=k) (p:=fun x =>
    decide (6000 ≤ cutoff (row src (i+x))) ||
    step n (row src (i+x)) tgt count (U x)) h (j-i) (by omega)
  rw [Nat.add_sub_of_le a,Bool.or_eq_true,decide_eq_true_eq] at u
  exact ⟨_,u.resolve_left (by omega)⟩

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
open SimpleGraph OMA.S_mo_42187 Census Generation

lemma smaller {n : ℕ} {P : SimpleGraph (Fin n)} {G : SimpleGraph (Fin (n+1))}
    (h : Child P G) : spanTreeCount P ≤ spanTreeCount G := by
  obtain ⟨x,y,xy,old,t⟩ := h
  rcases t with ⟨S,sub,_,a⟩|⟨S,sub,_,a⟩
  · have := move_lower P G x y xy old S sub (.inl a)
    rw [add_mul,one_mul] at this
    omega
  · have := move_lower P G x y xy old S sub (.inr a)
    rw [add_mul,one_mul] at this
    omega

/-- The catalogue only needs to cover graphs with at most 6000 trees. -/
def Complete (n : ℕ) [NeZero n] (b size : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), IsThreeConnected G →
    (∀ J, J < G → ¬ IsThreeConnected J) → spanTreeCount G ≤ 6000 → Holds G b size

theorem start (b : ℕ) (h : word (row b 0) = (6,0x231312030201)) :
    Complete 4 b 1 := by
  intro G g _ _
  rw [Parent.four_complete G g]
  refine ⟨0,by decide,?_⟩
  rw [h]
  refine ⟨Equiv.refl _,?_⟩
  intro i l
  change i < 6 at l
  interval_cases i <;> decide +kernel

theorem extend {n : ℕ} [NeZero n] {a b s t : ℕ} (hn : 4 ≤ n)
    (base : Complete n a s) (v : Accepted n a 0 s)
    (stepOK : Covered n a b t 0 s) : Complete (n+1) b t := by
  intro G h mi cap
  obtain ⟨P,p,q,ch⟩ := has_parent hn G h mi
  have pc := (smaller ch).trans cap
  obtain ⟨i,hi,member⟩ := base P p q pc
  obtain ⟨l,u,⟨f,mp⟩,_⟩ := decode _ hn (v i (Nat.zero_le _) (by omega)) P q pc member
  obtain ⟨d,hd,e,ed⟩ := act_mem P _ G f mp (position P _ G f mp ch) _ u cap
  obtain ⟨data,hdata⟩ := stepOK i (Nat.zero_le _) (by omega) l
  obtain ⟨c,hc⟩ := review_ok _ _ _ _ _ _ hdata d hd
  exact one_ok _ _ _ _ _ _ hc G e ed

theorem ruled {n : ℕ} [NeZero n] {b s : ℕ} (lo : 8 ≤ n) (hi : n ≤ 12)
    (c : Complete n b s) (v : Accepted n b 0 s)
    (G : SimpleGraph (Fin n)) (h : IsThreeConnected G)
    (mi : ∀ J, J < G → ¬ IsThreeConnected J) (np : ¬ IsPlanar G) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
  obtain ⟨J,t,le⟩ := competitor n (by omega) hi
  refine ⟨J,t,le.trans_lt ?_⟩
  by_contra! bad
  have limit : threshold n ≤ 6000 := by unfold threshold; split_ifs <;> decide
  have cap := bad.trans limit
  obtain ⟨i,hi',m⟩ := c G h mi cap
  obtain ⟨_,_,⟨e,mp⟩,r⟩ := decode _ (by omega) (v i (Nat.zero_le _) (by omega)) G mi cap m
  rw [r lo bad] at mp
  exact np (winner_ok lo hi G e mp)

end OMA.P_mo_42187_R1_H2.Cover

namespace OMA.P_mo_42187_R1_H2.Cover
/-!
The finite part starts with K₄. For each order the integer b stores a sequence
of 172-bit records. Each record contains the edge list of a spanning subgraph
and a strict tree-count cutoff. Accepted validates each record. Covered checks
a permutation and an edge embedding for every allowed split. A proper spanning
subgraph is enough, by minimality for the low records and monotonicity for the
high records. The codes are data. All coverage and numerical checks are proved
below by kernel reduction, with no external tables read at proof time.
-/
def b4 : ℕ := 0x8c4c480c08040006
def b5 : ℕ := 0xd090504c48100c080008
def b6 : ℕ := 0xd0948c54504814100c000900000000000000000000094908c54504c14100c0009000000000000000000114d4948c54504814100c000a
def b7 : ℕ := 0x114d8d0989058544818140c000b000000000000000d8d4d0989490585450181410000c0000000000000000114d898908c58544c181410000b00000000000000000d8d098948c585450181410000b0000000000000015918d898908c58544c181410000c
def b8 : ℕ := 0xd8d4d09c94905c58501c18142a0c0000000011d1914dcd8d49c98945c58541c1814fa0f0000000000000015914d8d09c8c5c50481c1814000c0000000000001591cd8d09c948c5c58501c18142a0d00000000000015918dcd09c948c5c58501c18142a0d0000000000001591cdcd49c988c5c54501c18102a0d0000000000001591cdcd098948c5c58501c18142a0d00000000000000114d8d09c948c5c58501c18142a0c0000000000000015914d89c908c5c504c1c18142a0c000000000011d14dcd8d09c98945c58541c18142a0e000000000000118dcd4d09c98905c58541c18142a0d000000000000114dcd8d09c98905c58541c18142a0d00000000000011914dcd49c988c5c58501c18142a0d0000000000001591cdcd09c948c5c58501c18142a0d00000000000011d14dcd49c988c5c58501c18142a0d00000000000019d5918d8d4d09c905c541c08042a0d00000000000011cdcd4d09c98905c58541c18142a0d000000000019d5d1cdcd09c948c5c58501c18142a0e
def b9 : ℕ := 0x15d591d18e0d0a094605848201c0c740e00000000001591d1914e0d4a098605c48201c0c740e000000000011d1914e0d4a0988c605c54201c18740e000000000015d1914e0d0a0988c605c54201c18740e0000000019d6120e0d8d0a09c90605854201c14740f000000001a16120dcd4d09c9890605c54201c18740f000000000019d591d14e0a0908c60544c201c18740e000000001a1611cdcd8d0a09490605c54201c18740f000000000019d5d1914e0d0a094605848201c0c740e000000001591d14e0d4d0a09c98605c58201c18fa0f000016159211d14e0dcd8a09c98605c58201c19771100000000001591d14e0d0a0948c605c58201c18740e00000015d211914e0dcd4a09c98605c58201c1977100000000011d1914e0d8d4a09c94605c58201c18fa0f0000000015d1914e0d8d0a09c94605c58201c18740f000000159211d14e0dcd4a09c98605c58201c197710000000001591914e0dcd0a09c94605c58201c18fa0f000000001591d14e0d8d0a09c94605c58201c18fa0f00000015d592118e0dcd0a09c94605c58201c197710000000001591d18e0d8d0a09c94605c54201c18fa0f000000001591d18e0dcd0a09894605c54201c18fa0f0000000015d592118dcd8a0988c605c50201c14740f00000000001591914e0d0a09c8c605c54201c18740e000000000015d1914e0d8a09c8c605850201c14740e000000000019d14e0d4d0a09890605c54201c18740e0000000019d6120dcd4d0a09890605c58201c14740f0000000019d611ce0d4d0a09890605c58201c14740f0000000019d5d20e0d4d0a09890605c54201c18740f0000000019d612114e0d8a09c8c605850201c14740f0000000019d6120dcd8d0a09490605c58201c14740f00000000001591d14e0d0a0988c605c54201c18740e00000000001591d14e0d8a09c8c605450201c18740e00000000001591ce0d4d0a09890605c54201c18740e000000161592118e0dcd0a09c94605c58201c197710000000001612118dcd8d4a09c90605c54201c18740f0000000015d2118e0d8d4a09c90605c54201c18740f00000000161592118e0d8a09c8c605c50201c14740f0000000015d592118e0d8a09c8c605c50201c14740f00000000001591d1914e0a0948c605c4c201c18000e000000000015d591d18e0a0908c60544c201c18740e00000000001591d14e0d8a09c8c605850201c14740e00000000001591ce0d4d0a09490605c58201c18740e000000000011914e0dcd0a09894605c54201c18740e000000000011914e0d8d0a09c94605c54201c18740e000000161211914e0dcd4a09c98605c58201c197710000000001211914e0dcd4a09c94605c58201c18fa0f000000001611d14e0d8d0a09c94605c58201c18740f000000001612114dcd8d0a09c94605c58201c18740f0000000015d2114e0d8d0a09c94605c58201c18740f000000001592114e0dcd0a09c94605c58201c18fa0f000000001611d18e0d8d4a09c90605c54201c18740f0000000019d6120e0d4d0a09890605c54201c18740f000000001612118e0dcd0a09894605c54201c18740f000000001612114e0d8d0a09c94605c58201c18740f000000001e19d5d591d14e0a08c60504c201808740f0000001e1a16120e0d4d0a09890605c54201c18fa10
def b10 : ℕ := 0x1e1a1615d2118e4d0a494645848241c0cfa10000000001591d14e0d8d0a49c9464605824201cb4af000000001e1591d14e0d4a4988c64585024201cb4af0000001a1612514e0dcd4a49c90645c58242019771000000019d6159211ce4d8a49c8c64605024201577100000001e1a16120e4d4d0a49890645c54241c19771000000019d61592514e4d8a49c8c64605024201d77100000002259d6124e4d8d0a49c90605854201c14fa10000000161592518e4dcd0a09c9864605424201d77100000001e19d615924e4d8a4948c645c50242010fa1000001e5a5612114e4d8d4a49c9064605824201d77110019d6159251914e4e0dca4a09c64605c24201eee12000019d61592514e4d8d0a4a09c64605c24201eee1100000019d652114e0d8d0a4989464605c24201d7710001a15d59251d14e4e0d8a4a09c64605c24201eee120019d6159251d14e4e0d8a4a09c64605c24201eee120019d615d251d14e4e0d8a4a09864605c24201eee120019d6159251914e4e0d8a4a09c64605c24201eee12001a19d655d211ce4dcd0a4a09464605824201eee12000000001e12514e4d8d09c989460585424201cb4af000000001e15924dcd8d0a4949060585424201c000f00000019d5d592114e4d8a4a08c64605024201cfa1000000019d5d5920e4d4d0a4a09064605824201d77100000001a1652514e0dcd0a09c94645c58242019771000000019d612518e4dcd4a09c98646050242014fa100000001a165211ce4dcd0a49894605c54242018fa10000000161251914e0dcd8a49c9864605424201d77100000001615d592518e4d8a49c8c64605024201d771000001e1a5612514e0d8d4a49c9064605824201d771100000016159251ce0dcd8a49c9864605024201577100000001a161211ce4dcd0a49894645c5424201977100000001a15d5924e4d4d0a49c9064605824201cfa1000001e1a5612514e0d8d0a49c9464605824201d771100000019d612118e4dcd4a49c98646050242014fa1000001e1a1612514e4dcd0a4989464605824201d77110000001a15d592514e4dcd0a49c646048242018fa100000001e1592514e4d8d0a49c9464605824201cfa1000001e5a5652514e0d8d4a09c9064605824201d771100001e1a5652514e4dcd4a4a090645c58242019771100001e5a5612514e0dcd0a4989464605824201d77110000001a165211ce4dcd0a09894645c54242018fa100000001e19d615924e4d0a4948c64585024201cfa1000001e1a5612514e4d8d4a09c9064605824201d771100001e1a5612114e4d8d4a49c9064605c242019771100001e5a5612514e0dcd4a4989064605824201d771100001e1a5612514e4d8d0a09c9464605824201d771100001e1a1652514e0dcd0a4989464605824201d77110000001a1652514e0d8d0a09c94645c5824201d77100000000019d5d2114e4d4d0a09864584824201cb4af0000001a19d6124e0d4d0a49c94645c5024201977100000000019d5d2114e4d4a0988c64585024201cb4af000019d6159251914e4dca4a08c64605c24201d7711000019d6159251914e0dca49c8c64605824201eee1100000019d61592518e4d4d0a49c64604824201d77100000001a15d592514e4d8a49c8c64605024201d7710001a5655d252114e0dcd8a4a09864605c24201eee12000019d6559251ce4e0d0a09c9864605424201d771100001a565211d14e0dcd8a49c9464605824201d771100001a56559251ce4e0d0a09c94605c5824201eee110000001a19d6124e4d4d0a09c90645c54242019771000000019d6159251ce4d8a09c8c646050242015771000000019d612114e4d8d4a49c9064605824201d771000000019d612118e4d8d0a49c9464605424201d7710001a1655d252114e4dcd8a4a09864605c24201eee1200001655d252114e0dcd8a49c9864605824201eee1100001a165211d14e4dcd8a4a09464605824201d771100001a15d59251ce4e0d0a49c9464605824201d7711000019d61251d14e4e0d4a49c9864605824201d7711000019d65211d14e4dcd8a4a09864605424201d771100001a161251d14e4dcd8a4a09464605824201d7711001a59d655d251ce4e0d0a4a09464605824201eee1200000019d615924e4d8d0a09c9064605424201d771000000019d61592518e0dca49c8c646050242015771000000019d6159251ce4dca4a08c646050241814fa10001a19d655d251ce4e0d0a4a09464605824201eee1200001a1655d251ce4dcd8a4a0906460542420197711000019d615d251ce4e0d4a4a090645c58242019771100001a5615d251d14e4dca4a08c605c58242019771100001a1615d251ce4dcd8a4a094646050242019771100001a5655d251ce0dcd8a4a090646054242019771100001a5655d251ce4e0d0a4a094605c58201c1aee11000019d655d251ce4e0d0a4a094605c582420197711000000001e1591ce0d8d0a4949064585424201cb4af000000001e1592114dcd8d0a49464584824201cb4af0000001615d5924e4d8d0a49c9064605824201cfa100000002259d612114e4dca4988c605850241c14fa1000000019d612514e0d8d0a49c9864605424201d77100000001e1a1612114e4d8a49894645c50241c0d771000000019d612114e4d8d0a49c9864605424201cfa10000000165592118e0dcd0a49c9464605824201d77100000001a1612518e4dcd0a09c94645c54242018fa100000001a1652518e0dcd0a09c94645c5424201977100000001e1a161211ce4d4a49890645854241c0d77100000001a1652118e4dcd0a09c94645c54242018fa1000000019d612514e4d8d0a09c9864605424201cfa1000000019d612514e0d8d4a49c9064605824201d771000000019d615d24e0d8d0a4989064605424201d77100000001a1652514e0dcd4a49c90605c58242018fa100000001e1a161211914e4d4a49c645c58240c08fa1000000019d615d5924e4d8a4a08c645c50242010fa100000001e1a16159211ce4d0a494645c58240c08fa1000000019d612518e0dcd4a49c98646050242014fa100000001a19d6124e4d4d0a09c94645c50242018fa1000000019d612518e4dcd0a0989464605424201cfa100000001a19d615d24e4d4a4988c645c50242010fa100000001a19d6524e4d4d0a09c90605c54242018fa100000000011d1914e0d8d4a49c9464605824201cb4af0000000011d1914dcd8d4a4a09464605824201cb4af0000000015d5920dcd8d0a4989064605424201cb4af0000000019d5d2114e0d4a4988c64585024201cb4af000015d59252114e0dcd8a49c9864605824201eee1100000015d592514e4e0d0a49c9864605824201d771000000015d592114e4dcd8a4a09064605824201d7710000000159251d14e0dcd8a4a09464605824201d77100000001a19d6120e4d4d0a49c90645c54242019771000000015d591d18e4e0d0a4a09464605824201d7710000000001e11d14e0d8d0a4989464585424201cb4af0000000019d5d5924e0d0a0949064584c24201cb4af000015d59211914e4dcd8a4a09864605c24201eee110000001591d1914e4e0d4a4a09864605c24201d7710000000161211914e4dcd8a49c9864605424201cfa100000001a1612114e4dcd0a49c94645c5824201977100000001a1612514e0dcd0a49c94645c58242019771000000019d592114e4dcd4a4a09064605824201d771000000016159211ce4dcd8a49c986460502420157710000019d61251914e4d8d4a4a09c64605c24201eee11000015d59251914e4e0d8a4a09c64605c24201d7711000019d59211914e4d8d4a4a09c64605c24201d7711000000165211914e0dcd4a49c9864605824201d77100000001a1612518e0dcd0a49c94645c5424201977100000001a1652114e4d8d0a09c94645c5824201d771000000019d612118e4dcd0a4989464605424201d7710000000161592518e0dcd0a49c9464605824201d771000000015d211914e4d8d4a4a09864605c24201d771000000015d592514e4d8d0a4a09864605c24201d7710001a16559251d18e4e0d4a4a09c64605c24201eee120000001a1612118e4dcd0a49c94645c54242018fa100000001a1612118e4d4d0a49c94645c5824201d7710000000165211914e0d8d4a49c9864605c24201d7710000000161592118e4dcd0a49c9464605824201d7710000000161592118e4d8d0a49c9464605c24201d7710000000159211914e4dcd4a4a09864605c24201d771000000019d615924e4d4d0a4989064605c24201d7710001a56559211d18e4e0d4a4a09c64605c24201eee12000016159251d14e4e0d8a4a09864605c24201d7711000016559211d14e4dcd8a4a09864605c24201eee11000019d65251914e0dcd8a4a09464605c24201d771100001a565251914e0dcd4a09c9864605c24201d77110000001a1652518e4dcd0a09c94605c5424201977100000001a1612518e4d4d0a09c94645c5824201d771000000019d612518e0dcd0a4989464605424201d771000000019d612114e4d8d0a4989464605c24201d7710000000161592518e0dcd0a49c9864605424201d7710000000161211914e4d8d4a49c9864605c24201d771000000015d592118e4d8d4a4a09064605c24201d7710001a16559251d14e4e0d8a4a09c64605c24201eee12000016559251d14e0dcd8a4a09864605c24201eee11000019d65211914e4dcd8a4a09464605c24201d7711000015d59251d14e4e0d8a4a09864605c24201d771100001a161251914e4dcd4a4a09864605c24201d771100001a165251914e0dcd4a4a09864605c24201d771100001a15d251914e4dcd4a4a09864605c24201d771100001a165211914e4dcd4a4a09864605c24201d771100000019d615920e4d8d0a49c9064605424201d771000000019d652114e0d8d4a49c9064605824201d771000000019d612514e0d8d0a4989464605c24201d771000000015d592518e0dcd0a4a09464605824201d771000000015d592114e4d8d0a4a09864605c24201d771000000019d592114e4d4d0a4a09864605c24201d77100019d6559252118e4e0d4a4a09c64605c24201eee120019d655d252114e4e0d8a4a09864605c24201eee12000015d59252114e4e0d8a4a09864605c24201d7711000015d59252114e4dcd8a4a09864605c24201eee11000019d5d251914e4e0d4a4a09864605c24201eee11000019d5d251d18e4e0d4a4a09464605824201eee11000019d65251914e0dcd4a4a09864605c24201eee11000019d65211d14e4dcd4a4a09864605824201eee11000019d61251914e4e0d4a4a09864605c24201d7711000019d61251914e4dcd4a4a09864605c24201eee11000019d61251d14e4dcd4a4a09864605824201eee11000019d651d1914e4e0d4a4a09864605c24201d7711000019d65592518e4e0d0a4a09464605c24201d771100001a5651d1914e0dcd4a4a09864605c24201eee11000019d61592518e4e0d0a4a09464605c24201d7711000019d65211914e4dcd4a4a09864605c24201eee11000019d615d251ce4dcd4a4a0906460582420197711000019d5d59251ce4e0d0a4a09464605824201d7711000019d6559251ce4e0d0a09c9464605824201eee11000019d6159251ce4e0d0a49c9464605824201eee110000001a19d6524e0d4d0a09c94645c5024201977100000001a1612514e4dcd4a49c90605c58242018fa100000001a5612514e0d8d0a09c94645c5824201d771000000019d6159251ce0d8a49c8c646050242015771000000019d615d20e4d8d0a4989064605424201d771000000019d615924e0d8d0a49c9064605424201d7710000000161592118e4dcd0a49c9864605424201d77100000001615d2118e4d8d0a49c9864605424201d7710000000161211d14e4d8d4a49c9864605824201d771000000015d592118e4dcd4a4a09064605824201d7710001a5615d252114e4dcd8a4a09864605c24201eee12000016159251d18e4e0d4a4a09864605c24201d771100001615d251d14e4dcd8a4a09864605824201d771100001a1655d2518e0dcd0a4a09464605824201d771100001a1655d2118e4dcd0a4a09464605824201d7711000019d6159251ce4e0d4a4a09064605824201d7711000019d6559211ce4e0d0a49c9864605424201d771100001a565211d14e0dcd4a49c9864605824201d771100001a165251d14e0dcd8a4a09464605824201d7711000019d65211d18e4dcd4a4a09864605424201d7711000019d6559211ce4e0d0a49c9464605824201d771100001a56559211ce4dcd0a09c9864605424201d771100001a1615d2518e4dcd0a4a09464605824201d7711000019d6559211ce4dcd0a4a09864605424201d771100001a5615d211ce4dcd8a4a090646054242019771100001a5615d211ce4dcd4a4a090645c58242019771100000019d5d592514e4d8a4a08c64605024201cfa1000000019d5d5924e4d4d0a4a09064605824201cfa100000001a15d5924e4dcd0a4a090645c54242018fa100000001a15d2514e4d8d0a49c9464605824201cfa1000001e1a5652514e0d8d0a49c9464605c242019771100001e1a5612514e4dcd0a4989464605c242019771100001e1a5612514e4d8d0a49c9464605c242019771100001e1a1652514e4d8d4a49c9064605824201d771100001e1a565251914e4dca4a08c645c54242019771100001e1a5652514e0dcd0a4989464605c242019771100000019d61592514e4dcd0a49c646048242019771000000019d615924e4d4d0a49c9064605824201d771000000019d612514e4d8d0a49c9464605824201d771000000019d615924e4dcd0a4a09064585424201cfa1000000015d592518e4dcd0a4a09464605824201d771000000015d592518e4e0d0a49c9464605824201cfa10000000159251d14e4e0d4a49c9864605824201d7710001a5655d252114e4dcd8a4a09864605c24201eee1200001a565211d18e4dcd4a4a09464605824201d771100001a165251d14e4dcd8a4a09864605424201d771100001a5655d2118e4dcd0a4a09464605824201d771100001a5655d2518e0dcd0a4a09464605824201d771100001a1655d2518e4dcd0a4a09464605824201d7711000019d6559251ce4e0d4a4a09064605824201d771100001a5655d251ce4e0d0a4a094645c58242019771100001a5615d251ce4dcd8a4a094646050242019771100000019d615924e4dcd0a4a090645c54242018fa1000000019d612514e4d8d0a4989464605c24201d771000000015d592518e4e0d0a4a094645c5824201d771000000015d592518e4e0d0a4989464605c24201cfa10000000159251d14e4dcd4a4a09864605824201d7710000000159251914e4dcd4a4a09864605c24201cfa10001a56559251d14e4e0d8a4a09c64605c24201eee1200001a565211914e4dcd4a4a09864605c24201d7711000016559251d18e4e0d4a4a09864605c24201d7711000016559251d14e4e0d8a4a09864605c24201d771100001a561251914e4dcd4a4a09864605c24201d771100001a565251914e0dcd4a4a09864605c24201d771100001a165251914e4dcd4a4a09864605c24201d7711000019d65251914e4e0d4a4a09864605c24201d771100001a5615d2518e4dcd0a4a09464605824201d7711000000225612518e4dcd0a09894605c54241c18fa10000000225612114e0d8d0a49c94645c58241c18fa100000002259d6124e0d4d0a09c94645850241c18fa100000002259d6120e0d4d0a49890645c54241c18fa100000001a5612114e4d8d0a09c94645c5824201cfa100000001a1652114e0d8d0a49c98645c5424201cfa100000001a19d615d24e4d0a4948c64585024201cfa1000000019d615d5924e4d0a4989064604c24201cfa1000001e1a5652514e4d8d0a49c9464605824201d771100001a56559251ce4e0d0a49c9464605824201d771100001a565251d14e4e0d4a49c9864605824201d77110000225e1a16159211d14e4a498645c4c240c09771100001a565251914e4dcd4a4a09864605c24201d77110000225e1a19d615924e4a4908c645450241c0d771100225e5a5652514e4d8d0a49c9464605824201d7712
def b11 : ℕ := 0x1e1a55d59252114e8dca8988c6860282405efb100225e1a59d6928e8dcd0a89890686054282416ee12001e1a19d652914e4d8d4a89c90686460282422ee1200002259d5d59252114e8d8a89c68604828240defb1001a59d615d291ce4e0d4a8a090686458282422ee12001e1a16559291ce8e0d8a4a09c686450282416ee12001e1a19d692514e4e0d0a8a09468645828241eee12000015d59252114e8dcd8a8a09868645c282421efb1001a99d6961251ce4e0d0a8a09c68645428241aee12001a9695d292114e4dcd8a4a09c686458282422ee1200001a19d5d252114e8d4a8a48c685c58282421efb1001e1a59d656128e8dcd0a8a09068645428241aee12001a16559292118e8e4d4a4a09c68605c28241eee12001a1655d592920e8e4d0a4a09868605c28241eee12001e1a16559251ce8e0d8a8a09c686450282416ee1200001e5a19d612514e8d4a8908c68605828241defb1001e1a9655d291ce8e0d0a4a09868645428241aee12001a5695d292114e8dcd8a4a09c686458282422ee12001e1a5655d291ce8e0d0a8a09868645428241aee12001e1a56959291ce8e0d0a8a494685c58282422ee12001e1a969252114e4dcd8a8a09c68645428241aee12001e1a59d6959291ce8e0a8a48c686050282416ee12001a5a19d695d291ce8e4a8a08c686050282416ee12002259d69291914e8dcd4a8a09868645c282422ee12001a9695d252118e4e0dca8a09c68645428241aee12001e9a569592520e8e0d0a49c9468605828241eee12001e5a19d692918e8e0d0a89c94686454282422ee12001a19d655d2924e8e0d0a4a09468605828241eee1200225e5a1692914e0d8d4a49c9068605828241eee1200269e1a5692914e8dcd4a8a090645c5824201aee12001e9a569592520e8e0d0a89c9864605428241eee12001a59d6961291ce8e0d0a4a09c686458282416ee12001e9a969592520e8e0d0a49c9864605428241eee12001e9a565592520e8e0d0a89c9868605428241eee12001e9a569592520e8e0d0a49c9868605428241eee1200225e1a59d692914e8dca8988c686050282416ee12001e9a569592520e8e0d0a89c9464605828241eee1200001a19d655d252114e8d8a89c68604828240defb1001e1a16559291914e4dca89c8c686460282422ee12001e1a5615d291914e4e0a8a08c68645c28241aee12001a16559291914e4e0dca8a09c68645c282422ee12001e5a19d612514e8d4d0a8a09868645c282422ee12001e1a569251914e0dcd4a8a09868645c282422ee12001e5a96159211d14e4e0a8a08c68645828241eee1200002259d6159251ce8d0a8948c685c58282421efb1001e1a9615d251914e4e0a8a48c68605828241eee12001e1a5a1695d28e4dcd0a8a090686458282416ee12001e1a5695d2520e8e0d0a89c9868645428241aee12001e1a9695d2520e8e0d0a49c9868645428241aee12001e1a59d6959291d14e8e0a8a068644828240eee12001e1a16559291914e4e0a8a48c68605c28241eee12000019d61251914e8dcd8a8a09468645c282421efb100001e16559211d18e8d4a8988c68645c282421efb100269e1a9652514e4e0d0a89c94685c5828201aee12000019d6559211ce8e0d0a8a49468605828241defb1000015d59252118e8dcd4a8a49868605c282421efb1000019d5d59252114e8e0a8a48c68605828241defb100002259d591d14e8d4d0a8a09868645c282421efb1001a1655d291d18e8e4d4a8a09864605c282422ee1200001e1a55d59252114e8d8a89c68604828240defb100001a19d655d252114e8d8a89c8c6860282405efb1000019d6159251d14e8e0a8a48c68605828241defb1001a1655d292514e8e0d8a8a49864605c28201eee12001e1a165291914e4e0d8a8a49468605c28241eee12001e9a569291d18e4e0d8a4a09468605428241eee12000019d615925211ce8d8a8948c68645c282421efb1001a96559291d14e4e0dca8a09c686458282422ee12001e5a969291d14e4e0d8a4a09468605828241eee1200225e5a1612514e8d8d4a89c9068605828241eee12001e9a969251d14e4e0d8a4a09468605828241eee12000019d6159251d14e8d8a8a08c68645c282421efb100225e5a5652914e8d8d0a8a094685c5828201eee12000019d6561211d18e8d4a8a48c68605c282419efb1001a96959251d14e4e0dca8a09c686458282422ee12001e5a569291d18e4e0d4a8a09868605428241eee12001e5a969251d18e4e0d4a8a09468605828241eee1200225e1a5612914e4d8d0a89c9468605c28241aee12001e9a569251d18e4e0d4a8a09868605428241eee1200001e56159211d18e8d4a8988c68645c282421efb1001a1655d252114e8e0d8a8a49868605c28241eee12001e1a569211914e4e0d8a8a49468605c28241eee12001e1a969251914e4dcd4a8a09c686458282422ee12001e1a965251914e8dcd4a8a09c686458282422ee12001e1a165291914e8e0d8a8a49464605c28241eee12001e1a965291914e4dcd4a8a09c686458282422ee12001e1a965211d14e4d8d4a8a09868645c282422ee1200001e1a59d612514e8d0a8948c685c58282421efb1001e1a569251d14e8dcd4a8a098686458282422ee12001e1a5615d251914e8dcd8a8a0686448282422ee12001e1a969251d14e8dcd4a4a098686458282422ee12001e1a165592514e8d8d0a8a09c68645c282422ee12001e5a169211914e8e4d8a8a49464605c28201eee12001e1a59d695d28e4e0d0a8a090686458282416ee12001e1a99d695d24e4e0d0a8a09068645428241aee12001e1a19d655d291914e4e0a8a068644828240eee1200002259d6559211d14e8a8988c685c4c282421efb100001a19d655d252114e8a8988c685c4c282421efb100225e1a5612914e4d8d4a89c9068605c28241aee12001e5a969291914e4e0d8a8a09464605c28241eee12001e5a96959291ce4e0d0a4a09868605428241eee12001e5a96959251ce8e0d0a4a09868605428241eee12001e9a96959251ce4e0d0a4a09868605428241eee12001e1a19d652514e8e0d0a8a09868645c282416ee1200001a1615d59251d18e8a89c8c68644c282421efb100225e1a5612914e0dcd4a8989068645c28241aee12000019d5d59252114e8d8a8a08c68645c282421efb1000019d6159251914e8dca8a08c68645c282421efb100001e59d61211914e8d8a8948c68645c282421efb100001e55d59211914e8d8a8a08c68645c282421efb1001e1a5a19d6928e8e0d0a89c94686450282416ee12001e1a9695d2518e8e0d0a4a09c68645428241aee12001e1a9695d2918e4e0d0a4a09c68645428241aee12001e5a56959291ce8e0d0a4a09868605428241eee12001e9a56959251ce8e0d0a4a09868605428241eee1200225e5a59d652914e8d8d0a89c686048282016ee12001e9a56959291ce4e0d0a4a09868605428241eee12001e1a5695d2918e8e0d0a4a09c68645428241aee12001e1a9a1652914e4dcd4a89c90686458282422ee12001e1a99d652914e4dcd4a8a090686458282422ee1200225e5a5a1655d28e8d8a89c8c685450282012ee1200225e5a5a19d6528e8d4a89c8c685450282012ee1200001e5a159211d14e8d4a8a48c68605828241defb1001e1a569292114e8dcd8a4a09c686458282416ee12001e1a16559291ce4e0d8a8a09c686450282416ee12001a59d615d2920e8e4d0a8a09468645824201eee12001e5a169211914e8e0d8a8a49464605c28241eee12001e1a969251d18e8e0d4a4a09c68645428241aee12001e1a9695d2518e4e0d0a8a09c68645428241aee12001e5a9615d211914e4e0a8a48c68605c28241aee12001e1a19d652914e8e0d0a4a09868645c282416ee1200001e19d6159251914e8dca8a068644828240defb1000019d615d59252118e8dca8a068644c282409efb10000225a15d59251d14e8a8988c685c4c282421efb1001e5a569291914e4e0d8a8a09468605c28241eee12001a59d69291d14e8e0d4a4a09c686458282422ee12001e1a56159291d14e4e0a8a48c68605c28241aee12001e1a5615d291914e4e0a8a48c68605c28241aee12001a99d655d291ce4e0d4a8a090686458282422ee12001e5a9615d211914e4e0a8a48c68605828241eee12001e5a169211914e4e0d8a8a49468605c28241eee12001e9a569291914e4e0d8a8a09464605c28241eee12001e9a569251914e4e0d8a8a09468605c28241eee12001e1a165251914e8e0d8a8a49468605c28241eee1200001e1a55d59252114e8a8988c685c4c282421efb100001a19d65211d14e8d4a8a48c68605828241defb100001a15d59251d14e8d8a8a08c68645c282421efb1001a9655d252114e8dcd8a8a09c686458282422ee12001e1a569291d14e8e0d4a49c98686458282422ee12001e1a56959251d14e8dca8a08c686458282422ee12001e1a56559291d14e8dca8a08c686458282422ee12001a1655d291d18e4e0d4a8a09868645c282422ee12001e1a16559291ce8e0d0a4a09868645c282416ee12001e1a16559291ce4e0d4a8a09068645828241eee12001e1a96559251d14e8dca8a08c686458282422ee12001e1a19d652914e4e0d0a8a09868645c282416ee12001e5a169211914e8e0d4a8a49864605c28241eee12001e1a5695d291ce8e0d0a4a09868645428241aee12001e5a161291914e8e0d8a8a49464605c28241eee12001e1a9695d251ce4e0d0a8a09868645428241aee12001e1a9615d251914e4e0a8a48c68605c28241aee12001e5e1a5a16928e8d8d0a89c90686054282416ee120000225615d59251d18e8a8988c685c4c282421efb1001e5a969291914e4e0d4a4a09868605c28241eee12001e5a161211914e8e4d4a8a49868605c28241eee1200001e1a55d592520e8d4a8908c685c58282421efb100002255d591d18e8e0d0a8a09468645828241defb100002259d5d211914e8d4a8988c68645c282421efb100001e5a15d59252114e8d8a89c68604828240defb1000015d59252118e8d8d4a8a09c68645c282421efb1000019d65615925211ce8d8a89c8c6860282405efb1001e9a969291914e4e0d4a4a09864605c28241eee12001e1a165291914e4e0d4a8a49868605c28241eee12001e9a569291914e4e0d4a8a09864605c28241eee12001e9a565291914e8e0d4a8a09864605c28241eee1200001e5a159211d14e8d4a8a48c68645828201defb1001a19d6959251ce8e0dca8a494686450282422ee12001e1a56159291d14e4e0a8a08c68645c28241aee12000019d65615925211ce8d8a89c68604828240defb100001a5615d59211d18e8dca8a068644828240defb1001a9695d292118e4e0dca4a09c68645428241aee120019d6159251d14e8dcd8a8a4a0686460282422ee12001615d59251d18e8dcd8a8a4a0686460282422ee12000015d59252114e8e0d8a8a49868605c28241defb1001e9a96959251ce8e0d0a4a09464605828241eee12001a19d65291914e8e0dca8a49468645c282422ee12001e5a161291914e8e4d4a8a49864605c28201eee1200001a19d65211d14e8d4a8a48c68645828201defb100001e1a59d612514e8d4a8908c68605828241defb1000019d6159251ce8e0d0a8a49468605828241defb1000019d61251914e8e4d4a8a49868605c28201defb1001e9a96959291ce4e0d0a4a09464605828241eee12000015d59211d18e8d8d4a8a49c686460282421efb1001a1655d292114e4e0d8a8a09868645c28241eee120019d5d59252114e8e0d8a8a49c686460282422ee120019d6159252114e8e0d8a8a49c68645c282422ee12001a16159252114e8e4d8a8a09c68645c28241eee12001a1655d592520e8e0d0a8a09868645c28241eee12000019d65615925211ce8a8988c685c4c282421efb1000015d59252114e8e0d8a8a09868645c28241defb1000019d61251914e8dcd8a89c94686460282421efb1001e1a569291914e4dcd8a89c94686460282422ee12001e1a161211914e8e4d4a8a49868645c28241eee12001a19d615d211ce8e4d0a8a494686458282422ee120019d6159211d18e8e4d4a8a49c686460282422ee12001615d59211d18e8e4d8a8a49c686460282422ee12001a96559251d14e8e0dca8a09c686458282422ee12001e5a96959291ce8e0d0a4a09464605828241eee12001a19d69251914e8e0dca8a49468645c282422ee1200001615d59251d18e8d8a89c8c686460282421efb100001e19d61251914e8d8a8948c68645c282421efb1000019d615d252118e8d4a8988c68645c282421efb10019d6959252118e8e0dca8a49468645c282422ee1200001e15d59252118e8d4a8988c68645c282421efb1000019d6559211d14e8d8a89c8c686460282421efb1001656159252118e8e4d8a8a09c68605c28241eee12001a16559252118e8e0d4a8a09c68645c28241eee12001a56959251d18e8dcd4a8a09c686460282422ee120019d6959291d14e4e0d8a8a49c686460282422ee120019d6159211d14e8e4d8a8a49c686460282422ee12001a56159252118e8e0d4a8a09c68645c28241eee12001a1655d292114e4e0d8a8a49868605c28241eee1200001a15d59251d14e8d8a89c8c686460282421efb10019d6159251d18e8e0d4a8a49c686460282422ee12001a1615d592520e8e4d0a8a09868645c28241eee12001e1a165211914e8e0d8a8a49468645c28241eee12001a1615d252114e8e0d8a8a49868645c28241eee12001a1655d292514e4e0d8a8a49868605c28201eee12001e1a19d612514e8e0d4a8a49868645c282412ee12001e1a16559291ce4e0d0a8a09868645c282416ee12001e1a16559251ce8e0d0a8a09868645c282416ee12001a1615d252114e8e4d8a8a49868605c28241eee120019d6159251d14e8e0d8a8a49c686460282422ee120019d6159251914e8e0dca8a49c686460282422ee12001e1a165291914e4e0d4a8a09868645c28241eee12001e1a165251914e8dcd4a8a09c686458282422ee12001a5615d291d14e0dcd8a8a498686460282422ee12001a16159251d14e8dcd8a8a49c686460282422ee12001a19d655d2918e8dcd0a8a494686460282422ee12001a1655d252114e8e4d8a8a49868605c28201eee12001a59d69211d14e0dcd4a8a498686460282422ee12001e9a569251d14e4e0d4a8a09868605828241eee12001a9695d252114e4dcd8a89c98686460282422ee12001e9a565251d18e8e0d4a8a09468605828241eee12001a9655d292114e4dcd8a89c98686460282422ee12001a96959251d14e4dcd8a8a09c686460282422ee120019d6959251d18e8e0dca8a494686460282422ee12001a16959291d14e4dcd8a8a49c686460282422ee12001e1a965211914e4e0d4a8a09868645c28241eee12001e1a965211914e4dcd4a8a09868645c282422ee12001e1a19d652514e8d8d4a89c90686460282422ee12001a59d61211d14e8dcd4a8a498686460282422ee12001e9a565291d14e4e0d4a8a09868605828241eee12001e1a969291914e4dcd4a49c98686460282422ee12001a96959251d14e8dcd8a4a09c686460282422ee12001a19d69291d14e4dcd8a8a494686460282422ee12001a56159211d14e8e0d8a8a49c68645c282422ee120019d6559211d14e8e0d8a8a49c686460282422ee12001e1a161592514e8d8d0a8a49c68645c282422ee12001a19d615d251ce8e0d0a8a494686458282422ee12001a19d65211d14e8dcd4a8a498686460282422ee12001a56959211d14e0dcd8a8a49c686460282422ee120019d6159251d18e8e4d4a8a09c686460282422ee12001a16959251d14e8e4d8a4a09c68605c282422ee12001e19d69251914e8d8d4a8a49c686460282422ee12001e1a165592918e4dcd0a89c94686460282422ee12001a19d655d291ce4e0d0a8a094686458282422ee12001a19d61251d14e8dcd4a8a498686460282422ee12001e1a165251d14e8d8d4a8a09c686458282422ee12001e1a19d692514e4d8d4a89c90686460282422ee12001a16559211d18e8dcd4a8a49c686460282422ee12001a1655d291d14e0dcd8a8a498686460282422ee12001615d59291d18e8e4d8a8a49c686460282422ee12001615d59251d18e8e0d8a8a49c686460282422ee12001e1a165592518e8dcd0a89c94686460282422ee12001a16559211d14e8dcd8a8a49c686460282422ee12001a1615d251d14e8dcd8a8a498686460282422ee12001e1a16559291914e4e0a8a08c68645c28241eee12001a19d6959251ce8dcd0a8a494686460282422ee12001e1a19d652914e4e0d0a8a09468645828241eee12001e1a561251914e8dcd4a8a09868645c282422ee12001e1a1615d2518e8e0d0a8a49468645828241eee12001e1a165211d14e8d8d4a8a49868645c282422ee12001e1a19d612514e8d4d0a8a49868645c282422ee12001e1a16959251d14e4e0a8a08c68645828241eee12001e1a569211914e4dcd4a8a09868645c282422ee12001a1655d291d18e8e0d4a8a49864605c282422ee12001a1615d251d18e8e4d4a8a49868605c282422ee12001e1a561251d14e8d8d4a8a09868645c282422ee12001e1a161291914e4dcd4a8a49868645c282422ee12001e1a59d612514e8d4d0a8a09868645c282422ee12001e9a569291914e4e0d8a4a09468605c28241eee12001e1a165251914e8e0d4a8a09868645c28241eee12001e1a165291914e4e0d8a8a09468645c28241eee12001e1a165211914e8e0d4a8a49868645c28241eee12001e5a169211914e4e0d4a8a49868605c28241eee12001e1a56559211d14e8e0a8a48c68605828241eee12001e1a5615d291914e4e0a8a48c68605828241eee120019d6159292514e8e4d8a4a09c68605c282422ee12001a5615d211d18e8e4d4a8a09868645c282422ee1200001a19d5d252114e8d4a8a48c68605828241defb1000019d615d251914e8e0a8a48c685c58282421efb1001a5615d592520e8e0d0a8a49868605c28241eee120019d615d592520e8e0d0a8a49868645c282422ee12001a1655d292514e4e0d8a8a09868605c28241eee12001a1655d592520e8e0d0a8a49868605c28241eee12001a19d655d2520e8e0d0a8a49868645428201eee12001615d59292118e4e0dca8a49868645c282422ee12001a16559211d14e8e4d8a8a09c68645c282422ee12001a16159251d14e8e4d8a8a09c68645c282422ee120019d6159292514e8e0d8a4a09c68645c282422ee12001a1615d592520e8e4d0a8a49868605c28241eee12001a1655d211d18e8e0d4a8a49868645c282422ee12001a1615d211d18e8e4d4a8a49868645c282422ee1200001a55d59211d14e8d8a8a08c68645c282421efb10019d6159292114e8e4d8a4a09c68645c282422ee12001a1615d292514e8e0d8a8a49864605c28241eee12001a1615d251d18e8e0d4a8a49868645c282422ee12001e1a161251914e8e4d4a8a49868605c28241eee12001a1655d291d18e4e0d4a8a49868605c282422ee12001e1a165291914e8e0d4a8a49864605c28241eee12001e1a165251914e8e0d4a8a49868605c28241eee12001e1a165211914e8e4d8a8a49468605c28241eee12001a19d695d251ce4e0d0a8a094686458282422ee12001e1a965211914e4e0d8a8a49468605c28241eee12001a19d615d251ce8e0d4a8a498686450282422ee12001a19d655d2520e8e0d0a8a09868645428241eee12001a19d69251914e8dcd4a8a49c686460282422ee12001a1655d592920e8e4d0a8a49864605c28201eee12001a5615d592520e8e0d0a8a09868645c28241eee12001a16559292118e8e0d4a4a09c68645c28241eee12001a16559291d14e8e0d8a4a09c68645c282422ee12001a5a169251d14e8dcd4a8a09c686458282422ee12001e1a569251d14e8e0d4a89c98686458282422ee12001e1a96159251d14e4e0a8a48c68605828241eee12001e1a1655d251914e8e0a8a48c68605828241eee12001e5a56159211d14e8dcd8a8a0686448282422ee12001e1a1655d2918e8e0d0a4a09868645c282416ee12001e1a965211914e4dcd4a8a09c686458282422ee12001a59d615d2924e8e0d0a4a09468605828241eee12001a59d615d291d14e4e0a8a08c686458282422ee12001a1615d59251d18e8e0a8a48c68645c282422ee12001a1655d291d18e8e4d4a4a09868605c282422ee12001e1a161251914e8e0d4a8a49868645c28241eee12001e1a161251914e8d8d4a8a49c68645c282422ee12001a1615d292514e4e0d8a8a09868645c28241eee12001a16559211d14e8e0d8a8a49c68645c282422ee12001a1615d292514e8e4d8a8a49864605c28201eee12001a1615d251d14e8e4d8a8a49868605c282422ee12001615d59252118e8e0d8a8a49c68645c282422ee12001e5a161291914e4e0d8a8a49468605c28241eee12001e1a165291914e8e4d8a8a49464605c28201eee12001e1a961251d14e4d8d4a8a09c686458282422ee12001e5a161251914e8e0d8a8a49468605c28241eee12001e1a165592518e8d4d0a8a09c68645c282422ee12001a1655d292114e8e0d8a8a49864605c28241eee12001a1695d251d14e4e0d8a8a49868605c282422ee12001a16959251d14e8e0d8a4a09c68645c282422ee12001a1615d251d14e8e0d8a8a49868645c282422ee12001e1a16559291d14e4e0a8a48c68605c28241aee12001e1a56159251d14e8e0a8a48c68605828241eee12001e1a1655d2918e4e0d0a8a09868645c282416ee12001e1a561251d14e8d8d4a8a09c686458282422ee12001e1a961251d14e4d8d4a8a09868645c282422ee12001a19d655d2920e8e4d0a8a09468645824201eee12001a1655d59291d18e4e0a8a08c68645c282422ee12001a1655d291d18e8e0d4a4a09868645c282422ee12001a19d655d2918e8e0d0a8a49468645c282422ee12001e1a1615d251914e8e0a8a48c68645828241eee12001e1a16159251ce8e0d4a8a49868645c282412ee12001a19d615d2520e8e4d0a8a49468645828201eee12001a19d615d251d14e8e0a8a48c686458282422ee12001a19d615d2520e8e4d0a8a09868645428241eee12001a5615d59211d18e8e0a8a48c68645c282422ee12001a5615d211d18e8e0d4a8a49868645c282422ee120019d615d592520e8e4d0a8a09c686458282422ee12001e1a5a1692914e4dcd4a89c90686458282422ee12001e9e1a5652918e8d4d0a4a09468605828241eee12001e9a56959251ce4e0d0a8a09868605428241eee12001e1a9a1692914e4dcd0a49c94686458282422ee12001e1a969251d14e8e0d4a49c98686458282422ee12001a9a169251d14e8dcd4a4a09c686458282422ee12001a99d69251d14e8e0d4a4a09c686458282422ee12001a19d695d2920e4dcd8a8a494686450282422ee12001e1a56159291d14e4e0a8a48c68605828241eee12001e1a1655d291914e4e0a8a48c68605c28241aee12001e1a56159251d14e8dcd8a8a0686448282422ee12001e1a1655d2518e8e0d0a8a09868645c282416ee12001e1a169251d14e4d8d4a8a09868645c282422ee12001e5a169251914e0dcd4a8a09868645c282422ee12001a19d655d2520e8e0d0a8a09468645828241eee12001a19d655d291d14e4e0a8a08c686458282422ee12001a5615d59291d18e4e0a8a08c68645c282422ee12001a1615d251d18e8e4d4a8a09868645c282422ee12001e5a969251914e8e0d4a8a09864605c28241eee12001e1a99d695d28e4e0d0a4a09068645428241aee12001a99d695d2520e8e0d0a4a09c68645428241aee12001e19d69592918e4e0dca8a490686454282422ee12001e1a1655d59291d18e4e0a8a068644828240eee12001e1a96159251d14e4e0a8a48c68605c28241aee12001e5a16559211d14e8e0a8a48c68605828241eee12001e1a569211914e8e4d8a8a49464605c28201eee12001a19d655d592520e8e0d0a8a068644828241eee12001a1655d592920e8e4d0a8a09864605c28241eee12000019d6561211d18e8d4a8988c68645c282421efb100001e15d59251914e8d8a8a08c68645c282421efb1001e1a16959291ce4dcd8a8a490686454282422ee12001e1a19d692918e4dcd4a8a490686454282422ee12001e1a19d6959291ce8e0a8a48c686450282416ee12001e1a19d6559291ce8e0a8a48c686450282416ee12001e5e1a9692514e4d8d0a8a09468605828241eee12001e1a19d692514e8d8d0a8a49468645c282422ee12001e1a19d692914e4d8d0a8a49468645c282422ee1200001a59d61211d14e8d4a8a48c685c58282421efb1000019d611d1914e8e0d4a8a49868645c282421efb1001e1a19d692518e8dcd4a8a490686454282422ee1200001e5a16159251ce8d0a8948c685c58282421efb1000019d5d592520e8e4d0a8a09468605828241defb1000019d6559211ce8dcd8a8a090686454282421efb1001e1a19d652914e8d8d0a8a49468645c282422ee12001e1a19d652918e8dcd4a8a490686454282422ee12001e9a569251914e8e0d8a8a09464605c28241eee12001e9a56559251ce8e0d0a8a09468605828241eee12001e1a9655d2518e8e0d0a8a09c68645428241aee12001e1a569251d14e8e0d8a8a09c686458282416ee12001e5a969592520e8e0d0a89c9864605428241eee12001a56959291d14e4e0dca8a09c686458282422ee12001e9e1a5692518e8d4d0a4a09468605828241eee12001e9a56559291ce4e0d0a8a09468605828241eee12001a5695d292118e4e0dca8a09c68645428241aee12001e1a9655d2918e4e0d0a8a09c68645428241aee12001e5a569592520e8e0d0a89c9468605828241eee12001e1a569291914e4dcd4a8a09c686458282422ee12001e5a19d692920e8e4d0a8989468605428241eee12001a5a19d69291ce8e0d0a89c94686454282422ee12001e9e1a5652518e8d4d0a8a09468605828241eee12001a9655d292118e4e0dca8a09c68645428241aee12001e1a5695d2918e4e0d0a8a09c68645428241aee12001e5a569592520e8e0d0a89c9868605428241eee12001e1a565291914e8dcd4a8a09c686458282422ee12001e5a19d692914e8d8d4a8a09068645c282422ee12001e1a5655d2918e8e0d0a8a09c68645428241aee12001e1a565292114e8dcd8a8a09c68645428241aee12001e5a19d692918e8e0d0a8a09468645428241eee12001e5a169592918e8dcd4a8a09068645c282422ee12001e9a565251914e8e0d4a8a09868605c28241eee12001e1a5695d2518e8e0d0a8a09c68645428241aee12001e1a569251d18e8e0d4a8a09c686458282416ee12001e5a969592520e8e0d0a49c9868605428241eee12001e1a569251914e8dcd4a8a09c686458282422ee1200225e1a59d6928e8d4d0a89890685c54282422ee1200001615d59251d18e8d8a8a08c68645c282421efb100001e19d65211914e8d8a8948c68645c282421efb100001a5615d211d18e8d4a8988c68645c282421efb1000019d6559211d14e8d8a8a08c68645c282421efb1001e1a99d652914e8dcd0a4a094686458282422ee12001e1a99d692914e4dcd4a4a090686458282422ee12001e1a969291d14e4e0d4a49c98686458282422ee12001e9a965251914e8dcd4a4a09c686058282422ee12001a96959251d18e4e0d4a8a09c68645c282422ee12001e1a59d6959291ce8e0a8a48c686450282016ee12001e1a59d696128e4dcd0a8a090686458282416ee12001a19d6959291ce4e0dca8a494686450282422ee12001e5e1a9692514e8d8d0a4a09868605428241eee12001a99d69291d14e4e0d4a4a09c686458282422ee12000019d6559211d14e8e0a8a48c68605828241defb1000015d59211d18e8e0d4a8a49868645c282421efb1001e1a59d692914e4dcd4a8a090686458282422ee12001e19d69291914e4e0d8a8a49468645c282422ee12000019d615925211ce8d4a8a48c68645828201defb100001e1a56159251ce8d0a8948c685c58282421efb1000015d59252118e8e4d4a8a09868605c28241defb1001a19d69592520e8dcd0a8a49468645c282422ee12000019d615925211ce8d4a8a48c685c58282421efb100001a15d59251d14e8e0a8a48c68645828201defb1000015d59211914e8e4d8a8a09c68645c282421efb1001e5e1a5692918e8d4d0a4a09468605828241eee12001e5a569291914e8e0d8a8a09464605c28241eee12001e5e1a5692518e8d4d0a8a09868605428241eee12001e1a59d692914e8dcd4a4a090686458282422ee1200001a19d5d252114e8d4a8a48c68645828201defb1000019d6559211ce8e0d4a8a49068605828241defb1000019d61251914e8dcd4a8a09868645c282421efb100001e1a1591d14e8d4d0a8a49868645c282421efb1001a19d69252114e8dcd4a8a49868645c282422ee12001a19d6559291ce8e0d0a8a49468645c282422ee12001e5e1a5652914e8d8d0a8a09468605828241eee12001e5a569251d14e8d8d4a8a09868605c282422ee1200001a19d6561251ce8d0a8948c685c58282421efb100001e1a559211d14e8d4a8a48c68605828241defb1000019d6559211ce8e0d4a8a09068645828241defb100001e159251914e8dcd8a8a09468645c282421efb1000019d6159251ce8dcd8a8a090686454282421efb1000019d61251914e8dcd8a8a49468605c282421efb1000019d611d1914e8e4d4a8a09c686458282421efb1000019d6559211ce8d8d4a8a09068645c282421efb1001a59d69251d14e8e0d4a8a09c686458282422ee12001e5a565291914e8e0d4a8a09868605c28241eee12001a59d69291d14e4e0d4a8a09c686458282422ee12001e5a569291914e4e0d4a8a09868605c28241eee120019d615d592920e8e4d0a8a49868645c282422ee12001a5695d292114e4dcd8a8a09c686458282422ee12001e5a569251914e8e0d8a8a09468605c28241eee12001e19d65592918e8e0d0a8a49468645c282422ee12001e1a569291d14e4e0d4a89c98686458282422ee12001e5a56959251ce8e0d0a8a09868605428241eee12001e5a56959291ce4e0d0a8a09868605428241eee12001a59d6561291ce8e0d0a8a09c68645428241aee12000019d6559211ce8d4d0a8a09868645c282422ee1100001a15d59211ce8d4d0a8a49868645c282421efb1000019d61251914e8d8d4a8a09c68645c282421efb1001e9a969251914e4e0d4a4a09868605c28241eee12001e9a969251914e4e0d8a8a09464605c28241eee12001e1a9695d291ce4e0d0a4a09868645428241aee12001e1a99d652914e8dcd4a4a090686458282422ee12001a9655d292114e4dcd8a8a09c686458282422ee12001a9655d291d14e4e0d8a8a09c686458282422ee12001a19d69252114e8dcd8a8a49468645c282422ee12001a9655d292114e8dcd8a4a09c686458282422ee12001a9655d291d14e8e0d8a4a09c686458282422ee12001a56959292114e8dcd8a4a09c68645c282422ee12001655d59292118e8e0dca8a49868645c282422ee12001e1a59d69291ce8d8d0a8a094686454282422ee12001e5a969251914e4e0d8a8a09468605c28241eee12001e9a569251914e4e0d4a8a09868605c28241eee12001e1a9655d291ce4e0d0a8a09868645428241aee12001e1a59d652914e8dcd4a8a090686458282422ee12001e1a5695d291ce4e0d0a8a09868645428241aee12001e1a99d652514e8dcd4a8a090686458282422ee12001a5655d291d14e8e0d8a8a09c686458282422ee12001a56559291d18e8e0d4a8a09c68645c282422ee12001a19d65292114e8dcd8a8a49468645c282422ee12001e9e1a5692514e8d8d0a4a09468605828241eee12001e9a56959251ce8e0d0a4a09468605828241eee12001e1a9695d251ce8e0d0a4a09868645428241aee12001e1a965291d14e8e0d4a49c98686458282422ee12001e1a96559251ce8dcd4a8a090686458282422ee12001e1a96559251ce8dcd0a8a094686458282422ee12001a9a1655d251ce8dcd4a8a090686458282422ee120019d695d252118e8e0d8a8a49468645c282422ee12001a19d69592920e8dcd4a8a49068645c282422ee12001a19d6959291ce8e0d0a8a49468645c282422ee12001e9e1a9692518e8d4d0a4a09464605828241eee12001e9a56959291ce4e0d0a4a09468605828241eee12001a9a1695d251ce8e0d0a4a09c68645428241aee12001a99d65291d14e8e0d4a4a09c686458282422ee12001e1a96959251d14e4dca8a08c686458282422ee12001e1a569291914e4e0d4a89c9868645c282422ee12001e1a96959251ce8dcd0a4a094686458282422ee12001a99d655d251ce8e0d0a8a094686458282422ee12001a9a1655d291d14e8dca4a08c686458282422ee120019d6961291d18e4e0d8a8a49468645c282422ee12001e1a59d692920e8e4d0a89894685c54282422ee12001e1a59d692918e8e0d0a89c94686454282422ee12001e9e1a9692518e4d4d0a4a09468605828241eee12001e1a5695d251ce8e0d0a8a09868645428241aee12001e1a565291d14e8e0d4a89c98686458282422ee12001a19d655d2920e8dcd8a8a494686450282422ee12001e1a56959251ce8dcd4a8a090686458282422ee12001e1a569251914e8e0d4a89c9868645c282422ee12001e1a56959251ce8dcd0a8a094686458282422ee12001e16559291d18e8e0d8a8a49468645c282422ee12001e1a99d696128e4dcd0a4a09068645428241aee12001e1a99d652914e4dcd0a8a094686458282422ee12001a19d695d2518e8e0d0a8a49468645c282422ee12001a19d65291d14e8e0d4a8a49868645c282422ee12001e19d69612518e8d8d0a8a49468645c282422ee120019d615929211ce8e4d8a8a49468645c282422ee12001e1a569592918e8dcd4a8a09068645c282422ee12001a19d69291914e8e4d4a8a09c68645c282422ee12001a19d695d291ce8e4d0a8a494686058282422ee12001e9e1a5692514e8d8d0a4a09868605428241eee12001e9a565291914e4e0d8a8a09468605c28241eee12001e1a59d696124e8dcd0a8a090686458282416ee12001e1a9a1695d24e4dcd0a8a09068645428241aee12001e1a59d652914e8dcd0a8a094686458282422ee12001e1a9655d2520e8e0d0a89c9868645428241aee12001e1a965251d14e8e0d4a89c98686458282422ee12001a59d695d2520e8e0d0a8a09c686458282416ee12001a59d65291d14e8e0d4a8a09c686458282422ee12001a99d65251d14e8e0d4a8a09c686458282422ee12001e19d65592918e8e0dca8a494686450282422ee120019d6559292118e8e0dca8a49468645c282422ee12001e1a59d692920e8e4d0a8a094686454281c1aee1200001615d59251d18e8e0a8a48c68605828241defb1001a19d69291914e4e0dca8a49468645c282422ee1200001a19d655d2520e8d0a8948c68645828201defb1000015d59252118e8e0d4a8a09868645c28241defb1001a9a165291d14e8dcd4a4a09c686458282422ee12001e1a965291d14e8dcd4a4a098686458282422ee12001e1a569592918e8dcd0a89c94686460282422ee12001a19d69291914e4dcd4a8a49c686460282422ee12001e1a59d695d24e8e0d0a8a090686458282416ee12001e1a9a1652914e4dcd0a89c94686458282422ee12001e1a9a1652514e8dcd0a89c94686458282422ee1200001a5615d211d18e8d4a8a48c68605828241defb1000019d615925211ce8d4a8a48c68605828241defb100001e5a159211d14e8d4a8a48c685c58282421efb100002259d591d14e8e0d4a8a09068645828241defb1000015d59252118e8e4d4a89c9868605c282421efb1000019d615d2518e8d8d4a8a09068645c282421efb1000015d59211d18e8e4d4a8a09c686458282421efb100001a15d251914e8dcd8a8a49468605c282421efb1001e16959252118e8dcd8a8a49468645c282422ee12001e19d69251914e8e0d8a8a49468645c282422ee12001e5a565291914e8dcd4a8a09868605c282422ee12001e5a965291d14e8d8d4a4a09868605c282422ee12001e1a565291914e8dcd8a8a09468645c282422ee12001a19d6959291ce8e4d4a8a49068605c282422ee12001a19d6559291ce8e0dca8a494686450282422ee120019d6959292114e4e0dca8a49868645c282422ee120019d6959292118e4e0dca8a49468645c282422ee12001e5e1a5692514e8d8d0a8a09868605428241eee12001e19d69592518e8e0d0a8a49468645c282422ee12001a19d615d2914e8e4d0a8a49868645c282422ee1200001a59d61211d14e8d4a8a48c68605828241defb100001e159251914e8dcd4a89c98686460282421efb1000019d6159251ce8d8d4a8a09068645c282421efb1000019d615d2518e8d8d0a89c94686460282421efb1001e5a565291d18e8e0d4a8a09468605828241eee12001a9655d252118e8e0dca8a09c68645428241aee12001e5a569291d14e4e0d4a8a09868605828241eee12001e1a565291d14e8dcd4a8a098686458282422ee120019d615d592918e8e4d0a8a49c686460282422ee12001a5695d252118e8e0dca8a09c68645428241aee12001e5a569251d14e8e0d8a8a09868605428241eee12001e5a56559291ce8e0d0a8a09468605828241eee12001a5a1695d251ce8e0d0a8a09c686458282416ee12001e5a56959291ce8e0d0a4a09468605828241eee12001e1a16559291ce8dcd8a8a494686450282422ee12000019d6159251ce8d8d0a89c94686460282421efb1000019d6159251ce8d4d0a8a09868645c282421efb1000019d655d2118e8d8d4a8a09068645c282421efb1000019d6159251ce8d4d0a89c98686460282421efb1000019d5d592520e8d4d0a8a09868645c282421efb10019d6959291d14e8e0d8a8a49c686460282422ee120019d5d59292114e8e4d8a8a49c686460282422ee12001a56559291d14e8e0dca8a09c686458282422ee12001a56959251d14e8e0dca8a09c686458282422ee12001a5655d292118e8e0dca8a09c68645428241aee12001a5655d292114e8dcd8a8a09c686458282422ee12001e19d65291914e8e0d8a8a49468645c282422ee12001e9a969251d14e4d8d4a4a09868605c282422ee12001e1a96559291d14e8dca4a08c686458282422ee12001e1a565291914e8dcd4a89c98686460282422ee12001a9695d252114e4dcd8a8a09c686458282422ee12001a19d69251d14e8dcd8a8a494686460282422ee12001a9655d292114e4e0d8a89c9868645c282422ee12001a9655d291d14e4dcd8a8a098686460282422ee12001655d59291d18e8e0d8a8a49c686460282422ee12001a19d6959291ce8dcd4a8a490686460282422ee12001a99d69251d14e4e0d4a8a09c686458282422ee12001a56959252114e8dcd8a8a09c68645c282422ee12001a56959251d14e8dcd8a8a09c686460282422ee12001a19d695d2918e4e0d0a8a49468645c282422ee12001a19d695d2918e4dcd0a8a494686460282422ee12001a19d65291914e8dcd4a8a49c686460282422ee120019d6959252114e8e0dca8a49868645c282422ee120019d6559291d14e8e0d8a8a49c686460282422ee120019d6559291914e8e0dca8a49c686460282422ee120019d6159291d14e8e4d8a8a49c686460282422ee12001a9695d292114e4dcd8a4a09868645c282422ee12001a16959251d14e8dcd8a8a49c686460282422ee120019d6959251d14e8e0d8a8a49c686460282422ee120019d6159291914e8e4dca8a49c686460282422ee12001e5a969251914e8dcd4a4a09868605c282422ee12001e1a96959251d14e8dca4a08c686458282422ee12001e1a569291914e4dcd4a89c98686460282422ee12001a99d655d291ce4e0d0a8a094686458282422ee12001a5655d292114e8dcd8a89c98686460282422ee12001a1695d251d18e8dcd8a8a494686460282422ee12001a56561291d14e8dcd8a8a09868645c282422ee12001a5655d291d14e8dcd8a8a098686460282422ee120019d6559292114e8dcd8a8a49c686460282422ee12001a19d69291914e8dcd4a8a49c686460282422ee12001a99d695d291ce4e0d0a4a094686458282422ee12001a5695d252114e8dcd8a89c98686460282422ee12001a9695d252114e8dcd8a4a09c686458282422ee12001a56959291d14e8dcd8a4a09c686460282422ee120019d6959291d18e4e0dca8a494686460282422ee12001a9655d291d14e8dcd8a4a098686460282422ee120019d6959252114e8dcd8a8a49c686460282422ee12001695d59291d18e4e0d8a8a49c686460282422ee12001e1a59d692914e8d8d0a89c94686460282422ee12001e1a56959291d14e8dca4a08c686458282422ee12001e1a569251914e8dcd4a89c98686460282422ee12001a59d695d291ce4e0d4a8a090686458282422ee12001a1655d291d18e8dcd8a8a494686460282422ee12001a5695d252114e8dcd8a8a09c686458282422ee12001a56559291d14e8dcd8a8a09c686460282422ee12001a19d65291d14e8dcd8a8a494686460282422ee120019d6559291d18e8e0dca8a494686460282422ee12001e1a969251d14e4e0d4a89c98686458282422ee12001e1a969251914e4e0d4a89c9868645c282422ee12001e1a969251914e4dcd4a89c98686460282422ee12001e19d69592918e4e0d0a8a49468645c282422ee12001a19d695d2518e8dcd0a8a494686460282422ee12001e19d65291914e8d8d4a8a49c686460282422ee120019d6559292114e8e0dca8a49868645c282422ee12001a16559291d14e8dcd8a8a49c686460282422ee12001e16559291914e8dcd8a8a49c686460282422ee12001a15d59291d14e8e4d8a8a49c686460282422ee12001e5e1a9692518e8d4d0a4a09868605428241eee12001e1a9655d251ce8e0d0a8a09868645428241aee12001e1a5a1652914e8dcd4a89c90686458282422ee12001e1a965291d14e4e0d4a89c98686458282422ee12001a59d6961251ce8e0d0a8a09c686458282416ee12001a5a165291d14e8dcd4a8a09c686458282422ee12001a99d65291d14e4e0d4a8a09c686458282422ee12001a19d695d2520e8dcd8a8a494686450282422ee12001a59d655d291ce8e0d4a8a090686458282422ee12001a5a1655d291d14e8dca8a08c686458282422ee120019d655d292118e8e0d8a8a49468645c282422ee120019d6561291d18e8e0d8a8a49468645c282422ee1200225a165211d18e8dcd4a8a09868645428241eee1200225a1655d2918e0dcd0a8a49468605828241eee1200225a1655d2118e8dcd0a8a49468605828241eee12002259d6159251ce8e0d4a8a49068605828241eee1200269a5695d291ce8e0d0a8a094645c5824201aee1200225a1655d291ce0dcd8a8a49468645028201aee12002256159251d18e8e0d4a8a09868645c28241eee1200225a161291914e4dcd4a8a09868645c28241eee12002256159251d14e8e0d8a8a09868645c28241eee1200225a161211914e8dcd4a8a49868645c28241eee1200225a169211914e4dcd4a8a09868645c28241eee1200225a165211914e8dcd4a8a09868645c28241eee12002259d61211914e8e0d4a8a49868645c28241eee1200001e1a56559211d14e8a8988c685c4c282421771100225a961211914e4dcd4a8a09868645c28241eee1200225a169211d18e4dcd4a8a09868645428241eee1200225a961211914e0dcd4a8a49868645c28241eee1200225e1a9652914e0dcd0a4989468605c28241aee1200225e5a9612114e0d8d0a89c9468645c28241aee1200225e1a9612514e4d8d0a89c9468605c28241aee1200225a9655d2118e0dcd0a8a49468605828241eee1200225e9a9612514e0d8d4a49c9068605828241eee1200225e1a9652914e0dcd4a4989068605c28241aee1200225a1695d2118e4dcd0a8a49468605828241eee1200269e1a569251914e8e0a89c8c645c58282016ee1200225e1a9652514e0dcd4a8989068605c28241aee1200225e5a9612114e0dcd0a8989468645c28241aee1200001e1a16559251d14e8a8988c685c4c282421efb100225e1a9612914e0dcd4a4989068645c28241aee1200225e9a9612114e0dcd0a4989468645828241eee1200225a1695d2118e0dcd0a8a49468645828241eee1200269e1a565251914e8dca8a08c685c5428201aee1200225e1a9612514e0dcd4a8989068645c28241aee12001a16159251d14e8e0d8a8a49c68645c282422ee12001e5a169211914e4dcd4a8a09868645c282422ee12001e1a561251914e8dcd4a8a09c686458282422ee12001a1655d211d18e8e4d4a8a09868645c282422ee12001e1a965211d14e4d8d4a8a09c686458282422ee12001e9e1a5692518e8d4d0a4a09868605428241eee12001e5a16159251d14e8e0a8a48c68605828241eee1200001e1a56159251d14e8a8988c685c4c282421efb100001a5a1615d251d14e8a8988c685c4c282421efb100001a1655d5925211ce8a8988c685c4c282421efb1001a56159211d14e8e4d8a8a09c68645c282422ee12001a16159211d14e8e4d8a8a49c68645c282422ee12001a1655d211d18e8e4d4a8a49868605c282422ee12001e1a569211914e0dcd4a8a49c686458282422ee12001e1a561211914e8dcd4a8a49c686458282422ee12001a5615d211d18e8e4d4a8a49868605c282422ee12001e5a961211914e0dcd4a8a49868645c282422ee12001e5a969251d14e8d8d4a4a09868605c282422ee12001e1a969291914e4dcd8a4a09468645c282422ee12001e1a561211d14e8d8d4a8a49c686458282422ee12001e9e1a5692514e4d8d0a8a09868605428241eee12001e9e1a5692914e8d8d0a4a09864605428241eee12001e1a56159211d14e8e0a8a48c68645c28241aee1200001a5615d59211d18e8a89c8c68644c282421efb100001615d59251d18e8e0a8a48c685c58282421efb100001615d59211d18e8d8a8a48c68645c282421efb100001a5615d211d18e8d4a8a48c68645828201defb1000015d59211d18e8e4d4a89c98686460282421efb100002255d591d18e8d4d0a8a09868645c282421efb1001e9a965291914e8dcd4a4a09864605c282422ee12001e9a969251d18e4e0d4a4a09468605828241eee12001a96561291d14e4e0d8a89c9868645c282422ee12001a9a169251d14e4dcd4a8a09c686458282422ee12001a9695d292114e4dcd8a49c98686460282422ee12001e9a969251d14e8d8d4a4a09864605c282422ee12001e9a569291d18e4e0d4a4a09468605828241eee12001e9a969291d18e4e0d4a4a09464605828241eee12001a96959252114e8dcd8a4a09c68645c282422ee12001e5a969291d18e4e0d4a4a09468605828241eee12001e1a969251d14e4dcd4a8a098686458282422ee12001e5e1a5a1692914e8d8a89c8c686050282416ee12001e5e1a9692914e8d8d0a4a09464605828241eee12000019d615d59252118e8a89c8c68644c282421efb100001e19d6159251914e8a89c8c68644c282421efb100001a15d59251d14e8e0a8a48c685c58282421efb100001e15d59211914e8d8a8a48c68645c282421efb100001a59d61211d14e8d4a8a48c68645828201defb10000161591d1914e8dcd8a8a49c686460282421efb1000019d6159211d14e8d8a8a48c68645c282421efb1000019d611d1914e8d8d4a8a49c686460282421efb100001a15d59251d14e8e0a8a48c68605828241defb100001e159251914e8dcd8a8a49468605c282421efb1001a5a19d692914e8dcd4a8a09068645c282422ee12001a96959291d14e4e0dca4a09c686458282422ee1200269e1a969291914e4e0a49c8c645c5428201aee120019d6961251d18e8e0d8a8a49468645c282422ee12001a5695d292114e4e0d8a89c9868645c282422ee12001a5695d292114e4dcd8a89c98686460282422ee12001e5a969251914e4dcd4a8a09c686058282422ee12001e1a969251914e8dcd4a4a09c686458282422ee12001e5a969251914e8dcd4a4a09c686058282422ee12001e9a569251d14e4e0d8a8a09868605428241eee1200225e5a59d652914e8d8a8a09068604c281c16ee120019d6959292114e4dcd8a8a49c686460282422ee12001a56959252118e8dcd4a8a09c68645c282422ee12001a9a165251d14e8dcd4a8a09c686458282422ee12001e5a965251914e8dcd4a8a09c686058282422ee12001e1a965291914e8dcd4a4a09c686458282422ee1200225e5a5655928e8e0d0a89c90685c5428201aee12001e1a969291914e4dcd4a4a09c686458282422ee12001a19d69292114e4dcd8a8a49468645c282422ee12001a9655d252114e8dcd8a8a09868645c282422ee12001e5a569291d14e4e0d8a8a09868605428241eee12001e5a965291d14e8d8d4a4a09c686058282422ee12001e5a569291d14e8d8d4a4a09868605c282422ee12001e9a565291d18e4e0d4a8a09468605828241eee1200225e5a59d6528e8d8d0a8a090685c54282016ee12001e9a569291d14e4e0d8a4a09468605828241eee12001e1a569291914e8dcd4a4a09c686458282422ee12001e1a569291914e4e0d8a89c9468645c282422ee12001e1a965251d14e8dcd4a8a098686458282422ee12001e9a965251d14e8d8d4a4a09c686058282422ee12001e9a56559291ce8e0d0a4a09868605428241eee1200225e5a5a19d6528e8d0a89490685c4c282016ee12001e1a5a19d692914e8dca8a48c686054282412ee12001e9a56959291ce8e0d0a4a09864605428241eee1200225e5a5a1655d28e8d0a89890685c4c282016ee12001e1a9655d2918e8e0d0a4a09c68645428241aee12001e5e1a5692918e8d4d0a4a09868605428241eee12001e1a96959251ce8dcd4a4a090686458282422ee12001e1a19d692918e8e4d0a89c94686454282422ee12002259d6959291ce8e0d0a8a494685c58282422ee12001e1a19d692914e8d8d0a8a49468645c282422ee12001e5a19d692914e8e0d4a8a49068605828241eee12001e5a169291914e8dcd4a8a09868645c282422ee12001e1a59d692918e8e0d0a8a09468645428241eee12001e1a5695d291914e8e0a8a48c685c58282422ee12001e1a59d692914e8d8d4a8a09068645c282422ee12001e1a569291914e8dcd4a8a09868645c282422ee12001e1a59d692914e8e0d0a8a494685c58282422ee12001a19d695d291ce8e0d4a8a490686458282422ee12001a19d6961291ce8e4d0a8a494685c58282422ee120019d6961292514e8e0d8a8a09c68645828241eee120019d6961292514e8dcd8a8a09868645c282422ee12001e1a59d692920e8e4d0a8989468605428241eee12001e5a16959291ce8e0d0a8a494685c58282422ee12001a19d69291d14e8e0d4a8a49868645c282422ee12001a19d69291d14e8e4d4a8a09868645c282422ee120019d6959292114e8e4d8a8a09c68645c282422ee12001695d59292118e8e4d8a8a09c68645c282422ee1200269e1a9692914e8d8d0a49c9464605824201eee1200269e1a5692918e8d4d0a49c9868605424201eee1200269a96959251ce4e0d0a89c9468605824201eee12001e5a969291914e8dcd4a4a09c646058282422ee12001e1a59d692914e8e0d4a8a49068605828241eee1200269a969291914e4dcd4a8a09864605c24201eee12001e1a569291914e8dcd4a89c98686460282422ee12001a19d695d2920e8e4d0a8a49468645828201eee120019d6961292514e8e0d8a8a09868645c28241eee12001a19d69291d14e8e4d4a8a49868605c282422ee12001a19d69291d14e8e4d4a89c98686460282422ee120019d6959292114e8e0d8a8a49c68645c282422ee120019d6959292114e8dcd8a8a49c686460282422ee12001695d59292118e8e0d8a8a49c68645c282422ee1200269a569251d18e4e0d8a89c9468605428201eee1200269a569251914e4dcd8a8a09468605c28201eee1200269a565592920e8dcd0a49c9468605828201eee1200269e1a5692518e8d4d0a4a098685c5428201eee1200269e1a5692514e4d8d0a89c9868605428201eee1200269a565251914e8dcd4a8a09868605c28201eee120022a25e1a16924e4d8d0a89894645c50281c16ee12001e5a969251d14e8d8d4a4a09c686058282422ee12001e9a965251914e4dcd4a8a09868605c282422ee12001e5a965251d14e8d8d4a8a09c686058282422ee120022a25e1a19d6924e8d4a4908c645850281c16ee12001e5e1a5a16928e8d4d0a89890685c54282422ee12001e1a5a19d6928e8d4d0a89c94686450282422ee12225e9a969291914e8dcd4a8a09868645c282422ee13001e9a95d592920e8e4d0a8a09868645c282422ee12001e9a959292118e8e4d4a8a09c68645c282422ee12001e9a969591d14e8e0d8a8a49c686460282422ee1226a25e5e1a59d6928e8d4a8908c685850282016ee1326a25e5a5a19d655d28e8a8908c68545028200eee13
def b12 : ℕ := 0x269a15d592d1cece0d0a49c946860582c28257712001ad9d695d251ce4e0d0a8a0946c60582c2826ee12002699d615d592d18ecdca4a08c6860502c2826ee12001615d59251d18e8e0d8aca49c6c68602c2826ee12001a19d6959251d14e4dcaca08c6c68602c2826ee12002699d615d5924ecd8d0a8a0906c605c2c2826ee1200269e19d61592514e8d8ac9c8c6c60502c2826ee1200269a15d592d14e4dcd0aca09868605c2c2826ee1200269615d592d18ecdcd0a4a09868605c2c2826ee12001e1a965592d1cece0d0a49c946860582c2826ee1200269615d592918e4dcd0aca0986c605c2c2826ee12001695d592d1d18e4e0d8a4a09c6c68602c2826ee12001655d59291d18e4e0dcaca0986c68602c2826ee12001655d59251d18e8e0d8aca09c6c68602c2826ee12002699d61592d1cece0d0a49c946860582c2826ee12002699d61592d1cece0d0a4989468605c2c2826ee12001a59d695d2d1ce4e0d4a8a0906c60582c2826ee12001ad9d655d251ce8e0d0a8a0946c60582c2826ee12001ad9d655d291ce4e0d0a8a0946c60582c2826ee12002699d61592d14e4dcd0aca09868605c2c2826ee1200269a15d59251cece0d0ac989468605c2c2826ee1200269a15d592514ecdcd0aca09868605c2c2826ee12001e1a5652d1d14e8e0d4a89c986c60582c2826ee12001e1a565291d14e8e0d4ac9c986c60582c2826ee120019d6159251d14e8e0d8aca49c6c68602c2826ee120019d6559252118e8e0dcaca09c6c68542c2826ee12001a1655d292114e4dcd8ac9c986c68602c2826ee12001e1a56959251ce8e0d0ac9c946c60582c2826ee12001e1a56959251cece0d0a8a0986c5c542c2826ee12001a59d655d2d1ce8e0d4a8a0906c60582c2826ee120019d615d291914e4e0d8aca89c6c64602c2826ee12001e1a56959291ce4e0d0ac9c946c60582c2826ee12001e1a569592520ecdcd0a8a0986c5c542c2826ee12001e1a56959251cece0d0a8a0946c5c582c2826ee12002695d592d2114e4dcd8a8a09c6c60582c2826ee12002699d61592d14ecdcd0a8a09864605c2c2826ee12001e1a565291d14ece0d4a89c986c60582c2826ee12001a56959252114ecdcd8a8a09c6c605c2c2826ee1200269a19d615d2514e8d8ac9c8c6c60502c2826ee12002695d592d2114ecdcd8a4a09868605c2c2826ee12001e1a569592520ecdcd0a8a0946c5c582c2826ee1200269a19d615d24ecd4d0ac989068605c2c2826ee1200269a19d615d2ce4d8d0ac949068605c2c2826ee12001a56959251d14e8e0d8aca09c6c605c2c2826ee12001e1a565291d14e8dcd4aca0986c60582c2826ee1200269a19d615d2ce4d4d0a898906c605c2c2826ee12002699d61592514e8d8d0aca09c6c605c2c2826ee12001e1a569592d1cece0d0a49c946860582c2826ee12002699d615d5924ecd8d0aca09068605c2c2826ee12001e1a565291914e8dcd8aca0946c605c2c2826ee12001e1a569251d14e8dcd4aca0986c60582c2826ee12002699d61592d14ecd8d0a4a09c68605c2c2826ee1200269e19d61592518e8d4d0ac9c6c60482c2826ee1200269a15d592d14ecdcd0a8a09864605c2c2826ee12001e1a56559291ce8e0d0ac9c946c60582c2826ee12002699d615d5924e8d8d0aca0906c605c2c2826ee12001a59d655d2d1d14e8e0a8a0986c604c2c2826ee12
/- Check a small interval at a time. An abbreviation elaborates the
certificate body before processing the next interval, so the expensive
kernel reductions do not accumulate as pending theorem proofs. The join
lemmas combine the adjacent intervals without recomputing the tables. -/
abbrev a4_0 : Accepted 4 b4 0 1 := acceptRange (by decide +kernel)
lemma a4 : Accepted 4 b4 0 1 :=
  a4_0
abbrev a5_0 : Accepted 5 b5 0 1 := acceptRange (by decide +kernel)
lemma a5 : Accepted 5 b5 0 1 :=
  a5_0
abbrev a6_0 : Accepted 6 b6 0 3 := acceptRange (by decide +kernel)
lemma a6 : Accepted 6 b6 0 3 :=
  a6_0
abbrev a7_0 : Accepted 7 b7 0 5 := acceptRange (by decide +kernel)
lemma a7 : Accepted 7 b7 0 5 :=
  a7_0
abbrev a8_0 : Accepted 8 b8 0 15 := acceptRange (by decide +kernel)
abbrev a8_15 : Accepted 8 b8 15 3 := acceptRange (by decide +kernel)
lemma a8 : Accepted 8 b8 0 18 :=
  (acceptJoin a8_0 a8_15)
abbrev a9_0 : Accepted 9 b9 0 15 := acceptRange (by decide +kernel)
abbrev a9_15 : Accepted 9 b9 15 15 := acceptRange (by decide +kernel)
abbrev a9_30 : Accepted 9 b9 30 15 := acceptRange (by decide +kernel)
abbrev a9_45 : Accepted 9 b9 45 11 := acceptRange (by decide +kernel)
lemma a9 : Accepted 9 b9 0 56 :=
  (acceptJoin (acceptJoin a9_0 a9_15) (acceptJoin a9_30 a9_45))
abbrev a10_0 : Accepted 10 b10 0 8 := acceptRange (by decide +kernel)
abbrev a10_8 : Accepted 10 b10 8 8 := acceptRange (by decide +kernel)
abbrev a10_16 : Accepted 10 b10 16 8 := acceptRange (by decide +kernel)
abbrev a10_24 : Accepted 10 b10 24 8 := acceptRange (by decide +kernel)
abbrev a10_32 : Accepted 10 b10 32 8 := acceptRange (by decide +kernel)
abbrev a10_40 : Accepted 10 b10 40 8 := acceptRange (by decide +kernel)
abbrev a10_48 : Accepted 10 b10 48 8 := acceptRange (by decide +kernel)
abbrev a10_56 : Accepted 10 b10 56 8 := acceptRange (by decide +kernel)
abbrev a10_64 : Accepted 10 b10 64 8 := acceptRange (by decide +kernel)
abbrev a10_72 : Accepted 10 b10 72 8 := acceptRange (by decide +kernel)
abbrev a10_80 : Accepted 10 b10 80 8 := acceptRange (by decide +kernel)
abbrev a10_88 : Accepted 10 b10 88 8 := acceptRange (by decide +kernel)
abbrev a10_96 : Accepted 10 b10 96 8 := acceptRange (by decide +kernel)
abbrev a10_104 : Accepted 10 b10 104 8 := acceptRange (by decide +kernel)
abbrev a10_112 : Accepted 10 b10 112 8 := acceptRange (by decide +kernel)
abbrev a10_120 : Accepted 10 b10 120 8 := acceptRange (by decide +kernel)
abbrev a10_128 : Accepted 10 b10 128 8 := acceptRange (by decide +kernel)
abbrev a10_136 : Accepted 10 b10 136 8 := acceptRange (by decide +kernel)
abbrev a10_144 : Accepted 10 b10 144 8 := acceptRange (by decide +kernel)
abbrev a10_152 : Accepted 10 b10 152 8 := acceptRange (by decide +kernel)
abbrev a10_160 : Accepted 10 b10 160 8 := acceptRange (by decide +kernel)
abbrev a10_168 : Accepted 10 b10 168 8 := acceptRange (by decide +kernel)
abbrev a10_176 : Accepted 10 b10 176 8 := acceptRange (by decide +kernel)
abbrev a10_184 : Accepted 10 b10 184 8 := acceptRange (by decide +kernel)
abbrev a10_192 : Accepted 10 b10 192 8 := acceptRange (by decide +kernel)
abbrev a10_200 : Accepted 10 b10 200 8 := acceptRange (by decide +kernel)
abbrev a10_208 : Accepted 10 b10 208 8 := acceptRange (by decide +kernel)
abbrev a10_216 : Accepted 10 b10 216 8 := acceptRange (by decide +kernel)
abbrev a10_224 : Accepted 10 b10 224 8 := acceptRange (by decide +kernel)
abbrev a10_232 : Accepted 10 b10 232 8 := acceptRange (by decide +kernel)
abbrev a10_240 : Accepted 10 b10 240 8 := acceptRange (by decide +kernel)
abbrev a10_248 : Accepted 10 b10 248 8 := acceptRange (by decide +kernel)
abbrev a10_256 : Accepted 10 b10 256 8 := acceptRange (by decide +kernel)
abbrev a10_264 : Accepted 10 b10 264 7 := acceptRange (by decide +kernel)
lemma a10 : Accepted 10 b10 0 271 :=
  (acceptJoin (acceptJoin (acceptJoin (acceptJoin (acceptJoin a10_0 a10_8) (acceptJoin a10_16 a10_24)) (acceptJoin (acceptJoin a10_32 a10_40) (acceptJoin a10_48 a10_56))) (acceptJoin (acceptJoin (acceptJoin a10_64 a10_72) (acceptJoin a10_80 a10_88)) (acceptJoin (acceptJoin a10_96 a10_104) (acceptJoin a10_112 (acceptJoin a10_120 a10_128))))) (acceptJoin (acceptJoin (acceptJoin (acceptJoin a10_136 a10_144) (acceptJoin a10_152 a10_160)) (acceptJoin (acceptJoin a10_168 a10_176) (acceptJoin a10_184 a10_192))) (acceptJoin (acceptJoin (acceptJoin a10_200 a10_208) (acceptJoin a10_216 a10_224)) (acceptJoin (acceptJoin a10_232 a10_240) (acceptJoin a10_248 (acceptJoin a10_256 a10_264))))))
abbrev a11_0 : Accepted 11 b11 0 8 := acceptRange (by decide +kernel)
abbrev a11_8 : Accepted 11 b11 8 8 := acceptRange (by decide +kernel)
abbrev a11_16 : Accepted 11 b11 16 8 := acceptRange (by decide +kernel)
abbrev a11_24 : Accepted 11 b11 24 8 := acceptRange (by decide +kernel)
abbrev a11_32 : Accepted 11 b11 32 8 := acceptRange (by decide +kernel)
abbrev a11_40 : Accepted 11 b11 40 8 := acceptRange (by decide +kernel)
abbrev a11_48 : Accepted 11 b11 48 8 := acceptRange (by decide +kernel)
abbrev a11_56 : Accepted 11 b11 56 8 := acceptRange (by decide +kernel)
abbrev a11_64 : Accepted 11 b11 64 8 := acceptRange (by decide +kernel)
abbrev a11_72 : Accepted 11 b11 72 8 := acceptRange (by decide +kernel)
abbrev a11_80 : Accepted 11 b11 80 8 := acceptRange (by decide +kernel)
abbrev a11_88 : Accepted 11 b11 88 8 := acceptRange (by decide +kernel)
abbrev a11_96 : Accepted 11 b11 96 8 := acceptRange (by decide +kernel)
abbrev a11_104 : Accepted 11 b11 104 8 := acceptRange (by decide +kernel)
abbrev a11_112 : Accepted 11 b11 112 8 := acceptRange (by decide +kernel)
abbrev a11_120 : Accepted 11 b11 120 8 := acceptRange (by decide +kernel)
abbrev a11_128 : Accepted 11 b11 128 8 := acceptRange (by decide +kernel)
abbrev a11_136 : Accepted 11 b11 136 8 := acceptRange (by decide +kernel)
abbrev a11_144 : Accepted 11 b11 144 8 := acceptRange (by decide +kernel)
abbrev a11_152 : Accepted 11 b11 152 8 := acceptRange (by decide +kernel)
abbrev a11_160 : Accepted 11 b11 160 8 := acceptRange (by decide +kernel)
abbrev a11_168 : Accepted 11 b11 168 8 := acceptRange (by decide +kernel)
abbrev a11_176 : Accepted 11 b11 176 8 := acceptRange (by decide +kernel)
abbrev a11_184 : Accepted 11 b11 184 8 := acceptRange (by decide +kernel)
abbrev a11_192 : Accepted 11 b11 192 8 := acceptRange (by decide +kernel)
abbrev a11_200 : Accepted 11 b11 200 8 := acceptRange (by decide +kernel)
abbrev a11_208 : Accepted 11 b11 208 8 := acceptRange (by decide +kernel)
abbrev a11_216 : Accepted 11 b11 216 8 := acceptRange (by decide +kernel)
abbrev a11_224 : Accepted 11 b11 224 8 := acceptRange (by decide +kernel)
abbrev a11_232 : Accepted 11 b11 232 8 := acceptRange (by decide +kernel)
abbrev a11_240 : Accepted 11 b11 240 8 := acceptRange (by decide +kernel)
abbrev a11_248 : Accepted 11 b11 248 8 := acceptRange (by decide +kernel)
abbrev a11_256 : Accepted 11 b11 256 8 := acceptRange (by decide +kernel)
abbrev a11_264 : Accepted 11 b11 264 8 := acceptRange (by decide +kernel)
abbrev a11_272 : Accepted 11 b11 272 8 := acceptRange (by decide +kernel)
abbrev a11_280 : Accepted 11 b11 280 8 := acceptRange (by decide +kernel)
abbrev a11_288 : Accepted 11 b11 288 8 := acceptRange (by decide +kernel)
abbrev a11_296 : Accepted 11 b11 296 8 := acceptRange (by decide +kernel)
abbrev a11_304 : Accepted 11 b11 304 8 := acceptRange (by decide +kernel)
abbrev a11_312 : Accepted 11 b11 312 8 := acceptRange (by decide +kernel)
abbrev a11_320 : Accepted 11 b11 320 8 := acceptRange (by decide +kernel)
abbrev a11_328 : Accepted 11 b11 328 8 := acceptRange (by decide +kernel)
abbrev a11_336 : Accepted 11 b11 336 8 := acceptRange (by decide +kernel)
abbrev a11_344 : Accepted 11 b11 344 8 := acceptRange (by decide +kernel)
abbrev a11_352 : Accepted 11 b11 352 8 := acceptRange (by decide +kernel)
abbrev a11_360 : Accepted 11 b11 360 8 := acceptRange (by decide +kernel)
abbrev a11_368 : Accepted 11 b11 368 8 := acceptRange (by decide +kernel)
abbrev a11_376 : Accepted 11 b11 376 8 := acceptRange (by decide +kernel)
abbrev a11_384 : Accepted 11 b11 384 8 := acceptRange (by decide +kernel)
abbrev a11_392 : Accepted 11 b11 392 8 := acceptRange (by decide +kernel)
abbrev a11_400 : Accepted 11 b11 400 8 := acceptRange (by decide +kernel)
abbrev a11_408 : Accepted 11 b11 408 8 := acceptRange (by decide +kernel)
abbrev a11_416 : Accepted 11 b11 416 8 := acceptRange (by decide +kernel)
abbrev a11_424 : Accepted 11 b11 424 8 := acceptRange (by decide +kernel)
abbrev a11_432 : Accepted 11 b11 432 8 := acceptRange (by decide +kernel)
abbrev a11_440 : Accepted 11 b11 440 8 := acceptRange (by decide +kernel)
abbrev a11_448 : Accepted 11 b11 448 8 := acceptRange (by decide +kernel)
abbrev a11_456 : Accepted 11 b11 456 8 := acceptRange (by decide +kernel)
abbrev a11_464 : Accepted 11 b11 464 8 := acceptRange (by decide +kernel)
abbrev a11_472 : Accepted 11 b11 472 8 := acceptRange (by decide +kernel)
abbrev a11_480 : Accepted 11 b11 480 8 := acceptRange (by decide +kernel)
abbrev a11_488 : Accepted 11 b11 488 8 := acceptRange (by decide +kernel)
abbrev a11_496 : Accepted 11 b11 496 8 := acceptRange (by decide +kernel)
abbrev a11_504 : Accepted 11 b11 504 8 := acceptRange (by decide +kernel)
abbrev a11_512 : Accepted 11 b11 512 8 := acceptRange (by decide +kernel)
abbrev a11_520 : Accepted 11 b11 520 8 := acceptRange (by decide +kernel)
abbrev a11_528 : Accepted 11 b11 528 8 := acceptRange (by decide +kernel)
abbrev a11_536 : Accepted 11 b11 536 8 := acceptRange (by decide +kernel)
abbrev a11_544 : Accepted 11 b11 544 8 := acceptRange (by decide +kernel)
abbrev a11_552 : Accepted 11 b11 552 8 := acceptRange (by decide +kernel)
abbrev a11_560 : Accepted 11 b11 560 8 := acceptRange (by decide +kernel)
abbrev a11_568 : Accepted 11 b11 568 8 := acceptRange (by decide +kernel)
abbrev a11_576 : Accepted 11 b11 576 8 := acceptRange (by decide +kernel)
abbrev a11_584 : Accepted 11 b11 584 8 := acceptRange (by decide +kernel)
abbrev a11_592 : Accepted 11 b11 592 8 := acceptRange (by decide +kernel)
abbrev a11_600 : Accepted 11 b11 600 8 := acceptRange (by decide +kernel)
abbrev a11_608 : Accepted 11 b11 608 8 := acceptRange (by decide +kernel)
abbrev a11_616 : Accepted 11 b11 616 8 := acceptRange (by decide +kernel)
abbrev a11_624 : Accepted 11 b11 624 8 := acceptRange (by decide +kernel)
abbrev a11_632 : Accepted 11 b11 632 8 := acceptRange (by decide +kernel)
abbrev a11_640 : Accepted 11 b11 640 8 := acceptRange (by decide +kernel)
abbrev a11_648 : Accepted 11 b11 648 8 := acceptRange (by decide +kernel)
abbrev a11_656 : Accepted 11 b11 656 8 := acceptRange (by decide +kernel)
abbrev a11_664 : Accepted 11 b11 664 8 := acceptRange (by decide +kernel)
abbrev a11_672 : Accepted 11 b11 672 8 := acceptRange (by decide +kernel)
abbrev a11_680 : Accepted 11 b11 680 8 := acceptRange (by decide +kernel)
abbrev a11_688 : Accepted 11 b11 688 8 := acceptRange (by decide +kernel)
abbrev a11_696 : Accepted 11 b11 696 8 := acceptRange (by decide +kernel)
abbrev a11_704 : Accepted 11 b11 704 8 := acceptRange (by decide +kernel)
abbrev a11_712 : Accepted 11 b11 712 8 := acceptRange (by decide +kernel)
abbrev a11_720 : Accepted 11 b11 720 8 := acceptRange (by decide +kernel)
abbrev a11_728 : Accepted 11 b11 728 8 := acceptRange (by decide +kernel)
abbrev a11_736 : Accepted 11 b11 736 8 := acceptRange (by decide +kernel)
abbrev a11_744 : Accepted 11 b11 744 8 := acceptRange (by decide +kernel)
abbrev a11_752 : Accepted 11 b11 752 8 := acceptRange (by decide +kernel)
abbrev a11_760 : Accepted 11 b11 760 8 := acceptRange (by decide +kernel)
abbrev a11_768 : Accepted 11 b11 768 8 := acceptRange (by decide +kernel)
abbrev a11_776 : Accepted 11 b11 776 8 := acceptRange (by decide +kernel)
abbrev a11_784 : Accepted 11 b11 784 8 := acceptRange (by decide +kernel)
abbrev a11_792 : Accepted 11 b11 792 8 := acceptRange (by decide +kernel)
abbrev a11_800 : Accepted 11 b11 800 8 := acceptRange (by decide +kernel)
abbrev a11_808 : Accepted 11 b11 808 8 := acceptRange (by decide +kernel)
abbrev a11_816 : Accepted 11 b11 816 8 := acceptRange (by decide +kernel)
abbrev a11_824 : Accepted 11 b11 824 8 := acceptRange (by decide +kernel)
abbrev a11_832 : Accepted 11 b11 832 8 := acceptRange (by decide +kernel)
abbrev a11_840 : Accepted 11 b11 840 8 := acceptRange (by decide +kernel)
abbrev a11_848 : Accepted 11 b11 848 8 := acceptRange (by decide +kernel)
abbrev a11_856 : Accepted 11 b11 856 8 := acceptRange (by decide +kernel)
abbrev a11_864 : Accepted 11 b11 864 8 := acceptRange (by decide +kernel)
abbrev a11_872 : Accepted 11 b11 872 8 := acceptRange (by decide +kernel)
abbrev a11_880 : Accepted 11 b11 880 8 := acceptRange (by decide +kernel)
abbrev a11_888 : Accepted 11 b11 888 1 := acceptRange (by decide +kernel)
lemma a11 : Accepted 11 b11 0 889 :=
  (acceptJoin (acceptJoin (acceptJoin (acceptJoin (acceptJoin (acceptJoin a11_0 (acceptJoin a11_8 a11_16)) (acceptJoin (acceptJoin a11_24 a11_32) (acceptJoin a11_40 a11_48))) (acceptJoin (acceptJoin a11_56 (acceptJoin a11_64 a11_72)) (acceptJoin (acceptJoin a11_80 a11_88) (acceptJoin a11_96 a11_104)))) (acceptJoin (acceptJoin (acceptJoin a11_112 (acceptJoin a11_120 a11_128)) (acceptJoin (acceptJoin a11_136 a11_144) (acceptJoin a11_152 a11_160))) (acceptJoin (acceptJoin a11_168 (acceptJoin a11_176 a11_184)) (acceptJoin (acceptJoin a11_192 a11_200) (acceptJoin a11_208 a11_216))))) (acceptJoin (acceptJoin (acceptJoin (acceptJoin a11_224 (acceptJoin a11_232 a11_240)) (acceptJoin (acceptJoin a11_248 a11_256) (acceptJoin a11_264 a11_272))) (acceptJoin (acceptJoin a11_280 (acceptJoin a11_288 a11_296)) (acceptJoin (acceptJoin a11_304 a11_312) (acceptJoin a11_320 a11_328)))) (acceptJoin (acceptJoin (acceptJoin a11_336 (acceptJoin a11_344 a11_352)) (acceptJoin (acceptJoin a11_360 a11_368) (acceptJoin a11_376 a11_384))) (acceptJoin (acceptJoin a11_392 (acceptJoin a11_400 a11_408)) (acceptJoin (acceptJoin a11_416 a11_424) (acceptJoin a11_432 a11_440)))))) (acceptJoin (acceptJoin (acceptJoin (acceptJoin (acceptJoin a11_448 (acceptJoin a11_456 a11_464)) (acceptJoin (acceptJoin a11_472 a11_480) (acceptJoin a11_488 a11_496))) (acceptJoin (acceptJoin a11_504 (acceptJoin a11_512 a11_520)) (acceptJoin (acceptJoin a11_528 a11_536) (acceptJoin a11_544 a11_552)))) (acceptJoin (acceptJoin (acceptJoin a11_560 (acceptJoin a11_568 a11_576)) (acceptJoin (acceptJoin a11_584 a11_592) (acceptJoin a11_600 a11_608))) (acceptJoin (acceptJoin a11_616 (acceptJoin a11_624 a11_632)) (acceptJoin (acceptJoin a11_640 a11_648) (acceptJoin a11_656 a11_664))))) (acceptJoin (acceptJoin (acceptJoin (acceptJoin a11_672 (acceptJoin a11_680 a11_688)) (acceptJoin (acceptJoin a11_696 a11_704) (acceptJoin a11_712 a11_720))) (acceptJoin (acceptJoin a11_728 (acceptJoin a11_736 a11_744)) (acceptJoin (acceptJoin a11_752 a11_760) (acceptJoin a11_768 a11_776)))) (acceptJoin (acceptJoin (acceptJoin a11_784 (acceptJoin a11_792 a11_800)) (acceptJoin (acceptJoin a11_808 a11_816) (acceptJoin a11_824 a11_832))) (acceptJoin (acceptJoin a11_840 (acceptJoin a11_848 a11_856)) (acceptJoin (acceptJoin a11_864 a11_872) (acceptJoin a11_880 a11_888)))))))
abbrev a12_0 : Accepted 12 b12 0 8 := acceptRange (by decide +kernel)
abbrev a12_8 : Accepted 12 b12 8 8 := acceptRange (by decide +kernel)
abbrev a12_16 : Accepted 12 b12 16 8 := acceptRange (by decide +kernel)
abbrev a12_24 : Accepted 12 b12 24 8 := acceptRange (by decide +kernel)
abbrev a12_32 : Accepted 12 b12 32 8 := acceptRange (by decide +kernel)
abbrev a12_40 : Accepted 12 b12 40 8 := acceptRange (by decide +kernel)
abbrev a12_48 : Accepted 12 b12 48 8 := acceptRange (by decide +kernel)
abbrev a12_56 : Accepted 12 b12 56 1 := acceptRange (by decide +kernel)
lemma a12 : Accepted 12 b12 0 57 :=
  (acceptJoin (acceptJoin (acceptJoin a12_0 a12_8) (acceptJoin a12_16 a12_24)) (acceptJoin (acceptJoin a12_32 a12_40) (acceptJoin a12_48 a12_56)))
abbrev c4_0 : Covered 4 b4 b5 1 0 1 := coverRange (fun _ => 0x2f0002e0002d00052000510005300021000560005d000570005f00059000210005d0005f00059) (by decide +kernel)
lemma c4 : Covered 4 b4 b5 1 0 1 :=
  c4_0
abbrev c5_0 : Covered 5 b5 b6 3 0 1 := coverRange (fun _ => 0x7cc0050f004fd003ef003dd0039400394003dd004fd00394003ef0050f003dd003ef007cc004fd0050f007cc003a5004370067700543005450081500393004250066500555005570082700394003a5005430039300555007cc00425005570081500827) (by decide +kernel)
lemma c5 : Covered 5 b5 b6 3 0 1 :=
  c5_0
abbrev c6_0 : Covered 6 b6 b7 5 0 3 := coverRange (fun j => if j=0 then 0x10dc011e0000fc0005700110011f4000700016a011450110e0110e0114500070000570110e0016a011f4000fc011450016a00110011e000070011f400110010dc00057000fc011e0010dc01117052ac042c40525f052b7042dd052ed05278022150540f053180530405415043d705372053ab03313043f004364053ba0110e0114501117052b702215011f40541503313011e0010dc0540f052ac043d7043f0052ed052780436405372053ab053ba else if j=1 then 0x356c035e402f6302f6803562035da02f5e02f720355d035d502f5902f6d0338c0383c02d8d02d92033820383202d7902d880337d0382d02d7e02d8303314037c402cc502cca0330a037ba02cd902ccf03305037b502cde02cd4033160338c033820337d033140330a0330502f5e02f5902f6d037c4037ba037b502d7902d7e02d8302cd902cde02cd402f5b else 0x1aa501b6b02f2d0144001aad01b5402fd701fee026a40263b024ab023930110e016ca0166b02b40022fd0297e0206e01dad0110c0373401690023fe022170293801e7a01cfe03317037a2024c60158c033150293f0298f00fb50110e01aa5022fd0110c0221701b540331703315024ab02393029380297e037a20293f01690023fe0298f024c60158c00fb5) (by decide +kernel)
lemma c6 : Covered 6 b6 b7 5 0 3 :=
  c6_0
abbrev c7_0 : Covered 7 b7 b8 18 0 3 := coverRange (fun j => if j=0 then 0xa688f3eb593e7e799b3019b433f3db994a63daaf1af4d77ff17667d0272daf4900110800496992303f08d3d7611b1d57833faf706017da769cb0234f007e4afd9077a870257e777390229c008074df0f1b8ef1a4c119fc319fc31a4c100807007e40049619fc31b8ef0229c0234f011081a4c11b8ef0257e017da0272d008070229c0257e1b1d51af4d007e40234f017da1b1d519b4300496011080272d1af4d19b431a0be99348801a07f28a98296989be7fe52996ba7f512985e433f72819b480f0e9881a98f089ab5a817c69a45e9a09c7fbd24defe81b768125c995da98bd467e1e81b148132a9a37e9994219fc31a4c1008071a0be989be1b8ef33f720234f9ab5a4defe67e1e0272d1b1d51af4d19b434df0f819b499348817c681b7681b14996ba7f28a7f512985e48125c8132a9a45e9881a9a09c7fbd29a37e98bd499942a688f else if j=1 then 0x6aebd906049160c586cc576c47e6ed4df04358c97e6ed576c49160c33fe54ef787e6ed586cc90604409d3422db576c4586cc6aebd409c1422c99160c906046aebd4ef73587598111daf8f9af8e733f51686274dee4764a340d0733f3f6861596a6c8e05340d194deff576e5940ddb05e9b05d767e2167e2375d2f67dbc419f767e0f67e118be0397c2441a0967e1f67e25686296e34b942cb33f7a4df044ef7333f5133f3f4deff4ef7867e2167e0f67e1f576c49160c586cc906046aebd576e55875967e2367e1167e254dee496a6c764a38e05340d196862975d2f8be0367dbc97c2441a096e34b942cb1e1e11ce55 else 0x69f276acefa2aef33f0f7e51f7cb871a4c71b8f57cb877e51fa2aef008091c2677cb8733f0f6acef1a0cb023517e51f33f0f69f272a05f2ae6fa2aef6acef69f2719fc34df0f77739769cb4f04c358a2358a9a8321686318096c33f487fe5995728408158e57b33f7633f7da9dfd67d9d6839c4ded4817cd978c48dcf9400c54df024df0c6867793f0f6df8f67e2267e2b4efc8931476d1c719fc31a4c700809358a233f481b8f533f76023514ded44df0267e22a2aef33f0f6acef69f274df0f33f7d358a9817cd4df0c67e2b9572868631408158e57b686774efc8978c467d9d8dcf9400c5931476df8f6d1c708a0b) (by decide +kernel)
abbrev c7_3 : Covered 7 b7 b8 18 3 2 := coverRange (fun j => if j=0 then 0x7e8f47e8d07e7f87e8be7e7e67e7d4813248130081228812ee812168120481b9481b7081a9881b5e81a8681a746b0c66b9366e3656e3416e32f6b05a6b8ca6e2f96e2696e2576b0366b8a66e2d56e28d6e2456b0246b8946e2c36e27b6e233686966ebd667e2567e0167def6862a6eb6a67db967d2967d17686066eb4667d9567d4d67d05685f46eb3467d8367d3b67cf367e266e36681a7481a8681a9867dba6e2fa81a7481b5e81b7067d966e2d681a8681b5e81b9467d846e2c481a9881b7081b9467e2e686966862a68606685f467e2667dba67d9667d8467e1f67dfb67de967d2367d1167cff6e3666e2fa6e2d66e2c467e2567e0167def67d2967d1767d0581a7481a8681a9881b5e81b7081b9467e2f9b07b9b09fb12ff else 0x9047f8af1c9d8579d7d92c05c5753f2a0492a52a5753f2c05c9d8572a10f2a4e25753f9d7d98af1c29ea02adff2c05c9d7d99047f29f662ad819d8578af1c9047f000033df1d3ded53d9113d96b1c1d6411bbaf8bd810ffac54b1c13456d498117daf917ac4f119fce40bafacab56df9b9a5391a0945753bacafd9a5b76dff567d2e819806d15a9af9cb11fc67df46dfa0807da6df9c93f1c000032a0492a10f1c1d61c13419fce1a0942adff2ad815753f2c05c67d2e67df48af1c9047f40baf5753b411bb56d492357baf8bd819806dfa0af917ac4f1acafd6df9b6d15a807da6dff5230356df9c9af9cb11fc93f1c) (by decide +kernel)
lemma c7 : Covered 7 b7 b8 18 0 5 :=
  (coverJoin c7_0 c7_3)
abbrev c8_0 : Covered 8 b8 b9 56 0 1 := coverRange (fun _ => 0x4ddd42a6fe295365a229b979989417c89c83293765029d0cb5883e98a78bd24513c249bacf64e402ca7c42180352f69d48a64f832880ab3ae26f4c2014b3400220626f790538d5d29bc6564f72b7005b8ce205ea29d383d4f36608a482a93abd7d134df900c5de27ccca40502560091448859b8c4322a53bba5c0212444ebd84a7c82d45454049dfc89019592002036d3ac9029de8a101bece27ce2345403140099234f019e80c4e0c4fd9c427817a13c0bd09fb3880132460080db0048a200110304f02f40313831500c500cac90050256014b3413f67100c4e0c06fb382a2a0200c5de00ab3ac0132462a018a01bece008491052415401a97b00406d80cac9054540402124400b7198a2784801228802812b00c5de0a482a802dc662720ca0022060052cd00559d601a97b144f0909c83284f1e1110ceab7512823a6ef8e21dac70f958c880f043a846322239871122fb74b621c3f8b109e0810eca2fb75e2cdbaa94d222cd27109cb4899b2c3b2103225527712a293893e523a796aced0710ecd513761811c458f1221ba79114f9b62bc043b34511d8757712cf1c89471dc4516ad3c0610ecdd0b761eb23b086722109e7104e7b13c0bd09fb3880132460080db13c78444078200627062a018a27820400a04ae266cb0768388151501315e0200559d69e0308149055006a5ec02dc66289e121390652780cf53e711aeca2fb886755bb21031d9aa269f20b57668a2444730dd9ba16e9bbe388917dc43b58dd2d8870fe2c4761811baf166dd8757712a93b761eb2274e0f6254527116693893e523a796add8433912cf1c88a7cdc4a38ed3a196b1145ab884279c4139ed37f14a9bba85) (by decide +kernel)
abbrev c8_1 : Covered 8 b8 b9 56 1 1 := coverRange (fun _ => 0x1c7b00a80c7c4fea7e788cdd1501ab89fd5dcf11a2a767e563bdcc61dadbf0ed0724785ac23b5b7e1dee630f11a2a788cdd27869f1460cfced6df8767e5613fabb89fd4fc9e1d1e51848e3bdcc61d9f9585406ae2a031f2781ce945dbf4f11a2a27f5771501ab80e3d809e06ca5176c53c466e89fd4fc54063e038f603c2d5d1e16b013d3718c615b463097cb184b04ed03969f3afd4f9dbab1856858c28b2ec37c13b40c9a7ceb153e767ac61569761cacbb0dfe4ed07147683904f0e1e315db918aecb2c576214f00a5a780a753c02aac5782962bb68bb358853c02269e02654f008ebb360a58aed32ecd6594f01852780c458c32feec358c63098eb184b958afa94c57d4f4f9e60bb35bf18aecfac576452781619da0e489e1a7c785aba3b40e59da064cf0b58476838a28c247278052d3c02269e030a62bea51e23454f119ba767e5613fabb89fd4fc5406ae2a031f01c7b02780cc8ed0720785ac04f014ea7809953c0622c57d4f4f9dbaa7cecf58c2b68c615a1630ab4b185165d872b2ec37f9630cbfa7cf3053c02aa9e011d62bb72315e0a5d9b052c576d162bb4cbb35965d9adf8c6131d630972b15d9f58aec8a106b5816cc228b661f4a4083852875c) (by decide +kernel)
abbrev c8_2 : Covered 8 b8 b9 56 2 1 := coverRange (fun _ => 0x1a54d82d292310f322c3c5ab603400621a14c1744814ba44be40132d10feae8021a7c80ec8a40764520434f9004cb406853043400621e64580d0a6080339804de66026e35f78b56c34a48c43400622733100086cc09d34fde2d5b0d2a6c10f322c13fd2d09f80d875c49d694918b4a9b040764530feae874897c811ece04674a0233a77021a7cc3faba1d12052234fc00252d408d407c0132d0e912f974481494c5ef0a65ba871ef85013b94a1ddf05371252d6cb2c7b157835b29344f9f924188d160f164b0734e5190982af9541017cfc9919e453745f2f66a986b84c235c26f44f2202414a794dd1c4b0943a55f2cf2af80b13b4410845e1a5d338f910102874db5ea320f049e1922116369883cb03a576d1d29bea8c6f3101d914810d3e40132d01a14c10d0018879916002927a02772900673009f3f249fe96802f9f913c88080436609f80d826e35f13a69f9d71275e2d5b0768821278648c3faba10eef82047b3820c46888ce9dcc8cf22414a790252d408d407ca62f78532dd438f7c2823d75422f0d21163694dd17ca6e8e2583c5923daa156b659630734e5ad949a8c84c174ce3e441e58184a1d2d709846b84deabe59e6202050e95db4179722ba6daf5d29bea8c6f31) (by decide +kernel)
abbrev c8_3 : Covered 8 b8 b9 56 3 1 := coverRange (fun _ => 0x14d2a88a6b22455db522ae6a9281aba9d9f7bc4f0940278c103b412793cda744fd48c2a965c279b4e9da093c4f09402ae6a913fce70aa69309e6d3a278c103b3ef78abb6a44f27d82a00763b412789e3040a06aea29ac8913c78e0a7d1b84f0940767def281aba8a6954400343403bdfa1573548abb6a453591229a55128be559e14f353c03a29dfd704f968cb1818d8a2e8b6784fdd4f0190277db853e6212ec2b36278111b1836e98c330ec60e9775bd84baddc649e057676839d4efebca7cd7458adb40c576462786659da21b53c0652c575104f9730bb359198afab6c57d5a766194bb2f5e58aea0ec56d9762b8bdb15e0718c12b8c57185630552c4e40158af716c57cec6306a6315ee558c25eb13970513c0c709fa9184ff39c517cab28ba2d93c088c9e05764f0ccb15003b0a7d1b98afab64f369d3b4127b15c5ec55cd52c57b8b3b3ef78abb6a4a06aea29ac8914d2a89da0e74ed10da7853cd3c27eeb15f568c97e3a9e01d162bc0e318661d8af9d89df6e163074ba7cc425d6f612eb77194f0194a7cd7458c12b8ecc3296306a627cb985d97af265bdf562ba83b15b65d8af72ac57185193e823182a945b1bc313900563097ac4e5c145b3bb22ffb34) (by decide +kernel)
abbrev c8_4 : Covered 8 b8 b9 56 4 1 := coverRange (fun _ => 0x181b080e3684535b522ae56101c77c141b09053f55027f51828d5de1da0e9c4fd9ce0314743b41d3946aef053f5502ae561004c2a0a8063ced074e27f5182836120a6b6a401045a2aa77428d5de09fd460071df0038da113c79200a18d453f550506c2401c77c00c0d844f843428c12a1572b08a6b6a4071b4203036113c0bd2780cf53e711a9dfc894f9994b17d584a2fb187855ca4f505427a4f518c28d2ec1a61278115bab132989bfaec4d2f9897de43adf4a49e081876821a4f0dfa2785ee18ae5129f4d213b417dbb288698ac332c55d67765e44c4e53a0ed071876836e3c30273b35461d86051138b3662bc06315e0913e6f9ac5782776696244e3f853c06189e02ed630d3a2780c9dd870a912f96113c0bd09fb39c0130a800822d28bec613c08ac0628e82a018f27820600a18d4ed05f676838c28d5de315e03055cac29e030c2836120a6b6a4071df0038da10181b0a780cf53e711a76821a3c2ae53b28868ed06dc3d3e7562bc123137f5d3c05da9e93d462697cb1851a625f790eb7d293c30272786fd13e6f9ac56199630d3a0f95c758abacec57289765e44c4e53a13c064ec5782789c59b3b34b1020d413138fe1761c2a44be5841fd5e2066960) (by decide +kernel)
abbrev c8_5 : Covered 8 b8 b9 56 5 1 := coverRange (fun _ => 0x20ab2e10552e164dfcbba20a5d55c4c2aae8f08924a8c492a818c330eec3e874f0190278074483a19c4f0ceb279b4eaaba3c09eb5f24f410c20b5769460830ed049eaae8f028717c9defc4082cc1a44746b13c2502ab8984a30312785ede324a7513c08c855cd52c9bf9727a7d89e23afc4fd48c648b5b325f8ea7807453c0640c6198713c9ee900a5ad3c03a2416310761f43c492a804f1e3a6035dc4f019021edfbdd87d0f1249512781111da0c098c330e3d62a98925504492544ed073887bd8d55747ca7807b18afac0c619983b442ea1f09b13c0652ce14b0766eabc4e7a613c05c4aae842766194bc42fe5d986791385a162bc0eb3854359c1d36ce0e8562be16c4c04b58af9bace19ed62bdd5b15ee562738ab139d6c13c0ce89fa91883a19c2793dd13c78e93c0888ed073876885d28c1060aa85353c05c44f369d020f22b15e0740801ecc57cdd27ad7c93d0430a1c5f277bf103c2f6f21ef6350f84d840296b301aee2aba108c97e3a9e01d1670a86b18661d9c33da87b7ef1eb154bb0fa1e2495411249514f0194a7807b19c1d36ecc32962bdd5bb3755de217f2898dcf76619e44e16858af72ace0e851ced8a315f0b425238313012d89ce2ac4e75b05b3bc209bca4) (by decide +kernel)
abbrev c8_6 : Covered 8 b8 b9 56 6 1 := coverRange (fun _ => 0x1d11dace88edf7446c7b272a3d9397bec9cbd6761feb3b0ff7dd87d1ec6198f630d6fb186b590f7b1c7683ae5583ea1da0ed0ed06627682f943de1f1da09795607c87682643b40489da01650fdd1caaecec3b5a571dad6e4ed67f276b4b443f72b2abb2d0ed68ec76b5f13b5a189dad1f0ed071c87bdae4f0e2a3186b598c35beec3e8f3b411f21ef1793c30c8c61ad6630cc7bb0ff7ced691c9e016c43f7573186b7d8c331eec3fd63b5a2b27804d10fdcecec3e8f761fefbb0ff593c0624aaee924f0e1e27861313c02a89e011c4f0ce72ac15393c33deecc11d76601ebb304713c332cab051662afd7bb30555d980eaecc1544f01872abba393c065eecd84c62bd22b15e8353c037caaed3e62beb7bb370f18af9cac57cad27817013d3ce0ed071c76823e3b5a471dad1593c062451834128c248a7867393c332c9e030e4f00df146ab64a356227683b43b41989da0be4ed01227680593b5a5a2abba490f7b5c87bc5e5582a72ac145955dd1caaed3e43f75721fb9d98c35acc61adf761f47b18663dd87fbeec3fd64f0197b15f5bd3c33dec55faf44c86b3b30475d982aaecc03d76603abb30551d9b878c57a4562bd06b15f3958af95a89781e15c61a8ae2ff49364ba49b17d) (by decide +kernel)
abbrev c8_7 : Covered 8 b8 b9 56 7 1 := coverRange (fun _ => 0x1d11368e889a164e334ba225a5938d42c9c6b4626d663ae15d53e767aeb853d4f9dbaa7a6e30c92b7c7683b13b5b7e1e170d0ed0698768314324b881e16b7cef7318c9c6b43c2c8c9e16384c9185a78598b3c468ab271a84ef74f277eea43245fa9e1654cf119bac9c6693bdd589dfbb70ed07249e033243f87e27a6e313e76ea9f3b3d278748a2653793d371887b85675c29ebae15d49e07589f3b8b4f9dba90731ddd70a7ac4dacc2781ba27ced4d3e767a41cc3f75c2bab136b30ed071e87bd914f0e1e315f559d87cbeec3e974f01562abb8b53c02aace152962be07c4c045d3c04e8aaedf54f008ebc49aa5d9babf1300df4f0187aabba413c0662ec3acc630cc231865318afaa2ce1a5062beb73c495f18c35aaec3fd52781719da0e48c92b7c4f0e912781d613c0dd0f0b58476838f3c2d5f2780ab13c04e89e030f62bea89449bf0a24d88785c343b41a61da0c50f0b2327858e13bf7522780cc90f7b228994de557716aabb7d555dd20ce1a504f9dbaa7cecf50f70ac41cc7720e61fbae14f5d70aeac4dacc4f0198b15f5b93c02aa9e011d62beab33854a5e24d52c57c0f766eafc4c037de24af8c61984630ca63186b55d87faa42fb6f059e8602cf5108f178824c4cd) (by decide +kernel)
abbrev c8_8 : Covered 8 b8 b9 56 8 1 := coverRange (fun _ => 0x19395a8c9cbb46531c33272d199397d8ca63be64e5bf32990b99397dcc9cbf6761d473b0e8798c29ccec39e6630a8f3185639d9ba9cecdcde62be533b372998af9bcc57d4e4f01981e170cd9397ec9e01be4f00a72780458ed11e69f38f064e5fb315e0458aef42c5776943de2ea2643b53c03809f324062be06b15ef550f77da89907d4f00a827cc7418af73ac57af543dddaa2641153c02309f319862bdb2b15ecb53e71a6ac2473630d7b315e03d8aef3ec577673b412731856b53c0382c6158e62be06315ef50ed03bcc6153d4f00a8b1854798af738c57af43b40d331854153c0232c614e662bdb2315ecb13c0626aaeeb3670d3b315f5398af9bcc57ca662beaf315f5b58afa9c9f3241766e533b373798af9dcc57cfd62be6f27cc745d9b94cecdd4e62be5b315f3158af94c9f3199766e6f3b375398afaa6c57d73630ad9bb36749d9b414ecda423b41daa780cc13e71a676824e3b40ef1da06993c06269f38f062beaf315f3b98af96cc57d534f00df27805393c022cc5780a62bbcd315dd898afa96c57d1362be19aabbacd5848e6c57d6d62be7eb15f3158afae6aaed3e5576672abb2598af01ec5779f62bbb3b15f0318af7a8c57af4630ad9b15f5398af9bcc57ca64f9920a7cc7453e6332ecdca6766e6f3b37539d9b3a4ecda0a766d21315f555d9baaaecdce5630a92b1853b5d873db13996d) (by decide +kernel)
abbrev c8_9 : Covered 8 b8 b9 56 9 2 := coverRange (fun j => if j=0 then 0xd1e3086eda6507afd08243a82b069092c57dc3479321bb66141eb842090b20ac1c024b162f2bbe9c15bdba041dea8207d243a19509d0ce044f030c83f1cc41730615837b4ac1a1a68b7e0021812171f9c0331aa86e8d5937467491b8660eeb4987e6e50446e2f21d3b309ac2ca4d60f50170121703d402f81486fcf5937e7c8917b5e0efb0987f0770446e3e21d3ab898352a4c1a253bad54045bfa4ca44ae86ac6826b084819bfc4eeb3901170c93290f3a1aae209ac2f20670613bec54192b99c24fad288c148260d1c817c284efaf9064aed7093e98a2301a098355205f11113c0c30106cf00860481a3c610d1e4c9dd693005c04802f53c0ddb4c86ed984efb098510f3e3bad541dd672041dea877d8a83bebe4081f490ac1c027432a13a19c09703d40b8fce0560ded2b06869fc1dc0331aa8116fe908b864a237178c95cce64aed743a7660ce7b5c9ac2ca4d60f50be052194895cca43ce88dc7c093eb4849f4c50e9d5c32f9af260d4a930689511829088c0680c293613585e40cdfe2067061260d54817c2840be222260377 else 0x20d42e9997a1c78031a7952a9384270949c51cc9b16e4337253e388c8e898d4e632227097a73037e4985c0a4c5962e60ee372a7ca094982c44f236a3f8a152ed6979b8e46497273e68b7e928c17099c187cb3f1725ccfa118be7f91b86849e043e83fea11b2f1e9fa9dc464ec3a6d6a57154a828f5d5b4b747ce4c9f27360f7c9a118a49e05a2648c9f2eeec895b756461da1e45edb93b4177a0e1865007ae2355405377c038bfb994ed073e64db293333fc92f19a4935eb22cf4173c3078a1fbc1d11e4927e13f716caf68923c34ed074287f09944770ba00947c571b0a2416bd13c0cf10710184f236a41a85d28c17093c087c552a0a43d8ae27816890cdc94ed05de76839f1e00c69e183c4c5962e7683a11d131a983b8dce6322254f9412930588f5d5b47f142a648c9f33830fa0e1864c9b6523b642643f7838d978f50fe1325ccfa13f53b88c5f3fc64ec3a6d6a573333fc977764511e492803d7144770b8e96b386aa80a30ed0f377c038bfb995004a3e7e13f7167a0b8b657b4650c5c248f0d15c6c28905af45fe4dc248e46) (by decide +kernel)
abbrev c8_11 : Covered 8 b8 b9 56 11 1 := coverRange (fun _ => 0x20a8942c9920166f030428ad81d0aa02aad421892204c4bef21d872d2c6146962bb64277f2248387d02b006d556a10946aef1d0aa0251abd10f5ee28aa7eb555a84227f5188515b00a96bf83d7b000322e9742a80c28ad80071df029a5de0f2f2100c9ca59bc0c0c9920101c6d0c1512844f03003d0a0530236a277f2258aed90ec3969004116a77f2247a7cea419a00630a34c4bef20001c34c576c80af600857c2c58c28d31244090031343b0e5a42b96a215f160897de444910249e07da64db627878b7bc3c6018aedd312fbe97651343370489e1a2a2f0d16c765e44c4dfc249e053464da15766a83bb35462145703123d8962b8ad3c49a01d9a552f0f72176696244bdfa53c0334ab08e262bb64b3781861455e312fa0913c0c01070fa03d7b8a00822d00070d00189a05600da2a9fad2781f680efc69d944d04f029a28d5de315c568a357a29e019a8515b00a96bf8071df002d60014d2ef0f42814c08da864db6262bb643370488c9b42a3d3e757893400572d455611c415f0b10af8b031851a625f791124409766a83bc3c5bdd9a552f0d15162bb6485dda05e1a2d8c576e9765e44c4dfc259bc0c2f0f721891ec4bb34b102f42d312f7e9851578c4be8241fdf90135320) (by decide +kernel)
abbrev c8_12 : Covered 8 b8 b9 56 12 1 := coverRange (fun _ => 0x15221a0a6c874070f1229aa740182948abb7f455cdf8038c7114d4ee8ab90d44fa162296ad915721a8a6a77455cdf829aa7413e0080a5693455c86a038c711576fe80e1e244fc2ca28ba8814d4ee80e31c4060a5229b21d00341a8a3013855cdf82aedfd0182948a910d04f7a9c01eee514d53a00e1e2453643a2a4434000001a7d61f53c2e029e96894efe1f27cd8989e0876771c684f5cacbb07d85d9aceeeb8026154b4da7583a1898868c55cc0626ae4c4bea7ced077676a2204fac30c4b77c5d9787cc613bf13c251a778a818c0178c55cc14f4b2844e631d3c06464f1e0a75608b44e4d7dd6f59312397462beb1bb275389f4844ecb6e1897a9bc4dd7f18af3f6ecc16575c2a6b158abe272e4312f8c100000189f42c44f80204f043b00341a8aa5a6c52d5b27683bb145d4409e128c03ddca2ae43514d4eea780c8d8afac6c579fb1576fe80e1e24060a5229b21d15221a27d61f4ed4440771c684ef15027583a07a912a9eb959278f053b27539d982ca602c2462ae603b359dd89ab9312fa9f4fac308f90c35d5822c4fa42275c2a6b1573058c277e9e96502fd33e44e631d8ac55f13935f765b70badeb2625ea6f1375fc89cb90c4be3046650022f77a9) (by decide +kernel)
abbrev c8_13 : Covered 8 b8 b9 56 13 1 := coverRange (fun _ => 0x20a725d0a20cf87893bbc3b3dd9bab9eaac8ae89255eb137f5d89bfd09ea0a84f504ba780cf43d7baa5182d43b41d3aab22b8a1c9a87720400f53de9dada7ca35778aac8ae3ba84c144353082bf502aa7e914fd54337573de1d9ee7724be20baa80a9888055cac30f12778510679dce2984f02fe9e033d1e8a568f45d313d412ec4dfe813f673a780cf47a82283d3e754f50543137f5c00295c9ea0974f50540e3b45022ed63124abd0028db3137fa189bfae115f491c56ee4492af49e084864db404f0dfa3376dfa25cfd11264e862a12b33704018ac3330ee2b187716644b9a64ed0748648b684f019e3c3aeb9d87fd0eb882062bbf73383aa18afac30f0c9487863cc4c09853c0648aaeeba4f0defa780c9e2490c91260ac13c0bf89fb39c3d7baa1ea7bd000a5700146d80628e85182d42782121436b698a84ac7683a428d5de315dfb8a251049e032428726a1dc8100eea130510d4c3b925f2780cf47a295a64db404f504bb370400c916d03d3e756707543137f5d55dd7438ed1408afa4845dac4715bb9124abd4f019e2786fd18afac2c561994f0def8f95c061dc56312e7e887716644b9a653c064f0f0c9475c41043c31e47d23b313026189243244982b0183de82edb81) (by decide +kernel)
abbrev c8_14 : Covered 8 b8 b9 56 14 2 := coverRange (fun j => if j=0 then 0x1c8116aa20ecc510758b0370c581b898a682b575c146b134be589a6289e93d44f49dca7ce2348387d22a95053b41d3a9a0ad581b89851295f0f53de0aa89314d056a27f51828b99c9decf3c82cc74296025606e26141b09181b86277301d0f3b9a8a58051441d6229ada9510766141afc44f03023d756d4f9c46a1fc27d3d2772c4d314004c2a27ce2347a8228419a004f49ea3134be400295a9e93b91a4aee27a4f50690c12eb828d13dba13134c50692afac4d2f92bc1563ae0a349e07dc87f0d553414ca785ee225c39112581476421d3377d55e1a53ec55d6766ef8fc4b899ced06da64da164f9c38aab2f820a3898eb7be162bbf6b3854e98af03ec5782766f147c48e0d53c05dcab0796630aa63263bd1d8734912fcc413c0c09070fa40130a81ea7bc000a5689edd08552a0a2a018f2781f70a59ab5d9087476836d53415ab15dfb4a252be9e02ee28361213ed0d4a2e67277b3cf3b980e8f5d5b53e711a87f0d54f49dcb377d54c9b42c38f92f670a9d0d255f5560f2c9e93d462697c8d21824af0558eb828d4f9c38a9a0a658af03ef0d29f630aa60f9f9ad8abacf12e1c866ef8fc4b899d931de8c5782775bdf0b378a3c66fdeb123835761cd244bf31104b1aa6f5f0d else 0x1c6a868f68c9cbcf60879a1bc396dac8b3dedc7a46ce3954cd3d9b1a1726c50e83b924b16372de61496d15a4c45b3e6122bf2aff34952dca44f03485e7b2c2e4d9e0c72f04658dc268b801004caa0e7c36501856055ffa6197db491b86e4ee419e7dd4f92c5ed61f9633063633a325dd70189da0e3e404fb561033a4492a5df3117b744ed3bfe7edcc9406d8615cb11065d8ee32258d01be4c0e2751870474c338c861926af0199780a305f23495c941107f16cebe05e6c0206707c278174a0cd8986a08125e4ac016f9e4817c2f0ed07723486011a8334962f750ae58d8248e4c13c0d2077636c0132a838d50d1e91b39dc833c0627681c04831ed1938e55334ed3bfe037c982f3d821460be4c45b3e4f02e92e4d8a1848afced077255fe692a5b948e3e40473e1b231cbc11963709fb7324713a8c3c01a91a4ae4962f6b1066c4c32fb693f2c660d2180463633a325dd71c11d30ce91250441fc80db0c1a82048e89944ae588835066919763b8c89634bc95805b3af80332f0162f75029075606707c2b9636017c2f025fbb6248e4c) (by decide +kernel)
abbrev c8_16 : Covered 8 b8 b9 56 16 2 := coverRange (fun j => if j=0 then 0x64dedc326fa61937ef0c9c9f864df68326fec1939460c9c02064e5503272fc18c1970c60d9863073c31863e18c1ba0c60eb0630c983183c818c3340c61af062b79c315c0618ae1f0c57b7862b828315c4c18af760c571a062be10315f5c19397eaca6975670d39b38648d9c3166ce187b64e35ab2990d59c2a66ce0ea3670719b3837ed938acaca62e56709f1b383fcd9c1aa6ce0d1b64e27ab2989d59c26e6ce0f83670671b3830ed93897aca623d67099db383d2d9c1956ce0c73630d7ab3adfd58afae6c57c2362bdd9b15eded8c2b6aceb2b562bc19b15c68d8ae266c570fb630a32b3ac5958aedc6c572f362b829b15c06d8c27eaceb0f562bb39b15ca0d8adfc6c56f3b6309deb3ac2f58aec76c5724b62b7d5b15bdcd8afaeace1a7562beb8315f0818af760c57b7862bc1ab3854d58afae0c571a062b898315c3e18aedcace13e562be10315c6818ae0a0c5701862bb3ab384dd58af760c5713062b828315bce18aec7ace133d62bdbc315c3e18ae030c56f38 else 0x43de2298ac4b4c5ff6a79ef3d296f6694a2a54c0773a8994553130fe9e5b1b4a8d18a70aec53045129884c1513913a79426d39467a9c40bf4ed072a67024d33a86a9ca333496f99a4b289528bc3ea1513d509b60a581795372aa29b3f714a38e0a84a6bd42bc9e9e7bd94dc5d1a6d51fd3c2dd299232f513918a4bfc8d38816a9266ab49e05da836c0542bcb295c4614daa3aa6bf54d3c480aa0e81d509b5ba796c95372ab69b07bb4f11fda87bc6d44ca3e92f0514935eea70ae9d3b41dea0e81350a8a3a56d285360f8a9b3f674f0b79a836c2d42534a9e50a54dc5d6a6bf52513c0d109fa9a8ed072a87bc4528bc3e9471c1453ee64785ba5278176a265154f1202a788fed3b41de9e16f3513913a79ef3d3cb6369e509b4a8d18a728cf538817e8e48c68c9197a836c0542a27aa0e81d50f78da83a04d41b616a15e4f4e5199a5817953cf7b29b95514dc5d1a6d51fd44ca3ea151475094d2a84dadd2b88c29c40b54f2d92a6d51d5372ab69b07bb4ada50a79429538574e9b8bad4d9fb3a6bf5251ade590d64d686812c42547ca) (by decide +kernel)
lemma c8 : Covered 8 b8 b9 56 0 18 :=
  (coverJoin (coverJoin (coverJoin c8_0 (coverJoin c8_1 c8_2)) (coverJoin (coverJoin c8_3 c8_4) (coverJoin c8_5 c8_6))) (coverJoin (coverJoin (coverJoin c8_7 c8_8) (coverJoin c8_9 c8_11)) (coverJoin (coverJoin c8_12 c8_13) (coverJoin c8_14 c8_16))))
abbrev c9_0 : Covered 9 b9 b10 271 0 1 := coverRange (fun _ => 0xea7643eb436ad00d121001b43c584fd1c951020a703c4d0e4b5cf4376fc2d12af533477530882b9c403a9663ffea4fa79ba07d1c0825c98ab4401763e8fe4cb60945ccfe8f4c9f20a34728d26a64e868db39bd123a58345d878cd19790034b3ce0c834c0cd3a577a8dea51a527485f018829d4163a5ff8dae8fefd220ba3d64e8b0c6334420fad843e92a86c4010fea711d8b4631644e90015f609713e3ea4bf4774b6de6f82e91653a3d0ae982dd53ae1117e7f016bb183a92d8c3e8fc578e0ef9fd6e8f5e40e0c1e0c084b699d80379bfde8a9bcfe0dac62084ac51bc0598bded2f3feac02bbff2001dc1bf44de0bfd183aa0f4628763d2d9290e0d57099d181f1a7a936cefe923feca0949261ea41b763a3fa4c482962fa34bfb8e2833075a6113f0200175dda7a994d9ae949d9eb4836a5a82c67537a627e98e8c48a474361b48e8f4f2de0cc16488465f0786cdf627ea417233a4272808310f4d7a3a160c83d2763e1300f9f00f67883a2577e0837f02b34b8062e00d81a3613293aa0151a89c01351c6e9bcede3a67ce3ce872978f44716edd0ad0d03a2e21ac839d1ab3a2ba9b183d8b762113f7d11b82692fa53e188e89d2f320d7b402e84ff90b46427c8840fec0c05a571fe856efce0f28bfb841d8e4c0837e3e842519b807f478a003895e3a4ee2c0e8639b3f466952de8933a1a0df2ce38419aa180663ba3e84cee020f50e8c841155a408935398427989007e6f9500504147a3be93a83c8738e13122ea1c3f410a133abd51c17defc0145c888429f96c07d0be41aaaac3869bbc791a6ef1e46aaab0e005172200141051003895e001351c6001dc1bc69bbc7901f42f90705f7bf01f9be5407f478a0151a89c02bbff21aaaac3807d0be41c3f41080893539020df8f8036068d01662f780145c881c17defc70fd0420198ee8c05a571f00f678800379bfd0050414407e6f950224d4e40663ba31b82692c6cdf627016bb18000e257801fd1e280837e3e01695c7c6e09a4b0175dda46c4010f004d47180546a2700d81a3403d9e201b37d89c05d77691a36ce6c007706f00aeffc80598bde00de6ff405aec601b10043c68db39b1a73f0a744b2ae1b7380a3b45590e8b6e312e2dae9511d086e1bf433fb29b7239cc74571074d162636edbaf78eb6cf574742d99c634dec426e33af6bd22c9ce6df1bbbfb7b66dbb4311b49d1181fcb4b202fbb8c14a7f49e9261d27fffbae033b8ad2663e2adc413f94f4cc4a6e3c9256b7e0c026dfda043d1c3f75b4504e8dd0e204727a480a9b8f0cfdae27e3f9d29df42f4a37d39b816df0745c344969bb9066e371ca8b8a2ecd2e2227e1d1d27c7f43c931ad1774fea10a7da1b8f47b2ee2823aab89710c748083a3d194eb7343a2179) (by decide +kernel)
abbrev c9_1 : Covered 9 b9 b10 271 1 1 := coverRange (fun _ => 0x89e2a00231dc46a377070023944c6a94dc3002ec70000ea15800436304013c74a00373abad997a2fd0b0e0d80a64f9cb6adadb0011f0360251797c0945e5f0047c0d80a64f9c00373ab8013c74a003a8560008e51300373ab86c18b5834bfb02c6c18b4a0043630400bb1c01a8ddc1c013c74a1ad6c134d2110841ad6c16c010d8c11aa5370c008c771003a856001766bf1a23b424686f101002ec7006a94dc3002278a8008e5131a5328f0697c45400a4bf086a3770700231dc40089e2a0251797edab6b6cd0b0e0d98b454d6886856f4537c7b6152285e4011f036b6adadb2d997a2f8af74afe2c0d01c2cb7014cb27fdb402993e7342c3836b665e8be217186062aeb908542b046150d48fc06aafbf8433d24209f4ff760dd23da89a66abbb455f9e8df27391aa6bc6e7a21ab09c591532713c9f39e589c06e31a9a19e59180807ca0fc69d54d220a25e44a275a11182ea262a3aab61aed710ff1a6f13c2e3db4388289784e7280e4fb8d24fc27a1d14cb8b9623cd3777e02cc1c41ada870029ca08926d9717359e71824a799851569bb7702e3a354fb6f57646dc0578cd0d2f45e7a18793b8b9588d3d3312ab8f497e34439cdab6c5c5bedaf7584b8e6ebc6e39ed600251797c011f03602993e7000dceae004f1d2800ea1580023944c06aafbf00b1a56c6c18b581ad6c13401766bf1aa6bc6c07ca0fc34bfb02cd2110841a23b424697c4541b062d286b5b05b1a6f13c00292fc234dddf81a6eddc01a8ddc1c6a94dc34f4cc4a80089e2a8433d24342c383662d1535a21a15bd14df1eda7a21ab069d54d222bdd2bf8b034070b2dc0532c9ff6d2217186062aeb90ae3db438150d48fcb307106b8e8d53c5fc945d17e6d292e3d25f802c7a8a60a25e4460dd23da89a66abbb455f9e716454c442f8c28d2422e98289784e713c9f3b6a1c00adbd5d919e589c04ef0df73d10e736a7964602a275a11182ea2629ca0393eed710ff9ca08926dc0578cde9d4b91a2fd7b6b6c5c5bd09f2ed5b65c5cd7434bd173bc8523e7a1d14cb6bdd612e2e588f9e861e4ee39baf1b8b9588ee39ed60) (by decide +kernel)
abbrev c9_2 : Covered 9 b9 b10 271 2 1 := coverRange (fun _ => 0xea763ffba88334c8c068a82312edaa023918090b5f264ca803aa10d22c091c1502deae05acdcb22ca106ac507bab06696cd97304e36aec3410b5f3738c9cda110d22d181c15071aae05bdc8bfa4aa06ac518aab066530d972f3f36aebf072b469aaca8c7a80d388f73d2ae9331a97fb71367f96cf4c1017e34e1d825a74b9df69bb90c53d3313d367ecb79a6ee43169d2e77cd9fe5b336aebf04dabb0d034e3d431427863369bb90c4d3876096a5fedc4d972f3f365cc138d3927d7368571a1a74b9df34e1d824d388f731ab146286ac507b34e2bca8da0e3b9367f96cda97fb7134e23dcc70541c61c1502dcd37aefa36828858dabafc1365cbcfc6ac518a1c15071808e460234deb7acda0a10736aec340d97304e1ab141ec70540b7023918094270719509c1ca61342c5b84cc3bde7b9d7819ee729527b9c9454f4ca2da1339e7684d0a8fa1339e909ee75cb67b96b3db8a0ebd53d327a784ce759e134292f84ce76067b9d61eb89f73b6e283c044f4d2a4d3d34aa384299306109f8599e9250de7a491a09e924245a6edba68429ee4a10a7bac8427bf8a7a4ffe79e924f8ee3cb0e169bb6a5e10a7a838429ea76109eed3b8f480de7a492d4b8f2c7c1a6ee41b69bb90bdaade2cd9e9380267b8f2739e93e0b27a4f71d9e94646e7a5192a84ce9bca7a519319e926a667a492539e92451210a7da38429f6d27ba69288429f6e67b9d12f9ee72c1e7b9c9f834dddfd93d3313d34e3d430d3927d7509c1c653d328b64f4c9e9cd9fb2de509e18cd3d34a9336838ee5a6edba669bb6a5da6ee41b69d2e77e7a5191b36aebf04dabb0d08429f68da97fb71365cbcfcd97304e34e23dcc6ac518a1ab141ec70541c61c1502dc08e46024f4cc66d42786914f4d2a8d42707298429ee4a10a7a8369bb90bda6ecb3a9e9464aa1342a3e84d0a4be10a7db484cc3bde1339e9084ce76067b9d7819ee75cb67b9d61e9ee5acf6e27dcedb8a0f011aade2cd84299306133a6f28429eeb210a7a9d9ee9a4a1aace5308427bf8a109eed39e9250de7a4ffe7b8f480de7a493e39e924b52e3cb1f08429f6e67a519319e93e0b27a4f71d9e926a662fe92a8cb22ca127a492539e924512312edaa9ee744be7b9cb079ee727e23273684ca803aa2301a2a042d7cdcd0b5f2642cf96a50b1a51fe) (by decide +kernel)
abbrev c9_3 : Covered 9 b9 b10 271 3 1 := coverRange (fun _ => 0xa3b00d91110141d59aa3df22fb1d5b01dfe8dd658efc24515eb2e2e95ab20286f80fa9d8fffcd789fa46fc6871cdcad47c72624d436af2d569070d1fa3c9ffa74c1017f1c3ecae328ad6b2c221cb2c6f0750aacb33390d444cdb362bbefb29c995bae54f2f0d8b9b3fc14c30746a91b01350e638b357ab641a74e6e5a98742d69d35e446aaab211c108739a74d7916a61d0b4d4398e2362bbef8dabcb551ab250b8da12de769d35e4469d39b91aa46c04d444cdb1c989350d390e831c174b01a98742d1a74e6e4d8b9b3f1bc1d4286fc68711a782d2471a6552350e63886a91b01362e6cfc70fb2b80286f80c69d8e601c6b99dcd8aefbe3511336c6f0750a1c3ecae0077fa3734de8518d9f888f36af2d5472624d41bf1a1c40a1be0301dfe8dd3d34a956ab6412a134115a8427bfc67a4e7219ee6eeca7b9ba08367f28614267305847cd99a109f21184cd520e109bfeeb8a0aee13d327c184cf3cde11f37689ee78f4ae1037e39ee66f9ae282d6269bb9075a6f54748429f9027a4be399e93e63a7b9cf619e93db54d37b10e4f4cabc610d76ea8427bff6133525b9e916d9ae3d17258429ea4e10a6dde8435d2fee3a309d9e92f8b2e3d19de9e935e9210a7da669bb778a7b9b5429e9442f27b9b54ab89d15fae2707d49e96609a7a512e06ab4bb927a512e89ee6dd6ae3c3a72b8f0b1ae7a558a19e95e20e7ba3aa79e9563127a4da349ee679db4c01e921a6ef2746aaab211ab250b93d34a951a782d24d9fca184f4c9f0470421ce69bb9074705d2c034dec43871ae6778429ea4da74d7916a61d0b610a7da69e966098dabcb559e9562846a91b013511336c72624d4362e6cfc6f0750a1bf1a1c470fb2b80286f80c077fa374f4cc7dda6f54746ab641293d32af15099cc1610a6dde743eeeb6134115a69bb778a7a512e0847cdda27a578835c78adee109f2119ee78f4a7a4e72184cd520ee1037e38426ffba7b99be6b8a0b58a10a7e4074ccfb867b9b5426ab4bb9210d74bf9ee8ea9e109effd9ee73d86e3a309d84cd496d7538ded9e92f8b27a45b66b8f4677a7a4d7a49e9563127a510bc9e944ba3372b51f9ee6d52a7b9b75acd789fa6e3c3a72b89c1f52e3c2c6b9e9368d27b99e76d3007a4a8f27fe94515eb2d66a8f7ca41c347d658efc2444050768ec0364) (by decide +kernel)
abbrev c9_4 : Covered 9 b9 b10 271 4 1 := coverRange (fun _ => 0xea763ff289ef97960b80e63a8839a501ec36a68e5a6f5ea76377d81d18e302385db793b3e41e53e51ac08d089de1eb9b946fc82f21c9413ba108ace59ee7a3ae7a592c10236ae58884d7abd303fd7c6fdaf7acd453bd46fc8a4d1c11311b4abab25232c2da8710bd7acc2a85e46ac29681c9424734c1017c362f3860d4392941c3f41606aaab1d01f4388870fd058350e4a50725091c1c11311872504ee005165ec705f7ce1c3f4160d8bce181ab0a5a06fc8a4d1bf20bc8014a4a101fb6634d439294362f3860710bd7a1bf6bde808d089d0046f9f071a85231c9424706ac29681c42f5e808dab9602385db469d15c101a6cf547044c461bf229346fdaf7a0236ae5807b0da91a8ba5386c76ba11c9413b86fc82f20234227408e176d01ec36a469bbc798429f96e133abd584279892109466e84ca4eaa7b66dab3682bb054278102847d549a11ecb3384788b7a7b9be7eb8937d6cd3774e1b7851f0a790c0ee9e40d94278f8e00d2ade146e0f770a34dec43d3d329ee8435c55e10cf6e0842f6f8a7a419d084d87b6d3d32e2bb8ceacba7a296b49e8873a27a10144b8e61c3b4bf82434f4cc4bd3d3304d84ce871a11eca78b8f0f112e26e536d2aa5de67a480af9e926906133a81f9e92064ee3c3424b8f087474bf044969bb907e10a766a509e1d8610d709cb8f3ad22e282e16d300e3ea10a7da78429f30e7b9d5138429fa2ee2823d8b89e962f4ab599d1a6ef1e46aaab1d005165ec014a4a10046f9f0da0aec134ddd38407d0e221c17df3807ed98d34dec43c069b3d54f4cb8ac70fd0584f4cc4bc725091c9e9202bc72504ee69bb907e10a7da71bf229346fc82f21c42f5e86fdaf7a0234227408dab9602385db407b0da98429f96e133abd5842798913d329ee509e040ae33ab2e4f647c513d3304d35027e427a49a419e4303ba10a766a8429f30e11ecb339e40d9413d98c1a84788b7a78f8e009ee6f9fb4ab7851b83ddc293fcd51884ce871a10d715784cea07e7a296b4509e1d867b9d51335dcc3127a21ce8842f6f893fc72a29e8405127a419d0b8e61c3b4bf82438435c27210a7e8b9e92064f87ae6e5b8f0f112e3c3424d2aa5de6e3c21d16074638f4bf0449b8a08f62e282e16d300e3eae27a58bd2ad667582e03988422b3968e5a6f5a27be5e45934737) (by decide +kernel)
abbrev c9_5 : Covered 9 b9 b10 271 5 1 := coverRange (fun _ => 0x2109edfa8bf9b379715ea424f7059f5a6ea4e44f4a5ba13d328fb5c56ea753d344804f70e16b493d7a5d24f45367b9e80eb8a166fa109f64d8427f2946aa9e9e367e9969a74d1374f70e16942f6db74f4ca3ed42f6f5e2cb482bcd3928084f70e1686a9204c4f6e1dd93d296e84f6227211201048368558ed3d344801a7519b5715ba9d3680fa31427103a1a765350da154194f4ca3ecd445fe94f4a5ba141112226a5fbda4d377b454f4cf4193dc167d1c98df89715ea424f4e8c50d4454fe1ab265e5a6f635f743f081d71e3e898427f296109f64d9ee7a03869e11a869bb125da6ec4e58427f295715babcb8a166fb493d14d1a7652a0da1541b69bb6fae109f64d4f4a5d26e2859bed24f5e9469bca588429c0593dc16a89ee7a039715eac6d24f4537493d7a54f50bd75d09ce588429f8fe8f275aa9e945c96109f7109ee7a0993d331385c5357b210d770a8427f2c6e3d37689e94453f4c07a2669bb8ca210a7ccb9e8a75d6e3a3d51bb8f6deb4bd8647b8e8f829a6ee428742739767a592089e9432034aafea79e91e1ef4ab060f9e9464a27a519549e9648127a51942b8f2e66b4bfe905d2ffa44a7a596288bfab5827a5985f8bfab6fa8f273319e94456f4aba35b1a6f25c86aa9e9e1ab265e4b2d20af1a7846a069d94a81a6f2960d9fa65a4f50bd753d331381c6c5cb8da1541969bb8ca1a74d13769bb90a142f6db79e9464a142f6f5e1aa481327a596280289161c09d50484f6e1dd93d296e84f622720da03e8c509c40e9a97ef69447f781dd09ce585c5357b1a6ec4973685506e10a7ccb743f081dd09ce5d69bb13967a519544f705aa171e3e898bfab582109f64d9ee7a039715babc4f4a5d25715eac6b8a166fb493d14dd24f5e9610a7e3f9e964821aad425d9e9648127a29d758427f2c67a5985f8427dc42e3a3d51b8f4dda27a5114fbb8f6de97690975d2f6191ee3a3e0a9e9432022feadbe9e9465094189f87d2abfa9ee3cb99ad2ac183f4bfe90509dcd6934bfe912a3c9ccc4d8d531836213b327a5115bd2ae8d6cd8d4b4de4d5159e8f00c83486a3809b2a0015) (by decide +kernel)
abbrev c9_6 : Covered 9 b9 b10 271 6 1 := coverRange (fun _ => 0x1d0fb1d67426fa8dd09b1ee69bd5719d09bfb27426cbf5a6f56d58bfa50893d42946742739fee28e13db8a385327ba6e8db8a380f67ba6f9c9ee9be353d429424f50a505a71cdb9742739fd3d4296769bd5a59a6f55874f4d2bb93d34aed69d2e885d09ce7f69baac2da749a2f69d26cf9714cfa636838ffd3dc331c4f50a5193d311e76ab52c7daad4a10447f6d753d324af350e5341a6f56d54f6feb61a7497044f6fd8e911fda4e4f4c8e80d4395df69bd57193dbfbe769d257d53dbf52b4f4d2a853d34af069d2e891a6ee47f9ee9be367ba6f9c9ee9ba353d32b284f4ea8be10d71cc5c57371a7ba6f8db8a380f6e28e14c34ddf0eda6ed79f350e5345d0a40d59ee9be72e28e03db8a384f4d377b2c69bb5a40d4395e07428ff1a7ba6e8db8a38532e28e13d69bb90b9d09ce5f69bb92c210a64c18429f6ee10a7bab8429ea71a6ee21b742730f610d72da8427c18ae3abb3db8eaecbee3abb3c69bb8431d09cb2e9e8a63eae3abcbeb8eaf132e3abc3eb8eaf12da6ee429742739d9a6ee4738bfab61e7a5983b9e9660f27a5972d8429f7ea10a7df89e9465ce7a519b09e9662a67a596a29e96564e10a7db18429f7fa10a7e029e8a3586e3da031b8f680ff4c0cfd7) (by decide +kernel)
abbrev c9_7 : Covered 9 b9 b10 271 7 1 := coverRange (fun _ => 0x210a78d0a3c7bae5a6f274269bd68428f1efc869bca145a6f5b1f4f5059213d3aa4c4f4ec296e110fbbb844367a134292fb844323e1342a3e84d0b16cd38f53d509e1a3da6ee4314f4ec29542786a76ab77215aaddb7634e4a0913d34afe69d2e77d3d3b0a56ab4c3eda749aee69d26ff4d38af853683900cd9fe5b34f4ea9313d416486ab529f9aad496f34debc9942681f636aebf05a6f5b1f69bca145a9851446a78c4d8d37ae17509a039cdabb0d069bd6841a6f27426a6140d5a9e30274f4cc4f53d3319b69bb9269a6ecb3a84d0b16e1342a3e84d0a4bcd38af2f509c1dbe1342c5b69b97ced3d4163ab844323ee110d9e34debc31aad5d9684d0a8f9a6f5af469bca192e110c8fb8443eecd37adfd6ab5721e134292f69bd6795a6f2755b844367ae110fbb4f4d2a893d34aff84299306109ff0d9e9660f67ba6fa59ee9ba5a10a7ba48429eefa10a7bac9e9466b27a500a9b8f6de374c100968429ea5610a7aaf8429ea767a5189db8f483e6e3db89cd3040695a6ee42a69bb9215aad64209e9400967ba6f8b9ee9be667ba6e8a9e9464be7a519859e9465be7a5199aa3c83de27ba7010b8a3870210a7db28429f84210a7e0e8429f6e6e28c8e1b8a2dfc2e28b8ff34dde1493d3313d34e3d4f4d39282434e2bcbcd37af0c34deb7f4d9fb2de509e1a3d3d34aa2509a21a210a7ba48429ea55a6ee42a69d2e77e7a5192f365a83f8d969fef8429f6c942786a76ab77215aaddb766ab4c3eda749aee69d26ff5aad4a7e6ab525bda9e31364f4cc66d07aa0434f4d2bfd427076f8429eefa10a7aaf69bb9215a6ecb3a9e9466161342a3e84d0a4be10a7e1069b97ceda6f5af469bd67953d4163a69bca191a6f2755b844323ee110d9eb8443eedaad6420842993067a5196f8429eeb210a7a9d8429f8397692b069e9466b27a5189d9e9660f67a500a9b8f483e6e3db78db8f6e2734c101a58429f6e67a5199a9ee9be667ba6e8aa3c83de14057f6c501601ee7ba7010b8a3870140290b7b8a32386e28b7f0b8a2e3fd8c3fa6c630fedef69601a036386c44d8e1c20396541f27f2138d) (by decide +kernel)
abbrev c9_8 : Covered 9 b9 b10 271 8 1 := coverRange (fun _ => 0x22fea85c8bf87af5d0a43e58bfaa9de2fe1fcc742913d22feab86742524edd09c84174273a6ae284931b8a123767b9d61eb8a11f3a7b9d72d9ee75e05714d6274f4cc699d09ce9a69d2e77dd09c84150bd798542f5f70448550f4da1305374273a68d387609742524edaacebf46ab3ab94d38af8736839021d09c841742524ecd388f73362e35f8d8b8c6f448038b93d426fd8bfaae19d0a44f41ab14628d385c8f351108411200d1f4f5097ba2feaa7774290f946ac507b34e16e00d44410134e49f5d3d4491d69bb2ce971555259ee75e067b9d72d9ee75878d38af2b4f4ea949714cfd15c553b327b9d781b8a11f3ae2848dd34debc35a6f5ae58429f035d0a451f9ee75cb6e2847ceb8a124c4d37adfe69bd675a10a7afe742910427b9d61eb8a12376e2849314f4d2a91714ef7d842992822fe2e8d9e9400c67b9d7f09ee75b8610a7ba58bfaad1a10a7beba3ca3ab27a4ffe7b8f47c7b4c068e18429ea5a2feaa378429eb728f28d9db8f480dee3d202dd301a7c1a6ee42b74273a21a6ee4719e9380268f28841d2abe1374aaf95c9e9464ae7a519879e9465e28f28e9a9e926a674ab2983d2acaa4a10a7db38bfab6367a5989d8bfab68a8f3073c9ee75eeee2829a934e3d5d9714d627448550f4d3927d734e2bcacd37af0d34deb7f93d331a63684c14d3d34aa436838eee10a7ba58429ea59a6ee42b69d2e77e7a5192b50bd798542f5f708429f6cdd09493b6ab3afd1aaceae534e23dcc072bec301caff48d8b8d7e362e31bcd44421041e4730566f134f5c53bdf53d3aa528bfaad1a2feaa3774273a21a6ecb3a9e94661e10a7c0d8429ebfa2fead8d5c553b31d0a451f742910427b9d7819ee75cb67b9d61eb8a11f3ae2848ddb8a124c5a6ee471842992827a519788429efae10a7adc9e966275768ac0ca3ca3ab28f28d9d9e9400c67a4ffe7b8f480dee3d1f1eb8f480b74c069f08bfab68a8f28e9ad2abe1374aaf95c9e926a64d91921e36464cb74ab2983d2acaa49ab301e3a3cc1cf27b9d7bbb8a0a6a7801c954e007298f8dd14a344390d9910e447544c3f58a20b9beb) (by decide +kernel)
abbrev c9_9 : Covered 9 b9 b10 271 9 1 := coverRange (fun _ => 0x22fea863a3ca1cf1d0a11558bfaa9fa8f2884b742849922feab8d5c56eae93d32b517426d4eae0ff257b84207c21339d81b84203861339e9084cc3bdd3d331a7367eb345a6ee4317426d4e93d32b516ab586b1aad609d44861c913d449127426d4e8d3876095098261daacec096ab3abe8d38af88509c1de13d32b516a5fedc5715baba6a076fe5a81dd08448038bd42780028bfaae34d972f3f742849914111fe46a5df5611200d20509dfbce2feaa7e365cc139d0a1155504483cda977e6734e3d431427869169bb9269715552584cc3bde1339e9084ce7604d38af2c509c1dd9a6ede4184cc3bdd715bac8b8420386e1081f034debc39aaddc9a8429f01a1339e9074284946e1080e1b83fc95cd37adff6ab76e2e10a7af784ce7605d0a1142b84207c2e0ff2574f4d2a9d714ef808bfa5082109f8599e944b6ee285b9ab8a172a610a7ba68bfaad1e2feab6b8427bf8a8f275a99e944bab4aba5a98429ea5e2feaa388bfaa972109eed3bb8f6de67a511dbd2ae9269a6ee42c74273a1daade30da3c9d4967a47ad19ee7a8e2e27c3789e9464b27a519889e9465d67a519319e9269e2e286131b8a1890210a7db78bfab63e7a598928429f88a7b9ea97b8a14b02e2853cf34e3d5f93d331a734e3d431121872434e2bcb0d37af0e34deb7fcd9facd1509e18cd3d34aa7509c1c9e10a7ba68429ea5da6ee42c7426d4ea7a5192c6ab586b1aad609d8429f6dda97fb71359a3d18d668e375098261daacec096ab3abe9a81dbf96a077421a977d585c53589942786915c53be0142707768bfaad1e2feaa3874273a1dd0fa3df9e94662210a7c068429ebde2fead8f84cc3bde1339e9084ce7605715bac874284945d0a1142b8420386e1081f0b83fc95daade30d8bfa50827a519758bfaadae2feaa5c9e966249a97fbb68427bf8a109eed39e944b6e8f275a9bb8f6de67a512ea9e94476f4aba49a8429f88a7a519319ee7a8e2e27c3789e9269e210a6328cfb1e392e286131b8a18901c68aa649ee7aa5ee2852c0b8a14f3da8522c983c13845cd8994db122b58ec48ac54303f26eb404eb4c) (by decide +kernel)
abbrev c9_10 : Covered 9 b9 b10 271 10 2 := coverRange (fun j => if j=0 then 0x210d33868428f67210a41d8743ec38610a3eab84290b9dd0fb1f0842913edd09c82674273a0279042f19e411cee7904fb39e41212a79050c29e355e4da6ee47c69bb9225a74c7f969bb9285a6ede4769d32045a74c7024f4d2b5daad314169d2e82dd09ce806ab4c59daad11bc6ab442b53d3447d6ab4de6da74a6fd74272099aad37c16ab457e1aad14e94f70a1dda6ec27e6acc67f1d0fb1f06acc3a51ab2fb866acc68893dc276869bb05bdab31b0b743ec385ab30d856acbe9ddab31b314f4d2a99a6ecb2e8435658da6ee4809e355e4e79050c29e413ecd3d3444c69bb135210d465569bb789a78d57939e41212a790473b4f70a11a10a5c0669d2ba79a74c7f09e41430a790484a9e410bc53dc273784296bdda74ad8f69d31b867904fb39e411cee79042f184359bd610d675f84359d467b7308b9edcb57a10d4d918435320a10d66f684359c9e10d4ddb84359de27a293829e8a2c2a7a272a28435979e10d6618843533327a28d989e8a49ce7a289fb9e89cec610a7db58429f87e10a7e118429914610a5df79ee8d9827ba35518429f6da10a7de78429926e10a7e389e95e1de7ba4fd69ee93b1e10a775c8429de3610a5e419e9662e27a57ed19ee958c27ba5521 else 0x2d96fe80b65bf9cad820dbab65bf9ea10a3912b65bf152d820b9cb65bf17210a3d4ea1313ff68610ddd84cfc10a84c4ff58429d1ca10a5b2fb65bed16d820a8db65bed3610a3e5da13144328610eec84cfc54684c51048429d60610a5c3ea1314caa861110a84cfcdbe84c53228429de7e10a5e5ca1314cc1a6e65a26ab544c5a6ee4a9b8a31f26e28c5ab9ee94bb2e28c49c9ee94fee7ba5619b8f6e206e3db6639e965412e3db5549e96584e7a59831) (by decide +kernel)
abbrev c9_12 : Covered 9 b9 b10 271 12 1 := coverRange (fun _ => 0xd44aa85f512ae536d073d56075282d0146af4c051a7974f70da2c719152536a32c8c0a04ce901469e5c051abd36d073d54d377e811c6c5e70728036e0235d360051a79781d4a0b7512ae5334ddf18c71b19ba1ca0097c08d73c90146af4e075282dd44aa85cd4364401c62fd88da8d1620237d311b41cf55d44ab94f512aa174f4cabdd426800d84dc8e394306344081cf866075284fb6089e713d328d9509a08ae137227f50c19e00207425581d498c73738d6c4f70593211f46b14650451943068886f5ab2d663c5e5998f181dda6ee43269d35755ab35bb16ac31ae5a6edecc69bb72bad96fe8b4f70745171dc1736acd09627b46889e748f1db9d2383acd7ad6eda74cf0c69d3570213723c66acf2ba613096816a77c311a9df5004f70729171dc18d6ab56f3542d9721dfaf5de37ebd9966a63fd35a6edde769bb9185aad5b826acf16b58d63f4a3b8fd05b65f276169bb6f25a6ee2436ab576821368fa56358f8ecee3f1f8d97cae75a74d5d469d356ce1341e0584dc8ee610a77eb8429d73794fdc101a6ef39cd435e02005162a13dc368b4f4cabdd3d328d94f70593008eee9069bb90c93dc1d141c6c5e7071b19ba69d33c313dc1ca436a32c8da6edde769bb6f24da8d16269d3575008d74d80235cf2408df4c401469e5c051abd36d073d56075282dd44ab94f512aa175c770691a74d5d55c7705cd426800d509a08ada74d5c05c7706350823b1369bb9185a6ee24346504519a74d5b350c18d11430678050c1a2202073e19081d0955bd6acb581d498c663c5e5998f181ddaad5bcd6acd0961aad5b826ab5768213723c684d07815a6edecc69bb72b9ab3cae9e748f1db9d2383a84c25a04227ab836a77c311a9df50084dc8ee5ab3c5ad84da3e95a98ff4d6358fd298d63e3b0c9bf030ee3f1f8d97c9d8765f2b9d8429dfae10a75cde53f7040806a53a08aa674822a9ae1184fc65c0de22e203788fc47de1ae8) (by decide +kernel)
abbrev c9_13 : Covered 9 b9 b10 271 13 1 := coverRange (fun _ => 0xa11521e5d0fb33ac7843fa5d09bfe9c79c0cead8ff3c934dde1f5173624145fd30400a2c2dcb63fcf271e7033ac7843fa53d32b6a1c648638728036f1c989d26d8ff3c97426ffa5d0fb33a34e3b44918842e31c4c474c722ace9c79c0ce9d09bfe9a11521e4d405d7b1c10b7511942a941c80cf7f1e10fe9743eccea84548794f4cc721426a64150be4f0a7b6de7cb8875be6e1e4451b86ed4313d328cc509a19ee12231f336b20732cb851b769bb57a67ad435c4f70593611f36b450bdcff0da68e7bcafa3b5da74c93a9ebf4a85a6ee44074272171a9e8326b63fd0d30490b60cdb2fec2b38b4954f4cabe13d32b3784dc8e3dab3c59de501651a580e19a9540f555a74cf0d69c73bee13723c79ed18cf7411313405aa660dc92590469d35e45d0fbbad6a6236df357ab64c14c3076b2ccce4cdcad47da6edde87427209e1342a6e6ac331f3948180595709c92586d4eb69bb6ef1a6f54e284d0aa9a7b6df749e9664b816f951e723196cda6ee4b869bb797611f4fef84892cba10a77ea9e96304793b04c11a6ef3646aa9eba1ab251fd3d331c84f4cada93d328cc4f7059347043b9e69bb910117362414f4cabe118842e369d33c35a74d79145fd3041a6edde869bb6ef11942a9469bb92e072627491c8ab3a472033dfb63fcf271e7033ac7843fa5d09bfe9743eccea84548794f4cc725d09c85c509a99053d32b37509a19eda71cefb743eeeb542f93c27427209da6f54e250bdcff1a6ede5d2a45e9a4dac81cc369a39eee21d6f9b2e146df2be8ed769bb57a5a74c93a9ebf4a85a988db728c2999e1342a6e84d0aa9a13723c7847d3fbdab3c59dcdb2fec27b4633de50165188ba7b6dd044c4d2580e19a05aa660dc92590484892cb9ab0cc7c9edb7dd3372b51fe52060167a5992e22fdc6f416f951e961b53adc8c65b38429dfaa7a58c11e4ec130483f48bb20e949ac82a2bb41846559c613f6181ceb6e381aa9743) (by decide +kernel)
abbrev c9_14 : Covered 9 b9 b10 271 14 1 := coverRange (fun _ => 0x7d02204696551e1a5957a5696552f0a5957e90f9f104d4485b719188a4461c34a7f86eaa09e3e7c41369655fa4a5957a5512174204622aa8070d24b31baa6d4cf9f104da5954bc296551e11a705f3871a548e4585334113e1198a5957e9296552f07d02204469c16bf1c694dfd1614bc144f842269655e95a5954785f40881100516185189890b45f05e383f9a44a0fe6dd60473de3411cf7d0da8a1dfd84ceb6194179af26a287962326bf898c9b178f2dbad036a2873ba133ac77505e678e0f81100b84244eee108ae1cb6eafd007d0bf9447f5d8d16bb7861143e7284510cd81136a33044da9db6a6df05610a7dee6a6df1c1406bbe28bf5f38e2fd7689cc8102eda9b7b068429f37e11c4a48501aeb4ee3abee3b8eae2273203fac6ab7a4b53d331926ab7a6220f810d6cd1d77e22b8729b8ae1c631aade2d34f4cace2133adb083e02e2f3474aeab7fc88cedff212469bb90d5a6ee490509e338a11c4a1ecd6b46622cbe52c8b2f98eda6edddb8429f86142786888471134f35abe8ab88975aee225c5c34dde1c0011dd7b005161851216dc64485d081a8a1dfd6a2873b807d0bf901fe1d8d188a4464622aa81a9b7c156a6dec18d93b89b6ab7a4b5aade2d3458533411614bc169bb90d5a6edddb44f8466113e10893e7c41369655fa4a5957a5696552f0a5954785f408811447f5d8d189890b41e8d18107a3aba8429f7ba10a7cdf45f05e393d331924f4cace14179af2505e678da6ee4908429f861a8a1e5883e044009994dda8c9afe26e10913b8c9b178ee108ae1cb6eafd116bb7866ab7a622133adb06a6df1c211c4a48509e33894278688501aef89406bad326a96dfa2fd7ce3b8eafb8e2fd7689b8eae2273203fac8471287a11c44d34297b7c90a5ece3cd1d2baa2b8729b8ae1c632dff2233b7fc849094a5e5bcd6afa2a2cbe52c8b2f98eee225d6bb88971709256ac34e1ddef538778cc194992cc6527167) (by decide +kernel)
abbrev c9_15 : Covered 9 b9 b10 271 15 1 := coverRange (fun _ => 0x12f6b867124d29d2eae318f02458635c5eba769367b282ce3afc0704fd521c87e45cb8aa2d2a4d9eca1717ae9d2eae318c6aad9092dfca09cbb3f11d1b90d3829367b28c091618f124d29d2cdc03dcb9385a12eb7c8180487a4a5c5eba77024586312f6b864b39d07f2dfdb07809b13b32d6be55cbab8c63c4934a744bdae19005165c9173a9eb368aaca90d7e2ea84b7db6034ca518448d93bcd377e5645cea8acbadf89c5cae802dd7d6046e8bd75dfa2b4a6f509dfb8d752cf399ec11f69cf07673e61c1f42e0ada38ce8698f807d1f0944af5cd0d50bd3f8364a0950ed252544d86c48382143e4f4cc51912bd7745dabeb08b5b04298d67d483a3e0092743427a13d328de5c76a479d4501669d71f646de5c193e6ad7f2f97e7dc9022fbbed12bf09d45d0ac4a8dc78c7a3bf612ace66dc8b245b98daaddb7b842989a5d32713283646c9ee3cb8e5e7d5420e8c79c2569bb6f39d0f877d84cc14da12e0342e784fca2e283972a3b36b99a6ee436843559a611e302e9ecf1e9e77468b4a3b197633580dd8000001486a4ed01005165c8b38ebf034ddf958b3700f7509dfb8c07d1f091b6e49493d331462dfca09d3d328de2dfdb07808beefb1c87e45cbb3f11d2eb7c819aaddb7b2e2a8b486e434e069bb6f38b5af95769bb90d9717ae9d2eae318f0245863c4934a744bdae1944af5cd1173a9eb44af5dd1173aa2b5c76a479752cf3944afc27447197fd2eb7e270a4b6ee2842989a50d7e2ea5cae802dd0f877d73c1d9ce10d56690d31646398707d0e8bd75dee0ada38ce8698f91742b125dabeb090ed252575140599d3271322d6c10a444eac2a84cc14d8a1570d38478c0bade5c193743427a39ab5fcb0e04d02b97e7dc9a371e31e8efd84a84b80d0a0d91b279ecf1e9c99bfbc3b8f2e39430656abe7d5420e8c79c259dd1a2d39e13f280afe9c46e28397224c4ceca8ecdae6a3b197633580dd81e5448080eca7ca) (by decide +kernel)
abbrev c9_16 : Covered 9 b9 b10 271 16 1 := coverRange (fun _ => 0x70bbb919c302362b1072719c61c7d6af42636abd037762cafb7c8ba8f9d21b81df786e1322eaf40dddabd098dab10727185496e0516d2731457a827c00b6a5e2bd0377671871f59c30236215244bec5b441bb00b3b86457b5c8eaf426369c61c7d670bbb9180013076024c4e9857a870115ed6f22c41c9c670c08d89c2eee4600477530baa041c453600b5079ff8bcc768216bd19fc35c8378e40145cb02ea2248914cb5fc41e34326bd06aa7cc7ccb25ce8296f50172f4a7b8a6c67373be71cdc234dbb3729eb9b0c31ce6c4920007d0c0c2cb3e0f113b1dab4388d06f35337e5c6b49eed6d7d33901fe2dc0b2b7d4244eafdd10e10559c6b3195f354ca2972c53885417a8f29e8f3dd9ceedfca73b9e46eee2a1cae7bd24339efaa7034e3cb862fc7c1c8c98aaf16f97a870b1ed9657a177fa441121d0d3777e78bf386f2326905c5be78d502c816ae5e7e0059103e92e4f4cc4c5713b63e5d9c4df9cd6eec59d05f8af1ae2de2735b7789a6ee4215c50561176772c49d048849cd62276c6b3e319cd5a8c61a736b10011dd4c005172c0b2bedf21525b81454912fb50172f4807d0c0c01fe2dc0ba8f9d216d273145b441bb505ea3c805cca091b81df7857a827c34e3cb8457a87011b84c8b8d3777e715ed723857b5bc84f4cc4c5a6ee421b1072719c61c7d670c08d89c2eee462cb3e0f0b2b7d422a14ce289ed21bd27b00b727a3cf764532d7f1079ff8bcc7682162fc7c1c7373be71078d0c98bf386f331f32c973708d35713b63e5c505612ecdca7a0d528fdf9b0c31ce6c4920113abf744388d06f35337e58c98aaf1ceedfca43841566326905ccd5328a5cee791b5d9c4df976772c4bb8a87283bfd2b7e7bd24339efaa703c4339d56f9e3545be5ea1cfb75ea3735bbb1674122120e195e057a177fa39a80b8910448749d05f8adcd622760e1cb12179f8016440fa4b8e699906c6b3e319cd6dde27356a3180eca8ae) (by decide +kernel)
abbrev c9_17 : Covered 9 b9 b10 271 17 1 := coverRange (fun _ => 0x74b4c4ddc663174934a39c10072730b118cd9320481371ab39cc471b10f81c408d1c0761d22c81204dec463364934a39c0b2d11e31c6a16a00a106580139c31b2048137401c9cc1c6631741a6f7c1cba987d816fbfd2c55823a0b118cd91007273074b4c4dcb39d1e902528f3c5bc37e41594307a4d28e707198c5d1d2d31371a76e334da0dd594644a50383c3e06610d5b0e26993552d9f00a069bbe9c4625cd9176df0ee8486e1a82ac6ab45e7deff1cbd7009350d78767ba36ef5dac25ae78d2fead12ccad03f99d25a0c32df4718c9115c52f35dab3c5c47428526f0bd3476cd51240d0f95f7f1c6b128d714efb8752c46033623446455326d566db6225b49d7593dc1d37743e23a632524d89ed18d9022507266c5685ce3106c891aaa7e11d09b55884cdd0662fdf5fcab7eb9010b48a782cf153b4d377e405c52f3ddaadaff184da3ef39091cade43c15a5103f6ef69bb9081d0995a7509dcd827b737809ed1eae71e43bf47433afd13d331308429149e7ba36c0752bc71211bd82fb09bbd71c8676b71a6fbf0c012440d1a76e3346ace7312cb4478c69bbe9c350d7874718c9111c6b128c71b10f81c6a16a0ba987d84f7074dc6aa9f841c408d1cd377e4016fbfd2c5bc37e401d8748804e70c615608e805650c1e69bb90813d33130934a39c100727307198c5d1d2d31375c52f35d714efb82a16d2cca85b8994625cd91d0f88e97426d5603f9d7745c52f3dd76df0ee5dac25af83c3e06610d5b0e121b86a9e34bfa9d0995a78429149f44b32b45e7deff03f99d25a0c32df613374197428526daadaff1cd51240e32524d8cd88d119154c9b559b6d88a7b46364509dcd827ba36c008941c98324851f6c5685ce3106c898bf7d7f21368fbc42d229e0b3c54ed9edcde01d4af1c40f20219390f0569440fdbbc222abf79ed1eae611bd82f088d9e782d4744c1f6449287d91276b09bbd71d0cebf47219dadc0dbb68d) (by decide +kernel)
abbrev c9_18 : Covered 9 b9 b10 271 18 1 := coverRange (fun _ => 0x1713ba465c4f398d12c549a44b10a6d3d3098b3513c8fcd44dc5f35144534d44e36d4f66880b49425fed250dbba7ba30b2b8a2898a10a5bee84292bf86ac9acf1a76e9a0d40670e4f668808d41e9c13513717cd41e1321ab397e069e026435025f013d9a20235144534d41f89335084bcc002f5a51c6b5f6808c614f35138db4d45114d504a0e48d75d88b000b753071aafa00230caecd44dc5f3513c8fd4125d7635d700c8537b5e2024afc380007ebe44b10a6d12c549a1c1807bc705dbd31aaa7f0069bbd345c6b2a9d71ae1f184292bfa10a5bee9ee8c2c8002f5031c6b5cde10a4afe35138f253dd37f7b8a2898b49436ee000b72a871ab44884296fb93dd1c713513ca6ee28a262d25097f8001e2681a6c6cfa7ba30b244b108fd12c543ed250dbbb49425fe4f4cc7b1714d5e28433e2ce10cdb0f84292ef210a5cac9e9663993d42c2a5c55518a10d78089e8804bee3a8602b8f5f7bf4bdac644f51120d715698e9e8a78a27a21ed3b8f6cb76e3ab6b4d2f7eaea7a48168a3c7d78a7a341b4bb818772ee07926b8f6e5934c102649e95eeaa7a57c4c9e94fba2e3d5c73b8e88cdf4c0a580d30296067a594039e9652967a586e4b8f69e72e3a3b90d303c2a74c0f0aa000003106aa9fc01ab26b3c6ace5f8000bd40c002dcaa000789a13d331ec4f50b0a93d444831c6b5f6871aafa0024e7578d40670e35025f000a138a60284284a7a481684f668808d41e9c19e95eea8d41e1329e96500cd41f89335084bcd412839235d7622cd75c0325c53578971554625c55a63871ad7371c6ad12069b1b3e5c6b2a9d71ae1f184292bfa10a5beea3c7d789129c0f135138f267a57c4c44b108fe7a594a53513ca6d12c543eb8a2898b49436eed25097fa10d78089e8a78a210a4bbc842972b27a341b49e887b4ee3a86029e94fba34bdac649e961b92e3ab6b4d2f7eae91738ccc45ce319d173784a69af449140ea478b8f571ceee061dcb8f69e7140eb568bb81e498d93d790b8f6e5934c10264b8e8ee42e3a2337d2a4c24b4c0a580d2a4c3374c0a581d303c2a74c0f0aaea16fd37a85bf12) (by decide +kernel)
abbrev c9_19 : Covered 9 b9 b10 271 19 1 := coverRange (fun _ => 0xdeea66928ef75d789458946250fba235d53ad22517cc8a3be4dee250e67635d623b735bbb92b39cf0d408d54c9b39d4dfc08cee1a0001fafa251fcdf894796568f0139235d9483ece63d16cd6cedec08e2118b39b4da0002142f0230caeece65242b39ae3c4002491dcd6c775c08df8de0231853da6bd124350587c4d4097c035019c386aa9fc002487474d40670e35025f0008c614f0230caec0007ebe1ab26b44092eda835019c38d4161f10237e378002142f0233b8686ace5fa024bedacd4097c0350587c4002491d0238846008d54c9000bd264705016f0231853c08df8de00092474d76520f35d623b4002df6d1c137a0008c32bb000850bc08e211835d9483cd754eb4000789b0703a8550001faf808cee1a02355324d7588ed35d53ad0719d885509713de10a4afe8423335e7b89c50847581c611c9a7c1c66d659425b73484296fba7b8b28b84236ea611d78ca9e3819707187f6b50939aa67ba30b28425733e10948b29e3b92aa78ecc511a6ef2593d331e88433dfc610cda4d84cd300a1333a039e8c76f869db7a74f50bba610d78089e8801b61321a139e92ccbe131a4921a780b413d444159e8a78a27a21e119e93a076131b36484c558f27a341169e9205b27b7b03db8ed858ae3bafb8b899041ee2632359e94f09e7a57e6d9ee20322e3d5c73b8f37e26e277732b89be9227a587509e964e667b88e8bb8f69e72e3d2785b89e6886e273481000003206aa9fc01ab26b446ace5fa1c676214719b5961c61fdac69bbc961a76de9c69e02d01c1405bc704de801c0ea154d40670e35025f0008c614f0230caee7a34116350587c408df8de9e94f09c08cee1a9e961d4008e211802355324d76520f35d623b4d754eb44f4cc7a13d42ee94f511055425c4f75096dcd1424e6a95c6b2a9d71ae1f184292bfa10a5bee9e9205b171b46828423335e7a57e6d8425733e7a5939984236ea610948b28475e32a78ee4aa9e3b314610d78089e8a78a21334c0284cce80e7b7b03d9e8878461321a139ee20322131a4929ee23a2e131b36484c558f173dbef25cf5610d73d300969af449335b1dd7b8f571cee3b6162b8f69e7335b3b7bb8eebee28f01392b899041ee263235b8f49e16e3cdf89cd6eee4ae277732a3be4deee26fa48b89e6886e273481a3bdd75f7ba99a4) (by decide +kernel)
abbrev c9_20 : Covered 9 b9 b10 271 20 1 := coverRange (fun _ => 0x22fe234769ba90693d446464f744ef93d309745c50ef253d3a88a4f5058f13d429af4f726826e10e8069e423ce211f245a9e4240ea11f235884d012986ac99c634e3ce91a74d1374f7268253d429af4f509bb13d91cec1a781cbcd37ab7b350e4a213dc9a094f4c62c1a6f28b269baa2b4d37b1d250999a3da98611f4f50a6bd3d4163c6a0f609da83d9351a765370d9fbdb3362b72c13d3a88a5c50ef2542668836a611f1cd37ae9c50998ad4dabbea14f744ef93d446465069e889a9e3dd71aaa79b53d32b9d743f081d71ddcda84d0129a11f2358847c916869c15876ab4588e13404a669bd765d3d4161d9e4240ea7908f381a7652f0d9fbdb2847c8d613d3a8235c50eda2790903ab843a018d377bcf84cf9c9611f245a4f744ead3d445c29e423ce2e10e80669bb887da6ee4e68429df9a7a500aa9e95e4be11f3cc39e423d113d3314a4f4cc5b610d70908427f5ce10d57ead2a480b349721448429f55610a7b348435a02ee3a3e13b8f483ea7a29772d2a4a2cda6ee43a69bb917210a78138427f43a7ba475fb8a2be22e28b9019e9464f27a5195c9e9648668f28e81bb8dd06a7ba4fcab8a305ea10a7ba78429f9aa7a55da49e9574027a4fe31b8a1ea674abde011a6f27e86aa9e6d1ab2671869e072f1a70561c69d94bc34ddef3c7041c8369bb887d3d3314a50999a3d426686d8429f555a74d13769bb90e871319f99e9464f0d96c6784f72682610a7ba74f509bb13d91cec4f4c62c1a6f28b269baa2b5a83d8276a0f64d5a9847c74f4cae75a6ee4e64f4cc5b5aad1623367ef6ca10a7b34743f081da6ee45c84d0129a7a5195c847c9168b3839cc8429f9a93d3a8234f744ead3d4161d5c50eda13d445c29e4240ea7908f38b843a01a10a77e68429e04da9831109e96486610d680b8427f5ce7a55da4847cf30ee3a3e1384355fab4a9202cb8f483e9d1ec2669e8a5dcb4a928b38427f43a7a55d00a3ca3a05a86a3169ee91d7eee3741ab8a2e4067ba4fca6a19c01ae28c17a9e93f8c67a5179d3aaa29c6e287a99d2af7804da31baadfe2bd736ab012aa1135d398ec7b59) (by decide +kernel)
abbrev c9_21 : Covered 9 b9 b10 271 21 2 := coverRange (fun j => if j=0 then 0x22fe23108bfa11b171eb82b5c76eca1d098f215c55328dd09c5eb74291e5dd09aee569d3601f4ab72c7d24e7caa7b997aab8a0256a109c42a9e93831cb39b81e34ddfc1da74d807350e4a213d3187b742717acd4391352ceecd193d4300369d3601c6a9204c74291e5cd43e0e235116ded12010d63684288dd09aee574291e5cd8b92c7362c9b38d8b277b1a76537471b0012742717ad7154ca31c3e9811410930a1beab7d0b2ae47a69baf6bd71dbb285c7ae0ac0a1aaf51c116b6470f90531a781c34d39289d5c77736971e3e899e93831e109c42a9ee65ea8d3797c669bac879714e9005c5738be7a4e0c7b8a0256b4939f2a1a7652ecd37a30b5c5335ed7154d0a842710aae28095ad2adcb1cd377bcb84295cdd71dbafd5c7ae0fa7b997aad24e7cab4ab72c74f4cc539d09cee28bfab6fe7a4ffe8a3cc1e5ee3cfe4ed300a9a13d3314c5c535792301a68a8bf8b3ce7a4e0f79e9197f27b998688429f545d09cdcaa3c049d6ee0f893b8f480e2e3d2109d301a765a6ee43b742739527a5929d8bf8b23a7a4e0e2a3ca17aee27104c9e9464ee7a5195d9e96486a7a51981b8f0d0634bf7d0bd2aa35c210a645e8bfab7ba7a57f838429f8fa7a4de70d30097834ab52b51a6f2808b39b81e2ceecd1869e070d34de5f1869d94bb34ddef2cd377f074f4cc5393d3314c3684288c71a6dcb8429f545a74d80769bb90ed3d3187b9e9464ecd4391351aa4813210a645e350f8388d445b7b1b43b40070fa6041ad7b5ccd8b26ce362c9dec6faadf441e45929d09cee25c535791a6eb21e34de8c2dd09cdca743eecddd09ce545c53a4027a5195d5c76ebf571e3e898bfab7b97154d0a5c7ae0fa7a4e0c7842710aa7b997aab8a0256b4939f2ad2adcb1e2feadbf9e964a75d48004d9e96486a8f012758bf8b3ce7a57f83b8f3f93aee0f8939e9383de7a465fcb8f480e17687998b8f484274c069d98bf8b23a10a7e3e9e9466074049c8b9e93838ae3c3418b89c41334bf7d0bb0fe49734aa8d709e9379c0b6c23db451702734c025e0d2ad4ad5c5f906c2d2149451100dbd4434bc12ecec88b else 0x2d96fe73b659e446d80f643b602428e7a598dfb65bf9d2d96e513b6579d4e13213dfb65b7c26d95e0a984cb7c7ed80f6448427bc2e10a7ac7a17fe65284b3559a130cee613214eea12cf00e84c39c384cb80ba84c53248427c06a10a7bd6a17e4fce85ff9936ab2c8e284bcdc169b97c4da6ec532a1314c8da6e65ec69bb2c35a6ee47ab89ec26ae274467b89ea81e7b938579ee34ade7b93eeab8f6e32ae3db237b8f4e6267a519399e96479e7a5987a) (by decide +kernel)
abbrev c9_23 : Covered 9 b9 b10 271 23 1 := coverRange (fun _ => 0x4d0a5b113818363c783fccdd09af33392ea424e0cbc6a2cb47adcba9adad1c8809ec6e4ac5c3832f1a8e4ba909c783fcccb3716fc1c694a38bb0d61a1baa7200e0cbc6a7426bccd38183631a705fb0b8007851c349ff8b744b3b392ea425d09af334d0a5b106aaf3731c15c6dcb8718a82ddaf3731e0ff334e060d8d34296c4005172ad18986f74643cc91f7b9a0a7dbcb3ddfcf31837f0b11c1412a9af462634b611c481e83c873e976798fd69bb13e25880078505e625a11ecaaf4643c389a87248269d2fa8d7652b9896678b8c07d0c07447f5db5168bd607ec8c661fbe1fa37d28a1bdf56167a4f7061ed11fdda384c48c060f80cb85c56ebcdaace32a94beab29a9b7a068435c34dab0552945a2f92da980f0796b22d0d6fdf0dc4f4cc5513d34afb84ceafb20f21c949e9649a6528340750a6646da9906478429f831aade7c44fadc4ae5a514805052cbe6775e3c469bb911210a7e72509c2ef6131229b9525013e7b9e8934faddef1a74d13b69bb93aa133ab8650a64a2a55b22ba4fc58a567b3eee81a6ef34c6aaab68005172acb2d1eb72cdc5bf1412a9af505e625807d0c071c17e064ba9adad4f7061ecb8007856a6de81870fd09c4f4cc550bb0d61a6a64191cb8718a869bb9111a74d13b2dd12cecb76bcdc3832f1a8e4ba909c783fccdd09af334e060d8d34296c4447f5db518986f72a19916511fdda3462634b610d70d34643cc913d34afb2a41727a10a7e0c4643c38a10a7e7269bb93aa0f21cfa6a1c92089467a1d5d9e63f5a74bea369bb13e17652b9896678b8d168bd6084ceafb213123016ab79f11ab05529509c2ef6133ab862b65349d168be4b5c56ebcc99e86c06a603c1daace32a96b22d0d6fdf0dc84c48a6d429928a4fadc4acae05e4a9e9649a65a5148050a6646d414b2f926708312775e3c4956c8aea7b9e8934faddef13f162959ecfbba0931b2ae193fa1846525e3e190069bc652716e) (by decide +kernel)
abbrev c9_24 : Covered 9 b9 b10 271 24 1 := coverRange (fun _ => 0xdbf9be7d8d517f0630d04a8e5794ee39a57c013d3189f1ab3981c71a485d02184cfc067bb3e4f4c627ce695f00630d04a869c0fd91c16cd5008902ce014bc2b53d3189f395e53b98d517f0152a40485b4ba680283a9b8077a49b39a57c00e5794eedbf9be7cb39d0f72e4e1428083021600f86f318c3412a63545fc36fe6f9f005161c118882491c92c9d8cb59f91d99759ccd9629b9d66dc64d427864946220b3cda8a11d500f0cd5a6eabcd54d02a93a2b4bbd34ddd5de11e2f6d368b0e160d9b4255e7e3b9d9170df36bf9555407d1f16447fb9cc6fd0432d8be0ed0c6e512d36b3c1d75ac89cd4f4cc54d11feef950b201e4d80693ba3cbb07d5233ea2e8f80345a6ee3cf8435744612e1c29353f053d8e0bb34470c0e51b12bb601c3f6351120083f46240f4e8f1dac5a419077e1354e5da3b36d61a6edc7a5c52e9c1d4749f39e2dd44a7a49895dfe075195865bee4f4ca629d09937f5d9e9dea7b71b96de945b527b9c8d156a6b9c1a6ee4438429d7e6133a1556ac18f19a872dd4e41e7f9a771f4661a6f30900124518005161c06ace607509e192454a901234ddd5dc07d1f1601fc3e8d3d331531c16cd505b4ba6869bb8f3c70fd8d402184cfc08902ce69bb71e80830216019eecf8052f0ad4f4ca62803e1bcc69bb910ce695f00630d04a8e5794ee63545fc36fe6f9f447fb9cd1888249447fbbe518882cf2a19cdee10d5d11448020fc3f2e8c236a28475714ba70368b0e14cb59f91500f0cd5d09937f8366d09610a75f90d31637179f8ee754d02a919170df36bf9555518903d350b201e4c6e512d751d27ce12e1c293601a4ec427766d5d9e9de8d4fc14f84ce85555233ea26382ecd038134dd470c0e51b12bb60a3c76b1690641df9edc6e5a8ecdb586ac18f1a7a4989526784b9b7f81d460883869d5865bee6a1cb7537a516d40b21e9d67b9c8d124c7a9495a9ae70e41e7f9a771f46604b0315c0e43eeb) (by decide +kernel)
abbrev c9_25 : Covered 9 b9 b10 271 25 1 := coverRange (fun _ => 0x3ce982416be4afcc783afa9d099beaad08f6f1edd59a8152a4a14705b8a02ecf9670078aa587b7566a2b423dbcc783afa86a7e4141c693150724f0161bfbcaa1edd59a874266fa96be4afc1a6ff9945b4c10d02842acc5874110ad08f6f1d099bea3ce982406aac0ff2ea3a900badf5bb15cb96ef1e0ebea5af92bf0f3a60901a76e30118907d736ae6bcdf7bbf173a6ee1e0b9c72816f3cae80d9fab2946223c7a7b73bdb5cae4a8b481fc0b69bac8966a8881e1a6eee5611d9d63462bbfa5cf0690aba1a232d65b2c7da20d4aa4718c8f6447fc240b8b91f769bb2d560e201890e5f2fe9d33bf5634ddf99511ff11850bd8d84b72c3b9aa55e2610798298ea0a1f58d3776fd8434f97e7b04fd144dc640cafcc7fb9d89416515e05fe350d7eed3d331d85da2c26ab2bc87aa3cb5267288a7c259ab9d65a6f63f984299215d47d3aa7480325f112052e5056c4255c39bd24f4cc55610a64e846241f66136f30b92ddb403a827efd3f85e0e1a6ee44569bb2c6e133a54c6acc92f278c9982b640bc4a84583c21a7024146aad1871a76e30054a92851a9f9050d9fab291a6eee54718c8f601f8290c705b8a034ddf9945b4c10d34dddbf4d435fbb2ecf9670724f01669bd8fe4badf5bb4f4cc5546fef2a8161d0440572e5bb69bb9116b423dbcc783afa9d099bea5af92bf0f3a6090447fc24118907d72c0dc96d11ff11846223c7a10d3e5f4f4cc7609e7b0712c28c31a10a6485462bbfa610a64e83a6ee1e172b92a273c1a429a6ecb1bd207f02ee8688cb69bac89565b2c7da20d4aa5768b09a69bb2d5542f6361751f4eaa7b04fd146241f64b72c3b92802a595137190384ce95303c0a8cf2bf31fed07982989d89416515e05fe84dbcc2e8f2d4997480325d66ae7596acc92f3112052e244b3519415b109267083495c39bd29e32660ba827efd3f85e0e0378c2ca0dd916bc88a85d7b640bc4a84583c20390c76c0dbb5aa) (by decide +kernel)
abbrev c9_26 : Covered 9 b9 b10 271 26 1 := coverRange (fun _ => 0x6a560b8350c03413dc914e4f705c611233dae5c611c58d3a6ffa3505a9ccd4086e74f64987f49326b99ee6dc567a4dee8d2adc3a2e2828c584252ee46aa9fd31c9fe0793d9261f1c93f5dcd4086e736af18613dc1718151cc95c71a451a4f64987c6ac1ba53505a9ccdac8e9f4f724538014b8e00242b480d4086e73505a9cc710cb3d3604ba50d4300d02cc3355807f4ca534e9bfe97184716023815b91233dae1a9582e069c965a01f9a14d3dc17184f72453808da42d350c0340d80bfe11a6f20b912bc6425c57339a1094bb944863176e2828c59e937ba0011aa5f84252ee4d409a45449d240112762b0d2adc3a27b9b715002ba5d2e2828c52ccf4f4971846b9d2adc3a0b31e8fcd24c9ae40017c379e937ba1a74cfd84f7246ae7b9b715350c03ef49326b934deab8171dc51a9e8a78f68ed1310bb797c774ab71c59e937f16e33cba4a3a41fea79bac30bb6daa46e398c59bb61c01b4bcd55934dec4dd12bc5cdb8f0d0767a21e83b8f0d36f4aaa3b9b8f261627a41b379e906b6ae3c1bc3b8e6845ae3c1c86b8e4a1df4bf64cd69bb911dd0fc35a9e9198e67a2983eb8e8300f4ab4f07b8f5e22e10a7dcf743f0d76e3cdd6d9e8a14fee3cdd85d24dff52e3d9c8d1a6f20b86aa9fd3151cc95c011aa5f0052e38000ae9740005f0dc727f81e1c691468d37aae00242b482e33cba4024d7d9d3d9261f1c93f5dcd37b13736af18627a41b3769bb911e10a7dcf36b23a7d3dc914e1c432cf40723b7a023690b4d812e94350c0340d80bfe144af1909715cce65c7714691218c5da3a41fea7a4dee82a358eb4d409a4544af1734b33d3d29e906b69d0fc35a743f0d7571846b94f7246ad12762b0d2adc3a27b9b7152cc7a3f0d4300fbd24c9ae5a74d91d9e8a78f6e3c341d9e6eb0c2e3c1bc39e9198e6e3cdd6dbb6daa45412290bbb797c76e398c599e937f16ed870063629d5ef4bcd5599e8a60fa7a2853fd2abe32ee39a116b8f0d36cb70b3bbb8f0721b4aaa3b9b8e4a1df4bf64cdb8f376174ab4f07b8f5e22f4937fd4b8f672343206ebe2d7760c6108a79a5c06a957a87874b) (by decide +kernel)
abbrev c9_27 : Covered 9 b9 b10 271 27 1 := coverRange (fun _ => 0xe14ba327876aa7276b6aee9d99e36a02347137a9d8a50dee9f87d175ee771bf11c7d0deb7b674b43a2008d54cad2aeab0c6fd8adb01dd203ba883943c8117a22a83a72601f11c9b0b8e67769aed67c7265f9bd303ef400a147221c3ee1bc38ca92f0e78324808e380d8411c1c86fc088f01e995b20e0aec9023608f8724e6a4022fbee86a4ecbf015715f408befba1c939a9007a656c1c3ee1bc077480e003998a46db9210022fbee808d823e1bf0223c0a147221bf62b6c6a2f9131bc096ec724e6a4023608f808e380d1c997e6c08d54ca1aa76ac86c6deba01e995b06fc088f0238e03407c47261bf11c7c00ec5711b1de5a470fb86f02851c887265f9b01f11c9808d1c4d1a894c040552d0f01dd20386fd8adb023553286fc471f0234713400000058434f5f211d98398431d1f611ea53e8432b4f211d52131c6c2cf53fc4e95848803e211d981eb895286e7a1d3579e3af7cc71a4d07837c22c678d79369e3c10ba7a2003e9e40447b49688961a7612453da05c88434f586134ce65d2a200367a1d35c847561a069c17b0840d4fe27a263b19ed477ce7a19a9d847a90c34a72d6d69bb9120d3aaa043535809ee391c49b83f1e934bb8f22d246403a7a51948b8cc53860df08b6d298deeae3938ddd2aa81cae3926ab8429f74210353fdb7848aeae2569e2d30118bee105032b83f481a7a50911b8ea724ae0fea97b8ea657ee0fe546d30160f74ab1711000000146a4ecbf003998a46a2f9131c6c2cf400ec5711c69341c055c57d1b6e484069d84911b1b7ae869c17b00154b43da6ee4481c939a9007a656c1c3ee1be7a51948023608f86fc088f8429f7406fd8adb9e9424447265f9b0235532807c47261bf11c7c08d1c4d8434f5f211d98394f6817213fc4e95840d4fe20df08b134eaa8111230864848803e1125e37db8cc5385124628f8476607a10353fd9e3c10bae3a9c925c4bb8f27a2003e9e874d5e790111ed25a2258d4d60278434f5851349d8a9e898ec60df08b684d33995135be87b7848ae914a2ec4b83faa5e7a19a9d847561a211ea4305c0211474a72d6db8e47126e0fc7a4b895a78b4a637bab8ea657da6bb59fb8e4e376a83a726d2aa81cae3926abb83f951b4c0462f437adedae105032dee9f87ee0fd206d30160f74ab1711e1daa9cb852e8c9) (by decide +kernel)
abbrev c9_28 : Covered 9 b9 b10 271 28 1 := coverRange (fun _ => 0x6a918631a7dd360d3ad55f4f6859acd43c0c21aad47cd3dd15e64f662eecd3eef8f350595b3494595b9e4303ba790c106847d549a11f550e8429f96c01459111c17df5470fd058350595b0d3eef8f500f05c5406b765005292ec71b10d7350e4a50d41656c4f662eed4129a8e36607c9c011bea834dec4f4725091c34fbbe3d3d98bbb36548729417831b004efa6871b1fb71c1131193dd15e61aad47ccd43c0c24ff79bf000acabf1c4c9f3472504ee4f6859acd3ad55f1a7dd361402d9101a6ef22210a7e5b4f50c0b4d3928cd34e455a611f550e9e4304186aaab1d8429f96d3d91f143501fde0d409f90847d549a790c0ee0007833611f550e847d54993dd15e5350bede4d43c036d251656c008fc869e43041a790c0ee4f6859a8d3ad4d334d07753494595b34ddf9a53d32baf8435c55e79fa39f9e879b274a92f0cd25d4c1a79b8bf2b8ceb3be7a296b4b8d2aa5ee31b0b6b8c6dbe74a928b44f4d2b053dc1f8a8429fa427a2197cb8e88206e28e156b8443f2e7a47fcdb8f2832a7a5984db8e698cae392108b8e49de74ac2a4d8429f74610a78338435c54a10d709cb8de447f49729a2d25c84e1a6ee4498435deba10a7dd58429fa2ee3a06fcd250ec974943d351a6ef2206aaab1d00516444014a4bb0046faa0001e0cd0023f21807d0e221c17df5471b10d734ddf9a46f1208b9e6e2fc870fd0584f4d2b04725091c9e91ff346faf90e8429f745a6ee449500f05c5406b7654f662eed4129a8e36607c9cd9521ca505e0c6d3fde6fc8429f96d3d4302d34e4a3353d32baf847d543ae33acef4f647c513dc1f8a35027e42e3ca0ca9e4303ba10a78338435deb93dd15e54f6859a83eefa86350bede4d3ad4d3350f00d8d341dd4d251656d3fcd5188429fa4210d71579e9661367a296b48435c54a10a7dd54ff3526ae34aa979e879b24d762f53b8c6c2db4a92f0cb8c6dbe74a928b48435c27210a7e8bb8e698c9405bbc1b8e88206e392108b8443f2ee39277936084b234ac2a4db8e81bf349729a2d25c84e34943b25d250f4d42635d73484474f520528d86b0af7c28c6512f) (by decide +kernel)
abbrev c9_29 : Covered 9 b9 b10 271 29 1 := coverRange (fun _ => 0xd3ddc1d1aaef3f4d42fa7d4f704b9911c7e1a448cde086a4b4045c62bc60d409fe43502023ee108e26847b310a11ecb7f9e40dd7e790382284ceab186aaac8a023bf0d470fd1673502023cd409fe45016e0e53dc12e60052974c71a92df3502023cd8bcf275c62bc60d767f22350be9f454791a11c6a78ecd409fe41ab0a165718af184f665b10da0a3fb2cc477346f0e8321a92d0106fc8401448cde0911c7e1a35fd8360013bfb51bc3b2dd3dc12e61bf224f8d42fa7d1aaef3f5a8319561a6eeded12bc68784ceab19121862e4485cd827903822847b2dfc014586c84ceab193d92023350591991274f5a9e40dd7e11ecc42002b26de790382234f65c8e790375f448cdd2d11c7defb8423898001e1da847b2dfda74cba6847b3108d42faa3350f30bee108e264f4cac0571dd82b9e8a600a10cf5d1bb7997ef496ca22d2a2b35ee33abe7a3a46c2e79ba5919e886f66ed869cbbb61c1c34a8add94f4cc56912bf35d847b2dfa11ecb87a3b398ff4933405b8f2509a7a480dab8f287967a47fc59e920212e39221fb8e4a0374933e1769bb912a10a7e8484cea8e27a27ee7bb7931aae10873eb8f63f6da6eddf169bb93f27b9ee2b9e8a79f2e3a05f6d2aea1b2e285ecc1a6eedec6aaac8a005161b0014a5d3151e468400ac9b70007876808efc351c17dafc71a92df4f4cac06e33abe71bc3b27470fd1674f4cc568d409fe45016e0e67a480da69bb9129a6eddf1353ef7cc6fc893e5c62bc60d767f22350be9f53d996c436828fecd7f60d844af1a1e133aac6448618b971dd82ba3a46c2e11ecb7f4f64808d12bf35d0fc601ecd3d9723b8f2879610a7e8469bb93f2790375f847b31089e5371a448cdd2cd42faa34471f7bcd43cc2fb84238993fcd627847b2dfa7a298029e6e96467a47fc584cea8e27b9ee2b9e886f64d688d9dbb7997eeed869cb4ff10f2eed87070d2a2b35f4a8add99e89fb9e7a29e7c8366c6d27a48084a3b398ff4933405b8e4887d18afdc9b8e4a0374933e17b8e817dae10873eb8f63f6f4aba86cb8a17b316fdf0f08bd59ac67a4145be54051111828205) (by decide +kernel)
abbrev c9_30 : Covered 9 b9 b10 271 30 1 := coverRange (fun _ => 0xd37085b350f3098d4462704f704bad11c7e1c5c6ef171125f676449d3e9cd40a00f3501b6f7493c0158478873e11e21119e3e33c678f8daf842794546aaac891c64507cd406dbd350e4e8cd40a00f1c4c81713dc12eb151d17cc7056b7a3501b6f4d8bcf27449d3e9cd772b4c362d5cd054791a201fd25f4d40a00f449d3e9c710be893604ce85405034314fcd71c069fa8f4497d9d971bbc5c023426b111c7e1c1bf65a8c69c900c01a4654d3dc12eb351189c06fdb089350f3098d80cdec1a6eedf911fdc7344854f72109e5154485cd8a78f8daf84788444014a5b084279454d40808735059199127690a9e3e33c611e21cf1a88114a78f8daf448b8a11126c16b9e3e33c511c7df6d24f005400175e184788445a74cbab4f7454e611e21cf350f3177493c01534dec4f171dd71b9e8a617a8ed19b7842f6b4f4961fafd2a25cde79ba610a3a467ee8e91af8bb6d906e7a10035bb61c1cb4a7923534deab8512bc091842793ea7a21876a3b39b0ee275b5ab8f250ae7a414e19e905232e3c352ab8e69d52e3c3533b8e4a0b34924cc969bb9131d0fbd119e93feaa7a27edfbb7932dee10551bb8a09ab610a7dd4743ef436e28259d9e8a79a6e2824e7d24c94734937b8a1a6eedf86aaac89151d17cc014a5b0151e46886a204520005d784719141f1c15ade807eda9c34dec4f279ba61001a8b684d406dbd34deab84d40a00f1c4c81727a414e169bb913210a7dd435dcad30d8b57341c42fa24d4e2e6a1bf6c224d8133a150140d0c6fd96a3447f71cd12153dc8427945571dd71ba3a467ee11e2111279f16f912bc0912a344229122e2849e905231d0fbd11743ef435126c16b4f7454e5127690a9e3e33c611e21cf4471f7d8d43cc5dd24f0055d0fbcc3842793ea7a2985ea3a46be2e3c352a9e93feaae28259dbb6d906cd7692ca842f6b4e7a100351bea7662ed87072d2a25cdf4a792359e89fb7e7a29e69b9bcd512e39a754a3b39b0ee275b5ab8f0d4cd0a010f4b8e4a0b34924cc9b8a0939ee10551bb8a09ab7493251cd24dee2b90cad525c1e887513fe4d85c1cef439df04ad) (by decide +kernel)
abbrev c9_31 : Covered 9 b9 b10 271 31 1 := coverRange (fun _ => 0x63a5e7898c65f7bd51bddd0085f4f46502ed158e6a0831a92abc06dc89991c9fdc987144fa7639a820d940bb45d51bddd06a4b6f41bc4747872502e21ca683ad8e6a0830217d3d18c65f7b1aa6aaf06dc959d1c4b31b06fc84136502ed14085f4f463a5e7886a4ff5e1b6a4a0872505b01bf20ed3546f77463197ded8e979e21a6ef23d42f6e0c506e4ef78320310ccb60f1736cd931500379b9412a9b86a0ec1e9a9e70bc506e4e0776ac04b6ab76bee0dcc3be505e65560f59b6250bdbeb9a9ef4ad34ea238ced6156fb5edcd853dc188469c75e5942f6dd06acf208f7af562169bb6085a8113d66a6deb161077cbe6acd44c541b9232353193d2d56e9a539ecacc470fd0584f647c513fcd51850c251f330aa179cd453bd787ae6e54f4cc84d3d924f26a0edaa6121bfdf3a9e09fad8997c536aec975a99065069c95f913fcd4dc6a7bd79e136286c6a285cd37d6648c69bb940da71ddc54ff36bda1371746b488a8e4e60de89365ce511a74d1444f647b61a8432e66acd3cf9ab3c4146a6de6237e9dc681a6ef23c6aaab790045b2986a4aaf01a92dbd1412a9b8505e655408efde81c17e0a86dc89994f7062106dc959d6a6deb1470fd0584f4cc84c72502e26a64194072505b069bb940da74d1441bf2104c6fc83b4639a820d940bb45d51bddd0085f4f463197ded8e979e250bdb83141b93bde0c80c41a71d7966a0ec1ea1077cbe4f647c513d924f22a417325a7257e450bdbeb9a71ddc54f647b6141b93816a7bd2b42f55585ddab012cd3a88e36ab76beced6156fb5edcd853fcd5186a0edaa542f6dd04ff35371ab351314ff36bd9a8432e62b65354941b9232debd58842d16657353193d1a6ed821b55ba694e7b2b3184dc5d19ab34f3e6a7bd79f87ae6e53a9e09fa136286c36aec975a8a17340c801fa77d6648c6acf1050e60de89365ce511a9b7988dfa771a02d76398193f8bd811a144103d647b8638be03) (by decide +kernel)
abbrev c9_32 : Covered 9 b9 b10 271 32 1 := coverRange (fun _ => 0x599e2c5e553a183934c9d05007c00156ec504eb9238571aa5b3740924acc01e9f17008df085ae48e15d5bb1413934c9d04002101b1bbd802407a844e0237e60eb923857401f0006553a18300515c8c07d613901e971e8099d7c356ec504d007c001599e2c5c0135e0e01fffe8003010ef0233ba7e4d32741954e860d6678b171aaa7e054267f7936b447b211ed5e623b0a6c68b43dd283888b70d377e6e5da0d7f4d96eb3b1ca4ba7c1f86fa75d50a3894052832509dfe84d9fa5d89d1324ecdab159247f0838200d0291a27e72fc705f8e64f50b830d96c4ed23674b5210d728384609d168e86a194f4cc579715505c1c4c8d08dac90f8c46da65d41887b55c74a21d3d3299c34e3ceacd96a92d9eb730e2040143348858f768e69bbe022fbc113dd1c5450469f85403d1e6dcb33600d8e6c07356713d1aaddc3984317b914267ed684d5bf53656bd2439d7675e8225ede69bb72313d42d69847cb1461221d053aaa694b6aaee1ca1128dbda6ee44e8427e8ee13415e484890d761369ed26e312fa65f6fa15000003306aa9f81004f72b86a96cdd34ddf9b80145723509dfe8407d792a1c17e3993d3315e1bbd80253d3299c01fffe8008bef0401e9f17007a844e01e971e9aaddc390237c21408df98369bb723008cee9f69bb91395bb1413934c9d05007c001954e860d6678b175099fde53d42e0c5c55417176835fd34e3ceacd9fa5d84f74715211ed5e6365bacee8b43dd284317b9046ef0c81ca4ba7d3d42d6936ac564a109fa3b0d257a911fc20e05d50a38a00d0291a27e72fd411a7e11c4c8d08438ed6e365aa4b54267ed636b243e210d7283847cb1468e86a1984d0579204014335c74a21d22163dd0dae9dc68e69bbe500f479b72ccd80848874161356fd484890d7422ce7dad95af4902c3e22d39d7675e8225ede84da7b48eaa9a520c7151c36aaee1c098b9be2844a36f6e312fa65f6fa15074173440deb014) (by decide +kernel)
abbrev c9_33 : Covered 9 b9 b10 271 33 1 := coverRange (fun _ => 0x41aaaa8171dbd69c487cfa1714cfe8c4ab85a6a77b7561ab398e007ff12d023168100a2c4f3a9dedd5b12ae169c487cfa0d377f311c6a7cb0721c35d1c453fb6a77b7565c533fa171dbd69447f56e871a08b80284a1845bfd192c4ab85a5714cfe841aaaa8112bbd6b025306a071ebe7516eb6057121f3e85c76f5a506aaaa034ddf9bcd9fcd1036aed304bb5413dc151748336cddaccdcb4c6cd3775f82ea6842a7b759892ec71f8746c85e9311d8f62d816d4b350d76a67ba54c82ec412fcbaf4a9bd18e61a236646f2b5eddf70d37787e5c53591d76e8e9d69bb2d53357a49fb3a8cce2cecaf6f1a76e2c9714d63c50be4cf6a77ce3f4f50a605154e31dca7e3d3da71dd7169c778ce7b07fad8c8742958d7ca25355b20922c9affb1a9e910d71dc3bd509a96f30544575a3cbd16f29d13184517fc79a6f635869bd906a7b96f4c752addf58d54cdf3567051681478ef4f4cc57d714d6a16ab53a31ab341dde24447cfa5ea959e96eb869a6ee44f69bb94461342cc684dc979e7b6e093335dfbd4ccd91461a7024246aaeaea005162706ace63834ddf9bcd3775f8350d76a4d37787e1a76e2c807ff12d1c6a7cb071a08b869c775c46a7a44302316810721c35d69bd8d6071ebe754f4cc57c7114fed16ff46485bad81569bb913f12ae169c487cfa1714cfe85c76f5a506aaaa05c53591d714d63c0ff485b4d9fcd102ea68429a71de335c770ef43fa284c36aed305a6f641a2ec412fd714d6a12ed504f4bb1c7e12ebd2a6da6ee511d1b217a74639868311d8f6236646f2b5eddf71426a5bc69bb2d53357a49f9ee5bd327b07fad6ab53a313d4298145538c76321d0a584d0b3183267929635f28942bcef86355b20922c9affb6acd07768f2f45b752addf5145ff1e84dc979d8d54cdf0ca3cd08d59c1450ae0abde81478ef9edb824fa5ea959e96eb868378c3850dd918fc22da1c6335dfbd4ccd91460390c90073ac88d) (by decide +kernel)
abbrev c9_34 : Covered 9 b9 b10 271 34 1 := coverRange (fun _ => 0x2d94d38ba128a2ced94b998a1283922d94d403a128a0eee2792eb9ee27176e2793639ee486cee270e0d9ee484eee3db937b8f6e2fe7a59299b8f6cba67a5986f9e96639cb2c5f09172731a8d44dd783513744cd44e34eb653500d425f29014e0f7acb01d30d4f74c73571e55e935145e9d18850155d9d5e5853773b92ea30a60d3756efb653500d3d3163f4f4bdad0d8b25df2a0e19b05c89b8b362cf68d11f5e085c4f289d713ceef5d49ef5869c09041485d00512bc6c944aeffad12bc664b89c3836e279363000b92dcba8f65a4f74df6971e5c904f74dfde7b921b39ee2717471aa70b148a8b10d3756e53f775bcd3d2ff364f4be142e2792eb00035620b00e2ddb89e4d8d11f5e125c4f5d75714497ab89e4bac09216c22cacbc6e7a598e79e9661be7a592995d4be87141180d31a74e2e049030ab9e96639ee3db2e9b8f6e2fd5cf3cc35098937871adb071241393a7a5986fb8f6cba6e3db93745ce551117394df02526548a84acd39e964a66e3db8bfb8f6e4dd188501f5d9d6e467a37488a3c43c6e85ea821bb8b0d4eee2c354bb8af496e27938e9e92f4e28f1b3b9a41c022ae3d7e82b8f61422e3d7e83b89f9e627ba2c72a12a393a906a1ca9e96644ae3db962bb3917faecec641000003f069c09042cb17c24002e29714e1263871aa70b0003562009216c21a74e2e071adb0702526548ba8c2981725dee53dc372d0231635cd409a17365b557a7a374883513744cd44e34e9e92f4e1a8716d39ee8b1c941296a035d7840dab029d66a6dc824d8b25df2cacbc6c49030ab12413938a84acd3148a8b10b00e2dd44af1b2512bbfeb44af1990d3756e5a3c43c6d129c9a20fe6c67a8f1b3b9447d784a84a8e4e4f4bfcd9713d75d4f4be141714497ab89e4bae7a598e79e9661be7a592995d4be87285ea821b8f6cba6e3db8bfa41c022942624dea41a8729173954445ce537d188501f5d9d6e44451b3aba3718a334a892d7b8f5fa0aee2c3539e966448d93dbccbb8b0d521165ebcbb8af496e27938eb8f6e58ae3d8508d2a4a9cee3d7e839e8879eee27e798bb3917faecec641ea16e2e3937c9fb) (by decide +kernel)
abbrev c9_35 : Covered 9 b9 b10 271 35 3 := coverRange (fun j => if j=0 then 0x2d814d56b6053be6d814f5ba1814aae8605249a181429ae28dfd3b8a37e3ae28c6139ee9518e7ba6dde9ee9b88ee3ab8859e8a5b427a2971b8435c3ee10d70b08429df94b2b09054626826d3d34ada509e924e2fe74a6509dc68e3018d8a44804174ba821974f70c8013d3452f6ab4c6fa86052ab743e8a84b2b31d7462699953d324bf69bb60754276b6069bb604e3019b935c53337d1883ac44f704905a74cb6e84d03e51a74cb0284d09fad3d32b2f46202899d0fbbad9ee9b88dd0cb8d09ee9b779a71ceb01a7025e50e2b4fd69bb2cfe7ba6e238bf9d1867ba54638435784869c17c22c0d9559a6ed7af69bb606e7ba546369bb565210d6c0a34ddef3976848d64f7049b1a74cb6cb8a37e39a74cb21b8a37f4cd9faa96447f5eb610a77e56ab53c4610d70b05b05178e7a2971b69bb9391714c7158429df95aade7c38435c3ed42784b99e8a5b40d37b1464480416e10d70b08435c3edaad316b5b030212e3ab88569bb86ba2feaab19e8a5c6e7a296d084d03cc6e3ab88584d09f9a10a7dde8bfab5d232840778429df6a7ba5475a17f7fcee3ab87a8429f78a2feadf7a41f249e7a5920f9ee95186e3db150b8f6ca2e10a6f998bfa1496328214e8bfa9d92e3d874d9ee93a16ee15108 else if j=1 then 0x2d96244ab65899a2d96242ca12de37284b7b18a12de3eae2853b2b8a15742e2853949ee787927b9e4209ee7880a7a29b2ba3bfdb0e7a29b2a8435d42a3018b238435d42cb2d1eaf438acb053dc3675743e9929426757a5099cd71d0cac282cac56d4baa373669bb14c610a77b18bf9d320da03f338c0636a8b2b17d32ea8e551a6ec3138429d64e2fe72aa3680f456301896e447fb5bd7682a20350e5c7a301a48d8c062ccdaadd29a6ab74ea469db8f7462609b571dc18d69d356ca7b9e2029ee79081a71db901a705674b03634e84297ae610a78188bf9d1867b9e1e48435de4869c17bb2c0d95b210a5c9b8429d7ea2fe72439ee7879210d735634dded86328595244af72da10d751b84356e96e2855d0b8a14ec93d3316e5c53bd5a10d750b8c062c8daad5b816ab5767e7a29b2a69bb91d1714d6078435d42e10d750a509bfc254270127a3bfdb0d3d34aef7426d4323018b238435d429aad316b6ab4bd367a29b2b69bb8505d09b1d99e8a6caa8eff6c39e8a6cae133957c84ce66e210a7bbd8bfa47563285c95a3cc2dae7a57d039ee78ffee3abc898429f76e2fe93f3a41f95168f30d899e95fc867b9e1e1b8eafa9e10a7dff8bfa505e907a52d8435d4b6907a57ba41e8d767a29b4d else 0xa12a8c3a84a538ea12c841684b3412a129527684b2214a12cd485c61f61f742524362fd96849ee8da727b8d8359ee6522a7ba554c9ee365127b995999ee9596daacb22f84297ae9a6ecb07b8f6e322e3db259bb8fd0ae8f28e5b9e9648267a59878) (by decide +kernel)
abbrev c9_38 : Covered 9 b9 b10 271 38 3 := coverRange (fun j => if j=0 then 0x2d96fe5ab659fd4ed8220b1a184900684bd403a1314c2aeb6acb6badcf2be327cd40badcee82327ce4f8c9cf95aee15fc0bb85dc2e2feaa5cbb85d7f22feab6b8bfa5081714ef724626eebdd09b53a509e33ee3273e66743e9165d0fa568448439c5768abf84f4cad45d47cf308bfa50c22fead998bfab229714cd845da492622feab8d8c9f39c5d09b364751f1c0230189295c5331d576923898bfaa9fa327cd627426c955d47c5f18c0628e0d38fbb35da4ac71a6ee49a69bb91fe3273e5669bb8a39a6ee17f509c1db5768abf369bb79063273e568429928a10a7e2c8429f4753d3290375231ac210a7c068c9f393da6ec8fdbadcee8210d59964f4c9fd1d48c5a18429ebde327cd4069bb1fbaeb73caf84356a94d9facd15c535899aade3388bfa5081aade31d8bfaadae2feaa5c4f4d2b9d714ef6d8bfa5081aade99384cc3b62ee175fcbb85dc2da6edbf3742717d22feab6b84ce7baaee175fc6ab37266ee15fc069bb6b91d09c4e58bfaa9721339ddbbb85dc2daacdb8abb857f01a6ee475742739e1d48cd168429f81e133a745a3cc3626e3d9f7184ce9cd68f28e718c9f5afa133a7609e966222e3db5abb8f6daea10a7df78bfab602907de6f8429f88a7b9ea76bb91c9feee4738e else if j=1 then 0x2d96fe68b659feead96f868a131346284bd46aa1314c62e28e198b8a18baae28db989ee9a7a27b9f13a9ee9bfa2e3745a0b8eaf2fae3a31028427c18a10a7c1e69bb92c1714ef6b4626eed93d33190742739fd7691892742733cdd09cbe45c553ac5189430874291cb53d429465d9e5481d0a3f477428f8e1714cd8572864795a6edc0969bd5b56907e550a41d7fb9d0cb8515c5331d9ca190d669bb6be9a6f55c6a41f91069075edf7432dd093d34aeb438c04d9714d61069bb91fe7ba6fe869bb8bcda6ee1e44f4ea8c50e2888869bd74b5715cdc69ee9bfa1a6f554769bd50e13d3290575213195d09c609742903567b9f13a9ee9a7a1a71ce514f4c9fd9d484b56742713e9d0a3fc6b8a36e62e2862ea69c735093d3318b5c53582da6ee4b06ab54495aad64318429f07ae3a31024f50a505715cdc169bb92c1aade9936ab394ae109f062b8eaf2f9a6edbf5742717d610a7c1e8427c18a1342aa884ce7bb2e3745a069bb6b99d09c4e6b8e8c40ae3abcbe84d0a6661339dddb8dd1681a6ee47a742739e9d4854849ee9bfce7b9ea919e9662f2e3db90c8427e2662fe2819a41d97927a519b09ee7c37ae3d36d3b8f4df8a10a7dfb8bfab5ee3285c3c8429f8e27ba698cb8f6a49ee3daa36 else 0xa13136c684c51eda130d9a284c4fd0a1314bf284c3777a131437e84c3995a1314bf684c53329ee9aa067ba6ebd9ee94ce27ba6ca09ee9bf327ba54479ee9b6be7ba56659ee9bf367ba7002b8ea7b8ae3a9cc484296c56e3a9bb58429709210a5e42) (by decide +kernel)
abbrev c9_41 : Covered 9 b9 b10 271 41 1 := coverRange (fun _ => 0x2d96fef2b659fe62d8220f6a184911a84bd448a1314e8ae1109bbb8a36d6a7ba689bb8a3692e7ba69aa84d0996ee3a3fadb8f4e7f27a5189db8f4e3b67a519ac8427fc3512187214620faed426a8464f4ec29613413da74254029d094efb44836f151894303509a87ad3d3aa4c842583422fd8fff8bf63bc1715cc175da09c2daad5dcb69bd6c7da6f61ca6ab56ffa2fe26975c572c2176825fc6ab572f1a6f5a1069bd82edaad5aef8bf896213d3319943854585a6ee49a5c535842134265b69bb890da6ee13434e1f2e90e2887f84d0996da6e5f3b842580e2109608784257de13d3297d752120ae7ba69aa69bd6bd1a6f616eb8a3692e109f70e4f4ca1b9d48471c9ee9a26da6f59e569bd817ee28db5a8427d7fd427868f41ea810daade3388427fc357692b069e9466b27a5189d367f7ec107acc9d6ab54496109ff0d84d04d0ae3d38edb8f4e7f1a6edc6d742915fdaad5da09e9466b2e3d38ed6ab56e8ae3a3fad69bb6d79d0a44706ab572467a5189db8f4e7f1aad5a93b8e8feb5a6ee48674293675d484e2b9e9466367ba698b9e9465867a518528427fc2a2fe2e958c9f5ade7a5199a9e94668aee358cdbb8d677213426588bfab5e632855e39ee9a6627ba69a09e9466dee3d3a0734dde37d3d3319934e3d4f53d42f9034e1f2e93d3297d4f4ca1b8d9fb30f509e1a3cd9fdfb0509a2199a6edc6d69bb6d79a6ee4864f4cc6c6109ff0a69bb6f25a6edaba84d0996142786a769d525c5a7548626ab5aa25d09500a74253bedaaddb2e6ab7687da6ed35e4385458507aa04341eb32750e2887f742915fdd0a447074293675714d6108bf8ba55a6ee24369bb84d22fead7969b97cee3011a348c046496109603874253d21d094e398425821e1095f788427dc39d484e2b6ab54496327d6b76ab57681aad5c918ca1578d7692b069e9466b27a5189d84d04d0ae3d38edb8f4e7f1aad5ba26ab56a4ee3a3fad9ee9a6627a5199a9e9465867a518529e9466898d63e3b6358f4b2ee358cdbb8d67721224bd59ee9a6827a519b7b8f4e81e135f73484d7e10e136900037a42ea4de90cb86e3122f25f6e4e9) (by decide +kernel)
abbrev c9_42 : Covered 9 b9 b10 271 42 2 := coverRange (fun j => if j=0 then 0x2ced10a09ba623d66fb792386cf200e1c59215895ee802e1109d0a37878567908fad847c8f363136cb584d099c2e3abecaa3c0390e7a27fdb843566ee301a2a38429f8a9d09b51372858345d09b5497426d46232829667426ccc5d09b222718b84edd4834a97520d37e10a77cb8bf9d1b22fe7b458bf9e8d9d0999f975204cd6257a7098429d6de30169258c4cf736301702a742663a9d481226895e97ea10a74a88c05a8d23133edc8c05c4e5a6ee47b75213885a6ee4b169bb9202134267069bb8a65a6ee18a6ab52ae5ca1671b8ca0f25e10a77bc8bf9d1ee10a5ed384297711a6ec3078ca06bb613406c58435b1d62fe7267847c8f3610d53b869bb07e232819de84d016da10d6d848bf9c5628de1e158435531daad641174273a2e10a7e398429f8a9aad64168c068a8e7a27fdb69bb2c8dc62dad18bfa514610a7e2a8ca08c6e10d59bba3c0390e10a5c8f8bf9e40610a5c618c068a8e10d59bb8ca0732ee3abeca84296e022fe77f284296d4a7a27fdba3c0390e3281bbcb8eafb2a10a7e1e8bfab64e32855d98bfa50ea3283c809e95fd5a7a57e47842992ae2fe94368a05a22610a7e22a41f14c28f30dbea3cc32be1340cf1895f010e3283c7c9e96628a8f2f43ab8f6d736e3db6dc else 0xa13136d284c51f0a130d9ae84c4fcaa1314bfe84c377aa131436684c3998a1314bde84bd49b84cf3de6133d0889ee94cf6133f6a684cf465e7ba544c84cfded67ba566a84cfe74e1341369b8f6e33ae3db6b09e965546e3db5a19e9659827a5987e) (by decide +kernel)
abbrev c9_44 : Covered 9 b9 b10 271 44 2 := coverRange (fun j => if j=0 then 0xd53ce90acec91b1b30878ae28024cb895cec4408e37c234e4a140da0ddb62e7c2818078a8330238df0a2573b11b30878acd392e88368390c80a125f32e3645dc08e37c28a00932ecec91b11a6ffb1c719cd6f16f00fa45874150895cec4628024cbd53ce90869bfdb81c6731805bc04f8161d0106cc21e2bb3b246c754f3a4234e3ef651888aec5db8ef803f93eaa430bf7604725d0211c97844da12a6084cc3c7518ddb56748034f61339473aeb319232da2bd13684a5461330e0e463771962e47e05bad86b6ebacc539cb68ab08d9facf7447fc2f1744dfd243552cb845388001137406444dcf0a34ddfc4a10a64e7752bc82114eeeb7af8c205e10979d9cc8197a8d377e0384298f623250560453bb6a2be30926bb8500e732066f934dddfed3d34b92509c2062d93075ab59f55210b4be5742d2f521427869f5c52f2e1aace5a8748422cae2549d03f569f44fd5a8e04f4cc6a5a6ecbb25d9ed161d4b3000d2a1ff08fe629b93f98ab21a6ee4998429928a1330ed89edd5c6e78c975d5209d9259cdb3af34dde384012431e34e3ef64d39285034e4ba20da12a603684a544d9facf701fc6db0da0ddb6368390c8d377f1234ddf80cd3777fb2e7c2819427869f16f00fa45bc04f84f4cc6a4b8d9177161d0540587404169bb92662573b11b30878ae28024cbb3b246c754f3a42447fc2f11888aec41e8d0f90e209888429939e10a63d84f4d2e48a5166725c52f2e118ddb5646377195a6ecbb2430bf761d200d3d8b91f81610a64a284ce51ceeb61adbaeb31922bacc539cb68ab09427081843552cb9aace5a8752bc82232505605d9ed160a3f26df453bbadd14eeda884cc3b62be30817af8c249a10979d9bb8500e732066f9752cc001d2108b242d2f95d0b4bd489edd5c6c3210a100c842404fd5a7d13f56a3807fc37819e325d74fe629b93f98ab202ebd95f0baf69b87d9929b5209d9259cdb3af03b28d840dbb57f else 0x2d96feeeb65be252d96fe6fa13108be84c42afb65bd9dad96fc51a1310cfa84c43beb65bbe7684c4ff2a13141ca84c4a17a182898684c4a19b65bd59ed96fb42a131113684c44cdb65bba3a84c5101a131460684c4b26a1828dc284c4b28b65bb5fe84c531fa1314e7e84c4d44a182963a84c4d46a1314e7a860abe8a1314e8284c53a49ee77f767b9e0ec9ee7b6827b94ed79ee787ee7b9eeaf9ee53f9a7b9f0cd9ee548127b9585e9e961e567a588a49e9655627a575979e9626ce7a596679e95da9a7a598859e95e3127a57f1e) (by decide +kernel)
abbrev c9_46 : Covered 9 b9 b10 271 46 1 := coverRange (fun _ => 0x2d9665e7b6598f2684bb76ab6598aea84bb879a12eea5ee28627fb8a181867b9eda2b8a17d4a7b9eeb19ee7c33ee3db8d7b8f6dae67a5955ab8f6d6aa7a596699e96621d715edb15da32fa5d09b540751f5641d0a342d7428c83dd0a310059bccdf16c211b48bfa50ee32744cba12eea5e2fe94898bfa4de966f315e5b083e5a2fe921d8c9d0ab684bb8798bfa49ae2fe8f3e59bcc13d6c20e878bfa443a327419ea12eddaa2fe915c8bfa41353d42fc95b07e005a6ee4a8728406a1a6f639569bd85dda6f6068509e3551768b2cc8429f88e7b9f0cf8a028ece10a7e718429f5894278b365da2c2ba10a7c059ee7bac6280a1958429f14e10a7926509e289d768af9f8429ebda7b9eda28a02821a10a7b448429e8d54268ef959b8d485aade9a0718de7227a598879e9659a67a5955a4f4cc811714efec9e96621e133adbb895d6acee3db5aab8f6dae53d32fe65c53b73a7a5966984ceae762575895b8f6d6aae3db8d74f4cbb5d714ecbf9e96556a133aa8e895d5e1ae3db6b9b8f6e35da6ee4aa718de8edca1021b895d6b028f2f420a3cbc80a8f2f0f36ab7a84dd09b542751f580e133adc89e9662227a5966a9e96556da6ee51b7426d6cdd47d5928429f8c27a598aa9e965a327a5957d) (by decide +kernel)
abbrev c9_47 : Covered 9 b9 b10 271 47 1 := coverRange (fun _ => 0x951efc1253ed4b0d5128a174ff25e956991d0159d54742cc5fb105897249166d41e009be811567551d15a64740d5128a145432d9a2d52759c047a95616ff3a3d59d5474d3fc97a653ed4b014f822d80404bfb2d8dfd205bada5d56991d034ff25e9951efc10009f82d157ff34c571db022e65e8ab544a28594fb52c2547bf0400000360b72618f2ec52c05bb435536e48fc615c8f09e576f6644011e2342dabe23cbac51846ebc30cd5be9a226e60c569ba71d071ca67a19cc98b5b73087440bae5198b754c0b10a32e0b4296b9f807f95a32cd11a28b42fe135623d3fdb68c3486edd0b59bde0a0f1c4b7ccdcffd5a22d6a4359d3e542941faaee2e1aa341424d73b008bfe7a2cbd5a50b4085096da38d3dbaf85266dbad629bd913bf1c0ff549d0257242d56a125d40cc2441dce90349de805422fadd06ac9c2d2cc56319cded2e1736769cd064faad419db9b34586b6969d5255679b07545bfd16d16fcccaa9ebf5cee77bc951e445d345a9890325c435636765df1b9d73bdf1764250a9e7a33ab934386a00000360011e2340019e61cb317ec4150cb66853e08b61ca67a1802ac90a01fe568c58972492d52759c712df33157ff34c08bfe7a166d41e0703fd522d8dfd20571db021ab270b45bfce8f16eb6974b997a2a567551d15a6474069d52555a98903294fb52c2547bf042dabe23cb34468a6ed0d54db923f1873ff5689cc98b5b2cbd5a51baf0c3374095c91b98315a73087440b3158c624e4090c93449592eb9466034c03df0d264d3679b07545c4356350a32e0b4296b9f8b40850925359048b55a8492d6a4358923e733737b4b85b68c34874f950a5bde0a0f252faa4907eabb85bfd16d2765df1b0db673c90935cec736769cdd40cc246dbad629bd913bf41dce90094e5f605bf332aa75cef7c422fadd03779daf4193eab50676e6c9ebf5ced764250a26d8e3989b144b49e7a33aa77bc951e445d347934386a) (by decide +kernel)
abbrev c9_48 : Covered 9 b9 b10 271 48 1 := coverRange (fun _ => 0x69fb34b448cbe5cd3a8f29742704f112b60d3743eebd869d8eb844a393491218e2734dde0a348de2b78410204679c0e9ad28a826b48de31184101edcb2ae31734dde0a071a46291c6a4a591218e271c691e51d09c13c2ce6e118d3778281c34a4a8721b81f44a39349d0fbaf6368af44054a8bc94486389d128e4d2027adf74083a76644ad834c0813f042cb0a6a469d8eb8743eebd8087093a020ea16912b60d301b15f4c69f5763742704f0d3a8f2901b67144702c0a7448cbe5c6ed7df3005161b5715cdf544a3155210407b744a72b1b48de3119e703a68011ab814485b855128f7a684101edd71b29e1d28a826a10408111a71926d12066e05c76f2db48de311d28a8268b3a7827d2378adc6a1ff225c532330d3da31b9e703a6a1040811448cc08f48de2b734dde38d12bf240a3c04aa679c0e9fa3bd888f49f86adbb77cab2e301a73b8c0650ee301a40d2c6434f4b19196bb61c6434b190dd34ddfc6d12010f5a3cc1c4f4b8ffddd2e3fc7eee3ec66d292b4ee7a3e91ba3c826a68f20966b8d90262e364068bb7f878b4b988c769bb9402301a0c8a3cbb8568f00c00bb831f5b49f87079e63d41da6ee4fb743eefc28f30dc8a3bfe4aae344857bb9168f74b790482cab8c5cb39b846005161b4011ab81152a2f2469c649b1a87fc88d3778281c6918a4d3778e34486389c71a4794b8c069cc70d292a1c86e07cd377f1b9e8fa46cda2bd1069bb9401a6ee4fb021c24e86e1b1b6020e9d986c30b481c0b029d12b60d30204fc1006c57d32a11d409715cdf544afc900a8670ab44819b82e30194344a31551128f7a6448043d68f209a934f68c6e301a0c8743eefc348de3119e703a6971b29e1d28a826a10408112ce9e09d1233023d2378addd09c863a3c04aa68f30713a3c8259ae301a40a3cbb8568f30dc85d1599eb4b190d3a3bd888f49f86add2c6465978d3a4bbb61c6434b190dda3c030028eff92ab8d90260d91ca8cd2e3fc7ee3640682df6095aedfe1e2d292b4ef4b988c7b8d1215f49f87079e63d41eee45a3dd2de412110e75682d9c510cb677c582cf7f9aa62e626e) (by decide +kernel)
abbrev c9_49 : Covered 9 b9 b10 271 49 1 := coverRange (fun _ => 0xd607b73f5fe962dd901bc5cd3889971c6888b469d79cf0047100c06a35371c3384a06eb1ecc1a75e73c71a222dd901bc5c011a4fc01a70b905bc0299017f4f0069d79cf34e2265f5fe962d0046ee3006946b40277d040587454b1c6888b4d388997d607b73c0035a230059e8885b9223d15cbcaeb6406f17d7fa58b7581edcf1a6ef3dcbb3fd092e2c9538e90a47f6e95c895bb8758f8297117c0145d731c13c788bade4e0335c4a2069cc3f9367cb9886edf9bf505ea54673c0d424614869a29e3f6a45db10d230a412ee41dbb0407d0ccf1aab7e60b5c7f84340485f4d3759181c641264694ac5b364f061e7949e388c7129a510879486a53f63b8f547878b033dfc08beefa350d851cd8c50c1842798f67a448799ee15224594808f3684a138d434e36847674e62ccbd649ee5c8767a4947215a749b0d3778c48434fd3cd8a5d168c886c027a4fe4f9ee73d1057bb1aa4f4cc8393dc004884768ef918af2729dcfbd821332239e29570e5a6ee4fe8435175141136449ece9cfd1372c6584275c6f87c111b1a6ef3dc09e0447005175cc011c403004693f0011bb8c505ea54407d0ccf01814c7806a353701a70b9006946b4364f061c08beefa1c3384a05bc02993684a1385b9223d1bac7b30d3778c4161d152c572f2ba4f4cc839a6ee4fed901bc5cd388997d7fa58b7581edcf1aab7e60704f1e23a4291fdba572256ee1d63e7949e38350d851c3afeba72921e384d434e3646148698cd712888434fd3cd9f2e628a78fda93dc004884351751176c43424e6528a30a412ee41dbb04d8c50c1340485f4d375918847674e631c4a690deb1ea8d8a5d1628024c71108794884768ef941136446a53f6383959013e3d51e1e2c0cf7f842798f63221b008b32f590594808f462bc9ca7b3a73f0f13caf67a494720c194f24569d26c9dcfbd811372c650dfb0cea7b9cf4415eec6a82bfb51f84275c6f8a55c39e1f0446c10166f7) (by decide +kernel)
abbrev c9_50 : Covered 9 b9 b10 271 50 1 := coverRange (fun _ => 0x13ceedba5c6eeba9125f5147427160971eba65743edad5120d9b75c6b0e51715d4ad34dde1b67826dbd9e09b74a7826da2844fdeda113f7e6844fdf44b2ad66634dde1b5715d4ad0242640c07f486e362ceb71d09c5822ce713ecd37786d5c6b0e50089361d021efa41d0fb6b53636d3d454a2d115c5752b571ac394027ad2c0096fb3c1bd1d6746ed4b122cb05a5d120d9b7743edad571eba651bd29fc06f57ab04fe267b4b30d09074271609125f5145c6eeba86f2f81f1bb4c4b53f6197a0052928d121871244a37a01129c46c844fdf46113f7e69e09b688011be904485d1c5128fdd5449d3a3e113f7d1844fdeda7826dd21a724458b2cae9e5c76e1d571eba66844fdf9a113f7b69e09b6f469f0f6b5c533448b33cc755c6eebae7826da29e09b74a7826dbd350e6685714d03ba3c02fce8ed189f84baf9fee08aadcbb77dbca7983221b8c14e1ee302033bb6d945f4998fafd26641bb484945134deae5971dc416a3cc36328ef8e7c849d385aee3e825b80ecdf67a41596a3c7da5e8f20f7bbb8182cb4a37e1dd28df57b48e82008429fa29d0fc256a3cc1d4a8eff2d89eaa4a2749f4ab3d27b75eda6ee502742722ae8f2f471a3c049b67b20510d28566cb4a43ff42cab5998b39c4fb1528b444014a4a30046fa4069c91161a7c3dacd37786d5c5752b40909903350e6684d8b3adc9e60c88571ac39434deae58087be909e905658d8db4f58429fa29a6ee5021bd1d6746ed4b121b82697c6f4a7f0358da6c4d5e6ae91bb4c4b53f899ed0fe8f11c9ee4ab544861c49714d03b2cb2ba7ae30538727acf1a171dc41644a3f7568f1f6972ccf31d5d0fc256742722ad71eba665c6eebae113f7d1844fdf9a7826da2844fdeda7826dd29e09b6f55278de8a3cc36328f00bf3a3c83deee302033a3cc1d4a8f2f471e99e7e8aedb651784baf9fd13fe5a2d2663ebee08aadcd26641bb4849451a3bfcb628f0126dbb8182cba6f1665849d385b4a37e1db80ecdf74a37d5e44c41ff748e82009ec8144349f4ab3d27b75ef4a159b2d290ffd039309664f8efe2da521e2d5c06b5edcd6429f) (by decide +kernel)
abbrev c9_51 : Covered 9 b9 b10 271 51 1 := coverRange (fun _ => 0x545bab514e190da654cbeaf4c102781c3ed9255160d95bf96151afe4b4bb01ecc6125dad89b6ec2a10c07b2c1e7d526e006fc7a6d1bed5c1d4e2011099182a21b693c3b023435e8b6be8bb2db2e51808d0a687eaddd0c72632941c943443a9d90f83b9e3c507113bd97d4c4b0c6fc7a241bed69f5fac3b1a1c98b400724fd78022fcccc6a7a7681bc46cd408bf3331c93f5e06fb5a7d1c9434406fb57071aa6b0006ef1043022fcccc7262d001bf1e89072632941bf1e9b400abc3e1bbd2ea8724fd781c98b4007113bd9023429a007b2c1e1aa7843403e98111bed69f46fc7a241c44ef6408d0d7a01ecc61000bcb3e1bc04ab87250d101c98ca5008d0a68023435e870fb6491aa365d804107941bed5c1c6fc7a6d01ecb07807b31841c3ed924000000484dc9cae1369733842797721338d138425bd3213319b034ddfc860f5186c84891f9278d335c842798db4ab1bc7b83ff440d38eb496a10ae5278dc0278486ec674ab9257b841c1ce1096fa64f4d2de6107825784dc9a767b6e6389e939d3ae39afecb8f2a4213d3a02969c774be7b7763084da5a96e3a267cb8f469367a40b1e8427ba453d91df8b83f953678f9676d2fbd676e27571ed249581da6f5319b8e66d593fdd0fd9e85ebfee3c33b9d2a8b0434bc0c108429fa253da1f35b8439a2a12247e3d24de4934c02350b8a0635da6ee501b8ea8bb53fcc96684dc9a734bd2c00b8f4089b4ab5369000000106a7a7681aa6b00000abc3e34ddfc8400bcb3e34e3ad246f11b351bbc410d3d34b7900fa60453d3a02901041e5008bf3331c93f5e06fb5a7d8427ba45a6f53198429fa25a6ee5011c98ca506fc7a6d1c44ef6408d0a6801ecb07808d0d7a01ecc61070fb64984dc9cae1369733841e095e0f5186c69c774bda842b9444a30f7d125c99784891f913d91df8b8e66d593da1f35b8ea8bb512749dc8486ec66109e6365c4bc5974ab9257d2ac6f1ee1070738425be9915fd30c84dc9a7514aaf6cb83f95353fdd0fdb8439a293fcc96684da5a9514b24ed9e939d3ae3a267cb8f2a422e3d1a4d5c0422827a40b1e84891f8e137269c9e3e59da7a17aff3b9e3c534bef59db8f0cee6e27571ed2a8b0434bc0c10d2f4b0034c02350b8a0635ee3d0226d2ad4da59532fab538804415160d9553864369516ead4) (by decide +kernel)
abbrev c9_52 : Covered 9 b9 b10 271 52 1 := coverRange (fun _ => 0xd4dda7ccd4092e2c32bbb71187f6dcd921e18807667731a761994b9537da01e9909c0a2c76c01d99dcf6487862c32bbb7001452811c64224c07a8bf82e5bfc340766773461fdb70d4092e21a70f098baa2091017df2b85bfd1fed921e189187f6dcd4dda7cc69dc7642e4cec8007a76ef16e96a830caeedc35024b8b53769f31aaa7b811883d152ecb1b813d34b35aa71f441a84e6a8b605b434d9fab595da05fba7753a734635d28339b055a72837f6b372d2dd1a6ef14dd335efc6a792dccbabd6cb07a77fdcc2be71a83c2a98071ac49f34e3d7f541aa5a5cc11e4e88dcdac7607f0eba7a2847434ddfca0d38fc18506a30a519167fdb835e607913a2ef84357950d3777bb8433cde541a89c78c790a4661fcc649873015dbde05f6350d81e8d38f59e5da12b8f702d5d4df0575dc6fcd4f86acd5675a6f642984232019d4819398c8c13027a49b1eb0d1546cbdc292f4f4cc8613d42f857520e4ce12235b5d242bdcfa827f1f8434fa4da6ee50869bd8e3213411738488d4fa7b6e30c38c579dd36aa5551c645c786aa9ee0004f98c469d866500514a04d9fab591a6ef14c07d74681c6b127cb9537da34ddfca0baa209134dddeecd43607a01e9909c07a8bf869bd90a407a76ef4f4cc860b96ff0d16ff47f85ba5aa069bb94236487862c32bbb71187f6dc35024b8b53769f34620f454d38f5fd2c0d62b8d38fc185da05fba10cf37934e3d6793d34b35aa71f442108c8066a792dcd3d42f8511bbab0918d74a02eaf5b2da6f638cce6c15681e9dff772837f68c2be71a83c2a9817684ae328c2994d41a8c29752064e541a89c77520e4cd19167fd607f0eba31e429184d045cc8e528ab987f3193913a2ef9873015dbde05f68488d6d77c15d778c8c1301ab3559d8488d4fa7a49b1e2303d196c34551b0889dac8bdc292f9edb8c33a827f1f8434fa4c307a2d423854b58309a98c38c579dd36aa55503925d700ed7398) (by decide +kernel)
abbrev c9_53 : Covered 9 b9 b10 271 53 1 := coverRange (fun _ => 0x723017231763a801c5205535f8f5545da45a02c33762834de479070637ca1c9f77f00663c29b0cdd8a176916801c520550d437fef1c64233c710202e01695e96c337628d7e3d5531763a801a6f7d74baa202c2edb631856903cb5da45a035f8f554723017206aac7982e9fe848bb40563158ff22c7148154c5d8ea01c8c05c834dde0217684b395dc4b01b6ef5ffddba9c45a310451f8c4b1ec0d9fab445da05eba12226c983c8a2173db0208b0cdd6f68dd791036ae3ae611f3a5c5dc3e1eda87300db0a9ff133d512f3a35df51cd9fac8a4f4d2d19d4e202669bb2efaac46f7e8c4113f50cda5ef34ddfbcd71da3b17538232ae22e937b88744284285a29e7562dbda74d203843513e1d4e084c6a7c0a5caede50bc2a7cfdf8e8f70936ae6a55a6ecb667520e626ac1f2388bf9ed790d262068c4b1e393d331e35c52f229d4819b5b895410b20a1048e7691e1842d53a669bb943210a457d752064dda9bf44ac27ff7437eb74ece3b88d59a6ee4d38bf9d21613411af84dbf872121cf04a41ec09f37358271a6fbee46aade4e34dde020d3791e4350dffbcd9fab4436ae3ae407d58e6367eb22870637ca34ddfbccbaa202c69d3480cdab9a954f4cc78c710202e69bb9430bb405630198f0a405a57a515a40f2c563fc8b69bb934d76916801c5205535f8f554c5d8ea01c8c05c827b0a3e53d34b464384d81971da3b15da05eba10d44f869bb2d99714bc8a43b465ee10a457d5dc3e1ef6ef5ffddba9c45a0f228856a1cc0362fe7485cf6c0822c2a7fc4b0cdd6f73d512f3a35df51dd483989752066d5d4e08ca752064ddd4e084c69bb2efae22e9378c4113f5a9f029784d046bc3c0a8bc2bb7942c4285a29c2a7cfdf8e8f709b895410a2fe7b5e6a6fd12a312c78e84dbf87309ffdd010b54e9b7eb74ec0f202d8b8ee235684873c108aa35e722a8d6ec8a2d315228b4d048819762a41ec09f37358271ddf2cd40dbb628) (by decide +kernel)
abbrev c9_54 : Covered 9 b9 b10 271 54 1 := coverRange (fun _ => 0x9bed9a11444fe42d4149378044225e65eb44ce1b3b5642cefa12c5b4c5bc02844d8c08cfe4986ced59197ad133d4149378b38f9c00252fee05bc3e9d021650ea1b3b56401108979444fe42000112d8705ac8616fc851003d0ce465eb44cc044225e9bed9a10012293f16d4e38070d0d0e00d08a4350524de5113f90a6fb6684005161fcba9375d2eb872f68b2b2f7a29b0b3b8da0c02e3980a1400015d72ea5f67918dd54584da99651744da1b76c966b97d758400479d49188f2032ec38dc6e1389b9b794668d179362ee6314ca407d1ba55c52f34c554a65d2dadbbf8b7557626d938949b624659025186c911ff1517513e475148e96d8b76930a848289d594d4cfc69bc8c75c52d71576ae2985b86cf0552637c3d179a97b358a837028336d9714bd4b751e14d62e7959e4519f0216585a7fa10cab906aaa0125c76aef97686ed95b9aac815215372cd6c6fdb8506be469d3294a10d45f78c9e325a7b7448b9e34f29b6e60de24eeadb89a6ee1978429117a7ba52d88c93f54678aba15dbc7c9993c69b660000df880121e89005161fcb3be84b2ce3e70000015d700479d4807d1ba5025186c85b4c5bc1a6f231c705ac8616d4e3800a0cdb61aaa80485bc3e9d16fc851070d0d0e0233f924085943a00f43390034229086ced59197ad13369d32949a6ee1975113f90a6fb66845c52f34d11ff1510ff34c61714b5c52ea5f679188f2035c52f52d71dabbe0fe7749118dd5452ec38dc68b2b2f7a29b0b3a136a659b84e26e4355ddd645d1368610d45f784291179179362ee6314ca5d4785355da1bb6576ae2986d938949b6246594523a5b56e1b3c1a120a275653533f5498df0c3247d228c9e325a7ba52d8cd62a0dc36d38bd5b9aac811467c08596169fe8432ae454854dcb35b1bf69edd122e324fd510c757d2c41dffb7066e45d422d90449e34f29a78aba15088e9f807e0c94adbc7c99b6e60de24eeadb893c69b66) (by decide +kernel)
abbrev c9_55 : Covered 9 b9 b10 271 55 1 := coverRange (fun _ => 0xc0b8bf6702e2e24d52f486f5291d542ed58890bb563d92ceb43505b5150f163d9ee804607fc2ed58f64bb56224d52f486c54922782e4f087c032da3a15b5ce74bb563d9d4a4755302e2e241527c5e0093ab152d5e6f445902d1c2ed588935291d54c0b8bf64001635416d1718456be7202d1a630f54bd21bc0b8b89302e2fd9004789917686ff45c9090e2362bea40fd1fe21db5530d8e84c6a00146a11461ee365146c148b5423a5f30a6d78cb6beca9dd980d21c9a92d57670c25735beba1ceb75c8d2098b5398b85dd11cc653407d25124482e9d11106502cd41430ed8e483876d54cbf321397f01fe574d713ef975bb7921c43d25f78e1dcf1e38ee77f776602c06fb0e125c509199cc7f6d0730f01cb9bffe5cd2945e6c44eefe61c0fdd5dd087828751e19416e7181410b8f666e21ca5f5aaf81b06ac9eaa7420d8bdd4697695be79a4041d52e47439a9aedff06c669d52f4a7a40254751a5bc9cd6fa719d678c274bfdbc9ea71a925a988a377421dec67b93e359d202895cc3bffbd2b038bba889cae000924b4011e2640051a844b3ad0d4152489e0549f1781c9a92d407d251201fe574c5b5150f2e4f087c6fb0e1216d1718405cc226163d9ee8703f7572d5e6f4456be7201ab27aa856d739d1640b470b4698c32ed58f64bb5622469d52f49a988a37c0b8b89302e2fd94482e9d1713ef97250bd99c9899c7a5c5091997670c25451b0522362bea47421e0a1db5530d735beba1d08362fcc29b5e32dafb2a73add720890c9d4224322ea7a402547421dec798b85dd11cc65356ede487cd41430dd478650731fdb43321397f751a5da638773c7730f01c9dd980b026d07a6b9bffe5c751a5bca7b93e3524328aac44eefe65be79a416e7181425221060926d2ac10b8f66442ce9b6735be9c67480a255aaf81b08b6d5f310754b91d0e6a6b9d678c25cc3bffb107601549490f9cd2b038bb4bfdbc9ea71a927a889cae) (by decide +kernel)
lemma c9 : Covered 9 b9 b10 271 0 56 :=
  (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin c9_0 (coverJoin c9_1 c9_2)) (coverJoin c9_3 (coverJoin c9_4 c9_5))) (coverJoin (coverJoin c9_6 (coverJoin c9_7 c9_8)) (coverJoin c9_9 (coverJoin c9_10 c9_12)))) (coverJoin (coverJoin (coverJoin c9_13 (coverJoin c9_14 c9_15)) (coverJoin c9_16 (coverJoin c9_17 c9_18))) (coverJoin (coverJoin c9_19 (coverJoin c9_20 c9_21)) (coverJoin c9_23 (coverJoin c9_24 c9_25))))) (coverJoin (coverJoin (coverJoin (coverJoin c9_26 (coverJoin c9_27 c9_28)) (coverJoin c9_29 (coverJoin c9_30 c9_31))) (coverJoin (coverJoin c9_32 (coverJoin c9_33 c9_34)) (coverJoin c9_35 (coverJoin c9_38 c9_41)))) (coverJoin (coverJoin (coverJoin c9_42 (coverJoin c9_44 c9_46)) (coverJoin c9_47 (coverJoin c9_48 c9_49))) (coverJoin (coverJoin c9_50 (coverJoin c9_51 c9_52)) (coverJoin c9_53 (coverJoin c9_54 c9_55))))))
abbrev c10_0 : Covered 10 b10 b11 889 0 1 := coverRange (fun _ => 0x77038a88a7740eb00476ffaf07e77200e8667714f311a77c7ed1414f7595938770367309774f65a0a77067451977362f83377cbbf10b4f80bb3b4770bcee3e7728a0cfc77161aaf177c85f6a44f579bf69770eb3ea777372114c77d0183984f5f1145e771be160e77ee584714f5689146780812d244f706202577edbf7b20d46dc889774039ede7744b30a27786740b277146f47f77c8145e34f7510d6177406bd8d778ee74d477382f4b277cdd183e4fbe9d0e277858f1ce773b5830e77eb626254f7554a91775b0ecc377cf3fe1e4fb7f527c782b51376773b3db655043d021b0da205a6d772939c72776569bc9773a5153377ef56d664f75800a57728d1dd477801e23e77d268bf84fa78dd88776f8b28f781750cc64f962e94178095f14e4fd6dd07d5046789160056a44a57746219f9774935426781b0423b4f5d14a6277599ffff77f9552534fe52e571782c1bafa4f941801a50508e72600947488a7780cdbad77f96cce650118383e78097fae84fa059525507320c4f00588a074782cbddc14fc8e5f8d506f588960091d64fb782888e350046df53f000a46524774bbabe6774b6fa54770232830779c8304477cb94bf54f7c7aa49771e3e02f776a3c1837736f496d77d95f16c4f9c6a5c6771c2a7a7777f4a0ba77f6eedfb4f80a386777806354b77f80828a4fbcb89227822257f54fb3ae8545049cce35004b76d25774b69c8a7725e49e877940b0aa77f63bdba4f808c54877315d32d779db5b4c77d8d32444fc9d71cc7757b92ce781a7786b7726601da77e1b740b4fd64496b50565a6270db4b006d774caf5837754cbc82781ee82404f67e03b7776f9a2f477f8180bf4fa3d36827800a55835018863a3507a03cb2005c4b4d9774b17440781f7f3374f87742457800f3b164fec8e614505816a3a009f57c647824464564fd3c9a597824b33620055daa8e507e16a9b0089f7f42001fbc47d7742a9e7f776a4c968777fa9cdc781e669db4fbd63318776a8d43f777fea7b9781af614a4fc14b5187797263b277aec50ae4fff8351f77c44e19f5011e728250356714100b48b51c778a8fdde77701844177b04f23d7745bed9b779ed939d77dad5ede4fe973b427827a7d59501ca1cc55050706a80df1d03ff77974193f78179137c4fe21eb9a77bd2e84877bba5a8c502e1220a00932534b77c63103a501e28e0b5077c064100bc4e546503ab826500f2981e10013d45f97773fd91c77990d88277b7b38547754803b7779ab596077b92986b77b08f69f782254fcd4ff49765d50317ad970096e09ed7797ef0a178209205c5010229d177e7d2c7d4fed434d95058142c30e02fc32d77bdbb9895019faa605033b187e0104b2982507f62d8600ad679de0020cdc087796abde078201efd24ff3a142b7823cb6d74ff7325a25036cb01200cc815537806ffd01501e221205077e454a0e3dd80dd503b91bc000f35eed40018d5c88780b61438501a13f695038033f5010906ce3507f4f38f0e2efe5d100210c427503c2f37900efcbe1b0d7976a060d5f68bd3) (by decide +kernel)
abbrev c10_1 : Covered 10 b10 b11 889 1 5 := coverRange (fun j => if j=0 then 0x3ccc345343cc80fa603ccc449b26c1275bc10010f044582e76a7e648f30503f073c4b1c90d6b53e7c48f3026946ada21fe7000cb5aa6073c3ef50000c1f793000a3e82648eed49da82e33ede707408011b0d6f77b7748eece1ad07407efbd001cf46386ade4d9e600150d21d0013c644776e35c541060cd7847001be9a510608970e8001350a1c001052e90060cc35470d77125b40020f1c8300185163c69c55bde67717e6937013320a0f69e35a20f001dfe0b70115225e6 else if j=1 then 0x780ac37fc782d902a250814e1245060a199b5084a73d3010c752bd42dabcdf3431eb3c494320185d3508065b040e2e1ab1a42e3dd1f1503a354c042e54e4e50d7b1f99643424e9c942dcc6a5d0e69a963f42dcfac2f1b80f0b681ba19d0a242dabd16c431eb3fc243201825a508065e7d0e2e1ae9342e3dd56a503a3583942e54e16c0d7b1fd0f43424ed4242dcc6dd60e69a99b842dcfafa81b80f07ef1ba19cd2936125dfaa43424ae4c42dcc35d21ac0290f33605b9bfe780b5fc4228a68d8c736078e8f028a82e7bd1b8c45aed782cf3e48357d861c428306e179357d9af261ac0b07df282f891cf782d9029428ca5c0ed281e6d713358a6b80d else if j=2 then 0x1703ba7c40ae32f1740aee102950ae1e22640ada2f3340ad7fd1070ad89b10b170e864920ae70b7da0aecf601e00093581e0d67e7b690003e08940005167860019b24dc0d609eae0001e9055f000078e6300116508800027e520 else if j=3 then 0x35ea2101b42b938cc44341fa9a043289bcbe505e326bd00e91d2c442db6a10942d728150434acdb6350404d8e1012d7ed5435ebb4eb8505c5a5b64329ac66600ea2edc9503e7d4de434bdf9e1012e78a5b42dcfab801ba3159be1ba1a278035bf68bc835839a3aa36127d96c782d8323d0e41beaa635c0f9d4043200e6ba43212053800d0a47f742dbc6b4a4343541860e5174a7c43441a6e728b932b791b6a104c53585268bc434243ed042dcc35760d623260e42e44ff9642e552afe001d1cc2b42dd910e928db65b7b1ad488571782cf3e493613139070e443641443438972b1b6b86e9328b845b5542dd01cf51ad600b0728da6fcf642dd01b78 else 0x42dae468842b8b05a142e37b11235c8aa32d50805cf3400e7f0ca5431fc31e042d726da4503a31556360e939e2012e5c379782d902a535c07eb2a43298c7e00e226c170434a382af3585f4aab0e664adfd42dcfabfe0e46cce290e6877cd035e34433935891b31143411384942dc929b90d61b1755507e01d98359e9f0154343e79100e0c8a41835efbb1a142dd623171ad5b1b04780ac45d51b581277a0e4f077c2503a1a99c4342126b13612f4b8d1b6bba22842db8cdb23581af2da0d7783df1782d8af3f0d613edc01b9ce299f507e9e493503c1021d0d6227f64360656f601b48f431f28a71ef85357ed8c4a283086d6b1ad01b62c281e395b6) (by decide +kernel)
abbrev c10_6 : Covered 10 b10 b11 889 6 2 := coverRange (fun j => if j=0 then 0x782d902a735aa038e735ab159f635a2cc454780b5b6dc00ec36aac35e651a0935e76b2fa782cf3e56360a66773010c2d1d042db702e935cd810f6434bdba4e00ed611c14328abca735ec80838010c49c6235ecb23a60e218b3c90e646f1f235cc3922635ebb36ee4341aa4e142dcabf1f010b02e8735bf69e3435ab696b4782d8a84c0e23cda4e35e38ef2935cb8992c00ee61ddd35e55aa3e0e21907120e2ce41d03585227d0360d62b70358a4d4db010b4e701780ac4cc635e8d7c6e0e4439f19358a6b4140d7aeb4c20e646ffc7782ceeaed780b60a230d6227f6c35f22ad470e25c64391ad4870a836132cabb1b6b9076c0e422d9270108ee124 else 0xa1bb33e0107897cd0e632a7090e1a9c11a00ee056bc0e48eb1110e00dd2f20e449a1c50d7bcde610d73eb3330021fb0670e51f6e450e421469400977a1670d73eb3330d7bcde610e00dd2f20e1a9c11a0d7c5cecf0e521850701050ff0801071e0bf0d73eb3330e449a1c50e48eb1110e632a7090021f9b820e517ea5c012b832e900ca150b90d7bcde610e449a1c500ee056bc0107897cd0d5f89be90e520000801051252c0058850ce0e00dd2f20e48eb11100ee056bc00a1bb33e0d793586f011569c9700f83e0e7002bf369d0e1a9c11a0e632a7090107897cd00a1bb33e0d6285b9b1b8d2ae021b98bc698358bc4255358bb8a17357e4c38842dce0c211b41351730d5f6bc750e4ed36461b9d1c5855d4e0a8df434c9accc5061fc359507fe13ed4f96e0c331ad42e0e85dbccef670e6429740432a87f3f50151ba7c5061fc0926ad26a16377bdb9e210e4eb26ab281e1a1d85015325c842e60f58e42e603e0642dd798a343436e08427d4349a60e51bfc0e1abf0fc7e507c069d8358bc40bd358bb88bb42dc4101642dce0c061aa05e787282f5041e42e53dd77434779f386a8a8114850374c0e15d9242dd46aeca9aa26aec10e050d790c10d357d6055e5dbb97b7242e60f79842e603f82503b8888342dce0e680da0acc791abed7c5d281e248783606233625d4e04e98503fd8669503fcd0e75dbc668771a92cee2c281e39595357d6057c36061cb7b360ecd6346a8ebbaf96af493861780a9d511782935d6542dcfc80542dcb24a443433a5c65db8a8c495db8354d95d923bd2b782d6acf278070aa83357da0225503bef6695dbcc9c1d507c2763e6a8ecb17a6aecb0d336af49d03f78294243e) (by decide +kernel)
abbrev c10_8 : Covered 10 b10 b11 889 8 2 := coverRange (fun j => if j=0 then 0xc01ed3500beed3b50df8711ac0df7d1945010c74c3a0e44185330e6a9477d0e6b1a9970e449e74d00bedd62f0d620fab80e51595380da8341fb00977c43b00bedd62f0e449e74d0e6a9477d0df7d19450d610f20a0e5058c8a0095dd4830da8bae8000bedd62f0e6b1a9970e44185330df8711ac0d6169d960e50b38160095df04400710281f0e449e74d0e6b1a997010c74c3a00beed3b50d605f52a0e4fa8faa006f7cb3b009771d840e6a9477d0e4418533010c74c3a00c01ed3500016c6fc0112e52fc006f4ffce007054a770df7d19450df8711ac00beed3b500c01ed35001dfe0dd1b8bcb4601b45c11683610396ad3613d86d842dd7bb7e4342c914d2833e639b002193b411b8b59fa61b434099936147f8ca360f91dc9434408fff42dc3bccc35494bef32895dd8ca5dba4a5cc4f9dce6d94f9b6cc285d2ee758c5d2f5e4907796c31b0779740fd400ef5e80d1abeb0b601aad25b4835cbdb3ad35f1a9558434408ffe42dc3bccd27ba23a9b00f2f42711abe3f6a61aad9f77135f25074a35cb33ac942dd7bb7f4342c914c34edfdeb528b3c6c1a5d981b44c4f7fd21f14f7cce52d5d6bf24cc5d6b4abe8781f7f7b0781ffd5d41ac1471d65d98090505dba381d00da955a7e5083b3805434b587755d99b59ec27cb01e901abed29065d9797b965db9c6d160da847390434c9bdb750842adfb5d9a3381027cb74b99281e3959642dac45064341519863552bee06355241a4d782cccd97782c46b7d77b96674e42dcfc806357b8c689360448c895cfa3398e4fc2995e877b8c5eaf782d6bddd77b96b165357da0226357c113cd3604cd9cd4fc463fa15cfab1b2b6a80a478f782c36ccd77b8efced else 0x72ed570e4674f55e65674f55e66467614d66467614d6547a9bcae46a856ad925d32f98786a5e5ecd63606420d635e4124e843435549216ff2302a1b8e6759c1b479780c28a8ca6e11b49bad9847a9bcae4467614d65674f55e6616fd6ebf623f6c081f0e4ef39f947a9bcae40e48b247a0e2e96b07467614d66674f55e6516ff5a24b0e4ef3f8a0df97069d467614d650e264e69128a8b407a467614d6672ed570e40ad48a61623f5821b60df97037a674f55e660dfbc77360dc80b5c6674f55e6572ed570e4001e6c51a23f58253b0886f6f8e43435549235e4124e815e316e3715e31766d6a5e5ecd60021ffccc17ef6723543435549215e4115bd3606420d608858978609b921bc15d32f98780021886ef17eeda0f835e4124e814abeafaf3606420d6137297580061421c2e6a856ad92000445b312fff1341c6a5e5ecd60615235345d32f98786a856ad92061472a630614244e31ac00f02b16fed778950806dcf9467614d64505e3eb2d5d788b32c467614d73674f560d30d5faa498170015aac43210513147a9bcae5434334e7b4321259e7467614d8172ed573535d9af48816001a24e650806d1c46c1df546650806d2425d788b18676eedbe0176eedbdf3281e3e9333b811a4122fff191e776f6d431543435547e76f6d40b775a0fd2f06a856ad7e503af173153d5e88d2541a4732553d47219a5dbbb68e36ad1bd1785ecb1c6ec744674a1b281e395982f55fccaa2fff13e8a50806db7b508072ed65fffc3ad75ecc1bac5744759d3a503c0ff1860022a2bb50806e28a6aabbf8eb6ad2f16216a85e662e467614fc8674f560c842dd01bab47ac37b7a48122e65843212589076f7ce83d75a1f25287447d55ed5d55bfaf0) (by decide +kernel)
abbrev c10_10 : Covered 10 b10 b11 889 10 2 := coverRange (fun j => if j=0 then 0x675197a79675197a7867505f1ec46771e0ec4678569784678569796a84316fd6a84316fc6a8450b2043423b22043421bdfc43421bdfd0aeecfd3923f582c370e46291440e245e6da46785697928b82427b46785697867505f1ec16ff8b9da17eeda7f64678569790e2dfa6c20e2e2e75d0e473b3ba46771e0ec675197a780af14075d17ed39c75467856978012c97f6c010b2c97e46771e0ec012cd6778675197a790ad526a7623f5821c667505f1ec00cabcd5800cb13a44675197a7800c6dcbd4675197a790021a88dd22c455fb514986f33f43421bdfd137e2791143421bdfc2ced6732a6a8450b200d62e0e3416bbbedcc14b23fac043421bdfd14b1a359b43423b2201497e30686a84316fc0021583d116b88a72709bad214a43421bdfc43423b2200886067c609b9998966a84316fd0003a96f02fff1342c06239aeac6a8450b206a84316fc0622f9dd26a84316fd061eb16191ac18226816fce89a860016928e3605a4ea43605d92c253d660fa7600169047503fcdbec0d60b15762329dadfe3a4d51df25d99195d2503a6c6093a4cb5c505d991938b5d95ed3bc5d9a5844060023e9466c28268ac6af37e9706af37e97d6c28268b96af37e98b6c28268c72820135e23b7fe1b9a2ecb70d816ad14dedc6ad14dbfd6ad14dee152a2bdbd86888e91d8503a405826000ebfa25419961816ad0af4506ad0af40552a2bdbd96ad0af42d6888e91d9357ed8b042f5427fa83000e8b8b69c0d23fa69c0d211b507ecc21c69c0d23ff6aaada81c5d9ada78c53d7070a852e7bd6a769c0c03b6507ecc21d69c0c036b69c0c03936aaada81d42dd9dfb247ab9b71848122e6645ece5d6d95dbb1435d5dbb1460a5ece5d986503fd1a72 else 0x61523e186614ad6ad109b54b96b614df916b09b2292d109b9909864267c20b3427cd07972863d01a1429765cd11b3cdddaf1b3404d0b01152265b012b9f3171b3404d0b1b3cdddaf2863d01a109b99098609b2292d109b54b96b09b9909860be602b3c0bfc987540dae3703a27fd28a5527d1e0a65614df916b614ad6ad109b2292d10be66b8880bf80b61b2804c2a2b0db2077b527dd01bf4614df916b61523e18609b54b96b0be39c0aa0beb7c5a41af4a24551af8d4d7427ca84f34614ad6ad161523e1861b3404d0b169752b5f17d281adf429765cd1427cd0797014b855af0c3eb46f6014b856ec1b3cdddaf17cb2ea98169f1aee2429765cd14267c20b30c3b2085a014805d81014805ebe2863d01a10be49782f0bef9db22427cd07974267c20b30fd6126930fd99223a26f374a0f0d5f68bde0617e2e87355aba7e63557114f8423b25c1648fcbf58249007cede46ce60fa60d5fb9ea504d1d548b2406e95044faf3a49b5ce0a01504f6a338c430b7cfc9d22cd86e441abed0a4e0604f5c08540a7c9845ce6d43f54faeec22b4f6a3332c3cddf15253cde058070d791e4b304e43adb623f7f524e4fd51a0864fb296a374f723d87e30b43a92b22bb0fbd0281e38bb40613872af5418d55ce4fb2e4c175cef12c114f723c87b3cd69e1523cd6b245a1b0cfdfbb2f54286af16312330f176c110c3352f71b7b627dcb9e4614de3276627e68c3f42dce7aad53d7077af602439cd83c11492585d10444464fb554e3f48fcd421d55273a75d1b19f87273b7fe75bf1764b1020163892dba3544a49c7614a4f3da6281b3f5d6285f9db442e58d0d347aba11773c09dc4d26020272344fd3ae0de4f9faa30b49006958f55237ce01) (by decide +kernel)
abbrev c10_12 : Covered 10 b10 b11 889 12 2 := coverRange (fun j => if j=0 then 0x6157cf6766c4a595340af1a72516c49c27d10af23dfb409bf21e7669db6539c5ca392c70012b97cea69dbd14ea010d0a150012b2bb9c0be609dce012fe4366012b2bb9c09bf21e76010d0a150012b97cea0af23dfb40af1a725109bf21e760be5efd2c1801b92f30db21f1b11aee268ed0db207b2e6c49c27d16c4a595340af23dfb40be602ebc1805e994b1aafb76456c49c27d10dc023e1e0d99b03bf6157cf6760af1a72510be39c42a0beb62be40d4cea45d6c4a595340036e19d80036e185c6157cf676012b2bb9c16bb58dbc0bef7f6250fe26395169dbd14ea5ca392c7026f7e124e1c0925fb5010d0a1500ab2f3dff0bef9d54b69dbd14ea0c3ed4fe069db6539c014bc14d3014bc159d012b97cea17ec3780f0a957d7795ca392c7001480568f69db6539c0c3b1fbb90148056890d790c102074fe3cc33523f682c3ce27421f3509eb05f3523dc4954909b81253a41e9c791ad44f40d16fcdb9602406cfb44423327f38552763a673523df0e455288644321fd04e891ad42e145061a76c5b540a62fc45cbfc79123ce27433469f5c0e315cbfad7853ce25e4690d5f7632e062081db123f7f4b634236d1c2a3ce273fd835238e57a421cc47f315cf85c70282f5047b061f581195418d4ee369ded67493ce273fbd7723992fe6a0566f4f3ce396cf500a5444302f545c12c23f7fdd430b66e0f4b6c411b5a134fa897d862867e78062867e40400a2db6ea47ab675bc541b6a78f0a2ebdd516d9b301ab34fcfd2c86da00d0e36da00ca86281e3959e3b8000f843c09dbdeb2406ce676423637e78425c60de049091ce71490931aaa42dcfc80e04effb1863c09dbde6541fbf1db6a1ee66c66a400200f7777fff1930bc3d026 else 0x615365b5c6c41b2a390ae9978326c41b2db20ae9974b909bab835c4fd3b31565ced8c4342886a0ab44fd3b31541b6a0ae442886a0ab6011178c830c00ceb782886a0ab61b6a0ae442886a0ab409bab835c0ae9974b90ae99783209bab835c23f5c293e240b2003227fb52b4027fb68d6a27fb68d676c41b2db26c41b2a390ae9974b923f58e0ce240b128d91ae11e96c27fbe9fa427fbf46536c41b2db2615365b5c0ae99783223f58dd55240b125601ae11ece527fbea31d27fbf49cc6c41b2a39615365b5c2886a0ab62fbc8fbb6240ae18184fd3b31545ced8c4340c3af0fef0147f5d4b0147f59d21b6a0ae4423d3a1cc430105e4104fd3b31544fd3b31560ea2411e00ea240f140ea24128d2886a0ab42fbc8fbb4240b38c125ced8c4344fd3b3156014bd074d0c3b2784f0c3b27bc81abf06a8007361b95c301044355428fde83e4fd7f91e2428fde9e030b38d6c830b38d34f357d9e667061af7eb9481a9d179355acf3154f9fb3c9b428fde1c93cd6a236f3cd568cc8357d9e2ee061af8232481a9ce00355acef9c4f9fb4014428fdde503cd6a1ff63cd56894f281e3e8f4233e1e28c2fff1920d355ad4f0842976b016552742da355238021955237fea0281e379d70616b198748122df766a3748a2c4fb2a05c54fd581b0d3cd6a1ff53cd568cc9281e3765e0616b1d0048122dbfd6a3748da54fb2a024c5d11fddbd3cd6a236e3cd568950284109f163b8cd1c2c2f76f90163c158e2b9355acf9566c3d4faa0627e64376627e646ef42dce7ab047b411844541b84f3e481a9ed4e5d102f4045d105e47848fc3f03748fc3f3b0284109f1453db855cc2f76f9014541fe3952355acf9546c3e1d8fe6d979d0fe6d979cd85) (by decide +kernel)
abbrev c10_14 : Covered 10 b10 b11 889 14 4 := coverRange (fun j => if j=0 then 0x6c4ae403a6c46b28780af2dc3536c4af78d30aee972f80af2c8aba5cca5d7ed5ccac5ab90e46971295cb11ee090e2cf73990e2c8f0cd0be26348d0c00591470e2c8f0cd0af2c8aba0aee972f80e2cf73990e46971290af2dc3530af2c8aba17ef653151805978af0dae5a2636c4af78d30dae73f911ae2d7a596c46b28780aee972f817ebfb9a11801b15f30db219b006c4af78d31aee160b70db1ffdb06c4ae403a0af2dc35317ebf2b4a1805994810d507f4736c46b28786c4ae403a0036e5496003a793320e2c8f0cd16bb5913d16cdb0c281c07f11bf1bf297cca5cb11ee095ccac5ab903bced3550e2cf739917ec6a4bb1805e92625cb11ee09014bb830c0c3ecd4205cca5d7ed014bb83870e469712917ec50ae4180603a1d5ccac5ab90c3b2482401480f01e5cca5d7ed01480f0991ad4297d307539b09e3010210ce4236379f030bce7d51425c5ea744242badf130bced3090d5fde60f233dcbaf3301025d323515512a955244ec3255288505b351537acd5524541f9281e376f9061b14c723c15689f65cc48d81530bcebbc63ce395bbb69fa6cc8769fa6c5d11abecff650757d4c562fff10e204232910ae3ce395bc94251cddc54253d65a430b8920870d7986795232873e4d2fff129e6350a50687552c430a9552b95d7a425165463552b9216742dd011970623a55383c08a23fa5ccd1cc053cdf643f93ce395bbc69eb620e569eb619b70deaa1ef947aba11753c08a2777541fbeaf26d978e2c46c423d9cb4251cd5596d950eb220df9ad1c953d740c75541b83a643c15694656c45fbd926da00a8954242bb3696d866918642dcf4b0d04f0966fe481226281481aaa8cf776f89fac6a484e7646a373eba830bcd859e else if j=1 then 0x76f9e859874499ae387449a550b74499ae35503a37b4a76f9e859f75a3dd6e369c15833b42dcb35ef5ece428355ece42b14283153fa65ece42b192830bb9d5282f49c6969c15861969c15861469c158335357cc78ae5ece4283b6002103e3281eea1066c2901c1f357ce8205357d993b153d6e71b553d6f188b357eb2f3953d6e71b8357ebd5e61abef1d656c2901c18281f8b8a9358a86747357dba38777e44f64077e44e16c5dbc8598b6ad28cc8b503bab3ec503bac8c0 else if j=2 then 0x76f9e85aa74495700e75a3754686c2901e4242e57f66575a3722a475a375343600242bd742dcf484775a4102506001a7cca42dcf562a6001a4c2b357db845835875af1275a371f2b75a374fca600242f5042dcf4bc075a40fed76001a804342dcf59a36001a4fa4357db87d135875ab9976f9e87c26001a816842dcf609453d6a338e282040fda357ed234f6c2901c2a357d86227357d9af84357ed76a56ad32aca16ad32acb35dbd2363a6ad32a93a5dbd239b35dbd239a1 else 0x76f9e85a676f9e85a869bfd82da75a23786242dcfe42f69bfd834e69bfd832669bfd83715d9a4fc855eccc24f85eccc24ad28202ccf15eccc24d542dd8207942dd96dd769bfd7fd569bfd7fad69bfd7ff85d9a4fffe5eccc28715eccc282628202d06a5eccc284e42dd823f242dd9715060006a5625eccc27da1ac0291a56c2901c281abfbbaf6357ed23596c2901c26357e22681281f7724e357e3c7356aacb5ced6aacb55fc5080a6c836aacb52835080a6ffc5080a76ed) (by decide +kernel)
abbrev c10_18 : Covered 10 b10 b11 889 18 6 := coverRange (fun j => if j=0 then 0x76f9e85ad6751d570a76f9e85ab688926c0e42dcfe431675137c4b6889c466269c11493c5d9a5187c5ecdfeac352a398ce942dd8355a4677f67d242dd96de2357d951736751378d26889c42e969c1145c35d9a51bf55ecdfee3c52a39906242dd838d34677f6b4b42dd9715b357d954ec52a2fb60e6c2901c2b281dd138446789460a281f75d84357d99ac26c2901c2d357e3c741281e6d7cf42dd01c266ad25a7956ad1b8f4c5dbbb18d36ad1b8bd35dbbb1c4c5dbc53495 else if j=1 then 0x71944e4c476f9e85ac69c178cbf69c0dc87242dcfe43269c178cbe69c178cc169c045778503ba48f85ecd2f8ff5ece62e4828202cd035ece62e45357ef0d13357d9906069c17894569c17894869c0453ff503ba4c715ecd2fc785ece631c128202d07c5ece631be357ef108c357d993d95ecdc6d725ece631bf1ac0291b76c2901c2c281dd138b357d99aca3b7fcd544281f8bfc2281e72b15281e6d7d76aac131306aac1680d508007e946aac1649450800820d508004b30 else if j=2 then 0x7449da87e7449d93a876f9e85ae5ece9c839504071a2c744e36fd669c1b23f85ece9b0a9503c460a469c1b0f225ece9c57f503c48a5053db82fdd42e5508c842e584a39744e36c5d69c1b207f5ece9b422503c4641d69c1b0ba95ece9c8f8503c48dc953db8335642e550c4142e584db269c1b23396c2901c2e503c4944453d72572842dcc729c42dcfb40b53d726bfe42dcc877242dcfc8e1357da03005d78c569f5d78c56af5d78c41d9505e770a9505e7857f505e7856f else if j=3 then 0x7449f4b9075a41167a76f9e85b05ece9c6b542e57f66c75a41103575a4119486002440b042dcf487075a4117296002442cf42dcc29b96002439bc357db848142dcfa9a675a410cbc75a4115cf60024442942dcf4be975a4113b060024464842dcc2d32600243d35357db87fa42dcfad1f69c1b21b56c2901c3042dcc342360024437a357db8eeb357ed237853d740f10357d86250357d9afad357ed76ce5d78918a55d7892696505e458df5d7892a0f505e45566505e44775 else 0x71946322676f9e85af6889b8c026889bf29042dcfe43767512e381675134bac675134ae8503ba9c674677f366f4677f373328202cd1a4677ecf0842dd96e02358a6a78f67512e00867513483367513476f503ba9fe04677f39e84677f3aac28202d0934677ed28142dd9717b358a6a41652a393c9052a38d602281ec0d746c2901c2f281f75d9d357d99ae23b7fe22a6281f7727a281e72b3a357da030f6aaac07f06aabfe323507fef9aa6aabfdfaa507fefd23507eb21f0) (by decide +kernel)
abbrev c10_24 : Covered 10 b10 b11 889 24 2 := coverRange (fun j => if j=0 then 0x28b3b60c128a788f06282f64ecc281e3774d28a788b8d282f64b53281e37ac6281e3433728c9c503e281e536a4281e6d7fc28ca5c1d60e68bd85b0e48963de281e536a428c9c503e281e37ac6281e3774d281e72b131b8bf649f0e647c9bf0e6b5d7b1281e536a4281e34337282f64b53282f64ecc1ac14e1b528ca614ed0e461ff440e2226ab428c9c503e281e3433728a788b8d28a788f061abedc96d1b8e65a010e647e2550e22271ed281e37ac6282f64b5328a788b8d28b3b60c11abedc5f41b8e656880e647dedc0e2226e74281e3774d282f64ecc28a788f0628b3b60c136078e8a536078e9614329d256435f2237d5434429fae434389f30501a05c44501a058cb357d9932643442843936131db8c432a7399243438c7b6434389719505dd1fab42ff1c34b357d98fad4344280c036131d813432a7361943438c43d4343893a05d781f0db42ff1c6c4357d9aedb357d9af9736131b212434c9ec9142dd01bb442dd97a2a5037f2e165037f2a9d42dcfac5e42dd01515434c0a54435f22342a42dd9c56a504088f2d42dd95d3d42e136e7d42dcfa8e542dd0119c434c0a1cb35f2230b142dd9c1f15d96a86fd42dd959c442e1371f6358a6b80d42dd01c4743442a041361480c14357d9af2636078e8f042dcfafa842dcfac2f357da031d357da030143442a03850620dd3e5d9a4c8a4507f4e5b0503b9f95b503b9f5e2434424c0d42dd9e06d434424cd1432a73d0e5083b4c745d9a53318503ba55c4503ba524b42dd01c5542dd01c3e360793ccb5084da46b503c2a0265dbd1934a50809ca5750809c6de42dcfc81342dcfc8d743438dbc7434c07b9b434c9cfdc5dbd1d4125080a0af85080a077f else 0x28a81fc8728a81eea3282f7f2ff282f831811b26dd6e0281e33c47281e37ac9281e34339281e381bb1acbe0ce1) (by decide +kernel)
abbrev c10_26 : Covered 10 b10 b11 889 26 3 := coverRange (fun j => if j=0 then 0xbc11cd80d7bd6d780e003d0c41ad64e3b10d7bd70f10e003cd4b1ad64e03828cb0e870281f086d8281e6d80e282040ffa1b8eac64d012fe4ad4010853ca4281e6d80e281f086d81ad64e0381ad64e3b11abedbba01b8eb04a60e245ac3c01085bd76281e6d80e28cb0e8700e003cd4b0e003d0c41ac19c4211b8e7d79e010da1d60012d8ebb7281f086d828cb0e8700d7bd70f10d7bd6d780d5f6a84d0e4f26c5b010976a4e00fb7fbf81ad64e0380e003cd4b0d7bd70f100bc11cd80d5f6a4d40e4f268e2010976dc700fb7f87f1ad64e3b10e003d0c40d7bd6d7800bc11cd8281e3e8fd1b8c3f37a36132ee2728d7cf796357dba3e650808320a434c0fef5434c0fb7c1abedc8e65080a0f5b35f0e5be81b9f7f257357eefbe9430342ee85dbd032856a8e2547c1abedc56d5080a0be235f0e5f611b9f7f5d0357eef8705015a08085dbd02f0c6a8e257f51b8e5ce7d28200ce7b35f0ec0a0357e5550a360650f4a28daf696a42e5868f342e58657a42dd0148e357d9edfd361314d194348702016af4a224650406ff865d9ad3f825d91c551a42dd01115357d9ea84361315092507bc44016af4a25bf50406fc0d6af55363a5d91c5893282f50e67357d9ee2428c924d64357ef16fe36132921250837a2da42e586bd242e586859357da0235357d9ee3c28c957a9a36101d697503c4418e36144627a42dcfafa542dcfac2c281e3d500281e381a328c9044965db787b77503b0f6be5d9aef5b26af4b6bbc6af4b684342dd00770357d9ee0a50806e2645062912405d9ada7c2505e5927550408841850408809f42dd01b6d42dd007485080a0f825084d3fb4507bc1dd55d9aee0386af0ffcaa6af0ff931 else if j=1 then 0xd6f04f830e021eabb1b3ae23cb1ad20890b0d6233be31ad6567ba1acd0c94b1b2761a6828ca746e828c93eed7 else 0xdf56a0d20e6b208150dffbad4c0e1ec638d0e6b20b8e0dffba9d30e1ec67061b6b48af71ad638f7d1ac0da389) (by decide +kernel)
abbrev c10_29 : Covered 10 b10 b11 889 29 4 := coverRange (fun j => if j=0 then 0x10c7533d0dea057ff00c78ccc70dfb77c4000e6983080d734a6cc0e628b6530df7142321b495fe6e1ad2a6ff50d7823e150e0c36bea0e64610f40e2197a751ad2a6ff51b495fe6e0e628b6530dfb77c400d75052be0e2d20b4b0e57608430dd406fec1ad2a6ff50df7142320d734a6cc00c78ccc70d792caa40e0bcc6590e5bbdd5f0daceecec1b495fe6e0df71423200e6983080dea057ff0d7507caf0e509601f010098ca9009b0e3e30e628b6530d734a6cc00e698308010c7533d0d5fb791e0e0bccd900122d330f00a7ecb040dfb77c4000c78ccc70dea057ff010c7533d0021930c01b6afdc8c1b990c80a358b247d0358ba501736078e62a358a84eaa4320bb9ee1abed291b35e2e7b091b94617bf42b4aa42d35c296bee357d9b1845db8bce685d5555c4e28caf6d0935e3892975daec074835a2ceea542fe90b0777be71c056a5fab22a6acec3f0600ef4d9191ad463b411b340312d35e57b82c357d9afd935e42700a42e56c84335e4c1ad5281e3e903358a3c056433ef021a1b0b22aae35877c2a542dcf77645d91ab7e3505d1ec4f281e379f6358a560f4360a6de2a5d25073a342e1c77ee6ae7307d9782461ad8780677c750108ecfcc282f834af28a82b7c236147d60e358626c4b35c1f7a9c42e56c8424320bb9ed3607923c942dce552643201f5f25d4b8bce5505d3b8625d999cc7d6aab5c8fd6af4b6b0e357d9e68642e5527df4342eedbf5db3a2952503fd568e6af0f4cec5dbd02e4e6ad322c8142dd01b7342e53340d505babee73601dba565d25020706aac0b4566af0f25566aab5439b357da023b504034e34431f7de885daec45ef3555ea3576af1073f56af0eea446aab5c421 else if j=1 then 0x719cda12572f327a7f72f3483cc7445758b1281f6945c74457594d76f08711f76f08728e281f551906c1fa08d96c28e7487282e94cad53d2c18331ad59c0ce282f4f0457445754b376f9cde0776f087259357d792486c1fa090e6c1fa079f1ad6567d353d2c1ccd283158220282f5471553d2c1c3147afaddcc1ad6bf1a447af8d47f28313e4e0282f69b663b88591a5282bdb37e282b4461b282b3f2c277e44d80677e4483ab503ba981d77e44c59d503ba562b503baaa86 else if j=2 then 0x359d87e45359dacc9f357fede7a358023bb2782d903320e41bf62242b918bf835c0f6e75507ea72dc35c2de1cc0e0c17811507e67cd835c14cda135c2efe8e0e0c560313580aa1d342dcc5b090e6595b6642dcfaa5d0e6558f0e0e2cbf7fd359e3022235853ccc5503a6798143431c0f40e20d6b98503a1a53d35857f3674343300700e20fea9042d77fd6c35860f4790d77017e2358624fbd0d769d3840d7986fb6431fa449e431ff3b9c35a0250f91b493cc1b42e416ad3361312eb8010c30986361327d8f0003262a40e1fdc68042e44eac53613145050003759a23613290ee010c056770e200535c3581fe6e61ad1bb4e60e64795190e6410455 else 0x72ef2183572f7c5cfe76f586f5f76f9e8696358a883a572ee9cad776f9e85b376f9e869f358a64a0276f9e72ed76f9e7373358a3bd4447a759562282d11d0a282cdbfa172eaf3b626c29009f36c290096d357d933096c2901d1f6c2901c33357d6a60f47ab024d7283157790283121a896c2901d166c24a05df357d7a6fb47b42b6fe282f838b3357ed080d47ab872353586114a0281e396d235833535977e4ada786ad305077780b5a8fe5d9aedffe5dbcfdd77503c0acf8) (by decide +kernel)
abbrev c10_33 : Covered 10 b10 b11 889 33 7 := coverRange (fun j => if j=0 then 0x72edfd4ce75a2030cb76f7d9f4576f7d9d6f42dc620c672ed5aa937447294ac76f9e85a242dc98f116c26f333d6c26f359b28315403a600035bf6283157afb1ad6a049675a202ef676f7d9f1b76f7d9cbd281ebdc2d6c2901c2253d47582c281fa067c47a9c0493281eedf1c1ac00abf76c26f33ef6c26f35c5357eb2fce600035dcb357ebd66728200cef247aa62ece281f8b94128308d9e2357e3c0c56aac807aa6aac67ad850806c9d96aac7afd95080594d85080721aa else if j=1 then 0x7195b9b2c7449f351172ef202c8688888d23503a38d477449f2e9c76f9e85b468890b74442dc98f6652a25b7e753d725528283157ec753d740b9a1ad69efcc282f4b1e07449f481a7449d91a8688886de7357caf49452a2e01446c2901c34357ce827c53d73f21c1ac00ac03357d9945252a25d72347ab85cc8357ebd68953d73f89128200cefe281e234333b8138bac281f7185b357dba429282b0f9cb77e4116376ad2501685dbc48d3d6ad25003d5dbc48e68503b6e8b7 else if j=2 then 0x7198a1e7e72f7bb5c872f7a150272f7a173f42dbc0934719cede5976f9e85b572f7bb26242dc98f7047a734cf0467c12b2328315404f47afdaab71ad6a04ac1ad4349b972f3750b7675553c2372eacf2f0357ccccdd47b420c626c2901c351ac042bc73b886ced9281ed3f31281e3ce7e47b40713f47b406f02357eb2fe347b420fc828200cf091ad44f1603b8420efe28308da07282f8a0fc282b0f9f46aab2c9bf6aaa8ab26505c4b3325d7698462507e7c526507f1e3bf else if j=3 then 0x72f68e7fc7447ebc5c7447343d07447ebda1503c3b38c76f94ba657447ebc1776f7df7cd42dd8c7cb6c26f8d9b53d537ba3357e4a2a260003b45e357ef0a27358b9f52d75a20875e7447eb82376f7df71b42dcf0ccd6c26f8e4d53d537f97282022a586c28650e5357ebcf4a357ecde8553d53812153d480750281eea77d53d537fdc281eee72a357e3212647b2f41fc281f8bfeb358b08b61281f71f955d78bc1576aacae113505e6e9295d78bba5950809fb13505e6f027 else if j=4 then 0x72ef2fd6f72ef2fea16889b1bac76f946e0e503ba461972ef296e46889b24686889b22b1503c37c07454cc394c454cc3a7d357ee66fe4677e0997358ba30b3358a66d07675121a975b2a6341d5b2a632ec42dd9104252a386cb152a386e68281eea1c447ab8f0e4281f756ac357d955ef6c286048e52a3865ac357eb2fad47ab958a1357ed2406281e6704247ab9576f281f76c09358a867ac358ba95626ad1efb8b77e3b1e5e5dbbe876a6ad1efa6a503b0f0de5dbbe888b else 0x28b89729328dac9f1c28b8214ec28da5486728dac9bfd28a6ef85628c9232c4281e343b4282f4f77c28da55d97) (by decide +kernel)
abbrev c10_40 : Covered 10 b10 b11 889 40 2 := coverRange (fun j => if j=0 then 0xc77acf70e60202180ddd8b4c91ad64e42e0d7bd716f0dfbf6fa91ba2b24ac28d1bd0ee1ad1eefaf281e537d10d7c801ce0e522b0920e68c05ec010b75fa7281e537d11ad1eefaf1ba2b24ac1ad64e42e1ad438fb60e52381030e424319b010c0a777281e537d128d1bd0ee0dfbf6fa90ddd8b4c91ad4886d30e4ef39a10e646447501263b4f61ad1eefaf28d1bd0ee0d7bd716f0e60202181ac14b1850e523aae90e466de30010ac25031ba2b24ac0dfbf6fa90d7bd716f00c77acf71ad4373d40e4ec41180e6464c53010c127601ad64e42e0ddd8b4c90e602021800c77acf7281e3e90a28c929afc28da6579928dc1564042dce7c2950406a965434424814434c0fcf8281e37b0628c92856a50628aa4028dad655a42dd81644505e52af15084c8f3e6a8e255f8282f4ef37505e72c8b1ba1919d128dc0d93542dce4f095d789fc215084c8a886a863a1141b8e5c78c357d9eea7361335595357e39de336067169e43481d96e36078e4d142e586580282f54ab5281e381a43613014465db0344b642e57202c5040834296af0703955d91c5520358a6fd9742e58a4ec3613356a73614631c65d8e1df2e5d96a2be8507b71b6e6af070fd51ad42e7c7282f4f75228c9247a1357db8fdc36132253c1b9fc8e1643442481342e14093a357da0242358a705d436065c2b636146469f503c2a151503c28b4f50800467342dcfab0b42dd015a442dd9b03d43438d4c25083986ff5d99bac6c5d9ad54f85d9aee0376af4b68be42e58c0c5357d9ee8e50806dca1434beddad5d9ada86f50629eda05dbd02b655d96a77b442dd01b7a42e58c0ce43438ea1b5084dd1fc434cb60b25d96876e8782d80f396af104f91 else 0xe4fc07e00e2eed141b73aac881ba3690b200d0a34a11b9ad574e1b80832bf28d6058d328cb10bb0283124b78) (by decide +kernel)
abbrev c10_42 : Covered 10 b10 b11 889 42 6 := coverRange (fun j => if j=0 then 0x10c7534a00a2544b300bee7029010c65dbd00d02110f001d2971b28db8b9350df713eb61b6bdcf261ad6eceae0d7c83d010e2f5ae0f0104ac28500cc820ef1ad6eceae1b6bdcf2628db8b935010c65dbd002210c970e5087b7c00fc2ac6a00cc89e281ad6eceae0df713eb6001d2971b00bee70290d5fc7e2000f23a6ef0104b46b000882e4341b6bdcf260df713eb600d02110f00a2544b30d62b7a670e502b321012b3d98600e75d13128db8b935001d2971b00d02110f010c7534a0d795aebd0e2e66ba500f7d5bf30065f53c5010c65dbd00bee702900a2544b3010c7534a002192d531b8dbefc30e6410256358b25e54358ba544436078ea6d28daf627935edeabfa28caf85541b8d2d8f81b9d09c3b35cbbf7a335e4dfb364344263f15dbbe34465d2ec7c5a281e377804320bf9451b94b6ccf4fee098a335f1b0e5a7797dc74a6a5fab66d6ad1d068e00ef4d9251abf205a70e22c02ca35e57c0cc357d9b0a335e4270be361445b8935cec8226281e395ba1abf04ffc360ee7baf1b5b1b5a5358bc215e42dcfb64b5d9a374425d6a99516357d9e41042e5712055078010ef1b0cf1da336147d5876ae7308a3781f619806af538e920e41e0862357db874d3606f630136147d5f2358626a7835c1f7c42508379be935ecb234f357d9e7c6357d846064342f02195d70f883a507f6c6066af40227d6aab5c97c77e7d7637281e37b3642dce5f153605b87325db8632e6503b914826af0f49f26ad30a4c77806fa00b357da024a42dce6037507f5251c360ee7b2943041189b6ad2801165dbbe36f177be681ff42dd01b82503c2d8a04342f033b4347d4c2135cbbf71d6af54d2ae5d9a376ed78245d0b1 else if j=1 then 0xa57c1f100dec6e291b3be9c141b76c98460d6233c621b26911af0e2f45a6f012e9cfbc1acdaa66c281f8c074 else if j=2 then 0xa60118f00e26c9080e405f27c1b33b4cc300ee0577e0e2f4d7831b33b49750e631fa341ad6ef4e6281f8b981 else if j=3 then 0xdd5ac54b010792e720dffbaddf0e21eda670e5bf494800c01b2d60e227014001049cf5b012aec34d0d70de261 else if j=4 then 0x72e6a932d76f5a0f1772e68f52276f586e65001b3241975911eb12743d1ad696c24ba59e282e72ed075911e8cb69aebf59d282fd065e75911eb421ad60974c282f832375fef518425ebba9a9d5fef515cb1ac392e3d76f5a0f1e53ca670e90d7808ed35fef51812282314aab1ac761cf86c24a04e547a2f4f22282c295976c24ba5971ad1c40491ad00978747a30ed2d1ad1bdb931ad03856b282b1047377e3a79be5dbc617375d9a32407780a9ed076ad268a37503b04c3e else 0x42b3c46ea433d0377435c4061e035cce504c35ec5633a010a49333780ac499642b82887942b972e6042ba903990e2146a9535c39a8d735ec11bb442e19f188010abd057359daaf68780b60e250e237866635cbb1aaf00ed8379800e749fbb782d8ee0935a6b6a9b42fde3e4f35cea77e500ee5b5b342d70814042d75c75042d87baf50e6622bb9782cf29f83582c0fef0e4261107360ed8d5e012e3078e01096321d3610ede4535f04ff233613017b4010c723cf359e887b235c312ae200ed0e79135aca3fef0e222e4ce00eb9725635858ed5d358241831010a76f9835e8f6ae6010c0a9ba0e6482f03782d903170e20f639d0e64447600e41db275) (by decide +kernel)
abbrev c10_48 : Covered 10 b10 b11 889 48 4 := coverRange (fun j => if j=0 then 0x76f58833876f9e70c372e0fc0d672e4b514500220daee53c2ff36676f9e85a15fe6cb9c91ac3fad707587fb7575fe6cba011ac87633b743223a371ad27357d28231322353bf6fdb7758898d015fe62e4571ad5b18fa758898cc96c2901c211ad4ab4ad7435b2fe6282fd17a21ad6a34f047a11ab45479d61ad61ad1e22bf6c29007431ace2def82828934326c24a19b8282c2842b1ad1c2ef11ad1bdb9877e4ec1b15d78c56a35d78c56b8505e78588505e78573503c49431 else if j=1 then 0x76f58833972e50965e660e76e3a6610cc5300d756f0c54ef6fae424ef6fae2e4ef489db80d7b029c15b1b4778c6c24a19bf282e8f93a4ef6fb0041ad61c1f1282f4e2ed4403490b476f58833f4536e4c040d694d9f8440168040440348ede0d6e7cb4f440348ef21ac8adf861ac349f473a44759303a422023a1ad1f6f5847a16f05e1ace2e2761ad028b686c24a19b91ad1d8db21ad03c42b282b23cfc6aab5d616505dcf95e505dcf7ca5d781c8fa5d781ca8e507f4f016 else if j=2 then 0x718f350eb719109ff9718f2fe117190edd30001c1e9e76746fb38059ed3ca0e6c24a04ee1ad3b2d4272e641fa65b21f15011ad595feb4ef95f1221ad57f6b6282f4f0d844065ceac453bd978b47a2a79a60d6e312db76f586e6e3913648161ac3c7d5a466dba2801ad272bd80d6c455953b7c6cdb03b7aaee911ad1f6fa73b7c890791ad1d78e41ad0097983b7ab416b1ace2f7521ad0416f71ad0384e077e44fb55505ddb864505ddb6c25d78287f25d7828994503bacdd5 else 0x66146259866146249566146246776f586e6d0d747d0ba5b21ccdbd5b1d82a495b21ccf151ad4aa41f674441c776c24a04ec0d7bb26035b1d82b8e282fe618e282f4e2fa45358cf4e76f586e6c466b00b771ac392e14453a6e3cd45358ce092822fef7f453a6e2751ad2601380d6c704166c24a04ed3a480b86728287ff343a480b8951ace1a9f91ad028b663a480b9981ad1bdbaa1ad01e4fe1acfe8db26aab7100d505c9890a505c9877b5d76e58ab5d76e5a3a507f62a0d) (by decide +kernel)
abbrev c10_52 : Covered 10 b10 b11 889 52 2 := coverRange (fun j => if j=0 then 0xa57c0ad00dec6ce50e19fa7250ddd8e95a0e517d7181b5e4ca691b6c604691ad595cb71b7d76dc8281f8c0be002178dde00f37a50e0e01c68770e44ed8a5281f8c0be1b7d76dc81b6c604690ddd8e95a00218873000f38b4a20e24077b10e40a3782281f8c0be1ad595cb71b5e4ca690e19fa7250d624f2230e4f12de500c8ec72a01250757e1b7d76dc81ad595cb70e517d71800dec6ce50d614881b0e523ab3d009a5337501085e4731b6c604691b5e4ca690e517d71800a57c0ad0d7c26c160e2c94fda00a2636dd00e0ae1560ddd8e95a0e19fa72500dec6ce500a57c0ad0d790bd8c28c9247ec28d7bfe4e361346e59357e36c80358a6b4172896869a535ecb20c21b8e61c8c1b8beb7044fef4285528d7c01655015b667c4320b6d965d7478dc25d300026228da3a6c143215eeba35ca8761528d7bfe465d332c47d5d33a44db5d74790894fd884b990e2f9fd8b2820137a628919594636067693235f18ebdd28b5b831635e55aa4135cffd4171abed2abc1ac14cce62891951f25076b5dc942e571f22507af5e0a5db83600c5d6bce70736132c3a142e6246f628919593e36100d9c95d8ce8fc75d8d5a10b504fb49165db8369c5281e3e917357ed391f28c929b3e361007c1c503b930a6503c3f03435ce092c9434cabef236078f832503af18df36065c27836100dcd55d9a3e40042dc5fd186af4b31736ace3d960357da024f28200e44836065c2e535ca864ce5d9a3917e35edcf3865080046744329e4b1d357da03dc357ed38b250808d0e535ca86eb6434374f7a5dbbe579e6ad3234e16ab0f456942dd01b8742dd98e1143438eaa74307b9dd143262ed8578070ce0077e87eef177c20c4e5 else 0x10bf2fc0009d720ef00c772cc51b809db2500e5fbf6e0126c69441ba34fe210df71423e1b6c7973c1ad650aab0d7be78910e2ff6ec600eb898e0010bff6771ad650aab1b6c7973c1ba34fe211b809db25001d483e601121023100eb7750d010c0500b1ad650aab0df71423e0126c694400c772cc500032633200cdb301a00eb945cc010b69a361b6c7973c0df71423e00e5fbf6e009d720ef0020dbc1e0e4f0e87300eb47116011c765c41ba34fe210126c694400e5fbf6e010bf2fc00d613f9bc00f3725bb004d689a8010a25bf91b809db2500c772cc5009d720ef010bf2fc00d790c10728c9543de28dc1089a358bc11b8358a6ccc5360656051358a84eab4ff9a29071abed293028c9543e41b7f5779c0e6a3b59635e57c34c357d9b2305084cba3f35cd55ae728caf6e9828c9551695cd81dfac28d998f4e432a699dc77c6617f06a5e72c5177e92a3090e2f930aa281f70e9728b80a3f735e4df974357ed344e35e55f70650545b09c35e4c1ad6281e3e918281f70e9d0e46754db1ba281407358b25d5b42dcf781035edb2c9c506164a8a281e37b85281f6f96828b7f03615da633397434b610a06ae868c4e7802cea91780677c740108ecfd0357ed7b1c360657d733613e136c35875f6c635c3305171b73c06bc1b1b3a847360792558503af5adc360672b0f5082de92a42e4d3cab6aefbc4c76ad1d1b756af4005f3357d9e815357e3a0f6508088b73506281e674321dde076af53a6f26aac952186ad308bb642dd01b88357e3b6e45080a2c315062a1aed508398e316ad31c92c782d80c546aac0a87d357da0250503babfea360671e435062a1ae6508398e386af4b0eab6af108ad6780ab987f) (by decide +kernel)
abbrev c10_54 : Covered 10 b10 b11 889 54 2 := coverRange (fun j => if j=0 then 0xe57d21000e26c8f50e628e3f728ce1d6c900e9bf93c0e6b1a3d028daef4d20e449a5f028d75e3a828313ec750d7c8136c0e518c2ca0e5fca3f10e4450fe528313ec7528d75e3a828daef4d228ce1d6c9002229fad00f35643e0109502f7012e3e51728313ec750e449a5f00e6b1a3d00e628e3f71abedd18500f36f114010968fcd01072e98628d75e3a80e449a5f000e9bf93c00e26c8f51ac14352700f181045012b9d86f01068dbda28daef4d20e6b1a3d000e9bf93c00e57d2101acfe992e0115a40a800fc1c6ac00ff2ae1228ce1d6c90e628e3f700e26c8f500e57d2101abedcfe11b8c267441ba183abb28d72a22d360f99b8042dcdc25d5dbc806b95db3f46e028200c6eb1b8d7dcc25db8c31cf28d6937c7358b25c8350406ff875d9aee1b26ac9fb9e0282b091125dbd093781b94c665928cf4078035829a39c503c29dde780b5aab26ad2879b91abed1569281e396bf360f8019e358bc365142dce27bc357dafddb42dd970ea42e1407510d6276178281e397343613479053586dfe74357db4fe0357d95d2442dc5e85e5037fc371358629f7235862b5ee5daf18bf550777aef642d93bf905d8ce4e646ae72f3d66aecc72eb0d74c5f5f282f50c7b3606761ee35833680d42dce27a8358a6743b503ba60ca42d89aa4d357ed6f2b357ed85a75dbbea9fe43473428642e08efd75d99b6c6d6af400aed6af070952281e395c1281e3976c434374836434c0011d42e60ebcd503c28e355d9aedbf85d96a7a4f357da0251357da03fd3606420c93613137e05db83c82f7828a3ea86af4b5ff36aec2a01a42dd01b8942dd01d2d5080884595084cdf10360f7fac36af539a756af4b24b96aec26bd2 else 0xc01d9cd00bee85440e61f6c520e63285d200a1b529d0e61f6f750d622b1b30d61b042d0e6327e8a1ad1f127c0d7c816f200f35b78e01050632b012da32a01ad1f127c0e6327e8a0d622b1b30e63285d20d7bf493100f238a32012b99d4e0106820511ad1f127c0d61b042d0e61f6f750e61f6c520d5f7b15a0e521ee310e423d06e0107204960e6327e8a0d61b042d00a1b529d00bee85440d6283a840e50dc5d301051b13f0e43b02ac0d622b1b30e61f6f7500a1b529d00c01d9cd0019bd43f011451e8600f86e1d900fae9d420e63285d20e61f6c5200bee854400c01d9cd0d5f79ae31b8e008be0e646c66f1b9e32b0442e60e4e5503b0b2c94342e33586aec2ae330d627d0b51b8d78adc1b9d39f5a0e65dfc26503b930ab42e4ca7b143436cd027824612b31abed0b9f5dbbb71561b90626881b915ca81503b92c68503b0a7946a85826026a84f8c580d5f693dc281e3904828d6827f642dd83f64358b21d60358a83a97357e46e4342e1409e40d6285c8228201378228d610fc3358bc42ec42dc45c7a357eea8a5358afe81d5037fc60442e147b6842e147b675073b6fa3507269d1c6ae8883d86ae7e653e5d8ce21f35d8d5cf790019a3539281e397724342b96c942e60f83442e4d0e5835863beca3586b34c042d89ac9c1abedb41b281e3e3d73606debc1360e32a5c503b92f2d5d99b3d4d42e4e1aef6af07086a1ac14259d28200e46128c9f52d9360ec4483503b0b14b42e56b4995d9a2ead36af1091b142dd9245542dd98e245dbbe56e94347b0bde5db7727a06aefb590b6af4b308d7824f4bb542dcfffc342dd0163a5dbc6d4cb5db8bf6ae434723aa46af0f7a776af55257b78245f685) (by decide +kernel)
abbrev c10_56 : Covered 10 b10 b11 889 56 13 := coverRange (fun j => if j=0 then 0x5ef04d0634811e93f946ddf53934811d7e274677962c047ab3135c47ab60f563a4c19dc9481209cdc47ab51c3f6ad32792a6ad3226845dbd206a96ad3279a95dbd1b3845dbd2062a6af53f7175d9ada1966af5203b95d9abadb96af53f7965d9ada117 else if j=1 then 0x3b80cfa9b3b810e6342f6483e723b8cb72db3b7fc067a2f55dcfbe2f65585e82f562bfca2f6543f7a2f61337d3357e04ab1357e2f3551ad6522bd1ad60440e357d7928528313d689358ba8ac0358bc326a28312970d282c42f84 else if j=2 then 0x5ece919de52a2f25cf3b7ff525c47ac379d73c07e08322f543cef2357ed1d913b7f40c93357e360323b80780596ad27184c6ad271f0d6ad27179a5dbc6a49a5dbc6ac0d5dbc6a54c6af113a2a6af10e6785d96ad9bd50408e1ed503c43a78503c48e2a else if j=3 then 0x53d53066c53d6d810b2f67431643b809b9463b7efbaa32f558f8533b7f2f6cb3b80fa3fe3b8104aac2f557aaef503af3404503bfaf3b1ad69ef42282f49c81281eb8980282ff008842dcface9357ed7732281e18d8d282b0fa23 else if j=4 then 0x52e7ebbd35ece8383452a2f75bd4677f31273a4c1343446df1810b46de61c013a4cd01683a4c4d86246788ffdf6ad2718876ad1efbd56ad2718e25dbc6a5e25dbbe88d55dbc6a5876af4bdb0c6af4b72e06af4b33e65d9a4dde65d9a51ce05d9a5850c else if j=5 then 0x52e699cef5ece920e85eef6006452a2f67df53d719d3a3c07e162e3606f1f5b2f543d5fd3b81198173606ecc026ad28e2a56ad28cdd06ad283b8b5dbc7c88b5dbc85ad05dbc86fa56af0f8bdd5d9673eca5d9673e425040546725040546fa503c2dfdd else if j=6 then 0x4677e3e2752a2ef8cc4677dffa247ac3574046df11fe247ab7b03e42dd964b8467882f903b81198253b811acfa6ad28b7d76ad28b8d16ad2864f95dbc7f1f95dbc845d15dbc844d76af10e5d56af10e6bd5d96a86c7504088ef7503c43abd503c439d5 else if j=7 then 0x53d692ce147ab98b253b81380703b8de650f47ac305902f54dd1753b8de612b3b810491847ac330692f556088542dd8d8f8503c3c19e357e49e77358a6aaea42dcf0cbe357cddb0642dcfada9282023185358a6b171281e72a9f else if j=8 then 0x52e74693b52a2e89b44678810604677f235c52a2efc4c3ad62719046de7fb543a4d6b2824677f2dc64678889e76ad32a5fc6ad32a65a6ad3253025dbd1e0025dbd2335a5dbd232fc6af559e6e6af559ecc6af554b745d9aef5745d9af48cc5d9af486e else if j=9 then 0x5ef0c0b905ecd3f7a95eef5f29853d69f35c60019b0843c09b632836078e3c43a4b934fc3b807d3e53606ed30c6ad32a6de6ad32920a6ad31ffb25dbd18cb25dbd21f0a5dbd233de6af0f8b616af110fed6af0f8b4d503c2df4d503c463ed503c2df61 else if j=10 then 0x3b8ccecaf47b42477047b3d27092f6300db047ab9427247ab46d702f674683e3b7fae19b3b8cd19db3b8990d98357d9cbcb42e58049b42e533115282cdbf4f42dcf4c6642dcc80c5283121a2f358a4d292358ba03ad357da0362 else if j=11 then 0x53d53060953d6f28102f6743158234035dd43b7ef67652f54d934e2f54c2f933b80fa2c63b811eabe2f667cb8f42dc6213d503be080c357ef0974282f4b162357cb4725357ce81bd42dd000ee357ebd6ba282f3025f357dba32e else 0x53d5ebe5f53d6f281a3b809bc6c234035deb3b7f140213b7f2f6fc2f65df21a3b810499f3b811eac93b8d54440503af45b1503be080b283154056282f4b169357caf470281fa067d42dcfad8a357eb30ad282f3a992358a867f4) (by decide +kernel)
abbrev c10_69 : Covered 10 b10 b11 889 69 12 := coverRange (fun j => if j=0 then 0x52e7be9ab52e7be63253d70c2ac47ab8538d541b5d89d53d6ebd0047ab662f553d6ec3f247ab669e747ab67eae5d78b6f0f5d78b612b5d78b6e8d505e69d5d505e68ffb505e69ddf5d96ae0525d96ae0535d9693f965040747c650408e88350408e882 else if j=1 then 0x47b41ed2b47ab93eda53db601d63b7fff85b47ab9425353db5fe5d3b7fffbd453d71b0ec3b80002423b7fcd71942e57f6b442dcf48b85040688d242dcfa97d42dcf4c3150406855942dcfacf6503c23885357ed237342dcfc8e5 else if j=3 then 0x744e1498f688de486852a7b8db2688de43b252a7b926853db60d0f77bdbf95377be5b62842dce5ced77bdbeeed42dd8242842dce6753 else if j=4 then 0x72eefd0ea5c62c855c5173f85925c62c82625173f888c47ab62aea6a6b4a5e25d4d6ade74329e99a45d4d6c3444329e844736132d9e2 else if j=5 then 0x71943bc0d6750dae7f5b2a1d6ac454c7dd0c467799d7f3b7fbac8d7796c93f15d78c31de5d78c3155505e76025505e760ae357db9d71 else if j=6 then 0x72f7832f5675966ae35b32a92584543f1ff84680259e347b3e8cf56a5f128f15d34633225d55ddb484321438e835e57bf923606f5cf1 else if j=7 then 0x719cd528767552395a4f0bee688441974fd8467be285a3b8854307779746b4d5d776dc24505d206c75d776d7f7505d20af4357e374cd else if j=8 then 0x7194d7e874f02bbfa84f02bdb704413ec2d84413edea03b8056f076a6371d7c42facd3e65d2a8574235e92634a501170b36360b5517c else if j=9 then 0x71988bc59440cadfed440ca38c24eff1cf724eff2769d3b840acd97797463d65018d4df95018badbc42fe87d4442fe6dc11357e36d56 else if j=10 then 0x5b2add3644f0381eb359f2f4b8339268551344154e633454d3d9c45d547d6de5017fb6d95d324bc2935e36489942fde2719431fe347e else 0x59f95eff759f95f00659f959ca139201def9392018bae392018b9f5d568d02a501a10d665d568d2004321f2fa042ff277e64321f2dca0af2e28e70e52279ef0e0dcc01d0e6b615e8392018b9f392018bae1b47d97ab1b27cd59a0af2d741828c9443070e64830691ba3b4bb9392018b9f39201def90108c97ad286b51f680af30f3971b8bf7ac900c4983120e667cd29392018bae39201def90df8683e61b1af145a0ad3f122423f75fe970deba41e00e6a2e3fb59f959ca159f95f00659f95eff70dd53c4130d790eb7016b8b40134321f2dca088735fd1074f3595f20c138e9242ff277e65d568d2000021aa5c017eefd5544321f2dca08851ed6f08857230c088575f1f4321f2fa0501a10d6600222eb473000e559742ff277e64321f2fa0074866c190748714250614bceca5d568d02a0002f179616bb1b15c5d568d200501a10d6604e9ad7a204e9a317e110bf55e75d568d02a281e5383623289c556505988e53434ca5b6137f0b6fc84417709c76aa7c45a477a06494f1abedd14b2328c21c443084981e28dc020494546d25ac4546c6a34430403aa46a6830370281e37b472f5459e8c35c1f502e28dc0702051693e46951694a00a5c5c5fe674fedfd4f2357d9e7d63b7ffece43c09d8ed742ff279d072ececf6272f578bb072f578bc3501a10f505d99a04e66001090f43c09d8b46505dd2c1676ee71fdb75989b1477442acebd5d781fd46357da03bb3b80003d73c08a3a404321582f7759d738e6759d7368642ffc3e216a859cd7242dce7c8e47ab85e1f50808d80750809fb7769bb0b16f744bd97466aacac92477bdd1a4342dd01cf353d740dd143438f1f16aac0b849434ca2ac839201e15b6a8632e3e77be65683) (by decide +kernel)
abbrev c10_81 : Covered 10 b10 b11 889 81 28 := coverRange (fun j => if j=0 then 0x4dd2606dc4f06225114f062259d440e78a45440e789b937e37f9bc5d2a2dcef4ff1ddab25d2b4ac8435e936f4c35c707d5235e8b5623 else if j=3 then 0x53d69d0cc53d73a30047ab9b5f63b7ffeb92281f83d1a28c9d0dc8281ed93ce28cb08f76281e523d03b7fe77fd6ad1dfaaa6ad2625346ad261e005dbc5ab005dbc5b2345dbbd87aa6aec31edc6aec31e6a6aeccdbc842dd9d9c842dd01c6a42dd01cdc else if j=4 then 0x3606cb5183607641e647abcd44242dcc69ab360763e6d47abcd7bb42dcc6d24357d7a835357d84ef53b7fcd7096ad1bff686ad1bff7b5dbbb89026ad1bfc025dbbb8c7b5dbbb8c685d96949e05d9694b82504055e295d96755f95040753b2504075210 else if j=6 then 0x3b7ffdff047ab649b247ab9b4da3b8e07ca647ab64d2b47ab9b8533b8e0792d3b7faccc42f561608b3b813a15a357d9ba5b42dcc53be42dcfbece358ba843642dcc573742dcfc247358ba80bd357d7a6a4357ed784c282013701 else if j=8 then 0x72ee9f5c072ee8403269c05e50a69c079a98357d9cc7d72ee9d8e669c05f8c669c079b2c357d82ec769c05e59e69c0784a8357d9a5d347ab02f6d28203f86b28200c4df72ee9d56d5ecd629a85ecd48a9e357d832405ecd6402c5ecd49dc6357d9a94c47ab032e628203fbe428200c8585ecd63f985ecd48a0a357d7a6d647aae9a32282026f4a28200d00c47ab04fc02820426522820136c0357e3c8d86ad32adb26ad310d106ad3298f25dbd225f25dbd09a105dbd23ab2 else if j=9 then 0x5ecdfeeb652a2fb4a55ece9c46f47ac3aac352a2fb81e5ece9c7e847ac3ae3c3b7fcd75328201236c47ac384b96ad32ad535dbd237586ad32add15dbd23ad16ad32aa585dbd23a536aec17da96af0f9940503c2e9c76af0f95c7503c2ed4042dce7ba9 else if j=12 then 0x47b41ed2a47ab93ee453db80aa13b7fff82a47ab9425d53db807283b7fffba353d73b9dd2f56301033b7fcd75842e57f70942dcf48cf42dcfbeae35875af3b42dcf4c4842dcfc22735875abc2503c44174357ed237442dcfc8bc else if j=18 then 0x47afd8e8e47ab93ec647ab94caa47b42939747ab9423f47ab9502347b42971047ac31ae147ab9fd6a47aba124042e13988e42dcf48c642dcf56aa42e589d9742dcf4c3f42dcf5a2342e58a11042dd924e142dd0076a42dd01c40 else if j=21 then 0x675092601675098ebc467757a43675098b43467757dbc4677515016a85070b16a85086144342f299b6a850829b4342f2d144342f17b1 else if j=22 then 0x67511b1ca71947ccae3b7ffb9b571947c9353b7ffbd2e4677da0ca5d55dec575d55de5d94321440005d55de2604321443794321449f7 else if j=23 then 0x72ef203466751b9fe447ab8451272ef1eb12467878ee447ab85d4677c640b7d77c63a6e34347a87436a89be04342e5614e342e56797d else if j=24 then 0x71a1a23bd4f06cf824440f88fcd4f06cfb9d440f88c543b8d2143d77a411d27501468d0c4302c1c6d5014690854302c18f4358b026a7 else if j=25 then 0x71993d56c4dd085b94391d6b96a59f62a6d237e921cf43b84bc5ec77a3e7be95d337a85935cad4d384fee47cd035e4934c9358ad8569 else if j=26 then 0x719d5c97c5b322832c675059fc0467718ec04543710cc3b88db9fc6a6c003fc42fe923e15d554169d4320a743d5018c54593613e37fc else 0x53d73fd776001a13542f561be7b47ac364816001a16cd2f561c1f447ac367fa2f54afffb3b811988c2f5566501503c45d4f5d9a54fec42dd8206142e5862145d9a5536542dd823da42e585e9b281dd131c42dcfb41a281e6d74e) (by decide +kernel)
abbrev c10_109 : Covered 10 b10 b11 889 109 21 := coverRange (fun j => if j=0 then 0x5ece9c8085ef02dce85ece9c48e52a2e288c5ef02e0615ece9c80752a2e2c0528c93881828c9d9fbf2820285b56aacb48c86ad3298a95dbd222306ad3295305dbd225a95080a62c86af077c4e6af4bdaaf5d9a581366af4bd7365d9a584af503bad04e else if j=1 then 0x47ab9dc4d53d6a158247ac22bd847ac3648453d6a18fb47ac22f5147ac367fd2f53c06343b81198953b8083c72503c483865d9a5192b357eb8d8f42dcf6b2e5d9a51ca4357eb910842dcf6ea7281ec0d4242dcfb3fa281e72cd9 else if j=2 then 0x53d73fd826001a67483b810012547ac22b616001a6ac13b810049e47ac22eda2f54afe5d2f53c06363b8069a1242dcfe4d55d9a56c8442dd96e0742e5823fd5d9a56ffd42dd9718042e582084357ed237d42dcfb40242dd01c47 else if j=3 then 0x52a3959d152a3909a252a39334e53d724ed752a390d1b52a3936c753d7252504343836da47ab85e3447ab8730a6aacaa21b6ad31f2496ad32071f5dbd1941f5dbd17f4950809bc1b5d96ab3285d96ab32c50408b7e35d96aafb350408bb5c50408bb58 else if j=4 then 0x5ece003c65ef0c4d6e52a2f764447ac3b8715ef0c50e752a2f79bd47ac3bbea2f543d65b36078eb1e3b811ad736aabdf1746ad27342b5dbc6bdb26ad2730b25dbc6c12b507fd0b746af1140ca6af559f245d9af45ab6af559bab5d9af4924503c494ca else if j=7 then 0x68899eb3469c192e5b5ece7cfe269c192ae25ece7d35b52a3735346a8626d7e779801c15357ef221c77980189c357ef259543441147e else if j=8 then 0x72eefd1da69c173b0b5ece5dc9269c1737925ece5e00b47ab62bda6a85a493650197b8f442ffcaf8d50197bc6d42ffcac1443438f036 else if j=9 then 0x6619b1d1c67517b94967519a66846785956846783a8493a4d5b11c7796c402c5d78b8ab45d78b8ac5505e6b995505e6b984357db49ac else if j=10 then 0x67505fb0f69c02650e69c03b26e5ecd2576e5ecd10a0e46771ea0f7796af9b05d78c42d45d78ab6f2505e5e5c2505e771a4357da0330 else if j=11 then 0x675061cd75b2983fda5b2983fd8454be4638454be463a467720bd7779b856504ff377ddf35e9030b75d2a9661f35c630f3f358275fd0 else if j=12 then 0x59efe9f0959efe9f1d661697d933a4a4119339237a8ad39237a8995d55ef8445d330a1b95d55ef87243215561235e422e294321555e4 else if j=13 then 0x5b293e89c59f136c2f4f019016944130e6c13924c75bf454b9eefc5d2acca6c5d2acc37a4ff31855a35c5d16ba35e81ad1c35e81a62a else if j=14 then 0x5ece9c83652a2e2904467892d424677f76d652a2e2c7d4678930bb4677f7a4f3a4cdaa463a4c59b844677f96836ad32af036ad28e8b36ad32982d5dbd2252d5dbc875b35dbd23c036af55a0836af4bda336af5589ad5d9af33ad5d9a584335d9af4a83 else if j=15 then 0x5ecdfeef95ece991f052a25d4544678939655ece9956952a25d7cd467893cde3a4d5cdba46788f2863b8083c896ad32af375dbd2364d6ad32acc65dbd239c66ad32a94d5dbd23c376af1142516af559fac5d9af46336af559c335d9af49ac503c49651 else if j=17 then 0x53db6931b53d72386253d72620e47b3efecd53d723bdb53d72658747b3f024653d740d2c47ab6687747ab67d4d504071a9450408b45f50408d02742e584a1450408b0e650408ccae42e584d8d503c494b342dcfb41042dcfc8e6 else if j=19 then 0xbeef1b90e486b4e50e6b1a0510df7d0c680e486b85e0e6b1a3ca0df7d0fe128309e70128c9f40aa281f8c198 else 0x675135430675134c194677f37a06751348a04677f3b194677f43306a863f8ae6a85a20b643438c43d6a85a1d3d43438c7b6434429fae) (by decide +kernel)
abbrev c10_130 : Covered 10 b10 b11 889 130 13 := coverRange (fun j => if j=0 then 0x71942f3085173f70a75c62c70f05173f74205c62c6d773b7fae3886a5f15b285dbc873546ad28e9cd5dbc876cd6ad28e6543606f8f28 else if j=1 then 0x661c9693d440c7f52a440c6a7ca4efee3e7a4efef8bda3a503fd3d6a5f13e4e5018c318e5018de3a342fe771bb42fe901163606f724e else if j=2 then 0x5b2a766db4f07f1040441131ed94f07f13b9441131b60454cd6d3b6a5ee029c6aac7c29950806d9206aac7bf2050806dc993606c369c else if j=3 then 0x662011b75662471e4a59f9542f43920146ca3a581b24a3a53baf755d344c31942bb52c404ff7326bc35c2b251435a11fbc835e564f89 else if j=4 then 0x4efdab85c4efdabbd559f50fb29391bcdc45440a95d5c440a960d55d344c8d742bb52e8b4ff732f4735c2b2d9f35a11fe1335e5655470af306f431b8e66d4628919d0471ba327df12862cb0a3440a960d5440a95d5c28454a1bf0af2ba9d30114890bd28869a16c1ba3c5e131b495fe7d440a960d5391bcdc452842542850af2bb7b70114894362886993881ba3c502f1b495f78b440a95d5c391bcdc45284253f0c0ad3f0b6328c9c48252841b93df1ba2827ca286365f6d59f50fb294efdabbd54efdab85c0d791bbce0e4eb286f35e56554735a11fe13123d5f1090616a84dd0616a88564ff732f47002192e2c23f7585b935e56554735c2b2d9f08851865a0880d7aab0880d888f42bb52e8b002217b2a17eec89c235a11fe1335c2b2d9f123b57e7207485b90407485ab205d344c8d700030a3ff2fffb38c94ff732f4742bb52e8b5d344c8d706155a7410614c456d0614c4c5f0d5f786e116fd1f524359fe8aef28dc15c51359fe8afb440a96368440a95fef5d277aee50d5f7b10516fd21fbf35a11f0f3434cb6dbb35a11f0e2440a95d5d37e81d4425d2779a8c0d5f7b7f716fd226b135a11e30f434cb5fd735a11e2fe440a960d637e81d0c96a6be6a22357db73473b7ffe6233606f6f5035a12006f72e88cc5172e89fe9b72e89f7a942bb530e75d99b914f600108a334342f0e9942fe788eb5018dfad3743e6c50a743e6b732743e6c51642dd015e547aba14113606f6bbd6a84eaa426a5f1374b759923f7d69b6c4c8f6a5e8fed242dd01cd753d740f113606f6f366a84eb8266a5f13ac475992319969b6c3eab6a5e9024b42dcfebc153d73dc2343442977e5d5694623434cb66c05164ffead5164ff0c95d5694625 else if j=6 then 0xdec72bc0e2f4a4812830b30f228b5b1f750e2f4a7fa2830b346b28b5b1bfc28daeda3a28a8e358f281e53900 else if j=7 then 0x5c67479ea688dfd74352a7d24bc688dfdabc52a7d2143516fec0ba5d747fb126ab0f95f35084eb36c6ab0f996c5084eaff35062be642 else if j=8 then 0x71944d1285c62cc575516f9869e5c66f3fce5173fc8a53b7fcc1a87796aa6de5d78c05eb5062b26205d7473af0505e734bb357d9b05e else if j=9 then 0x719df8dc172f33768971a10d70e3b8c8c78e47af9d0893b8977e416a6be5bd25d33adf7042fe75e255018dd00d35e4c6be03613c8fd2 else if j=10 then 0x4dd71d37c4dd2fa4da4dd6671ea37f07238d37e42681637f10fcb64ffabf9b34fef280874ffaa66dc35cfd097c35ca6ce4735cfe9c53 else if j=11 then 0x41ab4520f41ab45ff341ab4533436b81aad436b81b79336b81a9af4ffad891a4fef3f8b74fee007df35cbb66df35ca8467735d002bba else 0x5b2a766eb4f07eceb94414db92d4f0447a4d44112d9d9454cd6d4b7796959625d788b1645d7890537505e43407505e3e034357d862e2) (by decide +kernel)
abbrev c10_143 : Covered 10 b10 b11 889 143 10 := coverRange (fun j => if j=0 then 0x5c63019a25c63012b05174312675c6300f375174315e0517431cd25d78c572a5d78c5038505e77b8f5d78c4cbf505e77f08505e785fa5d91c61495d91c5a5742e58673e5d91c56de42e586ab742e5871a95d9a5867a503bad24b47ac3851353d69f77342dd9e26b42dd01e1a else if j=1 then 0x52a37b8ac52a37bc2552a37e6194677dd65152a37bf9e52a37e9924677dd9ca52a37f0844677de0bc46de4d6536ad32ad446ad32a6525dbd22fd96ad32a2d95dbd233525dbd23a446af112bbd6af1124cb503c475526af112152503c478cb503c47fbd else if j=3 then 0x7449b637d5c628674e5c62855f15173b59215173b6a7e53d7026fd7796ac3ca5d78c1ffa5d78c2006505e74ed6505e74eca357d9cd4a else if j=4 then 0x72ef365b475a40c3d360023f27975a40c57960023f0d347ab9bfb46a85054f97797642e14342ee5566a8503e56357e54c614342efbf9 else if j=5 then 0x4dd6e550c4dd21c8dc41b02782436bcfcfc437e35afcc37f0b4bb44ffad861542b66ce4b4fee0034135cbb624135a4295e335d0028b5 else if j=6 then 0x59f51afd959f4168a159f3d9557391a980de391ad9623391bdb0365d33140e45d332b7f042ba3482135a069a8935e44446035e42cd54 else if j=7 then 0x7449b612e6889802f268897d94652a35234652a354cf253d7024ae5d33112fe5d55f6be043215c3c15d55f662143215c98035e429f6e17002cbee28c929a0036132804328dc163c028c93e7d653d7024ae28a6f9f6f68897d94617002f59a28c9270543613241c128dc14eea28c93be2a53d7024ae28a6f60ed6889802f216fd225b028c95c69228da725bc28a6f7a1028a71186c52a354cf252a3523467449b612e17165d6e328c92149f36132566e2895dfc4c28a6f218668897d9466889802f2286b591490d7c23a8736065ae7342e58be9135e429f6e2e3361ec42e335f51843215c98043215c3c10d62de4f22fff4666d361344e7435e429f6e1718f2c881718f02dc5d55f66215d55f6be00d5fe3c022fff4b98830102d4c643215c9805d55f66211497ef40b1497f08e15d33112fe0d791e927360658faf3c1567aa743215c3c15d55f6be0087eb47ea087eb5cc05d33112fe357d9b04b3b7fe23ba434c149cb434c19c7c4329e961053d7012725d4d6ae5569c173b3e357d99b753b7fe0ee4434c10b49434c15dfa4329e7a4853d7027486ab0f818c75a3d30be42e58d54747b42cd03434c1208e434c1725c4329e85d86c247d8486c247c3725d747c1d8357da031b3b7fe75f836065ace543215c726600205b4b60020467543215c72475a3cd41442dcfc98347ab9bed343438e97043442ae555080a5cea53d700fc56aac14a3369c17241642dcfb4ad47ab9a9fd43438bfc44344284a95dbd21f9a53d70249b6aac188b569c1738ec42dd01c5247aba11b043438d62e5084ea0146c28bda4e6c28bb0a2505e750805d78c21b0503c4968253d740cb05080a5d88434c17748505e5ad6e6c28acf6e6c28ae4445d78a7e9e else 0x69c1b219869c115dc569c1b0d3f5ece9b23f5ece002c55ece9c6986ad32ad986ad28e9c56ad32993f5dbd2263f5dbc876c55dbd23a98) (by decide +kernel)
abbrev c10_153 : Covered 10 b10 b11 889 153 1 := coverRange (fun _ => 0x9be05a6f17ecc19c51767b525b158dd60982de5fafa32a29bc6961ccff68501ba91a09c14acf173b0bc1cb6e92bd6db19b145a2e2161c22fd6a921e1fd52b21e6280ef2679ff5462a9311c77218d1a2630b84c3bc314344f32726d1ba57a173344f0121e1e240227a0d8c5c013383b1c16b9ab9e5169ed234a11667c5c9266b2f314222a54c3e24d35b5811877b55280e4499889095b0101f167ca30c829b2f48fa1a667ee9d2359678a81a6a09b08245a1472f287147ac01584460ac1544ccd4a06b7a10cd0ec8785062f3bc82fe2e0cb2ce81a65c3e1b00ae6c91f061b1c1642b2af506726d69c6dc20f52529b13c2aca7b26699bc6e254d6c80b00ad625c6061a18d702e60673271cafe59842f40c45182de65632c108adac4b194d254111b391016a1e6c54770225f81f151f2a8beb1266f7356b2dea36a8b1228c5b010ccf88f991b1167f081d356bc782ffe45b901cca0bf9d22205fcdd21e1e23d61a65c3def0fe5fd9cf2892da3a41d35b943223f60e1a21322cf93b10c62e3c72de68d1012b54eb51701a50c0ea1b1218d3c2bba0263e22c15ec541656487a3266b136d9161c4d52c24ed4c89203c8467ba1b5b4f7081f8eb3e8217ed4eaee16340d5cd11ef38cbb1e25339e018cece35702987c616289381d061f8efe1aa082741b0415048ac8913031fcf621e1707251a61b15b601890b3231b5aa2a4e2bb9d011409385085c152693c0711d0ae0b51a669cd9221dd003c10299f89b10d5f68e3d012b943e209b96c79509be05a6f013383b1c0e449988914acf173b287147ac000ae6c91f00ad625c617ecc19c500c460b3400c42ec480bc1cb6e91b391016a1b1167f081767b525b1757eeed30b760c2642892da3a40b84c3bc3158dd60980b4b564941b1218d3c145a2e21614344f3271b5b4f708289381d061c22fd6a926d1ba57a162611b141b5aa2a4e173344f0121e6280ef21e1e240227a0d8c5c061b1c164061a18d700605379fb16b9ab9e5095b0101f0603b54711e6c547701d356bc780414dcc06169ed234a167ca30c81d35b94321544ccd4a10227df7011667c5c92bba0263e05734dfe006b7a10cd1f8eb3e821f8efe1aa10cd8186f0ec8785062359678a82bb9d01142f3bc82fe1a6a09b082e0cb2ce81a65c3e1b2ffe45b9026d69c6dc20f52529b13c2aca7b23f60e1a2225f81f151cafe59842f40c451822c15ec54108adac4b1f2a8beb117ed4eaee082741b0404a9a8820266f7356b08e0dd02309385085c2dea36a8b09381a5051228c5b010ccf88f991cca0bf9d22205fcdd1656487a31322cf93b0fe5fd9cf16340d5cd15048ac8910c62e3c701eab5f1608e7c542c152693c07076930a222b54eb5170765d90a301a50c0ea11ef38cbb13031fcf604a2a3dc80210bc776161c4d52c11d0ae0b50630dd18024ed4c89203c8467ba020f1537f21e1707251a669cd9202987c6161a61b15b601890b3230cea0291521dd003c113535d6a80299f89b10299dff16) (by decide +kernel)
abbrev c10_154 : Covered 10 b10 b11 889 154 4 := coverRange (fun j => if j=0 then 0x15ce4937515ed9bcbe23e07180223a62249a0986c7e9608b7b02bc1c60b3b710c772b15f15ce48c8315ed9b94523e07148923a6216b60986c77a408b7afbca1c60b49550c772a37b20bccacec20a13560d23b9b0fd1237f1b053200c8108b1f5adb20b27319a4f127319b2d50d790c3a324069b00223c4b1cc41d7100e111d4f6a25f25fe927e525fe920f32459cb9811b7d4f49f14dcf207723e0743e72fa68b00d1d67db4c31a3d88c5a1a3d8856818776c77a2895e2e5f2caa0b0132ecfca2f12fcd9c3ff115f34c4d2931cacb5190b7ecca190b7dee61b5cea95f149dec8092fc33f93f23a62c6911d0b9806b19e55520819e554b16183b2a0f628b59bb472ce43dc902fe9b48e12e478ad3129714e34710e611bb418b0bebaa18b0bddc61b36ce28f2e1683c781383f421f224b747ab296c6da4524cb193e624cb186020c59e5f5228b5a153a13695090812504d3322faacc12805ccc4fd228ef0ce5718c7278280c755566028b5a075613695021612504cfb92faacb34405ccc5db628ef0d54918c72860c0c75564441b56cfe4713660f0ca2ddde47a62286139032910228e924ac9e2f624ac9d5120c7680ebe2895de1a212326c05f1385fdfa12fe5a1d9c29654d2040554a246e18a82a3a00c58913262895dd3be12326c7511385fdc282fe5a0fb829654c4200554a20f518a82b1840c589210a28b3c6cb414910df6c147620bdc2fe5a2db92faad0fc71c60b4a921c60b3cae01a640a7d0d790c3a30bf84429d012ec6e7c09a73972e1b7d4f49f15ce4937515ce48c832895e2e5f00e6d3efc0b944db9b1b5cea95f09e54eb6115ed9bcbe15ed9b94528b59bb471b7ad3cc20bd58fc4e1b36ce28f28b5a153a28b5a075623b9b0fd11b56cfe470b9d6a3a52895de1a22895dd3be237f1b05328b3c6cb40986c7e960986c77a4200c8108b08b7b02bc08b7afbca1f5adb20b1c60b495527319a4f127319b2d524069b00223c4b1cc4149dec80914dcf207725fe927e525fe920f32ce43dc900990f47601567bb56b2e1683c781369509081369502162ecfca2f113660f0ca2fa68b00d12326c05f12326c7512fcd9c3ff14910df6c056312da9056313b8d115f34c4d1a3d88c5a1a3d885682931cacb5038be51de190b7ecca190b7dee6092cfe05e2fc33f93f1383f421f12504d33212504cfb92fe9b48e12ddde47a614d3afda81385fdfa11385fdc282e478ad31147620bdc19e55520819e554b1629714e34705254421305254342f10e611bb4030221b0218b0bebaa18b0bddc6228613903224b747ab2fe5a1d9c2fe5a0fb8094cab1be2fe5a2db905ccc4fd205ccc5db60831be1c728ef0ce5728ef0d5490c59e5f5218c72860c0c75556600c75564442faad0fc729654d20429654c4200c7680ebe0554a246e0554a20f5079a5ef5018a82b1840c58913260c589210a1c60b4a921c60b3cae01a640a7d0f4bf57d00343c98cf0343c91dd0f0ea04ea02e89aca102e89a5af0cc2b3b12 else if j=1 then 0x76f9e87da76f94a61276f92f77676f0be63976f0a379d76f020b4a782d9055a782cf2392782cd74f67824663b978244b51d7823c88ca else if j=2 then 0x4dce5d3b74dce49b2d4dce5d2c537e835b4737e820ed937e835c394feec047d4feea55e14ffb90f0535cf6884d35cb3ccf935cb23a25 else 0x6751375b4675137cc2454cd87705b2a781104677f6bc24677f64b46a862e4186a862eaee4321e2d795d567cfd94344191ee434418b18) (by decide +kernel)
abbrev c10_158 : Covered 10 b10 b11 889 158 4 := coverRange (fun j => if j=0 then 0x7449ef733744e354d553d73b6ac7449ef32c53db8185553d73bab35d55db2f05d4d502c643214203f5d55dc29f4329cd926432141090 else if j=1 then 0xdeaebe1f00155602f0e02231c628b5b26e7001ca90760de88001f28b9f819e283154c2a28313adbf28a70edba else 0x14a84829a0bc1c551b23688abd4201ba31072e10ed9f52b6d21a4d1ccfe6e4c267ab373214a83fea40bc1ca18123687f740201b9f2852b6d2c7ef2e10e9eec1ccffc990267aafc292a931bf7d2aa61d3ad0b6707ab42970f492715bb2855d15bb24a5427a0e252c27a0ce5b00e405a609095ae988123b59f4311d68abeac222a6239027a45f0292628a11a6245a0e90a0e406922d095aff3c523b5a2f3a1d68a110a222a5f2f22628abf4827a4632242459fa29c286f87e781e9d49c612f724005f05674703f2e0cc26f42e0cbda8e0d2d9f8a80d2d94e7f00c0c71b414b2145da2970f448f13c0d2aa713c0dae9d2647ca2a52647b58be254d5aed90e2c837a40605465852f724911a2cafb24ec2cafad886108aa1ee9108a97f2b194d118251b36b40d21e6c5f4e12371658d01d709178e1f6899a4f1f6891d4b1a241ebf21a24191a81b5d1f0341d35900e22fb9c9d7711f37276320ada87aa1f6891e771a43c398702d381e1a1b5d289001d358b1032fb9c511111f36aa5f1f6899b7b20ada3ebd1a43d8dd902d37df981b100af7b1fa43d2802c1dd311f16385cbb920ab3d0c01a4370aed1a24192d403e493c101b10005521fa4309162c1dc7c8b16384c3cd20ab3a0221a241ed1e1a435b69b03e49e9b22895fc6a62bcaf49c4068c5c88f2f6dcab76296d500f0125632bdd0f2ca8b190299d57112895f81322bcaeccc0068c578b02f6dd0cb2296d483ec125636dd80f2ca3eb30299d8ea10d5f68e380122f9b7309b0d41e00e405a6090e406922d14a84829a14a83fea4286f87e7800c0c71b40e2c837a400c40e03900c4130180bc1c551b0bc1ca1811b36b40d20bcd5530d0ddb978a60ddb870ba1b5d1f0341b5d289000b6707ab41b100af7b1b1000552201ba3107201b9f2852970f49270a43976d42e10ed9f52895fc6a615bb2855d2895f81322e10e9eec15bb24a541ccffc99027a0e252c27a0ce5b014b2145da060546585095ae9881095aff3c50603158e106030aeb81e6c5f4e109679356e23b59f43123b5a2f3a1d35900e21d358b1032f724005f1fa43d2801fa4309161111483861111410ed05674703f222a5f2f227a45f0292bcaf49c42e0cc26f42bcaeccc027a4632242e0cbda8e05fbea40d0d2d9f8a80d2d94e7f2f724911a13c0d2aa713c0dae9d2fb9c9d772fb9c51112371658d02c1dd311f2c1dc7c8b108aa1ee9108a97f2b1d709178e14be2544d053694394068c5c88f1f6899a4f068c578b00536804181f6891d4b0f79acc231a241ebf21a24191a816385cbb916384c3cd11f37276311f36aa5f153bdc53708e7bfd6c20ada87aa2f6dcab760765761852f6dd0cb220ada3ebd076582aef1a43d8dd902d381e1a02d37df9820ab3a0221a4370aed296d500f003e493c10296d483ec1a435b69b03e49e9b204a29e0160210b9a720210afab4125636dd8125632bdd12245f4cd0f2ca8b1902a1aa8d10299d57110f2ca3eb30299d8ea102a1aee450ccaa32f2) (by decide +kernel)
abbrev c10_162 : Covered 10 b10 b11 889 162 1 := coverRange (fun _ => 0xae92a98523d36c1d52be7febbf1548446cc2a539124a203b7d85c268eb8df02699b17c0233afb0ee0b7f01ce0239be42582ae1ba06008ec07da92b08065842775cd7271bc8cb1b92336bab641ff64cde1224e9e55e153ca7d49161ffcc632ae1e3a111ca4e827d1bbdd27e9001dd019c14320a824215b034b1216fae63029ae21bf525fdca93d25a4d421e2459409741ad47c7751431b98d42c0a1e31b1edd103d220e85aba81df6f3fc410c3d570b1876e28ca1acba239f2bff20f982d399ef6f06b2c6eb62cc5dd5791ec4435ca049ccbfa019c31030a0e51bfd5c15e484abf213493bde20e85aa231f07d68cc1ca4e80f819561a02d183b250190e521d932086c7b8532d3981e44205d9f8fe2b5d1c5ef04a9a03b60edc329c8243b670bb2826c46d52f5d798ba1eaae5a482c5e0306a12573aa432b08065ba25fdcaad403c2445220108ee21c15d7b2fd522800512120e8409c62b04d91a424ed9db62255a8f4590fe7f0d0b012bb419409b6375bd229f8d816218a926c31f588a06d18e9ac6960e8199a310c5a0289028200e4342f66a62541e9fe936f2d8e9e3391e4efca0e1f00e5a1e01b069eef0c582e21b282f849f32f61b9e442e88c3b0d2d399efa52a53913e11d8768fcf0f287651901a5937f91ad651b542f65d59ad2ea8fccc02134587ca069097d1019f941c870e8542ca803c8af89c1ac14271e233f048a31ff64cc5c1fe2d328b1edd1024d1da9973770e854182c0c58c536d0d5f68e46001e6c71a1713e6b09001dd019c0ae942fa30ae92a9851ad47c7751acba239f0a6e6d6bd0e51bfd5c00cd85ef00e521d93223d36c1d50b7f01ce02826c46d50108ee21c166b9eddb012bb419428200e434239be4258224e9e55e00e6085dc0a9aac9491548446cc282f849f3153ca7d491ad651b541ac14271e08ec07da9161ffcc63203b7d85c2b08065842ae1e3a112775cd7271ca4e827d1bbdd27e9097b608ae15e484abf14320a824086c7b8530738e827b1431b98d42f5d798ba15d7b2fd5215b034b109b6375bd2f66a62542c0a1e31b2d399ef6f216fae63008592893607487a1e92f61b9e4406b2c6eb62f65d59ad233f048a320e85aba82cc5dd5791326a8a061df6f3fc41ec4435ca10c3d570b049ccbfa019c31030a228005121152f69845229f8d8161e9fe936f13dd828371eaae5a4820e85aa23205d9f8fe1ca4e80f82e88c3b0d2c5e0306a2ea8fccc01ff64cc5c06779d6a012573aa4304a9a03b60edc329c82b08065ba02d7c26b125fdcaad403c24452220e8409c6218a926c32d8e9e3392d399efa50fe7f0d0b2134587ca1fe2d328b068a00ce2064192c7a1f00e5a1e0e8199a310c5a0289001b069eef0c582e21b03d7a1d40069097d101edd1024d2a53913e103e66756213034ba211d8768fcf11a1fa63d0f2876519044bfa97b01a5937f91da9973770e8542ca803c8af89c0e854182c0c58c536d0e849769601f128908044f583be01a5b420d0c58cb5a3) (by decide +kernel)
abbrev c10_163 : Covered 10 b10 b11 889 163 1 := coverRange (fun _ => 0x23286831e2e88d38972e93d02be2c508558c2aa1e6adf2aa1daf592687476cd267c3abac232ad8d6c2e86fef202c4eafab82e95a5d922aa166d7a2aa15f0762689508a6267cbdd2823397f1732c43b30912e9816b592e99ebf3b2a9a1285d2a9a0ab59268ceabf7268b742291abed149e2c65e20972c70deabe2d6643fbc299071d612990770b9246456cb124594a1901ac141eec2c640d7202d646e4e82c72b4592298ff0b26298ff5e7e24665f41f2459cb7441acfe82f32d5356fa12c75253592c76fa73b29889c6092988a19612469f907e246881c45281e397362f54288362d602e93b2d6202f391ea1910812559560c7255854a35254d6c7f6281e3ea8e2f542db8e2d6025e532d61faebc1ea199b6925596ae2725585c3c0254d62146282b0a6292f60f97292d646ed1e2d66441002aa1e69ad2aa1dae27255963ad3255868c6f282f50c7d2f653fd7d2d55318222d66489f01e9a3dcc12555afafe25585f25f254d552e9282f55fd52f65450d52d5528d3a2d66410651e9a467a92555b6a1e25586990f254d6a04928200dc022f55fcd022d53570e52d61fdf572a9e3cfcd2a9e314472555c4b1c254d61b98283124b892f6713c892d535bd4e2d64739871e98c6c0125596e731255428252254cd3643283129ee12f6718fe12d5354e2e2d646ca671e98c2d7f255964081255430d3a254ce83a3281e396042f54287042d552ba5c2d60284832a9d3b2492a9d373c725543d962254cdfb790d5f68e7d0d790c0240d7c1923b001d1903e001d2dd9e1abed149e1ac141eec1acfe82f30a6e0ec820a6a66086281e39736281e3ea8e2e88d38972e86fef20282b0a6290a884f74f282f50c7d282f55fd52e93d02be28200dc022e9816b59283124b89283129ee1281e396042e95a5d922e99ebf3b0a9ab1cf52aa1e6adf2aa166d7a2a9a1285d2aa1daf592aa15f0762a9a0ab592689508a6268ceabf7268b74229084b1d4820847748862f54288362f542db8e2c65e20972c640d7202f60f972908655df4f2f653fd7d2f65450d52c70deabe2f55fcd022c75253592f6713c892f6718fe12f54287042c72b45922c76fa73b0989390f5299071d61298ff0b2629889c6092990770b9298ff5e7e2988a196124665f41f2469f907e246881c452149cd3682d55318222d5528d3a07e4900072d53570e52d646ed1e2d535bd4e2d5354e2e2d552ba5c07e0e740b2d66441001ea199b692559560c7255854a352aa1e69ad25596ae2725585c3c02aa1dae2702909cc1b255963ad3255868c6f2d64739872d646ca672d60284832d61fdf5707fed0ad41e9a467a92555afafe2a9e3cfcd254d552e92555b6a1e2a9e31447254d6a0492555c4b1c029b8a32c254d61b981e98c2d7f2a9d3b249255428252254cd36432a9d373c7255430d3a254ce83a325543d962254cdfb79029c96ad9129da20a6129ca0d8d1291a2e9002a1a2122029dfb467029cf70b002a1b1b2a029e0316b029cfedb41954f6282) (by decide +kernel)
abbrev c10_164 : Covered 10 b10 b11 889 164 1 := coverRange (fun _ => 0x2f60fdd4823d5bf942300bdd2522c54c74482a9e412732a6612ee4268b7514d1bc9b951a233dc45f42fbaae2a42c75253e12fc94f6ce2aa1696a12a437719527227c1de269aa0c7e2205e0e00227d753542fe9ae8442fcd958f72a9a152042a21dee161c519b99a1bba8fca32820136f72ecd3b457217d1771f2d66411a52990720532726a0fa219b92dd372459cb8841b8e66fdd2d7763101206fe04602c2e56306298feef591e832b89d24bf8fd4218776c67d1abed0aef2e87001052c30cca952c329c42f29889916d2a658c2f325eeee480259b8d63028c92473d2e207f55b2d825ce172161a642f2936392aa19f6fd33826acfbb71243b7176c1abed15df2cfdf44732c70db71b20501e59e1ea199caa2936a69642446e4991183b2a372281e38c552e2d544962c4eabab02c50823662aa1e6aee28f2874f625f74473225586715428da3c3782e3194ed82fdeb36802d6649c081e40827062700eafe0255430dc225892e52428b8125d0233dc6cac2e88d27ae216199ec31d88cdcea27051364a195043086254d6ab2828cafe81b2f653cfe22d5351e3c2d61fa4fb298cc450e2a4475e8c249df7c3a243be93be28dc103042e2f225cb23d5c8f1a217d1e34b1d0f9f0cb19c8f64b426a8d0fd62588ab42828b9e645c2f653e8b62eab0688b2d825ae511e98c3f9825cd69626268739937254ce94f4281e397452cf9aae332fdeaf4002da4868302a9d3c462291414be92442b9cf6245958e5e0d5f68e3917164d58c0af2798f60af2fbca02820136f72f60fdd481b8e66fdd1abed0aef0bc04618a17ccd988728c92473d0bc3d5ac41abed15df2fbaae2a4281e38c550aa9e24a928da3c37828b8125d0300bdd25228cafe81b2fe9ae84428dc1030428b9e645c281e397452fc94f6ce2fcd958f70a34345a02a9e412732aa1696a12a9a152042a6612ee42a43771952a21dee1627227c1de1c519b99a1bba8fca30976e191b099cb01442e207f55b2ecd3b4572cfdf44732d77631012e2d544961577d91032e3194ed8233dc6cac096e55ccd2f653cfe22c30cca952e2f225cb2f653e8b62cf9aae332c2e563062c329c42f29907205305eaaa8e5298feef5929889916d2726a0fa21e832b89d2a658c2f324bf8fd4225eeee480259b8d630155cf1eaf2fdeb36802e88d27ae2c70db71b2d5351e3c2c4eabab023d5c8f1a2eab0688b2fdeaf400093622cd62c50823662936392aa1ea199caa26acfbb712aa1e6aee2936a6964051c81c7028f2874f62446e499125f744732255867154217d1e34b2d825ae512da4868302d61fa4fb070e4e7eb1d88cdcea2700eafe0298cc450e25892e52427051364a2a4475e8c254d6ab28249df7c3a02f71b827243be93be1e98c3f982a9d3c46226a8d0fd62588ab428291414be9268739937254ce94f42442b9cf6245958e5e029c8c7d9129da2062127ebb87b06992d30605841d453104d26d12029cf4aa7052959f1c02f7b52b90fb69e1970c772a314) (by decide +kernel)
abbrev c10_165 : Covered 10 b10 b11 889 165 2 := coverRange (fun j => if j=0 then 0x4f018ff434f018ff2c4f01ddddb4412bfee344130e48444130e49b6a627b75c6a62669fc6a8100a5c433eeb15c360a49dfc360a5eb5c0af27d5e716b98c9dc01053ba6f44130e49b44130e48400e597b8000e1ee2530df770b4f0af30076316b9b80640105086e344130e49b4412bfee300e22ca7300e5d63a00df79a60f0af2d205e0ab0eb48400bf4a6aa44130e4844412bfee30df8195830df7efac31b30364eb0ad1a42dd16b78c00500bc40d534f01ddddb4f018ff2c4f018ff4300bfea3f400bfd60ff0d790c36d099d3eed51361b04581362179542a8e486c7360a5eb5c360a49dfc6a8100a5c0022222ca099e78675360a5eb5c13626caf2123fbc436061927607433eeb15c6a62669fc0021d4e86099efa31b360a49dfc1240239321362ba9a10619509d5433eeb15c6a627b75c0000bda6f15c84255f6a8100a5c1e65f71ee1e65e3272295458e246a62669fc6a627b75c0d5f68ea716fca798d4413b128944137cda04f0190082360a5edcb360a4a06b77b936edc0d5fe340216fcb9bff360a5eb6b4f01de2084f01900aa4f01de21c433ed64196a80ebaaa0d5fc9a3c16fcf8b11433eeaf194f01ddf594f018fc674f018fc7b433eeb1796a810080a5d976c7bf5ffebc1ad5eca56da569bdef1e569bd6cad4674e1450c6aeb37fc078236e440281e395f42f545c2d33a4ad0d5e77da9e05837ec0cd1377dbd6abc77dbd6ad377b925d9c503c0ff7447ab8711952a11b81e5077bd7dc68872cd4f688746e0450335f76e77b92260e357da02842f54288553a4afab9777dadc87837ec36b4c77dc152f377dc152dc77b94f85c42dd01bbc47aba0adf52a0cd27d5d916e4bc5c603b35f6886f88635db39d8ce77b93736e else 0xdf717b6700a5fb4fa00a6967ed00aad697900e1b376900e130966010491ff0010c724ef010be44a1010c629b70d7b151d50e2e8c23c00bc808c600be75b23010c629b7010be44a1010491ff000aad697900213605700f296b000da838cf700710621d010c629b7010c724ef00e13096600a6967ed001fb115700f111c00006f7e5f80da8b6e94010be44a1010c724ef00e1b376900a5fb4fa0020055460112e360000918c6c5009292d36010491ff000e13096600e1b37690df717b6700016ad7900f165fef0055ee1950057f84cb00aad697900a6967ed00a5fb4fa0df717b67001de94a028cade34e1b45c03c4361480ead35ee0582735ed6556435e862faa35a8faf32002196d0228c86e6e41b434fcef3613e358735ee0583635ed6555535e9979c842be4bd2a0e4eb53dc28c852ac84f9ddda2f4f9b6be846a6c9dad95d301b1295d2f7ae575d2b1ca0600ef49f49281ff2f471aad24a2b35f2519b435d01c8504324e54dc35c78035935ac9059100f2f77ab281d832dd1aada907d35f1b408e432621bfe35cf7c57e42fb568f135adc4faf0d5f6bcd5281d676c14f7fdbafd4f7ccc9a56ac659150505975df15058efbd75d488364528200d081503a1fee7507e7de6e0da95411a5083b4e1b6ace287716aeb8ecb86a85014bf281e398675039987f7507df677e0da85192b508435cdd78065ad6f6aec1026c6a8582a73357da0285357c17e505dba488d0352c33992352b2e47e77be50c2277bd1759e77a4bf1f942dd01bbd5d9819ac93604d40d7350e31a60350ca90577824de41b7823a4d9777fe7a8704325a27cf357ccfdd936058c0605cfa320345cfab35e877b8db56277b96ce6a779b01afb) (by decide +kernel)
abbrev c10_167 : Covered 10 b10 b11 889 167 2 := coverRange (fun j => if j=0 then 0x71944e4ca69c178ea869c178c465ece631465ece633a83b7fcd54a7797e1bf85d7822cf150800499e6aac12f9e505dd5bc1357ed257817001fb1d1b8d572f12826f8bcf1ad604cd73b7fcd54a1b809e37d1b6b26ba369c178c460af30b5f51ac0f97250e5fc4e710d73932143b7fcd54a012aedf021b9fb725669c178ea816fd210b623f65697417f8bdfe00e2f00b715ece633a85ece631460e0d1fc6171944e4ca1716583a01b8d2c5a630036c8ff0e62df7c269c178c4669c178ea8010792fdf0dde689980d7c195a716babd1d115da8e82f15e513e58220370a95357ed2578505dd5bc150800499e0d62f09ff16ba976611ad4834d7357ed25781718fd12e171860d556aac12f9e5d7822cf10d5fdd40816b9d16fd16c587d3e505dd5bc10739309260886909246aac12f9e7797e1bf80d79197a228c9c1b2a22ca9f44850800499e088300be60749da0a25d7822cf17797e1bf81abed15ad23286858f42dd9792f47ab67cf347ab6d2f8357ed259d505dd5a6969c178eb3281e3ebcc2f542db1f35862639942e61f48447ab67cf2503fec4e27828a75f075a3d843342e5883c247b4279c050339dbd95d925e4226c1fa59de6c1fa5c786aecc3e217824fa2bb357da05043b7fe765728ca5a59b503ba6a8b53d70cb4a503af055d6ad1d1e4169c178c45357d99cd42f542c54643424e3cb42dd97a6060016ea5360016ea666aac1338975a2a456942dcfb60d47ab9fcb63605b81f2504089e176c28c83086c28c81756ad2882f15dbc80ff1503c42e8853d73f7b65d9986ba15040839616c28a7d926c28a7c135d9ad4208780b40b0842dd01e3c47aba121c5d9a51c155037fdabf5d9aec530780ab6598780abae8475a3d81c4 else 0x674de3901674e84d31674e94709467553609467543c314674a2801779f3318e77a37adea779f333fd358623d7d358a6b76a358623b0e0af2ffa7317ed60c3a0108384720e26cfa744674a280100cbb0dab467543c311b3d789b30af2bd5170be493230010960953012b0d7fb4674a28010108c44644675536090e04823050af2ef98216b8f4bac01006fb8100e598964467543c3146755360900e134b4e00bf824710ad20cdde0be31d00b00a54ab7d00ee22e3a674e94709674e84d3100cbc1495674de39010d790c3a1099dc2069358623b0e15de9450308872ce8f358a6b76a08824e345779f333fd002197c8816b98bc4f358623b0e136265ba413626b052358623d7d13626c77977a37adea0021d40960ab0597b6358a6b76a358623d7d074ca15b714abe5e7f074d520a5779f3318e0000bda8d16b80f144779f333fd77a37adea122d9f2c010f9f3819779f3318e10fa01c210d5f68ec416fd1048e42e5872605ecbefc1d53d5132f0361327d7569be682146a66fcf7d1abf112ba16fcdb9ca358a6b52342e13f8855ffedb77953d3d808d75a0c779477c2188170d5f763552328bc6875d8cc9c935d8cc9f0a3a4a3dbd539235405a5daef906577b9746a55d976c7dd5fff24cae5ecad9f396af400d0675a02a71775a02a7a3782c3718675a02a873357da02552f545c1963ad38d445504088a6d5ecaa95615d968c81d69be44f0277c64456c503c2f3da47ab6762652e55f94e42e58701074471952f744709b01744709b0477c660210281e395c52f545c24b3ad38d4467824f5f0c7824f607b77dffb99a52a04efe577a06555242dcfc83547ab9b85c52e535ea3782d85970782d85b46529fb1a37780b56a4c77a376ce0) (by decide +kernel)
abbrev c10_169 : Covered 10 b10 b11 889 169 2 := coverRange (fun j => if j=0 then 0x71a1bab5c52a66f1d453daaddde744d61a5e688c9a7d43b8d39bdc779f35b116a89de503501e536a34307aff534347c8c033586264911719c046201150c96c0d752e5121ad1bdca90e66ceeba3b8d39bdc688c9a7d41ba407ef20af314804281ed2c3c0d70f58550e62e480c3b8d39bdc0014baad2744d61a5e28d2e2d560ad1829d828ca601750e5fc406d00c83f72c688c9a7d40df7ca0cf744d61a5e1b188200a0ad1689d60e519c1db0e6463da40e0236a9353daaddde00c501d8252a66f1d471a1bab5c0d7c1c0ff15cc0ba2f0d74d65a115e0d0dcb358626491220b551be4347c8c03501e536a3001dc9ff4281e72d5400157353035862649115e065f3609b1a34294307aff536a89de503001dfdb7822c3b699d17fd02cc24347c8c030756ae3d44307aff530886ae0ea779f35b1100008231816ba941901801bccdc501e536a30885f95736a89de503074e00527779f35b11281e3969823286846e42e14206e47b48e8013613216283b837072e759e5d861501e534b6281e3974a2f54286c642e141fc542e141f995ffd273d347a5ed4d675966c2035d52444bf281e383952f54272735037fdbe55037fde9847b355cc75daef2918759ef46f777dc39a6b282f50c902f545cafd357ed5d1c42e62435d42dd9885c2f5d6e70e744ccabd477c6f6d6b357d9f0253b7fe6235503af3cdc503ba766253daafc316af4b7576744cca96577e449a37357da03e33b7fe75d6503c496d435862661e6c28277a876f8ef9b9434c0e2536a8e23b53503c2f61853d726bd660022a1b75d96a91b76c23c72135d968ef316c23c733b7806fb83142e5882a053d740bd842dd9b1e45d969bea26af10134478293797d6c28cc22c77e08c7c3 else 0x4eef577404db806df34dbb9bdec37d570b6537d1dd04243fc45ac242ba3492f42ba346cd42ba346e835a06995035a06993535a069b970aedead7b00ab00b6800c8e9de800cd159830de1e5c3043fc45ac237d1dd0424dbb9bdec0aea18db100ab57e9a00c9412ba0dd4fca9400c8b991d43fc45ac237d570b654db806df30ada49aca00c35443a00bfa9c7600e4ec23200e1a9d4e37d1dd04237d570b654eef577400ae44e0a0009cc6ab800a9afc540dde22f790dda91a894dbb9bdec4db806df34eef57740000073b6a35a069b9735a06993542ba346e8122f56f420619b581315e1f02961107fd9f0001e34fc235a069b9735a06995042ba346cd06124b0c012368162615c43566c11006dd5100125471135a06993535a06995042ba3492f12322641710fe61c3115ccbc668123222cab000b810b642ba346e842ba346cd42ba3492f10f6f9b11122a9f5d915c56d12a122aa03e10018f0b633b722c57b35a082c0742ba1982f7181ead897181eacbc5eb0be07672d7c17ba1ad69dca0170ac60f677b9924f677b992288779b0d8e84dc48e1ab4ef8df3ee4dc535d930020fb9013b795a07635a42d3cb42b670c337189142437189143105ead47d9b72deeb4332831223371706f5cf477bd3ccba6a85065e877bd3ca4c4ef5224fd4dbd5ffbe5b1f9c4f01acba16a20adecb3725d4d524f25d55de1605d265b42e59e26e05421eb74b8759dec3c081ac0a56e60ad74b0db4ff6968e04ff6968d25d331202266092eceb21ef1bbbb59e25850f357e3a7660ada75f7c779f50a637797fd72177a396ab177a39803041914bf1f369e34f49281f6ff260ad6e0518779f3a8ab7797e746d7796aee947796aedeb4194df35036a1c915e) (by decide +kernel)
abbrev c10_171 : Covered 10 b10 b11 889 171 2 := coverRange (fun j => if j=0 then 0xe195f8bc00a697aa6010beb3fe0e227290500e13145d0e6656fdd0e6328a7300ee0719d00c8a38100e66cf9390d7c6821e0e2fdebb0010525b3400ed89ffb0e66cf93900c8a38100e6328a730e22729050d7c57a2900f2530fb012b7a735010a28c9b0e66cf93900ee0719d0e6656fdd010beb3fe0d5f8ac8b00f2d83830e421de420057f8a3f00c8a381000ee0719d00e13145d00a697aa6001db4ce801156e85600fca9a9600928a0a50e6328a730e6656fdd00e13145d0e195f8bc00004c5eb00f2b9f2201050122000588cbcb0e2272905010beb3fe00a697aa60e195f8bc002192d6428c9db1891b9474ced361480f16358b21d6635ecc9122358291aaa43213e0970d790eda81b8e76dfe0e644cffe507bc4282434c9bcde6aafbd41f507c384b35d55d82f700000501928caddd0b0e643802b6aa7d28825d73c7e0d503fd2c495d30172c2507c38f0700ef4de42281e1dbd4501536a88361480dbd42e6099ab35cee012e42e12623943213dfe9011522988281e5322f5077bf02d361480f3942e4d0e7143258191f5037e1e5942e565c370d5f7b6b1281e1dc18360ea5aed6a8a856085db47df7b5d95f207d505a0e3cc5db3d828f012b1ffc8357d85d4f507f3ac39434c9d182503fd2b5b35ecc936942d8b50cd43436df57282f50a68357d5f6c636077af795d4e0935850843723e77e7efa1d6af056ea55dbc6653942dd01b91357d6a7f15dbcd3b26360ea5ba2434cb666c6af49dcdb77c63f6ba77e424d05357da0259503bf98eb36075f315507c0f68443486f9956af051a3b7802120557824dae73358a718c8503bf070b4343f1d235db8a009543486db095d924e58b782445876782927723 else 0x4eeb9912a4db7f12cb4db7f101e37d1c56a537d1c595243f883d1c4ff6968a24ff696b4f50197bf3d42ffcb25d35c33518f35c334ee20ae3fcdae0115867560df94cb200dc5f64260dc65e9e543f883d1c37d1c59524db7f101e0ad7ff75f01120eeab00c8edc0f00c8501670de1e884643f883d1c37d1c56a54db7f12cb0ada66c1f0e5063a5200c4a5fae00ee2825d00cbb127737d1c595237d1c56a54eeb9912a0af2724830e52398b00dd4fc4e00de3036332845663b64db7f101e4db7f12cb4eeb9912a00009b9ee35c334ee235c33518f50197bf3d0737545610603aa43f15e21d4de061908ffa001df8a2335c334ee242ffcb25d4ff696b4f0606d3e280606e5fe509a5a414e10f82b0d60018772b635c33518f42ffcb25d4ff6968a210f6c1be8122a4fedb09a2e13d710f6c0d6a0011ea1a650197bf3d4ff696b4f4ff6968a211037e5a210fe4cd6315cce4c59294b938fc1acbef8cd232be81505015d17884fef429b24fef4271f66056c80f5eb0eb2be66056c3cb2827f981b2f4e610766a89e7cd66a6b490026a89e7a676739965df67399683f6739965d00d6244d583b6d3f29435a06991242ba346aa66092ae5a66092ad57528a6ba6e66092ad291acd74a922320fd8185dbb4ca726a5f139916a5fb008f4db872f784eec1b4d14db872ce50d62779fa2f4686d6c35a069bbf42ba349576605f0768660a1c2aa21ef6890e72dc5b8c90d70eb4d116f94015536066f3545d3312b515d3312b5259deaf9fa3a3cb1ecd59deaf9fb2826f667516f9c21831b8c3fa2e6a5fadfdc6a5e767566a5e7682b41913413d369e1d8593581fd41d16f9435735080a18ab6a5e7881f6a5e789226a5e787f1419133e90369e1d5ac) (by decide +kernel)
abbrev c10_173 : Covered 10 b10 b11 889 173 3 := coverRange (fun j => if j=0 then 0x5b293a70a5b293f7c85c60f3e9c5172241cc454b9fe28454b9ad6a77c611b226a6b1160d77c611b8842e5389883612f4a0d42e5389220af2910a20be60a67f0108f7806454b9ad6a0d73fba62454b9fe28012a8dd5d0e22b918a0af2e284817ef6630e010ce923c454b9ad6a0e62b7dbc5172241cc1b0d753731b3484def0af30f38a2ecb6fe750104ffd7a454b9fe285172241cc0122329280104677e80df6e1b030ad3f12272ecca1f1c00cc293085c60f3e9c5b293f7c80e5cad3815b293a70a00c72eb970d797464c15c9023391364be7dc20c167cd542e5389222bbb097933612f4a0d77c611b880021f0c4522c20ef1b42e53892208857230c088586dfd0885a620e42e5389886a6b1160d00222ec8f099fc70513612f4a0d07555c05e06219e6da42e538988061d3a26c77c611b220002f18aa16ba7d84877c611b8813632a7361108c12c06a6b1160d10fafb8e377c611b22281e58b3b23289c704434bc5b7469bb5e70c759dbdc81759dbda3a434bc5de36a8ddb4831abedd2c52f542c6cd5d91778f83924c84dd3924c84dc360abd8fa5db3a6a8377b9415c6281e37cdb2f5459e8f434bc5e07517223e76517223e77433e2685a5172291ea6a897aa3b357d9e96c3b7ffece746775a5596886f7f7e6887025fd434bc5e086886f80a96a8ddb7085d99a05fa6001090f73ad59582869bfa0fd075a1453eb6af3cdc0d75a145583782c0408d357da05353b80002be3ad5149637823f2a735d91f3b82454b9aabc77e014b4d779ee17af503c2f63547ab85eb446de6b24b50403a14469bfd36ea69bfd343d50849869677e8c4c6042dd01e6d47ab9fdee46de852e5782d50a3051722447a1b9a52bc577e4ac97a77c627b03 else if j=1 then 0x719583ccb5b2abdf494f0362bce44152f34e454d1e5a93b8102d4b77a411b2477e44acd15dbbcbf946ad1d3294503ba7f51358b024a4 else 0x71a11e88c688dcfc3352a7a4114688dcf71452a7a46333b8c9d90c7796aa72b6aacb0aa35080a22d06aacb08d05080a24a3357d9b0ab) (by decide +kernel)
abbrev c10_176 : Covered 10 b10 b11 889 176 2 := coverRange (fun j => if j=0 then 0x66187bf816750e03615c62cc9045173fcc3446779f2613a4c2538177a4af4b55d73d8db75062176205d73d8af05062178e7358b9fe350af2ffa1c0d62ded560d752cc6f0d73900af3a4c253811ad6d2acb1ba405d8c1b78aed810af31091c0e519b75b282f89f4a0e444bf9d3a4c253811b7c35a401b5e4c37e1b7bfffb916fd087c317ef5f7d228da5a1340e489ff8746779f2615173fcc340d623438a2863c87a017165d7172e208517117f8c10810e62df57f5c62cc9046750e036100e14e05b1b11d1fa30d7c28d5f15cc1ca6d171204e712f5561274220bfcf81358b9fe355062178e75062176200d62f09cb2329db5711ad488845358b9fe351718f02e11714187015d73d8af05d73d8db70d5fc98f221f7518dd220a5231d5062178e7124a97f5a0604e85c45d73d8af077a4af4b50d791eb2221f4ca0e315da661cc506217620061c2c724062441c475d73d8db777a4af4b51abed15f82f542893a42e61f3943a4c2522b3a4c2535c2830b6fc8506217b5150621780d1abed2a4a23286858850408f185358b9fcd95ffdc404b6c24819f06ace3e1026ace3e2dd42e58d74247b42cd375d96ae9555d925e3625ffdc4b6a5ffdc4c055d8934f0877fe6ad7a281e3e9272f542dd0d3b7fe22d1503fe86754677bfb2942e4151b877e7d8aea77e7d8e5d281e3965c2f542896e6000ec6e142e61f5105ecd2f7b75ecd2f76c5d73d8b046ab05507b357da025f3b7fe78c33b7fe77c63b8cd2d1d52a364981503ba6a66780aba667780aba7e3503c2f37253d726ec353d7079fc53db6c5aa60016ed3476f98e56c6af553445782d898c542dd01b9747aba147e47ab9c01850408ee3a5d925878f780667ec877c2ab6eb77c6ebc4f else 0x5b31c488f5b31c4b225b2938e93454b994f345430d8c245430d62f6a5e5a6b86a5e5c5876a5f92f1036077631036063f98736063dab80af27a7c317ee6536b0e0a56aa61b49af3c245430d62f0d740308945430d8c21b281c6d10af30613623f7fdc1b0e643a22a45430d62f0d731143c012227123454b994f30dfdadb930af2bb73f01158c7660104f3fc445430d8c200e161d0e454b994f30e5a3f9e71b15efcf80ad3d7f582fffb394b0dc935af85b2938e930dfb447025b31c4b220e54101555b31c488f0d791bd800aaeb87fa07579273c36063dab814a94333d36063f98715da6aa0d6a5f92f10002217ca10ab249a8436063dab80755480b4124848985360776310122ea3d4f6a5e5c5870021d41df300119b4f36063f9870880d7aab360776310087d0c3d3088140b096a5e5a6b800030c06c22c313ff36a5f92f100621fe4596a5e5c58704e9bfa056a5e5a6b81114a9b9f0d5fe0be616fd1fbee6aebd6d90454b994bd6aebd6e3c4334600a84413a6993779ab48471abf2b35716fcb9e8a35e4106e27599a57c335e5472167599a554c7443957734ff6798780d5f7b98b23287390a434352ba03917f015a4321bdf91454b992ac1b9a6488c77a056dd9357db912f3b7fe5a183c09da71972ed5506f72f5e0a6535c31801072f5e0ba94ff6799d05d99badbc6000efe2848119049875a14b4a55dbbb22c874472e97f6ad1b95c874472dd88503c496eb47aba0d6a3c09f33d7434352c0a4343ed1cd69bfd1c1075a23142277bd7fe1342dd01e6b47aba0bbf43440e2366aabbe3ab6ad2cf817454b992915d91fb1a97797cc9c3503c4666647ab9f5d04812c8dd350806e8b851722299f4334600a35c60ed69077bda1eef) (by decide +kernel)
abbrev c10_178 : Covered 10 b10 b11 889 178 4 := coverRange (fun j => if j=0 then 0x419d4dd18419d4de97419d4de7436aa38a6636aa38a8936aa3890a35a87332935a8734a842befcb1d35a87348542befcb4042befc9c1 else if j=1 then 0x4f01dbc794f01dbdaa4f01dbdf54412bdefd4412bdeb24412bdd816a66bee926a6279db35d2ad847e35e8282f6360a5d1b3360ea2292 else if j=2 then 0x6622dcc7a72f51d07e5b27d1ba8454a3220847b182a7e3a568607a5d2638a205d2638c2a5019772bc42ffc65dc35f0f4dba35f0f4bb00af2ff3d417eec89c70e0abb1b61b49af3c23a568607a1b495fe7d47b182a7e1b27cd3240af3064171b8e66dd30e3d953a400e58b4cf3a568607a0dd92aee0454a32208284d25b930af2bb93f17eefdcfa0e64663bd0e3e0b76647b182a7e454a3220800e2ee8762844a2caf0ad3f37dd2fffae5550deaa226c0dfc5622f5b27d1ba872f51d07e0dc872ab06622dcc7a0d791bb4e0be25f8ba35f0f4bb015de91ccd15de86f3835f0f4dba0887306c75019772bc002192eff16bb58c3f35f0f4bb00755480b4136326bc342ffc65dc1711420eb5d2638c2a0021d3fc93000e417a35f0f4dba42ffc65dc07485b904123c050ea15d48ca6a5d2638a200002f011222c31e6835019772bc5d2638c2a124743a2d110af746c5d2638a2004e91beaf0d5f7861f2328c07ba43036c78743036c152467d3e5a243036c13e47a168e8b6a66faa311abedd0b616fcb9e9835f0f4dbf35c3302745ff6516e1743e8c08a2f5db1b994fef3ab350d5f7b97f2328c1b64505a28207505a28376454a3219237ebe703a6aa8654de779f3108e357d9d1c73b800129d3c09da8374321f58a076f60a97a42ff2a49e6c25c07c36a863a1dc5d999ee6260010b6ad541a4a8f350800480576f24ef4d759bd4fd06aac12e0576f24ef6742dd01c5c47aba0d783c09d7aba4329e15af74470815b72ecf20c15ff94b10b5d4d63f4f42dd01e5f53d74087843438bebd505e71ec860001a79669bf6c89e5d78beb3c77c64255d42dcfeaff47ab9f8c243442980b6aaca1db66aaca1ee76a8590c9c4675ea3ff77c655446 else 0x719461fff5c63007645c62e6519517416849517430a943b7fe107f779695af55d788c4fa5d78916bf505e4458f505e3f3ca357d86475) (by decide +kernel)
abbrev c10_182 : Covered 10 b10 b11 889 182 3 := coverRange (fun j => if j=0 then 0x7194df0426888e413569c0d74ab5ecdc19ab52a2b8b353b805e0c27796c92c05d332c7f35d55dda3e4321437de35e445463357db9c400af3107f00e519b504282f89f0f1ba328781281f0f07e3b805e0c228c95ddf269c0d74ab17002f5d21ac00f0ae1ad4888601ad60f1151ad6d2acb3b805e0c228c955fba6888e413516fd084e81b8e9c4e828da5432928a727a0b1b5f8d38652a2b8b355ecdc19ab7194df04217165d7271b8e5c3750e5bed03400e1e0d0e0e1a9a67e69c0d74ab6888e41352851b52300d7c28de01ac14ce2d0d74c615e357db9c4014ad88a7d15e48212335e4454635d55dda3e002218ffa0d62dee710d752cd13357db9c401718f29a91718f02e14321437de5d332c7f30d5fc9bc516bb9859f28da542a635e4454634321437de0756a565a0738a68f47796c92c00d791e9d928caf8f0b28d1ad1445d55dda3e5d332c7f30881bd580074a697297796c92c0281e3968b2328685d835f0fe0f435f116ef547abfedeb2f66a5e4735e44522375a336cb01abed170c23286840050408f1a0503802df8507c4340a47aac655e77b978cb469c0d773042e58d5f947b42cd475d96ae9705d8cd05ae5d8ce777b6c203776a5ff0847876aa425270281e3ea9f2f542da32357ed37f4503af6b805d99bc13e47b2b45376ad1d703169c039e09281e398722f542876e503af17b4503bad0895dbc6ce8e53d66604b6ad1d72d175a336c4a357da03e13b7fe75e8360794bdc36132be946c282152976f8eca5e432143aab5d55ddd0b503c2f64553d726be8503c2f5ad504074c9542dce74086c2810c4f6c2810ba777bdc060842dd01d0f47aba11a042dd01be350408edff503c48d4060020492277e92da6e75a3cad02 else if j=1 then 0x4194deca44194deb114194deca936a1c989b36a1c970336a1c989642ba1bda435a084fe435a08517742ba1bd9f42ba1bc0c35a08517c else 0x71a255a39675a05de44f0844d1444104cf944680c4ce43b8dd4ab96a6bdb7415d339ee0d4302c1c6450146907c35e4b7a7d3613beb41) (by decide +kernel)
abbrev c10_185 : Covered 10 b10 b11 889 185 2 := coverRange (fun j => if j=0 then 0x614e9aff66c41b4bdc09b0f5cbe6149a34be0ae99965c09b5ed7f65cb3cd51869c5457760e2f6e1f15ccd3c91101150bf760e49458380be44ac130abbf65db0e494583801150bf7609b5ed7f60ae99965c0e2f6e1f109b0f5cbe09b5ed7f60be4e4dc117f4cd0be007a742b227c20d7866149a34be005daee9a6c41b4bdc0ae99965c17ed6bec00bf3dcb861ae23561027f83c7626149a34be1ae69b6a5614e9aff609b0f5cbe0be3fc6940bef99e0a0d50870380d50a10446c41b4bdc614e9aff60036f03c90e4945838225c412560ac04cc195ccd3c9110147f1b4e0c3aee89969c5457760147f1d2901150bf762f97ea92a16c55eefa5ccd3c9111bfc0f12a26f056c155cb3cd5180fd5516430e2f6e1f12126412f10ab7be28269c5457765cb3cd5180c3ed4daf0c3b2b562014bd40b30000000100739e01c43517504574243c8f4348fc2576448fc28111350b68fdd3cd69f53f0d7983a2a06028ea9522ca803ed42533fae24f72d6f0e48fc283be423b2968030b42708400006d35604ceca5f93acc544dd7730bd70269fd1b2a830b86eb644901079f869fd0cd69001e81fda0616b2d7e23f6bcfa84253a7e7e4f7b62df73cd56ab3e4f7a9d03d3cd58142c0d5f7a2310aef6a5b03c07620bc3517ae0014243c8ef8552c0da5455241e23155274239e0dd5e69283b8cd18f02239f801e22c6599ea6282a845f627e62632350b68fb86d9309e4e42dce7b3647b4115085418f73983acc544f24f90c066148fc4140848fc3ea5a5ccd2cec10dc8d136953db852902103fd41152d6be6623517c81016d92beee66d97a10ef6d92bc67a50408bdba04e7d4097541a4313f5412dcf666a381a4b9775f864d27770b38c030b426e15 else 0xaae44570e3df51f30e628e52228b5b1f730e6b1cea70e2f4d91628b9f8b870d777fe9a282b22001282027f860022152380e2ffb0eb0e424705000cc8166a282027f86282b2200128b9f8b8728b5b1f731abef09500e521e0610e68941e70078e731c282027f860d777fe9a0e2f4d9160e628e5221ad44f19d0e4ef39ec0e646ec2c007192dff282b220010d777fe9a0e6b1cea70e3df51f30d5f89e9b0e52016440e46594d7003491a7928b9f8b870e2f4d9160e6b1cea700aae44570d792e5180e2cb6d9b0e644ff55002d3b99428b5b1f730e628e5220e3df51f300aae44571abed144d3606764cb36134523643214606142dce28fa42e56cd0b508086a105084cb6e328c92330e3606280914329adb4e430411acb430358304505e5926c50629dc456ab0d9ce328da39a714321259f73612f6dfc501536b4b42ffaf708505e58f7250629d84d6aac950101b8bebd40357dba31e434bfda4e42e57222142dce2a7942e56ce675080a082e5084cb4361abed2959357d6c11836131110f501dc242a42e12a7f942dce2a7e503c276a05db8bba8636132b7515040368a8434bbf0bb5d51b2a7a42e12accc5d968f4f45d91abe076af10c3581ba14a58d42dce7ae6434374b1342dce7e1042dce2a5642e56ce8a5080867635084e5501281e3e941358a3c3593606423a450153801942dd83b3e503c24fa65dbd02a1350406df3b36065ae1e503bef91b4343361805d4e0a8e942dd824495d9a392b65d9ad41c76af552bf342dd01bb1503bf0c704343557535084b0df7432640bb95d968c4f16ad308ffc6acebbc3f357da027950403525150806dcec434bde68e432a882385d9ad50466ad3055786acec3c37) (by decide +kernel)
abbrev c10_187 : Covered 10 b10 b11 889 187 1 := coverRange (fun _ => 0x15cf2eba115eb80dac164506d0b2c44503041fc563cf22c5e59d562757bc61603c93106e15cf2f77b15eb816a82bec268701681657012b9458c5e203b7dd6f273ac291d243be3f0a20bdff37e209e7e30f2d1733ae02d33a110a2b6dfd9472c5ac991d1c6a791d11c86f00c70d5f68e742004f37c020225657d1e81f506f1f2acfc8b10882ceaa10cb062aa2459590570022153f214db3af351ef7a2e7e2d55cdb8f2b2642d3310a74ec8410c2658d71876f9e501b7f1a25d2ca75781e29a70a5f71ec83b2512a60148fb12b3a2c321083d3a0610826600800f2ef216149fb59602d1b8f7051f148df532a3987c3b103b4828f1068f6e36183ba75150e46269b52ce4d65c41eaae5f5b29e147924121f977e82b2b19a311065fdd361064790400108ed1ec1366a66aa1386f06c71e43e648f1ebcef47004619ca4a047f0e42b01a4c6bcb012bb350013668dcbe209e7e5a020417a6701e34f56b9103f8a18c1c86f035801a4789691b8e671401235711e713873f10c2c45855021d4db0d932ac0e2bf60f31a5e96018686b7300e9cc47c20bdff60f13847f4041fe743b811f21b84b51c6a79462105bf0f880187a0da51abed1742136813fc912503667f2bec58b8d2a485fab61df70e7b20f4e9f49d01a5947e700ee797e2087059c6b088ccdac321166608b21512a3b6104021407105c2527b01a5c65bf281e398a812343895a1250942c21fe6f70ba203fa6d681d5e143b61dd42eb250c76b26670d5f68e74012fc3f940ac68c7c70022153f209a8761e915cf2eba115cf2f77b1b7f1a25d0a5e06268010f1d12b09e210f8a00f2ef21615eb80dac15eb816a80e46269b50108ed1ec0a442ee82012bb3500164506d0b1b8e671402d1733ae000e9cc47c0a9edfc8c1abed17421681657012d33a110a00ee797e21fc563cf22b9458c5e2b6dfd9472c5e59d56203b7dd6f2c5ac991d281e398a81c6a791d11c86f00c72004f37c020225657d14db3af35149fb596010882ceaa10cb062aa2ce4d65c41366a66aa1ef7a2e7e13668dcbe085d07e8b1235711e729a70a5f720bdff60f145a36389136813fc9085929c4d1ec83b251087059c6b10a74ec8410c2658d72a60148fb055d9c06506bb90b2612b3a2c3212343895a1083d3a061082660081386f06c713b1bfbcb209e7e5a007cff480813873f10c1eaae5f5b13847f4041f148df5312503667f07f780d0329e147924088ccdac306817523c0504a8f31121f977e8103b4828f1068f6e362b2b19a311250942c21065fdd361064790401fe743b8120417a6702bec58b8d2c458550201a4c6bcb21166608b12ae1a4661d4db0d930685a2619103f8a18c2ac0e2bf601a4789691fe6f70ba046188d76018686b7321512a3b62a485fab6105bf0f880187a0da51df70e7b213075d70306dd5d59f203fa6d6801a5947e7047e73ad2104021407105c2527b01a5c65bf1d5e143b603fcbd19302a6a72b81dd42eb25033bb6e320471841c60c76b2667) (by decide +kernel)
abbrev c10_188 : Covered 10 b10 b11 889 188 3 := coverRange (fun j => if j=0 then 0x1706d258814ba422cc0bd5ddcbb17b9eddd02c19375a114bd68d2510656288e0c594da0215ce48e1b09e49896d156f6c5ea17b94b92a22c6d3f22139abe2731c41ace1c0188673fb20bcca89420a0650390bd1aceb90b8ed7d5b0bc8a6c691f5af55902712929b826072ff070d6276b04081cfd32d0c022dbd722c8a90e31d501a2dc107c1bcc30242fb947243bf3c660e5e0450014dbed933096a5c95a0bd772df221697910a18d074f9e0ce9287eb0c77358581b56336ef2ca93aa3f1419863f317fa0a64412b1ca0be29327ad320d0beef160d07082610e26d056b149dec72a146acf464166c99f911ce99cf6d18aa701070ca07dcdd183bac86c288e8a4552ce43e2a313109e7310b6c9fc6d2ec8dc8da10e6a95e401c4145540cad4c6f50e1e797d313691c79b0646e1b3708342fb23291150d8f24b7997a024d3a45150c75e35971b2fc917d2e1188e45077bf605b23be96d602d6e0b68c043bab06e18cfb373b018900e9328d72e1ca13695039512538c4012fc29f2461458b32311d0d5d6090f10bf3300c7560b871b9f746af1232e97fd1385afa8c2174b1c5d2014a2d651122226540ccabbbfe0c58913c61b9ed7464060e7e02f06491c7272d79c1911158b748491157fef9a18b32584a01878b21d0e1d8e24815c40604114756a704156f86a3f168201e0024aef8dbd0ca43a8640187d7d2d28d7cb4151366432232ddcc5fee0836860e623be9736c28ee277eb0cc2b355901a64acac0d6276b0400155ef04012a8093e0abf836cd0e5e045001706d258815ce48e1b1b56336ef010d3335800c2d00a10e26d056b09e41663c14ba422cc09e49896d288e8a4550e1e797d30bd91fc601b2fc917d0bd5ddcbb28d72e1ca0bd1aceb90e40aa4ef0b9ba07b91b9f746af1b9ed74640b8ed7d5b0e1d8e24828d7cb41522c6d3f220bc8a6c6914bd68d25139abe2731f5af55901c41ace1c2712929b826072ff07081cfd32d0c022dbd7149dec72a14dbed933107c1bcc30242fb9472ce43e2a313691c79b1567bb1e72e1188e450564730501369503951419863f30969ad0b80bd772df21232e97fd060e7e02f17fa0a64415c406041136643223055c8f8b912b1ca0be18d074f9e0ce9287eb29327ad320389644d70d0beef160d07082610646e1b37146acf464077bf605b0433319f512538c40113109e731166c99f9108aba8d551385afa8c06491c7270b6c9fc6d14756a7042ddcc5fee0ca07dcdd2ec8dc8da0ff3abaa805267220e10e6a95e4030485a2801c4145540cad4c6f508342fb2323be96d602174b1c5d2d79c19110c75e3597156f86a3f0836860e61458b32310831d8386043bab06e1d0d5d609018900e930f10bf33001f2feb920c7560b87168201e0023be9736c158b7484908315890a1122226541157fef9a050bd4c7a18b32584a0c58913c601878b21d28ee277eb0ca43a8640187d7d2d0cc2b355901a64acac020cbe6ff01ff4a66501b6d7993019415a3f0ca698c64 else 0x3c0969cda3c098eb3447ab6401f47ab99d57360636ea0357d84eca47ab9ac6f47ab67fd5357d9b1003b7fe77da6ad170dd56ad15be956ad170bf55dbb698f55dbb54b955dbb69ad55d96ac1d65d9692f025d96acffb50408d82b50407373250408ca06) (by decide +kernel)
abbrev c10_191 : Covered 10 b10 b11 889 191 6 := coverRange (fun j => if j=0 then 0x7198c85ae719cf2e266759a916b719cf2fe8281f3bb6a6759c3915719d0c7ec719d0c9ae281f6609547a740ad73b8889af01ad59bd613b887081c1ad57261a282f4f0fb719cf179c719d0aa7072eadb0d7357d793d63b888ba2e3b888b86c28313d7264680828152831242bf282f694973b887206846806806b283158b213b8871ea62831297aa282f54e293b844762e282c430fd282b3ed42282b0b2c46ad22f1ec6ad218fb65dbc077a06ad20eaa05dbc11cb65dbc27eec else if j=1 then 0x3b8071e883b80cfe802f64d1e4f233fe94cd3b7fab8a42f562bbec3b8e0a1072f5541e692f672d6582f61ca511357ec6f12357ea1d8f1ad604072358a6fea5357d792792831289e5282f54766358ba93c2282f69b1f282b0aa43 else if j=2 then 0x46de307c34677a410f4677625a752e7846b552a34444e3a4c00ebb48120dba93b7fcd6ff47ab6d22f46779f4fb6ad1c43566ad1c41e66ad1c43845dbbbd0845dbbbcee65dbbbd0565d9ad504d6af53a4686af52571d5d9ac011d5d9ad4e686af53a64d else if j=3 then 0x47abe68383607699863c0982502357d840a5357d74de73b7f9436a3b7fcbb28360636a83357d84fd7357d864345dbcf97a56ad3008aa6ad2e3e625dbcdcb625dbcf95aa6ad300aa55d96acf275d969223c5d96acf4350408d773504072a6c50408d757 else 0x72e9bc691743f743f4743f5f4d0743f7440b281ff0884743f5f31b743f5f332743f73eb7282005cd647a56a5ef47a584a201ad4e9c2947a5848aa1ad65228c1ad6043dd72e91eeaa72e91f02072e904bef357d7929353ccc023753ccab6b2281fede4e53ccab69b28313d7112831242c053ccc078b53ccab85028203ce5a53ccc0774283158b2228312979547a622091282bda74b282ba73bf282c431145d786e0255d7882d85505e34e975d7881fc7505e35c55505e20ef5) (by decide +kernel)
abbrev c10_197 : Covered 10 b10 b11 889 197 12 := coverRange (fun j => if j=0 then 0xe21eb4c00e21f27590e66d8f2d0e66d200d00aa410ce00bee77080df571d330df56c2e900bedf31201048e4e50d782205500f1d113f00fc2b09f00cc8246c01048e4e500bedf3120df571d330e66d200d0d7830c7900f1c251b00fc202fd00cc8edd601048e4e50df56c2e900bee77080e66d8f2d001e693fe0e0c2d8180104be9b600883882700bedf3120df56c2e900aa410ce0e21f2759001e5f0c70e0c250a90104b50ea00882d3930df571d3300bee770800aa410ce0e21eb4c0001dafcfb00cefb3620122ac6a8009a82fa50e66d200d0e66d8f2d0e21f27590e21eb4c0002192e6f1b6aed2400e5bd24f83583387ce35833269235a0f957035a0f186c0e457b6af1b8e60e1d1b6aed39b1b94b7829284542e6a433e92ab7501188ef942bb58a545dbbd69f61b8e58a271b6ae98921b94b1ddf3556818b050118e943433e8c97b42bb607586ad1c3c3e00ef5bf731ad46240b0dd4a8c3835829c3ba35829627e359fc0c94359fb8f900e6b41e5b1abed155b1ad46256628cd84dd61b0cfcfad42d7ff54642b7008255d487cb1b5d9a3735c1abedb5191ad46c89d3601fcb161b0ceceb342d8056825d488412d42b6f8b216af538dac0e41e0cec282f6a7b728a78335d3581e5dfc3581dfcc035a11357235a10b86e508143f4b434416d87282f3504435e37cefc5d246757e6aeb95bd16aeb901875d5550daf5d554cf2d42dcfac05358a574a728a64b0825daeae4c85d91b28435d91acdf96a857da8d6a8579c0b42dcf6103504068ea7505d0d6df5077fc08a4fedffbd8782d7dc6a780aaddad782d8081442dd000c15040731de505d126be507801ad44fedfbd56782d8c88e780ab61a3782d87734 else if j=1 then 0x719d732a0467fac654467fac4996758ed5996758ed7543b88f2320779fd20a56a8d8e82e6a8d8e9e9434b790e9434b78f2e3586c2a25 else if j=2 then 0x6619b475467517c63b5c620fab151733fde146783b53b3a4d5db5477a412ffc6aab58e6050800480f6aac12e0f507f4a860358b0397c else if j=4 then 0x53d6942e753d7387b43b80912a03b813811947ab9416c3b7f2513e2f54dd1802f56122903b8104bd02f557b1ca503b9c923503c40df0358b9f184358a6aadf42dcf4c17358b9ee2f42dcfad9f42dd93a5f358a6b1f542dd01cc7 else if j=5 then 0x52a3906ae52a2e721052a2e32f947ac2dac246df11fd74678836d43b811064c52a233df7357ece63d3b81144fd6ad3285076ad3285fc6ad3231045dbd1be045dbd212fc5dbd212076af113b8e6af113a595d96ad99750408e1c7503c48e59503c48f8e else if j=6 then 0x507ff3a3742dd8a27d4343828bf503c476cb28ca5165543442070643438d60342dcf631f42dcfeb3a281e6da1d6aac09fe56aac0a13f5d7814256505dc7126507ffbb3f507ffb9e56af112dc16af112c675d96ad28050408dab0503c48067503c481c1 else if j=7 then 0x60231561a6002239a036079befa357e53c96281f01a7928c9d584d281ed85f828c934292282026ee1281e398de6aac8fc706aaca3a6f6ad3189d75dbd116d750809546f5080816706aefc04726af074c356af4baa1d5d9a5541d503baa035503af5872 else if j=8 then 0x53d6941a153d7387b33b809128b3b8de652f47ac2c0f23b7f251403b8078dfb2f562c2dd47ac3306c3b8d4f26f503b9ca66503c40dee357ef0d84358a6ab0a42dcf4524281fa451d42dcfadac357ebd852357db3c57358a8bc93 else 0x71a245f3e71955aa2c6751929df4678518df3b80d9aac3b8dc4fbe77a41d6d65d33afeac35f19a8ab5d26de71b35e4c8b1c358b0e056) (by decide +kernel)
abbrev c10_209 : Covered 10 b10 b11 889 209 11 := coverRange (fun j => if j=0 then 0x719442b8869c173b3b7449b4d8453d7011045ece5e03b3b7fc1c087796afa2d5d332e5185d55dfbe043214598035e447188357da03ad else if j=1 then 0x719d708793918f35a63b8d3ac3071a1bbbb059ff061363b88ef8f9779c3fd56779b899fd5d2a7a6b535e91b2bd35827a37d3583306d6 else if j=2 then 0x41a2d365e41a2c543941a2ae5c536b3e0f2836b40517136b3f3f866a68372955d2ec869b6a6c7cdf53614601f535edeb63b36101a695 else if j=4 then 0x52e7457f752a38f15446787f13c46de7777e46de79a533ad624efc46de7931c46788446a3a4c3766e46de79a416ad2827bc6ad283c456ad2828de5dbc7b5de5dbc7c9455dbc7b4bc6af558b2e6af558c506af5537895d9aee1895d9af36505d9af352e else if j=5 then 0x5ece94ec45ecdf9f163b813746552a2fc2633c09b01e13b81035d046788eb2c3b812018e3606ed3233b80827556ad261fdb6ad26257d6ad261fdc5dbc5acdc5dbc5b27d5dbc5acdb6af0f8bf46af1111336af558b145d9af3514503c46533503c2dff4 else if j=7 then 0xa24e7f600bee86050e21f391e0e66d0b9f00a1b531b0e21f8b660e2f45b240d7b539be0e66d187328a8487a9 else if j=8 then 0xaa47fc201049bc070e1ec23170dffbe9da0e50fbbbb00ee846fa0dea58a770d73e14bc010be32bc0d6228185 else 0x5ecde62e35eeedb3675ecd2a6fd52a2e28485eeedb6e05ecd2aa7652a2e2bc1357d7a93328c9f405e281f8c14c6aab5cdb46ad1d1c445dbbca5cb6ad1d18cb5dbbca944507f4e7b46af0f4e2a6af53ab3a5d9ad51c16af53a7c15d9ad553a503c2a22a) (by decide +kernel)
abbrev c10_220 : Covered 10 b10 b11 889 220 2 := coverRange (fun j => if j=0 then 0xaf2f22f90bc248de50bab4bcd229f604a6b0b54f91e829034577b27a0e7f752698011110af1b70ad0bc1d0a0b29f43fe750bad505be2905e0a6d27a17814d0b529a45c26987ef35295a5f2d22994a49f50b62397860b65ea3ff0b291fc2026d8a39f60b28aa8e426d8161ca0021ff00f095aee54309887458a2e3bef76f041f15fe72e09d115c25dbb441d25871be790020d9ff9095a7adcf2e3a28fb1098afae952e0a515b325de3e831041c9bccd25868d4f02849a76032aa61d27c055feadf405639a5972f423ea7102bf94c9f2f41b465c02bf0c0d900efcfe17088812ed12e835592e08df03d4c04aa43aa02ddf8e064266539652254cd2fc600f26e899088a9b71d2e82e02792ddf13d492664c274e08de8d8b304a9bb253254d5c9702866f985b2a8b165262fd8cd3af2fd9c8ff705273d07702fbc9f4e05253d07802f9c8387009e1cb922e2129f5e2eca9691a09202d9a808c6af30225f2faaf2257a33e3a03e59f2bc28c9dd67404e6e39db2ffe41e2a06fb5ed492a4a012b1036d92d072f17768bc02d38d9fc00bef93ba2e2269e102eca1d06a091d9e92e2579c8e3508c5b55fb25f0f999603e49514228cb127840615db0182ffdbae2c06fa68ec42f17034c12a47ffddc036e0804302d302b7c281f7428c2f5456f58057af37122ac128fb12f8eb82fb0332ba36e0665a17af029951f1e281e6c3cc2f5554076068c5792b2f8fb998d2ac010ff706671c37803313d4eb0299d81380d5f68e410019a378f001d5f5230021ff00f0af2f22f90020d9ff90af1b70ad2849a760300efcfe1700f26e89900d089bb10bc248de500cf753870bc1d0a0b2866f985b00fc6d4b00e3d9ac880bab4bcd2009e1cb9228c9dd6740b623978600bef93ba28cb127840e40b13f20bad505be0b65ea3ff0b54f91e80088a62c0281f7428c0b291fc20281e6c3cc27a17814d26d8a39f60b529a45c0b28aa8e426d8161ca088812ed1088a9b71d095aee543075303b8b095a7adcf0751f8c2d2a8b1652608784c49309887458a14a957f372e2129f5e04e6e39db055feadf42e2269e100615db018098afae9514a9e1fd305639a597041f15fe72e0a515b32f5456f582f423ea712f555407603bd1b7db02bf94c9f041c9bccd2f41b465c02bf0c0d92e82e027908df03d4c04aa43aa02eca9691a2ffe41e2a2fd8cd3af2eca1d06a2ffdbae2c08de8d8b304a9bb2532fd9c8ff7151fcd92a08d17a9d0057af371205273d077068c5792b048ba2aeb02fbc9f4e151dc35f405253d07802f9c8387091d9e92e06fa68ec409202d9a806fb5ed49153be03c207f2455b608c6af3022ac128fb107a58d50c2f8fb998d036d92d0704712f3842f17768bc03e59f2bc02d38d9fc2f17034c108c5b55fb2f8eb82fb03e4951422ac010ff7036e0804302d302b7c07f3d331707a82bc150473b2f6a06671c3780332ba36e03fcc131b0665a17af148b481c5029951f1e03313d4eb0299d81380d1102e4203f9b63be else 0x719c20de86624116af5b3059c934541a2a333a57baaaf3b879fe686a5fab9306a5e73c9f5d3446ff635e55fc6636065709f36078ed30) (by decide +kernel)
abbrev c10_222 : Covered 10 b10 b11 889 222 3 := coverRange (fun j => if j=0 then 0xaf2ec1ca0bc24e14a0b80b10f920323d1a91f5f8fb6b0b0ab6b7e04cc2da2f2697fb3840af1bd8e80bc1c6368202fda59b0b8338b610b0b35aff04cda0c6d1f5e0139f269888837295a61e272994a4b9e0a6ec08c00a6f4dd7309dc7042725405876f09db7bdf1253edd82d0021fdb46095aea6ce06b2027e32140147bf18f6be7820a2383f5e016d8876a25871987c0020db4dc095a7990621410722d06b494fed0a24f89eb016dfe51118f539f7425868e6832849acb042aa61d425084bdf1ba084c594d52dcc260fa02622ad2b2dca8e754026134b2d00efcfe24088812ede0a9b3acd9063d199f401e3b9488208ec2ca3191476687254cd2ffc00f26e8a6088a9b72a0a99bd072208fbefdd19156d9e2063b9555f01e442740254d5c9a62866f46ac2a8b13d232e9c09d202e9a8e6ec075f0de8c021d1b87b075e0ba16021c1ee4f0df5460e62e212ca892eca96a9907e8dc6ea076e6932c01f311b3b2518685be03e59c89228c9d849b123d9f2052ffe41fa906d6c45fc06367b605021a2342b2c92ae72502d37df760df6ca57b2e2268ab92eca1d1e907e5209562519e3500076f7e24801f21b93d03e493bee28cb17c5b123d11d522ffdbafab06d43fc322c943906f063790521021859f4802d30d1ae281e718a32f5455c011295112bb068f605802d44b752d063fd0df501f9ee16e0299d2670281f6f0b32f5556ba11294125d52d4632b610693067d00640c3f5501faecadb0299586ce0d5f68f230019a3712001d5f4a60021fdb460af2ec1ca0020db4dc0af1bd8e82849acb0400efcfe2400f26e8a600d08865e0bc24e14a00cf71b7a0bc1c63682866f46ac0a9101deb0077b84450b80b10f90df5460e628c9d849b0a6ec08c00df6ca57b28cb17c5b0097dd9810b8338b610a6f4dd73281e718a309e0d5d500b0b35aff09dc704270b0ab6b7e04cda0c6d25405876f281f6f0b309db7bdf1253edd82d088812ede088a9b72a095aea6ce0752f945e095a799060752032602a8b13d23097f8458506b2027e303ae3d3672e212ca89123d9f205084bdf1ba2e2268ab9123d11d5206b494fed04dd54f11084c594d52f5455c010a24f89eb016d8876a2dcc260fa016dfe51102669143802622ad2b2f5556ba12dca8e754026134b2d0a99bd072063d199f401e3b94882eca96a992ffe41fa92e9c09d202eca1d1e92ffdbafab063b9555f01e4427402e9a8e6ec1295112bb089217f640425171b8075f0de8c05367f5cc0242ef3f3021d1b87b1294125d5075e0ba16021c1ee4f07e52095606d43fc3207e8dc6ea06d6c45fc0fe5f11e1068f60580076e6932c06367b605064e21de301f311b3b021a2342b0317e569f2d4632b6103e59c89202d37df762d44b752d076f7e24801f21b93d03e493bee063790521021859f4802d30d1ae0693067d0064c1197103176865f063fd0df501f9ee16e0299d26700640c3f550fa9c626902a128d1d01faecadb02a1ada610c755e1230299586ce else if j=1 then 0x6617f329466175d641661752f923a4afc3923a4b06a413a4b9c6946a5e539c66a5e3ec356a5e4010c36062350c360622035360636dc6 else 0x47a529e64170b7a0bd2337275a52f5903944233d3d10b233f1707123403cecf2f6218bcc233b5b3902337fa4f842e56e0702819321a41ac7619b3357d9d6ca1ad5b0344358a8a3580d618306d1ad04153a1ac195b291abed1492) (by decide +kernel)
abbrev c10_225 : Covered 10 b10 b11 889 225 5 := coverRange (fun j => if j=0 then 0x47a6efc6b23325b2ad2f58ede481709be6452f647ed0f17198d9003b8cd0a8f233b6fe1e2339d2db92f61129e142dc5564828191c6620d77e0c5f357d9e6321ad558eec282fe7b6b0d61486801ace1a4e51ac162e98282013630 else if j=1 then 0x72ef00f6f71944d1d071944d29d76f5874590005c3e52688989d155c62cc4495c62cc5b81ac3c6d805173fc53a6c28e65971ac8af0b352a35e2201ac34a9aa281e36bbe68898982076f9ccf175c62cc20a282e8d47f5173fc8e85173fc7791ad61d3ce52a35e715282f4f5dd0d6197da56c24a0ad93b7fcc31d1ad1d7d8a3b7fcc2501ad03d6ec1ac19c3cc47ab6696f282b250091ac190a771abed147777d6b7936502ecb3d95d88fc57a77f968e7a77d76e159502e14bb6 else if j=2 then 0x479cb59d9233e754492f646a32e3b8cd071a2f4f1ef36232d2abd123312b87a2337e57f72339d9ac023399efcc6aeb7ae26282fd2a521ad606f351abfa0ffb1ad273949282313c85357d9e9ae1ad1bdcd72820282ed1ac143839 else if j=3 then 0x6c1bc513c232d355ed23372838a232cd096c2f646a6a22f65c1d623b8cd0a952f62175f623399ec4b2339cdaec6aefb00f928192f7fb2823138ff357d9e6381ad4de9901ad6072ad1abfa13632828934fd1ac19700a1ac143b13 else 0xc77238f00e5fea4f00a25086800bedffc700ee8bac00dffa0ab300e9b4d87012e9d1230e1e29d5c00bedd8fc001db91eb00d02a8ef0e3dda7ff00cb467da00bedd8fc0e1e29d5c00e9b4d8700bedffc7001dd99fb00cfa023701051070c0e0305ce800bedd8fc012e9d1230dffa0ab300a250868001d8f89400cf07c860104e0431009a788d60e1e29d5c012e9d12300ee8bac000e5fea4f001da910e00ce62e9a0122b586300ca1ff8800e9b4d870dffa0ab300ee8bac000c77238f0004a7bf80024355d100f823cca00643565d00bedffc700a25086800e5fea4f00c77238f0d5f68c9f28d5dc3af2890fedb536147f8d535f1a9563357eea8063607033a44f742618b002193cd50e2dcc1810e5b94f9a3610397d535ed62cc4357eeaa754342e80bc0e090f81b28b3c6f095ccb9a8a128c4a42324fc62a0435d27946eb4fee9c3b27796c34126a5f0ab5200ef5e9a10d794d5d30dd5db50135d02125835cb33bf142dce15483607036130d55844bf1b7ad3d535d7e0a4b350738238f27f68ee475076e1aae5dafa9af96ae74932e781ffd8360108ecfcb1ad4300251b6c3298535ee0a77635cf79b4242dd7bded4342c93bb0098671551b8e61c861ad42064c505bb23054febdd5f15d7345a674302b3c045d99b5a520da8ed78c1abed2ab65040369651b6926fec5077b1baa434855c385db81ac6b5dbc629f60d8afab70281e39746358a3363935e2ef55f1b946786e1b0b179067828859a377e39d60777e091c3642dcfc9b650404117c35e2ef4705daea4f564febdd5f777b8c617c782925c5e77e096609357da03d6358a3354a505bb39425077b1bb05d245c7bd6a80a4a5c77e39215c77c2b41d9) (by decide +kernel)
abbrev c10_230 : Covered 10 b10 b11 889 230 4 := coverRange (fun j => if j=0 then 0x5b28fb4454f027166059f109a5539249a3e544136d820454b5baa56a5e5c33d5d32f79396a5f92f2736077632735e4105a936063f73d0af28e5820e51d1eb500eb0818c012b03966454b5baa51b478c3b144136d8201b281c6ce0af3072000115aaa360e6453a9e454b5baa50d697e6f301089c5a839249a3e50de86b6f10af2c1fe30111f43680104df27244136d820012ad095139249a3e50e3ba905a1b15db0620ad2680cb17ee200e00dc935b0f59f109a550e65956434f027166000c30472b5b28fb4450d790c8b40aaecb27014adccbc836063f73d08829485f35e4105a920cfc47906a5f92f27002217c2c0e5226ce636063f73d088561b3d170899a21360776327087ceb3365d32f79390021d3fae0ab2603e035e4105a9060387f9c360776327075581359061d93b846a5e5c33d0001d4ccd0ab2569e16a5f92f27061e4beab5d32f793904edfc9056a5e5c33d04ea02cfd281e6c33116fca8fdf35c317e4d75951e0a55ff10301d35c1df7f6743f64a1c4ff6797fa1abed6aae2328b0d045d91717a737ecabeaf502d811f777dfcbbc137ecac142779b599990d5f7b83016fcb52763612f792437ecac11e282cf77772f67246dd432990b9c779f1e5851abf2b39a23286ee2b360655e6272ed550a435c31802772f5e0be172f5e0ba54ff6799e75d9883a1d5fff7ff9b5dbc80c8875a18f8d15dbbb3f3976f7666c56ad1bb23975a18f836503c4959047ab9c153360655f5143212395142e60cdc851724d4b25c611ca9077bd7fb2f42dd01d1047ab9c159508086d6877e3e5be742e60cddd4542cfe876aac5a8b1779670ee142dcfb65647ab8febf5dbd0fd065dbcea95d69bf903516ad2f1cd875a1efaff77bda1f17 else if j=1 then 0x59ffc3f5a6619158a759ff0ea5559ffaabbf1ab7a9a2236b21e43259f23cd8336b21e4ac0d694d7a336b21e4436c28e65ac0d73269f836b21e4231ac7970d8281e36bc441a98975b76f9ccf2c41a98977b1ad3b323741a9897e43925cd7131ad57fb7541a98976a282f4f5e60d60fb9f139199802f3918fbec51ad1d7df13a4cbeca71ad00957d1ac18234d3919b13ca1ad0381e41ac177ede1abed15165d66c857c5050f55835050f53755d66c85055d66c87135050f53ec else if j=2 then 0x35a5bde5135c37d36835c39e7d835a5dc59c782d905e20e41a550d42c0a185042b8c1def35a364fb942b9f4c6100ed62f1c35e6ce3084301887a443299668a010ae234d35c15899335cb8dfe300ed0d54535c1ef4480e218a3960e2011081431a1d1d143456821535ab4ffcc434bd940d00ed62b2c3609b49fd42d6c635442d8683c6010ae204b3585870d735872f6910e65ffa29361013770010ace99d0e648ac8835ebb3d8a35ce1a4b1361308918010c5d609782d8f0f435f0e3a0c00ea19b1935acadcb40e2664c060e202bd80780b4701935e8332890e4436f3c36132913b012e392800e646d99536132e43d010c7fcc701095608600eb1b6f7 else 0x59f1d786b59fec451066189647a66258077300098d2aa4dd3a2f5c41a8b95ab76f9e883b0d7325c1e41a510ad341a510b59282313a5d37ed939550d6c45f89281e379a64dcc6bb9536b58a98141a8b96cf282fd2dc06c2901ebb41a5109af0d7b8960d37e62459c282f8296b0d61845f23a5929b733a4c3f87a1ad1bdd3d3918b19801ad036c8c1ac176a0f3925681fb1acff482c1ac143b331abed15d777ddcb6a15d5b21a615d5b3582750452f684504519cf6503528921) (by decide +kernel)
abbrev c10_234 : Covered 10 b10 b11 889 234 2 := coverRange (fun j => if j=0 then 0xdddcbe4a0e1799bfe1b3be9b961b76c97c8010c74ee61b3c37c87009e0198f0126259c11b7894e2e281e398ce0d7082d8400ae997cc0e422d9e30e4897601281e398ce1b7894e2e009e0198f1b76c97c80018fce910deba4cbf0e68cd6a20e25c64f5281e398ce0126259c11b3c37c871b3be9b960d70926d60e0d73ffb01096ce790e6a23e8c1b7894e2e0126259c1010c74ee60e1799bfe0d77e13050deba75b50e467322300ed8001f009e0198f1b3c37c87010c74ee60dddcbe4a0d70f49530de894a2d0e646f39e0e218b5751b76c97c81b3be9b960e1799bfe0dddcbe4a0d5f68ccf28da6d65e28b93ab91360675523357e30519358a6b3ef35e55aa1935c78fa9e28a8c30b142ff257ad4329ccf6b28b89bd865d2659dcf4feeaff905d7478f984ff2657fe28da3a9f3501a0ed2d1ba195ee835f1885485015b564c5d33a429e6ab0f55975d3441da9282f54b1542e1410c328da53597434b6536c5078187615daf889e65db8361e242fb6603636132c6d35037fcce33613450b11b80e8f435d8ce8d8a507af62b05d8cc9b5f6ace3df230108ee1241acfe8cd71b47972e336132cabb35f22ad47358a6b41435e55aa3e35ecb23a6281e3ec48282b1017f35c1f829635f18870d357da055e503c42e7b505d1a6fe434cabd834321ef78142e1dede535c1f2ff643293c7f55d9a5842950615eda76af4b32b86ace3d8a3357da058035862bd322884c5a3336134527642dcfcb3e50406e8b44344247d94329e49ae42e58c1253586255bc42ffccd9b434bfda8e5084d1c5b503c440f16ad3236266ab0f4b9e42dd01eb842e14775b42ff2a96f5084ea2b250620ef6178070cf3177e87f02277c20c32e else 0xdd5ac67c0e61f4af80e1d899b60e226ff5b0e3df171800c01b2c51b280b43b0103fc7b60108bbce10d733faf800217cf8b0e0a8743600eb549f3012da4ea80d733faf80108bbce11b280b43b0e226ff5b001c8c61100efad2be00eb7672b0e33366900d733faf80103fc7b600c01b2c50e1d899b60d77ac64f0e4f0ec0300eb84e3300ff2df6d0108bbce10103fc7b60e3df17180e61f4af80003272bc0e0ab2e5800eb85b2301071fa221b280b43b00c01b2c50e3df17180dd5ac67c001f35acf00cd7ad45009a34ebb0101a19370e226ff5b0e1d899b60e61f4af80dd5ac67c0d790eb8c28a70b6ba28cf2b212357db736a358289bd635863bbbe35e4400fc4fec2c6b90d5f7b83528a711b7335f0de4840e54c8f5542ff12bc435e9ad05d505a0e32835c85be6a0e4eb185735e3f511e5d26222f428ccbaed550195fc79779afcfb55d6f7912c5d332748c00f2f6c191ac14e0cf1b7f189d93607aafd835831ecc8358295cbd35c210fba35e4bae470d5f6e7e328311f2e21b7efe8c31b9e2f18350374a30042d7fef8542ff0f4256af06a4131abedd16d1ac0b1c8e1b7f32abe506e267fb42dd7ef8442d9243e06ac9de0e66af06cda80108fa1b91ad6a676328a70b65343440d1d0358304c24358291e5835c3497d40dd62a5c942dd9b26c503dcae2328a6d76db5075f92a25d99b92045d911d9866aeb714436ad1eb7851abed011b282011f3435e40eff3506262d196aec054f842e12737342ffab9316ad301f2742dcf4cc3357ed2054505e3fcbe506262b165db7743a87827df79e6aac8d18877e43c2e842dd01d15503bacf74508088f03506282841506e268046ad30eaa1782c37c6d780abd98c) (by decide +kernel)
abbrev c10_236 : Covered 10 b10 b11 889 236 3 := coverRange (fun j => if j=0 then 0x6c162922a232d36af42f4a92f61233c097d32f63e01d4233e765b22f65bf5152337d08972f6218c672337c63985d96ae98f282315bba1ac79709c357d9d6bd1ad6a5e9a358a702b11abfa060a282b101cd1ac1428d01abed159a else if j=1 then 0x7199115cc68851943f529eee1a16885197a1529eede3f3b849064c77a41aa225d4ccdf0d4302d669350147daab43294b56d358b0b3a20aeeb0aba281e72dc10126eb9751ad69fe300e66ceeba3b849064c28dc10f19282027c350af31480c1b8d2c23e0d708d7dd1ba2809be1b9e711b13b849064c1b805a7d12892351bd17165873928ca5e9430126ddc271b80f5d0b286bbb91b529eede3f6885197a128408353e0ad168ca81b8d225a40e64849631b6b8e6591b48cd3c1529eee1a168851943f1b036078f0d7c1c0f31ac1413ff171215326358b0b3a215dd2f25d15dd31c0c43294b56d4302d66930d7c816af0e518cf080d752e54d358b0b3a215e065f3615dc200df50147daab5d4ccdf0d000019b9728ca5e94115da1067243294b56d50147daab0749b2364123aee29a77a41aa220000821f128ca59d3a0ac8d0cf24302d66935d4ccdf0d137042677123dd2d6877a41aa22281e3968923286860935e56208535e4c594f47afa86e33b83703b242bab4133359fe4c7a281e3974f2f542899942e58805d358ba92505036afab847a5ed15a779c2949377ba2e3e8281e3841f2f542731c5d91c6ffd434cb40ea42e0aa0d353d2bc583779c2d69377b8f701f358a71e6e2f65402493606f4d5e361463df66c23e13dd2f5d6e3925d4ccdfe35d4ccdf96357d9f0af3b7fe62414342eec764320bf9984320bf86747a71b8f777bd3b13f77bd3c5a4357da03df3b7fe78a8503c4974142e58805e503b0da626c2468acc77e3afbbf77e3af893503c2f4f153d726ea85d9ada6695040899cf503b1094d76f0ec4dd76f0ec3b577e3b36cd42dd019af47b427d5942dd9b1215d969bedd42e626cf576f07c0b376f07c15b77c6ffef5 else 0x53cd2a9de2f4a3c93e2f58ed5c6232ce577b233eefe6c23404f81f3b8cd0a9a2f5e6ed7a2339bf63e2f6112cbe503f2fefd1ac8c452d1ad25fd50357d9e63d282ddf415282fe65051abf77952282c3e7331ac19af9928201390d) (by decide +kernel)
abbrev c10_239 : Covered 10 b10 b11 889 239 6 := coverRange (fun j => if j=0 then 0xa60142200e1342b100e6949261b33b4cdd012e1dcba0e2f4d91b0e4865e060e40f0db02830bab0328ca772ba002178dab0e2ff872700eb8723e0e4450ff628ca772ba2830bab030e4865e061b33b4cdd0d6251b8d00f351fc600eb4dfe4012d9a48628ca772ba0e40f0db00e2f4d91b00e69492600218c6840e4ef8d3e00eb7fd5f00fae507d2830bab030e40f0db0012e1dcba00e1342b10d60053060e520167c009a1345f0105ec3c50e4865e060e2f4d91b012e1dcba00a6014220d6288bfb0e2cb6da100eb6bdb800fa5cf241b33b4cdd00e69492600e1342b100a6014220d790be4f28c93ea0428d72a0a336147fc4c357db5135358a815e435ac15195358a6ad2e28caf81951b8c1f8865d2602b5228d550e674321dfcdd5d78a60976aacaf25f77a37a3ae281e378164321259fd35f0bece20e65f363642ff147795d78a64c46aac9170042c2023dd0e51bfc041ac14285b28b80d3c935f1b3345357db528b357d95e7c3606f206042e5868121abed2ac01ac143bd928b7f864c507b0b0ab358b2545b42dcdc2435d9a5152b5d91c57b2357d9e4a6503ff1c4e28b7ed8e9434734b1343471a51a5d968f5206ae72b67c6af07019b1ad42eb011ac14284e28c958ab135f24f5e042dce2a53358a6b3da2874804bd434c13cb736079385550397e7ce28c93e82c43469227342dc4b07c5d99b6f416af400bae782cece51281e3eaa828201377d434355741506284e39507ff0e22503c28e1b5dbd02cc050408824542dd01d1842dd9e11236064239c35f0dfb145db77cb1e6af4b5903780ab77087824f555e357da03e042dd9e0e150807303e50628a0241b9e43b735dbc67d7a6ad283269780b55e13 else if j=1 then 0x41ab34e5041ab34eeb41ab375a436b82172b36b81fe5636b81fdbb4ffc163ac42c3439274fee0af2335cbc0e2335acba28f35cecf50c else if j=2 then 0x719cd6feb4543f526b468028a02675969b025b32ac4cb3b885606b7797e2a306a8597d195d55ed7424321534e2434382419357ed33b0 else if j=3 then 0x6c12ceb0c2f4a91a8d233c0a5a0232cb70e917188fb202f65c08983b8cd0a912337c4ebc2339d97992339cdd876aea089170d6e2e543282313219357d9e634282df94d41ad6a36931abfa7cd41ad1c30351ac180f841ac143dae else if j=4 then 0xddd8d2b30e1a9f48c0e2275bc40e66d0aad1b548baa00deb8d4120e5174dc50d62329570d73de39b281f8c258 else 0x6750fe2a36750fe2a85c62c8a565173f8d864677bd1a84677bd1a35d55ed74550196afb042ffb9d3850196aa1842ffba2d04321534e5) (by decide +kernel)
abbrev c10_245 : Covered 10 b10 b11 889 245 2 := coverRange (fun j => if j=0 then 0x4dca523224dc99c4ef4dca6965d37ecabd8337ec31aa337eccf3e66a66e87bb6a6b2e7b95d2fead3a35ec9cb9a361311bb9360ecbbbb0af28e5850be6222260e41e31340dfff600037eccf3e637ec31aa31b3b0a711285196b430af30720215cbd338b01050edbc37eccf3e601208c5dd37ecabd8300e21dbac2848d7f790af2c507f0be602cd10104f4fe537ec31aa300e161a0f37ecabd830e3ba905a1b15f0cb20ad2b62f616bac28df00a2c53da4dca6965d00aa03a484dc99c4ef4dca5232200a5ad6740d790c8d4099d526cc075791ef2360ecbbbb0623c5a9d20c11f319361311bb95d2fead3a002217c3d09a0cfcdb360ecbbbb13631c92c1708b3ae10603b507d35ec9cb9a6a6b2e7b90021e09af09a179f7c361311bb91115359d335ec9cb9a09b69f427061d93b846a66e87bb0001d4ccf16ba25d555d2fead3a04edd3aa96a6b2e7b904edfb4f71113d8c8c6a66e87bb1abf1e28716fcaa4a835ca6c0704f0a64cbb5ff11d0dd67543205235ca6bf2c4ffbf8d350d5fdb8962f54235bd5d6a832b637ec31acd5071ddc6336b456cab6aa3f1d6c77b95e5c10d5fe3b2116fcb527535f0e29185b2cdc7b728d7e16632f673e79d661fd80275d2feac881abf2b3a72328bd0563a4d6d9e14413093db42e551c8f4f024286135f0e2a3477a05763a5d9883a1f5fffce1c652a23bda675a0f7f8e6af481cd46886ffc7675a14d289782cb8154503c495a747ab9c15e3a4d6d8c16ac9b3b91779edcc7536b44312c6a8dd6cd9779ac112642dd01d2747ab9c1555ece91e4c4329aff2b4329aff4247b49c745688727ca36a6b2e697503c4131647ab913885ecde7bab5062879916887a1f556887a1f576ab0c381077c6301cd else 0x71a25809a3b810568547b48f46572f829a657195866053b8dd711a6a6c7b6686a8ebfb105d73d4e69506213999434caa21036145ea681719c02db01150b5760d752e5610e66839cb3b8dd711a1b9e711b17195866051b5e5531c0aeeb0a0c281e72dca0126ec1910e62e1e5d3b8dd711a0014baad21acd724531b98b266117165dafb1b8dc788d0e5fc328000c84517571958660572f829a651b1af642d285345ce90ad168b6a0e50857720bfc92c4a0e222708947b48f4653b81056850dea6b5541b33fc95c0d7c1c2b016ffb65a309b6f7eaf233b54b29234036cb036145ea68434caa2105d73d4e6900222de7f281ed2c2e170dcc3c636145ea6815dc200df09b1a34295062139996a8ebfb10001e030142ecca5da90ac41c82a434caa2101241b112e061fe03ca5062139996a6c7b66800008232915cbd099615deb7c225d73d4e6904eb6c1b9123ddad0f6a8ebfb106a6c7b6681abed15f52f542879c36145e90f3b7fccdac3b7fcc76335815d1ad432a799865d4e00725281e398932f542886147b4276465db48fc3d3b810560442d7628c56ac63511477db00dde281e382072f54275215ff916ae636145ea8b6c1ac2bc16c1ac2963508448f936a8ec4746358a71c342f6574290357ed5d0e508448f003b88589db28279935559ffc87156aaf9c392357d9eeb33b7fe6431503af3cce434caee446000d71bc6c2794407506217f2a6ab057475357da05233b7fe776a503c4974a47b42755747ac038c15d9a4e0e0780abab5c77e441769503c2f62953d726d6a60022a16a53db6717d6c28a7f666c28a7fb05d9a500d3780abc9d342e58d73c47b42d11b42dd9b1245d969bef15d92625076c248731c7828a363977c6f19c2) (by decide +kernel)
abbrev c10_247 : Covered 10 b10 b11 889 247 3 := coverRange (fun j => if j=0 then 0x4dca619cb4dc9aafbb4dc9d401037ec0abb037ec350db37ecd6d8b6a6b255176a6b107b76a6b255433613089433612f3bb7361308917 else if j=1 then 0x72ef15e5d744e1b48753d72165e7449d52de53db6780747ab7b85d6a67b678077a43530335829a39c779ba9a1c358b25c83360f99b80 else 0x7448b67c972f7043b153d6020147448b5c9447b369db153d602b4977c6e76e577e435e2b503b92c6877e4359e8503b930ab42e60e4e51719335311ac061f330d75236bd0d77469591ad1f127c53d602b491ad5bed731ad17938916fcb9d670e51745d20e6016eb80d7b8a4dd0e6327e8a53d602b491b5b520b41b570c64916ffc26890e5065f9a0d796d010001c1ae320d622b1b347b369db11abf0e1230d7c93998232ae2e951ac0d9b6b0127423030d7261a6a0e63285d253d6020141b9ac49cc1b54901ec0d7c816f2232a7118d17126d06a1713e9b69233b880fc42e60e4e5503b930ab503b92c680d5f7b15f15cbb20800aeb086d317182a2e242e60e4e516feef02d77e4359e877e435e2b0d6283a9115cb47a301716c5cc715dbe611a503b930ab15dc4437577e4359e877c6e76e51abed0b9e281f8b7c9170e102d609b51b121503b92c6815dc4405277e435e2b77c6e76e5281e38fb52f54282663b8d4f04242dd83f643b8d690e042dd82d43503b92ff3503b92e552820138a02f56027ef358a8ba66358bc42ec47aae527a503fd8c586af05da206af05da55358a71b163b8deb5fa5d8cea1d65ff4b5f326ae8883d86c1b8e2be6ae8886837820be9db281e38fa12f56027db42dc2c2bd42e60f83447b370458503b931f96af4a3a256af4a3973281e3e3cf2f542d4ca357e2263547b38a52a503b92f2d6001061f9782c566b0782c5656d28200e4542f55fd559281f09bcd42e5733fe53d6029cb503b91d065d9a3e4db5d9a3e35f42dd98e3147ac3842960010609d50408f4105ffc996896c235d68b6af559d9d782d9021d42dd0163f47aba0c475d9a3e37f5d969104d53dae4df66af0f7a77782d72bca782d73d77) (by decide +kernel)
abbrev c10_250 : Covered 10 b10 b11 889 250 1 := coverRange (fun _ => 0xae1b43b30a045fcf70a8892b9e17dc1440d2ae1e4d4025e1ec55d09df676d3267c49e0f0adff45f10b39c2139092a165a52173ec7dc272bc3c7c17b11e78a09df7809c1bab631161499bd57e1f6ad1275152f686490b8ed800a1c5f382050b645702710401eb6b09df79c030d61e4d4e07297ca850978aef5304bb672c72f92c4ab00382ba6d32a6ea7f38243be26720020f11a320e3974421db74c44e17db76b40109dfe82d0984ca512038c7ed4f0c7730bce1b7c056ba2ccad46ce0571640fb08160bae903746a4f212b3efdad038c7c77d1e8c49e8e00f22d85c20c57d96412c81bd83092b2350e1c705080304389d8e6063b719de183b9a11b28b455f6b2ce8738ca058aecf4407fc66f1602fa069c023927ad0a0304f884f10d5456a6010ca730c149e2207307a075bbc0466259a1218ab2a8724cd9522d28dda54500185bc556010d235a407426ea79234ae915623e0c22ef106bbe5fa0458f54fa1cd9b467601a51004700eb9a7e72f4d42551077e608a52fe4d24d9030fb1e352d8ea620d0f0c7d5c00186869e90d61df35d0611891001274e064b1f1a2e61f19d759a1306ffeec0010d4c71e90187913c200ed858ea2326837fb064a5badc2b1f38f7b0438c57141504286e218c9220bb01879063f1ac0ab073060eb3a3117417a39e1ecd45aef094919d6319dd6468b050bff86401a5be97b281f6c6d906114fabc064724b5f05b9edc7e2d78956861edd5a4c2050c830960c5940ff70d61e4d4e0aea8a0c7001cc69680ae1b43b30bed964780adff45f10020f11a31b7c056ba0a6e86dea011040c790a045fcf700f22d85c0b39c21390b15cb1ba28b455f6b010ca730c0a8892b9e010d235a4092a165a500eb9a7e7152f6864917dc1440d0a9eaf2be0d61df35d00ed858ea0b8ed800a1ac0ab073281f6c6d909df676d31c5f3820517b11e78a0b8a15c470b645702709df7809c10401eb6b09df79c0307297ca850978aef5304bb672c720c57d9640382ba6d320e3974422ce8738ca149e220730731ab53407426ea7906c70f48f2f4d425510571640fb0971e8d54095e8e6ff0611891002326837fb08160bae9060eb3a3106114fabc109dfe82d03746a4f20985deeb40984ca51212b3efdad038c7ed4f038c7c77d1e8c49e8e07a075bbc14fc277f0234ae915605468f0fb077e608a5058aecf4407feac0f5092b2350e1274e064b064a5badc07fc66f1617417a39e064724b5f03dfcfacc02fa069c004389d8e6063b719de23927ad0a03ebac3bf0304f884f10d5456a60466259a123e0c22ef1f1a2e61f2b1f38f7b0185bc5561ecd45aef05b9edc7e030fb1e35030f7e86e0458f54fa2d8ea620d01a5100470f0c7d5c001b1af2010186869e9094919d632d78956860438c57140334069b406ffeec001504286e206d91be1f18c9220bb0187913c201879063f1edd5a4c2050bff86401a5be97b050c830960c5940ff702a684e1807f37ef69046f56eba06722ca4a02e7146b2) (by decide +kernel)
abbrev c10_251 : Covered 10 b10 b11 889 251 9 := coverRange (fun j => if j=0 then 0xaddcc1380b399752f17b910cc120725e78a25fd64f6a15272f0bc14eb48e19269a337e40ae17ae700b3b80f7f206fe97c817bb1670a2601127cc15263005d14ea5cbd9269aa0e1c149a3a35014b7a70cb0bb3788870bb71cf0f105f3b50e105b952be0900835c608e29a9680d5f749ff081cb21cf08206773510aaed19510a8e774c299061e042936ae1182459c82150d62ea98b20e3671382d39f33322d3aefd5e0f6f568fa0f6cd340605ee4eb7718776a16b2895cf6012cca8805214196ff96141c8522a036adc7a80368df4ce11e6c23171d545310c0e5233d1920c5fa7362da0815962da17dfc20f159b5fc0f13181080543641db183b94da628b3b85d82ce7f661c13ddfa74213df79506031121131030f23e571d901aa0a10d54939e1ac13e9be136d5b36113a95ee4c070e525f019fc8024a29aeee35c29195b6660c7558e1e012bb0ab9074265e69234abccc8219cd4334045a2587c18a80016a1d156972f01a474a4c00e75359d232d54f2c077df7a2f2136460d0043b9fd6318c5e94ba1dab021e80187243bc1abed5582136a48a7913a77a754070bbb87219f8da6ec29ade9c2c29185e1cf0c7650be4012e37e2f073fff3d9234b334da219b50ffc18ab0987804582393c1d13ee7ed01a57f9aa00e9da913232cced12077a62daf2134c380318c8f2bc8043a213181da97b7200187af92e281e314701234c4ae61252c36012c75322522c77030c00587c59e7054bf606c0c7721f5e0d5f749ff0bfc06ebe0bffbc4240addcc1380ae17ae7009a241d080d62ea98b2895cf6010bb7a8f370bbb5e49d0b399752f0b3b80f7f0e5233d1909bf6e32228b3b85d80aa645b2917b910cc11ac13e9be012bb0ab900e75359d0bb3788871abed558217bb1670a012e37e2f00e9da9130bb71cf0f281e3147015272f0bc14eb48e19105f3b50e15263005d14ea5cbd9105b952be0a3431bfa0900835c608e29a968081cb21cf08206773510aaed19510a8e774c20c5fa73620e3671382ce7f661c1599ff424096e41d66136d5b361074265e69232d54f2c14196ff96136a48a790971f2666073fff3d9232cced12141c8522a1234c4ae605eaa94240f6f568fa036adc7a805e9a23480f6cd34060368df4ce05ee4eb7711e6c23171d545310c1555a034009326efd413a95ee4c234abccc8077df7a2f13ddfa74213a77a75409362033f234b334da077a62daf13df795061252c36010f159b5fc051d8ee9d0311211310f1318108051c87dc1030f23e570543641db1d901aa0a10d54939e070bbb872070e525f0219b50ffc2134c3803070bd06552c7532252045a2587c043b9fd630324dad0718a80016a18c5e94ba0c7558e1e1dab021e801a474a4c0187243bc2c77030c018ab0987818c8f2bc80c7650be404582393c043a213180325616131da97b72001a57f9aa0187af92e0587c59e7054bf606c0c7721f5e105cc4ee103219ecd202e5d9a07105bc07b103201820a02e44888f06993a6df else 0x7195969aa69c10f5be5ecdf974569c10f2455ecdf9abe3b8115a2a7797b2d946ad2555245dbc4deab6ad2551ab5dbc4e224357ea3714) (by decide +kernel)
abbrev c10_260 : Covered 10 b10 b11 889 260 3 := coverRange (fun j => if j=0 then 0x71942f23c71a1156b3719442bee71a0ff5a5001224dde7449b4d7275a3d30bb76f9e88631aba43b037449b4dba7449b4f2d0d6e2e5e853db31e491ac339c12281e379a5744de5ac953d7012ad53d70113a0d7b50fc56c2901ee3600205dbb1ad3b1d5653d7010f2282f8296a1abfa14893b8c7e6253b7fc1c6e1ad1e24b13b8c947331ad0428531ac1972e33b7fae2bc1ad0080a41ac180ebe1abed159077df53cda77df6d70c7801827355d9115e355036ca98c5036b0f5a else if j=1 then 0xdda8116a00c8acb9100c7730180dd5a3f5000e5f959c00e5769150e5efb843010c7253100e5f032c00c76933d0d732758e0de960a1b01050676500caae22300c76933d00e5f032c0e5efb8430dd5a3f500013ec8c3008aa6006011a65f350de03b9ff00c76933d010c7253100e57691500c7730180013ee663008aa49580e396ddbe004ec00c200e5f032c010c7253100e5f959c00c8acb91000a3bcf200468076900f839ead00a7f120c0e5efb84300e57691500e5f959c0dda8116a0008f076c0046e47150100a658b0064359830dd5a3f5000c77301800c8acb910dda8116a00000016f28d5b360528905c3e2361480f3e43070037843261dd6d360b428e435a55310300219308e28840e8fe28c4fa4073613e4a5b35ed4f54d43261e00035832926e42b6fa51b0e51c17854fd30bec428c4ac19a4fc5643de5d26f9458501d076785d522c5d15d485ddee00ef4dfd9282aee8f327f85ea8835f2504dc43070060b432581b4b433e7ca2c42bb5f3750d5f6bfc4502f21d535073595e527f68ed325db050d4b5058f3cbb505a0e3bd77b97312f0108f0f731ac31b3e01ae38c511361480eae35cf8069335ee01c38431d05c8042c3ea1e9281e399061ac3012dd4fd30be91353017ec8432933f1578065adb178018e35b5d5556c951abed2c76502f21d201ae07c58a35fdad8c7434c9d1846ace287b35d91aac6277c63ee37357da05743574ed7de5cede5a393601b42d24fc573dc677c5be09c77c1f886777975635042dd01eac5d82ef7f0353871227507368fcd35555559b77df46fb67802120697820adc4343085596e502f21b754fd30bce65da516fc55cd87c42a779c449ba77dc379d077a066114 else 0x675100c2b5c62ac07e5c62b65af5173e68df5173dc3ae4677bfb2b7797e1c436aac133c75080048796aac12e79508004dc7357ed25c3) (by decide +kernel)
abbrev c10_263 : Covered 10 b10 b11 889 263 5 := coverRange (fun j => if j=0 then 0x6c4ae6f8d6c4af7ed00aee9ad1b6c46b629b0af2dc9500af2cba0d771b8e309771bf664e001dc75337717afdb300220ddce0021a5a890ab1c5c010ac49a03a0021a5a890af2cba0d0af2dc9500aee9ad1b00220ddce001dc75330af2cba0d17eecc9d017fd06c750daf94e186c46b629b6c4af7ed01af7450901ae62e5b40af2dc9500be492d310bf3ea9cb0d50793a16c46b629b6c4ae6f8d003a70a27003a709060aee9ad1b0be4dbbf20bef34bc60d4cec79e6c4af7ed06c4ae6f8d0036e4ae70036e4c080021a5a8916babada816c9ca2730fc9fc8f91c07f5ac61bf299c257717afdb3771bf664e00220ddce0ab1228b10ac019bf67717afdb30c3ed73d3014bc094b014bc082a771b8e309001dc75330ab16143b0abc0cbab771bf664e0c3b244a001480dfe901480e10a771b8e3090000030b00ad168d2a423b1d7983ce3a9a213cdf4f2153ce398b4e4236f0c47423b374e21abed2c5a233dd14e946da238b45ca2fde5b3ce3ad8d230bcdb2f35ca3184de5ca3181821ad45fbb52328b45723ad958c4c423b1d44e55289cadf55288414f552887fee3502e7348281e3ec42232872c9c46ddea0715ca6a6dd03cdf63f993ce3a46f95ca6c10f74f72d14f51abf032a92f543f3123ad597ed94236d6bb3552c429b6552c2dec54909b9f61423ab516f00aa6246747ab83c6a23f6c619e52df19fd66c4254d696d951439e6d97802333502e6fce00a61b4da3b7ffe22252e6700bb23fe3f5156c45fc8086da00b4286d8668c3f34fea073342dd01eb204f0955d022c3474735412eadab7713643c530bcd747077329e1287734a73ae357da057a04ec5399b541a3f9ba22ca6fc167717103d830b89583b773d36b177723938c3 else if j=1 then 0xdde0f6500e1a9f4910dfb648b30e63271bc00bee80e80dea4e3470e2f45bbf0d7b53a590d73dcec81ad637971 else if j=2 then 0x419e77ecb419abb353419e7b925419df570b41993566f4191b653542ba368f842bab744142c34484142bad25a742c35c37542c3f6f76 else if j=3 then 0x719442bd775a3cd66e5ece376bd69c14d1bd60020036e3b7fc1c57779fd67b05d6efff6e5d6f0001a5058dec625058debb63586c7130 else 0x5b3135acb72f61552e5b282c083454a8c6e347b27af2e45427e86b5d263da845d263dc005d4d690924329e66f235f0f9d9035f0f9c14) (by decide +kernel)
abbrev c10_268 : Covered 10 b10 b11 889 268 1 := coverRange (fun _ => 0x9ace62d90b3a3c7e12285ee6662afb50afb22841ac4e2a4edcb551c6d3e920269aab8ee0ae02aec50a0644099224a1b1e22b19358d72ae4702b622288d60c1ca9210ba1bc9ca63f1f8a5b38c1f6c5525f2f9cab60c29e592731165cd4347161fd22682779ed290273e0b8da0e68a40542fc3258f106c4711502e84675c72e0a4cae11cad18ad51c8f1f68b24594961f0e3de888f20e4730dd2e8f5a21029c7a4d04143a4c6762623e3de8273e0b6ca1876ea418288d6bff32ccb317612e8b1f8511ddca983d144ff7f0822288d8332779ed2f21a1f6a5d40e02269db20c6b8ba52e7171ca429e59294113c2afd2c2779ed08026067208e183b2a4a51b5492ef52ce9157592e4f4c3cd1da0ceda722841ae75133e876fe1a0187739273e0b93c00bc9b42b073e7d1cf077bc23bb229ae4fac21e770c6a1a4370c951a07891a30c77512ef1b7b085ce060f68db51275a0de01de2b7f8a0923620651e4a4cf7f260b7b0da01868630c1b5d28b4a1239af330066ab2f7129e6c466b1edfdd64208e8ce02826476216101a517d241b5492cce07415676c2f10fb2a323be1116a2debe143027536d7331a01ea1bc01a56f0971b36a96052f4c9f90f077d2ef482fc325a842e9f5d4761a1f56bbe27179758a0187a88e72895fc8f0060dc275c2308119212e4f4c5601de0eedef20f1becaf26423529401a5c905128b3e16cc2325de20d0649853f42e8b1f9e41dc2fda22212c5149d25e86eb020187e34910e68a40540127546c909b964a3e0120a5b1f0e3de888f09ace62d90ae02aec5288d6bff300c0b1df70a6d3c3fa0e02269db0075c629e0b3a3c7e10a06440991b5492ef500bc9b42b17b8e1936179af78021b7b085ce1b5d28b4a2f9cab60c1b5492cce1b36a96052afb50afb2b19358d729e59273100e5d8ad722841ac4e2895fc8f0165cd434728b3e16cc22288d60c161fd22681ca9210ba2779ed290273e0b8da2fc3258f106c47115020c6b8ba520e4730dd1cad18ad51c8f1f68b2ce915759073e7d1cf0989ee7a72e8f5a210060f68db51239af3302e8b1f85107415676c2f4c9f90f11ffac40c05fa6abd31ddca983d143a4c67603a62a8df060dc275c144ff7f082325de20d273e0b6ca22288d83304c303ca82779ed2f21a1f6a5d4077bc23bb2e7171ca408df0ef261275a0de0066ab2f712e4f4c3cd2f10fb2a3077d2ef4805b60914311bb4336a1da0ceda713c2afd2c2779ed08023081192122841ae750649853f403e1cebd2133e876fe045c6cf5c1a0187739273e0b93c23be1116a2fc325a841de2b7f8a29e6c466b0c77512ef152ad9a000923620652e4f4c56007f173e662e8b1f9e408e8ce02807b5a3df926476216101868630c01a517d242e9f5d47627536d7331de0eedef01a56f0971dc2fda2227179758a0187a88e711dc481a7034ab0ed6032cc2f20212c5149d20f1becaf07a65dde2264235294020c5b01301a5c905125e86eb020187e34910194b01970ce8da888) (by decide +kernel)
abbrev c10_269 : Covered 10 b10 b11 889 269 1 := coverRange (fun _ => 0x170e1df3e23d5236fc22ceca7eb2bde5b1241438769812a72c5faf268b8f3811bc9b9724233e12a261787a57ae2c68295a22268b57452b0ae762d13bf4ec8227200e9aa269aa0e8822060aa3c227ee372f2d9bf167c2d129d5192bf687a632b7b3661e1c4f2e8581bbaa9ed70d61e9f2b23f75c8702178b7a411556d724729b1680da27200e77a19b947ff92459cba001b8e671592ea9d2fc92062fa4de2af35763a29d56a4e81e90657892611b62bf18776c7f91abed0cf92e87b913512c3b46342d41a23071f2ce08792a72c61df106cd557b259ba78f20e4f1aa512328b7d18159a31190213c6b77829184652719f65e746268b8f151243b718e81abed175b2e31b5eaf2ad67573f1fd9b227a1f0a99543293ecf932255cc888a183b2a4ee281e38e5f2e2d693722d7dfce7b12a6425612b0ae785d1e7fe459525f60a4d40fbaabe8d1ad42eb1115e2a56c41699319bf1f025a63e1e4dd673825ce05bf22553e2d162459cb7d028c95e2f6233e150502f9a8447a213d94cf91dacd5b5826fde68b019500f092243c8fb4428cafe9972f657135c2fde1717c2d41a253711891f8932a51c9ebe1054d2e2c0c77c7400281f7185c2f5cb0ff723d52cc462178f274f1d13bbca919c992a8026871cb59245930181281e398c12f65729722fde131ba2d7dfd0ab2b06d3c65112d629ce0ff9a87720c58b05b2281e396912f6572ba22fde173ac2d7de10bb2d41100ae0ef804cfc0e7f601790ed5eb9110d5f68e621716b58950021a8ab90aee9eaca0d61e9f2b170e1df3e1b8e671591abed0cf900ef49cc517cc3d4600e4f1aa510ba07fd531abed175b1787a57ae281e38e5f1ad42eb110aa2450bb28c95e2f622ceca7eb28cafe9972d9bf167c281f7185c0a67ee741281e398c12268b57452d129d519281e396911438769812b0ae762d2bf687a632a72c5faf13bf4ec822b7b3661e27200e9aa1c4f2e8581bbaa9ed7086a1d658097e2d34f2328b7d1823f75c8702e31b5eaf2ea9d2fc92e2d6937215e2a56c41573c746c233e1505008146bc242f657135c12c3b46342f5cb0ff71556d72472f65729722af35763a2d41a23072f6572ba2072283a9b29d56a4e81f2ce087927200e77a1e90657892a72c61df2611b62bf106cd557b259ba78f21699319bf159a311902f9a8447a2ad67573f2fde1717c2d7dfce7b23d52cc461538eb6bc2fde131ba07d99056612a6425612fde173ac1f0a99543268b8f1512b0ae785d293ecf93206769bfe11e7fe4595255cc888a25f60a4d40fbaabe8d2178f274f213d94cf92d7dfd0ab2d41a25372459cb7d02d7de10bb13060761211891f89305a6d5f7c26fde68b02a51c9ebe243c8fb441054d2e2c044d70fa30c77c74002d41100ae2b06d3c6526871cb59245930181112d629ce128bdb55c052db55160ff9a87720c58b05b203d3edca70ef804cfc0e7f601790ed5eb91102f8582af104ab9a7d01a64b2fc029ccc1430187e33a40fb6b82780c772a33d) (by decide +kernel)
abbrev c10_270 : Covered 10 b10 b11 889 270 1 := coverRange (fun _ => 0x419e630cb4199ca4b4419dd05eb4196a27774195e341141914876b42ba3685842bab85a242c3429b642bad03a342c35b59542c3f75c80af2cd1580dfc25b5400cc7946700cd165700dd64d75841914876b4195e3411419dd05eb0aee5e9c500c3d794a0e0499d2f0ddd874cb00c8b85c941914876b4196a27774199ca4b40adeaa24900c3558000dd9dec480dffd031800c7801cd4195e34114196a2777419e630cb0ad757fe60de28076500bfa97ed00c04645a0df860f5f419dd05eb4199ca4b4419e630cb000358fbb42c3f75c842c35b59542c3429b606199e8c912404201d06190a0521107bfd930015d2f5442c3f75c842bad03a342bab85a2123919bf3061263d721100a962b060e377dd000b014c342c35b59542bad03a342ba368580608ef8b010f7a71b906085b28f122ad2c6b0012d426f42c3429b642bab85a242ba3685811027cacc060ff66101231f2926060bd1c5c00042ea2a3b7204684359fe902c42bab84f47181c151b718258ab4718687b1b7185ef6750d73f4ea5170a9e5786a81f8c1777b8f875a5d2aa23df673e85b9c59e7451ff59e849cbf0019a49833b797eed135ac9dcdf42c35b4e7718d6dd447189409ce7189d4b50718e004270d77384e617071d1826a89306d05d26f480477c5ad40d59e35fd246745aff0759ebe20cf0d7976d0516f9582196a858a4a25d3464d175d332ee3a6740e956c72e3b1f6b59eade3f30d5f68ed21700972e45d300589a6a8e2d4955d2641aa36739c1bad59dfc916372dc840f7357d9d4820ae38b4c377a432b6577a4338217797ff33e7797ffb5836a38f8ee4196a26c9358a8b5fd0adc116e1779b8fa4a779b91048779f398cb779f3ac7936aab9c59419dd053d) (by decide +kernel)
lemma c10 : Covered 10 b10 b11 889 0 271 :=
  (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin c10_0 (coverJoin c10_1 c10_6)) (coverJoin (coverJoin c10_8 c10_10) (coverJoin c10_12 c10_14))) (coverJoin (coverJoin c10_18 (coverJoin c10_24 c10_26)) (coverJoin (coverJoin c10_29 c10_33) (coverJoin c10_40 c10_42)))) (coverJoin (coverJoin (coverJoin c10_48 (coverJoin c10_52 c10_54)) (coverJoin (coverJoin c10_56 c10_69) (coverJoin c10_81 c10_109))) (coverJoin (coverJoin (coverJoin c10_130 c10_143) (coverJoin c10_153 c10_154)) (coverJoin (coverJoin c10_158 c10_162) (coverJoin c10_163 c10_164))))) (coverJoin (coverJoin (coverJoin (coverJoin c10_165 (coverJoin c10_167 c10_169)) (coverJoin (coverJoin c10_171 c10_173) (coverJoin c10_176 c10_178))) (coverJoin (coverJoin (coverJoin c10_182 c10_185) (coverJoin c10_187 c10_188)) (coverJoin (coverJoin c10_191 c10_197) (coverJoin c10_209 c10_220)))) (coverJoin (coverJoin (coverJoin c10_222 (coverJoin c10_225 c10_230)) (coverJoin (coverJoin c10_234 c10_236) (coverJoin c10_239 c10_245))) (coverJoin (coverJoin (coverJoin c10_247 c10_250) (coverJoin c10_251 c10_260)) (coverJoin (coverJoin c10_263 c10_268) (coverJoin c10_269 c10_270))))))
abbrev c11_0 : Covered 11 b11 b12 57 0 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_40 : Covered 11 b11 b12 57 40 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_80 : Covered 11 b11 b12 57 80 40 := coverRange (fun j => if j=11 then 0x264052de2141dd7d54bee74371c4cabc1a391c33dd2207274a3fc else if j=12 then 0x78c76f0830df630398baa6b40a5e9b27c163fef0308c4f9c0d90 else if j=13 then 0x1d2a1d92c5545d5a80106fc3c8f55175691c41bf0f4051ad31cd8 else if j=14 then 0x149a4006f3a8d13cada2db54d74ea2c3b4ea8b7d7b16d01e1b25e else if j=15 then 0x2051837c64c9ec6e950e8ad6999327b1bb383a2b5a49b8ec2976c else if j=16 then 0x7cc6aca7933b16b142f708ad2f17cf5da56fc1e400a4d3d9a395 else if j=17 then 0xc02b33542a5331ad5b12514fbca95be0f7ac4761f6acdf5870ca else if j=18 then 0xa68adca8a5fd0ef8157de496b053456cf1d6d8d8b3e2bef245c0 else if j=19 then 0x242860a1e5755ff31768e0f8a0256786c79d0b2ea48bb0f7c2424 else if j=20 then 0x10d57af5029391b0b98bb1269d45e7461db28115b11cd79b208a0 else if j=34 then 0x148cc0216a990179f2c155f6ff89557ff3f27da382394fa2e7839 else if j=35 then 0x1d29cbca2083455b4faa8492f1020d156e22aa124ba7d1ac8e3c4 else if j=36 then 0x1055cef649c8277a6d5b93c310698a41002f028a7136cf5d8b3c9 else if j=37 then 0x149a1cf7732d85373bb2b6eeda8cb51f6352cafa6a9dd01dd506e else if j=38 then 0x104e8d2aab57a687996a688d89c7859f9230f2e5142ecf4f07a55 else 0x14aff4b30a5d0aeddbb12676f42a95ea4e856c2a8a4ecfe783961) (by decide +kernel)
abbrev c11_120 : Covered 11 b11 b12 57 120 40 := coverRange (fun j => if j=13 then 0x234e0c37497764e1ea8baa62a0e5e9b1681e2d8ee7cb202014069 else if j=14 then 0x24289ca00ad9ffc317730b1ee41245b084e92f5b2be7b0f7fe209 else if j=15 then 0x2f0c8bc385eb66fbdabde7fcec04aad349804f9f1ced09568b670 else 0x235386f3146a69ed96735b22a6d23bb00c7100a57c0b20151e8e2) (by decide +kernel)
abbrev c11_160 : Covered 11 b11 b12 57 160 40 := coverRange (fun _ => 0x1f34bf813be545b44172bc203f7231f4264cfc0fc41b9f97188e3) (by decide +kernel)
abbrev c11_200 : Covered 11 b11 b12 57 200 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_240 : Covered 11 b11 b12 57 240 40 := coverRange (fun j => if j=15 then 0x14b521d32a93635afe515538f711df176ae280fe863f4ff7e4bf6 else if j=16 then 0x4e07af0fe0e9f08af4b29e9bd183a7c23a12ca7a6d7de838201f else if j=17 then 0x97d41a345db25b7f1a352382c2e94095b8403afa478df4334968 else if j=18 then 0xc62ee8ee98fb2e073a351b0136e93f8586eb4ff8839d66aa01dd else if j=19 then 0x2ef5b5f92d543a84b8aa3ddf7f1550ea11fea8f77ddf80af05025 else if j=31 then 0x1aa5a0653bc4e997e61c22c4d1af13a65eb4708b13631e2ca4364 else if j=32 then 0x6aa57f4845ce8a10d67dec316235a1a5934bc2e8a06b3dba8010 else if j=33 then 0x1669428c05ea9682c513cdb81fd7aa5a0bf84f36e0629d695397a else 0x7cc6accd3d7e758061e3211ad913e76f3b0b7bbf7d7cd3d9a3e0) (by decide +kernel)
abbrev c11_280 : Covered 11 b11 b12 57 280 40 := coverRange (fun j => if j=7 then 0xb1d070e4c59c7dbe66559c7d6364cf772c4bb0759f2350c749f1 else if j=8 then 0x1d4733a38d86c87a3965b624fb36588317655187ab1cd17102df1 else if j=9 then 0x22590428129387fd52b21926bc4ca1665f8a8110d7690f4c10955 else if j=10 then 0x149ae2d35a55ec3becbe01e2e1c4ae10083b059dfb76501f60beb else if j=11 then 0x2ba978d6b372bd01035ecace75cdcb6e6cc17b1becc0a162c70d6 else if j=12 then 0x1b600d264096fb3c777dfea1ab89e99635f2f191ff3baf0b31c48 else if j=13 then 0xc739c0a7cf5a5cadf14082befb7b1a885f505437aefd68bfb14f else if j=14 then 0x1b6310a70a0896dbe0ae1d50cf265a7959e6763b69672f117ee91 else if j=22 then 0x1f8b8785389e074216bd460089e2781d093ef518020b27f873817 else if j=23 then 0x2ef5b4013303c409c86074219faff171b275fe62c63400af01126 else 0x2ec96c0a157596e78780fd2df22e375c93850b4a1ec3805671242) (by decide +kernel)
abbrev c11_320 : Covered 11 b11 b12 57 320 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_360 : Covered 11 b11 b12 57 360 40 := coverRange (fun j => if j=19 then 0x2ef4738a433ac8b0281a475e6b2ceaaa0ff4692c8bf900ac80248 else if j=20 then 0x1d3f5c1813a54438efa2dae6bf2ea2b5f1e68d69d1b7d16153c82 else if j=34 then 0xe15b81b43cf9da2f47e25362609fea4b480b396fcb05ffa46b68 else if j=35 then 0xe2bd76fb33ffbeae671cf9939d0271e41b86bc622ffe026855f6 else if j=36 then 0x1e9e551cd2c627a7ff74c76e88b460dad654aa25b31396b5afaea else if j=37 then 0x1a7c85ed034c3fb6298cccc82ac8105ef418af8e0fb49627c60eb else if j=38 then 0x14beea0a61c8899ff16402a1e8b43347cb1521e995a4d00d9254c else 0xb6abbd881f4545f7e8b82193885e4a83b11f07fdd1f3d5c84e1c) (by decide +kernel)
abbrev c11_400 : Covered 11 b11 b12 57 400 40 := coverRange (fun j => if j=0 then 0x846002283c74cfe513e614a8fcf7e982dc071c9eef0d5e55ba50 else if j=1 then 0x2fad371e6b5d6b791c40b336c9d1b86b7438f5996a951311bcecd else if j=6 then 0x9785055512f113d25c001e931c70c87863af9ce2912df3951faa else if j=7 then 0x15260b4a3acbeea73e4b49bd4c783e76958ceaadd44d5887a8d47 else if j=8 then 0x202065e9045b49df6fc22b663da9702ddbb4bbc1caa8b88a487d0 else if j=9 then 0x83ab0cbec9e2ad41d93c55a83308723086610e4610ed5cebcf7d else if j=14 then 0x16db16d642d91306214bb54fffcb63d058192ee4cd6ca60196f80 else if j=15 then 0x1494a26fc4857ce80372b28fb2f230da445d87fb20f1d012dff78 else if j=16 then 0x2ece447af2df22f1ac4b07f27c58363d3b8931eed99200602205e else if j=18 then 0x2a8f02e7692b90832e51328b9b11dab53922f80dcc170810120ed else if j=19 then 0x20399b5f2bedc3db507e017787a9e9ef95393dbeffb838d29e595 else if j=20 then 0xbff71be9996a17d9e3f0696d40f956627fab876d6cf4def0c235 else if j=23 then 0xe2bc45f39c583cbbd71e2585b102982ac23013899dee0265f3e7 else if j=24 then 0x104df1ddfde1e1bac9b137af9d0a981163a04adc7c64cf4dd10bf else if j=35 then 0x10622ab151c8176bc8b2192549aca1663137028269e44efffb9e6 else if j=36 then 0x20569bd1118dfb8a21acf5c9b9463588772ab423dd10b8f89fdee else if j=37 then 0x2ef379481e04592651810759a20e2ed68d50e3b5df2880aa8ba03 else 0x14bfb0f6658940e8f3a35233ffce9408d5f952c3e279d00f202cc) (by decide +kernel)
abbrev c11_440 : Covered 11 b11 b12 57 440 40 := coverRange (fun j => if j=31 then 0x1e3b4a5a3bc996b08b1e022e58713c500ca072ee78020e3ca7467 else if j=32 then 0xfe741c311fce735e18bd5491705ebd8b5d232ac5c69c655836cb else if j=33 then 0x85788fb9bdf191fa17c936d25a7e005ec7cfb70b4cbd6086d573 else if j=35 then 0x1c744f89938e7ccb1471d13e3290273c559204e3c8da409cf1502 else 0x241fde2ceb12655581908941afac4992dc76422555f0b1288681d) (by decide +kernel)
abbrev c11_480 : Covered 11 b11 b12 57 480 40 := coverRange (fun j => if j=4 then 0xc8792d469c868df827ddfa86ee9f2dbf2dd21d9301556b3e8a8d else 0xc360f67b32154d9bf60e1f465eff780373e84c63ddfce5c71836) (by decide +kernel)
abbrev c11_520 : Covered 11 b11 b12 57 520 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_560 : Covered 11 b11 b12 57 560 40 := coverRange (fun j => if j=15 then 0x14b5a85fc9c8180c1060e1c5dc4ff77a660b0282ba084ff8d8fe0 else if j=28 then 0x38cfc15fb58dd08866a6e945207866077b0f38061564c7353886 else 0x2fb5283fb421c8c1d88439183bf278ab4f7e4f1569ec13219f2f6) (by decide +kernel)
abbrev c11_600 : Covered 11 b11 b12 57 600 40 := coverRange (fun _ => 0) (by decide +kernel)
abbrev c11_640 : Covered 11 b11 b12 57 640 40 := coverRange (fun j => if j=27 then 0x84f53575373f124fe5eece9ebedcfc494dd7bb3a79355f8020ea else if j=35 then 0x2eeca09b556be4457f323302a8d5af911518c8cc0abf809cda46a else if j=36 then 0xf9513b4f8960878ac38f5be8ef8126d71def1189d563dfc82e36 else if j=38 then 0x22cbc668aa1e3ecbc38ce60222c7fb01b532bea0bae1975bfadfb else 0x22dd2795249e03603193c06c86f085fb841e10bf6e809771965a4) (by decide +kernel)
abbrev c11_680 : Covered 11 b11 b12 57 680 40 := coverRange (fun j => if j=0 then 0x8581be41d0e112596a1c33d140c70156a818dfe4bcb560993283 else if j=9 then 0x24f01b21025a93e3bdc1fc73dec96a4f8fdb07f1cf5ec217ee0f0 else if j=10 then 0x24f1569ea49e2ad3e993c55afd70872317ae10e460f4c21c8c1d4 else if j=11 then 0x1ee77bcf33dce7f5427d28742bc9dd9d16c8f7e0f7171efc97df4 else if j=17 then 0x2ee2c5857553e0372c10601f5e754f80dbcc41807d960089241ae else if j=19 then 0x1e7b97aafcc8f9555699135bf11323e5563e644d6fe0967035b61 else if j=20 then 0x3e1f19cd832f711ebb2f7550d76a21718d4fbb268f5db8a5239 else if j=21 then 0x15befdea8c9796319db1cfd4a844ec2e963cdebbeedd67e4ebd else if j=22 then 0x40433695a1d87eead42d30e9935d66c7b26be454c56d5165a92b else if j=26 then 0x24db4477c49e2ad3dc93c55afd90872317b210e460ee42027cd58 else if j=30 then 0x4c18781c36c920b06baf6c5135760c53cad78a3f25b5e459b238 else if j=31 then 0x1f06952d93c99a3d7dbb477a3e375c337fb872fdb34e9f3acc322 else if j=34 then 0x418fd424a98b3521ba0f846942c6aeb9aa67d7c6e4dd53fee449 else 0x15bee86cd8fa1a671fb4ea16335f8634447f61f7405d67e4c0d) (by decide +kernel)
abbrev c11_720 : Covered 11 b11 b12 57 720 40 := coverRange (fun j => if j=0 then 0x2ee8816b2dd9c67e431042ab4bf54bd2597c030007a180949be65 else if j=1 then 0x2f60ac956d647f9ecfbbbdd442175dd699308774f46789fecd0ad else if j=2 then 0x84f6c9ad9f5c8867b3eb942e86f780694e5ef000a38d5f83495b else if j=3 then 0x2c84e556a5dbf47a51bb7e88d5376fc277caedf8452d3282d0cd4 else if j=4 then 0x208fdbb5018f41189ea44862c8280db859497ac7cc5d7d86a76 else if j=7 then 0x74870f5c0e911e0261eacc15ed151a26815e6659e213ccc75f38 else if j=23 then 0x2ef2848d5301aacd51a1c202908c6fee1a11fc1e91d080a8a22aa else if j=24 then 0x308adf46892ed0593eafac94e0c87987f41af9adb71f25c0c2dd1 else if j=25 then 0x14e840ffd2a044a1dea1c0d5a98c6fc87d32c1fee2ef580c143fa else if j=36 then 0x234e0c387adaf5b32561effc41f2144e501d2fd6113aa0201408f else if j=37 then 0x22f61ca3098c7af01c6bed0b91c9a355825ab363900e17b0aa47b else 0x24285c74c36c90f6785e28ed68cdb243da7978a3b59030f7ca9b0) (by decide +kernel)
abbrev c11_760 : Covered 11 b11 b12 57 760 40 := coverRange (fun j => if j=7 then 0x41057e2b89a5ce5b7c09c311fe71fd083fef342d3dbd52ea3857 else if j=20 then 0x179fe7a99301af2f836de947a48bcff3d511fc257ff1b6f4a3d12 else if j=21 then 0x1e8f65898bfd8b4c497fb16a07ac1cffe015839ffa08969672841 else if j=22 then 0x106341cd749db321945e8ef60b4dbf8e9e2a10973fd54f068bd4c else if j=23 then 0xc248868c3cfe473d05154c0ad71df0effa4b3b9ca264e39598ec else if j=25 then 0x7038654fa934b8e5dbefdf44c24cd92358680f29feebc429b683 else if j=32 then 0xc8705a4397b7ca4bf8b3adef2e5d8784ede2fa5d9d7d6b2ce487 else 0x10dbefda321950dc25befd6ab2a4cd810256bc29c312d7a80a546) (by decide +kernel)
abbrev c11_800 : Covered 11 b11 b12 57 800 40 := coverRange (fun j => if j=2 then 0x3f00b1a1a88812ed8504086d4b1bca438163adc335cd4ee09f43 else if j=10 then 0xf618c3171345e33c9268bc65986be9ee414d7d3dcc835e0e0d45 else if j=16 then 0xf12c263895af368df9c1ac4300629d31801a404188fb5434eeb2 else if j=18 then 0x14bf8de5e5f7f07933b21927f52ca16686a499b2b219d00eda0bc else if j=23 then 0x2ef5b021f4f51ac041a12465faac83ae375504fdf5a080aef953e else if j=27 then 0x2ec96c0b1575976e8a7f34f39c2c160c1e050b4a6245005671262 else if j=28 then 0x159f4503148c6c1962918d7f321b48c9e64369194cdd67a57a0 else if j=29 then 0x2b23fd25856460a4b1bbc423aa9762ce25cc8765775890ee9eeb0 else if j=31 then 0x4d7d10be09c19cbed0105d220f76fd4001ef42146f6de722e37c else if j=32 then 0xc076ba39b6e0855488bd98ae525ec70b93d796193d64e8916cf3 else if j=33 then 0x994f61c23e50a9c0b0e5c4331f321df2e34fbfb0665df729d884 else if j=34 then 0xe3f010acc5f4d632b4ab97672582c6dba48bdbf2a1de04cd8959 else if j=36 then 0xf1c8166609fc1b2d4bd6da6dfe27d11d3fef5f53a6a3556cc9b5 else 0x12cbe4da7159b60be078bb7100c388897c81a36e174860ecc564e) (by decide +kernel)
abbrev c11_840 : Covered 11 b11 b12 57 840 40 := coverRange (fun j => if j=4 then 0x23654e740a62473b7b5c33443a8999538d316e2a9f599fe1d7901 else if j=11 then 0x1eecbbc8dbdcdf931d9d3088d10607813820f7dcba379f070fce9 else if j=33 then 0x15a0f01bc73d840d89d9c433e3bef9041c71b50976dd67a8d03 else 0x2f9870a7eae072938213519be2579ad684493294c98d12e82fffd) (by decide +kernel)
abbrev c11_880 : Covered 11 b11 b12 57 880 9 := coverRange (fun j => if j=1 then 0x2c894c7ce32d853f660e8700a2f32736fc66cafa6eb3328b9f19c else if j=5 then 0x240bfc2bc37243fa04ab47308664128f38cd7c2cac3a313bf0078 else 0x2eea1d72adebff0feb7c82fdaa47c80ddd784feb26f5dd566d2c1) (by decide +kernel)
lemma c11 : Covered 11 b11 b12 57 0 889 :=
  (coverJoin (coverJoin (coverJoin (coverJoin c11_0 c11_40) (coverJoin c11_80 (coverJoin c11_120 c11_160))) (coverJoin (coverJoin c11_200 (coverJoin c11_240 c11_280)) (coverJoin c11_320 (coverJoin c11_360 c11_400)))) (coverJoin (coverJoin (coverJoin c11_440 (coverJoin c11_480 c11_520)) (coverJoin c11_560 (coverJoin c11_600 c11_640))) (coverJoin (coverJoin c11_680 (coverJoin c11_720 c11_760)) (coverJoin c11_800 (coverJoin c11_840 c11_880)))))
lemma l4 : Complete 4 b4 1 := start _ (by decide +kernel)
lemma l5 : Complete 5 b5 1 := extend (by decide) l4 a4 c4
lemma l6 : Complete 6 b6 3 := extend (by decide) l5 a5 c5
lemma l7 : Complete 7 b7 5 := extend (by decide) l6 a6 c6
lemma l8 : Complete 8 b8 18 := extend (by decide) l7 a7 c7
lemma l9 : Complete 9 b9 56 := extend (by decide) l8 a8 c8
lemma l10 : Complete 10 b10 271 := extend (by decide) l9 a9 c9
lemma l11 : Complete 11 b11 889 := extend (by decide) l10 a10 c10
lemma l12 : Complete 12 b12 57 := extend (by decide) l11 a11 c11
end OMA.P_mo_42187_R1_H2.Cover

open OMA.P_mo_42187_R1_H2 OMA.P_mo_42187_R1_H2.Cover

theorem OMA.solution : OMA.R_mo_42187_R1.H2 := by
  intro n G hi h mi np pr
  by_cases s : n ≤ 7
  · exact through_seven n G s h mi np pr
  have lo : 8 ≤ n := by omega
  interval_cases n
  · exact ruled (by decide) (by decide) l8 a8 G h mi np
  · exact ruled (by decide) (by decide) l9 a9 G h mi np
  · exact ruled (by decide) (by decide) l10 a10 G h mi np
  · exact ruled (by decide) (by decide) l11 a11 G h mi np
  · exact ruled (by decide) (by decide) l12 a12 G h mi np
