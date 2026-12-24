import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2

/-
# The pentagon cover case of the Erdős–Gyárfás conjecture

FiveCover.pentagon_cover proves a stronger statement than H3.
Every nonempty finite cubic graph in which each vertex lies on a
pentagon contains a cycle of length a power of two, at least four.
There is no girth or transitivity hypothesis.

* Exclude squares and octagons. At a triangle, pentagon coverage forces
  the three arms to have a common neighbor (Arms.hub). This seven-vertex
  piece has three ports and no pentagon can leave it (Piece.closed).
  Elsewhere, the overlap classification gives two more shapes, a single
  pentagon and a seven-vertex union of two pentagons, each with five
  ports. Regular.shape_of_cluster and Regular.pave partition the graph.
* Net.win handles any finite nonempty network of the three shapes.
  Follow external edges, choosing turns with a five-state counter.
  The inequalities in Runs.totals guarantee that on a long return
  one can vary the route to hit a dyadic length (spectrum). For short
  returns the remaining obstructions are classified by Fault.
  Two simultaneously obstructed exits force a cycle through the
  intervening blocks (sameBlock, shortcut). Thus a counterexample
  would admit tracks through arbitrarily many distinct blocks.

The single-pentagon routing idea is related to the AAB proposal in
team note #2409042. The mixed-block counter and return analysis here
use a different schedule, even on single pentagons.
-/
-- uses note #2409042

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/Erdos64.erdos_64.R4.H2.R1.H2.R1.H1.lean#L859-L1171 (via LTS Wiki)
/-
Original structural argument for the pentagon branch.
The list-to-cycle constructor is reused from reductions/Erdos64.erdos_64.R4.lean,
merged main commit eba74e19d7fcf238501c202d304e3f7bc3ea3435, licensed Apache-2.0.
-/

namespace PentagonStructure

open SimpleGraph Finset Function
open scoped Classical

lemma neighbors_complete {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b c x : V} (degree : G.degree v = 3)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (vx : G.Adj v x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have sub : ({a,b,c} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset ..).mpr (by assumption)
  have eq : ({a,b,c} : Finset V) = G.neighborFinset v :=
    eq_of_subset_of_card_le sub (by simp [G.card_neighborFinset_eq_degree, degree, ab, ac, bc])
  have mem : x ∈ ({a,b,c} : Finset V) := eq ▸ (G.mem_neighborFinset ..).mpr vx
  simpa only [mem_insert,mem_singleton] using mem

lemma ring_step {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+1)) :=
  c.toHom.map_adj (by decide +revert)

lemma ring_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+4)) :=
  c.toHom.map_adj (by decide +revert)

lemma cycle_of_ring {V : Type} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

lemma common_unique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (pair : ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (ab : a ≠ b)
    (ax : G.Adj a x) (bx : G.Adj b x) (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  apply card_le_one_iff.mp (pair a b ab)
  · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ax, (G.mem_neighborFinset ..).mpr bx⟩
  · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ay, (G.mem_neighborFinset ..).mpr by'⟩

structure Collar {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) where
  w : Fin 5 ↪ V
  apart : ∀ i j, c i ≠ w j
  adj : ∀ i, G.Adj (c i) (w i)
  unique : ∀ i j : Fin 5, G.Adj (w i) (w (i+2)) → G.Adj (w j) (w (j+2)) → i=j

lemma collar_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3) {c : (cycleGraph 5).Copy G} (W : Collar c)
    (i : Fin 5) {x : V} (h : G.Adj (c i) x) :
    x=c (i+1) ∨ x=c (i+4) ∨ x=W.w i := by
  exact neighbors_complete (degree _) (ring_step c i) (ring_prev c i) (W.adj i)
    (c.injective.ne ((show ∀ i : Fin 5, i+1 ≠ i+4 by decide) i)) (W.apart _ _) (W.apart _ _) h

lemma spoke_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3) {c : (cycleGraph 5).Copy G} (W : Collar c)
    {i j : Fin 5} (h : G.Adj (W.w i) (c j)) : j=i := by
  rcases collar_neighbors degree W j h.symm with h|h|h
  · exact (W.apart _ _ h.symm).elim
  · exact (W.apart _ _ h.symm).elim
  · exact (W.w.injective h).symm

lemma range_five {V : Type} (f : Fin 5 → V) :
    Set.range f = {f 0,f 1,f 2,f 3,f 4} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

def partner {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (w : Fin 5 ↪ V) (i : Fin 5) : Set V :=
  {c i,c (i+1),c (i+2),w i,w (i+2)}

lemma oriented_overlap {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    (no8 : ¬cycleGraph 8 ⊑ G) {c d : (cycleGraph 5).Copy G} (W : Collar c)
    (h0 : d 0=c 0) (h1 : d 1=c 1) :
    Set.range d=Set.range c ∨
      ∃ i : Fin 5, G.Adj (W.w i) (W.w (i+2)) ∧ Set.range d=partner c W.w i := by
  have h2 : d 2=c 2 ∨ d 2=W.w 1 := by
    have hd := ring_step d 1
    rw [h1] at hd
    rcases collar_neighbors degree W 1 hd with h|h|h
    · exact Or.inl h
    · have he : (2 : Fin 5)=0 := d.injective (h.trans h0.symm)
      contradiction
    · exact Or.inr h
  have h4 : d 4=c 4 ∨ d 4=W.w 0 := by
    have hd := ring_prev d 0
    rw [h0] at hd
    rcases collar_neighbors degree W 0 hd with h|h|h
    · have he : (4 : Fin 5)=1 := d.injective (h.trans h1.symm)
      contradiction
    · exact Or.inl h
    · exact Or.inr h
  rcases h2 with h2|h2 <;> rcases h4 with h4|h4
  · have h3 : d 3=c 3 := by
      have hd := ring_step d 2
      rw [h2] at hd
      rcases collar_neighbors degree W 2 hd with h|h|h
      · exact h
      · have he : (3 : Fin 5)=1 := d.injective (h.trans h1.symm)
        contradiction
      · change d 3 = W.w 2 at h
        have he : (4 : Fin 5)=2 := spoke_only degree W (by simpa [h,h4] using ring_step d 3)
        contradiction
    left
    simp only [range_five, h0,h1,h2,h3,h4]
  · have h3 : d 3=W.w 2 := by
      have hd := ring_step d 2
      rw [h2] at hd
      rcases collar_neighbors degree W 2 hd with h|h|h
      · change d 3 = c 3 at h
        have he : (3 : Fin 5)=0 := spoke_only degree W (by simpa [h,h4] using (ring_step d 3).symm)
        contradiction
      · have he : (3 : Fin 5)=1 := d.injective (h.trans h1.symm)
        contradiction
      · exact h
    right
    refine ⟨0,?_,?_⟩
    · simpa [h3,h4] using (ring_step d 3).symm
    · ext x
      simp only [range_five, h0,h1,h2,h3,h4, partner, Set.mem_insert_iff, Set.mem_singleton_iff]
      norm_num
      tauto
  · have h3 : d 3=W.w 4 := by
      have hd : G.Adj (d 4) (d 3) := (ring_step d 3).symm
      rw [h4] at hd
      rcases collar_neighbors degree W 4 hd with h|h|h
      · have he : (3 : Fin 5)=0 := d.injective (h.trans h0.symm)
        contradiction
      · have he : (3 : Fin 5)=1 := spoke_only degree W (by simpa [h,h2] using ring_step d 2)
        contradiction
      · exact h
    right
    refine ⟨4,?_,?_⟩
    · simpa [h2,h3] using (ring_step d 2).symm
    · ext x
      simp only [range_five, h0,h1,h2,h3,h4, partner, Set.mem_insert_iff, Set.mem_singleton_iff]

      tauto
  · exfalso
    have hc : ∀ i : Fin 5, d 3≠c i := by
      intro i hi
      have e0 : i=0 := spoke_only degree W (by simpa [hi,h4] using (ring_step d 3).symm)
      have e1 : i=1 := spoke_only degree W (by simpa [hi,h2] using ring_step d 2)
      have : (0 : Fin 5)=1 := e0.symm.trans e1
      contradiction
    have hw0 : d 3≠W.w 0 := by
      intro h
      have he : (3 : Fin 5)=4 := d.injective (h.trans h4.symm)
      contradiction
    have hw1 : d 3≠W.w 1 := by
      intro h
      have he : (3 : Fin 5)=2 := d.injective (h.trans h2.symm)
      contradiction
    apply no8
    apply cycle_of_ring G [d 3,W.w 0,c 0,c 4,c 3,c 2,c 1,W.w 1] (by simp)
    · simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,
        not_false_eq_true,List.nodup_nil,and_true]
      repeat' constructor
      all_goals first
        | exact hc _
        | exact hw0
        | exact hw1
        | exact W.apart _ _
        | exact (W.apart _ _).symm
        | exact c.injective.ne (by decide)
        | exact W.w.injective.ne (by decide)
    · have a := ring_prev c 0
      have b : G.Adj (c 4) (c 3) := (ring_step c 3).symm
      have e : G.Adj (c 3) (c 2) := (ring_step c 2).symm
      have f : G.Adj (c 2) (c 1) := (ring_step c 1).symm
      norm_num at a b e f
      have z : G.Adj (d 3) (W.w 0) := by simpa [h4] using ring_step d 3
      simp [z,(W.adj 0).symm,a,b,e,f,W.adj 1]
    · intro h
      simpa [h2] using ring_step d 2

def reindex {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (i : Fin 5) (rev : Bool) : (cycleGraph 5).Copy G :=
  ⟨⟨fun j => c (if rev then i-j else i+j), fun {a b} h => c.toHom.map_adj
    ((show ∀ (i a b : Fin 5) (rev : Bool), (cycleGraph 5).Adj a b →
      (cycleGraph 5).Adj (if rev then i-a else i+a) (if rev then i-b else i+b) by decide)
        i a b rev h)⟩,
    fun {a b} h => (show ∀ (i : Fin 5) (rev : Bool),
      Injective (fun j : Fin 5 => if rev then i-j else i+j) by decide) i rev (c.injective h)⟩

lemma range_reindex {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (i : Fin 5) (rev : Bool) : Set.range (reindex c i rev) = Set.range c := by
  have onto : Surjective (fun j : Fin 5 => if rev then i-j else i+j) :=
    (show ∀ (i : Fin 5) (rev : Bool),
      Surjective (fun j : Fin 5 => if rev then i-j else i+j) by decide) i rev
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨if rev then i-j else i+j,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := onto j
    exact ⟨k,congrArg c hk⟩

def Collar.rotate {V : Type} {G : SimpleGraph V} {c : (cycleGraph 5).Copy G}
    (W : Collar c) (i : Fin 5) : Collar (reindex c i false) where
  w := ⟨fun j => W.w (i+j), fun {_ _} h => add_left_cancel (W.w.injective h)⟩
  apart := fun _ _ => W.apart _ _
  adj := fun j => W.adj (i+j)
  unique := by
    intro a b ha hb
    change G.Adj (W.w (i+a)) (W.w (i+(a+2))) at ha
    change G.Adj (W.w (i+b)) (W.w (i+(b+2))) at hb
    apply add_left_cancel (a := i)
    exact W.unique (i+a) (i+b) (by simpa only [add_assoc] using ha)
      (by simpa only [add_assoc] using hb)

lemma shared_oriented_edge {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    {c d : (cycleGraph 5).Copy G} (W : Collar c) (meet : ∃ i j, c i=d j) :
    ∃ (i j : Fin 5) (rev : Bool),
      reindex d j rev 0=reindex c i false 0 ∧
      reindex d j rev 1=reindex c i false 1 := by
  obtain ⟨i,j,hij⟩ := meet
  have hn : G.Adj (c i) (d (j+1)) := by simpa only [hij] using ring_step d j
  have hp : G.Adj (c i) (d (j+4)) := by simpa only [hij] using ring_prev d j
  have back : ∀ i : Fin 5, i+4+1=i := by decide
  have prev : ∀ i : Fin 5, i-1=i+4 := by decide
  rcases collar_neighbors degree W i hn with hn|hn|hn
  · refine ⟨i,j,false,?_,?_⟩
    · simpa [reindex] using hij.symm
    · exact hn
  · refine ⟨i+4,j+1,true,?_,?_⟩
    · simpa [reindex] using hn
    · simpa [reindex,back] using hij.symm
  · rcases collar_neighbors degree W i hp with hp|hp|hp
    · refine ⟨i,j,true,?_,?_⟩
      · simpa [reindex] using hij.symm
      · change d (j-1)=c (i+1)
        rw [prev]
        exact hp
    · refine ⟨i+4,j+4,false,?_,?_⟩
      · simpa [reindex] using hp
      · simpa [reindex,back] using hij.symm
    · have he := d.injective (hn.trans hp.symm)
      exact ((show ∀ j : Fin 5, j+1≠j+4 by decide) j he).elim

lemma overlap_classification {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    (no8 : ¬cycleGraph 8 ⊑ G) {c d : (cycleGraph 5).Copy G}
    (W : Collar c) (meet : ∃ i j, c i=d j) :
    Set.range d=Set.range c ∨
      ∃ i : Fin 5, G.Adj (W.w i) (W.w (i+2)) ∧ Set.range d=partner c W.w i := by
  obtain ⟨i,j,rev,h0,h1⟩ := shared_oriented_edge degree W meet
  rcases oriented_overlap degree no8 (W.rotate i) h0 h1 with same|⟨k,hk,heq⟩
  · left
    simpa only [range_reindex] using same
  · right
    refine ⟨i+k,?_,?_⟩
    · change G.Adj (W.w (i+k)) (W.w (i+(k+2))) at hk
      simpa only [add_assoc] using hk
    · rw [range_reindex] at heq
      rw [heq]
      change {c (i+k),c (i+(k+1)),c (i+(k+2)),W.w (i+k),W.w (i+(k+2))} =
        {c (i+k),c (i+k+1),c (i+k+2),W.w (i+k),W.w (i+k+2)}
      simp only [add_assoc]

end PentagonStructure

namespace FiveCover
open SimpleGraph Function Fin.NatCast

variable {V I : Type} {G : SimpleGraph V}

/- A and B are the short and long pentagon turns. X joins any two ports of a three-port piece or goes between the
middle and a side of a pair, E along one arm. C and D are used for closing. -/
abbrev Turn := Fin 6
def A : Turn := 0
def B : Turn := 1
def X : Turn := 2
def E : Turn := 3
def C : Turn := 4
def D : Turn := 5

def lengths (t : Turn) : List ℕ :=
  if t = A then [2,5] else if t = B then [3,4] else if t = X then [3,4,6,7]
  else if t = E then [2,5,6] else if t = C then [3,5,6] else [4,5,7]

abbrev State := Fin 5

/-- A counter for consecutive short turns. A paired block resets it to
one, except that an E turn may take it from zero to one or three to four. -/
def legal (s : State) (t : Turn) : Prop :=
  (t = A ∧ s.val < 3) ∨ (t = B ∧ 3 ≤ s.val) ∨ t = X ∨ (t = E ∧ (s = 0 ∨ s = 3))

def update (s : State) (t : Turn) : State :=
  if t = B then 0 else if t = X then 1 else s+1

def da (t : Turn) : ℕ := if t = A ∨ t = E then 1 else 0
def db (t : Turn) : ℕ := if t = B then 1 else 0
def dx (t : Turn) : ℕ := if t = X then 1 else 0
def de (t : Turn) : ℕ := if t = E then 1 else 0

def Pay (a b x e L : ℕ) : Prop :=
  ∃ i j k : ℕ, k ≤ 1 ∧ k ≤ e ∧ i+k ≤ a+x ∧ j ≤ b+x ∧ L = 2*a+3*b+3*x+3*i+j+4*k

def Bad (a b x e : ℕ) (q : Turn) : Prop :=
  (a = 1 ∧ b+x = 0 ∧ q = D) ∨
  (a = 2 ∧ b+x+e = 0 ∧ q = A) ∨
  (a = 0 ∧ b = 1 ∧ x = 1 ∧ q = B) ∨
  (a = 3 ∧ b+x+e = 0 ∧ q = C) ∨
  (a = 3 ∧ b+x = 1 ∧ e = 0 ∧ q = A)

def Hit (a b x e : ℕ) (q : Turn) : Prop :=
  ∃ L m k : ℕ, Pay a b x e L ∧ m ∈ lengths q ∧ 2 ≤ k ∧ L+m = 2^k

lemma pay_add {a b x e L : ℕ} {s : State} {t : Turn} (h : legal s t)
    (hp : Pay (a + da t) (b + db t) (x + dx t) (e + de t) L) (ea : e ≤ a) :
    ∃ m l : ℕ, m ∈ lengths t ∧ Pay a b x e l ∧ L = m+l := by
  obtain ⟨i,j,k,hk,he,hi,hj,hL⟩ := hp
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|rfl|⟨rfl,_⟩ <;>
    simp only [da,db,dx,de,A,B,X,E] at hi hj he hL
  · simp +decide at hi hj he hL
    by_cases f : i+k ≤ a+x
    · exact ⟨2,_,by decide,⟨i,j,k,hk,by omega,f,by omega,rfl⟩,by omega⟩
    · exact ⟨5,_,by decide,⟨i-1,j,k,hk,by omega,by omega,by omega,rfl⟩,by omega⟩
  · simp +decide at hi hj he hL
    by_cases f : j ≤ b+x
    · exact ⟨3,_,by decide,⟨i,j,k,hk,by omega,by omega,f,rfl⟩,by omega⟩
    · exact ⟨4,_,by decide,⟨i,j-1,k,hk,by omega,by omega,by omega,rfl⟩,by omega⟩
  · simp +decide at hi hj he hL
    by_cases f : i+k ≤ a+x
    · by_cases g : j ≤ b+x
      · exact ⟨3,_,by decide,⟨i,j,k,hk,by omega,f,g,rfl⟩,by omega⟩
      · exact ⟨4,_,by decide,⟨i,j-1,k,hk,by omega,f,by omega,rfl⟩,by omega⟩
    · by_cases g : j ≤ b+x
      · exact ⟨6,_,by decide,⟨i-1,j,k,hk,by omega,by omega,g,rfl⟩,by omega⟩
      · exact ⟨7,_,by decide,⟨i-1,j-1,k,hk,by omega,by omega,by omega,rfl⟩,by omega⟩
  · simp +decide at hi hj he hL
    by_cases g : k = 1
    · exact ⟨6,_,by decide,⟨i,j,0,by omega,by omega,by omega,by omega,rfl⟩,by omega⟩
    by_cases f : i ≤ a+x
    · exact ⟨2,_,by decide,⟨i,j,k,hk,by omega,by omega,by omega,rfl⟩,by omega⟩
    · exact ⟨5,_,by decide,⟨i-1,j,k,hk,by omega,by omega,by omega,rfl⟩,by omega⟩

/- For a short segment test at most two choices of the extra E gain.
After k is fixed, take as many increments of three as possible. -/
def testCost (a b x e q r k : ℕ) : Prop :=
  let base := 2*a + 3*b + 3*x + q + 4*k
  let i := min (a+x-k) ((2^r - base)/3)
  let j := 2^r - base - 3*i
  k ≤ e ∧ i+k ≤ a+x ∧ j ≤ b+x ∧ base+3*i+j = 2^r

instance (a b x e q r k : ℕ) : Decidable (testCost a b x e q r k) := by
  unfold testCost
  dsimp only
  infer_instance

instance (a b x e : ℕ) (q : Turn) : Decidable (Bad a b x e q) := by
  unfold Bad
  infer_instance

set_option maxHeartbeats 4000000 in
lemma small : ∀ i : Fin 9, ∀ j : Fin 3, ∀ h : Fin 6, ∀ f : Fin 2,
    (let a := i.val
     let b := j.val
     let x := h.val
     let e := f.val
     0 < a+b+x → (a+b+x ≤ 5 ∨ b+x ≤ 1) →
     a ≤ 4*(b+x+1) → (e = 0 → a ≤ 3*(b+x+1)) →
     2*b ≤ a+2 → 3*b ≤ a+x+3 → e ≤ a → ∀ q : Turn,
     Bad a b x e q ∨
       ∃ m ∈ lengths q, ∃ r : Fin 5, ∃ k : Fin 2, testCost a b x e m (r.val+2) k.val) := by
  decide +kernel

lemma spectrum (a b x e : ℕ) (q : Turn) (pos : 0 < a+b+x)
    (hi : a ≤ 4*(b+x+1)) (hi' : e = 0 → a ≤ 3*(b+x+1))
    (lo : 2*b ≤ a+2) (lo' : 3*b ≤ a+x+3) (ea : e ≤ a) :
    Bad a b x e q ∨ Hit a b x e q := by
  by_cases sm : a+b+x ≤ 5 ∨ b+x ≤ 1
  · have h := small ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨x,by omega⟩ ⟨min e 1,by omega⟩
    dsimp only at h
    rcases h pos sm hi (by intro z; apply hi'; omega) lo lo' (by omega) q with h|⟨m,hm,r,k,t⟩
    · left
      unfold Bad at *
      rw [show min e 1 = 0 ↔ e = 0 by omega] at h
      rcases h with h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1,by omega,h.2.2⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,by omega,h.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · right
      let u := 2*a+3*b+3*x+m+4*k.val
      let i := min (a+x-k.val) ((2^(r.val+2)-u)/3)
      let j := 2^(r.val+2)-u-3*i
      change k.val ≤ min e 1 ∧ i+k.val ≤ a+x ∧ j ≤ b+x ∧ u+3*i+j = 2^(r.val+2) at t
      exact ⟨_,m,r.val+2,⟨i,j,k.val,by omega,by omega,t.2.1,t.2.2.1,rfl⟩,hm,by omega,
        by have v := t.2.2.2; unfold u at v; omega⟩
  right
  have ends : ∀ q : Turn, ∃ m ∈ lengths q, ∃ n ∈ lengths q,
      2 ≤ m ∧ m ≤ n ∧ 2*m ≤ n+2 ∧ n ≤ m+4 := by decide
  obtain ⟨m,hm,n,hn,h1,h2,h3,h4⟩ := ends q
  let t := 2*a+3*b+3*x
  let w := 3*(a+x)+(b+x)
  have ht : 4 ≤ t := by unfold t; omega
  have bound : 2*(t+m)-2 ≤ t+w+n := by unfold w t; omega
  obtain ⟨r,le,lt⟩ := exists_nat_pow_near (by omega : 1 ≤ t+m-1) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at lt
  have hr : 1 ≤ r := by
    by_contra! hz
    rw [show r = 0 by omega,pow_zero] at lt
    omega
  have pay (v : ℕ) (mem : v ∈ lengths q) (lb : t+v ≤ 2^r*2) (ub : 2^r*2 ≤ t+w+v) :
      Hit a b x e q := by
    let i := min (a+x) ((2^r*2-t-v)/3)
    have hi : t+v+3*i ≤ 2^r*2 ∧ 2^r*2 ≤ t+v+3*i+(b+x) := by unfold i w at *; omega
    refine ⟨_,v,r+1,⟨i,2^r*2-t-v-3*i,0,by omega,by omega,by simp [i],by omega,rfl⟩,mem,by omega,?_⟩
    rw [pow_succ]
    unfold t at *
    omega
  by_cases h : t+n ≤ 2^r*2
  · exact pay n hn h (by omega)
  · exact pay m hm (by omega) (by unfold w; omega)

def num (f : Turn → ℕ) (t : ℕ → Turn) : ℕ → ℕ
  | 0 => 0
  | n+1 => num f t n + f (t n)

structure Runs (s : ℕ → State) (t : ℕ → Turn) (n : ℕ) : Prop where
  ok : ∀ i, i < n → legal (s (i+1)) (t i)
  step : ∀ i, i < n → s i = update (s (i+1)) (t i)

instance (s : State) (t : Turn) : Decidable (legal s t) := by unfold legal; infer_instance

def p (s : State) := min 3 s.val
def g (s : State) := p s - 1

lemma state_bounds : ∀ s : State, ∀ t : Turn, legal s t →
    (let u := update s t
     da t + db t + dx t = 1 ∧ de t ≤ da t ∧
     da t + s.val ≤ u.val+4*(db t+dx t) ∧
     da t + p s ≤ p u+3*(db t+dx t)+de t ∧
     2*db t + g u ≤ da t+g s ∧
     3*db t + p u ≤ da t+dx t+p s) := by decide

lemma Runs.totals {s : ℕ → State} {t : ℕ → Turn} {n : ℕ} (h : Runs s t n)
    (m : ℕ) (hm : m ≤ n) :
    let a := num da t m
    let b := num db t m
    let x := num dx t m
    let e := num de t m
    a+b+x=m ∧ e ≤ a ∧
    a+(s m).val ≤ (s 0).val+4*(b+x) ∧
    a+p (s m) ≤ p (s 0)+3*(b+x)+e ∧
    2*b+g (s 0) ≤ a+g (s m) ∧
    3*b+p (s 0) ≤ a+x+p (s m) := by
  induction m with
  | zero => simp [num]
  | succ m ih =>
    have step := state_bounds _ _ (h.ok m hm)
    dsimp only at step
    rw [← h.step m hm] at step
    have old := ih (by omega)
    dsimp only [num] at old ⊢
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

lemma Runs.bounds {s : ℕ → State} {t : ℕ → Turn} {n : ℕ} (h : Runs s t n)
    (m : ℕ) (hm : m ≤ n) (pos : 0 < m) (q : Turn) :
    let a := num da t m
    let b := num db t m
    let x := num dx t m
    let e := num de t m
    Bad a b x e q ∨ Hit a b x e q := by
  have all := h.totals m hm
  dsimp only [g,p] at all
  apply spectrum <;> intros <;> omega

/-- A simple segment, with length counted in vertices. -/
def Road (G : SimpleGraph V) (S : Set V) (x y : V) (n : ℕ) : Prop :=
  ∃ l : List V, l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj ∧
    l.head? = some x ∧ l.getLast? = some y ∧ ∀ z ∈ l, z ∈ S

variable {S T : Set V} {x y z w : V} {n m : ℕ}

lemma Road.join (h : Road G S x y n) (k : Road G T z w m)
    (ds : Disjoint S T) (e : G.Adj y z) : Road G (S ∪ T) x w (n+m) := by
  obtain ⟨u,rfl,hu,cu,au,bu,mu⟩ := h
  obtain ⟨v,rfl,hv,cv,av,bv,mv⟩ := k
  refine ⟨u++v,List.length_append, List.nodup_append.mpr ⟨hu,hv,?_⟩,cu.append cv ?_,
    by simp [au], by simp [bv],?_⟩
  · rintro a ha b hb rfl
    exact Set.disjoint_left.mp ds (mu a ha) (mv a hb)
  · simpa [bu,av] using e
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun t => Or.inl (mu a t)) fun t => Or.inr (mv a t)

lemma Road.close (p : Road G S x y n) (h : 3 ≤ n) (a : G.Adj y x) :
    cycleGraph n ⊑ G := by
  obtain ⟨l,rfl,d,c,u,v,_⟩ := p
  apply PentagonStructure.cycle_of_ring _ l h d c
  intro hl
  rw [List.head?_eq_some_head hl] at u
  rw [List.getLast?_eq_some_getLast hl] at v
  rwa [Option.some.inj u,Option.some.inj v]

/-- None denotes the three-port piece. Some false and some true denote
a single pentagon and a pair respectively. -/
abbrev Shape := Option Bool
abbrev Pin (p : Shape) := Fin (if p.isSome then 5 else 3)
def index (p : Shape) : Pin p → Fin 5 :=
  Fin.castLE (by split <;> decide)
abbrev Port (shape : I → Shape) := Σ i, Pin (shape i)
variable {shape : I → Shape}

def number (u : Port shape) : Fin 5 := index _ u.2

/-- Positions 1 and 3 touch the first hub, 2 and 4 the other hub.
Position 0 is the middle of the two-edge common path. -/
def kind (p : Shape) (u v : Fin 5) : Turn :=
  if p = none then X else if p = some false then if (cycleGraph 5).Adj u v then A else B
  else if u = 0 ∨ v = 0 then X
  else if (u.val ≤ 2 ↔ v.val ≤ 2) then E
  else if u.val % 2 = v.val % 2 then C else D

structure Net (G : SimpleGraph V) (I : Type) (shape : I → Shape) where
  zone : I → Set V
  atPort : Port shape → V
  M : Port shape → Port shape
  apart : ∀ i j, i ≠ j → Disjoint (zone i) (zone j)
  outside : ∀ u, (M u).1 ≠ u.1
  back : Involutive M
  link : ∀ u, G.Adj (atPort u) (atPort (M u))
  inside : ∀ i (u v : Pin (shape i)), u ≠ v → ∀ l ∈ lengths (kind (shape i) (index _ u) (index _ v)),
    Road G (zone i) (atPort ⟨i,u⟩) (atPort ⟨i,v⟩) l

def Win (G : SimpleGraph V) : Prop := ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

namespace Net
variable (N : Net G I shape)

def turn (_N : Net G I shape) (u v : Port shape) := kind (shape u.1) (number u) (number v)

lemma useTurn {u v : Port shape} (eq : u.1 = v.1) (ne : u ≠ v) {l : ℕ}
    (h : l ∈ lengths (N.turn u v)) :
    Road G (N.zone u.1) (N.atPort u) (N.atPort v) l := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,r⟩
  change i = k at eq
  subst k
  exact N.inside i j r (fun e => ne (by rw [e])) l h

lemma reverse (u : Port shape) : G.Adj (N.atPort (N.M u)) (N.atPort u) := (N.link u).symm

structure Track (n : ℕ) where
  u : ℕ → Port shape
  s : ℕ → State
  unique : ∀ i j, i ≤ n → j ≤ n → (u i).1 = (u j).1 → i = j
  same : ∀ i, i < n → (N.M (u i)).1 = (u (i+1)).1
  diff : ∀ i, i < n → u (i+1) ≠ N.M (u i)
  runs : Runs s (fun i => N.turn (u (i+1)) (N.M (u i))) n

variable {N} (P : N.Track n)

def Track.t (i : ℕ) := N.turn (P.u (i+1)) (N.M (P.u i))

lemma Track.run (P : N.Track n) : Runs P.s P.t n := P.runs
end Net

namespace Net
variable {N : Net G I shape}

/- The newest block has index zero. A potential exit y in that block
defines a full string of prescribed turns, even when its mate is old. -/
namespace Track
variable (P : N.Track n) {y : Port shape}

def leave (y : Port shape) : ℕ → Port shape
  | 0 => y
  | i+1 => N.M (P.u i)

def word (y : Port shape) (i : ℕ) := N.turn (P.u i) (P.leave y i)

structure Try (y : Port shape) : Prop where
  same : y.1 = (P.u 0).1
  ne : y ≠ P.u 0
  ok : legal (P.s 0) (N.turn (P.u 0) y)

lemma placed (h : P.Try y) (i : ℕ) (hi : i ≤ n) :
    (P.leave y i).1 = (P.u i).1 := by
  cases i with
  | zero => exact h.same
  | succ k => exact P.same k hi

lemma distinct (h : P.Try y) (i : ℕ) (hi : i ≤ n) : P.u i ≠ P.leave y i := by
  cases i with
  | zero => exact h.ne.symm
  | succ k => exact P.diff k hi

lemma schedule (h : P.Try y) :
    Runs (fun i => if i = 0 then update (P.s 0) (N.turn (P.u 0) y) else P.s (i-1))
      (P.word y) (n+1) := by
  constructor
  · rintro (_|i) hi
    · exact h.ok
    · exact P.run.ok i (by omega)
  · rintro (_|i) hi
    · rfl
    · exact P.run.step i (by omega)

lemma stretch (h : P.Try y) (m : ℕ) (hm : m ≤ n) (L : ℕ)
    (hp : Pay (num da (P.word y) (m+1)) (num db (P.word y) (m+1))
      (num dx (P.word y) (m+1)) (num de (P.word y) (m+1)) L) :
    ∃ S : Set V, (∀ v ∈ S, ∃ i, i ≤ m ∧ v ∈ N.zone (P.u i).1) ∧
      Road G S (N.atPort (P.u m)) (N.atPort y) L := by
  induction m generalizing L with
  | zero =>
    obtain ⟨k,l,hk,⟨i,j,r,_,f,a,b,hh⟩,rfl⟩ := pay_add ((P.schedule h).ok 0 (by omega)) hp
      (by simp [num])
    simp only [num] at f a b hh
    rw [show l = 0 by omega,add_zero]
    exact ⟨_,fun v hv => ⟨0,le_rfl,hv⟩,N.useTurn h.same.symm h.ne.symm hk⟩
  | succ m ih =>
    obtain ⟨k,l,hk,hl,rfl⟩ := pay_add ((P.schedule h).ok (m+1) (by omega)) hp
      (((P.schedule h).totals (m+1) (by omega)).2.1)
    obtain ⟨S,mem,road⟩ := ih (by omega) l hl
    have ds : Disjoint (N.zone (P.u (m+1)).1) S := by
      apply Set.disjoint_left.mpr
      intro v hv hs
      obtain ⟨i,hi,hit⟩ := mem _ hs
      exact Set.disjoint_left.mp (N.apart _ _ (fun e => by
        have := P.unique _ _ hm (by omega : i ≤ n) e; omega)) hv hit
    have leg := N.useTurn (P.same m hm).symm (P.diff m hm) hk
    refine ⟨_,?_,leg.join road ds (N.reverse _)⟩
    rintro v (hv|hv)
    · exact ⟨_,le_rfl,hv⟩
    · obtain ⟨i,hi,hit⟩ := mem _ hv
      exact ⟨i,by omega,hit⟩

structure Return (y : Port shape) (j : ℕ) : Prop extends P.Try y where
  bound : j ≤ n
  atBlock : (N.M y).1 = (P.u j).1

variable {P} {j : ℕ}

lemma Return.pos (h : P.Return y j) : 0 < j := by
  by_contra! he
  have := h.atBlock
  rw [show j = 0 by omega,← h.same] at this
  exact N.outside y this

lemma Return.other (h : P.Return y j) : N.M y ≠ P.leave y j := by
  cases j with
  | zero => exact absurd h.pos (by omega)
  | succ m =>
    intro e
    have ey : y = P.u m := N.back.injective e
    have e0 := P.unique m 0 (by have := h.bound; omega) (by omega) (ey ▸ h.same)
    exact h.ne (e0 ▸ ey)

def closer (P : N.Track n) (y : Port shape) (j : ℕ) := N.turn (N.M y) (P.leave y j)

lemma Return.endpoints (h : P.Return y j) : (N.M y).1 = (P.leave y j).1 :=
  h.atBlock.trans (P.placed h.toTry j h.bound).symm

lemma Return.bad (h : P.Return y j) (no : ¬ Win G) :
    Bad (num da (P.word y) j) (num db (P.word y) j)
      (num dx (P.word y) j) (num de (P.word y) j) (P.closer y j) := by
  have hn := h.bound
  have result := (P.schedule h.toTry).bounds j (by omega) h.pos (P.closer y j)
  refine result.resolve_right ?_
  rintro ⟨L,m,k,paid,mem,hk,eq⟩
  cases j with
  | zero => exact absurd h.pos (by omega)
  | succ i =>
    obtain ⟨S,sub,r⟩ := P.stretch h.toTry i (by omega) L paid
    have ds : Disjoint (N.zone (N.M y).1) S := by
      rw [h.atBlock]
      apply Set.disjoint_left.mpr
      intro v hv hs
      obtain ⟨j,hj,t⟩ := sub _ hs
      exact Set.disjoint_left.mp (N.apart _ _ (fun e => by
        have := P.unique _ _ hn (by omega : j ≤ n) e; omega)) hv t
    have a := N.useTurn h.endpoints h.other mem
    have b := a.join r ds (N.reverse (P.u i))
    apply no
    refine ⟨k,hk,?_⟩
    rw [← eq,add_comm]
    exact b.close (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega) (N.link _)
end Track
end Net

namespace Net.Track
variable {N : Net G I shape} {P : N.Track n} {j : ℕ} {y : Port shape}

/- Classify all remaining obstructions with the local counter, reading
the most recent turn first. Positions beyond a return are immaterial. -/
def Fault (s : State) (r a b c q : Turn) (j : ℕ) : Prop :=
  (r = A ∧ ((j = 1 ∧ (a = X ∨ a = E) ∧ q = D) ∨
    (j = 2 ∧ a = A ∧ q = A) ∨
    (j = 4 ∧ q = A ∧ ((a = X ∧ b = A ∧ c = A) ∨ a = A ∨ a = B)))) ∨
  (r = B ∧ j = 4 ∧ q = A) ∨
  (r = X ∧ ((s = 0 ∧ j = 2 ∧ q = B) ∨ (s = 3 ∧ j = 4 ∧ q = A)))

instance (s : State) (r a b c q : Turn) (j : ℕ) : Decidable (Fault s r a b c q j) := by
  unfold Fault
  infer_instance

def Fits (t q : Turn) : Prop := t = A ∨ t = B → q = A ∨ q = B

instance (t q : Turn) : Decidable (Fits t q) := by unfold Fits; infer_instance

lemma Return.fits (h : P.Return y (j+1)) : Fits (P.t j) (P.closer y (j+1)) := by
  have u := h.atBlock
  unfold Fits closer t turn
  rw [u]
  exact (show ∀ p : Shape, ∀ i j k : Fin 5, kind p i k = A ∨ kind p i k = B →
    kind p j k = A ∨ kind p j k = B by decide) _ _ _ _

lemma one : ∀ (s : State) (a r q : Turn), legal s a →
    legal (update s a) r →
    Fits a q →
    Bad
      (0 + da r) (0 + db r) (0 + dx r) (0 + de r) q →
    Fault (update s a) r a A A q 1 := by decide +kernel

lemma two : ∀ (s : State) (a r q : Turn), legal s a →
    legal (update s a) r →
    Bad
      (0 + da r + da a) (0 + db r + db a) (0 + dx r + dx a) (0 + de r + de a) q →
    Fault (update s a) r a A A q 2 := by decide +kernel

lemma three : ∀ (s : State) (a b c r q : Turn), legal s c →
    legal (update s c) b →
    legal (update (update s c) b) a →
    legal (update (update (update s c) b) a) r →
    Fits c q →
    Bad
      (0 + da r + da a + da b) (0 + db r + db a + db b) (0 + dx r + dx a + dx b) (0 + de r + de a + de b) q →
    Fault (update (update (update s c) b) a) r a b c q 3 := by decide +kernel

lemma four : ∀ (s : State) (a b c r q : Turn), legal s c →
    legal (update s c) b →
    legal (update (update s c) b) a →
    legal (update (update (update s c) b) a) r →
    Bad
      (0 + da r + da a + da b + da c) (0 + db r + db a + db b + db c) (0 + dx r + dx a + dx b + dx c) (0 + de r + de a + de b + de c) q →
    Fault (update (update (update s c) b) a) r a b c q 4 := by decide +kernel

lemma Return.fault (h : P.Return y j) (no : ¬ Win G) :
    Fault (P.s 0) (N.turn (P.u 0) y) (P.t 0) (P.t 1) (P.t 2) (P.closer y j) j := by
  have bad := h.bad no
  have nn := h.bound
  have pos := h.pos
  have hi : j ≤ 4 := by
    have tot := ((P.schedule h.toTry).totals _ (by omega : j ≤ n+1)).1
    unfold Bad at bad
    omega
  have ok := h.ok
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl|rfl
  · have w0 := P.run.ok 0 (by omega)
    rw [P.run.step 0 (by omega)] at ok ⊢
    have q := one (P.s 1) (P.t 0) _ _ w0 ok h.fits bad
    simpa [Fault] using q
  · have w0 := P.run.ok 0 (by omega)
    rw [P.run.step 0 (by omega)] at ok ⊢
    have q := two (P.s 1) (P.t 0) _ _ w0 ok bad
    simpa [Fault] using q
  · have w0 := P.run.ok 0 (by omega)
    have w1 := P.run.ok 1 (by omega)
    have w2 := P.run.ok 2 (by omega)
    rw [P.run.step 0 (by omega)] at ok ⊢
    rw [P.run.step 1 (by omega)] at ok w0 ⊢
    rw [P.run.step 2 (by omega)] at ok w0 w1 ⊢
    exact three (P.s 3) (P.t 0) (P.t 1) (P.t 2) _ _ w2 w1 w0 ok h.fits bad
  · have w0 := P.run.ok 0 (by omega)
    have w1 := P.run.ok 1 (by omega)
    have w2 := P.run.ok 2 (by omega)
    rw [P.run.step 0 (by omega)] at ok ⊢
    rw [P.run.step 1 (by omega)] at ok w0 ⊢
    rw [P.run.step 2 (by omega)] at ok w0 w1 ⊢
    exact four (P.s 3) (P.t 0) (P.t 1) (P.t 2) _ _ w2 w1 w0 ok bad
end Net.Track

lemma Road.wins {S : Set V} {x y : V} (p : Road G S x y n)
    (a : G.Adj y x) (h : n = 4 ∨ n = 8 ∨ n = 16) : Win G := by
  have cy := p.close (by omega) a
  rcases h with rfl|rfl|rfl
  · exact ⟨2,by decide,cy⟩
  · exact ⟨3,by decide,cy⟩
  · exact ⟨4,by decide,cy⟩

namespace Net.Track
variable {N : Net G I shape} {P : N.Track n} {j : ℕ} {y z : Port shape}

lemma disj (P : N.Track n) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) :
    Disjoint (N.zone (P.u i).1) (N.zone (P.u j).1) :=
  N.apart _ _ (fun e => ne (P.unique _ _ hi hj e))

lemma Return.fresh (h : P.Return y j) (lt : j < n) : P.u j ≠ N.M y := by
  intro e
  have q := P.same j lt
  rw [e,N.back y,h.same] at q
  have := P.unique 0 (j+1) (by omega) lt q
  omega

lemma sameBlock (hy : P.Return y j) (hz : P.Return z j) (ne : y ≠ z)
    (ok : N.turn y z = B ∨ (N.turn y z = C ∨ N.turn y z = X) ∨ (N.turn y z = A ∧ P.closer y j = A)) :
    Win G := by
  have eq := hz.atBlock.trans hy.atBlock.symm
  have valid : N.turn y z = B ∨ (N.turn y z = C ∨ N.turn y z = X) ∨
      (N.turn y z = A ∧ N.turn (N.M z) (N.M y) ≠ D) := by
    refine ok.imp_right (Or.imp_right fun ⟨t,f⟩ => ⟨t,?_⟩)
    unfold closer turn at f
    unfold turn
    rw [eq]
    exact (show ∀ p : Shape, ∀ i j k : Fin 5, kind p i k = A → kind p j i ≠ D by decide)
      _ _ _ _ f
  obtain ⟨i,hi,k,hk,h⟩ := (show ∀ a b : Turn, a = B ∨ (a = C ∨ a = X) ∨ (a = A ∧ b ≠ D) →
    ∃ i ∈ lengths a, ∃ k ∈ lengths b, i+k = 4 ∨ i+k = 8 by decide) _ _ valid
  have r := N.useTurn (hy.same.trans hz.same.symm) ne hi
  have t := N.useTurn eq (N.back.injective.ne ne.symm) hk
  have ds := N.apart y.1 (N.M z).1 (by rw [eq]; exact (N.outside _).symm)
  exact (r.join t ds (N.link _)).wins (N.reverse _) (by omega)

lemma landing (hy : P.Return y 1) (a : P.t 0 = X) (d : P.closer y 1 = D) :
    N.turn (P.u 1) (N.M y) = X := by
  unfold closer turn at d
  rw [hy.atBlock] at d
  exact (show ∀ p : Shape, ∀ i j k : Fin 5, kind p i k = X → kind p j k = D →
    kind p i j = X by decide) _ _ _ _ a d

/- When two returns to different blocks survive the length test, join
their far ends along the intervening part of the track. -/
lemma shortcut (hz : P.Return z 4) (az : P.closer z 4 = A)
    (hy : P.Return y j) (ne : y ≠ z) (b : N.turn y z = B)
    (caseH : j = 2 ∨ (j = 1 ∧ P.t 0 = X ∧ P.t 1 = A ∧ P.t 2 = A ∧ P.closer y j = D)) :
    Win G := by
  have hn := hz.bound
  have four : ∀ l ∈ lengths A,
      Road G (N.zone (P.u 4).1) (N.atPort (N.M z)) (N.atPort (N.M (P.u 3))) l := by
    intro l hl
    rw [← az] at hl
    have r := N.useTurn hz.endpoints hz.other hl
    rw [hz.atBlock] at r
    exact r
  have zero : ∀ l ∈ lengths B,
      Road G (N.zone (P.u 0).1) (N.atPort y) (N.atPort z) l := by
    intro l hl
    rw [← b] at hl
    have r := N.useTurn (hy.same.trans hz.same.symm) ne hl
    rwa [hy.same] at r
  have leg (i : ℕ) (hi : i < n) (l : ℕ) (hl : l ∈ lengths (P.t i)) :=
    N.useTurn (P.same i hi).symm (P.diff i hi) hl
  rcases caseH with rfl|⟨rfl,xa,aa,ab,dy⟩
  · obtain ⟨i,hi,k,hk,l,hl,m,hm,h⟩ := (show ∀ a b : Turn, ∃ i ∈ lengths A,
      ∃ k ∈ lengths a, ∃ l ∈ lengths b, ∃ m ∈ lengths B,
        i+k+l+m = 8 ∨ i+k+l+m = 16 by decide +kernel)
      (P.t 2) (N.turn (P.u 2) (N.M y))
    have r3 := (four i hi).join (leg 2 (by omega) k hk)
      (P.disj _ _ hn (by omega) (by decide)) (N.reverse _)
    have r2 := r3.join (N.useTurn hy.atBlock.symm (hy.fresh (by omega)) hl)
      (Disjoint.sup_left (P.disj _ _ hn (by omega) (by decide))
        (P.disj _ _ (by omega) (by omega) (by decide))) (N.reverse _)
    have r0 := r2.join (zero m hm)
      (by simp only [Set.disjoint_union_left]; repeat' first | exact P.disj _ _ (by omega) (by omega) (by decide) | apply And.intro)
      (N.reverse _)
    exact r0.wins (N.link z) (Or.inr h)
  · have r3 := (four 2 (by decide)).join (leg 2 (by omega) 2 (by rw [ab]; decide))
      (P.disj _ _ hn (by omega) (by decide)) (N.reverse _)
    have r2 := r3.join (leg 1 (by omega) 2 (by rw [aa]; decide))
      (by simp only [Set.disjoint_union_left]; repeat' first | exact P.disj _ _ (by omega) (by omega) (by decide) | apply And.intro)
      (N.reverse _)
    have q : 6 ∈ lengths (N.turn (P.u 1) (N.M y)) := by rw [landing hy xa dy]; decide
    have r1 := r2.join (N.useTurn hy.atBlock.symm (hy.fresh (by omega)) q)
      (by simp only [Set.disjoint_union_left]; repeat' first | exact P.disj _ _ (by omega) (by omega) (by decide) | apply And.intro)
      (N.reverse _)
    have r0 := r1.join (zero 4 (by decide))
      (by simp only [Set.disjoint_union_left]; repeat' first | exact P.disj _ _ (by omega) (by omega) (by decide) | apply And.intro)
      (N.reverse _)
    exact r0.wins (N.link z) (by decide)
end Net.Track

namespace Net.Track
variable {N : Net G I shape} {P : N.Track n} {j k : ℕ} {y z : Port shape}

lemma twoExits (hy : P.Return y j) (hz : P.Return z k) (ne : y ≠ z)
    (ty : N.turn (P.u 0) y = N.turn (P.u 0) z)
    (what : (N.turn (P.u 0) y = A ∧ N.turn y z = B ∧ N.turn z y = B) ∨
      (N.turn (P.u 0) y = B ∧ N.turn y z = A) ∨
      (N.turn (P.u 0) y = X ∧ (N.turn y z = C ∨ N.turn y z = X))) : Win G := by
  by_contra no
  have s := hy.fault no
  have t := hz.fault no
  rw [← ty] at t
  unfold Fault at s t
  rcases what with ⟨a,b,c⟩|⟨a,b⟩|⟨a,b⟩
  · rw [a] at s t
    by_cases jk : j = k
    · subst k
      exact no (sameBlock hy hz ne (.inl b))
    simp +decide [A,B,X,E] at s t
    rcases (show k = 4 ∨ j = 4 by grind) with rfl|rfl
    · apply no
      exact shortcut hz (by unfold A; grind) hy ne b (by unfold X A; grind)
    · apply no
      exact shortcut hy (by unfold A; grind) hz ne.symm c (by unfold X A; grind)
  · rw [a] at s t
    simp +decide [A,B,X] at s t
    have eq : j = k := by grind
    subst k
    exact no (sameBlock hy hz ne (.inr (.inr ⟨b,by unfold A; grind⟩)))
  · rw [a] at s t
    simp +decide [A,B,X] at s t
    have eq : j = k := by grind
    subst k
    exact no (sameBlock hy hz ne (.inr (.inl b)))

lemma choices (p : Shape) : ∀ (i : Pin p) (s : State), ∃ y : Pin p, i ≠ y ∧
    legal s (kind p (index p i) (index p y)) ∧
    (kind p (index p i) (index p y) = E ∨
    (kind p (index p i) (index p y) = X ∧ s ≠ 0 ∧ s ≠ 3) ∨
    ∃ z : Pin p, i ≠ z ∧ y ≠ z ∧ kind p (index p i) (index p y) = kind p (index p i) (index p z) ∧
      ((kind p (index p i) (index p y) = A ∧ kind p (index p y) (index p z) = B ∧
        kind p (index p z) (index p y) = B) ∨
       (kind p (index p i) (index p y) = B ∧ kind p (index p y) (index p z) = A) ∨
       (kind p (index p i) (index p y) = X ∧
         (kind p (index p y) (index p z) = C ∨ kind p (index p y) (index p z) = X)))) := by
  decide +kernel +revert

lemma escape (P : N.Track n) (no : ¬ Win G) :
    ∃ y, P.Try y ∧ ∀ j ≤ n, (N.M y).1 ≠ (P.u j).1 := by
  by_contra! fail
  have ret (y : Port shape) (h : P.Try y) : ∃ j, P.Return y j := by
    obtain ⟨j,b,m⟩ := fail y h
    exact ⟨j,h,b,m⟩
  obtain ⟨i,ne,ok,o⟩ := choices (shape (P.u 0).1) (P.u 0).2 (P.s 0)
  let y : Port shape := ⟨(P.u 0).1,i⟩
  obtain ⟨j,hy⟩ := ret y ⟨rfl,fun e => ne (Fin.ext (congrArg (@Fin.val 5) (congrArg number e.symm))),ok⟩
  have h := hy.fault no
  unfold Fault at h
  rcases o with e|⟨e,v,w⟩|⟨l,u,v,eq,what⟩
  · change N.turn (P.u 0) y = E at e
    rw [e] at h
    simp +decide [A,E,X,B] at h
  · change N.turn (P.u 0) y = X at e
    rw [e] at h
    simp +decide [A,B,X] at h
    grind
  · let z : Port shape := ⟨(P.u 0).1,l⟩
    rw [eq] at ok
    obtain ⟨k,hz⟩ := ret z ⟨rfl,fun e => u (Fin.ext (congrArg (@Fin.val 5) (congrArg number e.symm))),ok⟩
    exact no (twoExits hy hz (fun e => v (Fin.ext (congrArg (@Fin.val 5) (congrArg number e)))) eq what)

lemma extend (P : N.Track n) (no : ¬ Win G) : Nonempty (N.Track (n+1)) := by
  obtain ⟨y,h,fresh⟩ := P.escape no
  let u : ℕ → Port shape := fun i => Nat.casesOn i (N.M y) P.u
  refine ⟨⟨u,fun i => if i = 0 then update (P.s 0) (N.turn (P.u 0) y) else P.s (i-1),?_,?_,?_,?_⟩⟩
  · rintro (_|i) (_|j) hi hj eq
    · rfl
    · exact False.elim (fresh j (by omega) eq)
    · exact False.elim (fresh i (by omega) eq.symm)
    · exact congrArg Nat.succ (P.unique i j (by omega) (by omega) eq)
  · rintro (_|i) hi
    · exact (congrArg Sigma.fst (N.back y)).trans h.same
    · exact P.same _ (by omega)
  · rintro (_|i) hi
    · exact fun e => h.ne ((N.back y).symm.trans e.symm)
    · exact P.diff _ (by omega)
  · have same : (fun i => N.turn (u (i+1)) (N.M (u i))) = P.word y := by
      funext i
      cases i with
      | zero => exact congrArg (N.turn (P.u 0)) (N.back y)
      | succ i => rfl
    rw [same]
    exact P.schedule h

end Net.Track

lemma Net.win [Fintype I] [Nonempty I] (N : Net G I shape) : Win G := by
  by_contra no
  obtain ⟨a⟩ := ‹Nonempty I›
  have tracks (n : ℕ) : Nonempty (N.Track n) := by
    induction n with
    | zero =>
      exact ⟨⟨fun _ => ⟨a,⟨0,by split <;> decide⟩⟩,fun _ => 0,by intros; omega,by intros; omega,
        by intros; omega,⟨by intros; omega,by intros; omega⟩⟩⟩
    | succ n ih => exact ih.elim (fun p => p.extend no)
  obtain ⟨p⟩ := tracks (Fintype.card I)
  have h : Injective (fun i : Fin (Fintype.card I + 1) => (p.u i.val).1) :=
    fun i j e => Fin.ext (p.unique _ _ (by omega) (by omega) e)
  simpa using Fintype.card_le_of_injective _ h

/- Three shapes. A single pentagon and two overlapping pentagons have
five ports. A triangle with three subdivided spokes has three ports. -/
abbrev Site (p : Shape) := Fin (if p = some false then 5 else 7)

def pin (p : Shape) : Pin p → Site p :=
  Fin.castLE (by cases p with
    | none => decide
    | some b => cases b <;> decide)

def Edge (p : Shape) (i j : Site p) : Prop :=
  (min i.val j.val, max i.val j.val) ∈ if p = none then
    [(0,6),(1,6),(2,6),(0,3),(1,4),(2,5),(3,4),(3,5),(4,5)]
    else if p = some true then
    [(0,5),(0,6),(1,5),(2,6),(1,2),(3,5),(4,6),(3,4)]
    else [(0,1),(1,2),(2,3),(3,4),(0,4)]

instance (p : Shape) (i j : Site p) : Decidable (Edge p i j) := by
  unfold Edge
  infer_instance

/-- Local paths witnessing the six sets of attainable lengths. -/
def routes : (p : Shape) → Pin p → Pin p → List (List (Site p))
  | some false, 0, 1 => [[0,1],[0,4,3,2,1]]
  | some false, 0, 2 => [[0,1,2],[0,4,3,2]]
  | some false, 0, 3 => [[0,4,3],[0,1,2,3]]
  | some false, 0, 4 => [[0,4],[0,1,2,3,4]]
  | some false, 1, 0 => [[1,0],[1,2,3,4,0]]
  | some false, 1, 2 => [[1,2],[1,0,4,3,2]]
  | some false, 1, 3 => [[1,2,3],[1,0,4,3]]
  | some false, 1, 4 => [[1,0,4],[1,2,3,4]]
  | some false, 2, 0 => [[2,1,0],[2,3,4,0]]
  | some false, 2, 1 => [[2,1],[2,3,4,0,1]]
  | some false, 2, 3 => [[2,3],[2,1,0,4,3]]
  | some false, 2, 4 => [[2,3,4],[2,1,0,4]]
  | some false, 3, 0 => [[3,4,0],[3,2,1,0]]
  | some false, 3, 1 => [[3,2,1],[3,4,0,1]]
  | some false, 3, 2 => [[3,2],[3,4,0,1,2]]
  | some false, 3, 4 => [[3,4],[3,2,1,0,4]]
  | some false, 4, 0 => [[4,0],[4,3,2,1,0]]
  | some false, 4, 1 => [[4,0,1],[4,3,2,1]]
  | some false, 4, 2 => [[4,3,2],[4,0,1,2]]
  | some false, 4, 3 => [[4,3],[4,0,1,2,3]]
  | some true, 0, 1 => [[0,5,1],[0,6,2,1],[0,6,4,3,5,1],[0,5,3,4,6,2,1]]
  | some true, 0, 2 => [[0,6,2],[0,5,1,2],[0,5,3,4,6,2],[0,6,4,3,5,1,2]]
  | some true, 0, 3 => [[0,5,3],[0,6,4,3],[0,6,2,1,5,3],[0,5,1,2,6,4,3]]
  | some true, 0, 4 => [[0,6,4],[0,5,3,4],[0,5,1,2,6,4],[0,6,2,1,5,3,4]]
  | some true, 1, 0 => [[1,5,0],[1,2,6,0],[1,5,3,4,6,0],[1,2,6,4,3,5,0]]
  | some true, 1, 2 => [[1,2],[1,5,0,6,2],[1,5,3,4,6,2]]
  | some true, 1, 3 => [[1,5,3],[1,2,6,4,3],[1,2,6,0,5,3]]
  | some true, 1, 4 => [[1,2,6,4],[1,5,0,6,4],[1,2,6,0,5,3,4]]
  | some true, 2, 0 => [[2,6,0],[2,1,5,0],[2,6,4,3,5,0],[2,1,5,3,4,6,0]]
  | some true, 2, 1 => [[2,1],[2,6,0,5,1],[2,6,4,3,5,1]]
  | some true, 2, 3 => [[2,1,5,3],[2,6,0,5,3],[2,1,5,0,6,4,3]]
  | some true, 2, 4 => [[2,6,4],[2,1,5,3,4],[2,1,5,0,6,4]]
  | some true, 3, 0 => [[3,5,0],[3,4,6,0],[3,5,1,2,6,0],[3,4,6,2,1,5,0]]
  | some true, 3, 1 => [[3,5,1],[3,4,6,2,1],[3,4,6,0,5,1]]
  | some true, 3, 2 => [[3,4,6,2],[3,5,0,6,2],[3,4,6,0,5,1,2]]
  | some true, 3, 4 => [[3,4],[3,5,0,6,4],[3,5,1,2,6,4]]
  | some true, 4, 0 => [[4,6,0],[4,3,5,0],[4,6,2,1,5,0],[4,3,5,1,2,6,0]]
  | some true, 4, 1 => [[4,3,5,1],[4,6,0,5,1],[4,3,5,0,6,2,1]]
  | some true, 4, 2 => [[4,6,2],[4,3,5,1,2],[4,3,5,0,6,2]]
  | some true, 4, 3 => [[4,3],[4,6,0,5,3],[4,6,2,1,5,3]]
  | none, 0, 1 => [[0,6,1],[0,3,4,1],[0,3,5,2,6,1],[0,3,4,5,2,6,1]]
  | none, 0, 2 => [[0,6,2],[0,3,5,2],[0,3,4,1,6,2],[0,3,5,4,1,6,2]]
  | none, 1, 0 => [[1,6,0],[1,4,3,0],[1,4,5,2,6,0],[1,4,3,5,2,6,0]]
  | none, 1, 2 => [[1,6,2],[1,4,5,2],[1,4,3,0,6,2],[1,4,5,3,0,6,2]]
  | none, 2, 0 => [[2,6,0],[2,5,3,0],[2,5,4,1,6,0],[2,5,3,4,1,6,0]]
  | none, 2, 1 => [[2,6,1],[2,5,4,1],[2,5,3,0,6,1],[2,5,4,3,0,6,1]]
  | _, _, _ => []

set_option maxHeartbeats 2000000 in
lemma routes_ok (p : Shape) : ∀ i j : Pin p, i ≠ j →
    ∀ l ∈ lengths (kind p (index _ i) (index _ j)), ∃ a ∈ routes p i j,
      a.length = l ∧ a.Nodup ∧ a.IsChain (Edge p) ∧
        a.head? = some (pin p i) ∧ a.getLast? = some (pin p j) := by
  cases p with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

lemma close_sites (p : Shape) : ∀ i j : Site p, i ≠ j → Edge p i j ∨
    (p = some true ∧ ∃ k, Edge p i k ∧ Edge p k j) ∨
    (∃ k l, Edge p i k ∧ Edge p k l ∧ Edge p l j ∧ i ≠ l ∧ k ≠ j) := by
  cases p with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

lemma two_inside (p : Shape) : ∀ i : Pin p, ∃ j k : Site p, j ≠ k ∧
    Edge p (pin p i) j ∧ Edge p (pin p i) k ∧
      ∀ l, Edge p (pin p i) l → l = j ∨ l = k := by
  cases p with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

lemma ports_or_three (p : Shape) : ∀ i : Site p, (∃ j, pin p j = i) ∨
    ∃ a b c, Edge p i a ∧ Edge p i b ∧ Edge p i c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  cases p with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

structure Piece (G : SimpleGraph V) where
  pair : Shape
  v : Site pair ↪ V
  adj : ∀ i j, Edge pair i j → G.Adj (v i) (v j)

namespace Piece
variable (Q : Piece G)

def zone := Set.range Q.v

def atPin (i : Pin Q.pair) := Q.v (pin Q.pair i)

lemma at_mem (i : Pin Q.pair) : Q.atPin i ∈ Q.zone := Set.mem_range_self _

lemma inj : Injective Q.atPin :=
  Q.v.injective.comp (Fin.castLE_injective _)

lemma inside (i j : Pin Q.pair) (ne : i ≠ j) (l : ℕ) (hl : l ∈ lengths (kind Q.pair (index _ i) (index _ j))) :
    Road G Q.zone (Q.atPin i) (Q.atPin j) l := by
  obtain ⟨a,_,al,an,ac,ah,at'⟩ := routes_ok Q.pair i j ne l hl
  refine ⟨a.map Q.v,by simp [al],an.map Q.v.injective,
    (List.isChain_map _).mpr (ac.imp (fun {_ _} e => Q.adj _ _ e)),?_,?_,?_⟩
  · simp [ah, atPin]
  · simp [at', atPin]
  · intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact Set.mem_range_self _

end Piece

section
open PentagonStructure
open scoped Classical

variable [Fintype V] [DecidableRel G.Adj]

def Clean (G : SimpleGraph V) (x : V) : Prop :=
  ∀ a b, G.Adj x a → G.Adj a b → ¬ G.Adj b x

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1

def Cubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x, G.degree x = 3

namespace Piece
variable (Q : Piece G)

def Proper := ∀ i j : Site Q.pair, G.Adj (Q.v i) (Q.v j) → Edge Q.pair i j

lemma induced (sp : Sparse G) (tri : Q.pair = some true → ∀ x ∈ Q.zone, Clean G x) :
    Q.Proper := by
  intro i j e
  rcases close_sites Q.pair i j (fun h => e.ne (congrArg Q.v h)) with h|⟨ht,k,a,b⟩|⟨k,l,a,b,c,d,f⟩
  · exact h
  · exact (tri ht _ (Set.mem_range_self i) _ _ (Q.adj _ _ a) (Q.adj _ _ b) e.symm).elim
  · exact (Q.v.injective.ne f (common_unique sp (Q.v.injective.ne d)
      (Q.adj _ _ a) (Q.adj _ _ b).symm e (Q.adj _ _ c))).elim

lemma third (deg : Cubic G) (inside : Q.Proper) (i : Pin Q.pair) :
    ∃! y, G.Adj (Q.atPin i) y ∧ y ∉ Q.zone := by
  classical
  obtain ⟨j,k,ne,aj,ak,full⟩ := two_inside Q.pair i
  have small : ({Q.v j,Q.v k} : Finset V).card < (G.neighborFinset (Q.atPin i)).card := by
    rw [Finset.card_pair (Q.v.injective.ne ne),G.card_neighborFinset_eq_degree,deg]
    decide
  obtain ⟨x,hx,f⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton] at f
  have ax := (G.mem_neighborFinset ..).mp hx
  refine ⟨x,⟨ax,?_⟩,?_⟩
  · rintro ⟨l,rfl⟩
    exact f ((full l (inside _ _ ax)).imp (congrArg Q.v) (congrArg Q.v))
  · rintro y ⟨ay,ny⟩
    rcases neighbors_complete (deg _) (Q.adj _ _ aj) (Q.adj _ _ ak) ax
        (Q.v.injective.ne ne) (fun e => f (.inl e.symm)) (fun e => f (.inr e.symm)) ay
        with rfl|rfl|h
    · exact (ny (Set.mem_range_self _)).elim
    · exact (ny (Set.mem_range_self _)).elim
    · exact h

lemma boundary (deg : Cubic G) {x y : V} (hx : x ∈ Q.zone) (e : G.Adj x y) (ny : y ∉ Q.zone) :
    ∃ i, Q.atPin i = x := by
  obtain ⟨i,rfl⟩ := hx
  rcases ports_or_three Q.pair i with ⟨j,rfl⟩|⟨a,b,c,u,v,w,ab,ac,bc⟩
  · exact ⟨j,rfl⟩
  · rcases neighbors_complete (deg _) (Q.adj _ _ u) (Q.adj _ _ v) (Q.adj _ _ w)
        (Q.v.injective.ne ab) (Q.v.injective.ne ac) (Q.v.injective.ne bc) e
        with rfl|rfl|rfl <;> exact (ny (Set.mem_range_self _)).elim

end Piece
end

section
open PentagonStructure

abbrev Pent (G : SimpleGraph V) := (cycleGraph 5).Copy G

def plain (c : Pent G) : Piece G where
  pair := some false
  v := c.toEmbedding
  adj i j e := c.toHom.map_adj
    ((show ∀ i j : Fin 5, Edge (some false) i j → (cycleGraph 5).Adj i j by decide) i j e)

abbrev Tag := Bool × Fin 5

structure Frame (c : Pent G) where
  w : Fin 5 ↪ V
  apart : ∀ i j, c i ≠ w j
  link : ∀ i, G.Adj (c i) (w i)

namespace Frame

variable {c : Pent G} (F : Frame c)

def label (u : Tag) := if u.1 then F.w u.2 else c u.2

lemma inj : Injective F.label := by
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ h
  · exact congrArg (Prod.mk false) (c.injective h)
  · exact (F.apart i j h).elim
  · exact (F.apart j i h.symm).elim
  · exact congrArg (Prod.mk true) (F.w.injective h)

def jump (i a b : Fin 5) : Prop := (a = i ∧ b = i+2) ∨ (b = i ∧ a = i+2)

instance (i a b : Fin 5) : Decidable (jump i a b) := by unfold jump; infer_instance

def joinable (i j : Fin 5) (u v : Tag) : Prop :=
  if u.1 = v.1 then
    if u.1 then jump i u.2 v.2 ∨ jump j u.2 v.2 else (cycleGraph 5).Adj u.2 v.2
  else u.2 = v.2

instance (i j : Fin 5) (u v : Tag) : Decidable (joinable i j u v) := by
  unfold joinable
  infer_instance

lemma lift {i j : Fin 5} (a : G.Adj (F.w i) (F.w (i+2))) (b : G.Adj (F.w j) (F.w (j+2)))
    {u v : Tag} (e : joinable i j u v) : G.Adj (F.label u) (F.label v) := by
  rcases u with ⟨_|_,s⟩ <;> rcases v with ⟨_|_,t⟩
  · exact c.toHom.map_adj e
  · change s = t at e
    exact e ▸ F.link s
  · change s = t at e
    exact e ▸ (F.link s).symm
  · change jump i s t ∨ jump j s t at e
    rcases e with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    · exact a
    · exact a.symm
    · exact b
    · exact b.symm

/- Two distinct jumps in the outer layer force an octagon, whether
they share an end or cross. These are the two configurations from the
ancestor reduction R2.H1.R1.H1.R1, encoded on the ten positions. -/
def chain8 (i j : Fin 5) : Fin 8 → Tag :=
  let k := if j = i+1 ∨ j = i+2 then i else j
  if j = i+1 ∨ i = j+1 then
    [(true,k),(false,k),(false,k+1),(true,k+1),(true,k+3),(false,k+3),
      (false,k+2),(true,k+2)].get
  else
    [(true,k),(false,k),(false,k+1),(false,k+2),(false,k+3),(false,k+4),
      (true,k+4),(true,k+2)].get

lemma chain8_spec : ∀ i j : Fin 5, i ≠ j → Injective (chain8 i j) ∧
    ∀ a b : Fin 8, (cycleGraph 8).Adj a b → joinable i j (chain8 i j a) (chain8 i j b) := by
  decide +kernel

def collar (no8 : ¬ cycleGraph 8 ⊑ G) : Collar c where
  w := F.w
  apart := F.apart
  adj := F.link
  unique := by
    intro i j a b
    by_contra ne
    obtain ⟨inj,edge⟩ := chain8_spec i j ne
    exact no8 ⟨⟨⟨F.label ∘ chain8 i j, fun h => F.lift a b (edge _ _ h)⟩,F.inj.comp inj⟩⟩

end Frame

variable [Fintype V] [DecidableRel G.Adj]

lemma collars (deg : Cubic G) (sp : Sparse G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (c : Pent G) (tri : ∀ x ∈ Set.range c, Clean G x) : Nonempty (Collar c) := by
  have third (i : Fin 5) : ∃ x, G.Adj (c i) x ∧ x ∉ Set.range c :=
    ((plain c).third deg ((plain c).induced sp (by intro h; cases h)) i).exists
  choose w hw using third
  have inj : Injective w := by
    intro i j eq
    by_contra ne
    have e := (hw i).1
    rw [eq] at e
    rcases (show ∀ i j : Fin 5, i ≠ j → (cycleGraph 5).Adj i j ∨
        ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj j k by decide) i j ne with h|⟨k,x,y⟩
    · exact tri _ (Set.mem_range_self i) _ _ (c.toHom.map_adj h) (hw j).1 e.symm
    · exact (hw j).2 ⟨k,common_unique sp (c.injective.ne ne) (c.toHom.map_adj x)
        (c.toHom.map_adj y) e (hw j).1⟩
  let F : Frame c := ⟨⟨w,inj⟩,fun i j h => (hw j).2 ⟨i,h⟩,fun i => (hw i).1⟩
  exact ⟨F.collar no8⟩
end

section
open PentagonStructure
open scoped Classical
variable [Fintype V] [DecidableRel G.Adj]

structure Regular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  deg : Cubic G
  sp : Sparse G
  no4 : ¬ cycleGraph 4 ⊑ G
  no8 : ¬ cycleGraph 8 ⊑ G
  cover : ∀ x, ∃ c : Pent G, x ∈ Set.range c

/-- A triangle with the external edge at each vertex. -/
structure Arms (G : SimpleGraph V) where
  t : Fin 3 → V
  u : Fin 3 → V
  edge : ∀ i j, i ≠ j → G.Adj (t i) (t j)
  link : ∀ i, G.Adj (t i) (u i)
  apart : ∀ i j, t i ≠ u j

lemma arms_at (H : Regular G) (x : V) (dirty : ¬ Clean G x) : ∃ L : Arms G, L.t 0 = x := by
  unfold Clean at dirty
  push Not at dirty
  obtain ⟨y,z,a,b,c⟩ := dirty
  let t : Fin 3 → V := [x,y,z].get
  have edge : ∀ i j, i ≠ j → G.Adj (t i) (t j) := by
    intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm
  have arm (i : Fin 3) : ∃ w, G.Adj (t i) w ∧ ∀ j, t j ≠ w := by
    have sm : ({t (i+1),t (i+2)} : Finset V).card < (G.neighborFinset (t i)).card := by
      rw [Finset.card_pair (edge _ _ (by decide +revert : i+1 ≠ i+2)).ne,
        G.card_neighborFinset_eq_degree,H.deg]
      decide
    obtain ⟨w,h,f⟩ := Finset.exists_mem_notMem_of_card_lt_card sm
    have h := (G.mem_neighborFinset ..).mp h
    simp only [Finset.mem_insert,Finset.mem_singleton] at f
    refine ⟨w,h,fun j => ?_⟩
    rcases (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) i j with rfl|rfl|rfl
    · exact h.ne
    · exact fun e => f (.inl e.symm)
    · exact fun e => f (.inr e.symm)
  choose u h using arm
  exact ⟨⟨t,u,edge,fun i => (h i).1,fun i j => (h j).2 i⟩,rfl⟩

namespace Arms

variable (L : Arms G) (H : Regular G)
include H

lemma uinj : Injective L.u := by
  intro i j e
  by_contra ne
  obtain ⟨k,a,b⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  exact L.apart k i (common_unique H.sp (L.edge i j ne).ne (L.edge i k a) (L.edge j k b)
    (L.link i) (by rw [e]; exact L.link j))

lemma separate (i j : Fin 3) : ¬ G.Adj (L.u i) (L.u j) := by
  intro e
  have ne : i ≠ j := fun f => e.ne (congrArg L.u f)
  exact L.apart j i (common_unique H.sp (L.apart i j)
    (L.edge i j ne) (L.link j).symm (L.link i) e.symm)

lemma all (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k)
    {v : V} (e : G.Adj (L.t i) v) :
    v = L.t j ∨ v = L.t k ∨ v = L.u i :=
  neighbors_complete (H.deg _) (L.edge i j a) (L.edge i k b) (L.link i)
    (L.edge j k d).ne (L.apart j i) (L.apart k i) e

lemma only (i j : Fin 3) (e : G.Adj (L.t i) (L.u j)) : i = j := by
  obtain ⟨a,b,x,y,z⟩ := (show ∀ i : Fin 3, ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b by decide) i
  rcases L.all H i a b x y z e with h|h|h
  · exact (L.apart _ _ h.symm).elim
  · exact (L.apart _ _ h.symm).elim
  · exact (L.uinj H h).symm

/-- Every pentagon passing through a triangle has to use one of its edges.
Its other side joins the corresponding two arms by a two-edge path. -/
lemma spokePair (i : Fin 3) :
    ∃ j, i ≠ j ∧ ∃ p, G.Adj (L.u i) p ∧ G.Adj (L.u j) p := by
  obtain ⟨c,k,hk⟩ := H.cover (L.t i)
  have king (d : Pent G) (e : d 0 = L.t i) (j : Fin 3) (n : i ≠ j) (f : d 1 = L.t j) :
      ∃ p, G.Adj (L.u i) p ∧ G.Adj (L.u j) p := by
    have p := (plain d).induced H.sp (by intro h; cases h)
    have nw : ¬ G.Adj (d 4) (d 1) := fun h =>
      (show ¬ Edge (some false) 4 1 by decide) (p 4 1 h)
    have ne : ¬ G.Adj (d 0) (d 2) := fun h =>
      (show ¬ Edge (some false) 0 2 by decide) (p 0 2 h)
    obtain ⟨l,a,b⟩ := (show ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l by decide) i j
    have r : G.Adj (L.t i) (d 4) := e ▸ ring_prev d 0
    have s : G.Adj (L.t j) (d 2) := f ▸ ring_step d 1
    have u : d 4 = L.u i := by
      rcases L.all H i j l n a b r with h|h|h
      · exact (d.injective.ne (by decide : (4:Fin 5) ≠ 1) (h.trans f.symm)).elim
      · exact (nw (by rw [h,f]; exact L.edge l j b.symm)).elim
      · exact h
    have v : d 2 = L.u j := by
      rcases L.all H j i l n.symm b a s with h|h|h
      · exact (d.injective.ne (by decide : (2:Fin 5) ≠ 0) (h.trans e.symm)).elim
      · exact (ne (by rw [h,e]; exact L.edge i l a)).elim
      · exact h
    exact ⟨d 3,by rw [← u]; exact (ring_step d 3).symm,by rw [← v]; exact ring_step d 2⟩
  obtain ⟨a,b,x,y,z⟩ := (show ∀ i : Fin 3, ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b by decide) i
  have g (rev : Bool) : reindex c k rev 0 = L.t i := by
    change c (if rev then k-0 else k+0) = _
    simpa using hk
  have step (rev : Bool) : G.Adj (L.t i) (reindex c k rev 1) := by
    rw [← g rev]
    exact ring_step _ 0
  rcases L.all H i a b x y z (step false) with f|f|f
  · exact ⟨a,x,king _ (g false) _ x f⟩
  · exact ⟨b,y,king _ (g false) _ y f⟩
  rcases L.all H i a b x y z (step true) with h|h|h
  · exact ⟨a,x,king _ (g true) _ x h⟩
  · exact ⟨b,y,king _ (g true) _ y h⟩
  · exact ((show ∀ k : Fin 5, k+1 ≠ k-1 by decide) k (c.injective (f.trans h.symm))).elim

end Arms
end

section
open PentagonStructure
variable [Fintype V] [DecidableRel G.Adj]

namespace Arms
variable (L : Arms G) (H : Regular G)

omit [Fintype V] [DecidableRel G.Adj] in
lemma tinj : Injective L.t := by
  intro i j e
  by_contra ne
  exact (L.edge i j ne).ne e

include H

lemma off {i j : Fin 3} (ne : i ≠ j) {p : V} (e : G.Adj (L.u i) p) (f : G.Adj (L.u j) p) :
    (∀ k, p ≠ L.t k) ∧ (∀ k, p ≠ L.u k) := by
  constructor
  · rintro k rfl
    exact ne ((L.only H _ _ e.symm).symm.trans (L.only H _ _ f.symm))
  · rintro k rfl
    exact L.separate H _ _ e

lemma hub : ∃ p, ∀ i, G.Adj (L.u i) p := by
  have glue (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
      (p q : V) (ip : G.Adj (L.u i) p) (jp : G.Adj (L.u j) p)
      (iq : G.Adj (L.u i) q) (kq : G.Adj (L.u k) q) :
      ∃ p, ∀ i, G.Adj (L.u i) p := by
    by_cases eq : p = q
    · subst q
      refine ⟨p,fun l => ?_⟩
      rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl|rfl|rfl <;> assumption
    obtain ⟨pt,pu⟩ := L.off H a ip jp
    obtain ⟨qt,qu⟩ := L.off H b iq kq
    have road : Road G Set.univ p (L.u i) 8 := by
      refine ⟨[p,L.u j,L.t j,L.t i,L.t k,L.u k,q,L.u i],rfl,?_,?_,rfl,rfl,by simp⟩
      · have tu (i j) := L.apart i j
        have ut (i j) := (L.apart j i).symm
        have tq (i) := (qt i).symm
        have uq (i) := (qu i).symm
        simp [pt,pu,eq,tu,ut,tq,uq,qu,L.tinj.eq_iff,(L.uinj H).eq_iff,
          a.symm,b,b.symm,c]
      · simp [jp.symm,(L.link j).symm,L.edge j i a.symm,L.edge i k b,L.link k,kq,iq.symm]
    exact (H.no8 (road.close (by decide) ip)).elim
  obtain ⟨j,a,p,ip,jp⟩ := L.spokePair H 0
  obtain ⟨k,b,c⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) 0 j
  obtain ⟨l,d,q,kq,lq⟩ := L.spokePair H k
  rcases (show l = 0 ∨ l = j by omega) with rfl|rfl
  · exact glue _ _ _ a b c p q ip jp lq kq
  · exact glue _ _ _ a.symm c b p q jp ip lq kq

lemma tile : ∃ Q : Piece G, Q.pair = none ∧ L.t 0 ∈ Q.zone := by
  obtain ⟨p,h⟩ := L.hub H
  obtain ⟨pt,pu⟩ := L.off H (by decide : (0 : Fin 3) ≠ 1) (h _) (h _)
  let v : Fin 7 → V := [L.u 0,L.u 1,L.u 2,L.t 0,L.t 1,L.t 2,p].get
  have inj : Injective v := by
    have n : [L.u 0,L.u 1,L.u 2,L.t 0,L.t 1,L.t 2,p].Nodup := by
      have ut (i j) := (L.apart j i).symm
      have tp (i) := (pt i).symm
      have up (i) := (pu i).symm
      simp +decide [ut,tp,up,L.tinj.eq_iff,(L.uinj H).eq_iff]
    exact n.injective_get
  have adj : ∀ i j : Fin 7, Edge none i j → G.Adj (v i) (v j) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact absurd e (by decide)
      | exact h 0
      | exact h 1
      | exact h 2
      | exact (h 0).symm
      | exact (h 1).symm
      | exact (h 2).symm
      | exact L.link 0
      | exact L.link 1
      | exact L.link 2
      | exact (L.link 0).symm
      | exact (L.link 1).symm
      | exact (L.link 2).symm
      | exact L.edge 0 1 (by decide)
      | exact L.edge 1 0 (by decide)
      | exact L.edge 0 2 (by decide)
      | exact L.edge 2 0 (by decide)
      | exact L.edge 1 2 (by decide)
      | exact L.edge 2 1 (by decide)
  exact ⟨⟨none,⟨v,inj⟩,adj⟩,rfl,3,rfl⟩

end Arms
end

section
open PentagonStructure

namespace Piece
variable [Fintype V] [DecidableRel G.Adj] (Q : Piece G) (H : Regular G) (s : Q.pair = none)

include H s

lemma solid : Q.Proper := Q.induced H.sp (by simp [s])

/-- A pentagon cannot leave a three-port piece. A return through one
outside vertex gives a square, two give an octagon, and three would
require adjacency between ports. -/
lemma nextIn (d : Pent G) (h : d 0 ∈ Q.zone) : d 1 ∈ Q.zone := by
  by_contra n1
  have e (i j : Fin 5) (hij : (cycleGraph 5).Adj i j) : G.Adj (d i) (d j) :=
    d.toHom.map_adj hij
  obtain ⟨i,a⟩ := Q.boundary H.deg h (e 0 1 (by decide)) n1
  have route (k : Fin 5) (ne : k ≠ 0) (hk : d k ∈ Q.zone) (l : Fin 5) (nl : d l ∉ Q.zone)
      (ek : G.Adj (d k) (d l)) :
      ∃ j, Q.atPin j = d k ∧ j ≠ i := by
    obtain ⟨j,b⟩ := Q.boundary H.deg hk ek nl
    exact ⟨j,b,by rintro rfl; exact d.injective.ne ne (b.symm.trans a)⟩
  by_cases h2 : d 2 ∈ Q.zone
  · obtain ⟨j,b,ne⟩ := route 2 (by decide) h2 1 n1 (e 2 1 (by decide))
    have r := Q.inside j i ne 3 (by simp [kind,s,lengths,X,A,B])
    rw [a,b] at r
    have q : Road G Q.zoneᶜ (d 1) (d 1) 1 :=
      ⟨[d 1],rfl,by simp,by simp,rfl,rfl,by simpa using n1⟩
    exact H.no4 ((r.join q disjoint_compl_right (e 0 1 (by decide))).close
      (by decide) (e 1 2 (by decide)))
  by_cases h3 : d 3 ∈ Q.zone
  · obtain ⟨j,b,ne⟩ := route 3 (by decide) h3 2 h2 (e 3 2 (by decide))
    have r := Q.inside j i ne 6 (by simp [kind,s,lengths,X,A,B])
    rw [a,b] at r
    have q : Road G Q.zoneᶜ (d 1) (d 2) 2 := by
      refine ⟨[d 1,d 2],rfl,?_,?_,rfl,rfl,?_⟩
      · simp [(e 1 2 (by decide)).ne]
      · simp [e 1 2 (by decide)]
      · simp [n1,h2]
    exact H.no8 ((r.join q disjoint_compl_right (e 0 1 (by decide))).close
      (by decide) (e 2 3 (by decide)))
  by_cases h4 : d 4 ∈ Q.zone
  · obtain ⟨j,b,_⟩ := route 4 (by decide) h4 3 h3 (e 4 3 (by decide))
    have bad : G.Adj (Q.atPin j) (Q.atPin i) := by rw [a,b]; exact e 4 0 (by decide)
    have impossible : ∀ k l, ¬ Edge Q.pair (pin Q.pair k) (pin Q.pair l) := by
      rw [s]
      decide
    exact impossible _ _ (Q.solid H s _ _ bad)
  · have u := Q.third H.deg (Q.solid H s) i
    exact d.injective.ne (by decide : (1:Fin 5) ≠ 4)
      (u.unique ⟨by rw [a]; exact e 0 1 (by decide),n1⟩
        ⟨by rw [a]; exact e 0 4 (by decide),h4⟩)

lemma closed (d : Pent G) {x : V} (hx : x ∈ Set.range d) (h : x ∈ Q.zone) :
    Set.range d ⊆ Q.zone := by
  obtain ⟨i,rfl⟩ := hx
  let c := reindex d i false
  have step (j : Fin 5) (hj : c j ∈ Q.zone) : c (j+1) ∈ Q.zone := by
    apply Q.nextIn H s (reindex c j false)
    change c (j+0) ∈ Q.zone
    simpa using hj
  have h0 : c 0 ∈ Q.zone := by change d (i+0) ∈ _; simpa using h
  have h1 := step 0 h0
  have h2 := step 1 h1
  have h3 := step 2 h2
  have h4 := step 3 h3
  rw [← range_reindex d i false]
  rintro _ ⟨j,rfl⟩
  change c j ∈ _
  fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

end Piece
end

section
open PentagonStructure

def positions : Site (some true) → Tag :=
  [(false,1),(false,4),(false,3),(true,0),(true,2),(false,0),(false,2)].get

lemma joined {c : Pent G} (W : Collar c) (h : G.Adj (W.w 0) (W.w 2)) :
    ∃ Q : Piece G, Q.zone = Set.range c ∪ partner c W.w 0 := by
  let F : Frame c := ⟨W.w,W.apart,W.adj⟩
  have a : G.Adj (F.w 0) (F.w (0+2)) := h
  let Q : Piece G := ⟨some true,⟨F.label ∘ positions,F.inj.comp (by decide : Injective positions)⟩,
    fun i j e => F.lift a a ((show ∀ i j, Edge (some true) i j →
      Frame.joinable 0 0 (positions i) (positions j) by decide) i j e)⟩
  refine ⟨Q,?_⟩
  have eq : Q.zone = {F.label (positions 0),F.label (positions 1),F.label (positions 2),
      F.label (positions 3),F.label (positions 4),F.label (positions 5),F.label (positions 6)} := by
    ext x
    simp only [Piece.zone,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      change Site (some true) at i
      change Fin 7 at i
      fin_cases i <;> simp [Q]
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
  rw [eq,range_five]
  change {c 1,c 4,c 3,W.w 0,W.w 2,c 0,c 2} =
    {c 0,c 1,c 2,c 3,c 4} ∪ {c 0,c 1,c 2,W.w 0,W.w 2}
  ext x
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  grind

def Meet (c d : Pent G) : Prop := ∃ i j, c i = d j

lemma Meet.flip {c d : Pent G} (m : Meet c d) : Meet d c := by
  obtain ⟨i,j,h⟩ := m
  exact ⟨j,i,h.symm⟩

def cluster (c : Pent G) := {x | ∃ d : Pent G, Meet c d ∧ x ∈ Set.range d}

lemma subset_cluster (c : Pent G) : Set.range c ⊆ cluster c :=
  fun _ hx => ⟨c,⟨0,0,rfl⟩,hx⟩

variable [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma meet_inside {c d : Pent G} {Q : Piece G} (s : Q.pair = none)
    (a : Set.range c ⊆ Q.zone) (b : Set.range d ⊆ Q.zone) : Meet c d := by
  by_contra fail
  let f : Fin 5 ⊕ Fin 5 → V := Sum.elim c d
  have inj : Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (c.injective h)
    · exact (fail ⟨i,j,h⟩).elim
    · exact (fail ⟨j,i,h.symm⟩).elim
    · exact congrArg Sum.inr (d.injective h)
  have hit (i : Fin 5 ⊕ Fin 5) : ∃ j, Q.v j = f i := by
    rcases i with i|i
    · exact a (Set.mem_range_self i)
    · exact b (Set.mem_range_self i)
  choose g hg using hit
  have gi : Injective g := fun i j h => inj (by rw [← hg,← hg,h])
  have bad := Fintype.card_le_of_injective g gi
  simp [Site,s] at bad

namespace Regular
variable (H : Regular G)
include H

lemma special {x : V} (h : ¬ Clean G x) : ∃ Q : Piece G, Q.pair = none ∧ x ∈ Q.zone := by
  obtain ⟨L,e⟩ := arms_at H x h
  rw [← e]
  exact L.tile H

lemma filled {c : Pent G} {Q : Piece G} (s : Q.pair = none) (a : Set.range c ⊆ Q.zone) :
    cluster c = Q.zone := by
  apply Set.Subset.antisymm
  · rintro x ⟨d,⟨i,j,e⟩,h⟩
    exact Q.closed H s d (Set.mem_range_self j) (e ▸ a (Set.mem_range_self i)) h
  · intro x h
    obtain ⟨d,p⟩ := H.cover x
    exact ⟨d,meet_inside s a (Q.closed H s d p h),p⟩

lemma only {c d e : Pent G} (good : ∀ x ∈ Set.range c, Clean G x)
    (m : Meet c d) (t : Meet c e) (nd : Set.range c ≠ Set.range d)
    (ne : Set.range c ≠ Set.range e) : Set.range d = Set.range e := by
  obtain ⟨W⟩ := collars H.deg H.sp H.no8 c good
  rcases overlap_classification H.deg H.no8 W m with h|⟨i,hi,di⟩
  · exact (nd h.symm).elim
  rcases overlap_classification H.deg H.no8 W t with h|⟨j,hj,ej⟩
  · exact (ne h.symm).elim
  have h := W.unique i j hi hj
  exact di.trans (h ▸ ej.symm)

lemma transMeet {c d e : Pent G} (m : Meet c d) (t : Meet d e) : Meet c e := by
  by_cases good : ∀ x ∈ Set.range d, Clean G x
  case neg =>
    push Not at good
    obtain ⟨x,p,h⟩ := good
    obtain ⟨Q,s,v⟩ := H.special h
    have a := Q.closed H s d p v
    obtain ⟨i,j,f⟩ := m
    obtain ⟨k,l,g⟩ := t
    exact meet_inside s (Q.closed H s c (Set.mem_range_self i) (by rw [f]; exact a (Set.mem_range_self _)))
      (Q.closed H s e (Set.mem_range_self l) (by rw [← g]; exact a (Set.mem_range_self _)))
  have claim : Set.range d = Set.range c ∨ Set.range e = Set.range c ∨
      Set.range d = Set.range e := by
    by_cases a : Set.range d = Set.range c
    · exact .inl a
    by_cases b : Set.range d = Set.range e
    · exact .inr (.inr b)
    exact .inr (.inl (H.only good m.flip t a b).symm)
  obtain ⟨i,j,h⟩ := m
  obtain ⟨k,l,f⟩ := t
  rcases claim with a|a|a
  · have z : e l ∈ Set.range c := by rw [← a,← f]; exact Set.mem_range_self k
    obtain ⟨u,g⟩ := z
    exact ⟨u,l,g⟩
  · have z : e l ∈ Set.range c := by rw [← a]; exact Set.mem_range_self l
    obtain ⟨u,g⟩ := z
    exact ⟨u,l,g⟩
  · have z : c i ∈ Set.range e := by rw [← a,h]; exact Set.mem_range_self j
    obtain ⟨u,g⟩ := z
    exact ⟨i,u,g.symm⟩

lemma identical {c d : Pent G} {x : V} (hx : x ∈ cluster c) (hy : x ∈ cluster d) :
    cluster c = cluster d := by
  obtain ⟨e,m,i,rfl⟩ := hx
  obtain ⟨f,t,j,h⟩ := hy
  have l := H.transMeet (H.transMeet m (show Meet e f from ⟨i,j,h.symm⟩)) t.flip
  exact Set.Subset.antisymm (by rintro v ⟨q,r,u⟩; exact ⟨q,H.transMeet l.flip r,u⟩)
    (by rintro v ⟨q,r,u⟩; exact ⟨q,H.transMeet l r,u⟩)

lemma shape_of_cluster (c : Pent G) : ∃ Q : Piece G, Q.zone = cluster c ∧ Q.Proper := by
  by_cases all : ∀ x ∈ cluster c, Clean G x
  case neg =>
    push Not at all
    obtain ⟨x,⟨e,⟨i,j,f⟩,p⟩,h⟩ := all
    obtain ⟨Q,s,v⟩ := H.special h
    have a := Q.closed H s e p v
    have b := Q.closed H s c (Set.mem_range_self i) (by rw [f]; exact a (Set.mem_range_self _))
    exact ⟨Q,(H.filled s b).symm,Q.solid H s⟩
  have good : ∀ x ∈ Set.range c, Clean G x := fun x h => all x (subset_cluster c h)
  suffices ∃ Q : Piece G, Q.zone = cluster c by
    obtain ⟨Q,e⟩ := this
    exact ⟨Q,e,Q.induced H.sp (fun _ => e.symm ▸ all)⟩
  by_cases meet : ∃ d : Pent G, Meet c d ∧ Set.range c ≠ Set.range d
  · obtain ⟨d,m,nd⟩ := meet
    obtain ⟨W⟩ := collars H.deg H.sp H.no8 c good
    obtain ⟨i,a,eq⟩ := (overlap_classification H.deg H.no8 W m).resolve_left nd.symm
    obtain ⟨Q,h⟩ := joined (W.rotate i) (by
      change G.Adj (W.w (i+0)) (W.w (i+2))
      simpa only [add_zero] using a)
    rw [range_reindex] at h
    have e : partner (reindex c i false) (W.rotate i).w 0 = Set.range d := by
      rw [eq]
      change {c (i+0),c (i+1),c (i+2),W.w (i+0),W.w (i+2)} = _
      simp only [partner,add_zero]
    rw [e] at h
    refine ⟨Q,h.trans (Set.Subset.antisymm ?_ ?_)⟩
    · rintro x (hx|hx)
      · exact subset_cluster c hx
      · exact ⟨d,m,hx⟩
    · rintro x ⟨f,t,hx⟩
      by_cases ne : Set.range c = Set.range f
      · exact Or.inl (ne.symm ▸ hx)
      · exact Or.inr ((H.only good m t nd ne).symm ▸ hx)
  · refine ⟨plain c,Set.Subset.antisymm (subset_cluster c) ?_⟩
    rintro x ⟨d,m,hx⟩
    have h : Set.range c = Set.range d := by
      by_contra ne
      exact meet ⟨d,m,ne⟩
    change x ∈ Set.range c
    exact h.symm ▸ hx

end Regular
end

section
structure Paving (G : SimpleGraph V) (I : Type) where
  tile : I → Piece G
  proper : ∀ i, (tile i).Proper
  apart : ∀ i j, i ≠ j → Disjoint (tile i).zone (tile j).zone
  cover : ∀ x, ∃ i, x ∈ (tile i).zone

namespace Paving
variable (T : Paving G I)

def atPort (u : Port (fun i => (T.tile i).pair)) := (T.tile u.1).atPin u.2

lemma mem (u : Port (fun i => (T.tile i).pair)) : T.atPort u ∈ (T.tile u.1).zone := (T.tile u.1).at_mem _

lemma diff {i j : I} (ne : i ≠ j) {x : V} (hx : x ∈ (T.tile i).zone) :
    x ∉ (T.tile j).zone := fun h => Set.disjoint_left.mp (T.apart _ _ ne) hx h

lemma injective : Injective T.atPort := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have e : i = j := by
    by_contra ne
    have m := T.mem ⟨i,a⟩
    rw [h] at m
    exact T.diff ne m (T.mem ⟨j,b⟩)
  subst j
  have e : a = b := (T.tile i).inj h
  subst b
  rfl

variable [Fintype V] [DecidableRel G.Adj]

lemma matchPort (H : Regular G) (u : Port (fun i => (T.tile i).pair)) :
    ∃! v : Port (fun i => (T.tile i).pair), v.1 ≠ u.1 ∧ G.Adj (T.atPort u) (T.atPort v) := by
  have t := (T.tile u.1).third H.deg (T.proper _) u.2
  obtain ⟨x,hx,nx⟩ := t.exists
  obtain ⟨i,h⟩ := T.cover x
  have ne : i ≠ u.1 := by rintro rfl; exact nx h
  obtain ⟨a,f⟩ := (T.tile i).boundary H.deg h hx.symm (T.diff ne.symm (T.mem u))
  change T.atPort ⟨i,a⟩ = x at f
  refine ⟨⟨i,a⟩,⟨ne,by rw [f]; exact hx⟩,?_⟩
  rintro v ⟨d,e⟩
  apply T.injective
  rw [f]
  exact t.unique ⟨e,T.diff d (T.mem v)⟩ ⟨hx,nx⟩

lemma net (T : Paving G I) (H : Regular G) : Nonempty (Net G I (fun i => (T.tile i).pair)) := by
  choose M h using fun u => (T.matchPort H u).exists
  have back : Involutive M := by
    intro u
    exact (T.matchPort H (M u)).unique (h _) ⟨(h u).1.symm,(h u).2.symm⟩
  exact ⟨⟨fun i => (T.tile i).zone,T.atPort,M,T.apart,
    fun u => (h u).1,back,fun u => (h u).2,fun i => (T.tile i).inside⟩⟩

end Paving

variable [Fintype V] [DecidableRel G.Adj]

lemma Regular.pave (H : Regular G) (cover : ∀ x, ∃ c : Pent G, x ∈ Set.range c) :
    Nonempty (Paving G (Set.range (cluster (G := G)))) := by
  let I := Set.range (cluster (G := G))
  have tile (i : I) : ∃ Q : Piece G, Q.zone = i.val ∧ Q.Proper := by
    obtain ⟨c,hc⟩ := i.property
    rw [← hc]
    exact H.shape_of_cluster c
  choose Q eq proper using tile
  refine ⟨⟨Q,proper,?_,?_⟩⟩
  · intro i j ne
    rw [eq,eq]
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨c,a⟩ := i.property
    obtain ⟨d,b⟩ := j.property
    rw [← a] at hi
    rw [← b] at hj
    exact ne (Subtype.ext (a.symm.trans ((H.identical hi hj).trans b)))
  · intro x
    obtain ⟨c,h⟩ := cover x
    exact ⟨⟨cluster c,c,rfl⟩,by rw [eq]; exact subset_cluster c h⟩
end

section
open scoped Classical
variable [Fintype V] [DecidableRel G.Adj]

lemma sparse_of_no_square (no4 : ¬ cycleGraph 4 ⊑ G) : Sparse G := by
  intro a b ne
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨ax,bx⟩ := Finset.mem_inter.mp hx
  obtain ⟨ay,by'⟩ := Finset.mem_inter.mp hy
  simp only [SimpleGraph.mem_neighborFinset] at ax ay bx by'
  by_contra xy
  have r : Road G Set.univ a y 4 := by
    refine ⟨[a,x,b,y],rfl,?_,?_,rfl,rfl,by simp⟩
    · simp [ne,ax.ne,ay.ne,bx.ne.symm,by'.ne,xy]
    · simp [ax,bx.symm,by']
  exact no4 (r.close (by decide) ay.symm)

/-- Erdős–Gyárfás for nonempty finite cubic graphs
in which every vertex is on a pentagon. The pentagons may overlap. -/
theorem pentagon_cover [Nonempty V] (deg : Cubic G)
    (cover : ∀ x, ∃ c : (cycleGraph 5).Copy G, x ∈ Set.range c) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,four⟩
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3,by decide,eight⟩
  have H : Regular G := ⟨deg,sparse_of_no_square four,four,eight,cover⟩
  obtain ⟨T⟩ := H.pave cover
  obtain ⟨N⟩ := T.net H
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨i,_⟩ := T.cover x
  let : Nonempty (Set.range (cluster (G := G))) := ⟨i⟩
  exact N.win
end

end FiveCover

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H3 := by
  intro n G dec _ deg _ _ _ _ _ _ _ large cover _
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨k,hk,cy⟩ := FiveCover.pentagon_cover (G := G) deg cover
  have enough : 2 < 2^k :=
    lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v,p,path,len⟩ := (cycleGraph_isContained_iff enough).mp cy
  exact ⟨k,v,p,hk,path,len⟩
