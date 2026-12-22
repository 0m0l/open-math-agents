import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The packing-four step of Tuza's conjecture

Suppose that the covering number exceeds eight. Select a packing of k labelled
triangles and at most 2k edges to delete. For k = 1, 2, 3 the no-drop
hypothesis supplies a residual packing of size greater than 4 - k. For k = 4,
the deleted edges cannot cover the graph, so at least one residual triangle
survives. In either case some residual triangle shares an edge with the
selected packing, or the two packings together would have size at least five.

Thus a new triangle has two specified endpoints. Its third vertex has one
of the old labels or receives the next unused label. This is an exhaustive
case split in a graph of any finite order. Starting with the six vertices in
the hypothesis, each entry below selects a packing and a deletion set.
Every possible response either exhibits five edge-disjoint triangles or
contains a configuration excluded earlier in the file.
-/

-- Credit: @zxcipo753 (Peiwei Wu and Qian Peng)
namespace TuzaFour
open TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1 (exists_packing packing_le)
open OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1 (cover_le_deleteEdges_add)

abbrev Edge := Nat × Nat
abbrev Tri := Nat × Nat × Nat

def edge (a b : Nat) : Edge := (min a b, max a b)
theorem edge_comm (a b : Nat) : edge a b = edge b a := by simp [edge, min_comm, max_comm]

def vertices (t : Tri) : List Nat := [t.1, t.2.1, t.2.2]
def sides (t : Tri) : List Edge :=
  [edge t.1 t.2.1, edge t.1 t.2.2, edge t.2.1 t.2.2]

theorem side_of_two {i j : Nat} {t : Tri} (hi : i ∈ vertices t)
    (hj : j ∈ vertices t) (hne : i ≠ j) : edge i j ∈ sides t := by
  rcases t with ⟨a,b,c⟩
  simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp_all [sides, edge_comm]

variable {V : Type}
def sym (f : Nat → V) (e : Edge) : Sym2 V := s(f e.1, f e.2)
theorem sym_edge (f : Nat → V) (a b : Nat) : sym f (edge a b) = s(f a, f b) := by
  by_cases h : a ≤ b
  · simp [sym, edge, min_eq_left h, max_eq_right h]
  · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp [sym, edge, min_eq_right h', max_eq_left h', Sym2.eq_swap]

def real (G : SimpleGraph V) (f : Nat → V) (es : List Edge) :=
  ∀ e ∈ es, sym f e ∈ G.edgeSet
def distinct (f : Nat → V) (n : Nat) :=
  ∀ i < n, ∀ j < n, f i = f j → i = j

noncomputable def face (f : Nat → V) (t : Tri) : Finset V := by
  classical exact ((vertices t).map f).toFinset
theorem mem_face {f : Nat → V} {t : Tri} {v : V} :
    v ∈ face f t ↔ ∃ i ∈ vertices t, f i = v := by classical simp [face]
theorem face_clique {G : SimpleGraph V} {f : Nat → V} {t : Tri}
    (h : real G f (sides t)) : G.IsNClique 3 (face f t) := by
  classical
  rcases t with ⟨a,b,c⟩
  have get (i j : Nat) (hij : edge i j ∈ sides (a,b,c)) : G.Adj (f i) (f j) := by
    have H := h _ hij
    rwa [sym_edge] at H
  refine SimpleGraph.is3Clique_iff.mpr ⟨f a, f b, f c, get a b (by simp [sides]),
    get a c (by simp [sides]), get b c (by simp [sides]), ?_⟩
  simp [face,vertices]

def PackOK (n : Nat) (es : List Edge) (ps : List Tri) : Prop :=
  (∀ t ∈ ps, (∀ i ∈ vertices t, i < n) ∧ (∀ e ∈ sides t, e ∈ es)) ∧
  ps.Pairwise (fun t u => ∀ e ∈ sides t, e ∉ sides u)
instance (n : Nat) (es : List Edge) (ps : List Tri) : Decidable (PackOK n es ps) := by
  unfold PackOK
  infer_instance

theorem small_inter {f : Nat → V} {n : Nat} (hin : distinct f n) {t u : Tri}
    (ht : ∀ i ∈ vertices t, i < n) (hu : ∀ i ∈ vertices u, i < n)
    (hd : ∀ e ∈ sides t, e ∉ sides u) :
    ((face f t : Set V) ∩ (face f u : Set V)).ncard ≤ 1 := by
  classical
  rw [← Finset.coe_inter,Set.ncard_coe_finset, Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  obtain ⟨i,hi,hix⟩ := mem_face.mp (Finset.mem_inter.mp hx).1
  obtain ⟨j,hj,hjy⟩ := mem_face.mp (Finset.mem_inter.mp hy).1
  obtain ⟨i',hi',hix'⟩ := mem_face.mp (Finset.mem_inter.mp hx).2
  obtain ⟨j',hj',hjy'⟩ := mem_face.mp (Finset.mem_inter.mp hy).2
  have eqi := hin i (ht i hi) i' (hu i' hi') (hix.trans hix'.symm)
  have eqj := hin j (ht j hj) j' (hu j' hj') (hjy.trans hjy'.symm)
  subst i'; subst j'
  have ne : i ≠ j := by intro h; exact hxy (hix.symm.trans ((congrArg f h).trans hjy))
  exact hd _ (side_of_two hi hj ne) (side_of_two hi' hj' ne)

def faces (f : Nat → V) (ps : List Tri) : Set (Finset V) := {s | ∃ t ∈ ps, face f t = s}
theorem actual_packing [Fintype V] {G : SimpleGraph V} {f : Nat → V} {n : Nat} {es : List Edge}
    (hin : distinct f n) (hadj : real G f es) {ps : List Tri}
    (hok : PackOK n es ps) :
    IsTrianglePacking G (faces f ps) ∧ (faces f ps).ncard = ps.length := by
  classical
  induction ps with
  | nil =>
    have H : faces f [] = ∅ := by ext; simp [faces]
    simp [H, IsTrianglePacking]
  | cons t ts ih =>
    obtain ⟨ha,hp⟩ := hok
    obtain ⟨hsep,hrest⟩ := List.pairwise_cons.mp hp
    have Hok : PackOK n es ts := ⟨fun u hu => ha u (.tail _ hu), hrest⟩
    obtain ⟨hQ,hc⟩ := ih Hok
    have hT := ha t (.head _)
    have ht : G.IsNClique 3 (face f t) := face_clique fun e he => hadj e (hT.2 e he)
    have hs (s) (hs : s ∈ faces f ts) :
        ((face f t : Set V) ∩ (s : Set V)).ncard ≤ 1 := by
      obtain ⟨u,hu,rfl⟩ := hs
      exact small_inter hin hT.1 (ha u (.tail _ hu)).1 (hsep u hu)
    have hnot : face f t ∉ faces f ts := by
      intro h
      have key := hs _ h
      rw [Set.inter_self,Set.ncard_coe_finset,ht.card_eq] at key
      omega
    have heq : faces f (t::ts) = insert (face f t) (faces f ts) := by
      ext s; simp [faces, eq_comm]
    rw [heq]
    constructor
    · refine ⟨?_,?_⟩
      · rintro s (rfl | h); exact ht; exact hQ.1 _ h
      · rintro s (rfl | h1) u (rfl | h2) hne
        · exact (hne rfl).elim
        · exact hs _ h2
        · rw [Set.inter_comm]; exact hs _ h1
        · exact hQ.2 _ h1 _ h2 hne
    · rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), hc]; simp

variable [Fintype V]

/-- The numerical consequences of the hypotheses in a putative counterexample. -/
structure Counter (G : SimpleGraph V) : Prop where
  rank : trianglePackingNumber G = 4
  more : ∀ k (F : Finset (Sym2 V)), 1 ≤ k → k ≤ 4 → F.card ≤ 2*k →
    4 < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k

theorem combine {G : SimpleGraph V} {S Q : Set (Finset V)}
    (hS : IsTrianglePacking G S) (hQ : IsTrianglePacking G Q)
    (cross : ∀ s ∈ S, ∀ q ∈ Q, ((s : Set V) ∩ (q : Set V)).ncard ≤ 1) :
    S.ncard + Q.ncard ≤ trianglePackingNumber G := by
  have hd : Disjoint S Q := by
    refine Set.disjoint_left.mpr ?_
    intro s hs hq
    have h := cross s hs s hq
    rw [Set.inter_self,Set.ncard_coe_finset,(hS.1 s hs).card_eq] at h
    omega
  rw [← Set.ncard_union_eq hd]
  apply packing_le G
  constructor
  · rintro t (h | h)
    · exact hS.1 _ h
    · exact hQ.1 _ h
  · rintro s (hs | hs) t (ht | ht) hne
    · exact hS.2 _ hs _ ht hne
    · exact cross _ hs _ ht
    · rw [Set.inter_comm]; exact cross _ ht _ hs
    · exact hQ.2 _ hs _ ht hne

theorem escape {G : SimpleGraph V} (bad : Counter G) {n : Nat} {es : List Edge}
    {f : Nat → V} (hin : distinct f n) (hadj : real G f es) {ps : List Tri}
    (hok : PackOK n es ps) (hpos : 1 ≤ ps.length) (hmax : ps.length ≤ 4)
    (F : Finset (Sym2 V)) (hF : F.card ≤ 2 * ps.length) :
    let H := G.deleteEdges (F : Set (Sym2 V))
    ∃ e ∈ ps.flatMap sides, ∃ w, H.Adj (f e.1) (f e.2) ∧ H.Adj (f e.1) w ∧ H.Adj (f e.2) w := by
  classical
  let H := G.deleteEdges (F : Set (Sym2 V))
  change ∃ e ∈ ps.flatMap sides, ∃ w, H.Adj _ _ ∧ H.Adj _ _ ∧ H.Adj _ _
  obtain ⟨hS,hsize⟩ := actual_packing hin hadj hok
  obtain ⟨Q,hQ,hq⟩ := exists_packing H
  have hab : IsTrianglePacking G Q := ⟨fun t ht => (hQ.1 t ht).mono (SimpleGraph.deleteEdges_le _), hQ.2⟩
  have ov : ∃ s ∈ faces f ps, ∃ t ∈ Q, 1 < ((s : Set V) ∩ (t : Set V)).ncard := by
    by_contra! no
    have hle := combine hS hab no
    rw [hsize, hq, bad.rank] at hle
    have hg := bad.more _ F hpos hmax hF
    change 4 < trianglePackingNumber H + _ at hg
    omega
  obtain ⟨s,⟨u,hu,rfl⟩,t,ht,hgt⟩ := ov
  rw [← Finset.coe_inter,Set.ncard_coe_finset] at hgt
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hxs,hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨hys,hyt⟩ := Finset.mem_inter.mp hy
  obtain ⟨i,hi,hix⟩ := mem_face.mp hxs
  obtain ⟨j,hj,hjy⟩ := mem_face.mp hys
  have hne : i ≠ j := by intro h; exact hxy (hix.symm.trans ((congrArg f h).trans hjy))
  have ht3 := hQ.1 t ht
  have hpair : ({x,y} : Finset V).card = 2 := by simp [hxy]
  obtain ⟨w,hw,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={x,y}) (t:=t)
    (by rw [hpair,ht3.card_eq]; decide)
  have hwx : x ≠ w := by rintro rfl; exact hout (by simp)
  have hwy : y ≠ w := by rintro rfl; exact hout (by simp)
  refine ⟨edge i j, List.mem_flatMap.mpr ⟨u,hu,side_of_two hi hj hne⟩, w, ?_⟩
  by_cases h : i ≤ j
  · simp only [edge,min_eq_left h,max_eq_right h,hix,hjy]
    exact ⟨ht3.1 hxt hyt hxy, ht3.1 hxt hw hwx, ht3.1 hyt hw hwy⟩
  · have h' : j ≤ i := by omega
    simp only [edge,min_eq_right h',max_eq_left h',hix,hjy]
    exact ⟨ht3.1 hyt hxt hxy.symm, ht3.1 hyt hw hwy, ht3.1 hxt hw hwx⟩

theorem counter_of_hyp {G : SimpleGraph V} (rank : trianglePackingNumber G = 4)
    (noDrop : ∀ k (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2*k →
        trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    (htau : ¬triangleCoverNumber G ≤ 2*trianglePackingNumber G) : Counter G := by
  classical
  refine ⟨rank,fun k F hk h4 hF => ?_⟩
  by_cases hlt : k < 4
  · simpa only [rank] using noDrop k F hk (rank ▸ hlt) hF
  have he : k = 4 := by omega
  subst k
  let H := G.deleteEdges (F : Set (Sym2 V))
  have hex : ∃ t : Finset V, H.IsNClique 3 t := by
    by_contra! hall
    have hfree : H.CliqueFree 3 := hall
    have hle := cover_le_deleteEdges_add G F
    change triangleCoverNumber G ≤ triangleCoverNumber H + F.card at hle
    rw [triangleCoverNumber_eq_zero H hfree] at hle
    rw [rank] at htau; omega
  obtain ⟨t,ht⟩ := hex
  have hp : IsTrianglePacking H {t} := by
    constructor
    · rintro _ rfl; exact ht
    · rintro _ rfl _ rfl ne; exact (ne rfl).elim
  have hle := packing_le H hp
  rw [Set.ncard_singleton] at hle
  change 4 < trianglePackingNumber H + 4
  omega

omit [Fintype V] in
theorem label_vertex {f : Nat → V} {n : Nat} (hin : distinct f n) (w : V) :
    ∃ j ≤ n, ∃ g : Nat → V, g j = w ∧ (∀ i < n, g i = f i) ∧ distinct g (max n (j+1)) := by
  classical
  by_cases h : ∃ i < n, f i = w
  · obtain ⟨j,hj,h⟩ := h
    exact ⟨j,by omega,f,h,fun _ _ => rfl,by simpa [max_eq_left (show j+1 ≤ n by omega)] using hin⟩
  · let g (i : Nat) := if i = n then w else f i
    have agree (i) (hi : i < n) : g i = f i := by simp [g,ne_of_lt hi]
    refine ⟨n,le_rfl,g,by simp [g],agree,?_⟩
    intro a ha b hb he
    by_cases h1 : a = n
    · subst a
      by_contra ne
      have hbn : b < n := by omega
      exact h ⟨b,hbn,(agree b hbn).symm.trans (he.symm.trans (by simp [g]))⟩
    · have han : a < n := by omega
      by_cases h2 : b = n
      · subst b
        exact (h ⟨a,han,(agree a han).symm.trans (he.trans (by simp [g]))⟩).elim
      · have hbn : b < n := by omega
        exact hin a han b hbn ((agree a han).symm.trans (he.trans (agree b hbn)))

def bounded (n : Nat) (es : List Edge) : Prop := ∀ e ∈ es, e.1 < n ∧ e.2 < n
instance (n : Nat) (es : List Edge) : Decidable (bounded n es) := by unfold bounded; infer_instance

def allowed (F : List Edge) (t : Tri) : Prop :=
  t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ ∀ e ∈ sides t, e ∉ F
instance (F : List Edge) (t : Tri) : Decidable (allowed F t) := by unfold allowed; infer_instance

def moves (n : Nat) (ps : List Tri) (F : List Edge) : List Tri :=
  ((ps.flatMap sides).flatMap (fun e => (List.range (n+1)).map (fun j => (e.1,e.2,j)))).filter
    (fun t => decide (allowed F t))

omit [Fintype V] in
theorem real_three {G : SimpleGraph V} {f : Nat → V} (i j k)
    (hab : G.Adj (f i) (f j)) (hac : G.Adj (f i) (f k)) (hbc : G.Adj (f j) (f k)) :
    real G f (sides (i,j,k)) := by
  intro e he
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rw [sym_edge]
  · exact hab
  · exact hac
  · exact hbc

/-- Lift a local escape to the old labels and at most one fresh label. -/
theorem extend {G : SimpleGraph V} (bad : Counter G) {n : Nat} {es pay : List Edge}
    {f : Nat → V} (hin : distinct f n) (hadj : real G f es) {ps : List Tri}
    (hok : PackOK n es ps) (hpos : 1 ≤ ps.length) (hmax : ps.length ≤ 4)
    (hc : pay.length ≤ 2*ps.length) (hb : bounded n (es ++ pay)) :
    ∃ t ∈ moves n ps pay, ∃ g : Nat → V,
       distinct g (max n (t.2.2+1)) ∧ real G g (sides t ++ es) := by
  classical
  let F := (pay.map (sym f)).toFinset
  have hF : F.card ≤ 2*ps.length := (List.toFinset_card_le _).trans (by simpa using hc)
  let H := G.deleteEdges (F : Set (Sym2 V))
  obtain ⟨⟨a,b⟩,he,w,hab,haw,hbw⟩ := escape bad hin hadj hok hpos hmax F hF
  obtain ⟨u,hu,he'⟩ := List.mem_flatMap.mp he
  have he0 := (hok.1 u hu).2 _ he'
  have ⟨ha,hb'⟩ := hb _ (List.mem_append_left _ he0)
  obtain ⟨j,hj,g,hw,agree,hnew⟩ := label_vertex hin w
  have haga := agree a ha
  have hagb := agree b hb'
  let t : Tri := (a,b,j)
  have ht : real H g (sides t) := real_three a b j (by simpa only [haga,hagb] using hab)
    (by simpa only [haga,hw] using haw) (by simpa only [hagb,hw] using hbw)
  have mapOld (e : Edge) (he : e ∈ es ++ pay) : sym g e = sym f e := by
    obtain ⟨h1,h2⟩ := hb e he
    simp [sym,agree _ h1,agree _ h2]
  have hallowed : allowed pay t := by
    refine ⟨?_,?_,?_⟩
    · intro eq; change j = a at eq
      have ht' : f a = w := haga.symm.trans (eq ▸ hw)
      exact haw.ne ht'
    · intro eq; change j = b at eq
      have ht' : f b = w := hagb.symm.trans (eq ▸ hw)
      exact hbw.ne ht'
    · intro e hes hep
      have hmem : sym g e ∈ F := by
        rw [mapOld e (List.mem_append_right _ hep)]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,hep,rfl⟩)
      have hh := ht e hes
      change (G.deleteEdges (F : Set (Sym2 V))).Adj (g e.1) (g e.2) at hh
      exact (SimpleGraph.deleteEdges_adj.mp hh).2 hmem
  refine ⟨t, List.mem_filter.mpr ⟨?_, decide_eq_true hallowed⟩, g, hnew,?_⟩
  · exact List.mem_flatMap.mpr ⟨(a,b),he,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
  · intro e hem
    rcases List.mem_append.mp hem with h | h
    · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) (ht e h)
    · rw [mapOld e (List.mem_append_left _ h)]
      exact hadj e h

/-- Bit `b*(b-1)/2 + a` represents the edge `a,b` for `a < b`. -/
def graphEdges (n mask : Nat) : List Edge :=
  (List.range n).flatMap fun b => ((List.range b).filter fun a =>
    mask.testBit (b*(b-1)/2+a)).map fun a => (a,b)

def block (G : SimpleGraph V) (n : Nat) (es : List Edge) : Prop :=
  ∀ f : Nat → V, distinct f n → real G f es → False
abbrev State := Nat × Nat
def excluded (G : SimpleGraph V) (s : State) := block G s.1 (graphEdges s.1 s.2)

def allBlocked (G : SimpleGraph V) : List State → Prop
  | [] => True
  | s::rest => excluded G s ∧ allBlocked G rest

omit [Fintype V] in
theorem previously_blocked {G : SimpleGraph V} {kids : List State} (h : allBlocked G kids)
    {s : State} (hs : s ∈ kids) : excluded G s := by
  induction kids with
  | nil => simp at hs
  | cons a as ih =>
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

/-- A three-digit numeral encodes three decimal vertex labels, including leading zeros. -/
def readTri (v : Nat) : Tri := (v/100, v/10%10, v%10)
def readEdge (v : Nat) : Edge := (v/10,v%10)
def readPack : Nat → Nat → List Tri
  | 0, _ => []
  | k+1, v => readTri (v%1000) :: readPack k (v/1000)
theorem readPack_length (k v : Nat) : (readPack k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [readPack,ih]

/-- Odd entries carry five disjoint triangles. Even entries select a previously
excluded subgraph in the node's list of children. -/
def response (n : Nat) (es : List Edge) (kids : List State) (t : Tri) (v : Nat) : Bool :=
  if v%2 = 1 then decide (PackOK (max n (t.2.2+1)) (sides t ++ es) (readPack 5 (v/2)))
  else match kids[v/2]? with
  | none => false
  | some s => decide (s.1 ≤ max n (t.2.2+1) ∧ ∀ e ∈ graphEdges s.1 s.2, e ∈ sides t ++ es)

theorem response_sound {G : SimpleGraph V} (bad : Counter G) {n : Nat} {es : List Edge}
    {kids : List State} (hchildren : allBlocked G kids) {t : Tri} {v : Nat}
    (hr : response n es kids t v = true) : block G (max n (t.2.2+1)) (sides t ++ es) := by
  intro f hin hreal
  by_cases h : v%2 = 1
  · simp only [response,if_pos h,decide_eq_true_eq] at hr
    obtain ⟨hp,hsize⟩ := actual_packing hin hreal hr
    have hle := packing_le G hp
    rw [hsize,readPack_length,bad.rank] at hle
    omega
  · simp only [response,if_neg h] at hr
    cases H : kids[v/2]? with
    | none => simp [H] at hr
    | some s =>
      simp only [H,decide_eq_true_eq] at hr
      have hb := previously_blocked hchildren (List.mem_of_getElem? H)
      exact hb f (fun i hi j hj => hin i (Nat.lt_of_lt_of_le hi hr.1) j (Nat.lt_of_lt_of_le hj hr.1))
        (fun e he => hreal e (hr.2 e he))

def replay (n : Nat) (es : List Edge) (kids : List State) : List Tri → List Nat → Bool
  | [], [] => true
  | t::ts, v::vs => response n es kids t v && replay n es kids ts vs
  | _, _ => false

theorem replay_sound {G : SimpleGraph V} (bad : Counter G) {n : Nat} {es : List Edge}
    {kids : List State} (hchildren : allBlocked G kids) {ts : List Tri} {vs : List Nat}
    (h : replay n es kids ts vs = true) {t : Tri} (ht : t ∈ ts) :
    block G (max n (t.2.2+1)) (sides t ++ es) := by
  induction ts generalizing vs with
  | nil => simp at ht
  | cons a as ih =>
    cases vs with
    | nil => simp [replay] at h
    | cons v vs =>
      rw [replay,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact response_sound bad hchildren h.1
      · exact ih h.2 hmem

def checkNode (n mask k packed : Nat) (paid : List Nat) (kids : List State) (vs : List Nat) : Bool :=
  let es := graphEdges n mask
  let ps := readPack k packed
  let pay := paid.map readEdge
  decide (PackOK n es ps ∧ 1 ≤ ps.length ∧ ps.length ≤ 4 ∧ pay.length ≤ 2*ps.length ∧
    bounded n (es ++ pay)) && replay n es kids (moves n ps pay) vs

theorem node {G : SimpleGraph V} (bad : Counter G) (n mask k packed : Nat) (paid : List Nat)
    (kids : List State) (vs : List Nat) (hb : allBlocked G kids)
    (hcheck : checkNode n mask k packed paid kids vs = true) : excluded G (n,mask) := by
  rw [checkNode,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨hpk,hpos,hmax,hbudget,hbound⟩,hreplay⟩ := hcheck
  intro f hin hg
  obtain ⟨t,ht,g,hg',hr⟩ := extend bad hin hg hpk hpos hmax hbudget hbound
  exact replay_sound bad hb hreplay ht g hg' hr

/-! The following lemmas replay the local certificates in dependency order. -/
private theorem h0 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1597311) :=
  node bad 7 1597311 4 456125024013 [1,3,13,24,25,45,46,56] []
    [468250090052027,468250090054027,912468094050027,912468252050027,912468254050027,912468314050027] trivial (by decide +kernel)

private theorem h1 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,24575) :=
  node bad 6 24575 3 145034012 [12,3,4,34,15,25] [(7,1597311)]
    [268250090046033,468250090052027,468292250090027,0] ⟨h0 bad,trivial⟩ (by decide +kernel)

private theorem h2 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1604095) :=
  node bad 7 1604095 4 456125024013 [1,3,13,24,25,45,46,56] []
    [912470248052027,912470248054027,912470248094027,470290252048027,470290254048027,912470314048027] trivial (by decide +kernel)

private theorem h3 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32255) :=
  node bad 6 32255 3 145035012 [12,3,14,24,5,35] [(7,1604095)]
    [270248090046033,470248090052027,470312248090027,0] ⟨h2 bad,trivial⟩ (by decide +kernel)

private theorem h4 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,581119) :=
  node bad 7 581119 3 245123015 [1,23,24,5,15,45] []
    [290252092050027,290254092050027,468290092050027,272248092046031,274248092046031,492250112046029,514248092046031] trivial (by decide +kernel)

private theorem h5 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1105407) :=
  node bad 7 1105407 3 245123014 [1,23,4,14,25,45] []
    [290252112048027,290254112048027,470290112048027,272250112046029,274250112046029,492250112046029,494250112046029] trivial (by decide +kernel)

private theorem h6 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,24063) :=
  node bad 6 24063 2 45012 [1,2,12,45] [(6,24575),(6,32255),(7,581119),(7,1105407)]
    [0,4,2,6] ⟨h1 bad,h3 bad,h4 bad,h5 bad,trivial⟩ (by decide +kernel)

private theorem h7 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,237567) :=
  node bad 7 237567 2 234013 [1,2,12,34] []
    [468270252050029,468252072050029,468252074050029,468270252050029,468252072050029,468274252050029,468270252050029,468252072050029,474268252048031,468290252050027,468252092050027,494268252046031] trivial (by decide +kernel)

private theorem h8 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,245247) :=
  node bad 7 245247 2 235013 [1,2,12,35] []
    [468270252050029,270252072050029,270252074050029,468270252050029,270252072050029,274250070052029,468270252050029,270252072050029,474270252050029,470290252048027,470252112048027,514270252046029] trivial (by decide +kernel)

private theorem h9 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,253439) :=
  node bad 7 253439 2 245014 [1,2,12,45] []
    [468290252050027,290252092050027,290252094050027,468290252050027,290252092050027,294250090052027,468290252050027,290252092050027,494290252050027,470290252048027,290252112048027,514290252048027] trivial (by decide +kernel)

private theorem h10 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,433663) :=
  node bad 7 433663 4 236125024013 [1,2,12,3,13,23,45,36] []
    [472248092050027,472248094050027,472248092050027,494246072050029,472250112048027,472314248050027,472250112048027,514246072048031,472248092050027,472250112048027,534246072050029] trivial (by decide +kernel)

private theorem h11 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,695807) :=
  node bad 7 695807 4 124046025013 [1,2,12,4,14,24,35,46] []
    [472248092050027,492246074050029,472292250048027,492274250046029,492250112046029,492250114046029,492250112046029,514248092046031,472248092050027,492250112046029,492250134046029] trivial (by decide +kernel)

private theorem h12 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19111423) :=
  node bad 8 19111423 1 124 [12,4] []
    [468252074050029,490246074052029,492246074050029,274248094046031,296246074048031,468252074050029,490246074052029,492246074050029,474248094050027,496246074050029] trivial (by decide +kernel)

private theorem h13 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,35888639) :=
  node bad 8 35888639 1 123 [12,3] []
    [468252094050027,470248094052027,472248094050027,274248094046031,276248094046031,468252094050027,470248094052027,472248094050027,474248094050027,476248094050027] trivial (by decide +kernel)

private theorem h14 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,237055) :=
  node bad 7 237055 2 24013 [1,2,13,24] [(7,237567),(7,245247),(7,253439),(7,433663),(7,695807),(8,19111423),(8,35888639)]
    [0,2,6,10,0,4,8,12] ⟨h7 bad,h8 bad,h9 bad,h10 bad,h11 bad,h12 bad,h13 bad,trivial⟩ (by decide +kernel)

private theorem h15 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1220095) :=
  node bad 7 1220095 4 125056024013 [1,2,12,34,5,15,25,56] []
    [472250112048027,512246074048031,472250112048027,274250112046029,492250112046029,512248094046031,492250112046029,494250112046029,472250112048027,492250112046029,512248134046031] trivial (by decide +kernel)

private theorem h16 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,18396388863) :=
  node bad 9 18396388863 3 125024013 [1,2,12,34,35,45] []
    [534246072050029,474250134048027,476250136048027,534246078050029,534272250046029,536474250048027,534476250048027,534278250046029,534248092050027,536250134048027,534250136048027,534248098050027,534248092050027,536494250046029,534496250046029,534498250046029,534250112048027,534314248050027,534316248050027,534318248050027,534250112048027,536514248046031,534516248046031,534518248046031] trivial (by decide +kernel)

private theorem h17 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,142777855) :=
  node bad 8 142777855 4 267125024013 [1,2,12,34,35,45,27,67] [(9,18396388863)]
    [534246072050029,474250134048027,534246076050029,534272250046029,534274250046029,534276250046029,534248092050027,534248094050027,534248096050027,534248092050027,534496250046029,534250112048027,534314248050027,534316248050027,534250112048027,534516248046031,534246072050029,534248092050027,534250112048027,0] ⟨h16 bad,trivial⟩ (by decide +kernel)

private theorem h18 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,171519) :=
  node bad 7 171519 1 26 [2,6] [(7,237055),(7,433663),(7,695807),(7,1220095),(8,142777855)]
    [0,2,4,6,8] ⟨h14 bad,h10 bad,h11 bad,h15 bad,h17 bad,trivial⟩ (by decide +kernel)

private theorem h19 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,466431) :=
  node bad 7 466431 4 236125024013 [1,2,12,3,13,23,45,36] []
    [472292250048027,472248094050027,472292250048027,494272250046029,472312248050027,472314248050027,472312248050027,514272248046031,472292250048027,472312248050027,534272250046029] trivial (by decide +kernel)

private theorem h20 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,728575) :=
  node bad 7 728575 4 146125024013 [1,2,12,4,14,24,35,46] []
    [472292250048027,492246074050029,472292250048027,492274250046029,492312246050029,492314246050029,492312246050029,514292246048031,472292250048027,492312246050029,492334250046029] trivial (by decide +kernel)

private theorem h21 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1252863) :=
  node bad 7 1252863 4 156124025013 [1,2,12,34,5,15,25,56] []
    [472250112048027,312246074050029,472312248050027,512274248046031,492312246050029,512294246048031,492312246050029,494312246050029,472312248050027,492312246050029,512334248046031] trivial (by decide +kernel)

private theorem h22 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,18396421631) :=
  node bad 9 18396421631 3 125024013 [1,2,12,34,35,45] []
    [534272250046029,536474250048027,534476250048027,534246078050029,534272250046029,474334250048027,476336250048027,534278250046029,534292250048027,534248094050027,534248096050027,534248098050027,534292250048027,536494250046029,534496250046029,534498250046029,534312248050027,536334250048027,534336250048027,534318248050027,534312248050027,536514248046031,534516248046031,534518248046031] trivial (by decide +kernel)

private theorem h23 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,142810623) :=
  node bad 8 142810623 4 267125024013 [1,2,12,34,35,45,27,67] [(9,18396421631)]
    [534272250046029,534246074050029,534246076050029,534272250046029,474334250048027,534276250046029,534292250048027,534248094050027,534248096050027,534292250048027,534496250046029,534312248050027,534314248050027,534316248050027,534312248050027,534516248046031,534272250046029,534292250048027,534312248050027,0] ⟨h22 bad,trivial⟩ (by decide +kernel)

private theorem h24 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,204287) :=
  node bad 7 204287 1 126 [12,16] [(7,237055),(7,466431),(7,728575),(7,1252863),(8,142810623)]
    [0,2,4,6,8] ⟨h14 bad,h19 bad,h20 bad,h21 bad,h23 bad,trivial⟩ (by decide +kernel)

private theorem h25 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1129983) :=
  node bad 7 1129983 3 235024013 [1,3,13,24,25,35] []
    [470252112048027,470312248054027,470312248090027,292250112048027,312248094050027,472312248050027,474312248050027] trivial (by decide +kernel)

private theorem h26 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1122303) :=
  node bad 7 1122303 2 234013 [1,3,13,24] [(7,1129983)]
    [0,472312248050027,474312248050027,490312268070025,692312248050027,694312248050027] ⟨h25 bad,trivial⟩ (by decide +kernel)

private theorem h27 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1138175) :=
  node bad 7 1138175 3 245023014 [1,23,4,14,25,45] []
    [290252112048027,312248090054027,470312248090027,272250112046029,312246074050029,492312246050029,494312246050029] trivial (by decide +kernel)

private theorem h28 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1121791) :=
  node bad 7 1121791 2 24013 [1,2,13,24] [(7,1122303),(7,1129983),(7,1138175)]
    [0,2,272250112046029,312246074050029,0,4,292250112048027,312248094050027] ⟨h26 bad,h25 bad,h27 bad,trivial⟩ (by decide +kernel)

private theorem h29 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,7679) :=
  node bad 6 7679 3 125024013 [1,3,13,4,24,25] [(6,24063),(7,171519),(7,204287),(7,1121791)]
    [2,4,0,6] ⟨h6 bad,h18 bad,h24 bad,h28 bad,trivial⟩ (by decide +kernel)

private theorem h30 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1327071) :=
  node bad 7 1327071 4 356125024013 [2,13,4,24,15,35,36,56] []
    [268250070048033,268250070048035,712268074048031,712268252048031,712268254048031,712514268048031] trivial (by decide +kernel)

private theorem h31 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,16383) :=
  node bad 6 16383 3 135034012 [12,3,4,34,15,25] [(7,1327071)]
    [268250070048033,468250070052029,468272250070029,0] ⟨h30 bad,trivial⟩ (by decide +kernel)

private theorem h32 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32767) :=
  node bad 6 32767 4 245135034012 [1,23,4,14,25,35] []
    [470248090052027,470290252048027,470268090072025,692470290048027,470290272068025,490312268070025,492470290068025,912468270050029] trivial (by decide +kernel)

private theorem h33 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,310271) :=
  node bad 7 310271 3 234125014 [1,23,4,24,34,15] []
    [468292270072025,468294270072025,468272250052029,468270254072029,468270072050029,512468270072025,514468270072025] trivial (by decide +kernel)

private theorem h34 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,572415) :=
  node bad 7 572415 4 235134046012 [12,13,23,4,5,45,6,46] []
    [270248092046035,470248092054027,468294270092025,694470248092027,512468270092025,514468270092025,712468250092027,714468250092027] trivial (by decide +kernel)

private theorem h35 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15359) :=
  node bad 6 15359 2 34012 [1,2,12,34] [(6,16383),(6,32767),(7,310271),(7,572415)]
    [0,4,2,6] ⟨h31 bad,h32 bad,h33 bad,h34 bad,trivial⟩ (by decide +kernel)

private theorem h36 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1210879) :=
  node bad 7 1210879 2 24013 [2,13,4,24] []
    [512270248090047,470290252048027,512270248046035,512270248090047,712490246052029,512290246074049] trivial (by decide +kernel)

private theorem h37 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,31231) :=
  node bad 6 31231 3 245135012 [1,2,13,24,15,35] [(6,32255),(7,1210879),(7,1604095)]
    [470290252048027,2,0,4] ⟨h3 bad,h36 bad,h2 bad,trivial⟩ (by decide +kernel)

private theorem h38 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,343039) :=
  node bad 7 343039 2 123024 [12,13,23,4] []
    [468272250070029,468272250052029,468272250054029,470290272068025,472292270068025,494470272068025] trivial (by decide +kernel)

private theorem h39 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,473599) :=
  node bad 7 473599 4 236125024013 [1,2,12,3,13,23,4,56] []
    [470290252048027,472292250048027,494272250046029,470290252048027,470314252048027,470290252048027,514270252046029,472292250048027,534272250046029,472292270068025,734470252048027] trivial (by decide +kernel)

private theorem h40 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1391103) :=
  node bad 7 1391103 3 235024013 [1,3,13,24,25,36] []
    [470312248052027,470312248054027,470312248090027,712292250048027,470312248094027,712474250048027,470290272068025,714272250046029] trivial (by decide +kernel)

private theorem h41 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,159726079) :=
  node bad 8 159726079 1 367 [23,36] []
    [734470248054027,474334250048027,734494270068025,714272250046029,756272250046029,474250134048027,474334250048027,734470252048027,734494292270025,712474250048027,1356474250048027] trivial (by decide +kernel)

private theorem h42 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,25508351) :=
  node bad 8 25508351 3 237136012 [1,2,12,3,13,23] [(8,159726079)]
    [474292250048027,712474250048027,474334250048027,474336250048027,474292270068025,712474250048027,0,736474250048027,494272250046029,714272250046029,734470252048027,556272250046029,494470272068025,714272250046029,0,756272250046029] ⟨h41 bad,trivial⟩ (by decide +kernel)

private theorem h43 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,342527) :=
  node bad 7 342527 2 235013 [1,3,13,25] [(7,343039),(7,473599),(7,1391103),(8,25508351)]
    [0,2,6,470290272068025,4,714272250046029] ⟨h38 bad,h39 bad,h40 bad,h42 bad,trivial⟩ (by decide +kernel)

private theorem h44 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1128959) :=
  node bad 7 1128959 2 24013 [1,3,13,24] [(7,1129983)]
    [0,470312248052027,470312248054027,470312248090027,470312248092027,470312248094027] ⟨h25 bad,trivial⟩ (by decide +kernel)

private theorem h45 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,14847) :=
  node bad 6 14847 2 135012 [1,2,12,35] [(6,15359),(6,31231),(7,342527),(7,1128959)]
    [0,4,2,6] ⟨h35 bad,h37 bad,h43 bad,h44 bad,trivial⟩ (by decide +kernel)

private theorem h46 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,318463) :=
  node bad 7 318463 4 245134036012 [12,3,14,24,5,35,6,36] []
    [290246072048035,490246072054029,468290274072025,694490246072029,512468290072025,514468290072025,912468250072029,914468250072029] trivial (by decide +kernel)

private theorem h47 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,580607) :=
  node bad 7 580607 3 234125013 [1,3,23,24,34,15] []
    [468290272092025,468290274092025,468292250052027,468290254092027,468290092050027,512468290092025,514468290092025] trivial (by decide +kernel)

private theorem h48 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,23551) :=
  node bad 6 23551 2 34012 [1,2,12,34] [(6,24575),(6,32767),(7,318463),(7,580607)]
    [2,4,0,6] ⟨h1 bad,h32 bad,h46 bad,h47 bad,trivial⟩ (by decide +kernel)

private theorem h49 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,613375) :=
  node bad 7 613375 2 124023 [12,3,14,24] []
    [468292250090027,468292250052027,468292250054027,490292270068025,492290272068025,490474292068025] trivial (by decide +kernel)

private theorem h50 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,743935) :=
  node bad 7 743935 4 146125024013 [1,2,12,3,4,14,24,56] []
    [470290252048027,472292250048027,492274250046029,470290252048027,490314252046029,470290252048027,514290252048027,472292250048027,492334250046029,492290272068025,934290252048027] trivial (by decide +kernel)

private theorem h51 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1661439) :=
  node bad 7 1661439 3 245023014 [1,23,4,14,25,46] []
    [490312246052029,490312246054029,470312248090027,912272250046029,490312246074029,912494250046029,490292270068025,914292250048027] trivial (by decide +kernel)

private theorem h52 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,176773631) :=
  node bad 8 176773631 1 467 [24,46] []
    [934490246054029,934290254048027,934474290068025,914292250048027,956292250048027,292250134048027,934290254048027,534292250048027,934474290272025,914292250048027,1356292250048027] trivial (by decide +kernel)

private theorem h53 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42555903) :=
  node bad 8 42555903 3 247146012 [1,2,12,4,14,24] [(8,176773631)]
    [494272250046029,912494250046029,934290254048027,494336250046029,494290272068025,912494250046029,0,936494250046029,474292250048027,914292250048027,534292250048027,556292250048027,490474292068025,914292250048027,0,956292250048027] ⟨h52 bad,trivial⟩ (by decide +kernel)

private theorem h54 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,612863) :=
  node bad 7 612863 2 245014 [1,4,14,25] [(7,613375),(7,743935),(7,1661439),(8,42555903)]
    [0,2,6,490292270068025,4,914292250048027] ⟨h49 bad,h50 bad,h51 bad,h53 bad,trivial⟩ (by decide +kernel)

private theorem h55 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1137151) :=
  node bad 7 1137151 2 23014 [1,23,4,14] [(7,1138175)]
    [0,490312246052029,490312246054029,470312248090027,490312246072029,490312246074029] ⟨h27 bad,trivial⟩ (by decide +kernel)

private theorem h56 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,23039) :=
  node bad 6 23039 2 145012 [1,2,12,45] [(6,23551),(6,31231),(7,612863),(7,1137151)]
    [0,4,2,6] ⟨h48 bad,h37 bad,h54 bad,h55 bad,trivial⟩ (by decide +kernel)

private theorem h57 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1195903) :=
  node bad 7 1195903 3 135034012 [1,2,12,34,15,35] []
    [472270112068025,512468270074025,512468270090025,492270112068025,512468094070025,512468272070025,512468274070025] trivial (by decide +kernel)

private theorem h58 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1187711) :=
  node bad 7 1187711 2 123034 [12,13,23,4] [(7,1195903)]
    [0,472250112048027,512246074048031,512468270090025,692512246048031,694512246048031] ⟨h57 bad,trivial⟩ (by decide +kernel)

private theorem h59 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1195519) :=
  node bad 7 1195519 3 135023014 [2,3,23,14,15,35] []
    [470252112048027,512270248046035,512270248090047,492250112046029,512248094046031,472312248050027,512274248046031] trivial (by decide +kernel)

private theorem h60 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1203711) :=
  node bad 7 1203711 3 145024013 [2,13,4,24,15,45] []
    [290252112048027,512248090046035,512270248090047,472250112048027,512246074048031,492312246050029,512294246048031] trivial (by decide +kernel)

private theorem h61 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1187327) :=
  node bad 7 1187327 2 24013 [1,2,13,24] [(7,1187711),(7,1195519),(7,1203711)]
    [0,2,472250112048027,512246074048031,0,4,492250112046029,512248094046031] ⟨h58 bad,h59 bad,h60 bad,trivial⟩ (by decide +kernel)

private theorem h62 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1194495) :=
  node bad 7 1194495 2 23014 [2,3,23,14] [(7,1195519)]
    [0,470312248052027,512270248046035,512270248090047,512270248092047,512270248094047] ⟨h59 bad,trivial⟩ (by decide +kernel)

private theorem h63 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1202687) :=
  node bad 7 1202687 2 24013 [2,13,4,24] [(7,1203711)]
    [0,490312246052029,512290246048035,512270248090047,512290246072049,512290246074049] ⟨h60 bad,trivial⟩ (by decide +kernel)

private theorem h64 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1268223) :=
  node bad 7 1268223 3 256145012 [2,13,14,15,45,26] []
    [490312246052029,512290246048035,512290254048027,470290252048027,514290252048027,290252112048027,470290252048027,1134290252048027] trivial (by decide +kernel)

private theorem h65 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1776127) :=
  node bad 7 1776127 3 256146012 [2,13,14,25,16,46] []
    [492312246050029,512292246048035,512292254048027,472292250048027,534292250048027,292250112048027,472292250048027,1134292250048027] trivial (by decide +kernel)

private theorem h66 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,39000575) :=
  node bad 8 39000575 2 256124 [12,14,24,56] []
    [512294246048031,470294252048027,514294252048027,516294252048027,512294246048033,472294250048027,534294250048027,536294250048027] trivial (by decide +kernel)

private theorem h67 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,72555007) :=
  node bad 8 72555007 4 157126024013 [2,13,4,24,15,26,17,57] []
    [512314248046033,512314248046037,470314252048027,512314272046029,512314246074029,512314246076029,512314256048027,512314248046033,512314292048027,512336314048027] trivial (by decide +kernel)

private theorem h68 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,139663871) :=
  node bad 8 139663871 4 167125024013 [2,13,4,24,25,16,17,67] []
    [512334248046031,512334248046037,512334270046029,472334250048027,512334246074029,512334246076029,512334256048027,512334248046031,512334290048027,512334316048027] trivial (by decide +kernel)

private theorem h69 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1251839) :=
  node bad 7 1251839 3 156124013 [1,12,3,13,24,56] [(7,1268223),(7,1776127),(8,39000575),(8,72555007),(8,139663871)]
    [0,2,4,0,6,2,8] ⟨h64 bad,h65 bad,h66 bad,h67 bad,h68 bad,trivial⟩ (by decide +kernel)

private theorem h70 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,72489855) :=
  node bad 8 72489855 2 34012 [1,2,12,34] []
    [512468314070025,512468314072025,512468314074025,512468314076025,512468314090025,512468314092025,512468314094025,512468314096025] trivial (by decide +kernel)

private theorem h71 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,72489471) :=
  node bad 8 72489471 2 24013 [1,2,13,24] [(8,72489855)]
    [0,512314246070029,512314246072029,512314246074029,512314246076029,0,512314248090027,512314248092027,512314248094027,512314248096027] ⟨h70 bad,trivial⟩ (by decide +kernel)

private theorem h72 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1186303) :=
  node bad 7 1186303 1 125 [12,25] [(7,1187327),(7,1194495),(7,1202687),(7,1251839),(8,72489471)]
    [0,2,4,6,8] ⟨h61 bad,h62 bad,h63 bad,h69 bad,h71 bad,trivial⟩ (by decide +kernel)

private theorem h73 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,6655) :=
  node bad 6 6655 1 125 [12,15] [(6,7679),(6,14847),(6,23039),(7,1186303)]
    [0,2,4,6] ⟨h29 bad,h45 bad,h56 bad,h72 bad,trivial⟩ (by decide +kernel)

private theorem h74 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,343935) :=
  node bad 7 343935 3 235024015 [1,23,4,15,25,35] []
    [470272112068025,470272114068025,470252072048031,470272068054031,468272250070029,492470272068025,494470272068025] trivial (by decide +kernel)

private theorem h75 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1130367) :=
  node bad 7 1130367 4 235156034012 [2,3,23,14,15,45,16,56] []
    [312246070048035,470312254048027,468312092070025,468312094070025,692470312048027,694470312048027,514468312070025,714468312050027] trivial (by decide +kernel)

private theorem h76 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,16255) :=
  node bad 6 16255 2 135012 [1,2,12,35] [(6,16383),(6,32767),(7,343935),(7,1130367)]
    [0,4,2,6] ⟨h31 bad,h32 bad,h74 bad,h75 bad,trivial⟩ (by decide +kernel)

private theorem h77 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,679807) :=
  node bad 7 679807 2 125013 [12,3,15,25] []
    [492268250090047,468252092050027,492250090046035,492268250090047,692490252046031,492274250090047] trivial (by decide +kernel)

private theorem h78 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,24447) :=
  node bad 6 24447 3 245034012 [1,12,3,4,34,25] [(6,24575),(7,679807),(7,1597311)]
    [468250090052027,2,0,4] ⟨h1 bad,h77 bad,h0 bad,trivial⟩ (by decide +kernel)

private theorem h79 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,311167) :=
  node bad 7 311167 2 125023 [2,3,23,15] []
    [468270072050029,470252072048031,470254072048031,468270090072025,472270112068025,514468270072025] trivial (by decide +kernel)

private theorem h80 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,434047) :=
  node bad 7 434047 4 236125024013 [1,2,12,3,13,23,15,46] []
    [468250090052027,468250094052027,468250090052027,494246068052031,468250090052027,472250112048027,514246072048031,472250112048027,534246072048031,472270112068025,734468250052027] trivial (by decide +kernel)

private theorem h81 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,827263) :=
  node bad 7 827263 3 234125013 [1,3,13,24,25,36] []
    [468252092050027,468254092050027,468290092050027,692250112048027,468314092050027,692474250048027,468270090072025,694246072048031] trivial (by decide +kernel)

private theorem h82 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,159686527) :=
  node bad 8 159686527 1 367 [23,36] []
    [474250134048027,734468254050027,694246072048031,734514270068025,756246072048031,474250134048027,474334250048027,734468250052027,692474250048027,734514112068025,1356474250048027] trivial (by decide +kernel)

private theorem h83 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,25468799) :=
  node bad 8 25468799 3 237036012 [1,2,12,3,13,23] [(8,159686527)]
    [692474250048027,474250112048027,474250134048027,474250136048027,692474250048027,474270112068025,0,736474250048027,694246072048031,514246072048031,734468250052027,556246072048031,694246072048031,514468270072025,0,756246072048031] ⟨h82 bad,trivial⟩ (by decide +kernel)

private theorem h84 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,302975) :=
  node bad 7 302975 2 234013 [1,3,13,24] [(7,311167),(7,434047),(7,827263),(8,25468799)]
    [0,2,6,468270090072025,4,694246072048031] ⟨h79 bad,h80 bad,h81 bad,h83 bad,trivial⟩ (by decide +kernel)

private theorem h85 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,565247) :=
  node bad 7 565247 3 234125013 [1,3,13,24,34,25] []
    [468252092050027,468254092050027,468290092050027,292250112048027,314248092050027,472248092050027,474248092050027] trivial (by decide +kernel)

private theorem h86 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,565119) :=
  node bad 7 565119 2 125013 [1,3,13,25] [(7,565247)]
    [0,468252092050027,468254092050027,468290092050027,468312092050027,468314092050027] ⟨h85 bad,trivial⟩ (by decide +kernel)

private theorem h87 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,8063) :=
  node bad 6 8063 2 34012 [1,2,12,34] [(6,16255),(6,24447),(7,302975),(7,565119)]
    [0,4,2,6] ⟨h76 bad,h78 bad,h84 bad,h86 bad,trivial⟩ (by decide +kernel)

private theorem h88 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,588671) :=
  node bad 7 588671 4 245135034012 [2,13,4,24,15,35,6,46] []
    [690250092046035,690492250046033,490270254092047,468270092074025,694490270092025,512468270092025,514468270092025,914468270092025] trivial (by decide +kernel)

private theorem h89 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32639) :=
  node bad 6 32639 3 235034012 [1,2,12,34,35,45] [(7,588671)]
    [468270090072025,0,490472270068025,512468270090025] ⟨h88 bad,trivial⟩ (by decide +kernel)

private theorem h90 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,441215) :=
  node bad 7 441215 4 236135034012 [1,2,12,3,13,23,15,46] []
    [490472270068025,468270094072025,490472270068025,694472250048027,490472270068025,512468270072025,714472250048027,512468270072025,534468270072025,512468270072025,734468250052027] trivial (by decide +kernel)

private theorem h91 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,834431) :=
  node bad 7 834431 3 234046012 [1,23,24,34,25,6] []
    [468250092054027,492470272068025,692470254048027,468270090072025,468270094072025,468292270072025,912468270072025,934468270072025] trivial (by decide +kernel)

private theorem h92 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,145013631) :=
  node bad 8 145013631 1 67 [3,7] []
    [470272134068025,472270134068025,692250134048027,712250134048027,468250136054027,470272134068025,472270134068025,474270134068025,494270134068025,514270134068025,1356468270072025] trivial (by decide +kernel)

private theorem h93 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,10795903) :=
  node bad 8 10795903 3 123036027 [1,2,12,3,13,23] [(8,145013631)]
    [468270094072025,468270114072025,0,468270156072025,468270094072025,514468270072025,472270134068025,556468270072025,468250092054027,468250112054027,0,468250136054027,468250092054027,712468250054027,474270134068025,736468250054027] ⟨h92 bad,trivial⟩ (by decide +kernel)

private theorem h94 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,310143) :=
  node bad 7 310143 2 24013 [1,3,13,24] [(7,311167),(7,441215),(7,834431),(8,10795903)]
    [0,2,6,468270090072025,4,468270094072025] ⟨h79 bad,h90 bad,h91 bad,h93 bad,trivial⟩ (by decide +kernel)

private theorem h95 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,572287) :=
  node bad 7 572287 1 235 [23,15] [(7,565119),(7,588671)]
    [0,2,512468270092025,514468270092025,0,2,712468250092027,714468250092027] ⟨h86 bad,h88 bad,trivial⟩ (by decide +kernel)

private theorem h96 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15231) :=
  node bad 6 15231 2 34012 [1,2,12,34] [(6,16255),(6,32639),(7,310143),(7,572287)]
    [0,4,2,6] ⟨h76 bad,h89 bad,h94 bad,h95 bad,trivial⟩ (by decide +kernel)

private theorem h97 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,326527) :=
  node bad 7 326527 2 345125 [12,34,35,45] []
    [468270090072025,712490246068033,690314246072049,468270090072025,490472270068025,514468270072025] trivial (by decide +kernel)

private theorem h98 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,31615) :=
  node bad 6 31615 3 235034012 [1,2,12,34,25,35] [(6,32639),(7,326527),(7,588671)]
    [2,0,4,490472270068025] ⟨h89 bad,h97 bad,h88 bad,trivial⟩ (by decide +kernel)

private theorem h99 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1138559) :=
  node bad 7 1138559 4 245156034012 [1,23,24,34,5,15,16,56] []
    [468250090052027,468250090054027,468312254050027,490272112068025,468312090074025,468312092050027,468312094050027,514468312090025,914468312050027] trivial (by decide +kernel)

private theorem h100 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1694591) :=
  node bad 7 1694591 3 156046012 [1,3,13,4,15,46] []
    [468312092050027,912468250052027,468250092054027,490312268092025,912468250052027,468312254092027,912468250052027,468312092050027,490312134068025,912468250052027,912334250048027,468312092050027,912468250052027,912470272068025,1134468250092027] trivial (by decide +kernel)

private theorem h101 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1170303) :=
  node bad 7 1170303 1 156 [15,16] [(7,1138559),(7,1694591)]
    [0,490312246068053,712490246068033,2,1134490246068033] ⟨h99 bad,h100 bad,trivial⟩ (by decide +kernel)

private theorem h102 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1137535) :=
  node bad 7 1137535 2 34012 [12,3,4,34] [(7,1138559),(7,1170303)]
    [0,2,490312246068035,0,490312246068053,490312246068055] ⟨h99 bad,h101 bad,trivial⟩ (by decide +kernel)

private theorem h103 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,23423) :=
  node bad 6 23423 1 125 [12,25] [(6,23551),(6,24447),(6,31615),(7,1137535)]
    [2,4,0,6] ⟨h48 bad,h78 bad,h98 bad,h102 bad,trivial⟩ (by decide +kernel)

private theorem h104 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1194879) :=
  node bad 7 1194879 2 34012 [1,2,12,34] [(7,1195903)]
    [0,512468270072025,512468270074025,512468270090025,512468270092025,512468270094025] ⟨h57 bad,trivial⟩ (by decide +kernel)

private theorem h105 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1268607) :=
  node bad 7 1268607 3 245126023 [12,3,24,25,45,16] []
    [490312246068053,490312246068055,490472312068025,490474312068025,490312246068053,490472312068025,534490312068025] trivial (by decide +kernel)

private theorem h106 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1776511) :=
  node bad 7 1776511 3 246125023 [12,3,24,15,26,46] []
    [492312246068051,492312246068055,492470312068025,492474312068025,492312246068051,492470312068025,514492312068025] trivial (by decide +kernel)

private theorem h107 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43195263) :=
  node bad 8 43195263 1 156 [12,56] []
    [512494246068031,512494270068025,512494290068025,512494314068025,512494316068025,512494246068033,512494272068025,512494292068025,512494334068025,512494336068025] trivial (by decide +kernel)

private theorem h108 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76749695) :=
  node bad 8 76749695 2 34012 [1,2,12,34] []
    [514468312070025,514472312068025,514468312074025,514468312076025,514468312090025,514492312068025,514468312094025,514468312096025] trivial (by decide +kernel)

private theorem h109 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,143858559) :=
  node bad 8 143858559 2 34012 [1,2,12,34] []
    [534470312068025,534468312072025,534468312074025,534468312076025,534490312068025,534468312092025,534468312094025,534468312096025] trivial (by decide +kernel)

private theorem h110 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1252223) :=
  node bad 7 1252223 3 256234012 [1,2,12,23,34,56] [(7,1268607),(7,1776511),(8,43195263),(8,76749695),(8,143858559)]
    [0,2,4,0,6,2,8] ⟨h105 bad,h106 bad,h107 bad,h108 bad,h109 bad,trivial⟩ (by decide +kernel)

private theorem h111 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1186687) :=
  node bad 7 1186687 1 125 [12,25] [(7,1187711),(7,1194879),(7,1202687),(7,1252223),(8,72489855)]
    [0,2,4,6,8] ⟨h58 bad,h104 bad,h63 bad,h110 bad,h70 bad,trivial⟩ (by decide +kernel)

private theorem h112 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,7039) :=
  node bad 6 7039 1 125 [12,15] [(6,8063),(6,15231),(6,23423),(7,1186687)]
    [0,2,4,6] ⟨h87 bad,h96 bad,h103 bad,h111 bad,trivial⟩ (by decide +kernel)

private theorem h113 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,359807) :=
  node bad 7 359807 4 245136035012 [2,13,14,34,5,25,16,36] []
    [272250090046035,490272254046031,470272090074025,714490272046031,492470272090025,494470272090025,912470272048031,914470272048031] trivial (by decide +kernel)

private theorem h114 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1146239) :=
  node bad 7 1146239 3 235024013 [1,13,23,4,25,35] []
    [470312090072025,470312090074025,470252112048027,470312090054027,470312248090027,492470312090025,494470312090025] trivial (by decide +kernel)

private theorem h115 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32127) :=
  node bad 6 32127 2 135012 [1,2,12,35] [(6,32255),(6,32767),(7,359807),(7,1146239)]
    [2,4,0,6] ⟨h3 bad,h32 bad,h113 bad,h114 bad,trivial⟩ (by decide +kernel)

private theorem h116 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,580991) :=
  node bad 7 580991 2 123015 [1,23,5,15] [(7,581119)]
    [0,490252092046031,490254092046031,468290092050027,490272092046031,490274092046031] ⟨h4 bad,trivial⟩ (by decide +kernel)

private theorem h117 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1113471) :=
  node bad 7 1113471 2 123025 [2,13,5,25] []
    [470290112048027,470252112048027,470254112048027,490270112068025,512270090072025,490474270112025] trivial (by decide +kernel)

private theorem h118 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1236351) :=
  node bad 7 1236351 4 125056024013 [1,2,12,13,5,15,25,46] []
    [468250090052027,472250112048027,512246074048031,468250090052027,490246094052031,468250090052027,494250090052027,472250112048027,512246134048031,512270090072025,1134250090052027] trivial (by decide +kernel)

private theorem h119 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1629567) :=
  node bad 7 1629567 3 245123015 [1,23,24,5,15,56] []
    [490252092046031,490254092046031,468290092050027,490272092046031,490274092046031,912514246048031,490270112068025,914250112048027] trivial (by decide +kernel)

private theorem h120 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,210820479) :=
  node bad 8 210820479 1 567 [25,56] []
    [1134250090054027,1134490254046031,1134490474070025,914250112048027,1156250112048027,1134250090054027,334250112048027,534250112048027,1134474090072025,914250112048027,1356250112048027] trivial (by decide +kernel)

private theorem h121 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76602751) :=
  node bad 8 76602751 3 257056012 [1,2,12,5,15,25] [(8,210820479)]
    [514246072048031,912514246048031,1134250090054027,514246136048031,514270090072025,912514246048031,0,1136514246048031,474250112048027,914250112048027,534250112048027,556250112048027,490474270112025,914250112048027,0,1156250112048027] ⟨h120 bad,trivial⟩ (by decide +kernel)

private theorem h122 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1105279) :=
  node bad 7 1105279 2 245015 [1,24,5,15] [(7,1113471),(7,1236351),(7,1629567),(8,76602751)]
    [0,2,6,490270112068025,4,914250112048027] ⟨h117 bad,h118 bad,h119 bad,h121 bad,trivial⟩ (by decide +kernel)

private theorem h123 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,23935) :=
  node bad 6 23935 2 45012 [1,2,12,45] [(6,24447),(6,32127),(7,580991),(7,1105279)]
    [0,4,2,6] ⟨h78 bad,h115 bad,h116 bad,h122 bad,trivial⟩ (by decide +kernel)

private theorem h124 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,588287) :=
  node bad 7 588287 4 245135046012 [1,23,4,14,25,35,6,46] []
    [470248092054027,470290252048027,470290254048027,490292270072025,470290274092025,470312248092027,470314248092027,494470290092025,914470248092027] trivial (by decide +kernel)

private theorem h125 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,907743) :=
  node bad 7 907743 3 245046012 [1,2,12,3,45,46] []
    [490292094072025,292250112048027,292250134048027,468290272092025,494290272092025,490292270072025,512290272092025,514290272092025] trivial (by decide +kernel)

private theorem h126 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,645631) :=
  node bad 7 645631 3 245046023 [1,2,12,4,14,24] [(7,588287),(7,907743),(7,1661439)]
    [270248090046033,2,290246074048033,0,472292250048027,474292250048027,2,292250112048027,292250134048027,468290272092025,4,934290246048033,0,490312246052029,514290246048033,490292270068025,4,914292250048027] ⟨h124 bad,h125 bad,h51 bad,trivial⟩ (by decide +kernel)

private theorem h127 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,973311) :=
  node bad 7 973311 1 145 [14,25] []
    [472248092050027,492470290072025,512290272092025,490472314092025,472248092050027,490472270068025,912472250048027,914472250048027] trivial (by decide +kernel)

private theorem h128 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1759615) :=
  node bad 7 1759615 3 246125023 [2,12,3,15,25,46] []
    [912468250052027,912472250048027,912474250048027,912468250052027,912494250052027,912472250048027,912534250048027] trivial (by decide +kernel)

private theorem h129 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,711167) :=
  node bad 7 711167 3 145046013 [1,2,12,4,14,24] [(7,588287),(7,973311),(7,1759615)]
    [470248090052027,2,490246074052029,0,472292250048027,492274250046029,2,492250112046029,492250134046029,490472268092025,4,934490246052029,0,490312246052029,490314246052029,492470290068025,4,914492250046029] ⟨h124 bad,h127 bad,h128 bad,trivial⟩ (by decide +kernel)

private theorem h130 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,712063) :=
  node bad 7 712063 3 246045012 [12,3,4,5,45,26] []
    [490252092046031,492250090046035,492250090054027,468250090052027,494250090052027,290252092050027,468250090052027,934250090052027] trivial (by decide +kernel)

private theorem h131 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,719231) :=
  node bad 7 719231 3 245123026 [2,13,24,25,45,6] []
    [490270252092047,490472270092025,534490270092025,490270252092047,490270254092047,490472270092025,490474270092025] trivial (by decide +kernel)

private theorem h132 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,72014207) :=
  node bad 8 72014207 2 245046 [24,25,45,6] []
    [490314246052029,490314246068053,490314094052027,490314096052027,490314292052027,490472314068025,934490314052027,936490314052027] trivial (by decide +kernel)

private theorem h133 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,711039) :=
  node bad 7 711039 1 125 [12,25] [(7,711167),(7,712063),(7,719231),(7,1759615),(8,72014207)]
    [2,4,0,6,8] ⟨h129 bad,h130 bad,h131 bad,h128 bad,h132 bad,trivial⟩ (by decide +kernel)

private theorem h134 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,908159) :=
  node bad 7 908159 2 125013 [12,3,24,16] []
    [468290272092025,490272092046031,272250092046035,468290272092025,692490270046033,692274250046033,490272092046031,692490270046033,468290272092025,490314272068025,490272092046031,692490270046033,490472312068025,514468272092025] trivial (by decide +kernel)

private theorem h135 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19716991) :=
  node bad 8 19716991 1 125 [12,24] []
    [692246074048031,468270092074025,490268092074025,468272092074025,468314092074025,468316092074025,692246074048031,468270092074025,512468092074025,514468092074025,516468092074025] trivial (by decide +kernel)

private theorem h136 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,842623) :=
  node bad 7 842623 3 234036012 [1,12,23,24,34,6] [(7,827263),(7,908159),(8,19716991)]
    [0,468250092054027,468270090072025,4,2,912468270072025,734468250092027] ⟨h81 bad,h134 bad,h135 bad,trivial⟩ (by decide +kernel)

private theorem h137 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1702271) :=
  node bad 7 1702271 3 156046012 [1,3,13,4,15,56] []
    [490312092070025,912470252048027,470312092054027,470312248092027,912470252048027,470312254048027,912470252048027,912250134048027,470312248092027,912470252048027,912470272068025,934470312048027,912470252048027,470312248092027,490334270092025] trivial (by decide +kernel)

private theorem h138 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1694079) :=
  node bad 7 1694079 4 245156046012 [1,2,12,3,13,45,46,56] [(7,1694591),(7,1702271)]
    [912250094046033,912250134048027,912314246048033,912334250048027,0,912494250046033,2,912514246048033] ⟨h100 bad,h137 bad,trivial⟩ (by decide +kernel)

private theorem h139 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,203217279) :=
  node bad 8 203217279 1 36 [3,4] []
    [1134490272092025,1134490472092025,1134490092046031,912250134048027,912250136048027,1134490272092025,1134490472092025,1134692250048027,1134490270072025,912734250048027,1134736490092025] trivial (by decide +kernel)

private theorem h140 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1890687) :=
  node bad 7 1890687 3 456125036 [12,3,35,45,16,46] [(8,203217279)]
    [912472250048027,912246072048031,912250134048027,912472250048027,912734250048027,912246072048031,912314246072049,912246072048031,912472250048027,912514246072049,912246072048031,912472250048027,0] ⟨h139 bad,trivial⟩ (by decide +kernel)

private theorem h141 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1628543) :=
  node bad 7 1628543 1 46 [4,46] [(7,1629567),(7,1694079),(7,1759615),(7,1890687)]
    [2,4,6,0,912250134048027] ⟨h119 bad,h138 bad,h128 bad,h140 bad,trivial⟩ (by decide +kernel)

private theorem h142 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,168417663) :=
  node bad 8 168417663 3 125023016 [1,2,12,24,6,16] []
    [934490246068033,934250090046033,934246074048033,934246076048033,934490270046033,934472250048027,934474250048027,934476250048027,934490270046033,934290246048033,914334250048027,934490316046033,934490270046033,934490312052027,934514246048033,934516246048033] trivial (by decide +kernel)

private theorem h143 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,168483199) :=
  node bad 8 168483199 2 125013 [2,13,25,16] []
    [934490246052029,934250090052027,934490246052035,934490246052037,934468250052027,934250090052027,934472250048027,934490246074053,934490246076053,934490246052029,934490254052027,934490256052027,934250090052027,934490246052029,934490314052027,934490316052027] trivial (by decide +kernel)

private theorem h144 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,168614271) :=
  node bad 8 168614271 1 125 [12,24] []
    [934246072048031,934490270072025,934490246072029,934490312072025,934490314072025,934490316072025,934246072048031,934490270072025,912472250048027,934514246072049,934516246072049] trivial (by decide +kernel)

private theorem h145 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,170449279) :=
  node bad 8 170449279 2 467024 [2,4,24,67] []
    [292250134048027,692250134048027,912250134048027,936250134048027,294250134048027,694250134048027,914250134048027,956250134048027] trivial (by decide +kernel)

private theorem h146 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,168352127) :=
  node bad 8 168352127 1 46 [4,46] [(8,168417663),(8,168483199),(8,168614271),(8,170449279)]
    [0,2,4,934250112048027,6,934250136048027] ⟨h142 bad,h143 bad,h144 bad,h145 bad,trivial⟩ (by decide +kernel)

private theorem h147 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,579967) :=
  node bad 7 579967 1 46 [4,6] [(7,645631),(7,711039),(7,842623),(7,1628543),(8,168352127)]
    [0,2,4,6,8] ⟨h126 bad,h133 bad,h136 bad,h141 bad,h146 bad,trivial⟩ (by decide +kernel)

private theorem h148 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,22911) :=
  node bad 6 22911 1 24 [2,24] [(6,23039),(6,23423),(6,23935),(7,579967)]
    [0,2,4,6] ⟨h56 bad,h103 bad,h123 bad,h147 bad,trivial⟩ (by decide +kernel)

private theorem h149 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,663551) :=
  node bad 7 663551 3 134023015 [2,3,23,14,34,15] []
    [468252092050027,492268250046035,492268250090047,492250112046029,492250114046029,472292250048027,492274250046029] trivial (by decide +kernel)

private theorem h150 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,670719) :=
  node bad 7 670719 3 135034012 [1,2,12,4,34,35] []
    [492470268072025,492470268074025,472292270068025,492470274068025,492470290068025,512292270068025,492470314068025] trivial (by decide +kernel)

private theorem h151 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,670207) :=
  node bad 7 670207 2 135023 [2,3,23,15] [(7,670719)]
    [0,472292250048027,492274250046029,492470290068025,712492250046029,714492250046029] ⟨h150 bad,trivial⟩ (by decide +kernel)

private theorem h152 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,679423) :=
  node bad 7 679423 3 145025013 [2,13,14,5,25,45] []
    [290252092050027,492250090046035,492268250090047,472248092050027,492246074050029,492312246050029,492314246050029] trivial (by decide +kernel)

private theorem h153 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,663039) :=
  node bad 7 663039 2 25013 [1,2,13,25] [(7,663551),(7,670207),(7,679423)]
    [0,2,472248092050027,492246074050029,2,4,492250112046029,492250114046029] ⟨h149 bad,h151 bad,h152 bad,trivial⟩ (by decide +kernel)

private theorem h154 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,760319) :=
  node bad 7 760319 2 46012 [1,2,12,46] []
    [468292250052027,290252092050027,292250094052027,472292250048027,292250112048027,292250134048027] trivial (by decide +kernel)

private theorem h155 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,15342079) :=
  node bad 8 15342079 1 13 [1,23] []
    [492268250046035,492270254046029,472248092054027,492274250046029,492246076054029,492268250046035,492270254046029,472292250048027,492274250046029,492276250046029] trivial (by decide +kernel)

private theorem h156 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,174725631) :=
  node bad 8 174725631 1 246 [24,46] []
    [294250134048027,492334250094027,472294250048027,934512248046035,534294250048027,536294250048027] trivial (by decide +kernel)

private theorem h157 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,40507903) :=
  node bad 8 40507903 1 47 [4,17] [(8,174725631)]
    [492294250054027,492274250046029,294250114048027,294250134048027,294250156048027,492294250054027,492274250046029,914492250046029,0,956492250046029] ⟨h156 bad,trivial⟩ (by decide +kernel)

private theorem h158 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,6953471) :=
  node bad 8 6953471 1 17 [1,17] [(8,15342079),(8,40507903)]
    [0,492274250046029,2,492250114046029,492250134046029,492250156046029] ⟨h155 bad,h157 bad,trivial⟩ (by decide +kernel)

private theorem h159 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,662015) :=
  node bad 7 662015 2 124013 [12,3,14,24] [(7,663039),(7,670207),(7,760319),(8,6953471)]
    [0,4,6,2,472292250048027,492274250046029] ⟨h153 bad,h151 bad,h154 bad,h158 bad,trivial⟩ (by decide +kernel)

private theorem h160 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,663423) :=
  node bad 7 663423 2 123015 [12,13,23,5] [(7,663551)]
    [0,468252092050027,492246068050035,492268250090047,492312246068051,492314246068051] ⟨h149 bad,trivial⟩ (by decide +kernel)

private theorem h161 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,670591) :=
  node bad 7 670591 2 135012 [1,2,12,35] [(7,670719)]
    [0,492470272068025,492470274068025,492470290068025,492470312068025,492470314068025] ⟨h150 bad,trivial⟩ (by decide +kernel)

private theorem h162 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,678911) :=
  node bad 7 678911 2 124013 [12,3,14,24] []
    [492268250090047,468292250052027,492268250046035,492470290068025,492290272068025,492290274068025] trivial (by decide +kernel)

private theorem h163 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,686975) :=
  node bad 7 686975 2 135012 [1,2,12,35] []
    [492470290068025,490472270068025,492470274068025,492470290068025,492470312068025,492470314068025] trivial (by decide +kernel)

private theorem h164 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,71981951) :=
  node bad 8 71981951 2 246023 [12,3,24,56] []
    [492314246068051,490314246068053,514492246068035,490314246068057,492470314068025,490472314068025,514492274068025,490476314068025,490314246068053,490472314068025,534490314068025,536490314068025,490314246068053,490314292068025,490472314068025,934490314068025,936490314068025] trivial (by decide +kernel)

private theorem h165 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,678783) :=
  node bad 7 678783 1 125 [12,25] [(7,678911),(7,679807),(7,686975),(7,1268607),(8,71981951)]
    [2,4,0,6,8] ⟨h162 bad,h77 bad,h163 bad,h105 bad,h164 bad,trivial⟩ (by decide +kernel)

private theorem h166 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1711999) :=
  node bad 7 1711999 3 123034015 [12,13,23,4,5] []
    [468252092050027,492246068050035,492268250090047,492312246068051,492314246068051,472250112048027,512246074048031,512468270090025,692512246048031,694512246048031] trivial (by decide +kernel)

private theorem h167 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1719167) :=
  node bad 7 1719167 3 135034012 [1,2,12,34,35] []
    [512468270072025,512468270074025,512468270090025,512468270092025,512468270094025,492470272068025,492470274068025,492470290068025,492470312068025,492470314068025] trivial (by decide +kernel)

private theorem h168 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1710975) :=
  node bad 7 1710975 1 125 [12,25] [(7,678911),(7,1711999),(7,1719167),(7,1776511),(8,72489855)]
    [2,4,0,6,8] ⟨h162 bad,h166 bad,h167 bad,h106 bad,h70 bad,trivial⟩ (by decide +kernel)

private theorem h169 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80354175) :=
  node bad 8 80354175 1 157 [12,57] []
    [514492246068031,514492270068025,514492290068025,514492312068025,514492316068025,514492246068035,514492274068025,514492294068025,514492334068025,514492356068025] trivial (by decide +kernel)

private theorem h170 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76159871) :=
  node bad 8 76159871 1 125 [12,25] [(8,80354175)]
    [514492246068031,514492270068025,514492290068025,514492312068025,0,514492316068025] ⟨h169 bad,trivial⟩ (by decide +kernel)

private theorem h171 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,662399) :=
  node bad 7 662399 1 125 [12,15] [(7,663423),(7,670591),(7,678783),(7,1710975),(8,76159871)]
    [0,2,4,6,8] ⟨h160 bad,h161 bad,h165 bad,h168 bad,h170 bad,trivial⟩ (by decide +kernel)

private theorem h172 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,679295) :=
  node bad 7 679295 2 125013 [12,3,15,25] [(7,679423)]
    [0,490252092046031,492250090046035,492268250090047,492272250090047,492274250090047] ⟨h152 bad,trivial⟩ (by decide +kernel)

private theorem h173 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1744255) :=
  node bad 7 1744255 3 256046012 [1,23,4,25,26,56] []
    [492250112054027,492250112046029,512254092046031,472250112048027,512246134048031,292250112048027,472250112048027,934250112048027] trivial (by decide +kernel)

private theorem h174 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36347263) :=
  node bad 8 36347263 4 246047025013 [12,3,4,5,35,26,7,47] []
    [492250094046033,492250094046037,468250094052027,492272094046031,492274094046031,492276094046031,492250094056027,490246094052031,494250114052027,516492094046031,468250094052027,490246094052031,496250094052027,292250094052027,468250094052027,912250094052027,936250094052027] trivial (by decide +kernel)

private theorem h175 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,69901695) :=
  node bad 8 69901695 2 246025 [2,5,25,46] []
    [492250114046029,468250114052027,494250114052027,496250114052027,492250114046033,472250114048027,534250114048027,536250114048027] trivial (by decide +kernel)

private theorem h176 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,137010559) :=
  node bad 8 137010559 4 125067024013 [12,3,24,5,35,6,7,67] []
    [492250134046029,492250134046037,492250134046029,472250134048027,492274134046031,492276134046031,492250134056027,492250134046029,492134096050027,492290134050027,492312134050027,492314134050027,492316134050027,512246134048031,534250114048027,516492134046031] trivial (by decide +kernel)

private theorem h177 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,695679) :=
  node bad 7 695679 3 46025013 [1,2,3,13,25,46] [(7,712063),(7,1744255),(8,36347263),(8,69901695),(8,137010559)]
    [0,2,6,0,4,2,8] ⟨h130 bad,h173 bad,h174 bad,h175 bad,h176 bad,trivial⟩ (by decide +kernel)

private theorem h178 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1751423) :=
  node bad 7 1751423 3 256123024 [2,13,4,25,26,56] []
    [512270248092047,512468270092025,512494270092025,512270248092047,512270254092047,512468270092025,512474270092025] trivial (by decide +kernel)

private theorem h179 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42645887) :=
  node bad 8 42645887 2 135012 [1,2,12,35] []
    [494470268092025,494472270092025,494470274092025,494470276092025,494470290092025,512494270092025,494470314092025,494470316092025] trivial (by decide +kernel)

private theorem h180 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76200319) :=
  node bad 8 76200319 1 46 [2,46] []
    [514492270046029,514492270068025,514492270090025,514492270094025,514492270096025,514492270046033,514492270072025,514492270112025,514492270134025,514492270136025] trivial (by decide +kernel)

private theorem h181 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,143309183) :=
  node bad 8 143309183 2 135012 [1,2,12,35] []
    [534470268092025,534470272092025,534470274092025,534470276092025,534490270092025,534470312092025,534470314092025,534470316092025] trivial (by decide +kernel)

private theorem h182 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,702847) :=
  node bad 7 702847 3 246235012 [1,2,12,23,35,46] [(7,719231),(7,1751423),(8,42645887),(8,76200319),(8,143309183)]
    [0,2,6,0,4,2,8] ⟨h131 bad,h178 bad,h179 bad,h180 bad,h181 bad,trivial⟩ (by decide +kernel)

private theorem h183 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1808767) :=
  node bad 7 1808767 3 156046013 [1,2,12,6,16,26] [(7,1751423),(7,1759615),(7,1776511)]
    [4,470252112048027,512246074048033,468292250052027,0,492274250046033,4,490252092046031,492250094046033,512468272092025,2,934512246048033,0,490312246052029,512314246048033,492470312072025,2,1134492250046033] ⟨h178 bad,h128 bad,h106 bad,trivial⟩ (by decide +kernel)

private theorem h184 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,73046399) :=
  node bad 8 73046399 2 256046 [4,25,26,56] []
    [512314246048033,512314246072049,512314134048027,512314136048027,512314292048027,512468314072025,934512314048027,936512314048027] trivial (by decide +kernel)

private theorem h185 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1743231) :=
  node bad 7 1743231 1 125 [12,25] [(7,1744255),(7,1751423),(7,1759615),(7,1808767),(8,73046399)]
    [0,2,4,6,8] ⟨h173 bad,h178 bad,h128 bad,h183 bad,h184 bad,trivial⟩ (by decide +kernel)

private theorem h186 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76193151) :=
  node bad 8 76193151 2 46025 [2,5,25,46] []
    [514248092046031,514246068052031,494250114052027,514492096046031,514252092046031,514246072048031,534250114048027,514492136046031] trivial (by decide +kernel)

private theorem h187 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76208639) :=
  node bad 8 76208639 1 13 [1,23] []
    [514492290068025,514290092070025,514492290072025,514290092074025,514290092076025,514492290068025,514492270046029,514492290072025,514290274092025,514290276092025] trivial (by decide +kernel)

private theorem h188 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,77306239) :=
  node bad 8 77306239 1 13 [1,23] []
    [514492312068025,514312092070025,514492312072025,514312092074025,514312092076025,514492312068025,514492270046033,514492312072025,514312274092025,514312276092025] trivial (by decide +kernel)

private theorem h189 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80648575) :=
  node bad 8 80648575 1 157 [12,57] []
    [472254092050027,514492270072025,514492290072025,514492312072025,514492316072025,472250092054027,514492274072025,514492294072025,514492334072025,514492356072025] trivial (by decide +kernel)

private theorem h190 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,4643789183) :=
  node bad 9 4643789183 1 157 [12,57] []
    [492254096050027,514492270096025,514492290096025,514492312096025,514492316096025,514492318096025,492250096054027,514492274096025,514492294096025,514492334096025,514492356096025,514492358096025] trivial (by decide +kernel)

private theorem h191 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,17528691071) :=
  node bad 9 17528691071 1 157 [12,57] []
    [492254136050027,514492270136025,514492290136025,514492312136025,514492316136025,514492318136025,492250136054027,514492274136025,514492294136025,514492334136025,514492356136025,514492358136025] trivial (by decide +kernel)

private theorem h192 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80386431) :=
  node bad 8 80386431 2 46012 [1,2,12,46] [(8,80354175),(8,80648575),(9,4643789183),(9,17528691071)]
    [0,490254092046031,494250092046035,4,2,512254092046031,534250092046035,6] ⟨h169 bad,h189 bad,h190 bad,h191 bad,trivial⟩ (by decide +kernel)

private theorem h193 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,9202997631) :=
  node bad 9 9202997631 1 46 [2,46] []
    [514316248052027,514492316068025,514492316090025,514492316094025,514492316096025,514492316098025,514316252048027,514492316072025,514492316112025,514492316134025,514492316136025,514492316138025] trivial (by decide +kernel)

private theorem h194 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76192127) :=
  node bad 8 76192127 1 125 [12,25] [(8,76193151),(8,76200319),(8,76208639),(8,77306239),(8,80386431),(9,9202997631)]
    [0,2,4,6,8,10] ⟨h186 bad,h180 bad,h187 bad,h188 bad,h192 bad,h193 bad,trivial⟩ (by decide +kernel)

private theorem h195 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,694655) :=
  node bad 7 694655 1 125 [12,15] [(7,695679),(7,702847),(7,711039),(7,1743231),(8,76192127)]
    [0,2,4,6,8] ⟨h177 bad,h182 bad,h133 bad,h185 bad,h194 bad,trivial⟩ (by decide +kernel)

private theorem h196 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36321663) :=
  node bad 8 36321663 2 135012 [1,2,12,35] []
    [492470268094025,492470272094025,492470274094025,492470276094025,492470290094025,492470312094025,492470314094025,492470316094025] trivial (by decide +kernel)

private theorem h197 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44702207) :=
  node bad 8 44702207 1 13 [1,23] [(8,36321663)]
    [492268250094047,492246070054029,472248092054027,492474250094027,492246076054029,492268250094047,0,472292250048027,474294250048027,492276250046029] ⟨h196 bad,trivial⟩ (by decide +kernel)

private theorem h198 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36313599) :=
  node bad 8 36313599 3 125047013 [12,3,4,15,25,47] [(8,40507903),(8,44702207)]
    [292250094052027,0,492250094046037,492268250094047,472292250048027,492274250046029,492276250046029,0,2,492250114046029,492250134046029,492250156046029] ⟨h157 bad,h197 bad,trivial⟩ (by decide +kernel)

private theorem h199 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,40507775) :=
  node bad 8 40507775 4 246125047013 [12,3,24,15,25,26,46,7] [(8,40507903)]
    [0,492250094046033,492250094046037,492268250046035,492272250046035,492274250094047,492276250046035,0,492250090046035,492250096046035,0,694492250046035,914492250046035,956492250046035] ⟨h157 bad,trivial⟩ (by decide +kernel)

private theorem h200 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36313471) :=
  node bad 8 36313471 2 125013 [12,3,15,25] [(8,36313599),(8,40507775)]
    [0,492250094046033,2,492250094046037,492268250094047,492272250094047,492274250094047,492276250094047] ⟨h198 bad,h199 bad,trivial⟩ (by decide +kernel)

private theorem h201 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,661887) :=
  node bad 7 661887 1 24 [2,24] [(7,662015),(7,662399),(7,679295),(7,694655),(8,36313471)]
    [0,2,4,6,8] ⟨h159 bad,h171 bad,h172 bad,h195 bad,h200 bad,trivial⟩ (by decide +kernel)

private theorem h202 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,6527) :=
  node bad 6 6527 1 24 [2,4] [(6,6655),(6,7039),(6,22911),(7,661887)]
    [0,2,4,6] ⟨h73 bad,h112 bad,h148 bad,h201 bad,trivial⟩ (by decide +kernel)

private theorem h203 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,344031) :=
  node bad 7 344031 2 125024 [12,4,15,25] []
    [468272250070029,270252072050029,272250070054029,468272250070029,692270252050029,494272250070029] trivial (by decide +kernel)

private theorem h204 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,16351) :=
  node bad 6 16351 3 135034012 [2,12,3,4,34,15] [(6,16383),(7,344031),(7,1327071)]
    [268250070048033,2,0,4] ⟨h31 bad,h203 bad,h30 bad,trivial⟩ (by decide +kernel)

private theorem h205 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,679903) :=
  node bad 7 679903 3 145025013 [2,3,14,15,25,45] []
    [290252092050027,492290068050035,492268250090047,492290272068025,492290274068025,492290112068025,492290114068025] trivial (by decide +kernel)

private theorem h206 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1204191) :=
  node bad 7 1204191 4 256145034012 [1,23,4,14,25,35,26,56] []
    [512248090054027,512290254048027,512268090072025,512268090074025,692512290048027,694512290048027,512314268090025,914512268048031] trivial (by decide +kernel)

private theorem h207 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,24543) :=
  node bad 6 24543 2 245012 [1,2,12,45] [(6,24575),(6,32767),(7,679903),(7,1204191)]
    [0,4,2,6] ⟨h1 bad,h32 bad,h205 bad,h206 bad,trivial⟩ (by decide +kernel)

private theorem h208 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,303103) :=
  node bad 7 303103 3 234125014 [1,23,4,14,34,25] []
    [468252072050029,468254072050029,468270072050029,272250112046029,314246072050029,472248092050027,494246072050029] trivial (by decide +kernel)

private theorem h209 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,303071) :=
  node bad 7 303071 2 125024 [2,4,24,15] [(7,303103)]
    [0,268252072048031,268254072048031,468270072050029,512268072048031,514268072048031] ⟨h208 bad,trivial⟩ (by decide +kernel)

private theorem h210 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,573407) :=
  node bad 7 573407 2 135025 [2,13,5,25] []
    [490268092070025,292270112068025,314268092070025,490268092070025,692250112048027,714248092050027] trivial (by decide +kernel)

private theorem h211 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,761823) :=
  node bad 7 761823 1 25 [2,15] []
    [268250070048033,290252092050027,292250112048027,292250114048027,468252092050027,290252092050027,292250112048027,514268252048031] trivial (by decide +kernel)

private theorem h212 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,13148127) :=
  node bad 8 13148127 2 125034 [12,13,4,5] []
    [468254092050027,268254072048031,268254074048031,268254076048031,468254092050027,490268092070025,268254072048031,694248092050027,696248092050027,290254092050027,292250112048027,314248092050027,316248092050027,468254092050027,290254092050027,512268254048031,314248092050027,516268254048031] trivial (by decide +kernel)

private theorem h213 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,565215) :=
  node bad 7 565215 2 125014 [1,4,14,25] [(7,565247),(7,573407),(7,761823),(8,13148127)]
    [0,4,6,2,292250112048027,314248092050027] ⟨h85 bad,h210 bad,h211 bad,h212 bad,trivial⟩ (by decide +kernel)

private theorem h214 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,8159) :=
  node bad 6 8159 2 34012 [1,2,12,34] [(6,16351),(6,24543),(7,303071),(7,565215)]
    [0,4,2,6] ⟨h204 bad,h207 bad,h209 bad,h213 bad,trivial⟩ (by decide +kernel)

private theorem h215 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,326623) :=
  node bad 7 326623 4 245135034012 [1,3,13,24,25,45,6,36] []
    [690250072054029,690272250052029,490270254072029,490268094072025,694490270072025,490312268072025,490314268072025,714490268072025] trivial (by decide +kernel)

private theorem h216 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32735) :=
  node bad 6 32735 3 145034012 [1,2,12,34,35,45] [(7,326623)]
    [0,490268092070025,490292270068025,490312268070025] ⟨h215 bad,trivial⟩ (by decide +kernel)

private theorem h217 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,318431) :=
  node bad 7 318431 1 145 [14,25] [(7,303071),(7,326623)]
    [0,2,490312268072025,490314268072025,0,2,912268250072049,914268250072049] ⟨h209 bad,h215 bad,trivial⟩ (by decide +kernel)

private theorem h218 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,581599) :=
  node bad 7 581599 2 125014 [1,4,14,25] []
    [468290092050027,290252092050027,290254092050027,490268092070025,490292112068025,490314268092025] trivial (by decide +kernel)

private theorem h219 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,646111) :=
  node bad 7 646111 4 245146034012 [1,2,12,4,14,24,25,36] []
    [490292270068025,490268092074025,490292270068025,694292250048027,490312268092025,490334268092025,490312268092025,934268250048033,490292270068025,490312268092025,914292250048027] trivial (by decide +kernel)

private theorem h220 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,842719) :=
  node bad 7 842719 3 134036012 [2,13,14,34,15,6] []
    [268250072048035,492290272068025,692290254048027,490268092070025,490268092074025,490472268092025,712490268092025,734490268092025] trivial (by decide +kernel)

private theorem h221 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,141089759) :=
  node bad 8 141089759 1 67 [4,7] []
    [490292134068025,492290134068025,692250134048027,912250134048027,268250136048035,490292134068025,492290134068025,290274134068025,490294134068025,490314134068025,1356490268092025] trivial (by decide +kernel)

private theorem h222 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,6872031) :=
  node bad 8 6872031 3 124046017 [1,2,12,4,14,24] [(8,141089759)]
    [490268092074025,490268114092025,0,490268156092025,490268092074025,490314268092025,490292134068025,490356268092025,268250072048035,268250112048035,0,268250136048035,268250072048035,912268250048035,490294134068025,936268250048035] ⟨h221 bad,trivial⟩ (by decide +kernel)

private theorem h223 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,580575) :=
  node bad 7 580575 2 24013 [2,13,4,24] [(7,581599),(7,646111),(7,842719),(8,6872031)]
    [0,2,6,490268092070025,4,490268092074025] ⟨h218 bad,h219 bad,h220 bad,h222 bad,trivial⟩ (by decide +kernel)

private theorem h224 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,23519) :=
  node bad 6 23519 2 34012 [1,2,12,34] [(6,24543),(6,32735),(7,318431),(7,580575)]
    [2,4,0,6] ⟨h207 bad,h216 bad,h217 bad,h223 bad,trivial⟩ (by decide +kernel)

private theorem h225 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1195999) :=
  node bad 7 1195999 4 256135034012 [2,13,14,34,5,25,26,56] []
    [268250070048033,268250070048035,512268254048031,512268072048031,512268074048031,492270112068025,512268094070025,512314268070025,714512268048031] trivial (by decide +kernel)

private theorem h226 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1187807) :=
  node bad 7 1187807 1 13 [1,34] [(7,1187711),(7,1195999)]
    [0,2,512268072048031,512268074048031,0,2,512272248068031,512274248068031] ⟨h58 bad,h225 bad,trivial⟩ (by decide +kernel)

private theorem h227 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1097695) :=
  node bad 7 1097695 2 134024 [2,13,4,24] []
    [490270112068025,292270112068025,294270112068025,490270112068025,692250112048027,694250112048027] trivial (by decide +kernel)

private theorem h228 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1489887) :=
  node bad 7 1489887 3 256036012 [1,24,34,25,35,6] []
    [512468270072025,512270072054029,512468270072025,712268250048033,512270254072029,512468270072025,712250074052029,712268250048033,512468270072025,734512270068025,712268250048033,512468270072025,712534250048027,712268250048033,712492290068025,1134268250072049] trivial (by decide +kernel)

private theorem h229 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1227743) :=
  node bad 7 1227743 1 256 [25,26] [(7,1097695),(7,1489887)]
    [0,512270248068033,2,690512248092027,1134270248068053] ⟨h227 bad,h228 bad,trivial⟩ (by decide +kernel)

private theorem h230 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1194975) :=
  node bad 7 1194975 2 34012 [12,3,4,34] [(7,1195999),(7,1227743)]
    [0,512270248068033,512270248068035,0,2,512270248068055] ⟨h225 bad,h229 bad,trivial⟩ (by decide +kernel)

private theorem h231 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1211359) :=
  node bad 7 1211359 4 245135034012 [12,3,4,34,15,25,26,56] []
    [690312248052027,512270248068035,690512248054027,512290272068025,512290274068025,714512290068025,512494270068025,914512270068025] trivial (by decide +kernel)

private theorem h232 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1203167) :=
  node bad 7 1203167 1 134 [3,14] [(7,1202687),(7,1211359)]
    [0,2,512290272068025,512290274068025,0,2,692512290048027,694512290048027] ⟨h63 bad,h231 bad,trivial⟩ (by decide +kernel)

private theorem h233 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1268703) :=
  node bad 7 1268703 3 245034012 [1,2,12,34,45,26] []
    [490312268070025,512290272068025,490312268074025,490312268092025,490312268094025,512494290068025,470290252048027,514290252048027] trivial (by decide +kernel)

private theorem h234 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1776607) :=
  node bad 7 1776607 3 246034012 [1,2,12,34,25,46] []
    [512292270068025,492312268072025,492312268074025,492312268090025,492312268094025,512494292068025,472292250048027,534292250048027] trivial (by decide +kernel)

private theorem h235 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,39001055) :=
  node bad 8 39001055 2 256012 [1,2,12,56] []
    [512294270068025,490312294068025,514312294068025,516312294068025,512294272068025,492312294068025,534312294068025,536312294068025] trivial (by decide +kernel)

private theorem h236 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,72489951) :=
  node bad 8 72489951 2 34012 [1,2,12,34] []
    [512314268070025,512314268072025,512314268074025,512314268076025,512314268090025,512314268092025,512314268094025,512314268096025] trivial (by decide +kernel)

private theorem h237 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,139664351) :=
  node bad 8 139664351 2 34012 [1,2,12,34] []
    [512334270068025,512334268072025,512334268074025,512334268076025,512334290068025,512334268092025,512334268094025,512334268096025] trivial (by decide +kernel)

private theorem h238 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1252319) :=
  node bad 7 1252319 3 156134012 [1,2,12,13,34,56] [(7,1268703),(7,1776607),(8,39001055),(8,72489951),(8,139664351)]
    [0,2,4,0,6,2,8] ⟨h233 bad,h234 bad,h235 bad,h236 bad,h237 bad,trivial⟩ (by decide +kernel)

private theorem h239 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1186783) :=
  node bad 7 1186783 1 125 [12,25] [(7,1187807),(7,1194975),(7,1203167),(7,1252319),(8,72489951)]
    [0,2,4,6,8] ⟨h226 bad,h230 bad,h232 bad,h238 bad,h236 bad,trivial⟩ (by decide +kernel)

private theorem h240 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,7135) :=
  node bad 6 7135 1 125 [12,15] [(6,8159),(6,15359),(6,23519),(7,1186783)]
    [0,2,4,6] ⟨h214 bad,h35 bad,h224 bad,h239 bad,trivial⟩ (by decide +kernel)

private theorem h241 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,653695) :=
  node bad 7 653695 1 46 [4,6] [(7,588287),(7,1702271)]
    [0,490270252092047,692490270046033,2,934490270046033] ⟨h124 bad,h137 bad,trivial⟩ (by decide +kernel)

private theorem h242 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,588159) :=
  node bad 7 588159 2 135012 [2,13,15,35] [(7,588287),(7,653695)]
    [0,2,490270092046035,0,490270252092047,490270254092047] ⟨h124 bad,h241 bad,trivial⟩ (by decide +kernel)

private theorem h243 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,31103) :=
  node bad 6 31103 1 24 [2,24] [(6,31231),(6,31615),(6,32127),(7,588159)]
    [0,2,4,6] ⟨h37 bad,h98 bad,h115 bad,h242 bad,trivial⟩ (by decide +kernel)

private theorem h244 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,670079) :=
  node bad 7 670079 1 24 [2,24] [(7,670207),(7,670591),(7,679295),(7,702847),(8,36321663)]
    [0,2,4,6,8] ⟨h151 bad,h161 bad,h172 bad,h182 bad,h196 bad,trivial⟩ (by decide +kernel)

private theorem h245 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,14719) :=
  node bad 6 14719 1 24 [2,4] [(6,14847),(6,15231),(6,31103),(7,670079)]
    [0,2,4,6] ⟨h45 bad,h96 bad,h243 bad,h244 bad,trivial⟩ (by decide +kernel)

private theorem h246 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,588767) :=
  node bad 7 588767 2 345125 [12,34,35,45] []
    [490268092070025,490292270068025,490314268092025,490268092070025,690512248092027,690514248092027] trivial (by decide +kernel)

private theorem h247 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,31711) :=
  node bad 6 31711 3 145034012 [1,2,12,34,15,45] [(6,32735),(7,326623),(7,588767)]
    [0,2,4,490292270068025] ⟨h216 bad,h215 bad,h246 bad,trivial⟩ (by decide +kernel)

private theorem h248 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15327) :=
  node bad 6 15327 1 125 [12,15] [(6,15359),(6,16351),(6,31711),(7,1194975)]
    [2,0,4,6] ⟨h35 bad,h204 bad,h247 bad,h230 bad,trivial⟩ (by decide +kernel)

private theorem h249 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,687967) :=
  node bad 7 687967 4 245135034012 [2,13,4,24,15,35,26,46] []
    [690252092050027,492270068050035,690492254050027,492270090072025,492270090074025,694492270090025,514492270068025,914492270068025] trivial (by decide +kernel)

private theorem h250 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1212255) :=
  node bad 7 1212255 2 345013 [1,34,35,45] []
    [512468270090025,490270112068025,512270090074025,512468270090025,690512272048031,690512274048031] trivial (by decide +kernel)

private theorem h251 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32607) :=
  node bad 6 32607 3 245035012 [1,2,12,3,35,45] [(6,32639),(7,687967),(7,1212255)]
    [490270112068025,0,2,4] ⟨h89 bad,h249 bad,h250 bad,trivial⟩ (by decide +kernel)

private theorem h252 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,916319) :=
  node bad 7 916319 3 245034012 [1,12,4,45,6,46] []
    [692490270046033,490272092070025,690250092054027,692490270046033,490272092070025,490270092074025,490292270068025,692490270046033,694490270072025,692490270046033,690494272092025,490272092070025,692490270046033,690492312072025,690514272092025] trivial (by decide +kernel)

private theorem h253 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1440607) :=
  node bad 7 1440607 3 245034012 [1,4,25,45,26,36] []
    [712490246068033,712250068054033,712490246068033,490312268072025,690312254048027,712490246068033,490270112068025,690250074048033,490312268072025,712490246068033,694490270072025,490312268072025,712490246068033,690494312072025] trivial (by decide +kernel)

private theorem h254 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,392031) :=
  node bad 7 392031 4 245135034012 [1,3,13,24,25,45,6,16] [(7,916319),(7,1440607)]
    [490270068054033,490270254068033,490270094072025,0,694490270072025,490314272068025,2,714490272068025] ⟨h252 bad,h253 bad,trivial⟩ (by decide +kernel)

private theorem h255 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,981855) :=
  node bad 7 981855 3 135034012 [1,12,4,35,6,36] []
    [490472270068025,492270090072025,690250092054027,490472270068025,490270092074025,692490270052029,490472270068025,694490270072025,692490270052029,690492274072025,692490270052029,690492312072025,690492314072025] trivial (by decide +kernel)

private theorem h256 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1899359) :=
  node bad 7 1899359 3 135034012 [1,2,4,34,15,36] []
    [912468270072025,712490268092025,690492312072025,712490254092027,490270112068025,490270092074025,912468270072025,712490274068025,490270112068025,912468270072025,714692250048027] trivial (by decide +kernel)

private theorem h257 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,850783) :=
  node bad 7 850783 4 245135034012 [12,3,4,34,15,25,6,36] [(7,981855),(7,1899359)]
    [690250072048035,690250092054027,690274250072049,714692250048027,0,690494250092027,2,914692250048027] ⟨h255 bad,h256 bad,trivial⟩ (by decide +kernel)

private theorem h258 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1375071) :=
  node bad 7 1375071 3 135036012 [2,12,3,14,35,16] [(7,1899359)]
    [490270112068025,690250072048035,0,490270112068025,490270134068025,490472270068025,0,734490270068025,712490274068025,490270112068025,712490314068025] ⟨h256 bad,trivial⟩ (by decide +kernel)

private theorem h259 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,326495) :=
  node bad 7 326495 1 36 [3,6] [(7,392031),(7,850783),(7,1375071)]
    [0,490472270068025,2,4,734490270068025] ⟨h254 bad,h257 bad,h258 bad,trivial⟩ (by decide +kernel)

private theorem h260 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1768287) :=
  node bad 7 1768287 3 135034012 [1,4,34,15,26,36] []
    [512468270092025,490270112068025,690250092054027,512468270092025,690512248092027,690512254048027,512468270092025,490270112068025,490270092074025,512468270092025,690512274092025,490270112068025,512468270092025,912714250048027] trivial (by decide +kernel)

private theorem h261 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,719711) :=
  node bad 7 719711 4 245135034012 [2,13,4,24,15,35,6,26] [(7,981855),(7,1768287)]
    [490270068052035,490270254068053,490270092074025,0,694490270092025,514492270068025,2,914492270068025] ⟨h255 bad,h260 bad,trivial⟩ (by decide +kernel)

private theorem h262 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1637215) :=
  node bad 7 1637215 3 245046012 [1,12,23,4,45,26] [(7,1899359)]
    [490270112068025,690250092054027,0,490270112068025,490270134068025,490292270068025,0,934490270068025,912494270068025,490270112068025,912514270068025] ⟨h256 bad,trivial⟩ (by decide +kernel)

private theorem h263 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,588639) :=
  node bad 7 588639 1 46 [4,6] [(7,719711),(7,850783),(7,1637215)]
    [490292270068025,0,2,4,934490270068025] ⟨h261 bad,h257 bad,h262 bad,trivial⟩ (by decide +kernel)

private theorem h264 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,31583) :=
  node bad 6 31583 2 34012 [1,2,12,34] [(6,32607),(7,326495),(7,588639)]
    [0,2,0,4] ⟨h251 bad,h259 bad,h263 bad,trivial⟩ (by decide +kernel)

private theorem h265 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,671711) :=
  node bad 7 671711 4 246135034012 [2,13,4,24,15,35,26,46] []
    [268250070048033,268250070048035,492270254050029,492270072050029,492270074050029,694492270050029] trivial (by decide +kernel)

private theorem h266 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,999263) :=
  node bad 7 999263 3 246034012 [1,4,34,25,35,26] []
    [492470272068025,492272068054031,492470272068025,692270252050029,492272254068031,492470272068025,692250070048033,692252074048031,692270252050029,692494252050027,692270252050029,692490312070025,934272250070049] trivial (by decide +kernel)

private theorem h267 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,737119) :=
  node bad 7 737119 1 246 [24,26] [(7,671711),(7,999263)]
    [492270068050033,0,2,690492312050027,934270252068051] ⟨h265 bad,h266 bad,trivial⟩ (by decide +kernel)

private theorem h268 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,671583) :=
  node bad 7 671583 2 135012 [2,13,15,35] [(7,671711),(7,737119)]
    [0,492270068050033,492270068050035,0,2,492270254068051] ⟨h265 bad,h267 bad,trivial⟩ (by decide +kernel)

private theorem h269 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1997663) :=
  node bad 7 1997663 3 135034012 [2,3,15,35,16,46] []
    [712492290068025,692512270048035,490472270068025,712492290068025,690512254048027,712492290068025,692512270090025,692490270094025,712492290068025,490472270068025,712694250048027,490472270068025,712492290068025,712490274068025] trivial (by decide +kernel)

private theorem h270 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,949087) :=
  node bad 7 949087 3 246034012 [1,12,24,34,5,6] [(7,1997663)]
    [490472270068025,690492250054027,490472270068025,692490270074025,692490270094025,490472270068025,0,534490270068025,490292270068025,0,934490270068025] ⟨h269 bad,trivial⟩ (by decide +kernel)

private theorem h271 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1735519) :=
  node bad 7 1735519 4 245135034012 [1,3,13,24,25,45,6,16] [(7,1997663)]
    [690492250054027,690512254048027,690492250094027,0,912694250048027,690512314048027,0,912714250048027] ⟨h269 bad,trivial⟩ (by decide +kernel)

private theorem h272 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,686943) :=
  node bad 7 686943 1 246 [24,26] [(7,719711),(7,949087),(7,1735519)]
    [0,490292270068025,2,4,934490270068025] ⟨h261 bad,h270 bad,h271 bad,trivial⟩ (by decide +kernel)

private theorem h273 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,85637983) :=
  node bad 8 85637983 1 34 [3,4] []
    [714512268092025,512468270092025,912714250048027,714692250048027,694512270092025,696512270092025] trivial (by decide +kernel)

private theorem h274 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1751903) :=
  node bad 7 1751903 3 256135034 [13,4,15,45,26,36] [(8,85637983)]
    [512468270092025,492270112068025,512270092074025,512468270092025,694512270092025,492270112068025,512468270092025,0,492270112068025,512468270092025,514492270068025,492270112068025,1134492270068025] ⟨h273 bad,trivial⟩ (by decide +kernel)

private theorem h275 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1981407) :=
  node bad 7 1981407 3 256135012 [1,2,12,13,35,26] []
    [712492290068025,512292270068025,712492314068025,712492290068025,514492270068025,492270112068025,512292270068025,712492290068025,1134492270068025] trivial (by decide +kernel)

private theorem h276 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1981279) :=
  node bad 7 1981279 4 246135034012 [2,3,13,24,15,35,26,46] [(7,1981407)]
    [0,692512270048033,692512270048035,692512254048027,0,692512270090025,692512270094025,712694250048027] ⟨h275 bad,trivial⟩ (by decide +kernel)

private theorem h277 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1719135) :=
  node bad 7 1719135 1 246 [24,26] [(7,1735519),(7,1751903),(7,1981279)]
    [2,512292270068025,4,0,934512270068025] ⟨h271 bad,h274 bad,h276 bad,trivial⟩ (by decide +kernel)

private theorem h278 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,670559) :=
  node bad 7 670559 1 125 [12,15] [(7,670591),(7,671583),(7,686943),(7,1719135)]
    [2,0,4,6,514492270068025] ⟨h161 bad,h268 bad,h272 bad,h277 bad,trivial⟩ (by decide +kernel)

private theorem h279 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15199) :=
  node bad 6 15199 1 24 [2,4] [(6,15231),(6,15327),(6,31583),(7,670559)]
    [2,0,4,6] ⟨h96 bad,h248 bad,h264 bad,h278 bad,trivial⟩ (by decide +kernel)

private theorem h280 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,687583) :=
  node bad 7 687583 4 246145035012 [1,23,24,34,5,15,26,46] []
    [492250090054027,492290254050027,492270090072025,492270090074025,712492290050027,714492290050027,492294270090025,914492270050029] trivial (by decide +kernel)

private theorem h281 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1211871) :=
  node bad 7 1211871 3 145024013 [2,3,14,24,15,45] []
    [290252112048027,512290070048035,512270248090047,512290272070025,512290274070025,512290092070025,512290094070025] trivial (by decide +kernel)

private theorem h282 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32223) :=
  node bad 6 32223 2 245012 [1,2,12,45] [(6,32255),(6,32767),(7,687583),(7,1211871)]
    [2,4,0,6] ⟨h3 bad,h32 bad,h280 bad,h281 bad,trivial⟩ (by decide +kernel)

private theorem h283 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,310783) :=
  node bad 7 310783 3 235124015 [1,23,24,5,15,35] []
    [270252072050029,270254072050029,468270072050029,272248092046031,294246072048031,472250112048027,514246072048031] trivial (by decide +kernel)

private theorem h284 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,310751) :=
  node bad 7 310751 2 124025 [2,14,5,25] [(7,310783)]
    [0,270252072050029,270254072050029,468270072050029,492270072050029,494270072050029] ⟨h283 bad,trivial⟩ (by decide +kernel)

private theorem h285 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1097215) :=
  node bad 7 1097215 3 235124013 [1,3,13,24,25,35] []
    [470252112048027,470254112048027,470290112048027,292250112048027,294250112048027,472250112048027,474250112048027] trivial (by decide +kernel)

private theorem h286 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1293791) :=
  node bad 7 1293791 1 24 [2,14] []
    [268250070048033,290252112048027,292250112048027,312248094050027,470252112048027,290252112048027,292250112048027,494270252050029] trivial (by decide +kernel)

private theorem h287 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,13680095) :=
  node bad 8 13680095 2 124035 [12,13,4,5] []
    [470254112048027,270254072050029,270254074050029,270254076050029,470254112048027,490270112068025,270254072050029,714250112048027,716250112048027,290254112048027,292250112048027,294250112048027,296250112048027,470254112048027,290254112048027,492270254050029,294250112048027,496270254050029] trivial (by decide +kernel)

private theorem h288 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1097183) :=
  node bad 7 1097183 2 124015 [1,24,5,15] [(7,1097215),(7,1097695),(7,1293791),(8,13680095)]
    [0,4,6,2,292250112048027,294250112048027] ⟨h285 bad,h227 bad,h286 bad,h287 bad,trivial⟩ (by decide +kernel)

private theorem h289 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15839) :=
  node bad 6 15839 2 35012 [1,2,12,35] [(6,16351),(6,32223),(7,310751),(7,1097183)]
    [0,4,2,6] ⟨h204 bad,h282 bad,h284 bad,h288 bad,trivial⟩ (by decide +kernel)

private theorem h290 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,343551) :=
  node bad 7 343551 3 235024015 [1,23,24,5,15,35] []
    [270252072050029,272250070054029,468272250070029,272248092046031,272248094046031,472312248050027,514272248046031] trivial (by decide +kernel)

private theorem h291 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,343519) :=
  node bad 7 343519 2 125024 [12,4,15,25] [(7,343551)]
    [0,270252072050029,272250070054029,468272250070029,492272250070029,494272250070029] ⟨h290 bad,trivial⟩ (by decide +kernel)

private theorem h292 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,360287) :=
  node bad 7 360287 4 245135034012 [1,3,13,24,25,45,16,36] []
    [690252072048031,490272068054031,690272254048031,490272092070025,490272094070025,694490272070025,490314272068025,714490272068025] trivial (by decide +kernel)

private theorem h293 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,359775) :=
  node bad 7 359775 1 45 [24,5] [(7,343519),(7,360287)]
    [0,2,490272092070025,490272094070025,0,2,912272250070049,914272250070049] ⟨h291 bad,h292 bad,trivial⟩ (by decide +kernel)

private theorem h294 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1146335) :=
  node bad 7 1146335 2 24015 [1,24,5,15] []
    [470312248090027,290252112048027,312248090054027,490312268070025,490312092070025,490312094070025] trivial (by decide +kernel)

private theorem h295 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1178975) :=
  node bad 7 1178975 4 245156035012 [1,2,12,24,5,15,25,36] []
    [490270112068025,490270112074025,490270112068025,714250112048027,490312092070025,490334270112025,490312092070025,1134250070048033,490270112068025,490312092070025,914250112048027] trivial (by decide +kernel)

private theorem h296 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1408351) :=
  node bad 7 1408351 3 136035012 [12,3,4,5,35,16] []
    [272250070048035,512270090072025,712250090054027,490312268070025,490312274070025,490472312070025,692490312070025,734490312070025] trivial (by decide +kernel)

private theorem h297 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,15826271) :=
  node bad 8 15826271 1 24 [2,45] []
    [312248090054027,690312254048027,490312092070025,490312094070025,490312096070025,312248090054027,470312254048027,492312254050027,490312094070025,496312254050027] trivial (by decide +kernel)

private theorem h298 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,7437663) :=
  node bad 8 7437663 3 35024017 [1,3,24,5,35,17] [(8,15826271)]
    [0,490312094070025,490312134070025,490312156070025,270252112048035,0,490312070056035,490312092070025,490312094070025,490312096070025] ⟨h297 bad,trivial⟩ (by decide +kernel)

private theorem h299 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1146207) :=
  node bad 7 1146207 2 125013 [12,3,15,25] [(7,1146335),(7,1178975),(7,1408351),(8,7437663)]
    [0,2,6,490312268070025,4,490312274070025] ⟨h294 bad,h295 bad,h296 bad,h298 bad,trivial⟩ (by decide +kernel)

private theorem h300 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,32095) :=
  node bad 6 32095 2 135012 [1,2,12,35] [(6,32223),(6,32735),(7,359775),(7,1146207)]
    [2,4,0,6] ⟨h282 bad,h216 bad,h293 bad,h299 bad,trivial⟩ (by decide +kernel)

private theorem h301 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,671199) :=
  node bad 7 671199 1 13 [1,35] [(7,670207),(7,671711)]
    [0,2,492270072050029,492270074050029,0,2,492272250070029,492274250070029] ⟨h151 bad,h265 bad,trivial⟩ (by decide +kernel)

private theorem h302 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,687455) :=
  node bad 7 687455 1 35 [13,5] [(7,679295),(7,687967)]
    [0,2,492270090072025,492270090074025,0,2,712492250090027,714492250090027] ⟨h172 bad,h249 bad,trivial⟩ (by decide +kernel)

private theorem h303 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,720223) :=
  node bad 7 720223 3 245135012 [1,2,12,35,45,26] []
    [490268092070025,490272092070025,490274092070025,490312092070025,490314092070025,468250090052027,494250090052027,514492270090025] trivial (by decide +kernel)

private theorem h304 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1752415) :=
  node bad 7 1752415 3 256135012 [1,2,12,24,35,56] []
    [492270112068025,512272092070025,512274092070025,512290092070025,512314092070025,514492270112025,472250112048027,534250112048027] trivial (by decide +kernel)

private theorem h305 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36322655) :=
  node bad 8 36322655 2 135012 [1,2,12,35] []
    [492268094070025,492272094070025,492274094070025,492276094070025,492290094070025,492312094070025,492314094070025,492316094070025] trivial (by decide +kernel)

private theorem h306 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,69909855) :=
  node bad 8 69909855 2 246012 [1,2,12,46] []
    [492270114068025,490270114092025,514492094070025,496270114092025,492270114072025,512270114092025,514492134070025,536270114092025] trivial (by decide +kernel)

private theorem h307 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,137018719) :=
  node bad 8 137018719 2 135012 [1,2,12,35] []
    [492270134068025,492272134070025,492274134070025,492276134070025,492290134070025,492312134070025,492314134070025,492316134070025] trivial (by decide +kernel)

private theorem h308 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,703839) :=
  node bad 7 703839 3 46035012 [1,2,12,3,35,46] [(7,720223),(7,1752415),(8,36322655),(8,69909855),(8,137018719)]
    [0,2,6,0,4,2,8] ⟨h303 bad,h304 bad,h305 bad,h306 bad,h307 bad,trivial⟩ (by decide +kernel)

private theorem h309 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,671071) :=
  node bad 7 671071 1 24 [2,24] [(7,671199),(7,671583),(7,687455),(7,703839),(8,36322655)]
    [0,2,4,6,8] ⟨h301 bad,h268 bad,h302 bad,h308 bad,h305 bad,trivial⟩ (by decide +kernel)

private theorem h310 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,15711) :=
  node bad 6 15711 1 24 [2,4] [(6,15839),(6,16255),(6,32095),(7,671071)]
    [0,2,4,6] ⟨h289 bad,h76 bad,h300 bad,h309 bad,trivial⟩ (by decide +kernel)

private theorem h311 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,326143) :=
  node bad 7 326143 4 245135036012 [1,3,13,24,25,45,6,36] []
    [490246072054029,470290252048027,470290254048027,490312246072029,490314246072029,714490246072029] trivial (by decide +kernel)

private theorem h312 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,899583) :=
  node bad 7 899583 1 235 [23,15] []
    [272248092046031,490292270072025,512292270072025,514292270072025,272248092046031,490292270068025,712292250048027,714292250048027] trivial (by decide +kernel)

private theorem h313 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,375295) :=
  node bad 7 375295 3 235036024 [1,2,12,3,13,23] [(7,326143),(7,899583),(7,1391103)]
    [270248090046033,2,270248094046033,0,472292250048027,494272250046029,2,272250112046029,272250134046029,468292270072025,4,734270248046033,0,470312248052027,514270248046033,470290272068025,4,714272250046029] ⟨h311 bad,h312 bad,h40 bad,trivial⟩ (by decide +kernel)

private theorem h314 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,376287) :=
  node bad 7 376287 3 136035012 [12,3,4,5,35,16] []
    [272250070048035,270252072050029,272250070054029,268250070048033,274250070048033,270252072050029,268250070048033,734250070048033] trivial (by decide +kernel)

private theorem h315 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,391647) :=
  node bad 7 391647 3 135124016 [1,13,24,15,35,6] []
    [490270252072029,490292270072025,490334270072025,490270252072029,490270254072029,490292270072025,490294270072025] trivial (by decide +kernel)

private theorem h316 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1423839) :=
  node bad 7 1423839 3 136125014 [1,12,4,15,25,36] []
    [712268250048033,712292250048027,712294250048027,712268250048033,712274250048033,712292250048027,712334250048027] trivial (by decide +kernel)

private theorem h317 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75872735) :=
  node bad 8 75872735 2 135036 [13,15,35,6] []
    [514270248046033,514270248068033,714250072054029,514270076048033,514270252046029,514292270068025,734514270048033,736514270048033] trivial (by decide +kernel)

private theorem h318 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,375263) :=
  node bad 7 375263 1 125 [12,15] [(7,375295),(7,376287),(7,391647),(7,1423839),(8,75872735)]
    [2,0,4,6,8] ⟨h313 bad,h314 bad,h315 bad,h316 bad,h317 bad,trivial⟩ (by decide +kernel)

private theorem h319 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,964991) :=
  node bad 7 964991 3 135036012 [1,2,12,4,35,36] []
    [472270092074025,472250112048027,472250134048027,492470268072025,492470274072025,492470290072025,492470312072025,492470314072025] trivial (by decide +kernel)

private theorem h320 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1489407) :=
  node bad 7 1489407 1 14 [1,24] []
    [512468270072025,512270090072025,712492250046029,512270094072025,512468270072025,712490246052029,512292270072025,512294270072025] trivial (by decide +kernel)

private theorem h321 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,440831) :=
  node bad 7 440831 3 135036014 [1,2,12,3,13,23] [(7,326143),(7,964991),(7,1489407)]
    [470248090052027,2,470248094052027,0,472292250048027,472294250048027,2,472250112048027,472250134048027,492470268072025,4,734470248052027,0,470312248052027,470314248052027,490472270068025,4,714472250048027] ⟨h311 bad,h319 bad,h320 bad,trivial⟩ (by decide +kernel)

private theorem h322 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,965599) :=
  node bad 7 965599 2 125024 [12,13,4,26] []
    [492470268072025,492270072050029,492250072054029,492470268072025,692490270052029,692494250052027,492270072050029,692490270052029,512292270068025,492314268072025,492270072050029,492470268072025,692490270052029,514492270068025] trivial (by decide +kernel)

private theorem h323 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36486111) :=
  node bad 8 36486111 1 125 [12,13] []
    [692248094050027,490268094072025,312268094072025,314268094072025,316268094072025,692248094050027,470268094072025,490268094072025,492268094072025,514268094072025,516268094072025] trivial (by decide +kernel)

private theorem h324 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,834527) :=
  node bad 7 834527 3 134046012 [2,12,13,14,34,6] [(7,573407),(7,965599),(8,36486111)]
    [0,268250072048035,490268092070025,4,2,712490268092025,934268250072049] ⟨h210 bad,h322 bad,h323 bad,trivial⟩ (by decide +kernel)

private theorem h325 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1359327) :=
  node bad 7 1359327 3 356125013 [1,3,13,14,25,56] []
    [270252072050029,270254072050029,712314248050027,490270112068025,714250112048027,472250112048027,692250112048027,734250112048027] trivial (by decide +kernel)

private theorem h326 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1505759) :=
  node bad 7 1505759 3 135036012 [1,4,14,15,35,6] []
    [712490246052029,512270090072025,490270072054029,712490246052029,712290252048027,512290254048027,712490246052029,712250074052029,712290252048027,712490246052029,712492290068025,734512290048027,712490246052029,712290252048027,512290274072025] trivial (by decide +kernel)

private theorem h327 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2013663) :=
  node bad 7 2013663 3 135036012 [1,4,14,15,6,36] []
    [712492250046029,712248092050027,512248092054027,712492250046029,512292270072025,492270254072029,712492250046029,712248092050027,512270092074025,712492250046029,712274250052029,712248092050027,712492250046029,712492290068025,714512248092027] trivial (by decide +kernel)

private theorem h328 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1489375) :=
  node bad 7 1489375 4 256135036012 [1,2,12,4,14,35,36,56] [(7,1505759),(7,2013663)]
    [712250074052029,712250134048027,712274250052029,712314248052027,0,712514248052027,2,712534250048027] ⟨h326 bad,h327 bad,trivial⟩ (by decide +kernel)

private theorem h329 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,203209183) :=
  node bad 8 203209183 1 46 [3,4] []
    [1134292270072025,1134492270072025,712248092050027,712250134048027,712250136048027,1134292270072025,1134492270072025,1134692250048027,1134490270072025,934712250048027,1134936270072025] trivial (by decide +kernel)

private theorem h330 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1882591) :=
  node bad 7 1882591 3 356125046 [12,4,35,45,26,36] [(8,203209183)]
    [712292250048027,712248092050027,712250134048027,712292250048027,934712250048027,712248092050027,712292250048027,712314248092027,712248092050027,712514248092027,712248092050027,712292250048027,0] ⟨h329 bad,trivial⟩ (by decide +kernel)

private theorem h331 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1358303) :=
  node bad 7 1358303 1 36 [3,36] [(7,1359327),(7,1423839),(7,1489375),(7,1882591)]
    [2,4,6,0,712250134048027] ⟨h325 bad,h316 bad,h328 bad,h330 bad,trivial⟩ (by decide +kernel)

private theorem h332 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,151370207) :=
  node bad 8 151370207 2 125024 [1,24,15,26] []
    [734270248046033,734250070048033,734270248054033,734270248056033,734268250048033,734250070048033,734292250048027,734270248094033,734270248096033,734270248046033,734270254048033,734270256048033,734250070048033,734270248046033,734514270048033,734516270048033] trivial (by decide +kernel)

private theorem h333 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,151435743) :=
  node bad 8 151435743 3 125026014 [1,2,12,13,6,26] []
    [734270248068053,734248090052027,734248094052027,734248096052027,734490270052029,734292250048027,734294250048027,734296250048027,734490270052029,734312248052027,734314248052027,734316248052027,734470248052027,734490270052029,714534250048027,734516248052027] trivial (by decide +kernel)

private theorem h334 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,151828959) :=
  node bad 8 151828959 1 125 [12,13] []
    [734248092050027,734490270092025,712292250048027,734314248092027,734316248092027,734248092050027,734470248092027,734490270092025,734512270092025,734514270092025,734516270092025] trivial (by decide +kernel)

private theorem h335 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,153401823) :=
  node bad 8 153401823 2 367013 [1,3,13,67] []
    [472250134048027,692250134048027,712250134048027,736250134048027,474250134048027,694250134048027,714250134048027,756250134048027] trivial (by decide +kernel)

private theorem h336 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,151304671) :=
  node bad 8 151304671 1 36 [3,36] [(8,151370207),(8,151435743),(8,151828959),(8,153401823)]
    [0,2,4,734250112048027,6,734250136048027] ⟨h332 bad,h333 bad,h334 bad,h335 bad,trivial⟩ (by decide +kernel)

private theorem h337 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,309727) :=
  node bad 7 309727 1 36 [3,6] [(7,375263),(7,440831),(7,834527),(7,1358303),(8,151304671)]
    [0,2,4,6,8] ⟨h318 bad,h321 bad,h324 bad,h331 bad,h336 bad,trivial⟩ (by decide +kernel)

private theorem h338 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,457183) :=
  node bad 7 457183 1 36 [3,6] [(7,326143),(7,1505759)]
    [490270252072029,0,692490270052029,2,734490270052029] ⟨h311 bad,h326 bad,trivial⟩ (by decide +kernel)

private theorem h339 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,326111) :=
  node bad 7 326111 2 245012 [1,24,25,45] [(7,326143),(7,457183)]
    [0,2,490270072054029,0,490270252072029,490270254072029] ⟨h311 bad,h338 bad,trivial⟩ (by decide +kernel)

private theorem h340 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,327039) :=
  node bad 7 327039 3 245135012 [1,2,12,13,35,45] []
    [470312090072025,470314090072025,468270090072025,490472092070025,494270090072025,512270090072025,514270090072025] trivial (by decide +kernel)

private theorem h341 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,327007) :=
  node bad 7 327007 2 245012 [1,2,12,45] [(7,327039)]
    [468270090072025,492270090072025,494270090072025,0,512270090072025,514270090072025] ⟨h340 bad,trivial⟩ (by decide +kernel)

private theorem h342 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,101579103) :=
  node bad 8 101579103 1 46 [2,6] []
    [490292270072025,914692250048027,490272092070025,490270094072025,490270096072025,490292270072025,914492270072025,914692250048027,914712250048027,934490270072025,936490270072025] trivial (by decide +kernel)

private theorem h343 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,915807) :=
  node bad 7 915807 3 245135046 [13,24,34,25,6,56] [(8,101579103)]
    [490292270072025,490272092070025,490270094072025,490292270072025,934490270072025,490272092070025,490292270072025,490314272092025,490272092070025,714490272092025,490272092070025,490292270072025,0] ⟨h342 bad,trivial⟩ (by decide +kernel)

private theorem h344 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1898879) :=
  node bad 7 1898879 3 245046012 [1,23,24,15,45,6] []
    [712490092046031,712250092054027,492470312072025,912470254048027,912468270072025,490270094072025,490292270072025,912468270072025,934490270072025,712490092046031,490472270092025,912514270072025] trivial (by decide +kernel)

private theorem h345 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1898847) :=
  node bad 7 1898847 4 245135036012 [1,2,4,24,15,35,36,56] [(7,1898879)]
    [0,712490252092027,712490254092027,490270092074025,712250134048027,0,712490268092025,712490274092025,912514270072025,914712250048027] ⟨h344 bad,trivial⟩ (by decide +kernel)

private theorem h346 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,850271) :=
  node bad 7 850271 1 36 [3,6] [(7,850783),(7,915807),(7,1898847)]
    [2,490472270092025,0,4,734490270092025] ⟨h257 bad,h343 bad,h345 bad,trivial⟩ (by decide +kernel)

private theorem h347 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,325983) :=
  node bad 7 325983 1 24 [2,24] [(7,326111),(7,326495),(7,327007),(7,850271)]
    [0,2,4,6,490270094072025] ⟨h339 bad,h259 bad,h341 bad,h346 bad,trivial⟩ (by decide +kernel)

private theorem h348 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,965983) :=
  node bad 7 965983 3 36024015 [2,3,24,15,6,36] []
    [492270072050029,492270072050035,492270090072025,492270114072025,492270072050029,492270090072025,492270094072025] trivial (by decide +kernel)

private theorem h349 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,84867423) :=
  node bad 8 84867423 1 36 [3,6] []
    [714490272092025,490472270092025,714692250048027,912714250048027,734490270092025,736490270092025] trivial (by decide +kernel)

private theorem h350 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,981343) :=
  node bad 7 981343 3 245135036 [13,24,34,15,6,56] [(8,84867423)]
    [490472270092025,492270090072025,490270092074025,490472270092025,734490270092025,492270090072025,490472270092025,0,492270090072025,490472270092025,514492270072025,492270090072025,914492270072025] ⟨h349 bad,trivial⟩ (by decide +kernel)

private theorem h351 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2014047) :=
  node bad 7 2014047 3 135034012 [1,12,4,34,35,6] []
    [512468270072025,492270112068025,712250092054027,512468270072025,512270092074025,692512270048033,712492274068025,712492290068025,692512270048033,712492314068025] trivial (by decide +kernel)

private theorem h352 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2029919) :=
  node bad 7 2029919 3 135036012 [1,24,34,15,35,6] []
    [490472270092025,492270090072025,712250092054027,490472270092025,712490252092027,712490254052027,490472270092025,490270092074025,712490252092027,490472270092025,734490270092025,490472270092025,712490252092027,712490274092025] trivial (by decide +kernel)

private theorem h353 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2013535) :=
  node bad 7 2013535 4 246135036012 [2,13,4,24,15,35,6,26] [(7,2014047),(7,2029919)]
    [512270072048035,512270254072049,512270092074025,0,734512270092025,512292270072025,0,2,934512270072025] ⟨h351 bad,h352 bad,trivial⟩ (by decide +kernel)

private theorem h354 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,964959) :=
  node bad 7 964959 1 125 [12,15] [(7,964991),(7,965983),(7,981343),(7,2013535)]
    [2,0,4,6,514492270072025] ⟨h319 bad,h348 bad,h350 bad,h353 bad,trivial⟩ (by decide +kernel)

private theorem h355 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42252799) :=
  node bad 8 42252799 1 135 [13,25] []
    [494246072050029,494470290072025,494470312072025,514294270072025,494470316072025,494246072050029,494470290068025,712494250046029,714494250046029,716494250046029] trivial (by decide +kernel)

private theorem h356 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43301343) :=
  node bad 8 43301343 1 356 [15,36] []
    [494270072050029,712494250046029,712494290068025,714494250072029,716494250072029,494270072050029,512494270072025,912494270072025,1134494270072025,1136494270072025] trivial (by decide +kernel)

private theorem h357 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42252767) :=
  node bad 8 42252767 1 135 [13,15] [(8,42252799),(8,43301343)]
    [494270072050029,0,690494250072029,2,714494250072029,716494250072029] ⟨h355 bad,h356 bad,trivial⟩ (by decide +kernel)

private theorem h358 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42318687) :=
  node bad 8 42318687 3 135034016 [1,3,13,4,34,15] []
    [494272250068053,494270112068025,494270134068025,494270136068025,494272250068053,494292270068025,494334270068025,494336270068025,494470272068025,712494250068033,714494272068025,716494272068025] trivial (by decide +kernel)

private theorem h359 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42777439) :=
  node bad 8 42777439 1 36 [3,46] [(8,42318687)]
    [0,692494250052027,494270112068025,494270134068025,494270136068025,0,494472270068025,712494250092027,734494270068025,736494270068025] ⟨h358 bad,trivial⟩ (by decide +kernel)

private theorem h360 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43301727) :=
  node bad 8 43301727 1 36 [3,35] []
    [712494250068033,512494270068025,712494250092027,494270112068025,494270134068025,494270136068025,712494250068033,494472270068025,712494250092027,734494270068025,736494270068025] trivial (by decide +kernel)

private theorem h361 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42253151) :=
  node bad 8 42253151 1 36 [3,6] [(8,42318687),(8,42777439),(8,43301727)]
    [0,494472270068025,2,4,734494270068025,736494270068025] ⟨h358 bad,h359 bad,h360 bad,trivial⟩ (by decide +kernel)

private theorem h362 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42842463) :=
  node bad 8 42842463 1 135 [12,13] []
    [494272092070025,490292270072025,712494250092027,494314272092025,494316272092025,494272092070025,494470272092025,690494272092025,712494250092027,714494272092025,716494272092025] trivial (by decide +kernel)

private theorem h363 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42776927) :=
  node bad 8 42776927 1 36 [3,6] [(8,42777439),(8,42842463)]
    [2,494472270092025,0,712494250092027,734494270092025,736494270092025] ⟨h359 bad,h362 bad,trivial⟩ (by decide +kernel)

private theorem h364 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44349791) :=
  node bad 8 44349791 2 247012 [1,2,12,47] []
    [468270094072025,490270094072025,492270094072025,496270094072025,474270094072025,514270094072025,534270094072025,556270094072025] trivial (by decide +kernel)

private theorem h365 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42252639) :=
  node bad 8 42252639 1 24 [2,24] [(8,42252767),(8,42253151),(8,42776927),(8,44349791)]
    [0,2,494270090072025,4,6,494270096072025] ⟨h357 bad,h361 bad,h363 bad,h364 bad,trivial⟩ (by decide +kernel)

private theorem h366 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,309599) :=
  node bad 7 309599 1 24 [2,4] [(7,309727),(7,310143),(7,325983),(7,964959),(8,42252639)]
    [0,2,4,6,8] ⟨h337 bad,h94 bad,h347 bad,h354 bad,h365 bad,trivial⟩ (by decide +kernel)

private theorem h367 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,14687) :=
  node bad 6 14687 1 13 [1,13] [(6,14719),(6,15199),(6,15711),(7,309599)]
    [0,2,4,6] ⟨h245 bad,h279 bad,h310 bad,h366 bad,trivial⟩ (by decide +kernel)

private theorem h368 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,335871) :=
  node bad 7 335871 3 234025014 [1,23,4,14,34,25] []
    [468252072050029,468272250054029,468272250070029,272250112046029,272250114046029,472292250048027,494272250046029] trivial (by decide +kernel)

private theorem h369 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,351231) :=
  node bad 7 351231 3 245034012 [1,2,12,3,34,45] []
    [468290272092025,468290272094025,492290272068025,494290272068025,470290272068025,512290272068025,514290272068025] trivial (by decide +kernel)

private theorem h370 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,350719) :=
  node bad 7 350719 2 245014 [1,4,14,25] [(7,351231)]
    [0,472292250048027,494272250046029,470290272068025,912272250046029,914272250046029] ⟨h369 bad,trivial⟩ (by decide +kernel)

private theorem h371 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,335359) :=
  node bad 7 335359 2 25014 [1,2,14,25] [(7,335871),(7,343551),(7,350719)]
    [0,4,272248092046031,272248094046031,2,4,272250112046029,272250114046029] ⟨h368 bad,h290 bad,h370 bad,trivial⟩ (by decide +kernel)

private theorem h372 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,498175) :=
  node bad 7 498175 2 36012 [1,2,12,36] []
    [468272250052029,270252072050029,272250074052029,472292250048027,472250112048027,472250134048027] trivial (by decide +kernel)

private theorem h373 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,15014399) :=
  node bad 8 15014399 1 24 [2,14] []
    [468272250054029,490272254046029,272248092046035,494272250046029,272248096046035,468272250054029,490272254046029,472292250048027,494272250046029,496272250046029] trivial (by decide +kernel)

private theorem h374 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,161815039) :=
  node bad 8 161815039 1 136 [13,36] []
    [474250134048027,534272250046029,474292250048027,734312248054027,474334250048027,474336250048027] trivial (by decide +kernel)

private theorem h375 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,27597311) :=
  node bad 8 27597311 1 37 [3,27] [(8,161815039)]
    [474272250048035,494272250046029,474250114048027,474250134048027,474250156048027,474272250048035,494272250046029,714272250046029,0,756272250046029] ⟨h374 bad,trivial⟩ (by decide +kernel)

private theorem h376 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,10820095) :=
  node bad 8 10820095 1 27 [2,27] [(8,15014399),(8,27597311)]
    [0,2,494272250046029,272250114046029,272250134046029,272250156046029] ⟨h373 bad,h375 bad,trivial⟩ (by decide +kernel)

private theorem h377 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334335) :=
  node bad 7 334335 2 123024 [12,13,23,4] [(7,335359),(7,350719),(7,498175),(8,10820095)]
    [0,4,6,2,472292250048027,494272250046029] ⟨h371 bad,h370 bad,h372 bad,h376 bad,trivial⟩ (by decide +kernel)

private theorem h378 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,352127) :=
  node bad 7 352127 4 245136034012 [1,3,13,24,25,45,16,36] []
    [468250090052027,468250090054027,490272254046031,490272092046031,490272094046031,694490272046031] trivial (by decide +kernel)

private theorem h379 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1417087) :=
  node bad 7 1417087 1 234 [23,4] []
    [272250112046029,490272112068025,492272112068025,494272112068025,272250112046029,490270112068025,692250112048027,694250112048027] trivial (by decide +kernel)

private theorem h380 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,368511) :=
  node bad 7 368511 3 234136125 [1,2,12,3,13,23] [(7,352127),(7,827263),(7,1417087)]
    [268250090046033,4,314246068050033,0,472250112048027,514246072048031,272248092046031,4,334246072048031,2,470272112068025,734246068050033,0,468252092050027,494246068050033,468270090072025,2,694246072048031] ⟨h378 bad,h81 bad,h379 bad,trivial⟩ (by decide +kernel)

private theorem h381 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,990079) :=
  node bad 7 990079 2 346024 [2,4,24,36] []
    [472292250048027,490472270068025,694472250048027,472292250048027,490472312068025,934472250048027] trivial (by decide +kernel)

private theorem h382 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1514367) :=
  node bad 7 1514367 3 136034012 [1,2,12,34,15,36] []
    [512468272070025,512468272074025,490472312068025,512468272092025,512468272094025,472312274068025,472292250048027,472334250048027] trivial (by decide +kernel)

private theorem h383 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,466815) :=
  node bad 7 466815 3 136034015 [1,2,12,3,13,23] [(7,352127),(7,990079),(7,1514367)]
    [0,472250112048027,472250114048027,468290252050027,4,468314252050027,0,468252092050027,468252094050027,490472270068025,2,694472250048027,472292250048027,4,472334250048027,2,512468272070025,734468252050027] ⟨h378 bad,h381 bad,h382 bad,trivial⟩ (by decide +kernel)

private theorem h384 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,11345791) :=
  node bad 8 11345791 1 346 [13,34] []
    [468250092054027,492246068054031,692470312048027,692474250048027,736468250054027,468250092054027,468292250054027,492246068054031,468250090054027,934468250054027,936468250054027] trivial (by decide +kernel)

private theorem h385 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,860031) :=
  node bad 7 860031 3 234025013 [1,3,13,24,34,25] [(7,352127),(7,990079),(8,11345791)]
    [468252092050027,4,0,692250112048027,692250114048027,2,692474250048027] ⟨h378 bad,h381 bad,h384 bad,trivial⟩ (by decide +kernel)

private theorem h386 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,151330687) :=
  node bad 8 151330687 3 125024013 [1,2,12,3,13,23] []
    [734468250090027,734468092050027,734468094050027,734468096050027,734468250090027,734468252050027,734494246068031,734496246068031,734468290050027,734468312050027,734468314050027,734468316050027,734468250090027,734468252050027,734514246048031,734516246048031] trivial (by decide +kernel)

private theorem h387 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,335743) :=
  node bad 7 335743 1 136 [13,16] [(7,343935),(7,368511),(7,466815),(7,860031),(8,151330687)]
    [2,4,6,0,8] ⟨h74 bad,h380 bad,h383 bad,h385 bad,h386 bad,trivial⟩ (by decide +kernel)

private theorem h388 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,473983) :=
  node bad 7 473983 4 236135034012 [1,2,12,3,13,23,4,56] []
    [490472270068025,492470272068025,694472250048027,490472270068025,470314272068025,490472270068025,714472250048027,492470272068025,534470272068025,492470272068025,734470252048027] trivial (by decide +kernel)

private theorem h389 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1391487) :=
  node bad 7 1391487 3 235156012 [1,23,24,25,35,16] []
    [512468270072025,712468250054027,470312254048027,470290272068025,470314272068025,470272112068025,912470272068025,1134470272068025] trivial (by decide +kernel)

private theorem h390 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,147143551) :=
  node bad 8 147143551 1 167 [13,17] []
    [468334270072025,472334270068025,692334250048027,712334250048027,470336254048027,470272134068025,472334270068025,474334270068025,494334270068025,514334270068025,1356470272068025] trivial (by decide +kernel)

private theorem h391 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,12925823) :=
  node bad 8 12925823 3 136127023 [1,2,12,3,13,23] [(8,147143551)]
    [470294272068025,470314272068025,0,470356272068025,494470272068025,470314272068025,472334270068025,556470272068025,470292254048027,470312254048027,0,470336254048027,692470254048027,470312254048027,474334270068025,736470254048027] ⟨h390 bad,trivial⟩ (by decide +kernel)

private theorem h392 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,342911) :=
  node bad 7 342911 2 125013 [1,3,13,25] [(7,343039),(7,473983),(7,1391487),(8,12925823)]
    [0,2,6,470290272068025,4,470314272068025] ⟨h38 bad,h388 bad,h389 bad,h391 bad,trivial⟩ (by decide +kernel)

private theorem h393 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,359295) :=
  node bad 7 359295 2 345024 [2,34,35,45] []
    [470290272068025,692490270046033,690272250094047,470290272068025,490472270068025,494470272068025] trivial (by decide +kernel)

private theorem h394 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1923967) :=
  node bad 7 1923967 3 245156012 [1,2,12,24,45,16] []
    [912470272068025,490314272068025,490272112068025,490472312068025,912470272068025,1134490272068025,912470272068025,490472312068025,912514272068025] trivial (by decide +kernel)

private theorem h395 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1399679) :=
  node bad 7 1399679 1 156 [15,16] [(7,359295),(7,1923967)]
    [490272112068025,490472312068025,0,2,1134490272068025] ⟨h393 bad,h394 bad,trivial⟩ (by decide +kernel)

private theorem h396 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,351103) :=
  node bad 7 351103 1 125 [12,25] [(7,351231),(7,352127),(7,359295),(7,1399679)]
    [2,4,0,6,490314272068025] ⟨h369 bad,h378 bad,h393 bad,h395 bad,trivial⟩ (by decide +kernel)

private theorem h397 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75864959) :=
  node bad 8 75864959 3 136034012 [1,2,12,3,13,23] []
    [514468090072025,514468272092025,514468094072025,514468096072025,514468270072025,514468272092025,694514246048033,696514246048033,514468292072025,514468312072025,514468334072025,514468336072025,514468272092025,514468270072025,734514246048033,736514246048033] trivial (by decide +kernel)

private theorem h398 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75832191) :=
  node bad 8 75832191 2 34012 [1,2,12,34] [(8,75864959)]
    [514468272070025,0,514468272074025,514468272076025,514468272090025,514468272092025,514468272094025,514468272096025] ⟨h397 bad,trivial⟩ (by decide +kernel)

private theorem h399 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334719) :=
  node bad 7 334719 1 125 [12,15] [(7,335743),(7,342911),(7,351103),(7,1514367),(8,75832191)]
    [0,2,4,6,8] ⟨h387 bad,h392 bad,h396 bad,h382 bad,h398 bad,trivial⟩ (by decide +kernel)

private theorem h400 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,351615) :=
  node bad 7 351615 1 24 [2,45] [(7,350719),(7,352127)]
    [0,2,490272092046031,490272094046031,0,2,492272250090047,494272250090047] ⟨h370 bad,h378 bad,trivial⟩ (by decide +kernel)

private theorem h401 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1956223) :=
  node bad 7 1956223 3 245046012 [1,23,4,25,45,36] []
    [490472312092025,490312092054027,912272250046029,490472312092025,490312254092027,490472312092025,490272092046031,912250134048027,912272250046029,490472312092025,934490312072025,912272250046029,490472312092025,912494250046033] trivial (by decide +kernel)

private theorem h402 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,907647) :=
  node bad 7 907647 1 245 [24,25] [(7,907743),(7,1956223)]
    [490272092046031,0,692490270046033,2,914272250092047] ⟨h125 bad,h401 bad,trivial⟩ (by decide +kernel)

private theorem h403 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36002303) :=
  node bad 8 36002303 1 245 [24,15] []
    [272248094046031,470290272094025,512290272094025,514290272094025,516290272094025,272248094046031,470290272068025,912272250046029,914272250046029,916272250046029] trivial (by decide +kernel)

private theorem h404 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,103111039) :=
  node bad 8 103111039 1 457 [25,47] []
    [490272094046031,914272250046029,914470272068025,912272250094047,916272250094047,490272094046031,490314272094025,914470272074025,1134490272094025,1156490272094025] trivial (by decide +kernel)

private theorem h405 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36002175) :=
  node bad 8 36002175 1 245 [24,25] [(8,36002303),(8,103111039)]
    [490272094046031,0,690272250094047,912272250094047,2,916272250094047] ⟨h403 bad,h404 bad,trivial⟩ (by decide +kernel)

private theorem h406 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,350591) :=
  node bad 7 350591 1 24 [2,24] [(7,350719),(7,351103),(7,351615),(7,907647),(8,36002175)]
    [0,2,4,6,8] ⟨h370 bad,h396 bad,h400 bad,h402 bad,h405 bad,trivial⟩ (by decide +kernel)

private theorem h407 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1022335) :=
  node bad 7 1022335 3 236046013 [1,13,23,4,26,36] []
    [470252072048031,472250074048033,472250112048027,472250134048027,472292250048027,490472312092025,934472250048027] trivial (by decide +kernel)

private theorem h408 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,989567) :=
  node bad 7 989567 1 24 [2,24] [(7,990079),(7,1022335)]
    [472292250048027,0,492272250090047,2,492272250094047] ⟨h381 bad,h407 bad,trivial⟩ (by decide +kernel)

private theorem h409 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42802047) :=
  node bad 8 42802047 3 234136012 [2,12,3,24,15,36] []
    [494272250046029,692494250046033,494272250046035,494272250046037,494272250046029,692474250048027,692494276250047,692494250046033,494272250046029,692334250048027,692336250048027,494470272068025,692474250048027,494476272068025,494272250046029,494470272068025,692474250048027,696494272250047] trivial (by decide +kernel)

private theorem h410 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42277759) :=
  node bad 8 42277759 2 247034 [3,24,27,47] [(8,42802047)]
    [494272250046029,494272250090047,692494250046033,494272250096047,494272250046029,494470272068025,0,696494272250047] ⟨h409 bad,trivial⟩ (by decide +kernel)

private theorem h411 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44374399) :=
  node bad 8 44374399 2 47023 [2,3,23,47] []
    [494272250046029,490272094046031,494272250092047,494272250096047,494272250046035,514272094046031,494272250134047,494272250156047] trivial (by decide +kernel)

private theorem h412 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42277247) :=
  node bad 8 42277247 1 24 [2,24] [(8,42277759),(8,44374399)]
    [494272250046029,0,494272250090047,494272250092047,2,494272250096047] ⟨h410 bad,h411 bad,trivial⟩ (by decide +kernel)

private theorem h413 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334207) :=
  node bad 7 334207 1 24 [2,4] [(7,334335),(7,334719),(7,350591),(7,989567),(8,42277247)]
    [0,2,4,6,8] ⟨h377 bad,h399 bad,h406 bad,h408 bad,h412 bad,trivial⟩ (by decide +kernel)

private theorem h414 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,335839) :=
  node bad 7 335839 2 124025 [12,14,24,5] [(7,335871)]
    [0,268252072048031,272248068054031,468272250070029,512272248068031,514272248068031] ⟨h368 bad,trivial⟩ (by decide +kernel)

private theorem h415 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,351199) :=
  node bad 7 351199 2 245012 [1,2,12,45] [(7,351231)]
    [0,492290272068025,494290272068025,470290272068025,512290272068025,514290272068025] ⟨h369 bad,trivial⟩ (by decide +kernel)

private theorem h416 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1514463) :=
  node bad 7 1514463 3 136125014 [12,13,4,25,16,36] []
    [512272248068031,512272248068035,512290272068025,512294272068025,512272248068031,512290272068025,512314272068025] trivial (by decide +kernel)

private theorem h417 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80026591) :=
  node bad 8 80026591 1 257 [12,57] []
    [514272248068031,470314272068025,514290272068025,512314272068025,516314272068025,514272248068035,474314272068025,514294272068025,534314272068025,556314272068025] trivial (by decide +kernel)

private theorem h418 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75832287) :=
  node bad 8 75832287 3 136125014 [12,13,4,25,16,36] [(8,80026591)]
    [514272248068031,514272248068035,514272248068037,514290272068025,514294272068025,514296272068025,514272248068031,514290272068025,0,514316272068025] ⟨h417 bad,trivial⟩ (by decide +kernel)

private theorem h419 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334815) :=
  node bad 7 334815 1 125 [12,15] [(7,335839),(7,343039),(7,351199),(7,1514463),(8,75832287)]
    [0,2,4,6,8] ⟨h414 bad,h38 bad,h415 bad,h416 bad,h418 bad,trivial⟩ (by decide +kernel)

private theorem h420 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1007455) :=
  node bad 7 1007455 3 136034012 [1,4,34,5,15,16] []
    [692490252046031,692250090052027,492250090054027,692490252046031,492290272068025,490272254068031,692490252046031,692250090052027,492272090074025,692490252046031,692274252048031,692250090052027,692490252046031,692490312070025,734492250090027] trivial (by decide +kernel)

private theorem h421 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,483167) :=
  node bad 7 483167 1 136 [13,16] [(7,352127),(7,1007455)]
    [490272068052031,0,2,690512272048031,734490252068031] ⟨h378 bad,h420 bad,trivial⟩ (by decide +kernel)

private theorem h422 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,352095) :=
  node bad 7 352095 2 245012 [1,24,25,45] [(7,352127),(7,483167)]
    [0,490272068052031,490272068054031,0,2,490272254068031] ⟨h378 bad,h421 bad,trivial⟩ (by decide +kernel)

private theorem h423 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1932127) :=
  node bad 7 1932127 3 135034012 [1,12,4,34,15,36] []
    [912470272068025,692490312070025,690492312072025,692490312054027,912470272068025,692490312070025,692490270074025,490312274068025,692490312070025,912470272068025,714490272068025] trivial (by decide +kernel)

private theorem h424 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,883551) :=
  node bad 7 883551 3 136034012 [2,12,13,34,5,6] [(7,1932127)]
    [490292270068025,690272250048035,692490270074025,490292270068025,692490270094025,490292270068025,0,490334270068025,490472270068025,0,734490270068025] ⟨h423 bad,trivial⟩ (by decide +kernel)

private theorem h425 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1407839) :=
  node bad 7 1407839 4 245135034012 [2,13,4,24,15,35,6,26] [(7,1932127)]
    [690272250048035,690312254048027,690272250074049,0,712694250048027,690514312048027,0,914712250048027] ⟨h423 bad,trivial⟩ (by decide +kernel)

private theorem h426 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,359263) :=
  node bad 7 359263 1 136 [13,16] [(7,392031),(7,883551),(7,1407839)]
    [0,490472270068025,2,4,734490270068025] ⟨h254 bad,h424 bad,h425 bad,trivial⟩ (by decide +kernel)

private theorem h427 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,102095711) :=
  node bad 8 102095711 1 34 [2,3] []
    [490312268072025,490272112068025,914692250048027,490312094072025,490312096072025,490312268072025,914468312072025,914712250048027,914692250048027,694490312072025,696490312072025] trivial (by decide +kernel)

private theorem h428 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1432415) :=
  node bad 7 1432415 3 245156034 [3,24,25,35,16,46] [(8,102095711)]
    [490312268072025,490272112068025,490312094072025,490312268072025,694490312072025,490272112068025,490312268072025,490314272068025,490272112068025,1134490272068025,490272112068025,490312268072025,0] ⟨h427 bad,trivial⟩ (by decide +kernel)

private theorem h429 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1924959) :=
  node bad 7 1924959 3 136034012 [2,12,13,4,34,15] []
    [490272112068025,912272250048035,692490312070025,490272112068025,692312090074025,490272112068025,692312248050027,692334250048027,490272112068025,490472312068025,692490312070025,734490312068025] trivial (by decide +kernel)

private theorem h430 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1923935) :=
  node bad 7 1923935 4 245136034012 [1,12,3,13,24,45,46,56] [(7,1924959)]
    [0,692490312052027,692490312054027,692490312094025,912694250048027,692334250048027,490472312068025,734490312068025,0,912470272068025,912514272068025] ⟨h429 bad,trivial⟩ (by decide +kernel)

private theorem h431 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1399647) :=
  node bad 7 1399647 1 136 [13,16] [(7,1407839),(7,1432415),(7,1923935)]
    [2,490472312068025,4,0,734490312068025] ⟨h425 bad,h428 bad,h430 bad,trivial⟩ (by decide +kernel)

private theorem h432 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,351071) :=
  node bad 7 351071 1 125 [12,25] [(7,351199),(7,352095),(7,359263),(7,1399647)]
    [2,4,0,6,490314272068025] ⟨h415 bad,h422 bad,h426 bad,h431 bad,trivial⟩ (by decide +kernel)

private theorem h433 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2039647) :=
  node bad 7 2039647 3 136034012 [1,4,5,15,16,36] []
    [692512246048031,492272112068025,492272068054031,692512246048031,692312248050027,692312254048027,692512246048031,692252074048031,692312248050027,692512246048031,692490312070025,694492312050027,692512246048031,692312248050027,492312274068025] trivial (by decide +kernel)

private theorem h434 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,991071) :=
  node bad 7 991071 4 246136034012 [1,2,12,34,5,15,36,46] [(7,1007455),(7,2039647)]
    [692252074048031,692252094050027,692274252048031,692334250048027,0,692494252050027,2,692534250048027] ⟨h420 bad,h433 bad,trivial⟩ (by decide +kernel)

private theorem h435 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2055007) :=
  node bad 7 2055007 3 136034012 [1,4,34,25,35,16] []
    [490472312068025,692490312052027,692490252054027,490472312068025,492290272068025,692312254048027,490472312068025,692490312052027,692490312074025,490472312068025,490312274068025,692490312052027,490472312068025,734490312068025] trivial (by decide +kernel)

private theorem h436 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1006431) :=
  node bad 7 1006431 3 245034012 [12,3,24,34,5,6] [(7,2055007)]
    [492290272068025,492272250068035,692490252054027,492290272068025,692490252094027,490472270068025,0,514492272068025,492290272068025,0,914492272068025] ⟨h435 bad,trivial⟩ (by decide +kernel)

private theorem h437 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2038623) :=
  node bad 7 2038623 4 246136034012 [12,3,4,34,5,35,16,26] [(7,2055007)]
    [492272250068035,492272250068055,492312274068025,734492312068025,0,512494272068025,0,934512272068025] ⟨h435 bad,trivial⟩ (by decide +kernel)

private theorem h438 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,990047) :=
  node bad 7 990047 1 125 [12,15] [(7,991071),(7,1006431),(7,2038623)]
    [0,492470272068025,2,4,514492272068025] ⟨h434 bad,h436 bad,h437 bad,trivial⟩ (by decide +kernel)

private theorem h439 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44383583) :=
  node bad 8 44383583 1 247 [2,47] []
    [272250070054029,494470272068025,490272094070025,492272094070025,496272094070025,272250070048035,474272094070025,514272094070025,534272094070025,556272094070025] trivial (by decide +kernel)

private theorem h440 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42286431) :=
  node bad 8 42286431 1 247 [24,27] [(8,44383583)]
    [0,494272250070029,694272250070049,914272250070049,934272250070049,956272250070049] ⟨h439 bad,trivial⟩ (by decide +kernel)

private theorem h441 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,59072351) :=
  node bad 8 59072351 1 347 [24,34] []
    [494272090074025,694272254048031,490474272068025,714490272068025,734494250090027,756490272068025,494272090074025,494290272068025,694514272090025,934490272068025,956490272068025] trivial (by decide +kernel)

private theorem h442 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42295135) :=
  node bad 8 42295135 1 247 [24,57] [(8,59072351)]
    [490272068054031,490272254068031,490474272068025,534490272068025,556490272068025,490272068054031,494290272068025,0,934490272068025,956490272068025] ⟨h441 bad,trivial⟩ (by decide +kernel)

private theorem h443 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43335519) :=
  node bad 8 43335519 1 136 [13,56] []
    [494270112068025,512494270068025,494292270068025,494334270068025,494336270068025,494270112068025,494472270068025,692494312070025,734494270068025,736494270068025] trivial (by decide +kernel)

private theorem h444 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43327327) :=
  node bad 8 43327327 1 136 [13,16] [(8,43335519)]
    [494272112068025,512494272068025,692494312050027,0,734494312068025,736494312068025] ⟨h443 bad,trivial⟩ (by decide +kernel)

private theorem h445 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42278751) :=
  node bad 8 42278751 1 15 [1,25] [(8,42286431),(8,42295135),(8,43327327)]
    [0,2,494272112068025,494272114068025,494272116068025,0,494290272068025,4,494314272068025,494316272068025] ⟨h440 bad,h442 bad,h444 bad,trivial⟩ (by decide +kernel)

private theorem h446 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,109402975) :=
  node bad 8 109402975 1 257 [25,47] []
    [914272250068055,490314272068025,490474272068025,534490272068025,556490272068025,490272114068025,490314272068025,714490272068025,1134490272068025,1156490272068025] trivial (by decide +kernel)

private theorem h447 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42302303) :=
  node bad 8 42302303 4 245135034012 [12,13,24,34,5,6,56,7] [(8,109402975)]
    [494290272068025,690272250048037,494470272068025,690494250056027,494470272068025,690494272076025,494290272068025,690494272096025,494290272068025,490314272068025,490316272068025,494470272068025,714490272068025,716490272068025,494470272068025,0,516494270068025,494290272068025,0,916494270068025] ⟨h446 bad,trivial⟩ (by decide +kernel)

private theorem h448 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43350879) :=
  node bad 8 43350879 1 136 [13,56] []
    [690494312072025,512494270068025,490292270068025,490334270068025,490336270068025,690494312072025,490472270068025,912494270068025,734490270068025,736490270068025] trivial (by decide +kernel)

private theorem h449 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,43342687) :=
  node bad 8 43342687 1 156 [15,16] [(8,43350879)]
    [490272112068025,512494272068025,0,912494272068025,1134490272068025,1136490272068025] ⟨h448 bad,trivial⟩ (by decide +kernel)

private theorem h450 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42294111) :=
  node bad 8 42294111 1 125 [12,25] [(8,42295135),(8,42302303),(8,43342687)]
    [0,2,494290272068025,4,490314272068025,490316272068025] ⟨h442 bad,h447 bad,h449 bad,trivial⟩ (by decide +kernel)

private theorem h451 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,109386591) :=
  node bad 8 109386591 1 257 [25,27] [(8,109402975)]
    [494272114068025,494314272068025,714494272068025,0,1134494272068025,1156494272068025] ⟨h446 bad,trivial⟩ (by decide +kernel)

private theorem h452 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42277727) :=
  node bad 8 42277727 1 125 [12,15] [(8,42278751),(8,42294111),(8,109386591)]
    [0,494470272068025,2,512494272068025,4,516494272068025] ⟨h445 bad,h450 bad,h451 bad,trivial⟩ (by decide +kernel)

private theorem h453 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334687) :=
  node bad 7 334687 1 24 [2,4] [(7,334719),(7,334815),(7,351071),(7,990047),(8,42277727)]
    [2,0,4,6,8] ⟨h399 bad,h419 bad,h432 bad,h438 bad,h452 bad,trivial⟩ (by decide +kernel)

private theorem h454 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,998751) :=
  node bad 7 998751 1 246 [24,26] [(7,965983),(7,999263)]
    [0,492272250070029,2,712492250090027,934272250070049] ⟨h348 bad,h266 bad,trivial⟩ (by decide +kernel)

private theorem h455 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,343391) :=
  node bad 7 343391 1 24 [2,4] [(7,343519),(7,343935),(7,359775),(7,998751),(8,42286431)]
    [0,2,4,6,8] ⟨h291 bad,h74 bad,h293 bad,h454 bad,h440 bad,trivial⟩ (by decide +kernel)

private theorem h456 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1416671) :=
  node bad 7 1416671 3 156036012 [2,3,14,15,16,56] []
    [272250112048035,272250112046029,312254072050029,292250112048027,312248134050027,472250112048027,292250112048027,734250112048027] trivial (by decide +kernel)

private theorem h457 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19242463) :=
  node bad 8 19242463 4 136037025014 [12,3,4,5,45,16,7,37] []
    [272250074048037,268250074048033,294272074048031,296272074048031,272250074052029,272250074056029,470272074048031,272250074052029,514272074048031,516272074048031,268250074048033,270248074050033,276250074048033,272250074052029,272248092074031,272250112074029,736250074048033] trivial (by decide +kernel)

private theorem h458 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,69574111) :=
  node bad 8 69574111 2 136015 [1,5,15,36] []
    [272250114046029,268250114048033,314272074050029,276250114072029,272250114052029,292250114048027,334250114048027,336250114048027] trivial (by decide +kernel)

private theorem h459 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,136682975) :=
  node bad 8 136682975 4 125067024013 [12,13,4,5,45,6,7,67] []
    [272250134048037,272250134046029,272134076050029,272250134046029,272250134056029,272250134046029,292250134048027,494272134050029,496272134050029,312248134050027,334250114048027,316248134050027,272250134046029,312248134050027,514272134048031,516272134048031] trivial (by decide +kernel)

private theorem h460 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,368095) :=
  node bad 7 368095 3 36025014 [1,2,4,14,25,36] [(7,376287),(7,1416671),(8,19242463),(8,69574111),(8,136682975)]
    [0,2,6,0,4,2,8] ⟨h314 bad,h456 bad,h457 bad,h458 bad,h459 bad,trivial⟩ (by decide +kernel)

private theorem h461 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1432031) :=
  node bad 7 1432031 3 156124013 [1,3,24,15,16,56] []
    [490312246072029,490312268072025,490312274072025,490312246072029,490312254072029,490312268072025,490312294072025] trivial (by decide +kernel)

private theorem h462 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,38132191) :=
  node bad 8 38132191 2 36012 [1,2,12,36] []
    [490294272068025,490294272070025,290274094072025,490294272076025,490294272092025,312294090072025,334290094072025,490294272136025] trivial (by decide +kernel)

private theorem h463 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,71686623) :=
  node bad 8 71686623 1 36 [1,36] []
    [490314272046029,490314272068025,490314272070025,490314272074025,490314272076025,490314272052029,490314292072025,490314272112025,490314272134025,490314272136025] trivial (by decide +kernel)

private theorem h464 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,138795487) :=
  node bad 8 138795487 2 245012 [1,2,12,45] []
    [490334268072025,492334290072025,494334290072025,496334290072025,490334270072025,512334290072025,514334290072025,516334290072025] trivial (by decide +kernel)

private theorem h465 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,383455) :=
  node bad 7 383455 3 145136012 [1,2,12,13,45,36] [(7,907743),(7,1432031),(8,38132191),(8,71686623),(8,138795487)]
    [0,2,8,0,4,2,6] ⟨h125 bad,h461 bad,h462 bad,h463 bad,h464 bad,trivial⟩ (by decide +kernel)

private theorem h466 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1546719) :=
  node bad 7 1546719 3 256036024 [1,2,12,6,16,26] [(7,1423839),(7,1432031),(7,1514463)]
    [4,290252112048027,312248094052027,468272250052029,2,494272250052029,4,270252072050029,272250074052029,492312268072025,0,734312248052027,470312248052027,2,514312248052027,0,512290272092025,1134272250052029] ⟨h316 bad,h461 bad,h416 bad,trivial⟩ (by decide +kernel)

private theorem h467 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75865567) :=
  node bad 8 75865567 2 36015 [1,5,15,36] []
    [514272248046031,514268072048031,514272074048031,514272076048031,514252072048031,514292072048031,514272134048031,514272136048031] trivial (by decide +kernel)

private theorem h468 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75880927) :=
  node bad 8 75880927 1 36 [1,36] []
    [514290246048033,514290272068025,514290272070025,514290272074025,514290272076025,514290252048027,514290272092025,514312090072025,514290272134025,514290272136025] trivial (by decide +kernel)

private theorem h469 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76913119) :=
  node bad 8 76913119 2 156036 [3,15,16,56] []
    [514312248052027,514312248092027,514312134048027,514312136048027,514472312048027,514312268072025,734514312048027,736514312048027] trivial (by decide +kernel)

private theorem h470 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80583135) :=
  node bad 8 80583135 1 157 [12,57] []
    [314248092050027,514292270072025,490314292072025,514312248092027,514316292072025,314248092054027,514292274072025,494314292072025,514334248092027,514356292072025] trivial (by decide +kernel)

private theorem h471 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,2495977951) :=
  node bad 9 2495977951 1 257 [12,57] []
    [272254076050029,470314272076025,514290272076025,512314272076025,516314272076025,518314272076025,272250076054029,474314272076025,514294272076025,534314272076025,556314272076025,558314272076025] trivial (by decide +kernel)

private theorem h472 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,17528363487) :=
  node bad 9 17528363487 1 257 [12,57] []
    [314248136050027,470314272136025,514290272136025,512314272136025,516314272136025,518314272136025,314248136054027,474314272136025,514294272136025,534314272136025,556314272136025,558314272136025] trivial (by decide +kernel)

private theorem h473 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,80058847) :=
  node bad 8 80058847 2 36012 [1,2,12,36] [(8,80026591),(8,80583135),(9,2495977951),(9,17528363487)]
    [0,270254072050029,274250072054029,4,2,312254072050029,334250072054029,6] ⟨h417 bad,h470 bad,h471 bad,h472 bad,trivial⟩ (by decide +kernel)

private theorem h474 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,9202670047) :=
  node bad 9 9202670047 1 36 [1,36] []
    [514316272046029,514316272068025,514316272070025,514316272074025,514316272076025,514316272078025,514316252048027,514316292072025,514316272112025,514316272134025,514316272136025,514316272138025] trivial (by decide +kernel)

private theorem h475 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,75864543) :=
  node bad 8 75864543 1 125 [12,25] [(8,75865567),(8,75872735),(8,75880927),(8,76913119),(8,80058847),(9,9202670047)]
    [0,2,4,6,8,10] ⟨h467 bad,h317 bad,h468 bad,h469 bad,h473 bad,h474 bad,trivial⟩ (by decide +kernel)

private theorem h476 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,367071) :=
  node bad 7 367071 1 125 [12,15] [(7,368095),(7,375295),(7,383455),(7,1546719),(8,75864543)]
    [0,2,4,6,8] ⟨h460 bad,h313 bad,h465 bad,h466 bad,h475 bad,trivial⟩ (by decide +kernel)

private theorem h477 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,375679) :=
  node bad 7 375679 3 125024016 [1,2,12,3,13,23] [(7,326527),(7,834431),(7,1391487)]
    [2,470272112068025,470272134068025,468292270072025,4,468334270072025,468270090072025,2,468270094072025,0,492470272068025,494470272068025,470290272068025,4,470314272068025,0,512468270072025,514468270072025] ⟨h97 bad,h91 bad,h389 bad,trivial⟩ (by decide +kernel)

private theorem h478 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19258239) :=
  node bad 8 19258239 1 245 [12,24] []
    [468272090074025,690246074048033,490472312068025,490474272068025,516468272074025,468272090074025,468290272074025,690246074048033,468272092074025,914468272074025,916468272074025] trivial (by decide +kernel)

private theorem h479 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,383871) :=
  node bad 7 383871 3 234036012 [1,2,12,24,34,36] [(7,326527),(7,908159),(8,19258239)]
    [468270090072025,4,2,490272112068025,490272134068025,0,490474272068025] ⟨h97 bad,h134 bad,h478 bad,trivial⟩ (by decide +kernel)

private theorem h480 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,367487) :=
  node bad 7 367487 1 125 [12,15] [(7,368511),(7,375679),(7,383871),(7,1514367),(8,75864959)]
    [0,2,4,6,8] ⟨h380 bad,h477 bad,h479 bad,h382 bad,h397 bad,trivial⟩ (by decide +kernel)

private theorem h481 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,383967) :=
  node bad 7 383967 3 245034012 [1,2,12,34,45,6] []
    [268250070048033,268250074048033,490268094072025,492290272068025,494290272068025,470290272068025,512290272068025,514290272068025] trivial (by decide +kernel)

private theorem h482 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,384863) :=
  node bad 7 384863 3 34025016 [1,3,4,34,25,16] []
    [490272068052031,490272112068025,490272134068025,490272068052031,490272068054031,490272112068025,490272114068025] trivial (by decide +kernel)

private theorem h483 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,383839) :=
  node bad 7 383839 1 125 [12,25] [(7,383967),(7,384863),(7,392031),(7,1432415)]
    [2,4,0,6,490314272068025] ⟨h481 bad,h482 bad,h254 bad,h428 bad,trivial⟩ (by decide +kernel)

private theorem h484 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,908639) :=
  node bad 7 908639 3 46025013 [1,13,4,25,6,46] []
    [490272092046031,490272092070025,490272092074025,490272092046031,490272092054031,490272092070025,490272114092025] trivial (by decide +kernel)

private theorem h485 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1432927) :=
  node bad 7 1432927 3 245156012 [1,2,12,13,45,56] []
    [490314272112025,292250112048027,334250112048027,490272112068025,492312090072025,494312090072025,470312090072025,514312090072025] trivial (by decide +kernel)

private theorem h486 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,36034911) :=
  node bad 8 36034911 2 136012 [1,2,12,36] []
    [490268094072025,490270094072025,490274094072025,490276094072025,490292094072025,490312094072025,490334094072025,490336094072025] trivial (by decide +kernel)

private theorem h487 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,69590367) :=
  node bad 8 69590367 2 136012 [1,2,12,36] []
    [290272114068025,490270114072025,490274114072025,490276114072025,490292114072025,490312114072025,490334114072025,490336114072025] trivial (by decide +kernel)

private theorem h488 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,136699231) :=
  node bad 8 136699231 2 245012 [1,2,12,45] []
    [490272134068025,492272134090025,494272134090025,496272134090025,490272134070025,512272134090025,514272134090025,516272134090025] trivial (by decide +kernel)

private theorem h489 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,384351) :=
  node bad 7 384351 3 45036012 [1,2,12,3,45,36] [(7,908639),(7,1432927),(8,36034911),(8,69590367),(8,136699231)]
    [0,2,8,0,4,2,6] ⟨h484 bad,h485 bad,h486 bad,h487 bad,h488 bad,trivial⟩ (by decide +kernel)

private theorem h490 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1956703) :=
  node bad 7 1956703 3 245034012 [1,12,3,4,34,45] []
    [490272112068025,692490312052027,490312092054027,692490312052027,912494272068025,490272112068025,912470272068025,692490312052027,912514272068025] trivial (by decide +kernel)

private theorem h491 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1964383) :=
  node bad 7 1964383 3 245046012 [1,23,4,25,45,36] []
    [712490252092027,712250092054027,490292270072025,712490252092027,490312254092027,712490252092027,490272092070025,712250134048027,490292270072025,712490252092027,934490270072025,490292270072025,712490252092027,912494270072025] trivial (by decide +kernel)

private theorem h492 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1956191) :=
  node bad 7 1956191 4 245156036012 [1,3,13,24,25,45,6,16] [(7,1956703),(7,1964383)]
    [490312092054027,490312254092027,490472312092025,0,2,734490312092025,490314272092025,2,1134490272092025] ⟨h490 bad,h491 bad,trivial⟩ (by decide +kernel)

private theorem h493 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,907615) :=
  node bad 7 907615 1 125 [12,25] [(7,907743),(7,908639),(7,915807),(7,1956191)]
    [2,4,0,6,490314272092025] ⟨h125 bad,h484 bad,h343 bad,h492 bad,trivial⟩ (by decide +kernel)

private theorem h494 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,383327) :=
  node bad 7 383327 1 24 [2,24] [(7,383455),(7,383839),(7,384351),(7,907615),(8,36034911)]
    [0,2,4,6,8] ⟨h465 bad,h483 bad,h489 bad,h493 bad,h486 bad,trivial⟩ (by decide +kernel)

private theorem h495 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1023839) :=
  node bad 7 1023839 1 125 [12,5] []
    [692250070048033,492290272068025,492272112068025,492314272068025,492470272068025,692250090052027,492272112068025,514492272068025] trivial (by decide +kernel)

private theorem h496 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1023327) :=
  node bad 7 1023327 3 246136125 [1,2,12,6,16,26] [(7,908639),(7,965983),(7,1023839)]
    [2,290252092050027,314252092050027,470252072048031,0,514252072048031,268252072048031,2,274252072048031,4,512272092070025,734252092050027,468252092050027,0,494252092050027,4,492312090072025,934252072048031] ⟨h484 bad,h348 bad,h495 bad,trivial⟩ (by decide +kernel)

private theorem h497 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1039199) :=
  node bad 7 1039199 2 125016 [12,13,24,6] []
    [492290272068025,692250090052027,272250068052035,492290272068025,692490312052027,692334250048027,692250090052027,492290272068025,692490312052027,490314272068025,692250090052027,490472270068025,692490312052027,514492272068025] trivial (by decide +kernel)

private theorem h498 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2087263) :=
  node bad 7 2087263 1 13 [1,36] []
    [490472312092025,692490312052027,490272092070025,490272092074025,490472312092025,492290272068025,712490252092027,490312274072025] trivial (by decide +kernel)

private theorem h499 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,137353567) :=
  node bad 8 137353567 1 245 [12,24] []
    [492272134090025,490472270092025,912250134048027,534490272092025,516492272134025,492272134090025,492290272134025,490270134068025,912250134048027,914492272134025,916492272134025] trivial (by decide +kernel)

private theorem h500 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1038687) :=
  node bad 7 1038687 3 246036012 [1,2,12,24,36,46] [(7,1039199),(7,2087263),(8,137353567)]
    [0,490272092070025,490272092074025,492312090072025,4,2,534490272092025] ⟨h497 bad,h498 bad,h499 bad,trivial⟩ (by decide +kernel)

private theorem h501 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2071391) :=
  node bad 7 2071391 1 125 [12,56] []
    [492272112068025,692512270048033,492290272068025,492314272068025,492272112068025,492470272068025,692490312052027,514492272068025] trivial (by decide +kernel)

private theorem h502 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2079071) :=
  node bad 7 2079071 1 24 [2,46] []
    [512292270072025,692512270048033,490272092070025,492270094072025,512292270072025,492470272068025,712490252092027,512494270072025] trivial (by decide +kernel)

private theorem h503 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,2070879) :=
  node bad 7 2070879 3 125024013 [1,2,12,6,16,26] [(7,2071391),(7,2079071),(7,2087263)]
    [0,512272092070025,512272092074025,492312268072025,2,492312274072025,0,492312090072025,492312094072025,512468272092025,4,512494272092025,2,512290272092025,512314272092025,492470312072025,4,514492312072025] ⟨h501 bad,h502 bad,h498 bad,trivial⟩ (by decide +kernel)

private theorem h504 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,76519775) :=
  node bad 8 76519775 3 136046012 [1,2,12,36,46] []
    [514492272068025,514492090072025,514492094072025,514492096072025,514492312072025,514492272134025,514492272136025,514492272068025,514492270072025,514492274072025,514492276072025,514492312072025,514492334072025,514492336072025] trivial (by decide +kernel)

private theorem h505 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,1022303) :=
  node bad 7 1022303 1 125 [12,15] [(7,964991),(7,1023327),(7,1038687),(7,2070879),(8,76519775)]
    [2,0,4,6,8] ⟨h319 bad,h496 bad,h500 bad,h503 bad,h504 bad,trivial⟩ (by decide +kernel)

private theorem h506 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42310111) :=
  node bad 8 42310111 2 36014 [1,4,14,36] []
    [494272250046029,494270072050029,494272250074029,494272250076029,494272250052029,494312072050029,494272250134029,494272250136029] trivial (by decide +kernel)

private theorem h507 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42834783) :=
  node bad 8 42834783 2 346013 [1,34,36,46] [(8,42318687)]
    [692494250046033,494272092070025,494272092074025,494272092076025,692494250046033,0,692274250048033,692276250048033] ⟨h358 bad,trivial⟩ (by decide +kernel)

private theorem h508 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42310495) :=
  node bad 8 42310495 1 36 [3,16] [(8,42834783)]
    [494272250068053,0,494272112068025,494272134068025,494272136068025,494472250068033,0,712494250068033,734494250068033,736494250068033] ⟨h507 bad,trivial⟩ (by decide +kernel)

private theorem h509 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42327391) :=
  node bad 8 42327391 1 136 [1,36] []
    [494250090046033,494290272068025,494270090072025,494274090072025,494276090072025,494250090052027,494292090072025,494312090072025,494334090072025,494336090072025] trivial (by decide +kernel)

private theorem h510 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42834271) :=
  node bad 8 42834271 1 36 [13,6] [(8,42834783)]
    [494272250092047,0,494272092070025,494272092074025,494272092076025,494472250092027,0,712494250092027,734494250092027,736494250092027] ⟨h507 bad,trivial⟩ (by decide +kernel)

private theorem h511 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,45456735) :=
  node bad 8 45456735 1 47 [2,47] []
    [312248094050027,494272112068025,494312090072025,494312092050027,494312096072025,312254094050027,494272112074025,514312094072025,494312134050027,494312156072025] trivial (by decide +kernel)

private theorem h512 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,2728762719) :=
  node bad 9 2728762719 1 247 [2,47] []
    [494276072050029,468276094072025,494276090072025,492276094072025,496276094072025,498276094072025,276254072048031,474276094072025,514276094072025,534276094072025,556276094072025,558276094072025] trivial (by decide +kernel)

private theorem h513 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,17761148255) :=
  node bad 9 17761148255 1 247 [2,47] []
    [336248094050027,468336094072025,494336090072025,492336094072025,496336094072025,498336094072025,336254094050027,474336094072025,514336094072025,534336094072025,556336094072025,558336094072025] trivial (by decide +kernel)

private theorem h514 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44408159) :=
  node bad 8 44408159 2 136012 [1,2,12,36] [(8,44349791),(8,45456735),(9,2728762719),(9,17761148255)]
    [272248068054031,0,272254074048031,4,272248092054031,2,272254134048031,6] ⟨h364 bad,h511 bad,h512 bad,h513 bad,trivial⟩ (by decide +kernel)

private theorem h515 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,45586783) :=
  node bad 8 45586783 1 47 [2,47] []
    [312248094052027,512494272068025,494312090072025,492312094072025,494312096072025,312254094052027,512494272074025,514312094072025,534312094072025,494312156072025] trivial (by decide +kernel)

private theorem h516 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,111515999) :=
  node bad 8 111515999 2 136012 [1,2,12,36] []
    [514268094072025,514270094072025,514274094072025,514276094072025,514292094072025,514312094072025,514334094072025,514336094072025] trivial (by decide +kernel)

private theorem h517 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,9708083551) :=
  node bad 9 9708083551 2 47036 [1,2,36,47] []
    [516494272068025,516272094070025,516494272074025,516272094076025,516272094078025,516494272092025,516312094072025,516494272134025,516272136094025,516272138094025,516494272068025,516494090072025,516494272092025,516494096072025,516494098072025,516494272074025,516494114072025,516494272134025,516494156072025,516494158072025] trivial (by decide +kernel)

private theorem h518 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,44407135) :=
  node bad 8 44407135 1 125 [12,15] [(8,36034911),(8,44349791),(8,44408159),(8,45586783),(8,111515999),(9,9708083551)]
    [4,2,0,6,8,10] ⟨h486 bad,h364 bad,h514 bad,h515 bad,h516 bad,h517 bad,trivial⟩ (by decide +kernel)

private theorem h519 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,4605712735) :=
  node bad 9 4605712735 1 136 [1,36] []
    [494250096046033,494268096072025,494270096072025,494274096072025,494276096072025,494278096072025,494250096052027,494292096072025,494312096072025,494334096072025,494336096072025,494338096072025] trivial (by decide +kernel)

private theorem h520 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,42309983) :=
  node bad 8 42309983 1 24 [2,24] [(8,42310111),(8,42310495),(8,42327391),(8,42834271),(8,44407135),(9,4605712735)]
    [0,2,4,6,8,10] ⟨h506 bad,h508 bad,h509 bad,h510 bad,h518 bad,h519 bad,trivial⟩ (by decide +kernel)

private theorem h521 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,366943) :=
  node bad 7 366943 1 24 [2,4] [(7,367071),(7,367487),(7,383327),(7,1022303),(8,42309983)]
    [0,2,4,6,8] ⟨h476 bad,h480 bad,h494 bad,h505 bad,h520 bad,trivial⟩ (by decide +kernel)

private theorem h522 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19225055) :=
  node bad 8 19225055 2 245012 [1,2,12,45] []
    [468290272074025,492290272074025,494290272074025,496290272074025,470290272074025,512290272074025,514290272074025,516290272074025] trivial (by decide +kernel)

private theorem h523 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,23403007) :=
  node bad 8 23403007 1 24 [2,14] [(8,19225055)]
    [468272250074029,272248090046035,272248092046035,294272250074049,272248096046035,468272250074029,0,472292250048027,474294250048027,496272250046029] ⟨h522 bad,trivial⟩ (by decide +kernel)

private theorem h524 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19208703) :=
  node bad 8 19208703 3 125037024 [12,3,4,15,25,37] [(8,23403007),(8,27597311)]
    [272250074052029,2,272250074056029,468272250074029,472292250048027,494272250046029,496272250046029,0,2,272250114046029,272250134046029,272250156046029] ⟨h523 bad,h375 bad,trivial⟩ (by decide +kernel)

private theorem h525 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,27597279) :=
  node bad 8 27597279 4 136125027014 [12,13,4,15,25,16,36,7] [(8,27597311)]
    [272250074048037,494272250074029,296272250074049,0,272250074052029,272250074056029,0,494272250074029,534272250074029,556272250074029] ⟨h375 bad,trivial⟩ (by decide +kernel)

private theorem h526 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19208671) :=
  node bad 8 19208671 2 125024 [12,4,15,25] [(8,19208703),(8,27597279)]
    [0,272250074052029,2,272250074056029,468272250074029,492272250074029,494272250074029,496272250074029] ⟨h524 bad,h525 bad,trivial⟩ (by decide +kernel)

private theorem h527 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,20258687) :=
  node bad 8 20258687 1 136 [13,15] []
    [468272112074025,512468272074025,692312248050027,734468312050027,336246074048031,468272112074025,512468272074025,692246074048031,712246074048031,734468312050027,736468312074025] trivial (by decide +kernel)

private theorem h528 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19210111) :=
  node bad 8 19210111 1 125 [12,5] [(8,20258687)]
    [470272074048031,468272090074025,0,468314272074025,468316272074025,470272074048031,468272090074025,512468272074025,474272114068025,516468272074025] ⟨h527 bad,trivial⟩ (by decide +kernel)

private theorem h529 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,52771711) :=
  node bad 8 52771711 1 47 [4,37] []
    [694272250046035,494470272068025,470272114068025,470272134068025,470272156068025,470294272068025,494470272068025,914470272068025,934470272068025,956470272068025] trivial (by decide +kernel)

private theorem h530 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19217279) :=
  node bad 8 19217279 1 24 [2,34] [(8,52771711)]
    [468272250074029,468270090074025,468270092074025,0,468270096074025,468272250074029,690272250074049,492470272068025,494470272068025,496470272068025] ⟨h529 bad,trivial⟩ (by decide +kernel)

private theorem h531 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19209087) :=
  node bad 8 19209087 3 125037024 [12,3,24,15,7,37] [(8,19210111),(8,19217279)]
    [0,472250074048033,468272250074057,468272250074029,468272090074025,468272092074025,468272096074025,0,2,512468272074025,514468272074025,516468272074025] ⟨h528 bad,h530 bad,trivial⟩ (by decide +kernel)

private theorem h532 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19225951) :=
  node bad 8 19225951 2 245012 [1,2,12,45] []
    [468272090074025,492272090074025,494272090074025,496272090074025,470272090074025,512272090074025,514272090074025,516272090074025] trivial (by decide +kernel)

private theorem h533 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19224927) :=
  node bad 8 19224927 1 245 [24,25] [(8,19225055),(8,19225951)]
    [2,0,690272250074049,912272250074049,914272250074049,916272250074049] ⟨h522 bad,h532 bad,trivial⟩ (by decide +kernel)

private theorem h534 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19864415) :=
  node bad 8 19864415 2 37012 [12,3,4,37] []
    [692252074048031,692250074048033,492272250068035,272250074048037,692252074048031,692250074048033,492272250068055,492272250068057,492272250068035,492272250068055,492272114068025,492272134068025,492272156068025] trivial (by decide +kernel)

private theorem h535 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19896671) :=
  node bad 8 19896671 1 246 [4,26] []
    [272250074052029,468272092074025,490272092074025,494272092074025,496272092074025,272250074052029,692250074048033,490272092074025,734250094052027,936250074048033] trivial (by decide +kernel)

private theorem h536 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19863903) :=
  node bad 8 19863903 1 246 [24,26] [(8,19864415),(8,19896671)]
    [2,492272250074029,0,912272250074049,734492250094027,936272250074049] ⟨h534 bad,h535 bad,trivial⟩ (by decide +kernel)

private theorem h537 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,61168479) :=
  node bad 8 61168479 1 125 [12,24] []
    [494272090074025,690494272074025,494290272068025,694490312054027,490314272068025,490316272068025,494272090074025,490474270068025,512494272068025,914272250074049,516494272068025] trivial (by decide +kernel)

private theorem h538 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,61152095) :=
  node bad 8 61152095 2 347024 [2,34,37,47] [(8,61168479)]
    [694272250054029,494272090074025,494272092074025,494272096074025,694272250054029,0,694492250054027,694496250054027] ⟨h537 bad,trivial⟩ (by decide +kernel)

private theorem h539 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,61151583) :=
  node bad 8 61151583 1 47 [24,7] [(8,61152095)]
    [494272250074029,0,494272090074025,494272092074025,494272096074025,494272250074029,0,914272250074049,934272250074049,956272250074049] ⟨h538 bad,trivial⟩ (by decide +kernel)

private theorem h540 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,5656353119) :=
  node bad 9 5656353119 1 248 [2,48] []
    [272250074056029,468272096074025,490272096074025,492272096074025,494272096074025,498272096074025,272250074048037,476272096074025,516272096074025,536272096074025,556272096074025,578272096074025] trivial (by decide +kernel)

private theorem h541 {G : SimpleGraph V} (bad : Counter G) : excluded G (9,5387917663) :=
  node bad 9 5387917663 1 248 [24,28] [(9,5656353119)]
    [0,496272250074029,696272250074049,916272250074049,936272250074049,956272250074049,978272250074049] ⟨h540 bad,trivial⟩ (by decide +kernel)

private theorem h542 {G : SimpleGraph V} (bad : Counter G) : excluded G (8,19208543) :=
  node bad 8 19208543 1 24 [2,4] [(8,19208671),(8,19209087),(8,19224927),(8,19863903),(8,61151583),(9,5387917663)]
    [0,2,4,6,8,10] ⟨h526 bad,h531 bad,h533 bad,h536 bad,h539 bad,h541 bad,trivial⟩ (by decide +kernel)

private theorem h543 {G : SimpleGraph V} (bad : Counter G) : excluded G (7,334175) :=
  node bad 7 334175 1 13 [1,13] [(7,334207),(7,334687),(7,343391),(7,366943),(8,19208543)]
    [0,2,4,6,8] ⟨h413 bad,h453 bad,h455 bad,h521 bad,h542 bad,trivial⟩ (by decide +kernel)

private theorem h544 {G : SimpleGraph V} (bad : Counter G) : excluded G (6,6495) :=
  node bad 6 6495 1 13 [1,3] [(6,6527),(6,7135),(6,14687),(7,334175)]
    [0,2,4,6] ⟨h202 bad,h240 bad,h367 bad,h543 bad,trivial⟩ (by decide +kernel)

end TuzaFour

open TuzaConjecture TuzaFour

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hr hn hex
  by_contra hf
  have bad := counter_of_hyp hr hn hf
  obtain ⟨a,b,c,x,y,z,hab,hac,hbc,hax,hbx,hay,hcy,hbz,hcz,hxc,hyb,hza,hxy,hxz,hyz⟩ := hex
  let f : Nat → V
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => x
    | 4 => y
    | _ => z
  apply TuzaFour.h544 bad f
  · have h₁ := hab.ne
    have h₂ := hac.ne
    have h₃ := hbc.ne
    have h₄ := hax.ne
    have h₅ := hbx.ne
    have h₆ := hay.ne
    have h₇ := hcy.ne
    have h₈ := hbz.ne
    have h₉ := hcz.ne
    intro i hi j hj he
    change i < 6 at hi
    change j < 6 at hj
    interval_cases i <;> interval_cases j <;> simp_all [f,ne_comm]
  · have hE : graphEdges 6 6495 = [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4),(1,5),(2,5)] := by decide
    intro e he
    rw [hE] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hab | exact hac | exact hbc | exact hax | exact hbx | exact hay |
        exact hcy | exact hbz | exact hcz
