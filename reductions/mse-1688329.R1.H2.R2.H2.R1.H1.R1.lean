import OMAReductions.R_mse_1688329_R1_H2_R2_H2_R1

-- Reduction mse-1688329.R1.H2.R2.H2.R1.H1.R1 of step mse-1688329.R1.H2.R2.H2.R1.H1
-- Credit: @dywsy21

/-!
# Power-of-two cycles via labelled paths and cycles

Delete the high vertices and use them as labels on the cubic positions.
The resulting graph K is a disjoint union of paths and cycles. Each
position has one label, except that path endpoints have two. In H1 all
components are cycles. In H2 there is at least one path.

A marked edge between two positions with a common label costs two,
and unmarked edges of K cost one. The predicate W records the total
cost of a simple cycle using distinct labels on its marked edges.
RainbowJumps expands these edges through high vertices. Conversely, a
cycle of length at least five projects to a simple cycle of the same
cost. The lower bound on length ensures at least three positions survive.

The reduction proves the following restrictions on the smaller systems.

* GyarfasPaths bounds the overlap of two-step neighborhoods by counting
  the possible centers of length-four paths. A second moment estimate
  then bounds the number of positions in terms of the number of labels.
  The bound improves when triangles and then hexagons are excluded.
* PairCompression converts the forbidden subdivision into a local
  incidence test. With no path endpoints, all choices at the labels are
  forced once the independent set of cubic branches is given.
* ComponentBounds and induction on order exclude any proper nonempty
  union of components meeting every label either zero or at least four
  times. This deletion preserves the high neighbor of every cubic vertex.
* WeightedCut uses Chevalley–Warning over the field of two elements.
  Across disjoint sets L and R, retaining at most three edges at each
  vertex of R leaves at most 2|L| + |R| edges. In a bipartite instance,
  applying this in both directions excludes path endpoints. On cycles,
  keeping at least three positions per label forces their neighbors to
  meet every label at least twice.

The two remaining statements ask for a cycle of cost a power of two
at least sixteen. The proof uses the parent cut estimate for subsets of
labels. For the earlier subdivision argument see Ducoffe and Dumitru,
arXiv:2609.28594, Lemma 3.5.
-/

namespace OMA.R_mse_1688329_R1_H2_R2_H2_R1_H1_R1

open OMA.S_mse_1688329

namespace GyarfasPaths
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-1688329.R1.H2.R1.H1.lean#L4-L11 (via LTS Wiki)
lemma common_eq
    (short : ∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8)
    {x y u v : V} (ne : x ≠ y) (xu : G.Adj x u) (yu : G.Adj y u)
    (xv : G.Adj x v) (yv : G.Adj y v) : u = v := by
  by_contra diff
  let p : G.Walk x x := .cons xu (.cons yu.symm (.cons yv (.cons xv.symm .nil)))
  have cyc : p.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by change 3 ≤ 4; decide⟩
    simp [p, Walk.isPath_def, ne.symm, diff, xu.ne.symm, yu.ne.symm, yv.ne, xv.ne.symm]
  exact (short x p cyc).1 rfl

/-- If the centers form a family at pairwise distance at most two in a graph of
maximum degree two, a center with no neighbor in the family leaves room for
at most two other centers. -/
lemma has_adjacent_center [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {C X : Finset V}
    (cap : ∀ z ∈ C, (G.neighborFinset z ∩ C).card ≤ 2)
    (sub : X ⊆ C)
    (close : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      G.Adj x y ∨ ∃ z ∈ C, G.Adj x z ∧ G.Adj y z)
    (large : 3 < X.card) (x : V) (hx : x ∈ X) :
    ∃ y ∈ X, G.Adj x y := by
  by_contra h
  let N (z : V) := G.neighborFinset z ∩ C
  let R (z : V) := (N z).erase x
  have covered : X.erase x ⊆ (N x).biUnion R := by
    intro y hy
    obtain ⟨ne,inX⟩ := mem_erase.mp hy
    obtain ⟨z,zc,xz,yz⟩ := (close _ hx _ inX ne.symm).resolve_left (fun e => h ⟨y,inX,e⟩)
    exact mem_biUnion.mpr ⟨z, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr xz,zc⟩,
      mem_erase.mpr ⟨ne, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr yz.symm, sub inX⟩⟩⟩
  have count : (X.erase x).card ≤ 2 := calc
    _ ≤ ∑ z ∈ N x, (R z).card := (card_le_card covered).trans card_biUnion_le
    _ ≤ ∑ _z ∈ N x, 1 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨xz,zc⟩ := mem_inter.mp hz
      have nx : x ∈ N z :=
        mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp xz).symm,
          sub hx⟩
      have le : (N z).card ≤ 2 := cap z zc
      rw [show R z = (N z).erase x from rfl, card_erase_of_mem nx]
      omega
    _ ≤ 2 := by simpa only [sum_const, smul_eq_mul, mul_one] using cap x (sub hx)
  have := card_erase_add_one hx
  omega

/-- A family of centers joined to the same high vertex forms a clique of
size at most two. -/
lemma same_color {C X : Finset V} {a : V}
    (short : ∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8)
    (sub : X ⊆ C)
    (close : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      G.Adj x y ∨ ∃ z ∈ C, G.Adj x z ∧ G.Adj y z)
    (out : a ∉ C) (I : Finset V) (hI : I ⊆ X) (color : ∀ x ∈ I, G.Adj a x) :
    I.card ≤ 2 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj x y := by
  have clique : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    apply (close x (hI hx) y (hI hy) ne).resolve_right
    rintro ⟨z,hz,xz,yz⟩
    have eq := common_eq short ne xz yz (color _ hx).symm (color _ hy).symm
    exact out (eq ▸ hz)
  refine ⟨?_,clique⟩
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp big
  have eq := common_eq short xy (clique _ hx _ hz xz) (clique _ hy _ hz yz)
    (color _ hx).symm (color _ hy).symm
  exact out (eq ▸ sub (hI hz))

lemma three_centers [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {C X : Finset V} {a b : V}
    (short : ∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8)
    (cap : ∀ z ∈ C, (G.neighborFinset z ∩ C).card ≤ 2)
    (sub : X ⊆ C) (ha : a ∉ C) (hb : b ∉ C)
    (close : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      G.Adj x y ∨ ∃ z ∈ C, G.Adj x z ∧ G.Adj y z)
    (sides : ∀ x ∈ X, ∀ z ∈ C, G.Adj x z → G.Adj a z ∨ G.Adj b z) :
    X.card ≤ 3 := by
  by_contra! big
  let A := X.filter (G.Adj a)
  let B := X.filter (fun x => ¬ G.Adj a x)
  have sA : A ⊆ X := filter_subset _ _
  have sB : B ⊆ X := filter_subset _ _
  have sep {x y : V} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := by
    rintro rfl
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have ca (x) (h : x ∈ A) : G.Adj a x := (mem_filter.mp h).2
  have cb (y) (h : y ∈ B) : G.Adj b y := by
    obtain ⟨z,hz,yz⟩ := has_adjacent_center cap sub close big y (sB h)
    exact (sides z hz y (sub (sB h)) yz.symm).resolve_left (mem_filter.mp h).2
  obtain ⟨leA,clA⟩ := same_color short sub close ha A sA ca
  obtain ⟨leB,clB⟩ := same_color short sub close hb B sB cb
  have split : A.card + B.card = X.card := card_filter_add_card_filter_not _
  obtain ⟨x,hx,x',hx',nx⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨y,hy,y',hy',ny⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have cross {u u' v v' : V} (hu : u ∈ A) (hu' : u' ∈ A) (hv : v ∈ B) (hv' : v' ∈ B)
      (du : u ≠ u') (dv : v ≠ v') :
      G.Adj u v ∨ G.Adj u' v ∨ G.Adj u v' := by
    rcases close u (sA hu) v (sB hv) (sep hu hv) with e | ⟨z,hz,uz,vz⟩
    · exact .inl e
    rcases sides u (sA hu) z hz uz with az | bz
    · have ne : a ≠ u := fun eq => ha (eq.symm ▸ sub (sA hu))
      have eq := common_eq short ne az uz (ca _ hu') (clA u hu u' hu' du)
      exact .inr (.inl (eq ▸ vz.symm))
    · have ne : b ≠ v := fun eq => hb (eq.symm ▸ sub (sB hv))
      have eq := common_eq short ne bz vz (cb _ hv') (clB v hv v' hv' dv)
      exact .inr (.inr (eq ▸ uz))
  have miss {u u' v v' : V} (hu : u ∈ A) (hu' : u' ∈ A) (hv : v ∈ B) (hv' : v' ∈ B)
      (du : u ≠ u') (dv : v ≠ v') (uv : G.Adj u v) : False := by
    rcases cross hu' hu hv' hv du.symm dv.symm with opp | right | left
    · exact sep hu' hv (common_eq short (sep hu hv') (clA _ hu _ hu' du) opp.symm
        uv (clB _ hv' _ hv dv.symm))
    · have eq := common_eq short dv uv.symm right.symm (cb _ hv).symm (cb _ hv').symm
      exact hb (eq ▸ sub (sA hu))
    · have eq := common_eq short du uv left (ca _ hu).symm (ca _ hu').symm
      exact ha (eq ▸ sub (sB hv))
  rcases cross hx hx' hy hy' nx ny with h | h | h
  · exact miss hx hx' hy hy' nx ny h
  · exact miss hx' hx hy hy' nx.symm ny h
  · exact miss hx hx' hy' hy nx ny.symm h

/-- Otherwise the two paths, with the second reversed, make an octagon. -/
lemma centers_close {C : Finset V} {a b p x q r y s : V}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (ha : a ∉ C) (hb : b ∉ C) (ab : a ≠ b)
    (cp : p ∈ C) (cx : x ∈ C) (cq : q ∈ C) (cr : r ∈ C) (cy : y ∈ C) (cs : s ∈ C)
    (ap : G.Adj a p) (xp : G.Adj x p) (xq : G.Adj x q) (bq : G.Adj b q)
    (ar : G.Adj a r) (yr : G.Adj y r) (ys : G.Adj y s) (bs : G.Adj b s)
    (pq : p ≠ q) (rs : r ≠ s) (xy : x ≠ y) :
    G.Adj x y ∨ ∃ z ∈ C, G.Adj x z ∧ G.Adj y z := by
  by_contra! h
  obtain ⟨na,nc⟩ := h
  have py : p ≠ y := fun e => na (e ▸ xp)
  have qy : q ≠ y := fun e => na (e ▸ xq)
  have xr : x ≠ r := fun e => na (e.symm ▸ yr.symm)
  have xs : x ≠ s := fun e => na (e.symm ▸ ys.symm)
  have pr : p ≠ r := fun e => nc p cp xp (e.symm ▸ yr)
  have ps : p ≠ s := fun e => nc p cp xp (e.symm ▸ ys)
  have qr : q ≠ r := fun e => nc q cq xq (e.symm ▸ yr)
  have qs : q ≠ s := fun e => nc q cq xq (e.symm ▸ ys)
  have left {v} (hv : v ∈ C) : v ≠ a := fun e => ha (e ▸ hv)
  have right {v} (hv : v ∈ C) : v ≠ b := fun e => hb (e ▸ hv)
  let w : G.Walk a a := .cons ap (.cons xp.symm (.cons xq (.cons bq.symm
    (.cons bs (.cons ys.symm (.cons yr (.cons ar.symm .nil)))))))
  have cyc : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by change 3 ≤ 8; decide⟩
    simp [w, Walk.isPath_def, xp.ne.symm, pq, right cp, ps, py, pr, left cp, xq.ne,
      right cx, xs, xy, xr, left cx, right cq, qs, qy, qr, left cq, (right cs).symm,
      (right cy).symm, (right cr).symm, ab.symm, ys.ne.symm, rs.symm, left cs, yr.ne,
      left cy, left cr]
  exact (short a w cyc).2 rfl

/-- If two internally nonadjacent centers share one outer vertex,
the two paths from the other high vertex form a hexagon. -/
lemma shared_hexagon {C : Finset V} {a p x q y s : V}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (ha : a ∉ C) (six : ∀ w : G.Walk a a, w.IsCycle → w.length ≠ 6)
    (cp : p ∈ C) (cx : x ∈ C) (cq : q ∈ C) (cy : y ∈ C) (cs : s ∈ C)
    (xp : G.Adj x p) (xq : G.Adj x q) (aq : G.Adj a q)
    (yp : G.Adj y p) (ys : G.Adj y s) (as' : G.Adj a s)
    (pq : p ≠ q) (ps : p ≠ s) (xy : x ≠ y) (na : ¬G.Adj x y) : False := by
  have qy : q ≠ y := fun e => na (e ▸ xq)
  have xs : x ≠ s := fun e => na (e.symm ▸ ys.symm)
  have qs : q ≠ s := fun e => pq (common_eq short xy xp yp xq (e.symm ▸ ys))
  have left {v} (hv : v ∈ C) : v ≠ a := fun e => ha (e ▸ hv)
  let w : G.Walk a a := .cons aq (.cons xq.symm (.cons xp
    (.cons yp.symm (.cons ys (.cons as'.symm .nil)))))
  apply six w _ rfl
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 6; decide⟩
  simp [w, Walk.isPath_def, xq.ne.symm, pq.symm, qy, qs, left cq, xp.ne, xy, xs,
    left cx, yp.ne.symm, ps, left cp, ys.ne, left cy, left cs]

lemma two_slots {X : Finset V} (p q : V → V)
    (meet : ∀ x ∈ X, ∀ y ∈ X, p x = p y ∨ q x = q y) :
    (∀ x ∈ X, ∀ y ∈ X, p x = p y) ∨ (∀ x ∈ X, ∀ y ∈ X, q x = q y) := by
  by_cases h : ∀ x ∈ X, ∀ y ∈ X, p x = p y
  · exact .inl h
  push Not at h
  obtain ⟨x,hx,y,hy,ne⟩ := h
  have eq := (meet _ hx _ hy).resolve_left ne
  have all (z) (hz : z ∈ X) : q z = q x := by
    rcases meet _ hz _ hx with e | e
    · exact ((meet _ hz _ hy).resolve_left (fun f => ne (e.symm.trans f))).trans eq.symm
    exact e
  exact .inr fun u hu v hv => (all _ hu).trans (all _ hv).symm

/-- A pair of high vertices can be linked through at most three cubic centers.
If adjacent cubic vertices cannot share a high neighbor, the bound is two.
Excluding hexagons through high vertices as well leaves at most one center. -/
lemma fiber_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H C X : Finset V} {a b : V} {t : ℕ}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (sep : Disjoint H C) (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b)
    (cap : ∀ z ∈ C, (G.neighborFinset z ∩ C).card ≤ 2) (sub : X ⊆ C)
    (p q : V → V) (owner : V → V)
    (data : ∀ x ∈ X,
      (G.neighborFinset x ∩ C) = {p x, q x} ∧
      owner (p x) = a ∧ owner (q x) = b ∧ G.Adj a (p x) ∧ G.Adj b (q x))
    (pos : 1 ≤ t)
    (flat : t < 3 → ∀ h ∈ H, ∀ u ∈ C, ∀ v ∈ C, G.Adj h u → G.Adj h v → ¬G.Adj u v)
    (six : t < 2 → ∀ h ∈ H, ∀ w : G.Walk h h, w.IsCycle → w.length ≠ 6) :
    X.card ≤ t := by
  have na := Finset.disjoint_left.mp sep ha
  have nb := Finset.disjoint_left.mp sep hb
  have arms (x) (hx : x ∈ X) :
      p x ∈ C ∧ q x ∈ C ∧ G.Adj x (p x) ∧ G.Adj x (q x) ∧ p x ≠ q x := by
    obtain ⟨e,f,g,-,-⟩ := data x hx
    obtain ⟨u,v⟩ := mem_inter.mp (e.symm ▸ (show p x ∈ ({p x, q x} : Finset V) by simp) :
      p x ∈ G.neighborFinset x ∩ C)
    obtain ⟨w,z⟩ := mem_inter.mp (e.symm ▸ (show q x ∈ ({p x, q x} : Finset V) by simp) :
      q x ∈ G.neighborFinset x ∩ C)
    exact ⟨v,z,(G.mem_neighborFinset ..).mp u,(G.mem_neighborFinset ..).mp w,
      fun h => ab (f.symm.trans ((congrArg owner h).trans g))⟩
  have close (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ne : x ≠ y) :
      G.Adj x y ∨ ∃ z ∈ C, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨cp,cq,xp,xq,pq⟩ := arms _ hx
    obtain ⟨cr,cs,yr,ys,rs⟩ := arms _ hy
    obtain ⟨-,-,-,ap,bq⟩ := data _ hx
    obtain ⟨-,-,-,ar,bs⟩ := data _ hy
    exact centers_close short na nb ab cp (sub hx) cq cr (sub hy) cs
      ap xp xq bq ar yr ys bs pq rs ne
  have alt (x) (hx : x ∈ X) (z) (hz : z ∈ C) (xz : G.Adj x z) :
      z = p x ∨ z = q x := by
    have mem := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr xz, hz⟩
    rwa [(data _ hx).1, mem_insert, mem_singleton] at mem
  have sides (x) (hx : x ∈ X) (z) (hz : z ∈ C) (xz : G.Adj x z) :
      G.Adj a z ∨ G.Adj b z := by
    obtain ⟨-,-,-,ap,bq⟩ := data _ hx
    rcases alt _ hx _ hz xz with rfl | rfl
    · exact .inl ap
    exact .inr bq
  by_cases large : 3 ≤ t
  · exact (three_centers short cap sub na nb close sides).trans large
  have noAdj (x) (hx : x ∈ X) (y) (hy : y ∈ X) : ¬G.Adj x y := by
    intro edge
    obtain ⟨cp,cq,xp,xq,-⟩ := arms _ hx
    obtain ⟨-,-,-,ap,bq⟩ := data _ hx
    rcases sides _ hy _ (sub hx) edge.symm with ax | bx
    · exact flat (by omega) a ha x (sub hx) (p x) cp ax ap xp
    · exact flat (by omega) b hb x (sub hx) (q x) cq bx bq xq
  have meet (x) (hx : x ∈ X) (y) (hy : y ∈ X) : p x = p y ∨ q x = q y := by
    by_cases eq : x = y
    · exact .inl (congrArg p eq)
    obtain ⟨z,hz,xz,yz⟩ := (close _ hx _ hy eq).resolve_left (noAdj _ hx _ hy)
    obtain ⟨-,px,qx,-,-⟩ := data _ hx
    obtain ⟨-,py,qy,-,-⟩ := data _ hy
    rcases alt _ hx z hz xz with f | f <;> rcases alt _ hy z hz yz with g | g
    · exact .inl (f.symm.trans g)
    · exact (ab (px.symm.trans ((congrArg owner (f.symm.trans g)).trans qy))).elim
    · exact (ab (py.symm.trans ((congrArg owner (g.symm.trans f)).trans qx))).elim
    · exact .inr (f.symm.trans g)
  by_cases two : 2 ≤ t
  · by_cases non : X.Nonempty
    · obtain ⟨x,hx⟩ := non
      obtain ⟨cp,cq,-,-,-⟩ := arms _ hx
      rcases two_slots p q meet with e | e
      · refine (card_le_card ?_).trans ((cap _ cp).trans two)
        intro y hy
        rw [e _ hx _ hy]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (arms _ hy).2.2.1.symm,sub hy⟩
      · refine (card_le_card ?_).trans ((cap _ cq).trans two)
        intro y hy
        rw [e _ hx _ hy]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (arms _ hy).2.2.2.1.symm,sub hy⟩
    · simp [not_nonempty_iff_eq_empty.mp non]
  refine le_trans (card_le_one.mpr ?_) pos
  intro x hx y hy
  by_contra ne
  obtain ⟨cp,cq,xp,xq,pq⟩ := arms _ hx
  obtain ⟨cr,cs,yr,ys,rs⟩ := arms _ hy
  obtain ⟨-,-,-,ap,bq⟩ := data _ hx
  obtain ⟨-,-,-,ar,bs⟩ := data _ hy
  rcases meet _ hx _ hy with e | e
  · rw [← e] at yr rs
    exact shared_hexagon short nb (six (by omega) b hb) cp (sub hx) cq (sub hy) cs
      xp xq bq yr ys bs pq rs ne (noAdj _ hx _ hy)
  · rw [← e] at ys rs
    exact shared_hexagon short na (six (by omega) a ha) cq (sub hx) cp (sub hy) cr
      xq xp ap ys yr ar pq.symm rs.symm ne (noAdj _ hx _ hy)

/-- In the subgraph of edges incident to a neighbor of either endpoint,
every other vertex has at most two neighbors apart from the endpoints.
This counts paths whose center is high as well as those with a cubic center. -/
lemma path_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H X : Finset V} {a b : V} {t : ℕ}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b)
    (indep : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v)
    (nbr : ∀ u ∈ H, ∀ v, G.Adj u v → G.degree v = 3)
    (links : ∀ x ∈ X, x ≠ a ∧ x ≠ b ∧
      ∃ p q, G.Adj a p ∧ G.Adj x p ∧ G.Adj x q ∧ G.Adj b q ∧ p ≠ q)
    (pos : 1 ≤ t)
    (flat : t < 3 → ∀ h ∈ H, ∀ u v, G.Adj h u → G.Adj h v → ¬G.Adj u v)
    (six : t < 2 → ∀ h ∈ H, ∀ w : G.Walk h h, w.IsCycle → w.length ≠ 6) :
    X.card ≤ t := by
  classical
  let D (x : V) := G.Adj a x ∨ G.Adj b x
  let K : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (D u ∨ D v)
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let F : Finset V := {a,b}
  let C := Fᶜ
  have inc : F ⊆ H := by simp [F,insert_subset_iff,ha,hb]
  have out (x : V) : x ∈ C ↔ x ≠ a ∧ x ≠ b := by simp [C,F]
  have dis : Disjoint F C := disjoint_compl_right
  have mono : K ≤ G := fun _ _ e => e.1
  have small (u) (w : K.Walk u u) (hw : w.IsCycle) :
      w.length ≠ 4 ∧ w.length ≠ 8 := by
    simpa using short u (w.mapLe mono) ((Walk.isCycle_mapLe mono).mpr hw)
  have bound (x) (hx : x ∈ C) : (K.neighborFinset x ∩ C).card ≤ 2 := by
    by_cases h : D x
    · obtain ⟨v,hv,vx⟩ : ∃ v ∈ F, G.Adj v x := by
        rcases h with e | e
        · exact ⟨a, by simp [F],e⟩
        exact ⟨b,by simp [F],e⟩
      have sub : K.neighborFinset x ∩ C ⊆ (G.neighborFinset x).erase v := by
        intro z hz
        obtain ⟨kz,cz⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp dis hv (e ▸ cz),
          (G.mem_neighborFinset ..).mpr (mono ((K.mem_neighborFinset ..).mp kz))⟩
      refine (card_le_card sub).trans ?_
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr vx.symm),
        card_neighborFinset_eq_degree,nbr _ (inc hv) _ vx]
    · let common (u : V) := G.neighborFinset x ∩ G.neighborFinset u
      have one (v) (ne : x ≠ v) : (common v).card ≤ 1 := by
        apply card_le_one.mpr
        intro r hr s hs
        simp only [common, mem_inter, mem_neighborFinset] at hr hs
        exact common_eq short ne hr.1 hr.2 hs.1 hs.2
      have sub : K.neighborFinset x ∩ C ⊆ common a ∪ common b := by
        intro z hz
        have e := (K.mem_neighborFinset ..).mp (mem_inter.mp hz).1
        have gz := (G.mem_neighborFinset ..).mpr e.1
        rcases e.2.resolve_left h with az | bz
        · exact mem_union_left _ (mem_inter.mpr ⟨gz,(G.mem_neighborFinset ..).mpr az⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨gz,(G.mem_neighborFinset ..).mpr bz⟩)
      obtain ⟨xa,xb⟩ := (out x).mp hx
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (one a xa) (one b xb)))
  have subX : X ⊆ C := fun x hx =>
    (out x).mpr ⟨(links x hx).1,(links x hx).2.1⟩
  have : Nonempty V := ⟨a⟩
  choose! p q ap xp xq bq pq using fun x hx => (links x hx).2.2
  let owner (v : V) := if G.Adj a v then a else b
  apply fiber_bound small dis (show a ∈ F by simp [F]) (show b ∈ F by simp [F])
    ab bound subX p q owner _ pos
  · intro low u hu v _ w _ uv uw vw
    exact flat low _ (inc hu) _ _ uv.1 uw.1 vw.1
  · intro low u hu w hw
    simpa using six low u (inc hu) (w.mapLe mono) ((Walk.isCycle_mapLe mono).mpr hw)
  · intro x hx
    have edge₁ := ap x hx
    have edge₂ := bq x hx
    have cp : p x ∈ C := mem_compl.mpr fun hp => indep _ ha _ (inc hp) edge₁
    have cq : q x ∈ C := mem_compl.mpr fun hq => indep _ hb _ (inc hq) edge₂
    have dp : D (p x) := .inl edge₁
    have dq : D (q x) := .inr edge₂
    have aux : ¬ G.Adj a (q x) :=
      fun e => pq _ hx (common_eq short (links _ hx).1 (xp _ hx) edge₁ (xq _ hx) e)
    refine ⟨?_, if_pos edge₁, if_neg aux, ⟨edge₁,.inr dp⟩, ⟨edge₂,.inr dq⟩⟩
    symm
    apply eq_of_subset_of_card_le
    · have e₁ : K.Adj x (p x) := ⟨xp _ hx,.inr dp⟩
      have e₂ : K.Adj x (q x) := ⟨xq _ hx,.inr dq⟩
      simp [insert_subset_iff,e₁,e₂,cp,cq]
    · rw [card_pair (pq _ hx)]
      exact bound _ (subX hx)

/-- A two-edge path and a four-edge path between a fixed pair either
give a square, a triangle incident to an endpoint, or a hexagon. -/
lemma no_shortcut {a b x p q r : V}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (na : ¬G.Adj a b) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (ap : G.Adj a p) (xp : G.Adj x p) (xq : G.Adj x q) (bq : G.Adj b q)
    (pq : p ≠ q) (ar : G.Adj a r) (br : G.Adj b r)
    (flat : ∀ u v, G.Adj a u → G.Adj a v → ¬G.Adj u v)
    (six : ∀ w : G.Walk a a, w.IsCycle → w.length ≠ 6) : False := by
  have pb : p ≠ b := fun e => na (e ▸ ap)
  have qa : q ≠ a := fun e => na (e ▸ bq.symm)
  have xr : x ≠ r := fun e => flat _ _ (e.symm ▸ ar) ap xp
  have pr : p ≠ r := fun e => pq (common_eq short xb xp (e.symm ▸ br) xq bq)
  have qr : q ≠ r := fun e => pq (common_eq short xa xp ap xq (e.symm ▸ ar))
  let w : G.Walk a a := .cons ap (.cons xp.symm (.cons xq
    (.cons bq.symm (.cons br (.cons ar.symm .nil)))))
  apply six w _ rfl
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 6; decide⟩
  simp [w, Walk.isPath_def, xp.ne.symm, pq, pb, pr, ap.ne.symm, xq.ne, xb, xr, xa,
    bq.ne.symm, qr, qa, br.ne, ab.symm, ar.ne.symm]

/-- Two-step neighborhoods, with the starting point removed. -/
lemma overlap_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H : Finset V} {a b : V} {t : ℕ}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b)
    (indep : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v)
    (nbr : ∀ u ∈ H, ∀ v, G.Adj u v → G.degree v = 3)
    (R : V → Finset V) (spec : ∀ u x, x ∈ R u ↔ x ≠ u ∧ ∃ z, G.Adj u z ∧ G.Adj x z)
    (pos : 1 ≤ t)
    (flat : t < 3 → ∀ h ∈ H, ∀ u v, G.Adj h u → G.Adj h v → ¬G.Adj u v)
    (six : t < 2 → ∀ h ∈ H, ∀ w : G.Walk h h, w.IsCycle → w.length ≠ 6) :
    (R a ∩ R b).card ≤ t + (if t < 2 then 0 else
      (G.neighborFinset a ∩ G.neighborFinset b).card) := by
  classical
  let T := G.neighborFinset a ∩ G.neighborFinset b
  let L (x : V) := ∃ p q, G.Adj a p ∧ G.Adj x p ∧ G.Adj x q ∧ G.Adj b q ∧ p ≠ q
  let X := (R a ∩ R b).filter L
  let Y := (R a ∩ R b).filter (fun x => ¬ L x)
  have split : X.card + Y.card = (R a ∩ R b).card := card_filter_add_card_filter_not _
  have ends (x) (hx : x ∈ R a ∩ R b) : x ≠ a ∧ x ≠ b := by
    rw [mem_inter, spec, spec] at hx
    exact ⟨hx.1.1,hx.2.1⟩
  have boundX : X.card ≤ t := by
    apply path_bound short ha hb ab indep nbr _ pos flat six
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact ⟨(ends _ h).1, (ends _ h).2,e⟩
  have retrace (x) (hx : x ∈ Y) : ∃ z ∈ T, G.Adj z x := by
    obtain ⟨h,bad⟩ := mem_filter.mp hx
    rw [mem_inter, spec, spec] at h
    obtain ⟨⟨_,p,ap,xp⟩,⟨_,q,bq,xq⟩⟩ := h
    have eq : p = q := by
      by_contra ne
      exact bad ⟨p,q,ap,xp,xq,bq,ne⟩
    subst q
    exact ⟨p,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ap,(G.mem_neighborFinset ..).mpr bq⟩,
      xp.symm⟩
  have boundY : Y.card ≤ T.card := by
    let last (z : V) := G.neighborFinset z \ {a,b}
    have cover : Y ⊆ T.biUnion last := by
      intro x hx
      obtain ⟨z,hz,zx⟩ := retrace _ hx
      have h := ends _ (mem_filter.mp hx).1
      exact mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr zx,
        by simp [h.1,h.2]⟩⟩
    calc
      _ ≤ ∑ z ∈ T, (last z).card := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _z ∈ T, 1 := by
        apply sum_le_sum
        intro z hz
        simp only [T,mem_inter,mem_neighborFinset] at hz
        have sub : ({a,b} : Finset V) ⊆ G.neighborFinset z := by
          simp [insert_subset_iff,hz.1.symm,hz.2.symm]
        unfold last
        rw [card_sdiff_of_subset sub, card_pair ab,
          card_neighborFinset_eq_degree, nbr _ ha _ hz.1]
      _ = _ := by simp
  split_ifs with small
  · by_cases ey : Y.Nonempty
    · obtain ⟨y,hy⟩ := ey
      obtain ⟨r,hr,-⟩ := retrace _ hy
      simp only [T,mem_inter,mem_neighborFinset] at hr
      have empty : X = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨h,p,q,ap,xp,xq,bq,pq⟩ := mem_filter.mp hx
        exact no_shortcut short (indep a ha b hb) ab (ends _ h).1 (ends _ h).2
          ap xp xq bq pq hr.1 hr.2 (flat (by omega) a ha) (six small a ha)
      have one : T.card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        simp only [T,mem_inter,mem_neighborFinset] at hu hv
        exact common_eq short ab hu.1 hu.2 hv.1 hv.2
      rw [empty,card_empty] at split
      omega
    · rw [not_nonempty_iff_eq_empty.mp ey,card_empty] at split
      omega
  · rw [← split]
    exact Nat.add_le_add boundX boundY

/- Double count incidences, then unordered pairs of incidences. -/
lemma incidence [DecidableEq V] (H W : Finset V) (R : V → Finset V) :
    (∑ z ∈ W, (H.filter fun h => z ∈ R h).card) = ∑ h ∈ H, (R h ∩ W).card := by
  calc
    _ = ∑ z ∈ W, ∑ h ∈ H, if z ∈ R h then 1 else 0 := by simp_rw [card_filter]
    _ = ∑ h ∈ H, ∑ z ∈ W, if z ∈ R h then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro h _
      rw [← card_filter]
      congr 1
      ext z
      simp [and_comm]

lemma pair_incidence [Fintype V] [DecidableEq V] (H : Finset V) (R : V → Finset V) :
    (∑ z : V, ((H.filter fun h => z ∈ R h).card.choose 2)) =
      ∑ e ∈ H.powersetCard 2, (univ.filter fun z => e ⊆ H.filter fun h => z ∈ R h).card := by
  have row (z) : ((H.filter fun h => z ∈ R h).card.choose 2) =
      ∑ e ∈ H.powersetCard 2, if e ⊆ H.filter (fun h => z ∈ R h) then 1 else 0 := by
    rw [← card_filter, ← card_powersetCard]
    apply congrArg Finset.card
    ext e
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  simp_rw [row]
  rw [sum_comm]
  simp_rw [← card_filter]

lemma count_overlaps [Fintype V] [DecidableEq V] {H : Finset V} {t : ℕ} (R N : V → Finset V)
    (overlap : ∀ a ∈ H, ∀ b ∈ H, a ≠ b →
      (R a ∩ R b).card ≤ t + (if t < 2 then 0 else (N a ∩ N b).card)) :
    (∑ z : V, (H.filter fun h => z ∈ R h).card.choose 2) ≤
      t * H.card.choose 2 +
        (if t < 2 then 0 else (∑ z : V, (H.filter fun h => z ∈ N h).card.choose 2)) := by
  let I (F : V → Finset V) (e : Finset V) :=
    (univ.filter fun z => e ⊆ H.filter fun h => z ∈ F h).card
  rw [pair_incidence, pair_incidence]
  have upper : ∑ e ∈ H.powersetCard 2, I R e ≤
      ∑ e ∈ H.powersetCard 2, (t + if t < 2 then 0 else I N e) := by
    apply sum_le_sum
    intro e he
    obtain ⟨sub,size⟩ := mem_powersetCard.mp he
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp size
    have ha := sub (show a ∈ ({a,b} : Finset V) by simp)
    have hb := sub (show b ∈ ({a,b} : Finset V) by simp)
    have pair (F : V → Finset V) : I F {a,b} = (F a ∩ F b).card := by
      apply congrArg Finset.card
      ext z
      simp [insert_subset_iff,ha,hb]
    rw [pair,pair]
    exact overlap a ha b hb ab
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_powersetCard, Nat.mul_comm _ t] at upper
  by_cases low : t < 2
  · simpa only [low,if_true,sum_const_zero,I] using upper
  · simpa only [low,if_false,I] using upper

/-- Count two-step walks into the chosen set. There are no repeated
second endpoints, by square-freeness. -/
lemma row_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (R : V → Finset V) (spec : ∀ u x, x ∈ R u ↔ x ≠ u ∧ ∃ z, G.Adj u z ∧ G.Adj x z)
    (u : V) (W : Finset V) (inside : u ∈ W) :
    (R u ∩ W).card = ∑ z ∈ G.neighborFinset u, ((G.neighborFinset z ∩ W).card - 1) := by
  let T (z : V) := (G.neighborFinset z ∩ W).erase u
  have eq : R u ∩ W = (G.neighborFinset u).biUnion T := by
    ext x
    simp only [spec,mem_inter,mem_biUnion,T,mem_erase,mem_neighborFinset]
    exact ⟨fun ⟨⟨ne,z,uz,xz⟩,inW⟩ => ⟨z,uz,ne,xz.symm,inW⟩,
      fun ⟨z,uz,ne,zx,inW⟩ => ⟨⟨ne,z,uz,zx.symm⟩,inW⟩⟩
  have dis : (↑(G.neighborFinset u) : Set V).PairwiseDisjoint T := by
    intro z hz y hy ne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨xu,zx,-⟩ := (show x ≠ u ∧ G.Adj z x ∧ x ∈ W by
      simpa only [T,mem_erase,mem_inter,mem_neighborFinset] using hx)
    have yx := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_erase.mp hx').2).1
    exact ne (common_eq short xu zx.symm ((G.mem_neighborFinset ..).mp hz)
      yx.symm ((G.mem_neighborFinset ..).mp hy))
  rw [eq,card_biUnion dis]
  apply sum_congr rfl
  intro z hz
  have h : u ∈ G.neighborFinset z ∩ W :=
    mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hz).symm,inside⟩
  exact card_erase_of_mem h

/-- Sum a weight at the opposite ends of all incidences leaving H. -/
lemma weighted_degree_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (w : V → ℕ) :
    (∑ h ∈ H, ∑ z ∈ G.neighborFinset h, w z) =
      ∑ z, (G.neighborFinset z ∩ H).card * w z := by
  calc
    _ = ∑ h ∈ H, ∑ z, if G.Adj h z then w z else 0 := by
      apply sum_congr rfl
      intro h _
      rw [← sum_filter,show univ.filter (G.Adj h) = G.neighborFinset h by ext z; simp]
    _ = ∑ z, ∑ h ∈ H, if G.Adj h z then w z else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      have eq : (H.filter fun h => G.Adj h z) = G.neighborFinset z ∩ H := by
        ext h
        simp only [mem_filter,mem_inter,mem_neighborFinset]
        exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
      rw [← sum_filter,eq,sum_const,smul_eq_mul]

lemma twice_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel] at ih
      nlinarith

lemma row_moments [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H : Finset V}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (nbr : ∀ u ∈ H, ∀ v, G.Adj u v → G.degree v = 3)
    (R : V → Finset V) (spec : ∀ u x, x ∈ R u ↔ x ≠ u ∧ ∃ z, G.Adj u z ∧ G.Adj x z) :
    let r (z : V) := (H.filter fun h => z ∈ R h).card
    let d (z : V) := (G.neighborFinset z ∩ H).card
    (∑ z, r z) = 2 * ∑ h ∈ H, G.degree h ∧
    (∑ z ∈ H, r z) = 2 * ∑ z, (d z).choose 2 := by
  intro r d
  constructor
  · unfold r
    rw [incidence, mul_sum]
    apply sum_congr rfl
    intro h hh
    rw [row_count G short R spec h univ (mem_univ _)]
    calc
      _ = ∑ _z ∈ G.neighborFinset h, 2 := by
        apply sum_congr rfl
        intro z hz
        rw [inter_univ, card_neighborFinset_eq_degree, nbr h hh _ ((G.mem_neighborFinset ..).mp hz)]
      _ = _ := by rw [sum_const, smul_eq_mul,card_neighborFinset_eq_degree,mul_comm]
  · unfold r
    rw [incidence]
    calc
      _ = ∑ h ∈ H, ∑ z ∈ G.neighborFinset h, (d z - 1) :=
        sum_congr rfl fun h hh => row_count G short R spec h H hh
      _ = ∑ z, d z * (d z - 1) := weighted_degree_sum G H (fun z => d z - 1)
      _ = _ := by rw [mul_sum]; simp_rw [twice_choose]

lemma first_moment [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H : Finset V}
    (indep : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v)
    (range : ∀ x ∉ H, 1 ≤ (G.neighborFinset x ∩ H).card ∧
      (G.neighborFinset x ∩ H).card ≤ 2) :
    (∑ h ∈ H, G.degree h) = (Hᶜ).card + ∑ z, (G.neighborFinset z ∩ H).card.choose 2 := by
  have sum := weighted_degree_sum G H (fun _ => 1)
  simp only [sum_const, smul_eq_mul,mul_one,card_neighborFinset_eq_degree] at sum
  rw [sum, show (Hᶜ).card = ∑ x : V, if x ∉ H then 1 else 0 by
    rw [← card_filter]; congr 1; ext x; simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ H
  · have empty : G.neighborFinset z ∩ H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨e,h⟩ := mem_inter.mp hu
      exact indep z hz u h ((G.mem_neighborFinset ..).mp e)
    rw [empty,card_empty,if_neg (not_not.mpr hz)]
    rfl
  · rw [if_pos hz]
    obtain ⟨lo,hi⟩ := range z hz
    rcases show (G.neighborFinset z ∩ H).card = 1 ∨
        (G.neighborFinset z ∩ H).card = 2 by omega with e | e <;> rw [e] <;> decide

/-- The second factorial moment of the two-step degrees pays both for
all cubic vertices and for the excess of the high two-step degrees over one. -/
lemma moment_lower [Fintype V] [DecidableEq V] (H : Finset V) (r : V → ℕ) {D E : ℕ}
    (vertices : D = (Hᶜ).card + E)
    (total : ∑ z, r z = 2 * D) (atH : ∑ z ∈ H, r z = 2 * E) :
    (Hᶜ).card + (2 * E - H.card) ≤ ∑ z, (r z).choose 2 := by
  have atom (m : ℕ) : m ≤ m.choose 2 + 1 := by
    cases m with
    | zero => simp
    | succ k => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega
  have bound (S : Finset V) : ∑ z ∈ S, r z ≤ ∑ z ∈ S, (r z).choose 2 + S.card := by
    have h := sum_le_sum (s := S) (fun z _ => atom (r z))
    rwa [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  rw [← H.sum_add_sum_compl] at total ⊢
  have := bound H
  have := bound Hᶜ
  omega

/-- A quadratic bound on the size and degree sum of an independent
dominating set with cubic neighbors in a square- and octagon-free graph.
The three choices of t record whether triangles and hexagons incident to
the set have been excluded. -/
lemma packing_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {H : Finset V} {t : ℕ}
    (short : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 8)
    (indep : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v)
    (nbr : ∀ u ∈ H, ∀ v, G.Adj u v → G.degree v = 3)
    (range : ∀ x ∉ H, 1 ≤ (G.neighborFinset x ∩ H).card ∧
      (G.neighborFinset x ∩ H).card ≤ 2)
    (pos : 1 ≤ t)
    (flat : t < 3 → ∀ h ∈ H, ∀ u v, G.Adj h u → G.Adj h v → ¬G.Adj u v)
    (six : t < 2 → ∀ h ∈ H, ∀ w : G.Walk h h, w.IsCycle → w.length ≠ 6) :
    let D := ∑ h ∈ H, G.degree h
    let E := D - (Hᶜ).card
    (Hᶜ).card + (2 * E - H.card) ≤
      t * H.card.choose 2 + (if t < 2 then 0 else E) := by
  classical
  intro D E
  let R (u : V) := univ.filter fun x => x ≠ u ∧ ∃ z, G.Adj u z ∧ G.Adj x z
  have spec (u x) : x ∈ R u ↔ x ≠ u ∧ ∃ z, G.Adj u z ∧ G.Adj x z := by simp [R]
  have moment : D = (Hᶜ).card + ∑ z, (G.neighborFinset z ∩ H).card.choose 2 :=
    first_moment indep range
  have count : E = ∑ z, (G.neighborFinset z ∩ H).card.choose 2 := by
    unfold E
    omega
  obtain ⟨total,atH⟩ := row_moments short nbr R spec
  have lower := moment_lower H (fun z => (H.filter fun h => z ∈ R h).card) (D := D) (E := E)
    (by omega) total (by rw [count]; exact atH)
  apply lower.trans
  have upper := count_overlaps (H := H) (t := t) R (fun u => G.neighborFinset u)
    (fun _ ha _ hb ab => overlap_bound short ha hb ab indep nbr R spec pos flat six)
  have col (z : V) : (H.filter fun h => z ∈ G.neighborFinset h) = G.neighborFinset z ∩ H := by
    ext h
    simp only [mem_filter,mem_inter,mem_neighborFinset]
    exact ⟨fun e => ⟨e.2.symm,e.1⟩,fun e => ⟨e.2,e.1.symm⟩⟩
  simp_rw [col] at upper
  rw [count]
  exact upper

lemma size_estimates {h c D t : ℕ} (hpos : 0 < h) (lo : c ≤ D) (deg : 4 * h ≤ D)
    (pack : c + (2 * (D-c) - h) ≤ t * h.choose 2 +
      (if t < 2 then 0 else (D-c))) :
    (t = 3 → 3 ≤ h ∧ 2 * (c+h) ≤ 3 * h * h ∧ 2 * D ≤ 3 * h * h - h) ∧
    (t = 2 → 4 ≤ h ∧ 2 * (c+h) ≤ 2 * h * h + h ∧ D ≤ h * h) ∧
    (t = 1 → 8 ≤ h ∧ 2 * (c+h) ≤ h * (h+1) ∧ 2 * D ≤ h * h) := by
  have hp : 2 * h.choose 2 + h = h*h := by
    rw [twice_choose,← Nat.mul_succ]
    rw [show (h - 1).succ = h by omega]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [if_neg (by decide : ¬3 < 2)] at pack
    have e : 3 * h * h = 3 * (h * h) := Nat.mul_assoc ..
    have d : 2 * D + h ≤ 3 * h * h := by omega
    have h3 : 3 ≤ h := by nlinarith
    omega
  · rintro rfl
    rw [if_neg (by decide : ¬2 < 2)] at pack
    have e : 2 * h * h = 2 * (h * h) := Nat.mul_assoc ..
    have d : D ≤ h * h := by omega
    have h4 : 4 ≤ h := by nlinarith
    omega
  · rintro rfl
    rw [if_pos (by decide : 1 < 2)] at pack
    have e : h * (h+1) = h*h + h := by ring
    have d : 2 * D ≤ h * h := by omega
    have h8 : 8 ≤ h := by nlinarith
    omega

end GyarfasPaths

namespace PairCompression

open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/- Select a set of incident edges at each possible branch. Each used
branch must have at least three choices. Every chosen middle must have
exactly two owners and may not itself be a branch. -/
lemma no_assignment
    (unique : ∀ {x y u v}, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)
    (forbid : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V), Set.InjOn g J.edgeSet →
      (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False)
    (A : V → Finset V)
    (edges : ∀ u, ∀ x ∈ A u, G.Adj u x)
    (active : ∀ u, (A u).Nonempty → 3 ≤ (A u).card)
    (apart : ∀ u, ∀ x ∈ A u, ¬ (A x).Nonempty)
    (paired : ∀ x, (univ.filter (fun u => x ∈ A u)).card ≤ 2 ∧
      (univ.filter (fun u => x ∈ A u)).card ≠ 1) :
    ∀ u, ¬ (A u).Nonempty := by
  classical
  intro start hstart
  let S := univ.filter fun u => (A u).Nonempty
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let : Nonempty S := ⟨⟨start,mem_filter.mpr ⟨mem_univ _,hstart⟩⟩⟩
  have member (u : S) : (A (f u)).Nonempty := (mem_filter.mp u.property).2
  have smaller : Fintype.card S < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective f f.injective
    intro surj
    obtain ⟨x,hx⟩ := hstart
    obtain ⟨v,rfl⟩ := surj x
    exact apart start _ hx (member v)
  let J : SimpleGraph S := {
    Adj := fun u v => u ≠ v ∧ ∃ x, x ∈ A (f u) ∧ x ∈ A (f v)
    symm := ⟨by
      rintro u v ⟨ne,x,hx,hy⟩
      exact ⟨ne.symm,x,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let T (x : V) := univ.filter fun u => x ∈ A u
  let P (e : Sym2 S) (x : V) := ∀ u ∈ e, x ∈ A (f u)
  have existsMiddle (e : Sym2 S) (he : e ∈ J.edgeSet) : ∃ x, P e x := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨-,x,hx,hy⟩ := J.mem_edgeSet.mp he
      exact ⟨x,Sym2.ball.mpr ⟨hx,hy⟩⟩
  let g (e : Sym2 S) := if h : e ∈ J.edgeSet then (existsMiddle e h).choose else start
  have mid (e : Sym2 S) (he : e ∈ J.edgeSet) : P e (g e) := by
    unfold g
    rw [dif_pos he]
    exact (existsMiddle e he).choose_spec
  have carriers (u v : S) (adj : J.Adj u v) : T (g s(u,v)) = {f u, f v} := by
    have both := Sym2.ball.mp (mid s(u,v) (J.mem_edgeSet.mpr adj))
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,T,both.1,both.2]
    · rw [card_pair (f.injective.ne adj.1)]
      exact (paired _).1
  have inj : Set.InjOn g J.edgeSet := by
    intro e he e' he' eq
    induction e using Sym2.inductionOn with
    | _ u v =>
      symm
      apply (Sym2.mem_and_mem_iff (J.mem_edgeSet.mp he).1).mp
      have cover : ∀ z ∈ e', z = u ∨ z = v := by
        intro z hz
        have h : f z ∈ T (g s(u,v)) := by
          rw [eq]
          exact mem_filter.mpr ⟨mem_univ _, mid _ he' _ hz⟩
        rw [carriers _ _ (J.mem_edgeSet.mp he),mem_insert,mem_singleton] at h
        exact h.imp (fun e => f.injective e) (fun e => f.injective e)
      induction e' using Sym2.inductionOn with
      | _ w z =>
        have diff := (J.mem_edgeSet.mp he').1
        have cw := cover w (Sym2.mem_mk_left ..)
        have cz := cover z (Sym2.mem_mk_right ..)
        simp only [Sym2.mem_iff]
        grind
  have dis : ∀ u e, e ∈ J.edgeSet → f u ≠ g e := by
    intro u e he eq
    have h := mid e he _ (Sym2.out_fst_mem e)
    exact apart _ _ h (eq ▸ member u)
  have deg (u : S) : 3 ≤ J.degree u := by
    have sub : A (f u) ⊆ (J.neighborFinset u).image (fun v => g s(u,v)) := by
      intro x hx
      have pos : 0 < (T x).card := card_pos.mpr
        ⟨f u,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      have neq : (T x).card ≠ 1 := (paired x).2
      obtain ⟨w,hw,diff⟩ := exists_mem_ne (show 1 < (T x).card by omega) (f u)
      have xw : x ∈ A w := (mem_filter.mp hw).2
      let v : S := ⟨w,mem_filter.mpr ⟨mem_univ _,⟨x,xw⟩⟩⟩
      have ne : u ≠ v := fun e => diff (congrArg f e.symm)
      have adj : J.Adj u v := ⟨ne,x,hx,xw⟩
      have both := Sym2.ball.mp (mid s(u,v) (J.mem_edgeSet.mpr adj))
      exact mem_image.mpr ⟨v,(J.mem_neighborFinset ..).mpr adj,
        unique (f.injective.ne ne) (edges _ _ both.1) (edges _ _ both.2)
          (edges _ _ hx) (edges _ _ xw)⟩
    rw [← card_neighborFinset_eq_degree]
    exact ((active _ (member u)).trans (card_le_card sub)).trans card_image_le
  apply forbid S J smaller deg f g inj dis
  intro u v adj
  have both := Sym2.ball.mp (mid s(u,v) (J.mem_edgeSet.mpr adj))
  exact ⟨edges _ _ both.1,(edges _ _ both.2).symm⟩

end PairCompression

namespace RainbowJumps

open SimpleGraph Finset
variable {C A V : Type} [DecidableEq C] {G : SimpleGraph V}
  (K : SimpleGraph C) (T : Finset (Sym2 C)) (f : C ↪ V) (g : Sym2 C → V)

/- Expand just the marked edges of a walk. The vertices inserted are
exactly the images of the marked edges in its edge list. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/mse-1688329.R1.H2.R2.lean#L201-L218 (via LTS Wiki)
lemma expand
    (direct : ∀ u v, K.Adj u v → G.Adj (f u) (f v))
    (jump : ∀ u v, s(u,v) ∈ T → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v))
    {u v : C} (p : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk u v) :
    ∃ q : G.Walk (f u) (f v),
      q.length = p.length + (p.edges.filter fun e => e ∈ T).length ∧
      q.support.Perm (p.support.map f ++ (p.edges.filter fun e => e ∈ T).map g) ∧
      q.support.tail.Perm (p.support.tail.map f ++ (p.edges.filter fun e => e ∈ T).map g) := by
  induction p with
  | nil => exact ⟨.nil,rfl,by simp,by simp⟩
  | @cons u w v e p ih =>
    obtain ⟨q,len,full,-⟩ := ih
    by_cases mark : s(u,w) ∈ T
    · obtain ⟨left,right⟩ := jump u w mark
      let q' : G.Walk (f u) (f v) := .cons left (.cons right q)
      have perm := (List.Perm.cons (g s(u,w)) full).trans List.perm_middle.symm
      refine ⟨q',?_,?_,?_⟩
      · simp only [q', Walk.length_cons, Walk.edges_cons, len, List.filter_cons, mark,
          decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [q', Walk.support_cons, Walk.edges_cons, List.filter_cons, mark,
          decide_true, ↓reduceIte, List.map_cons,List.cons_append]
        exact List.Perm.cons _ perm
      · simp only [q', Walk.support_cons, Walk.edges_cons, List.filter_cons, mark,
          decide_true, ↓reduceIte, List.tail_cons,List.map_cons]
        exact perm
    · have edge : K.Adj u w := (sup_adj .. |>.mp e).resolve_right
        (fun h => mark h.1)
      let q' : G.Walk (f u) (f v) := .cons (direct _ _ edge) q
      refine ⟨q',?_,?_,?_⟩
      · simp only [q', Walk.length_cons, Walk.edges_cons, len, List.filter_cons, mark,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [q', Walk.support_cons, Walk.edges_cons, List.filter_cons, mark,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,List.cons_append]
        exact List.Perm.cons _ full
      · simp only [q', Walk.support_cons, Walk.edges_cons, List.filter_cons, mark,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        exact full

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/mse-1688329.R1.H2.R2.lean#L220-L243 (via LTS Wiki)
lemma lift
    (direct : ∀ u v, K.Adj u v → G.Adj (f u) (f v))
    (jump : ∀ u v, s(u,v) ∈ T → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v))
    (inj : Set.InjOn g T) (apart : ∀ x e, e ∈ T → f x ≠ g e)
    {u : C} (p : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk u u)
    (cyc : p.IsCycle) :
    ∃ q : G.Walk (f u) (f u), q.IsCycle ∧
      q.length = p.length + (p.edges.filter fun e => e ∈ T).length := by
  obtain ⟨q,len,-,perm⟩ := expand K T f g direct jump p
  have hf : (p.support.tail.map f).Nodup := cyc.support_nodup.map f.injective
  let L := p.edges.filter fun e => e ∈ T
  have inside (e) (he : e ∈ L) : e ∈ T := of_decide_eq_true (List.mem_filter.mp he).2
  have hg : (L.map g).Nodup := (cyc.edges_nodup.filter _).map_on
    (fun e he d hd eq => inj (inside e he) (inside d hd) eq)
  have hd : List.Disjoint (p.support.tail.map f) (L.map g) := by
    intro x hx hy
    obtain ⟨u,-,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hy
    exact apart u e (inside e he) eq.symm
  have nodup := perm.nodup_iff.mpr (List.nodup_append'.mpr ⟨hf,hg,hd⟩)
  have hp := (Walk.isCycle_iff_isPath_tail_and_le_length.mp cyc).2
  have hq : 3 ≤ q.length := by omega
  refine ⟨q,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,hq⟩,len⟩
  apply Walk.IsPath.mk'
  rw [Walk.support_tail_of_not_nil _ (show ¬ q.Nil by
    intro hn
    have := Walk.length_eq_zero_iff.mpr hn
    omega)]
  exact nodup

end RainbowJumps

namespace PairCompression
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rewrite a count over the whole vertex set as counts over two
disjoint types of vertices. -/
lemma split_count {C H : Finset V} (part : ∀ v, v ∈ C ↔ v ∉ H)
    (P : V → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun x : C => P x.val).card + (univ.filter fun a : H => P a.val).card := by
  have one (S : Finset V) : (univ.filter fun x : S => P x.val).card = (S.filter P).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro x hx
      obtain ⟨xs,xp⟩ := mem_filter.mp hx
      exact ⟨⟨x,xs⟩,mem_filter.mpr ⟨mem_univ _,xp⟩,rfl⟩
  have sep : Disjoint C H := Finset.disjoint_left.mpr fun x hx => (part x).mp hx
  have all : C ∪ H = univ := by ext; simp [part,em']
  rw [one,one,← card_union_of_disjoint (sep.mono (filter_subset P C) (filter_subset P H)),
    ← filter_union,all]

/-- For each label record the positions used by that label as a branch.
A used cubic position must use all its incident edges. A label with two
such positions already serves as a middle, and so cannot be a branch. -/
lemma assignment_rule {C H : Finset V} (part : ∀ v, v ∈ C ↔ v ∉ H)
    (cubic : ∀ v ∈ C, G.degree v = 3)
    (ban : ∀ A : V → Finset V, (∀ u, ∀ x ∈ A u, G.Adj u x) →
      (∀ u, (A u).Nonempty → 3 ≤ (A u).card) →
      (∀ u, ∀ x ∈ A u, ¬ (A x).Nonempty) →
      (∀ x, (univ.filter (fun u => x ∈ A u)).card ≤ 2 ∧
        (univ.filter (fun u => x ∈ A u)).card ≠ 1) → ∀ u, ¬ (A u).Nonempty)
    (K : SimpleGraph C) [DecidableRel K.Adj] (B : H → Finset C)
    (adj : ∀ x y : C, K.Adj x y ↔ G.Adj x.val y.val)
    (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (X : Finset C) (Y : H → Finset C)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ K.Adj x y)
    (size : ∀ a, Y a ⊆ B a ∧ (Y a = ∅ ∨ 3 ≤ (Y a).card))
    (hits : ∀ a, (B a ∩ X).card = 0 ∨ (B a ∩ X).card = 2 ∧ Y a = ∅)
    (balance : ∀ x, (K.neighborFinset x ∩ X).card +
      (univ.filter fun a => x ∈ Y a).card ∈ ({0,2} : Finset ℕ)) :
    X = ∅ ∧ ∀ a, Y a = ∅ := by
  classical
  let f : C ↪ V := Function.Embedding.subtype (· ∈ C)
  let A (u : V) := if h : u ∈ H then (Y ⟨u,h⟩).map f
    else if (⟨u,(part u).mpr h⟩ : C) ∈ X then G.neighborFinset u else ∅
  have high (a : H) : A a.val = (Y a).map f := by simp [A,a.property]
  have low (x : C) : A x.val = if x ∈ X then G.neighborFinset x.val else ∅ := by
    simp [A,(part _).mp x.property]
  have parts (u : V) : (∃ x : C, u = x.val) ∨ (∃ a : H, u = a.val) := by
    by_cases h : u ∈ H
    · exact .inr ⟨⟨u,h⟩,rfl⟩
    exact .inl ⟨⟨u,(part u).mpr h⟩,rfl⟩
  have touched (a : H) (x : C) (hx : x ∈ X) (ha : x ∈ B a) : Y a = ∅ := by
    have pos := card_pos.mpr (show (B a ∩ X).Nonempty from ⟨x,mem_inter.mpr ⟨ha,hx⟩⟩)
    exact ((hits a).resolve_left pos.ne').2
  have edges (u) (v) (e : v ∈ A u) : G.Adj u v := by
    rcases parts u with ⟨x,rfl⟩ | ⟨a,rfl⟩
    · rw [low] at e
      split_ifs at e with h
      · exact (G.mem_neighborFinset ..).mp e
      simp at e
    · rw [high] at e
      obtain ⟨x,hx,rfl⟩ := mem_map.mp e
      exact (label a x).mp ((size a).1 hx)
  have active (u) (hu : (A u).Nonempty) : 3 ≤ (A u).card := by
    rcases parts u with ⟨x,rfl⟩ | ⟨a,rfl⟩
    · rw [low] at hu ⊢
      split_ifs at hu ⊢ with h
      · rw [card_neighborFinset_eq_degree,cubic _ x.property]
      simp at hu
    · rw [high] at hu ⊢
      rw [card_map]
      exact (size a).2.resolve_left (fun e => by simp [e] at hu)
  have separate (u) (v) (e : v ∈ A u) : ¬ (A v).Nonempty := by
    rcases parts u with ⟨x,rfl⟩ | ⟨a,rfl⟩
    · rw [low] at e
      split_ifs at e with hx
      · have edge := (G.mem_neighborFinset ..).mp e
        rcases parts v with ⟨y,rfl⟩ | ⟨b,rfl⟩
        · have no : y ∉ X := fun hy => ind _ hx _ hy ((adj _ _).mpr edge)
          simp [low,no]
        · have empty := touched b x hx ((label b x).mpr edge.symm)
          simp [high,empty]
      simp at e
    · rw [high] at e
      obtain ⟨x,hx,rfl⟩ := mem_map.mp e
      have no : x ∉ X := by
        intro inX
        have empty := touched a x inX ((size a).1 hx)
        simp [empty] at hx
      change ¬ (A x.val).Nonempty
      simp [low,no]
  have pair (v) : (univ.filter (fun u => v ∈ A u)).card ≤ 2 ∧
      (univ.filter (fun u => v ∈ A u)).card ≠ 1 := by
    rw [split_count part (fun u => v ∈ A u)]
    have fromC : (univ.filter fun x : C => v ∈ A x.val) =
        X.filter fun x => G.Adj v x.val := by
      ext x
      rw [mem_filter,low,mem_filter]
      by_cases hx : x ∈ X <;> simp [hx,G.adj_comm]
    rw [fromC]
    rcases parts v with ⟨y,rfl⟩ | ⟨b,rfl⟩
    · have cy : (X.filter fun x => G.Adj y.val x.val) = K.neighborFinset y ∩ X := by
        ext x
        simp [adj,and_comm]
      have hy : (univ.filter fun a : H => y.val ∈ A a.val) =
          univ.filter fun a => y ∈ Y a := by
        ext a
        simp only [mem_filter, high]
        change (_ ∧ f y ∈ (Y a).map f) ↔ _
        simp
      rw [cy,hy]
      have test := balance y
      simp only [mem_insert,mem_singleton] at test
      omega
    · have cb : (X.filter fun x => G.Adj b.val x.val) = B b ∩ X := by
        ext x
        simp [label,and_comm]
      have hb : (univ.filter fun a : H => b.val ∈ A a.val) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨-,e⟩ := mem_filter.mp ha
        rw [high] at e
        obtain ⟨x,-,eq⟩ := mem_map.mp e
        exact (part _).mp x.property (show x.val ∈ H by
          change f x ∈ H
          rw [eq]
          exact b.property)
      rw [cb,hb,card_empty]
      have test := hits b
      omega
  have impossible := ban A edges active separate pair
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    apply impossible x.val
    rw [low,if_pos hx]
    exact card_pos.mp (by rw [card_neighborFinset_eq_degree,cubic _ x.property]; decide)
  · intro a
    have h := impossible a.val
    simpa [high] using h

end PairCompression

namespace PairCompression
open SimpleGraph Finset
variable {C A : Type} [Fintype C] [Fintype A]

/-- With one label per position the choices Y at the labels are forced.
A point with exactly one selected neighbor on its cycle needs a jump
to its label. The other points cannot request a jump. -/
lemma forced [DecidableEq C] (K : SimpleGraph C) [DecidableRel K.Adj] (B : A → Finset C)
    (two : ∀ x, K.degree x = 2)
    (once : ∀ x, (univ.filter fun a => x ∈ B a).card = 1)
    (rule : ∀ X : Finset C, ∀ Y : A → Finset C,
      (∀ x ∈ X, ∀ y ∈ X, ¬ K.Adj x y) →
      (∀ a, Y a ⊆ B a ∧ (Y a = ∅ ∨ 3 ≤ (Y a).card)) →
      (∀ a, (B a ∩ X).card = 0 ∨ (B a ∩ X).card = 2 ∧ Y a = ∅) →
      (∀ x, (K.neighborFinset x ∩ X).card + (univ.filter fun a => x ∈ Y a).card ∈
        ({0,2} : Finset ℕ)) → X = ∅ ∧ ∀ a, Y a = ∅)
    (X : Finset C) (ne : X.Nonempty) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬K.Adj x y) :
    ∃ a, let b := (B a ∩ X).card
         let r := ((B a).filter fun v => (K.neighborFinset v ∩ X).card = 1).card
         ¬ ((b = 2 ∧ r = 0) ∨ (b = 0 ∧ (r = 0 ∨ 3 ≤ r))) := by
  let Y (a : A) := (B a).filter fun v => (K.neighborFinset v ∩ X).card = 1
  by_contra bad
  have ok (a) : (B a ∩ X).card = 2 ∧ (Y a).card = 0 ∨
      (B a ∩ X).card = 0 ∧ ((Y a).card = 0 ∨ 3 ≤ (Y a).card) := by
    by_contra h
    exact bad ⟨a,h⟩
  apply ne.ne_empty
  refine (rule X Y ind ?_ ?_ ?_).1
  · intro a
    refine ⟨filter_subset _ _,?_⟩
    rw [← card_eq_zero]
    rcases ok a with h | h
    · exact .inl h.2
    exact h.2
  · intro a
    rcases ok a with ⟨b,r⟩ | ⟨b,-⟩
    · exact .inr ⟨b,card_eq_zero.mp r⟩
    exact .inl b
  · intro x
    have le := card_le_card (inter_subset_left (s₁ := K.neighborFinset x) (s₂ := X))
    rw [card_neighborFinset_eq_degree,two] at le
    by_cases h : (K.neighborFinset x ∩ X).card = 1
    · have e : (univ.filter fun a => x ∈ Y a) = univ.filter fun a => x ∈ B a := by
        ext a
        simp [Y,h]
      rw [e,once,h]
      decide
    · have e : (univ.filter fun a => x ∈ Y a) = ∅ := by
        ext a
        simp [Y,h]
      rw [e,card_empty,add_zero,mem_insert,mem_singleton]
      omega

lemma even_endpoints (K : SimpleGraph C) [DecidableRel K.Adj]
    (shape : ∀ x, 1 ≤ K.degree x ∧ K.degree x ≤ 2) :
    Even (univ.filter fun x => K.degree x = 1).card := by
  have eq : (univ.filter fun x => K.degree x = 1) = univ.filter fun x => Odd (K.degree x) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    obtain ⟨lo,hi⟩ := shape x
    rcases show K.degree x = 1 ∨ K.degree x = 2 by omega with h | h <;> rw [h] <;> decide
  rw [eq]
  exact K.even_card_odd_degree_vertices

end PairCompression

namespace RainbowJumps

open SimpleGraph Finset
variable {C A V : Type} {G : SimpleGraph V}
  (K : SimpleGraph C) (B : A → Finset C)
  (f : C ↪ V) (j : A ↪ V) (g : Sym2 C → A)

/-- Record high vertices of a trail by the pairs of cubic vertices on
either side. Repeated edges in a trail are ruled out, so each pair
consists of distinct positions. -/
lemma compress
    (part : ∀ v, (∃ x, v = f x) ∨ (∃ a, v = j a))
    (apart : ∀ x a, f x ≠ j a)
    (ind : ∀ a b, ¬ G.Adj (j a) (j b))
    (direct : ∀ u v, G.Adj (f u) (f v) → K.Adj u v)
    (label : ∀ a x, G.Adj (j a) (f x) → x ∈ B a)
    (owner : ∀ a u v, u ≠ v → u ∈ B a → v ∈ B a → g s(u,v) = a)
    (n : ℕ) :
    ∀ (u v : V) (p : G.Walk u v) (x y : C), u = f x → v = f y → p.length = n → p.IsTrail →
    ∃ (q : (⊤ : SimpleGraph C).Walk x y) (M : List (Sym2 C)),
      p.length = q.length + M.length ∧ M.length ≤ q.length ∧
      p.support.Perm (q.support.map f ++ M.map (j ∘ g)) ∧
      p.support.tail.Perm (q.support.tail.map f ++ M.map (j ∘ g)) ∧
      (∀ e ∈ M, e ∈ q.edges ∧ ∀ z ∈ e, z ∈ B (g e)) ∧
      (∀ e ∈ q.edges, e ∈ M ∨ e ∈ K.edgeSet) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v p x y start finish len trail
    cases p with
    | nil =>
      have eq := f.injective (start.symm.trans finish)
      subst y
      exact ⟨.nil,[],rfl,le_rfl,by simp [start],by simp,by simp,by simp⟩
    | @cons u w v edge p =>
      subst u
      rcases part w with ⟨z,rfl⟩ | ⟨a,rfl⟩
      · have step := direct x z edge
        obtain ⟨q,M,l,b,h,-,used,all⟩ := ih p.length (by rw [Walk.length_cons] at len; omega)
          _ _ p z y rfl finish rfl trail.of_cons
        let q' := q.cons ((top_adj ..).mpr step.ne)
        refine ⟨q', M, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [q',Walk.length_cons]; omega
        · exact b.trans (Nat.le_succ _)
        · simpa only [q',Walk.support_cons,List.map_cons,List.cons_append] using
            List.Perm.cons (f x) h
        · exact h
        · intro e he
          exact ⟨List.mem_cons_of_mem _ (used e he).1,(used e he).2⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | h'
          · exact .inr (K.mem_edgeSet.mpr step)
          exact all _ h'
      · cases p with
        | nil => exact (apart y a finish.symm).elim
        | @cons _ t v next p =>
          rcases part t with ⟨z,rfl⟩ | ⟨b,rfl⟩
          · have diff : x ≠ z := by
              intro e
              subst z
              apply (Walk.isTrail_cons .. |>.mp trail).2
              rw [Walk.edges_cons,Sym2.eq_swap]
              exact List.mem_cons_self
            have xa := label a x edge.symm
            have za := label a z next
            have who := owner a x z diff xa za
            obtain ⟨q,M,l,b,h,-,used,all⟩ := ih p.length (by
                simp only [Walk.length_cons] at len
                omega) _ _ p z y rfl finish rfl trail.of_cons.of_cons
            let q' := q.cons ((top_adj ..).mpr diff)
            have perm := (List.Perm.cons (j a) h).trans List.perm_middle.symm
            refine ⟨q',s(x,z) :: M,?_,?_,?_,?_,?_,?_⟩
            · simp only [q',Walk.length_cons,List.length_cons]; omega
            · exact Nat.succ_le_succ b
            · simp only [q',Walk.support_cons,List.map_cons,List.cons_append,Function.comp_apply,who]
              exact List.Perm.cons (f x) perm
            · simp only [q',Walk.support_cons,List.tail_cons,List.map_cons,Function.comp_apply,who]
              exact perm
            · intro e he
              rcases List.mem_cons.mp he with rfl | h'
              · refine ⟨List.mem_cons_self,?_⟩
                rw [who]
                exact Sym2.ball.mpr ⟨xa,za⟩
              exact ⟨List.mem_cons_of_mem _ (used e h').1,(used e h').2⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | h'
              · exact .inl List.mem_cons_self
              exact (all e h').imp (fun h => List.mem_cons_of_mem _ h) id
          · exact (ind a b next).elim

/-- A cycle of length at least five retains at least three cubic
vertices. Its projection is thus a cycle in a simple graph. -/
lemma project [DecidableEq C]
    (part : ∀ v, (∃ x, v = f x) ∨ (∃ a, v = j a))
    (apart : ∀ x a, f x ≠ j a)
    (ind : ∀ a b, ¬ G.Adj (j a) (j b))
    (direct : ∀ u v, G.Adj (f u) (f v) → K.Adj u v)
    (label : ∀ a x, G.Adj (j a) (f x) → x ∈ B a)
    (owner : ∀ a u v, u ≠ v → u ∈ B a → v ∈ B a → g s(u,v) = a)
    {x : C} (p : G.Walk (f x) (f x)) (cyc : p.IsCycle) (len : 5 ≤ p.length) :
    ∃ T : Finset (Sym2 C), Set.InjOn g T ∧ (∀ e ∈ T, ∀ z ∈ e, z ∈ B (g e)) ∧
      ∃ q : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk x x,
        q.IsCycle ∧ q.length + (q.edges.filter fun e => e ∈ T).length = p.length := by
  obtain ⟨q,M,l,b,-,h,used,all⟩ := compress K B f j g part apart ind direct label owner
    _ _ _ p x x rfl rfl rfl cyc.isTrail
  obtain ⟨hq,hM,-⟩ := List.nodup_append'.mp (h.nodup_iff.mp cyc.support_nodup)
  have large : 3 ≤ q.length := by omega
  have ring : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_,large⟩
    rw [Walk.support_tail_of_not_nil _ (show ¬ q.Nil by
      intro isNil
      have := Walk.length_eq_zero_iff.mpr isNil
      omega)]
    exact List.Nodup.of_map _ hq
  let T := M.toFinset
  have inj : Set.InjOn g T := by
    intro u hu v hv eq
    exact List.inj_on_of_nodup_map hM (List.mem_toFinset.mp hu)
      (List.mem_toFinset.mp hv) (congrArg j eq)
  have allowed (e) (he : e ∈ T) : ∀ z ∈ e, z ∈ B (g e) := (used _ (List.mem_toFinset.mp he)).2
  let J := K ⊔ fromEdgeSet (T : Set (Sym2 C))
  have sub (e) (he : e ∈ q.edges) : e ∈ J.edgeSet := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      apply J.mem_edgeSet.mpr
      rcases all _ he with mark | base
      · exact Or.inr ⟨List.mem_toFinset.mpr mark,((⊤ : SimpleGraph C).mem_edgeSet.mp (q.edges_subset_edgeSet he)).ne⟩
      · exact Or.inl (K.mem_edgeSet.mp base)
  refine ⟨T,inj,allowed,q.transfer J sub,ring.transfer sub,?_⟩
  have eq : (q.edges.filter fun e => e ∈ T).toFinset = M.toFinset := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter,decide_eq_true_eq,T]
    exact ⟨And.right,fun he => ⟨(used _ he).1,he⟩⟩
  have size := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup (ring.edges_nodup.filter _),
    List.toFinset_card_of_nodup (List.Nodup.of_map _ hM)] at size
  rw [Walk.length_transfer,Walk.edges_transfer,size,l]

/-- A cycle based at a high vertex can first be rotated to a cubic
neighbor. Square-freeness gives a unique label for each jump. -/
lemma project_high [DecidableEq C]
    (part : ∀ v, (∃ x, v = f x) ∨ (∃ a, v = j a))
    (apart : ∀ x a, f x ≠ j a)
    (ind : ∀ a b, ¬ G.Adj (j a) (j b))
    (direct : ∀ u v, G.Adj (f u) (f v) → K.Adj u v)
    (label : ∀ a x, G.Adj (j a) (f x) → x ∈ B a)
    (linear : ∀ a b, a ≠ b → (B a ∩ B b).card ≤ 1)
    {a : A} (p : G.Walk (j a) (j a)) (cyc : p.IsCycle) (len : 5 ≤ p.length) :
    ∃ (T : Finset (Sym2 C)) (g : Sym2 C → A), Set.InjOn g T ∧
      (∀ e ∈ T, ∀ z ∈ e, z ∈ B (g e)) ∧
      ∃ (x : C) (q : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk x x),
        q.IsCycle ∧ q.length + (q.edges.filter fun e => e ∈ T).length = p.length := by
  classical
  let P (e : Sym2 C) (b : A) := ∀ z ∈ e, z ∈ B b
  let tag (e : Sym2 C) := if h : ∃ b, P e b then h.choose else a
  have own (b u v) (ne : u ≠ v) (hu : u ∈ B b) (hv : v ∈ B b) : tag s(u,v) = b := by
    have h : ∃ b, P s(u,v) b := ⟨b, Sym2.ball.mpr ⟨hu,hv⟩⟩
    have ok : P s(u,v) (tag s(u,v)) := by
      unfold tag
      rw [dif_pos h]
      exact h.choose_spec
    by_contra diff
    exact ne (card_le_one.mp (linear _ _ diff) u
      (mem_inter.mpr ⟨ok _ (Sym2.mem_mk_left ..),hu⟩) v
      (mem_inter.mpr ⟨ok _ (Sym2.mem_mk_right ..),hv⟩))
  obtain ⟨x,hx⟩ := (part p.snd).resolve_right (by
    rintro ⟨b,hb⟩
    exact ind a b (hb ▸ p.adj_snd cyc.not_nil))
  have mem : f x ∈ p.support := hx ▸ p.snd_mem_support_of_mem_edges
    (Walk.mk_start_snd_mem_edges cyc.not_nil)
  have hl : (p.rotate (f x) mem).length = p.length := Walk.length_rotate ..
  obtain ⟨T,inj,ok,q,ring,weight⟩ := project K B f j tag part apart ind direct label own
    (p.rotate (f x) mem) ((Walk.isCycle_rotate mem).mpr cyc) (by omega)
  exact ⟨T,tag,inj,ok,x,q,ring,weight.trans hl⟩

end RainbowJumps

namespace ComponentBounds
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A proper nonempty union of components has to touch a label at
between one and three positions. Otherwise we could keep those
components together with exactly the labels they meet. -/
lemma minimal_components {C H : Finset V} (part : ∀ v, v ∈ C ↔ v ∉ H)
    (tight : ∀ W : Finset V, W ≠ univ → (∃ v ∈ W, v ∈ C) →
      (∀ v ∈ W, v ∈ C → G.neighborFinset v ⊆ W) →
      (∀ v ∈ W, v ∈ H → 4 ≤ (G.neighborFinset v ∩ W).card) → False)
    (K : SimpleGraph C) (B : H → Finset C)
    (adj : ∀ x y : C, K.Adj x y ↔ G.Adj x.val y.val)
    (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (S : Finset C) (ne : S.Nonempty) (proper : S ≠ univ)
    (closed : ∀ x ∈ S, ∀ y, K.Adj x y → y ∈ S) :
    ∃ a, 1 ≤ (B a ∩ S).card ∧ (B a ∩ S).card ≤ 3 := by
  classical
  by_contra h
  let f : C ↪ V := Function.Embedding.subtype (· ∈ C)
  let Z := S.map f
  let W := univ.filter fun v => v ∈ Z ∨ v ∈ H ∧ ∃ u ∈ Z, G.Adj v u
  have inside (x : C) : x.val ∈ Z ↔ x ∈ S := mem_map' f
  have low (x : C) : x.val ∈ W ↔ x ∈ S := by
    simp [W,(part _).mp x.property,inside]
  apply tight W
  · intro all
    exact proper (eq_univ_iff_forall.mpr fun x => (low x).mp (by rw [all]; exact mem_univ _))
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x.val,(low x).mpr hx,x.property⟩
  · intro v hv vc w hw
    let x : C := ⟨v,vc⟩
    have xs := (low x).mp hv
    have e := (G.mem_neighborFinset _ _).mp hw
    by_cases wh : w ∈ H
    · exact mem_filter.mpr ⟨mem_univ _,.inr ⟨wh,v,(inside x).mpr xs,e.symm⟩⟩
    let y : C := ⟨w,(part w).mpr wh⟩
    exact (low y).mpr (closed x xs y ((adj x y).mpr e))
  · intro v hv vh
    let a : H := ⟨v,vh⟩
    have pos : (B a ∩ S).Nonempty := by
      rcases (mem_filter.mp hv).2 with vz | ⟨_,u,hu,vu⟩
      · obtain ⟨x,_,rfl⟩ := mem_map.mp vz
        exact ((part x.val).mp x.property vh).elim
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      exact ⟨x,mem_inter.mpr ⟨(label a x).mpr vu,hx⟩⟩
    have sz : 4 ≤ (B a ∩ S).card :=
      by by_contra s; exact h ⟨a,card_pos.mpr pos,by omega⟩
    have sub : (B a ∩ S).map f ⊆ G.neighborFinset v ∩ W := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      obtain ⟨ha,hs⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((label a x).mp ha),(low x).mpr hs⟩
    exact sz.trans (by simpa only [card_map] using card_le_card sub)

lemma induced_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (x : W) :
    (G.induce (W : Set V)).degree x = (G.neighborFinset x.val ∩ W).card := by
  rw [← card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr
      (((G.induce (W : Set V)).mem_neighborFinset ..).mp hy),y.property⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro v hv
    obtain ⟨h,w⟩ := mem_inter.mp hv
    exact ⟨⟨v,w⟩,((G.induce (W : Set V)).mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp h),rfl⟩

end ComponentBounds

namespace ComponentBounds
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The inductive step allowing the deletion of entire cubic components.
Retained cubic vertices keep all their neighbors. Retained high vertices
need only keep four. -/
lemma tight_core
    (no : ¬ HasPowerOfTwoCycle G)
    (smaller : ∀ W : Finset V, W ≠ univ →
      let J := G.induce (W : Set V)
      (∀ v, 3 ≤ J.degree v) → (∃ v, 4 ≤ J.degree v) →
      (∀ v w, J.Adj v w → J.degree v = 3 ∨ J.degree w = 3) →
      (∀ v, ∃ w, J.Adj v w ∧ J.degree w = 3) →
      (∀ v, J.degree v = 3 → ∃ w, J.Adj v w ∧ 4 ≤ J.degree w) →
      HasPowerOfTwoCycle J)
    {H C : Finset V}
    (part : ∀ v, v ∈ C ↔ v ∉ H)
    (high : ∀ v, v ∈ H ↔ 4 ≤ G.degree v)
    (cubic : ∀ v, v ∈ C ↔ G.degree v = 3)
    (edge : ∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3)
    (near : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3)
    (dom : ∀ v, G.degree v = 3 → ∃ w, G.Adj v w ∧ 4 ≤ G.degree w)
    (W : Finset V) (proper : W ≠ univ) (ne : ∃ v ∈ W, v ∈ C)
    (full : ∀ v ∈ W, v ∈ C → G.neighborFinset v ⊆ W)
    (heavy : ∀ v ∈ W, v ∈ H → 4 ≤ (G.neighborFinset v ∩ W).card) : False := by
  let J := G.induce (W : Set V)
  have big (x : W) (h : x.val ∈ H) : 4 ≤ J.degree x := by
    rw [show J.degree x = _ from induced_degree G W x]
    exact heavy _ x.property h
  have small (x : W) : J.degree x = 3 ↔ x.val ∈ C := by
    constructor
    · intro h
      apply (part x.val).mpr
      intro hx
      have := big x hx
      omega
    · intro hx
      rw [show J.degree x = _ from induced_degree G W x,
        inter_eq_left.mpr (full _ x.property hx),card_neighborFinset_eq_degree]
      exact (cubic _).mp hx
  have deg (x : W) : 3 ≤ J.degree x := by
    by_cases hx : x.val ∈ H
    · exact (Nat.le_succ 3).trans (big x hx)
    exact le_of_eq ((small x).mpr ((part _).mpr hx)).symm
  have cover (x y : W) (xy : J.Adj x y) : J.degree x = 3 ∨ J.degree y = 3 :=
    (edge _ _ xy).imp (fun h => (small x).mpr ((cubic _).mpr h))
      (fun h => (small y).mpr ((cubic _).mpr h))
  have touch (x : W) (hx : J.degree x = 3) : ∃ y, J.Adj x y ∧ 4 ≤ J.degree y := by
    have xc := (small x).mp hx
    obtain ⟨v,hv,hi⟩ := dom _ ((cubic _).mp xc)
    let y : W := ⟨v,full _ x.property xc ((G.mem_neighborFinset ..).mpr hv)⟩
    exact ⟨y,hv,big y ((high _).mpr hi)⟩
  have meets (x : W) : ∃ y, J.Adj x y ∧ J.degree y = 3 := by
    by_cases hx : J.degree x = 3
    · obtain ⟨v,hv,lo⟩ := near x.val
      let y : W := ⟨v,full _ x.property ((small x).mp hx) ((G.mem_neighborFinset ..).mpr hv)⟩
      exact ⟨y,hv,(small y).mpr ((cubic _).mpr lo)⟩
    have pos : (J.neighborFinset x).Nonempty :=
      card_pos.mp (by rw [card_neighborFinset_eq_degree]; exact lt_of_lt_of_le (by decide) (deg x))
    obtain ⟨y,hy⟩ := pos
    have e := (J.mem_neighborFinset ..).mp hy
    exact ⟨y,e,(cover _ _ e).resolve_left hx⟩
  obtain ⟨v,hv,vc⟩ := ne
  obtain ⟨a,_,ha⟩ := touch ⟨v,hv⟩ ((small _).mpr vc)
  apply no
  apply OMA.R_mse_1688329_R1_H2_R2.GyarfasCore.cycles_induce G (W : Set V)
  exact smaller W proper deg ⟨a,ha⟩ cover meets touch

end ComponentBounds

namespace LabelMap
open SimpleGraph Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma label_size {C H : Finset V} (B : H → Finset C)
    (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (nbr : ∀ a ∈ H, ∀ v, G.Adj a v → v ∈ C) (a : H) :
    (B a).card = G.degree a.val := by
  rw [← card_neighborFinset_eq_degree]
  apply card_bij (fun x _ => x.val)
  · exact fun x hx => (G.mem_neighborFinset ..).mpr ((label a x).mp hx)
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro v hv
    have adj := (G.mem_neighborFinset ..).mp hv
    let x : C := ⟨v,nbr a.val a.property v adj⟩
    exact ⟨x,(label a x).mpr adj,rfl⟩

variable [DecidableEq V]

lemma label_count {C H : Finset V} (B : H → Finset C)
    (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (x : C) :
    (univ.filter fun a => x ∈ B a).card = (G.neighborFinset x.val ∩ H).card := by
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr
      ((label a x).mp (mem_filter.mp ha).2).symm,a.property⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro v hv
    obtain ⟨hx,vh⟩ := mem_inter.mp hv
    let a : H := ⟨v,vh⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,
      (label a x).mpr ((G.mem_neighborFinset ..).mp hx).symm⟩,rfl⟩

lemma columns {H : Finset V} (cubic : ∀ v ∈ Hᶜ, G.degree v = 3)
    (near : ∀ v, ∃ w ∈ Hᶜ, G.Adj v w)
    (dom : ∀ v ∈ Hᶜ, ∃ w ∈ H, G.Adj v w)
    (x : ↥(Hᶜ)) :
    let K := G.induce ((Hᶜ : Finset V) : Set V)
    let d := (G.neighborFinset x.val ∩ H).card
    1 ≤ K.degree x ∧ K.degree x ≤ 2 ∧ K.degree x + d = 3 ∧ 1 ≤ d ∧ d ≤ 2 := by
  dsimp only
  rw [ComponentBounds.induced_degree]
  have d := card_inter_add_card_sdiff (G.neighborFinset x.val) H
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree,cubic _ x.property] at d
  obtain ⟨u,hu,e⟩ := near x.val
  obtain ⟨v,hv,g⟩ := dom x.val x.property
  have a := card_pos.mpr (show (G.neighborFinset x.val ∩ Hᶜ).Nonempty from
    ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr e,hu⟩⟩)
  have b := card_pos.mpr (show (G.neighborFinset x.val ∩ H).Nonempty from
    ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr g,hv⟩⟩)
  omega

/-- Each position contributes one incidence plus a second one just
when it is an endpoint of a path. -/
lemma total {C H : Finset V} (B : H → Finset C)
    (size : ∀ a, (B a).card = G.degree a.val)
    (K : SimpleGraph C) [DecidableRel K.Adj]
    (shape : ∀ x, 1 ≤ K.degree x ∧ K.degree x ≤ 2 ∧
      K.degree x + (univ.filter fun a => x ∈ B a).card = 3) :
    (∑ a ∈ H, G.degree a) = C.card + (univ.filter fun x => K.degree x = 1).card := by
  calc
    _ = ∑ a : H, (B a).card := by
      simp_rw [size]
      exact (sum_attach H (fun v => G.degree v)).symm
    _ = ∑ a : H, ∑ x : C, if x ∈ B a then 1 else 0 := by
      simp only [← card_filter,filter_mem_eq_inter,univ_inter]
    _ = ∑ x : C, (univ.filter fun a => x ∈ B a).card := by
      rw [sum_comm]
      simp_rw [card_filter]
    _ = ∑ x : C, (1 + if K.degree x = 1 then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      obtain ⟨lo,hi,balance⟩ := shape x
      split <;> omega
    _ = _ := by rw [sum_add_distrib,← card_filter]; simp

lemma cut {C H : Finset V} (part : ∀ v, v ∈ C ↔ v ∉ H)
    (cuts : ∀ S : Finset V,
      (univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)).card ≤
        2 * S.card - min 5 (S.card / 2 + 2))
    (B : H → Finset C) (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (S : Finset H) :
    (univ.filter fun x : C => 2 ≤ (S.filter fun a => x ∈ B a).card).card ≤
      2 * S.card - min 5 (S.card / 2 + 2) := by
  let j : H ↪ V := Function.Embedding.subtype (· ∈ H)
  apply le_trans _ ((cuts (S.map j)).trans (by rw [card_map]))
  apply card_le_card_of_injOn (fun x => x.val)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp hx).2.trans ?_⟩
    · intro hm
      obtain ⟨a,_,e⟩ := mem_map.mp hm
      change j a = x.val at e
      exact (part _).mp x.property (e ▸ (show j a ∈ H from a.property))
    · rw [← card_map j]
      apply card_le_card
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      obtain ⟨as,ax⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((label a x).mp ax).symm,
        mem_map.mpr ⟨a,as,rfl⟩⟩
  · exact Subtype.val_injective.injOn

end LabelMap

namespace WeightedCut
open Finset MvPolynomial

/-- A linear test counts the selected entries. -/
lemma linear_eval {E : Type} [Fintype E] [DecidableEq E]
    (x : E → ZMod 2) (S : Finset E) :
    eval x (∑ i ∈ S, (X i : MvPolynomial E (ZMod 2))) =
      ↑(S ∩ (univ.filter fun i => x i ≠ 0)).card := by
  rw [map_sum,show S ∩ (univ.filter fun i => x i ≠ 0) = S.filter fun i => x i ≠ 0 by
    ext; simp,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_X]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i) with e | e <;> simp [e]

/-- The quadratic term counts unordered pairs of selected entries. -/
lemma quadratic_eval {E : Type} [Fintype E] [DecidableEq E]
    (x : E → ZMod 2) (S : Finset E) :
    eval x (∑ t ∈ S.powersetCard 2, ∏ i ∈ t, (X i : MvPolynomial E (ZMod 2))) =
      ↑((S ∩ (univ.filter fun i => x i ≠ 0)).card.choose 2) := by
  let T := univ.filter fun i => x i ≠ 0
  have eq : (S ∩ T).powersetCard 2 = (S.powersetCard 2).filter (· ⊆ T) := by
    ext t
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  rw [map_sum,← card_powersetCard,eq,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  simp only [map_prod,eval_X]
  split
  next h =>
    rw [Nat.cast_one]
    apply prod_eq_one
    intro i hi
    exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i)).resolve_left
      (mem_filter.mp (h hi)).2
  next h =>
    rw [Nat.cast_zero]
    obtain ⟨i,hi,hm⟩ := not_subset.mp h
    have e : x i = 0 := by by_contra he; exact hm (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact prod_eq_zero hi e

/-- Chevalley–Warning selects a nonempty set of entries, using zero or
at least three entries in every row and zero or two in every column.
In characteristic two, the sum of the first two elementary symmetric
polynomials excludes both row sizes one and two. A column has at most
three available entries, so its parity equation suffices. -/
lemma select {I J E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq E]
    (R : I → Finset E) (C : J → Finset E)
    (cap : ∀ j, (C j).card ≤ 3)
    (many : 2 * Fintype.card I + Fintype.card J < Fintype.card E) :
    ∃ T : Finset E, T.Nonempty ∧
      (∀ i, (R i ∩ T).card = 0 ∨ 3 ≤ (R i ∩ T).card) ∧
      (∀ j, (C j ∩ T).card = 0 ∨ (C j ∩ T).card = 2) := by
  classical
  let L (S : Finset E) : MvPolynomial E (ZMod 2) := ∑ i ∈ S, X i
  let Q (S : Finset E) : MvPolynomial E (ZMod 2) :=
    L S + ∑ t ∈ S.powersetCard 2, ∏ i ∈ t, X i
  let P : I ⊕ J → MvPolynomial E (ZMod 2) := Sum.elim (fun i => Q (R i)) (fun j => L (C j))
  have lin (S : Finset E) : (L S).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    exact fun i _ => (totalDegree_X i).le
  have quad (S : Finset E) : (Q S).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ((lin S).trans (by decide)) ?_)
    apply totalDegree_finsetSum_le
    intro t ht
    apply (totalDegree_finsetProd t _).trans
    simp only [totalDegree_X,sum_const,smul_eq_mul,mul_one,(mem_powersetCard.mp ht).2,le_refl]
  have deg : ∑ i, (P i).totalDegree < Fintype.card E := by
    rw [Fintype.sum_sum_type]
    refine lt_of_le_of_lt (Nat.add_le_add ?_ ?_) many
    · simpa [P,mul_comm] using (sum_le_sum (s := univ) fun i _ => quad (R i))
    · simpa [P] using (sum_le_sum (s := univ) fun j _ => lin (C j))
  let Z := {x : E → ZMod 2 // ∀ i, eval x (P i) = 0}
  have orig : ∀ i, eval (0 : E → ZMod 2) (P i) = 0 := by
    rintro (i | j)
    · change eval _ (Q (R i)) = _
      unfold Q L
      rw [map_add,linear_eval,quadratic_eval]
      simp
    · change eval _ (L (C j)) = _
      simp [L]
  let z : Z := ⟨0,orig⟩
  have count : 2 ∣ Fintype.card Z := char_dvd_card_solutions_of_fintype_sum_lt 2 deg
  have pos : 0 < Fintype.card Z := @Fintype.card_pos Z _ ⟨z⟩
  obtain ⟨x,ne⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_dvd pos count)) z
  let T := univ.filter fun e => x.val e ≠ 0
  refine ⟨T,?_,?_,?_⟩
  · by_contra h
    apply ne
    apply Subtype.ext
    funext i
    change x.val i = 0
    by_contra hi
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · intro i
    have h : eval x.val (Q (R i)) = 0 := x.property (.inl i)
    unfold Q L at h
    rw [map_add,linear_eval,quadratic_eval] at h
    let k := (R i ∩ T).card
    change (k : ZMod 2) + ↑(k.choose 2) = 0 at h
    change k = 0 ∨ 3 ≤ k
    by_contra bad
    rcases (show k = 1 ∨ k = 2 by omega) with e | e <;> rw [e] at h <;> revert h <;> decide
  · intro j
    have h : eval x.val (L (C j)) = 0 := x.property (.inr j)
    unfold L at h
    rw [linear_eval] at h
    let k := (C j ∩ T).card
    have le : k ≤ 3 := (card_le_card inter_subset_left).trans (cap j)
    change (k : ZMod 2) = 0 at h
    change k = 0 ∨ k = 2
    by_contra bad
    rcases (show k = 1 ∨ k = 3 by omega) with e | e <;> rw [e] at h <;> revert h <;> decide

end WeightedCut

namespace WeightedCut
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The absence of a subdivision bounds the number of incidences across
a cut even when three potential branches per middle vertex are retained. -/
lemma capped
    (ban : ∀ A : V → Finset V, (∀ u, ∀ x ∈ A u, G.Adj u x) →
      (∀ u, (A u).Nonempty → 3 ≤ (A u).card) →
      (∀ u, ∀ x ∈ A u, ¬ (A x).Nonempty) →
      (∀ x, (univ.filter (fun u => x ∈ A u)).card ≤ 2 ∧
        (univ.filter (fun u => x ∈ A u)).card ≠ 1) → ∀ u, ¬ (A u).Nonempty)
    (L R : Finset V) (dis : Disjoint L R) (P : V → Finset V)
    (spec : ∀ r ∈ R, ∀ u ∈ P r, u ∈ L ∧ G.Adj u r)
    (cap : ∀ r ∈ R, (P r).card ≤ 3) :
    (∑ r ∈ R, (P r).card) ≤ 2 * L.card + R.card := by
  classical
  let E := R.sigma P
  let row (u : L) := univ.filter fun e : E => e.val.2 = u.val
  let col (r : R) := univ.filter fun e : E => e.val.1 = r.val
  have entries (e : E) : e.val.1 ∈ R ∧ e.val.2 ∈ P e.val.1 :=
    mem_sigma.mp e.property
  have inj (e d : E) (a : e.val.1 = d.val.1) (b : e.val.2 = d.val.2) : e = d :=
    Subtype.ext (Sigma.ext a (heq_of_eq b))
  have limit (r : R) : (col r).card ≤ 3 := by
    refine le_trans ?_ (cap r.val r.property)
    apply card_le_card_of_injOn (fun e => e.val.2)
    · intro e he
      have eq : e.val.1 = r.val := (mem_filter.mp he).2
      exact eq ▸ (entries e).2
    · intro e he d hd eq
      exact inj _ _ ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) eq
  by_contra! many
  have more : 2 * Fintype.card L + Fintype.card R < Fintype.card E := by
    simpa only [Fintype.card_coe,E,card_sigma] using many
  obtain ⟨T,⟨e,he⟩,lo,hi⟩ := select row col limit more
  let A (u : V) := univ.filter fun r => ∃ d ∈ T, d.val.1 = r ∧ d.val.2 = u
  have mem (u r : V) : r ∈ A u ↔ ∃ d ∈ T, d.val.1 = r ∧ d.val.2 = u := by simp [A]
  have good (u r : V) (hr : r ∈ A u) : u ∈ L ∧ r ∈ R ∧ G.Adj u r := by
    obtain ⟨d,_,rfl,rfl⟩ := (mem _ _).mp hr
    have h := entries d
    exact ⟨(spec _ h.1 _ h.2).1,h.1,(spec _ h.1 _ h.2).2⟩
  have active (u : V) (used : (A u).Nonempty) : u ∈ L := by
    obtain ⟨r,hr⟩ := used
    exact (good _ _ hr).1
  have left (u : L) : (row u ∩ T).card = (A u.val).card := by
    apply card_bij (fun d _ => d.val.1)
    · intro d hd
      obtain ⟨a,b⟩ := mem_inter.mp hd
      exact (mem _ _).mpr ⟨d,b,rfl,(mem_filter.mp a).2⟩
    · intro a ha b hb eq
      exact inj _ _ eq (((mem_filter.mp (mem_inter.mp ha).1).2).trans
        (mem_filter.mp (mem_inter.mp hb).1).2.symm)
    · intro r hr
      obtain ⟨d,hd,a,b⟩ := (mem _ _).mp hr
      exact ⟨d,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,hd⟩,a⟩
  have right (r : R) :
      (col r ∩ T).card = (univ.filter fun u => r.val ∈ A u).card := by
    apply card_bij (fun d _ => d.val.2)
    · intro d hd
      obtain ⟨a,b⟩ := mem_inter.mp hd
      exact mem_filter.mpr ⟨mem_univ _,(mem _ _).mpr ⟨d,b,(mem_filter.mp a).2,rfl⟩⟩
    · intro a ha b hb eq
      exact inj _ _ (((mem_filter.mp (mem_inter.mp ha).1).2).trans
        (mem_filter.mp (mem_inter.mp hb).1).2.symm) eq
    · intro u hu
      obtain ⟨d,hd,a,b⟩ := (mem _ _).mp (mem_filter.mp hu).2
      exact ⟨d,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,hd⟩,b⟩
  apply ban A (fun _ _ h => (good _ _ h).2.2) _ _ _ e.val.2
    ⟨e.val.1,(mem _ _).mpr ⟨e,he,rfl,rfl⟩⟩
  · intro u used
    let x : L := ⟨u,active u used⟩
    have h := lo x
    rw [left] at h
    exact h.resolve_left (card_pos.mpr used).ne'
  · intro u r hr used
    exact disjoint_left.mp dis (active r used) (good _ _ hr).2.1
  · intro r
    by_cases hr : r ∈ R
    · let x : R := ⟨r,hr⟩
      have h := hi x
      rw [right] at h
      change (univ.filter fun u => r ∈ A u).card = 0 ∨
        (univ.filter fun u => r ∈ A u).card = 2 at h
      omega
    · have empty : (univ.filter fun u => r ∈ A u) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        exact hr (good _ _ (mem_filter.mp hu).2).2.1
      rw [empty,card_empty]
      decide

variable [DecidableRel G.Adj]

lemma cut
    (ban : ∀ A : V → Finset V, (∀ u, ∀ x ∈ A u, G.Adj u x) →
      (∀ u, (A u).Nonempty → 3 ≤ (A u).card) →
      (∀ u, ∀ x ∈ A u, ¬ (A x).Nonempty) →
      (∀ x, (univ.filter (fun u => x ∈ A u)).card ≤ 2 ∧
        (univ.filter (fun u => x ∈ A u)).card ≠ 1) → ∀ u, ¬ (A u).Nonempty)
    (L R : Finset V) (dis : Disjoint L R) :
    (∑ r ∈ R, min 3 (G.neighborFinset r ∩ L).card) ≤ 2 * L.card + R.card := by
  classical
  choose P sub count using fun r =>
    exists_subset_card_eq (s := G.neighborFinset r ∩ L)
      (min_le_right 3 (G.neighborFinset r ∩ L).card)
  simp_rw [← count]
  refine capped ban L R dis P ?_ (fun r _ => (count r).trans_le (min_le_left ..))
  intro r _ u h
  have p := mem_inter.mp (sub r h)
  exact ⟨p.2,((G.mem_neighborFinset ..).mp p.1).symm⟩

end WeightedCut

namespace WeightedCut
open Finset SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Applying this inequality in both directions balances the two parts. -/
lemma balance [DecidableEq V]
    (cut : ∀ L R : Finset V, Disjoint L R →
      (∑ r ∈ R, min 3 (G.neighborFinset r ∩ L).card) ≤ 2 * L.card + R.card)
    (minimum : ∀ v, 3 ≤ G.degree v)
    (L R : Finset V) (dis : Disjoint L R)
    (side : ∀ v ∈ R, G.neighborFinset v ⊆ L) :
    R.card ≤ L.card := by
  have c := cut L R dis
  have eq : (∑ r ∈ R, min 3 (G.neighborFinset r ∩ L).card) = 3 * R.card := by
    calc
      _ = ∑ _r ∈ R, 3 := by
        apply sum_congr rfl
        intro r hr
        rw [inter_eq_left.mpr (side _ hr),card_neighborFinset_eq_degree,min_eq_left (minimum r)]
      _ = _ := by simp [mul_comm]
  omega

lemma split_color (c : V → Bool) (proper : ∀ v w, G.Adj v w → c v ≠ c w)
    (x : V) :
    ∃ L R : Finset V, Disjoint L R ∧ x ∈ L ∧
      (∀ v ∈ L, G.neighborFinset v ⊆ R) ∧ (∀ v ∈ R, G.neighborFinset v ⊆ L) := by
  let L := univ.filter fun v => c v = c x
  let R := univ.filter fun v => c v ≠ c x
  have left (v) : v ∈ L ↔ c v = c x := by simp [L]
  have right (v) : v ∈ R ↔ c v ≠ c x := by simp [R]
  refine ⟨L,R,Finset.disjoint_left.mpr (fun v hv hr => (right v).mp hr ((left v).mp hv)),
    (left x).mpr rfl,?_,?_⟩
  · intro v hv w hw
    apply (right w).mpr
    have ne := proper v w ((G.mem_neighborFinset ..).mp hw)
    exact fun e => ne (((left v).mp hv).trans e.symm)
  · intro v hv w hw
    apply (left w).mpr
    have ne := proper v w ((G.mem_neighborFinset ..).mp hw)
    have diff := (right v).mp hv
    cases a : c v <;> cases b : c w <;> cases d : c x <;> simp_all

variable [DecidableEq V]

/-- Apply the weighted cut inequality in both directions across a
bipartition. The left hand side below is the loss caused by deleting
X from the set of possible branches. Each vertex can lose at most two
units since it can always be omitted on the middle side of the cut. -/
lemma loss
    (cut : ∀ L R : Finset V, Disjoint L R →
      (∑ r ∈ R, min 3 (G.neighborFinset r ∩ L).card) ≤ 2 * L.card + R.card)
    (c : V → Bool) (proper : ∀ v w, G.Adj v w → c v ≠ c w)
    (X : Finset V) :
    2 * X.card ≤ ∑ v, min 2 (3 - (G.neighborFinset v \ X).card) := by
  let L := univ.filter fun v => c v = true
  let R := univ.filter fun v => c v = false
  have dis : Disjoint L R := by simp [L,R,Finset.disjoint_left]
  have cover : L ∪ R = univ := by
    ext v
    cases e : c v <;> simp [L,R,e]
  have side (v) (hv : v ∈ R) : G.neighborFinset v ⊆ L := by
    intro w hw
    have ne := proper _ _ ((G.mem_neighborFinset ..).mp hw)
    rw [(mem_filter.mp hv).2] at ne
    exact mem_filter.mpr ⟨mem_univ _,by cases e : c w <;> simp_all⟩
  have other (v) (hv : v ∈ L) : G.neighborFinset v ⊆ R := by
    intro w hw
    have ne := proper _ _ ((G.mem_neighborFinset ..).mp hw)
    rw [(mem_filter.mp hv).2] at ne
    exact mem_filter.mpr ⟨mem_univ _,by cases e : c w <;> simp_all⟩
  let f (v) := min 2 (3 - (G.neighborFinset v \ X).card)
  have one (A B : Finset V) (sep : Disjoint A B)
      (across : ∀ v ∈ B, G.neighborFinset v ⊆ A) :
      2 * B.card ≤ 2 * (A \ X).card + ∑ v ∈ B, f v := by
    let d (v) := (G.neighborFinset v ∩ (A \ X)).card
    let T := B.filter fun v => 0 < d v
    have bound : (∑ v ∈ T, min 3 (d v)) ≤ 2 * (A \ X).card + T.card :=
      cut _ _ (sep.mono sdiff_subset (filter_subset _ _))
    have eq : (∑ v ∈ T, min 3 (d v)) + (∑ v ∈ B, f v) = 2 * B.card + T.card := by
      unfold T
      rw [sum_filter,← sum_add_distrib,card_filter,
        show 2 * B.card = ∑ _v ∈ B, 2 by simp [mul_comm],← sum_add_distrib]
      apply sum_congr rfl
      intro v hv
      have h : G.neighborFinset v ∩ (A \ X) = G.neighborFinset v \ X := by
        ext w
        simp only [mem_inter,mem_sdiff]
        exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,across _ hv p.1,p.2⟩⟩
      unfold f d
      rw [h]
      split <;> omega
    omega
  have l := one L R dis side
  have r := one R L dis.symm other
  have diff : (L \ X).card + (R \ X).card + X.card = Fintype.card V := by
    rw [← card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset),
      ← union_sdiff_distrib,cover,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have full : L.card + R.card = Fintype.card V := by
    rw [← card_union_of_disjoint dis,cover,card_univ]
  change 2 * X.card ≤ ∑ v, f v
  rw [← cover,sum_union dis]
  omega

/-- In a bipartite graph, removing one possible branch reduces the
capped degrees only at its cubic neighbors. -/
lemma two_cubic
    (drop : ∀ X : Finset V, 2 * X.card ≤ ∑ v, min 2 (3 - (G.neighborFinset v \ X).card))
    (minimum : ∀ v, 3 ≤ G.degree v)
    (x : V) : 2 ≤ ((G.neighborFinset x).filter fun v => G.degree v = 3).card := by
  let T := (G.neighborFinset x).filter fun v => G.degree v = 3
  have piece (v) : min 2 (3 - (G.neighborFinset v \ {x}).card) =
      if v ∈ T then 1 else 0 := by
    have test : v ∈ T ↔ x ∈ G.neighborFinset v ∧ G.degree v = 3 := by
      simp only [T,mem_filter,mem_neighborFinset,adj_comm]
    have := minimum v
    rw [sdiff_singleton_eq_erase]
    by_cases e : x ∈ G.neighborFinset v
    · rw [card_erase_of_mem e,card_neighborFinset_eq_degree]
      by_cases h : v ∈ T
      · rw [if_pos h, (test.mp h).2]; decide
      · rw [if_neg h]
        have ne : G.degree v ≠ 3 := fun d => h (test.mpr ⟨e,d⟩)
        omega
    · rw [erase_eq_of_notMem e,card_neighborFinset_eq_degree,if_neg (fun h => e (test.mp h).1)]
      omega
  have h := drop {x}
  simp only [piece,card_singleton,mul_one,← card_filter,filter_mem_eq_inter,univ_inter] at h
  exact h

end WeightedCut

namespace WeightedCut
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

lemma extend_color {C H : Finset V} (part : ∀ v, v ∈ C ↔ v ∉ H)
    (K : SimpleGraph C) (B : H → Finset C)
    (adj : ∀ x y : C, K.Adj x y ↔ G.Adj x.val y.val)
    (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (indep : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v)
    (big : ∀ a, 4 ≤ (B a).card)
    (d : C → Bool) (proper : ∀ x y, K.Adj x y → d x ≠ d y)
    (same : ∀ a, ∀ x ∈ B a, ∀ y ∈ B a, d x = d y) :
    ∃ c : V → Bool, ∀ v w, G.Adj v w → c v ≠ c w := by
  classical
  have non (a) : ∃ x, x ∈ B a := card_pos.mp (lt_of_lt_of_le (by decide) (big a))
  choose u hu using non
  let c (v : V) := if h : v ∈ H then !(d (u ⟨v,h⟩)) else d ⟨v,(part v).mpr h⟩
  have low (x : C) : c x.val = d x := by simp [c,(part _).mp x.property]
  have hi (a : H) (x : C) (e : G.Adj a.val x.val) : c a.val ≠ c x.val := by
    rw [low x]
    have eq := same a (u a) (hu a) x ((label _ _).mpr e)
    simp [c,a.property,eq]
  refine ⟨c,?_⟩
  intro v w e
  by_cases vh : v ∈ H
  · have wc := (part w).mpr (fun wh => indep v vh w wh e)
    exact hi ⟨v,vh⟩ ⟨w,wc⟩ e
  let x : C := ⟨v,(part v).mpr vh⟩
  by_cases wh : w ∈ H
  · exact (hi ⟨w,wh⟩ x e.symm).symm
  let y : C := ⟨w,(part w).mpr wh⟩
  change c x.val ≠ c y.val
  rw [low x,low y]
  exact proper x y ((adj x y).mpr e)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma no_endpoint {C : Finset V}
    (cubic : ∀ v, v ∈ C ↔ G.degree v = 3)
    (drop : ∀ X : Finset V, 2 * X.card ≤ ∑ v, min 2 (3 - (G.neighborFinset v \ X).card))
    (minimum : ∀ v, 3 ≤ G.degree v)
    (x : C) : 2 ≤ (G.induce (C : Set V)).degree x := by
  rw [ComponentBounds.induced_degree]
  refine (two_cubic drop minimum x.val).trans (card_le_card ?_)
  intro v hv
  obtain ⟨h,d⟩ := mem_filter.mp hv
  exact mem_inter.mpr ⟨h,(cubic v).mpr d⟩

end WeightedCut

namespace WeightedCut
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the bipartite cycle case, keep at least three positions of each
label. The positions next to the ones kept meet every label at least
twice. Apply the deletion inequality to the omitted positions together
with one additional label. -/
lemma reserve {C H : Finset V}
    (part : ∀ v, v ∈ C ↔ v ∉ H)
    (cubic : ∀ v, v ∈ C ↔ G.degree v = 3)
    (drop : ∀ X : Finset V, 2 * X.card ≤ ∑ v, min 2 (3 - (G.neighborFinset v \ X).card))
    (B : H → Finset C) (label : ∀ (a : H) (x : C), x ∈ B a ↔ G.Adj a.val x.val)
    (two : ∀ x, (G.induce (C : Set V)).degree x = 2)
    (X : Finset C) (keep : ∀ b, 3 ≤ (B b \ X).card) (a : H) :
    2 ≤ ((B a).filter fun x => ¬ (G.induce (C : Set V)).neighborFinset x ⊆ X).card := by
  let K : SimpleGraph C := G.induce (C : Set V)
  let f : C ↪ V := Function.Embedding.subtype (· ∈ C)
  let Y := X.map f
  let D := insert a.val Y
  let T := (B a).filter fun x => ¬ K.neighborFinset x ⊆ X
  have unused (b : H) : b.val ∉ Y := by
    intro h
    obtain ⟨x,_,e⟩ := mem_map.mp h
    have bx : x.val = b.val := e
    exact (part _).mp x.property (bx.symm ▸ b.property)
  have count : D.card = X.card + 1 := by
    rw [show D = insert a.val (X.map f) from rfl,card_insert_of_notMem (unused a),card_map]
  have outside (b : H) : 3 ≤ (G.neighborFinset b.val \ D).card := by
    refine (keep b).trans ?_
    rw [← card_map f]
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    obtain ⟨xb,nx⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((label b x).mp xb),?_⟩
    intro h
    rcases mem_insert.mp h with h | h
    · have e : x.val = a.val := h
      exact (part _).mp x.property (e.symm ▸ a.property)
    · exact nx ((mem_map' f).mp h)
  let w (v : V) := if v ∈ C then 1 else 0
  have total : (∑ v, (G.neighborFinset v ∩ Y).card * w v) = 2 * X.card := by
    rw [← GyarfasPaths.weighted_degree_sum G Y w]
    calc
      _ = ∑ _y ∈ Y, 2 := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨x,_,rfl⟩ := mem_map.mp hy
        unfold w
        rw [← card_filter,filter_mem_eq_inter]
        exact (ComponentBounds.induced_degree G C x).symm.trans (two x)
      _ = _ := by simp [Y,mul_comm]
  have one (v : V) : min 2 (3 - (G.neighborFinset v \ D).card) ≤
      (G.neighborFinset v ∩ Y).card * w v + if v ∈ T.map f then 1 else 0 := by
    by_cases vc : v ∈ C
    · let x : C := ⟨v,vc⟩
      have dc := card_inter_add_card_sdiff (G.neighborFinset v) D
      rw [card_neighborFinset_eq_degree,(cubic v).mp vc] at dc
      rw [show w v = 1 from if_pos vc,mul_one]
      by_cases ha : x ∈ B a
      · by_cases all : K.neighborFinset x ⊆ X
        · have k : 2 ≤ (G.neighborFinset v ∩ Y).card := by
            rw [← two x,← card_neighborFinset_eq_degree,← card_map f]
            apply card_le_card
            intro u hu
            obtain ⟨y,hy,rfl⟩ := mem_map.mp hu
            exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((K.mem_neighborFinset ..).mp hy),
              mem_map.mpr ⟨y,all hy,rfl⟩⟩
          exact le_trans (min_le_left ..) (le_add_right k)
        · have tx : v ∈ T.map f := mem_map.mpr ⟨x,mem_filter.mpr ⟨ha,all⟩,rfl⟩
          rw [if_pos tx]
          have inc : G.neighborFinset v ∩ D ⊆ insert a.val (G.neighborFinset v ∩ Y) := by
            intro u hu
            obtain ⟨p,q⟩ := mem_inter.mp hu
            exact mem_insert.mpr ((mem_insert.mp q).imp id fun h => mem_inter.mpr ⟨p,h⟩)
          have := (card_le_card inc).trans (card_insert_le ..)
          omega
      · have eq : G.neighborFinset v ∩ D = G.neighborFinset v ∩ Y := by
          have na : a.val ∉ G.neighborFinset v :=
            fun e => ha ((label a x).mpr ((G.mem_neighborFinset ..).mp e).symm)
          ext u
          simp only [D,mem_inter,mem_insert]
          by_cases e : u = a.val
          · simp [e,na]
          simp [e]
        rw [eq] at dc
        omega
    · have b := outside ⟨v,not_not.mp (mt (part v).mpr vc)⟩
      change 3 ≤ (G.neighborFinset v \ D).card at b
      omega
  have h := (drop D).trans (sum_le_sum (fun v _ => one v))
  rw [sum_add_distrib,total,← card_filter,filter_mem_eq_inter,univ_inter,card_map,count] at h
  change 2 ≤ T.card
  omega

end WeightedCut

namespace GyarfasPaths

/-- For a union of cycles there are no path endpoints to offset the
packing bound. In each regime this increases the minimum number of
labels by one. -/
lemma sharp {h n q : ℕ} (pos : 0 < h) (deg : 4*h ≤ n+q) :
    (n + (2*q-h) ≤ 3 * h.choose 2 + q → 3 ≤ h ∧ (q = 0 → 4 ≤ h)) ∧
    (n + (2*q-h) ≤ 2 * h.choose 2 + q → 4 ≤ h ∧ (q = 0 → 5 ≤ h)) ∧
    (n + (2*q-h) ≤ h.choose 2 → 8 ≤ h ∧ (q = 0 → 9 ≤ h)) := by
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_⟩
  · have m := ((size_estimates (t := 3) pos (Nat.le_add_right n q) deg
        (by simpa only [Nat.add_sub_cancel_left,if_neg (by decide : ¬3 < 2)] using p)
      ).1 rfl).1
    refine ⟨m,?_⟩
    rintro rfl
    by_contra h3
    have e : h = 3 := by omega
    rw [e,show Nat.choose 3 2 = 3 by decide] at p
    omega
  · have m := ((size_estimates (t := 2) pos (Nat.le_add_right n q) deg
        (by simpa only [Nat.add_sub_cancel_left,if_neg (by decide : ¬2 < 2)] using p)
      ).2.1 rfl).1
    refine ⟨m,?_⟩
    rintro rfl
    by_contra h4
    have e : h = 4 := by omega
    rw [e,show Nat.choose 4 2 = 6 by decide] at p
    omega
  · have m := ((size_estimates (t := 1) pos (Nat.le_add_right n q) deg
        (by simpa only [Nat.add_sub_cancel_left,if_pos (by decide : 1 < 2),one_mul,add_zero] using p)
      ).2.2 rfl).1
    refine ⟨m,?_⟩
    rintro rfl
    by_contra h8
    have e : h = 8 := by omega
    rw [e,show Nat.choose 8 2 = 28 by decide] at p
    omega

end GyarfasPaths

open SimpleGraph Finset OMA.S_mse_1688329

/-- A disjoint union of cycles with a partition of the positions into
label classes. A jump joins two positions of the same class and costs
two. Each label may be used at most once. The last condition rules out
nonempty independent sets whose neighbor requests can all be paired. -/
def H1 : Prop :=
  ∀ (A C : Type) [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (K : SimpleGraph C) [DecidableRel K.Adj] (B : A → Finset C),
    let h := Fintype.card A
    let n := Fintype.card C
    let W (l : ℕ) := ∃ (T : Finset (Sym2 C)) (g : Sym2 C → A), Set.InjOn g T ∧
      (∀ e ∈ T, ∀ x ∈ e, x ∈ B (g e)) ∧
      ∃ (x : C) (p : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk x x),
        p.IsCycle ∧ p.length + (p.edges.filter fun e => e ∈ T).length = l
    4 ≤ h → 4 * h ≤ n → n ≤ 3 * h.choose 2 →
    (∀ x, K.degree x = 2) →
    (∀ a, 4 ≤ (B a).card) →
    (∀ x, (univ.filter fun a => x ∈ B a).card = 1) →
    (∀ a x, (K.neighborFinset x ∩ B a).card ≤ 1) →
    (∀ S : Finset C, S.Nonempty → S ≠ univ → (∀ x ∈ S, ∀ y, K.Adj x y → y ∈ S) →
      ∃ a, 1 ≤ (B a ∩ S).card ∧ (B a ∩ S).card ≤ 3) →
    ¬ HasPowerOfTwoCycle K → ¬ W 4 → ¬ W 8 →
    ((∀ a, ∀ x ∈ B a, ∀ y ∈ B a, ¬ K.Adj x y) →
      5 ≤ h ∧ n ≤ 2 * h.choose 2 ∧ (¬ W 6 → 9 ≤ h ∧ n ≤ h.choose 2)) →
    (∀ d : C → Bool, (∀ x y, K.Adj x y → d x ≠ d y) →
      (∀ a, ∀ x ∈ B a, ∀ y ∈ B a, d x = d y) →
      ∀ X : Finset C, (∀ b, 3 ≤ (B b \ X).card) →
      ∀ a, 2 ≤ ((B a).filter fun x => ¬ K.neighborFinset x ⊆ X).card) →
    (∀ X : Finset C, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, ¬ K.Adj x y) →
      ∃ a, let b := (B a ∩ X).card
           let r := ((B a).filter fun v => (K.neighborFinset v ∩ X).card = 1).card
           ¬ ((b = 2 ∧ r = 0) ∨ (b = 0 ∧ (r = 0 ∨ 3 ≤ r)))) →
    ∃ k : ℕ, 4 ≤ k ∧ W (2 ^ k)

/-- Paths, possibly together with cycles. Each path endpoint has two
labels, every other position has one. The choices at a label are no
longer forced, so the pairing test also quantifies over choices Y. -/
def H2 : Prop :=
  ∀ (A C : Type) [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (K : SimpleGraph C) [DecidableRel K.Adj] (B : A → Finset C),
    let h := Fintype.card A
    let n := Fintype.card C
    let W (l : ℕ) := ∃ (T : Finset (Sym2 C)) (g : Sym2 C → A), Set.InjOn g T ∧
      (∀ e ∈ T, ∀ x ∈ e, x ∈ B (g e)) ∧
      ∃ (x : C) (p : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk x x),
        p.IsCycle ∧ p.length + (p.edges.filter fun e => e ∈ T).length = l
    let q := (univ.filter fun x => K.degree x = 1).card
    3 ≤ h → 0 < q → Even q → q ≤ 2 * h - min 5 (h / 2 + 2) →
    4 * h ≤ n + q → n + (2 * q - h) ≤ 3 * h.choose 2 + q →
    (∀ x, 1 ≤ K.degree x ∧ K.degree x ≤ 2 ∧
      K.degree x + (univ.filter fun a => x ∈ B a).card = 3) →
    (∀ a, 4 ≤ (B a).card) → (∀ a b, a ≠ b → (B a ∩ B b).card ≤ 1) →
    (∀ S : Finset A, (univ.filter fun x => 2 ≤ (S.filter fun a => x ∈ B a).card).card ≤
      2 * S.card - min 5 (S.card / 2 + 2)) →
    (∀ a x, (K.neighborFinset x ∩ B a).card ≤ 1) →
    (∀ S : Finset C, S.Nonempty → S ≠ univ → (∀ x ∈ S, ∀ y, K.Adj x y → y ∈ S) →
      ∃ a, 1 ≤ (B a ∩ S).card ∧ (B a ∩ S).card ≤ 3) →
    ¬ HasPowerOfTwoCycle K → ¬ W 4 → ¬ W 8 →
    ((∀ a, ∀ x ∈ B a, ∀ y ∈ B a, ¬ K.Adj x y) →
      4 ≤ h ∧ n + (2 * q - h) ≤ 2 * h.choose 2 + q ∧
      (¬ W 6 → 8 ≤ h ∧ n + (2 * q - h) ≤ h.choose 2)) →
    (¬ ∃ d : C → Bool, (∀ x y, K.Adj x y → d x ≠ d y) ∧
      (∀ a, ∀ x ∈ B a, ∀ y ∈ B a, d x = d y)) →
    (∀ X : Finset C, ∀ Y : A → Finset C,
      (∀ x ∈ X, ∀ y ∈ X, ¬ K.Adj x y) →
      (∀ a, Y a ⊆ B a ∧ (Y a = ∅ ∨ 3 ≤ (Y a).card)) →
      (∀ a, (B a ∩ X).card = 0 ∨ (B a ∩ X).card = 2 ∧ Y a = ∅) →
      (∀ x, (K.neighborFinset x ∩ X).card + (univ.filter fun a => x ∈ Y a).card ∈
        ({0,2} : Finset ℕ)) → X = ∅ ∧ ∀ a, Y a = ∅) →
    ∃ k : ℕ, 4 ≤ k ∧ W (2 ^ k)

section

set_option maxHeartbeats 1400000 in
/-- Pass from a minimal counterexample to the two systems of labelled
positions. All counts here are on the induced cubic subgraph or on its
set of labels. -/
lemma finish (h₁ : H1) (h₂ : H2) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (no : ¬ HasPowerOfTwoCycle G)
    (H : Finset V) (pos : H.Nonempty)
    (high : ∀ v, v ∈ H ↔ 4 ≤ G.degree v)
    (cubic : ∀ v, v ∈ Hᶜ ↔ G.degree v = 3)
    (edge : ∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3)
    (near : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3)
    (dom : ∀ v, G.degree v = 3 → ∃ w, G.Adj v w ∧ 4 ≤ G.degree w)
    (forbid : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V), Set.InjOn g J.edgeSet →
      (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False)
    (tight : ∀ W : Finset V, W ≠ univ → (∃ v ∈ W, v ∈ Hᶜ) →
      (∀ v ∈ W, v ∈ Hᶜ → G.neighborFinset v ⊆ W) →
      (∀ v ∈ W, v ∈ H → 4 ≤ (G.neighborFinset v ∩ W).card) → False) : False := by
  let C := Hᶜ
  let K : SimpleGraph C := G.induce (C : Set V)
  let B (a : H) := univ.filter fun x : C => G.Adj a.val x.val
  let f : C ↪ V := Function.Embedding.subtype (· ∈ C)
  let j : H ↪ V := Function.Embedding.subtype (· ∈ H)
  let h := Fintype.card H
  let n := Fintype.card C
  let q := (univ.filter fun x => K.degree x = 1).card
  let W (l : ℕ) := ∃ (T : Finset (Sym2 C)) (g : Sym2 C → H), Set.InjOn g T ∧
      (∀ e ∈ T, ∀ x ∈ e, x ∈ B (g e)) ∧
      ∃ (x : C) (p : (K ⊔ fromEdgeSet (T : Set (Sym2 C))).Walk x x),
        p.IsCycle ∧ p.length + (p.edges.filter fun e => e ∈ T).length = l
  have short (u : V) (p : G.Walk u u) (hp : p.IsCycle) :
      p.length ≠ 4 ∧ p.length ≠ 8 :=
    ⟨fun e => no ⟨u,p,2,hp,e⟩,fun e => no ⟨u,p,3,hp,e⟩⟩
  have unique := @GyarfasPaths.common_eq V G short
  have part (v) : v ∈ C ↔ v ∉ H := mem_compl
  have split (v) : (∃ x, v = f x) ∨ (∃ a, v = j a) := by
    by_cases hv : v ∈ H
    · exact .inr ⟨⟨v,hv⟩,rfl⟩
    exact .inl ⟨⟨v,(part v).mpr hv⟩,rfl⟩
  have apart (x : C) (a : H) : f x ≠ j a := fun e =>
    (part _).mp x.property (show x.val ∈ H by rw [show x.val = a.val from e]; exact a.property)
  have adj (x y : C) : K.Adj x y ↔ G.Adj x.val y.val := Iff.rfl
  have label (a : H) (x : C) : x ∈ B a ↔ G.Adj a.val x.val := by simp [B]
  have nbr (a) (ha : a ∈ H) (v) (av : G.Adj a v) : G.degree v = 3 :=
    (edge _ _ av).resolve_left (by have := (high a).mp ha; omega)
  have indep (a) (ha : a ∈ H) (b) (hb : b ∈ H) : ¬ G.Adj a b :=
    fun e => (part b).mp ((cubic b).mpr (nbr a ha b e)) hb
  have linear (a b : H) (ne : a ≠ b) : (B a ∩ B b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,bx⟩ := mem_inter.mp hx
    obtain ⟨ay,by'⟩ := mem_inter.mp hy
    exact Subtype.ext (unique (fun e => ne (Subtype.ext e))
      ((label a x).mp ax) ((label b x).mp bx) ((label a y).mp ay) ((label b y).mp by'))
  have corner (a : H) (x : C) : (K.neighborFinset x ∩ B a).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨xu,au⟩ := mem_inter.mp hu
    obtain ⟨xv,av⟩ := mem_inter.mp hv
    exact Subtype.ext (unique (apart x a) ((K.mem_neighborFinset ..).mp xu)
      ((label a u).mp au) ((K.mem_neighborFinset ..).mp xv) ((label a v).mp av))
  have rise (l) : W l → ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = l := by
    rintro ⟨T,g,inj,ok,x,p,cyc,weight⟩
    have jump (u v) (e : s(u,v) ∈ T) :
        G.Adj (f u) ((j ∘ g) s(u,v)) ∧ G.Adj ((j ∘ g) s(u,v)) (f v) := by
      obtain ⟨hu,hv⟩ := Sym2.ball.mp (ok _ e)
      exact ⟨((label _ _).mp hu).symm,(label _ _).mp hv⟩
    obtain ⟨r,rc,len⟩ := RainbowJumps.lift K T f (j ∘ g) (fun _ _ e => e) jump
      (fun _ he _ hd eq => inj he hd (j.injective eq)) (fun u e _ => apart u (g e)) p cyc
    exact ⟨f x,r,rc,len.trans weight⟩
  have impossible (k : ℕ) (w : W (2 ^ k)) : False := by
    obtain ⟨v,p,c,l⟩ := rise _ w
    exact no ⟨v,p,k,c,l⟩
  have pure : ¬ HasPowerOfTwoCycle K :=
    fun c => no (OMA.R_mse_1688329_R1_H2_R2.GyarfasCore.cycles_induce G (C : Set V) c)
  have col := LabelMap.columns (H := H) (fun v hc => (cubic v).mp hc)
    (fun v => by
      obtain ⟨w,e,lo⟩ := near v
      exact ⟨w,(cubic w).mpr lo,e⟩)
    (fun v hc => by
      obtain ⟨w,e,hi⟩ := dom v ((cubic v).mp hc)
      exact ⟨w,(high w).mpr hi,e⟩)
  have shape (x : C) : 1 ≤ K.degree x ∧ K.degree x ≤ 2 ∧
      K.degree x + (univ.filter fun a => x ∈ B a).card = 3 := by
    rw [LabelMap.label_count B label]
    exact ⟨(col x).1,(col x).2.1,(col x).2.2.1⟩
  have range (x) (hx : x ∉ H) : 1 ≤ (G.neighborFinset x ∩ H).card ∧
      (G.neighborFinset x ∩ H).card ≤ 2 :=
    (col ⟨x,(part x).mpr hx⟩).2.2.2
  have size := LabelMap.label_size B label (fun a ha v e => (cubic v).mpr (nbr a ha v e))
  have big (a) : 4 ≤ (B a).card := by rw [size]; exact (high _).mp a.property
  have D : (∑ a ∈ H, G.degree a) = C.card + q := LabelMap.total B size K shape
  have pos' : 0 < h := by unfold h; rw [Fintype.card_coe]; exact card_pos.mpr pos
  have deg : 4*h ≤ n + q := by
    unfold h n
    rw [Fintype.card_coe,Fintype.card_coe,← D]
    simpa [mul_comm] using (sum_le_sum (s := H) fun a ha => (high a).mp ha)
  have minimal := ComponentBounds.minimal_components part tight K B adj label
  have cuts := OMA.R_mse_1688329_R1_H2_R2_H2_R1.sparse_cut G no forbid
  have cut := LabelMap.cut part cuts B label
  have ban := PairCompression.no_assignment (GyarfasPaths.common_eq short) forbid
  have rule := PairCompression.assignment_rule part (fun v hc => (cubic v).mp hc)
    ban K B adj label
  have loss (d : C → Bool) (proper : ∀ x y, K.Adj x y → d x ≠ d y)
      (same : ∀ a, ∀ x ∈ B a, ∀ y ∈ B a, d x = d y) :
      ∀ X : Finset V, 2 * X.card ≤ ∑ v, min 2 (3 - (G.neighborFinset v \ X).card) := by
    obtain ⟨c,hc⟩ := WeightedCut.extend_color part K B adj label indep big d proper same
    exact WeightedCut.loss (WeightedCut.cut ban) c hc
  have packing (t : ℕ) (pt : 1 ≤ t)
      (flat : t < 3 → ∀ a, ∀ x ∈ B a, ∀ y ∈ B a, ¬K.Adj x y)
      (noSix : t < 2 → ¬ W 6) :
      n + (2*q-h) ≤ t * h.choose 2 + (if t < 2 then 0 else q) := by
    have triangles (s : t < 3) (a) (ha : a ∈ H) (u v) (au : G.Adj a u) (av : G.Adj a v) :
        ¬ G.Adj u v := by
      let x : C := ⟨u,(cubic _).mpr (nbr _ ha _ au)⟩
      let y : C := ⟨v,(cubic _).mpr (nbr _ ha _ av)⟩
      exact flat s ⟨a,ha⟩ x ((label _ _).mpr au) y ((label _ _).mpr av)
    have six (s : t < 2) (a) (ha : a ∈ H) (p : G.Walk a a) (cyc : p.IsCycle) :
        p.length ≠ 6 := by
      intro e
      apply noSix s
      rw [← e]
      exact RainbowJumps.project_high K B f j split apart
        (fun x y => indep _ x.property _ y.property) (fun _ _ h => h)
        (fun a x => (label a x).mpr) linear (a := ⟨a,ha⟩) p cyc
        (by change 5 ≤ p.length; rw [e]; decide)
    have b := GyarfasPaths.packing_bound short indep nbr range pt triangles six
    dsimp only at b
    unfold n h
    rw [Fintype.card_coe,Fintype.card_coe]
    rw [D,Nat.add_sub_cancel_left] at b
    exact b
  have base : n + (2*q-h) ≤ 3 * h.choose 2 + q := packing 3 (by decide) (by omega) (by omega)
  have sizes := GyarfasPaths.sharp pos' deg
  have extra (flat : ∀ a, ∀ x ∈ B a, ∀ y ∈ B a, ¬ K.Adj x y) :
      4 ≤ h ∧ n + (2*q-h) ≤ 2 * h.choose 2 + q ∧
      (¬ W 6 → 8 ≤ h ∧ n + (2*q-h) ≤ h.choose 2) := by
    have two : n + (2*q-h) ≤ 2 * h.choose 2 + q :=
      packing 2 (by decide) (fun _ => flat) (by omega)
    refine ⟨(sizes.2.1 two).1,two,fun no6 => ?_⟩
    have one : n + (2*q-h) ≤ h.choose 2 := by
      simpa using packing 1 (by decide) (fun _ => flat) (fun _ => no6)
    exact ⟨(sizes.2.2 one).1,one⟩
  suffices ∃ k : ℕ, 4 ≤ k ∧ W (2 ^ k) by
    obtain ⟨k,_,w⟩ := this
    exact impossible k w
  by_cases zero : q = 0
  · have two (x : C) : K.degree x = 2 := by
      obtain ⟨lo,hi,_⟩ := shape x
      have ne : K.degree x ≠ 1 := by
        intro e
        have pos : 0 < q := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
        omega
      omega
    have once (x : C) : (univ.filter fun a => x ∈ B a).card = 1 := by
      have eq := (shape x).2.2
      rw [two] at eq
      omega
    refine h₁ H C K B ((sizes.1 base).2 zero) (show 4*h ≤ n by omega)
      (show n ≤ 3 * h.choose 2 by omega) two big once corner minimal pure
      (impossible 2) (impossible 3) ?_
      (fun d hd same => WeightedCut.reserve part cubic (loss d hd same) B label two)
      (PairCompression.forced K B two once rule)
    intro flat
    obtain ⟨_,b,c⟩ := extra flat
    refine ⟨(sizes.2.1 b).2 zero,?_,fun no6 => ?_⟩
    · simpa [zero,n,h] using b
    · have e := (c no6).2
      exact ⟨(sizes.2.2 e).2 zero,by simpa [zero,n,h] using e⟩
  · have even := PairCompression.even_endpoints K (fun x => ⟨(shape x).1,(shape x).2.1⟩)
    have bound : q ≤ 2*h - min 5 (h/2+2) := by
      have c := cut univ
      rw [card_univ] at c
      refine le_trans (card_le_card ?_) c
      intro x hx
      have e := (mem_filter.mp hx).2
      have d := (shape x).2.2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have odd : ¬ ∃ d : C → Bool, (∀ x y, K.Adj x y → d x ≠ d y) ∧
        (∀ a, ∀ x ∈ B a, ∀ y ∈ B a, d x = d y) := by
      rintro ⟨d,hd,same⟩
      have minimum (v) : 3 ≤ G.degree v := by
        by_cases hv : v ∈ H
        · exact le_trans (by decide) ((high v).mp hv)
        exact le_of_eq ((cubic v).mp ((part _).mpr hv)).symm
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < q from Nat.pos_of_ne_zero zero)
      have le : 2 ≤ K.degree x := WeightedCut.no_endpoint cubic (loss d hd same) minimum x
      have eq : K.degree x = 1 := (mem_filter.mp hx).2
      omega
    exact h₂ H C K B (sizes.1 base).1 (Nat.pos_of_ne_zero zero) even bound deg base
      shape big linear cut corner minimal pure (impossible 2) (impossible 3) extra odd rule

end

/-- Induct on order to discard all removable unions of components.
The subdivision obstruction is hereditary. The parent cut lemma then
reconstructs the cut estimates even inside an induced graph. -/
lemma all_orders (h₁ : H1) (h₂ : H2) (m : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = m → (∀ v, 3 ≤ G.degree v) → (∃ v, 4 ≤ G.degree v) →
    (∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3) →
    (∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3) →
    (∀ v, G.degree v = 3 → ∃ w, G.Adj v w ∧ 4 ≤ G.degree w) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V), Set.InjOn g J.edgeSet →
      (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False) →
    HasPowerOfTwoCycle G := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ G _ card minimum mix edge near dom forbid
    obtain ⟨a,ha⟩ := mix
    let : Nonempty V := ⟨a⟩
    let H := univ.filter fun v => 4 ≤ G.degree v
    have high (v) : v ∈ H ↔ 4 ≤ G.degree v := by simp [H]
    have cubic (v) : v ∈ Hᶜ ↔ G.degree v = 3 := by
      rw [mem_compl,high]
      have := minimum v
      omega
    by_contra no
    apply finish h₁ h₂ G no H ⟨a,(high a).mpr ha⟩ high cubic edge near dom forbid
    apply ComponentBounds.tight_core no _ (fun v => mem_compl) high cubic edge near dom
    intro W proper J lo hi cover meets touch
    have sz : Fintype.card W < Fintype.card V := by
      rw [Fintype.card_coe,← card_univ]
      exact card_lt_card (ssubset_univ_iff.mpr proper)
    apply ih (Fintype.card W) (sz.trans_eq card) W J rfl lo hi cover meets touch
    intro U _ _ _ L _ lt degree f g inj dis paths
    exact forbid U L (lt.trans sz) degree
      (f.trans (Function.Embedding.subtype (· ∈ W))) (fun e => (g e).val)
      (fun _ he _ hd eq => inj he hd (Subtype.ext eq))
      (fun u e he eq => dis u e he (Subtype.ext eq)) paths

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R2_H2_R1.H1 := by
  intro h₁ h₂ V _ _ _ G _ _ minimum mix edge near _ forbid _ _ dom
  exact all_orders h₁ h₂ _ V G rfl minimum mix edge near dom forbid

end OMA.R_mse_1688329_R1_H2_R2_H2_R1_H1_R1
