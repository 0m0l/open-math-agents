import OMAReductions.R_arxiv_2007_06066_R1

/-!
Linear arboricity via two locks with quartic neighborhoods

Credit: @COBOL0825 for the two-step cubic descent and quartic reduction.
The first helper section is @Qwert-ly's pivot and residual argument
from PR #292968, commit 50e020472b415ee4a69ed9d3794981544dddbf72.
It builds on @7fff-zip's reduction, its H1 extension proof and
@guozichaolh's twin analysis. See also Qwert-ly's notes 2598781 and
2599192 on the shared-neighbor case.

New step: propagate a synchronized missing color through a cubic
contact by deleting its degree-two mark. The new degree-two contact
misses the opposite color in every coloring. A second propagation
would restore equal polarity, now on a graph small enough to test
with two fresh subdivided edges. Hence only quartic contacts remain.
The same-polarity obstruction retains the unsafe shortcut. The opposite
one is sought on a still smaller graph. Neither leaf is assumed proved.
-/
namespace OMA.R_arxiv_2007_06066_R1_H2_R3

open SimpleGraph OMA.S_arxiv_2007_06066
open OMA.R_arxiv_2007_06066_R1 (degree_eq_ncard colorClass_le)

variable {n : ℕ}

private noncomputable abbrev d (G : SimpleGraph (Fin n)) (x : Fin n) := (G.neighborSet x).ncard

private abbrev Fits (G : SimpleGraph (Fin n)) := ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

private lemma paint_adj {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {i : Fin 2} {x y : Fin n} :
    (colorClass G c i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h,h.1.ne⟩⟩

private lemma d_mono {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (x : Fin n) : d G x ≤ d H x :=
  Set.ncard_le_ncard (show G.neighborSet x ⊆ H.neighborSet x from fun _ h => sub h)

private lemma split_d (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (v : Fin n) :
    d (colorClass G c 0) v + d (colorClass G c 1) v = d G v := by
  let A := (colorClass G c 0).neighborSet v
  let B := (colorClass G c 1).neighborSet v
  have dj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (by decide : (0 : Fin 2) ≠ 1) ((paint_adj.mp hw).2.symm.trans (paint_adj.mp hw').2)
  have un : A ∪ B = G.neighborSet v := by
    ext w
    change (colorClass G c 0).Adj v w ∨ (colorClass G c 1).Adj v w ↔ G.Adj v w
    rw [paint_adj, paint_adj, ← and_or_left]
    exact ⟨And.left, fun h => ⟨h,by omega⟩⟩
  exact (Set.ncard_union_eq dj).symm.trans (congrArg Set.ncard un)

private lemma d_pos {G : SimpleGraph (Fin n)} {x y : Fin n} (ne : x ≠ y) (r : G.Reachable x y) :
    0 < d G x := (Set.ncard_pos (Set.toFinite _)).mpr (r.nonempty_neighborSet_left ne)

private lemma adjacent {x y : Fin n} (ne : x ≠ y) : (edge x y).Adj x y :=
  (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩, ne⟩

private lemma off_edge (G : SimpleGraph (Fin n)) {x y z : Fin n} (zx : z ≠ x) (zy : z ≠ y) :
    d (G ⊔ edge x y) z = d G z := by
  unfold d
  congr 1
  ext w
  simp [edge_adj, zx, zy]

private lemma d_one (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) x = d G x + 1 := by
  have h : (G ⊔ edge x y).neighborSet x = insert y (G.neighborSet x) := by
    ext w
    simp [edge_adj, or_comm]
    grind
  unfold d
  rw [h, Set.ncard_insert_of_notMem (show y ∉ G.neighborSet x from fresh)]

private lemma d_two (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) y = d G y + 1 := by
  rw [edge_comm]
  exact d_one G ne.symm (fun h => fresh h.symm)

private lemma paint_update {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2) {x y : Fin n} (fresh : ¬ G.Adj x y)
    (j i : Fin 2) :
    colorClass (G ⊔ edge x y) (Function.update c s(x,y) j) i =
      if i = j then colorClass G c i ⊔ edge x y else colorClass G c i := by
  ext p q
  have h : (edge x y).Adj p q ↔ s(p,q) = s(x,y) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p,q) = s(x,y)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : i = j
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e, Ne.symm e]
  · by_cases e : i = j <;> simp [paint_adj, h, pair, e, Function.update_of_ne]

private lemma extend {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {x y : Fin n} (fresh : ¬ G.Adj x y) {i : Fin 2}
    (capx : d (colorClass G c i) x < 2) (capy : d (colorClass G c i) y < 2)
    (sep : ¬ (colorClass G c i).Reachable x y) :
    IsLinearColoring (G ⊔ edge x y) (Function.update c s(x,y) i) := by
  have ne : x ≠ y := by rintro rfl; exact sep .rfl
  have no : ¬ (colorClass G c i).Adj x y := fun h => fresh (paint_adj.mp h).1
  intro j
  rw [paint_update c fresh]
  split_ifs with h
  · subst j
    refine ⟨(hc i).1.sup_edge_of_not_reachable sep, fun v => ?_⟩
    change d _ v ≤ 2
    by_cases vx : v = x
    · rw [vx, d_one _ ne no]
      omega
    by_cases vy : v = y
    · rw [vy, d_two _ ne no]
      omega
    rw [off_edge _ vx vy]
    exact (hc i).2 v
  · exact hc j

/-- A path cannot cross a cut with no crossing edge. -/
private lemma keep_cut {G : SimpleGraph (Fin n)} (P : Fin n → Prop)
    (cl : ∀ {v w}, G.Adj v w → P v → P w) {a b : Fin n}
    (r : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (cl h ha)

private lemma keep_sep {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (xy : ¬ G.Reachable x y) (xz : ¬ G.Reachable x z) :
    ¬ (G ⊔ edge y z).Reachable x y := by
  intro r
  apply xy
  refine keep_cut (G.Reachable x) ?_ r .rfl
  intro v w e h
  rcases (sup_adj ..).mp e with a|a
  · exact h.trans a.reachable
  · rcases ((edge_adj ..).mp a).1 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (xy h).elim
    · exact (xz h).elim

private lemma arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    {i j : Fin 2} (iok : d (colorClass G c i) u < 2) (jok : d (colorClass G c j) u < 2)
    (both : i = j → d (colorClass G c i) u = 0 ∧ ¬ (colorClass G c i).Reachable x y)
    (r : ¬ (colorClass G c i).Reachable u x) (s : ¬ (colorClass G c j).Reachable u y) :
    Fits (G ⊔ edge u x ⊔ edge u y) := by
  have iy := (d_mono (colorClass_le G c j) y).trans hy
  have onex := (d_mono (colorClass_le G c i) x).trans hx
  have step := extend hc fx iok (by omega) r
  have fresh : ¬ (G ⊔ edge u x).Adj u y := by
    simp [edge_adj, fy, xy.symm, ux]
  refine ⟨_,extend step fresh (i := j) ?_ ?_ ?_⟩ <;> rw [paint_update c fx]
  · split_ifs with h
    · subst j
      have no : ¬ (colorClass G c i).Adj u x := fun h => fx (paint_adj.mp h).1
      rw [d_one _ ux no, (both rfl).1]
      decide
    · exact jok
  · split_ifs
    · rw [off_edge _ uy.symm xy.symm]
      omega
    · omega
  · split_ifs with h
    · subst j
      intro hr
      exact keep_sep (G := colorClass G c i) (x := y) (y := u) (z := x)
        (fun h => s h.symm) (fun h => (both rfl).2 h.symm) hr.symm
    · exact s
/-- Two leaves in distinct components of both colors can be joined to a
common pivot of degree at most two. -/
private lemma join_arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hu : d G u ≤ 2) (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    (sep : ∀ i, ¬ (colorClass G c i).Reachable x y) :
    Fits (G ⊔ edge u x ⊔ edge u y) := by
  by_cases emp : ∃ i, d (colorClass G c i) u = 0
  · obtain ⟨i,hi⟩ := emp
    refine arms hc ux uy xy fx fy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ⟨hi,sep i⟩) ?_ ?_
    · exact fun h => (d_pos ux h).ne' hi
    · exact fun h => (d_pos uy h).ne' hi
  have h0 : d (colorClass G c 0) u ≠ 0 := fun h => emp ⟨0,h⟩
  have h1 : d (colorClass G c 1) u ≠ 0 := fun h => emp ⟨1,h⟩
  have hsum := split_d G c u
  have ok0 : d (colorClass G c 0) u < 2 := by omega
  have ok1 : d (colorClass G c 1) u < 2 := by omega
  have bad0 (i : Fin 2) (hx : (colorClass G c i).Reachable u x)
      (hy : (colorClass G c i).Reachable u y) : False := sep i (hx.symm.trans hy)
  have bad1 (v : Fin n) (ne : u ≠ v) (s : d G v ≤ 1)
      (r : (colorClass G c 0).Reachable u v) (t : (colorClass G c 1).Reachable u v) :
      False := by
    have := split_d G c v
    have := d_pos ne.symm r.symm
    have := d_pos ne.symm t.symm
    omega
  by_cases h : ¬ (colorClass G c 0).Reachable u x ∧ ¬ (colorClass G c 1).Reachable u y
  · exact arms hc ux uy xy fx fy hx hy ok0 ok1 (by simp) h.1 h.2
  rw [sup_assoc, sup_comm (edge u x), ← sup_assoc]
  refine arms hc uy ux xy.symm fy fx hy hx ok0 ok1 (by simp) ?_ ?_
  · intro hy'
    exact h ⟨fun hx' => bad0 0 hx' hy', bad1 y uy hy hy'⟩
  · intro hx'
    exact h ⟨fun r => bad1 x ux hx r hx', bad0 1 hx'⟩
private lemma restrict {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (le : G ≤ H) (hc : IsLinearColoring H c) :
    IsLinearColoring G c := by
  intro i
  have sub : colorClass G c i ≤ colorClass H c i := by
    intro x y ha
    rw [paint_adj] at ha ⊢
    exact ⟨le ha.1,ha.2⟩
  exact ⟨(hc i).1.anti sub, fun v => (d_mono sub v).trans ((hc i).2 v)⟩

/-- Move the endpoint x of the edge xb to an isolated vertex y. Any
monochromatic x-y path afterward would have closed a cycle beforehand. -/
private lemma unpin {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {x y b : Fin n}
    (hc : IsLinearColoring (G ⊔ edge x b) c)
    (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y)
    (fresh : ¬ G.Adj x b) (iso : d G y = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (G ⊔ edge y b) c' ∧
      ∀ i, ¬ (colorClass (G ⊔ edge y b) c' i).Reachable x y := by
  let j := c s(x,b)
  let H := colorClass G c j
  have he : colorClass (G ⊔ edge x b) c j = H ⊔ edge x b := by
    ext v w
    rw [paint_adj, sup_adj, sup_adj, paint_adj]
    have same (a : (edge x b).Adj v w) : c s(v,w) = j :=
      congrArg c (Sym2.eq_iff.mpr ((edge_adj ..).mp a).1)
    constructor
    · rintro ⟨e,eq⟩
      exact e.imp_left (fun h => ⟨h,eq⟩)
    · rintro (⟨h,eq⟩|h)
      · exact ⟨Or.inl h,eq⟩
      · exact ⟨Or.inr h,same h⟩
  have no : ¬ H.Adj x b := fun h => fresh (paint_adj.mp h).1
  have sep : ¬ H.Reachable x b := by
    have ac := (hc j).1
    rw [he] at ac
    intro r
    exact ((isAcyclic_sup_fromEdgeSet_iff.mp ac).2 r).elim xb no
  have cap : d H b < 2 := by
    have h : d (colorClass (G ⊔ edge x b) c j) b ≤ 2 := (hc j).2 b
    rw [he, d_two _ xb no] at h
    omega
  have gy : ¬ G.Adj y b := fun h => (d_pos yb h.reachable).ne' iso
  have dy (i : Fin 2) : d (colorClass G c i) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le G c i) y).trans iso.le)
  have rs (i : Fin 2) : ¬ (colorClass G c i).Reachable x y :=
    fun h => (d_pos xy.symm h.symm).ne' (dy i)
  have yr : ¬ (colorClass G c j).Reachable y b :=
    fun h => (d_pos yb h).ne' (dy j)
  refine ⟨_,extend (restrict le_sup_left hc) gy (i := j) (by rw [dy]; decide) cap yr, ?_⟩
  intro i
  rw [paint_update c gy]
  split_ifs with h
  · subst i
    exact keep_sep (rs j) sep
  · exact rs i
private lemma pop {G : SimpleGraph (Fin n)} {a b : Fin n} (ab : G.Adj a b) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj a b ∧ H ⊔ edge a b = G := by
  refine ⟨G.deleteEdges {s(a,b)}, by simp [deleteEdges_adj], ?_⟩
  refine le_antisymm (sup_le (G.deleteEdges_le _) ((edge_le_iff (G := G)).mpr (Or.inr ab))) ?_
  intro v w e
  rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
  by_cases h : s(v,w) = s(a,b)
  · exact Or.inr ⟨Sym2.eq_iff.mp h,e.ne⟩
  · exact Or.inl ⟨e,h⟩

private lemma count_edge (G : SimpleGraph (Fin n)) {a b : Fin n} (ab : a ≠ b) (f : ¬ G.Adj a b) :
    (G ⊔ edge a b).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne ab, Set.union_comm, Set.singleton_union]
  exact Set.ncard_insert_of_notMem (show s(a,b) ∉ G.edgeSet from fun h => f ((mem_edgeSet G).mp h))

private lemma deg_sub {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (deg : IsDegenerate G 2) : IsDegenerate H 2 := by
  intro s ne
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub hw.2⟩

private lemma deg_promote {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x : Fin n} (deg : IsDegenerate G 2) (dx : d H x ≤ 2)
    (sub : ∀ {v w}, v ≠ x → w ≠ x → H.Adj v w → G.Adj v w) :
    IsDegenerate H 2 := by
  intro s ne
  by_cases hx : x ∈ s
  · refine ⟨x,hx,?_⟩
    have sub' : s.filter (H.Adj x) ⊆ H.neighborFinset x := by
      intro w hw
      exact (H.mem_neighborFinset x w).mpr (Finset.mem_filter.mp hw).2
    refine (Finset.card_le_card sub').trans ?_
    rw [card_neighborFinset_eq_degree,degree_eq_ncard]
    exact dx
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub (fun h => hx (h ▸ vs)) (fun h => hx (h ▸ hw.1)) hw.2⟩

private abbrev Smaller (m : ℕ) :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeSet.ncard < m → IsDegenerate G 2 → G.maxDegree ≤ 4 → Fits G

private lemma slide {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {x y b : Fin n}
    (deg : IsDegenerate H 2) (hmax : ∀ w, d H w ≤ 4) (ih : Smaller (H.edgeSet.ncard + 2))
    (xy : x ≠ y) (hx : d H x = 1) (hy : d H y = 1)
    (yb : H.Adj y b) (xb : ¬ H.Adj x b) (ne : x ≠ b) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c ∧ ∀ i, ¬ (colorClass H c i).Reachable x y := by
  classical
  obtain ⟨K,f,eq⟩ := pop yb
  have hsub : K ≤ H := eq ▸ (show K ≤ K ⊔ edge y b from le_sup_left)
  have fresh : ¬ K.Adj x b := fun e => xb (hsub e)
  have iso : d K y = 0 := by
    rw [← eq, d_one _ yb.ne f] at hy
    omega
  have sm : d (K ⊔ edge x b) x ≤ 2 := by
    rw [d_one _ ne fresh]
    have := d_mono hsub x
    omega
  have de : IsDegenerate (K ⊔ edge x b) 2 := by
    refine deg_promote deg sm ?_
    intro v w vx wx e
    rcases (sup_adj ..).mp e with h | h
    · exact hsub h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (vx h.1).elim
      · exact (wx h.2).elim
  have mx : (K ⊔ edge x b).maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro w
    rw [degree_eq_ncard]
    change d _ w ≤ 4
    by_cases wx : w = x
    · subst w
      exact sm.trans (by decide)
    by_cases wb : w = b
    · subst w
      rw [d_two _ ne fresh, ← d_two K yb.ne f, eq]
      exact hmax b
    rw [off_edge _ wx wb]
    exact (d_mono hsub w).trans (hmax w)
  have lt : (K ⊔ edge x b).edgeSet.ncard < H.edgeSet.ncard + 2 := by
    rw [← eq,count_edge _ ne fresh,count_edge _ yb.ne f]
    omega
  obtain ⟨c,hc⟩ := ih n _ lt de mx
  rw [← eq]
  exact unpin hc ne yb.ne xy fresh iso

private lemma two_low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (deg : IsDegenerate G 2)
    (nonempty : ∃ v w, G.Adj v w)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) :
    ∃ u x y, G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧ G.degree x = 2 ∧ G.degree y = 2 := by
  let S := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  have mem (v : Fin n) : v ∈ S ↔ 3 ≤ G.degree v := by simp [S]
  have ne : S.Nonempty := by
    obtain ⟨v,w,a⟩ := nonempty
    by_cases h : G.degree v ≤ 2
    · exact ⟨w,(mem w).mpr (by rw [(critical v w a h).2]; decide)⟩
    · exact ⟨v,(mem v).mpr (by omega)⟩
  obtain ⟨u,hu,bound⟩ := deg S ne
  have uu := (mem u).mp hu
  let A := G.neighborFinset u
  let T := S.filter (G.Adj u)
  have s : T ⊆ A := fun v h => (G.mem_neighborFinset u v).mpr (Finset.mem_filter.mp h).2
  have eq : (A \ T).card = G.degree u - T.card := by
    rw [Finset.card_sdiff_of_subset s,G.card_neighborFinset_eq_degree]
  have low (x : Fin n) (hx : x ∈ A \ T) : G.Adj u x ∧ G.degree x = 2 ∧ G.degree u = 4 := by
    obtain ⟨ax,nx⟩ := Finset.mem_sdiff.mp hx
    have a := (G.mem_neighborFinset u x).mp ax
    have ns : ¬ 3 ≤ G.degree x := fun h => nx (Finset.mem_filter.mpr ⟨(mem x).mpr h,a⟩)
    exact ⟨a,critical x u a.symm (by omega)⟩
  change T.card ≤ 2 at bound
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A \ T).card by omega)
  obtain ⟨ux,dx,du⟩ := low x hx
  have c := Finset.card_erase_of_mem hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((A \ T).erase x).card by omega)
  obtain ⟨yx,hy'⟩ := Finset.mem_erase.mp hy
  exact ⟨u,x,y,ux,(low y hy').1,yx.symm,dx,(low y hy').2.1⟩
private lemma strip {G : SimpleGraph (Fin n)} {u x y : Fin n}
    (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      d H u + 2 = d G u ∧ d H x + 1 = d G x ∧ d H y + 1 = d G y ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  obtain ⟨M,fy,eqy⟩ := pop uy
  have mx : M.Adj u x := by
    have e : (M ⊔ edge u y).Adj u x := by rw [eqy]; exact ux
    rcases (sup_adj ..).mp e with h|h
    · exact h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (xy h.2).elim
      · exact (uy.ne h.1).elim
  obtain ⟨H,fx,eqx⟩ := pop mx
  have one : H ≤ M := by rw [← eqx]; exact le_sup_left
  have two : M ≤ G := by rw [← eqy]; exact le_sup_left
  refine ⟨H,fx,fun h => fy (one h), by rw [eqx,eqy],?_,?_,?_,?_,one.trans two⟩
  · rw [← eqy,d_one _ uy.ne fy,← eqx,d_one _ ux.ne fx]
  · rw [← eqy,off_edge _ ux.ne.symm xy,← eqx,d_two _ ux.ne fx]
  · rw [← eqy,d_two _ uy.ne fy,← eqx,off_edge _ uy.ne.symm xy.symm]
  · rw [← eqy,count_edge _ uy.ne fy,← eqx,count_edge _ ux.ne fx]

private lemma bound_d (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (mx : G.maxDegree ≤ 4) (v : Fin n) :
    d G v ≤ 4 := by
  rw [d,← degree_eq_ncard]
  exact (G.degree_le_maxDegree v).trans mx

/-- Removing just the two pivot edges, a minimal obstruction leaves one
common neighbor of the two leaves. -/
private lemma force_twin {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4)
    (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    {u x y : Fin n} (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y)
    (dx : G.degree x = 2) (dy : G.degree y = 2) :
    ∃ H : SimpleGraph (Fin n), ∃ b, ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      H.Adj b x ∧ H.Adj b y ∧ b ≠ u ∧ d H u = 2 ∧ d H b = 4 ∧ d H x = 1 ∧ d H y = 1 ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  classical
  obtain ⟨H,fx,fy,eq,du',dx',dy',sz,sub⟩ := strip ux uy xy
  have du : d H u = 2 := by
    rw [show d G u = G.degree u from (degree_eq_ncard G u).symm,(critical x u ux.symm dx.le).2] at du'
    omega
  have hx : d H x = 1 := by
    rw [show d G x = G.degree x from (degree_eq_ncard G x).symm,dx] at dx'
    omega
  have hy : d H y = 1 := by
    rw [show d G y = G.degree y from (degree_eq_ncard G y).symm,dy] at dy'
    omega
  obtain ⟨b,yb⟩ := (Set.ncard_pos (Set.toFinite (H.neighborSet y))).mp
    (show 0 < d H y by omega)
  change H.Adj y b at yb
  have bu : b ≠ u := by rintro rfl; exact fy yb.symm
  have db := (critical y b (sub yb) dy.le).2
  have xb : x ≠ b := fun h => by rw [h] at dx; omega
  have hb : d H b = 4 := by
    have t : d G b = 4 := (degree_eq_ncard G b).symm.trans db
    rwa [← eq,off_edge _ bu yb.ne.symm,off_edge _ bu xb.symm] at t
  by_cases edgeX : H.Adj x b
  · exact ⟨H,b,fx,fy,eq,edgeX.symm,yb.symm,bu,du,hb,hx,hy,sz,sub⟩
  exfalso
  have sh : Smaller (H.edgeSet.ncard + 2) := by rw [sz]; exact ih
  have mh (w : Fin n) : d H w ≤ 4 := (d_mono sub w).trans (bound_d G mx w)
  obtain ⟨c,hc,sep⟩ := slide (deg_sub sub deg) mh sh xy hx hy yb edgeX xb
  apply bad
  rw [← eq]
  exact join_arms hc ux.ne uy.ne xy fx fy du.le hx.le hy.le sep
private lemma no_nbr {G : SimpleGraph (Fin n)} {x : Fin n} (dx : d G x = 0) (w : Fin n) : ¬ G.Adj w x :=
  fun e => (d_pos e.ne.symm e.symm.reachable).ne' dx

/-- Add two leaves with prescribed colors, using only the available
capacity at their common vertex. -/
private lemma sprout {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (hx : d H x = 0) (hy : d H y = 0)
    {i j : Fin 2} (ok : d (colorClass H c i) b < 2) (ok' : d (colorClass H c j) b < 2)
    (same : i = j → d (colorClass H c i) b = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (H ⊔ edge b x ⊔ edge b y) c' ∧
      (∀ k, k ≠ i → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) x = 0) ∧
      (∀ k, k ≠ j → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) y = 0) ∧
      (∀ k, k ≠ i → k ≠ j → colorClass (H ⊔ edge b x ⊔ edge b y) c' k = colorClass H c k) := by
  let M := H ⊔ edge b x
  let f := Function.update c s(b,x) i
  have nx := no_nbr hx b
  have dy : d M y = 0 := (off_edge H by'.symm xy.symm).trans hy
  have ny := no_nbr dy b
  have iso (k : Fin 2) : d (colorClass H c k) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le H c k) x).trans hx.le)
  have iy (k : Fin 2) : d (colorClass M f k) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le M f k) y).trans dy.le)
  have step : IsLinearColoring M f := extend hc nx ok (by rw [iso]; decide)
    (fun h => (d_pos bx.symm h.symm).ne' (iso i))
  have cap : d (colorClass M f j) b < 2 := by
    unfold M f
    rw [paint_update c nx]
    split_ifs with e
    · subst j
      have fresh : ¬ (colorClass H c i).Adj b x := fun h => nx (paint_adj.mp h).1
      rw [d_one _ bx fresh, same rfl]
      decide
    · exact ok'
  refine ⟨_,extend step ny cap (by rw [iy]; decide)
    (fun h => (d_pos by'.symm h.symm).ne' (iy j)),?_,?_,?_⟩
  · intro k ki
    rw [paint_update f ny]
    have t : d (colorClass M f k) x = 0 := by
      unfold M f
      rw [paint_update c nx,if_neg ki,iso]
    split_ifs
    · rw [off_edge _ bx.symm xy]
      exact t
    · exact t
  · intro k kj
    rw [paint_update f ny,if_neg kj]
    exact iy k
  · intro k ki kj
    rw [paint_update f ny,if_neg kj,paint_update c nx,if_neg ki]
private lemma twin_first {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2)
    (choice : (∀ i, d (colorClass H c i) b < 2) ∨
      ∃ i j, i ≠ j ∧ d (colorClass H c i) b = 0 ∧ d (colorClass H c j) u = 0) :
    Fits (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  let M := H ⊔ edge b x ⊔ edge b y
  have dx : d M x = 1 := by
    unfold M
    rw [off_edge _ bx.symm xy,d_two _ bx (no_nbr hx b),hx]
  have dy : d M y = 1 := by
    have tt : d (H ⊔ edge b x) y = 0 := (off_edge H by'.symm xy.symm).trans hy
    unfold M
    rw [d_two _ by' (no_nbr tt b),tt]
  have du : d M u = 2 := by
    unfold M
    rw [off_edge _ ub uy,off_edge _ ub ux,hu]
  have nx : ¬ M.Adj u x := by
    simp [M,edge_adj,no_nbr hx u,ub,ux,uy]
  have ny : ¬ M.Adj u y := by
    simp [M,edge_adj,no_nbr hy u,ub,ux,uy]
  rcases choice with split | ⟨i,j,ne,ci,cj⟩
  · obtain ⟨f,hf,ix,iy,_⟩ := sprout hc bx by' xy hx hy (split 0) (split 1) (by simp)
    refine join_arms hf ux uy xy nx ny du.le dx.le dy.le ?_
    intro k r
    by_cases kz : k = 0
    · exact (d_pos xy.symm r.symm).ne' (iy k (by omega))
    · exact (d_pos xy r).ne' (ix k kz)
  · obtain ⟨f,hf,ix,_,off⟩ := sprout hc bx by' xy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ci)
    have uu : d (colorClass M f j) u = 0 := by
      rw [off j ne.symm ne.symm]
      exact cj
    have rs : ¬ (colorClass M f j).Reachable x y :=
      fun h => (d_pos xy h).ne' (ix j ne.symm)
    exact arms hf ux uy xy nx ny dx.le dy.le (i := j) (j := j)
      (uu.le.trans_lt (by decide)) (uu.le.trans_lt (by decide)) (fun _ => ⟨uu,rs⟩)
      (fun h => (d_pos ux h).ne' uu) (fun h => (d_pos uy h).ne' uu)
private lemma restore_twins {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2) (hb : d H b = 2)
    (choice : ∀ i, d (colorClass H c i) b ≠ 0 ∨ d (colorClass H c i) u ≠ 0) :
    Fits (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  have either (v : Fin n) (h : d H v = 2) :
      (∀ i, d (colorClass H c i) v < 2) ∨ ∃ i, d (colorClass H c i) v = 0 := by
    have s := split_d H c v
    by_cases h0 : d (colorClass H c 0) v = 0
    · exact Or.inr ⟨0,h0⟩
    by_cases h1 : d (colorClass H c 1) v = 0
    · exact Or.inr ⟨1,h1⟩
    left
    intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> omega
  rcases either b hb with hs|⟨i,hi⟩
  · exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inl hs)
  rcases either u hu with hs|⟨j,hj⟩
  · have eq : H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y =
        H ⊔ edge u x ⊔ edge u y ⊔ edge b x ⊔ edge b y := by ac_rfl
    rw [eq]
    exact twin_first hc ux uy xy bx by' ub.symm hx hy hb (Or.inl hs)
  have ne : i ≠ j := by
    rintro rfl
    exact (choice i).elim (fun h => h hi) (fun h => h hj)
  exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inr ⟨i,j,ne,hi,hj⟩)
/-- A monochromatic degree-two mark can be made bichromatic by recoloring
one incident edge whenever its other endpoint has room in the missing color. -/
private lemma locked {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {u : Fin n} (du : d H u = 2)
    (forced : ∀ f : Sym2 (Fin n) → Fin 2, IsLinearColoring H f → ∃ i, d (colorClass H f i) u = 0)
    {i : Fin 2} (empty : d (colorClass H c i) u = 0)
    {w : Fin n} (uw : H.Adj u w) :
    d (colorClass H c i) w = 2 ∧ 3 ≤ d H w := by
  obtain ⟨K,fresh,eq⟩ := pop uw
  have sub : K ≤ H := by rw [← eq]; exact le_sup_left
  have hsub (k : Fin 2) : colorClass K c k ≤ colorClass H c k := by
    intro a b e
    rw [paint_adj] at e ⊢
    exact ⟨sub e.1,e.2⟩
  have ku : d (colorClass K c i) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (hsub i) u).trans empty.le)
  have dk : d K u = 1 := by
    rw [← eq,d_one _ uw.ne fresh] at du
    omega
  have sat : 2 ≤ d (colorClass K c i) w := by
    by_contra! cap
    have sep : ¬ (colorClass K c i).Reachable u w :=
      fun r => (d_pos uw.ne r).ne' ku
    have hf := extend (restrict sub hc) fresh (ku.le.trans_lt (by decide)) cap sep
    have hh : IsLinearColoring H (Function.update c s(u,w) i) := by rw [← eq]; exact hf
    obtain ⟨j,hj⟩ := forced _ hh
    rw [← eq,paint_update c fresh] at hj
    split_ifs at hj with ji
    · subst j
      have no : ¬ (colorClass K c i).Adj u w := fun h => fresh (paint_adj.mp h).1
      rw [d_one _ uw.ne no] at hj
      omega
    · have s := split_d K c u
      rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨le_antisymm ((hc i).2 w) (sat.trans (d_mono (hsub i) w)),?_⟩
  rw [← eq,d_two _ uw.ne fresh]
  have := sat.trans (d_mono (colorClass_le K c i) w)
  omega

/-- A compatible coloring of a graph with two marked degree-two vertices
is one in which they are not both monochromatic in the same color. -/
private abbrev Compatible (G : SimpleGraph (Fin n)) (u v : Fin n) :=
  ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧
    ∀ i, d (colorClass G c i) u ≠ 0 ∨ d (colorClass G c i) v ≠ 0

/-- Necessary structure of a counterexample to compatibility. -/
private lemma stuck {G : SimpleGraph (Fin n)} {u v : Fin n} (du : d G u = 2) (dv : d G v = 2)
    (fit : Fits G) (bad : ¬ Compatible G u v) :
    ¬ G.Adj u v ∧ (∀ w, G.Adj u w ∨ G.Adj v w → 3 ≤ d G w) ∧
    ∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c →
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 := by
  have fail (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 := by
    by_contra! h
    refine bad ⟨c,hc,fun i => ?_⟩
    by_cases f : d (colorClass G c i) u = 0
    · exact Or.inr (h i f)
    · exact Or.inl f
  have all (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 ∧ 3 ≤ d G w := by
    obtain ⟨i,hu,hv⟩ := fail c hc
    refine ⟨i,hu,hv,fun w hw => ?_⟩
    rcases hw with h|h
    · exact locked hc du (fun f hf => (fail f hf).imp (fun _ a => a.1)) hu h
    · exact locked hc dv (fun f hf => (fail f hf).imp (fun _ a => a.2)) hv h
  obtain ⟨c,hc⟩ := fit
  obtain ⟨_,_,_,sat⟩ := all c hc
  refine ⟨fun e => ?_,fun w h => (sat w h).2, ?_⟩
  · have := (sat v (Or.inl e)).2
    omega
  · intro f hf
    obtain ⟨i,hu,hv,t⟩ := all f hf
    exact ⟨i,hu,hv,fun w h => (t w h).1⟩
private lemma extra {H K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (sub : H ≤ K)
    (hc : IsLinearColoring K c) {u : Fin n} (du : d H u = 2)
    {i : Fin 2} (empty : d (colorClass H c i) u = 0)
    {w : Fin n} (e : K.Adj u w) (f : ¬ H.Adj u w) :
    (colorClass K c i).Adj u w := by
  rw [paint_adj]
  refine ⟨e,?_⟩
  by_contra eq
  let j := c s(u,w)
  have ji : j ≠ i := eq
  have two : d (colorClass H c j) u = 2 := by
    have s := split_d H c u
    rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨h,g⟩|⟨h,g⟩ <;>
      rw [g] <;> rw [h] at empty <;> omega
  have ss : (colorClass H c j).neighborSet u ⊂ (colorClass K c j).neighborSet u := by
    refine Set.ssubset_iff_of_subset ?_ |>.mpr ⟨w,paint_adj.mpr ⟨e,rfl⟩,?_⟩
    · intro z hz
      exact paint_adj.mpr ⟨sub (paint_adj.mp hz).1,(paint_adj.mp hz).2⟩
    · exact fun h => f (paint_adj.mp h).1
  have lt : d (colorClass H c j) u < d (colorClass K c j) u :=
    Set.ncard_lt_ncard ss (Set.toFinite _)
  exact (lt.trans_le ((hc j).2 u)).ne two

private lemma triangle {G : SimpleGraph (Fin n)} {u v x : Fin n} (uv : G.Adj u v) (ux : G.Adj u x)
    (vx : G.Adj v x) : ¬ G.IsAcyclic := by
  intro ac
  have e1 : edge u x ≤ G := (edge_le_iff (G := G)).mpr (Or.inr ux)
  have e2 : edge v x ≤ G := (edge_le_iff (G := G)).mpr (Or.inr vx)
  have e3 : edge u v ≤ G := (edge_le_iff (G := G)).mpr (Or.inr uv)
  have h := isAcyclic_sup_fromEdgeSet_iff.mp (ac.anti (sup_le (sup_le e1 e2) e3))
  have r : (edge u x ⊔ edge v x).Reachable u v :=
    ((adjacent ux.ne).reachable.mono le_sup_left).trans
      ((adjacent vx.ne).symm.reachable.mono le_sup_right)
  have no : ¬ (edge u x ⊔ edge v x).Adj u v := by
    simp [edge_adj,uv.ne,ux.ne,vx.ne]
  exact (h.2 r).elim uv.ne no

/-- Shortcut test. If the direct edge uv preserves 2-degeneracy, adjoin
it together with the path uxv, using three of the four removed edges.
A forced common missing color would color all three triangle edges. -/
private lemma shortcut {H : SimpleGraph (Fin n)} {u v x : Fin n} (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (du : d H u = 2) (dv : d H v = 2) (dx : d H x = 0) (f : ¬ H.Adj u v)
    (mx : ∀ w, d H w ≤ 4) (ih : Smaller (H.edgeSet.ncard + 4))
    [DecidableRel (H ⊔ edge u v).Adj] (de : IsDegenerate (H ⊔ edge u v) 2) :
    Compatible H u v := by
  classical
  let M := H ⊔ edge u v
  let K := M ⊔ edge u x ⊔ edge v x
  have xm : d M x = 0 := (off_edge H ux.symm vx.symm).trans dx
  have a := no_nbr xm u
  have b : ¬ (M ⊔ edge u x).Adj v x := by simp [edge_adj, no_nbr xm v, uv.symm, vx]
  have xk : d K x = 2 := by
    unfold K
    rw [d_two _ vx b,d_two _ ux a,xm]
  have deg : IsDegenerate K 2 := by
    refine deg_promote de xk.le ?_
    intro p q px qx e
    simpa [K,M,edge_adj,px,qx] using e
  have maximum : K.maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro p
    rw [degree_eq_ncard]
    change d K p ≤ 4
    by_cases px : p = x
    · rw [px,xk]; decide
    unfold K
    by_cases pu : p = u
    · rw [pu,off_edge _ uv ux,d_one _ ux a]
      unfold M
      rw [d_one _ uv f,du]
    by_cases pv : p = v
    · rw [pv,d_one _ vx b,off_edge _ uv.symm vx]
      unfold M
      rw [d_two _ uv f,dv]
    rw [off_edge _ pv px,off_edge _ pu px]
    unfold M
    rw [off_edge _ pu pv]
    exact mx p
  have lt : K.edgeSet.ncard < H.edgeSet.ncard + 4 := by
    unfold K
    rw [count_edge _ vx b,count_edge _ ux a]
    unfold M
    rw [count_edge _ uv f]
    omega
  obtain ⟨c,hc⟩ := ih n K lt deg maximum
  have sub : H ≤ K := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have ex : K.Adj u x := (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent ux))))
  have ey : K.Adj v x := (sup_adj ..).mpr (Or.inr (adjacent vx))
  have ez : K.Adj u v := (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr
    (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent uv))))))
  refine ⟨c,restrict sub hc,fun i => ?_⟩
  by_contra! h
  exact triangle (extra sub hc du h.1 ez f) (extra sub hc du h.1 ex (no_nbr dx u))
    (extra sub hc dv h.2 ey (no_nbr dx v)) (hc i).1
/-- A smaller graph admits a two-linear coloring but has two specified
degree-two vertices u and v that always miss the same color. In that
color all their neighbors must be saturated. Inserting the edge uv
destroys 2-degeneracy, and the original local degree condition is retained
away from u and v. -/
private lemma residual {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v x y : Fin n} (g : H ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = G)
    (sub : H ≤ G) (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ w z, G.Adj w z → G.degree w ≤ 2 → G.degree w = 2 ∧ G.degree z = 4)
    (ih : Smaller (H.edgeSet.ncard + 4)) (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (hu : d H u = 2) (hv : d H v = 2) (hx : d H x = 0) (hy : d H y = 0)
    (bad : ¬ Compatible H u v) :
    IsDegenerate H 2 ∧ H.maxDegree ≤ 4 ∧ u ≠ v ∧ ¬ H.Adj u v ∧
    H.degree u = 2 ∧ H.degree v = 2 ∧
    (∀ w, H.Adj u w ∨ H.Adj v w → 3 ≤ H.degree w) ∧
    (∀ w z, H.Adj w z → w ≠ u → w ≠ v → H.degree w ≤ 2 →
      H.degree w = 2 ∧ H.degree z = 4) ∧
    (∀ dec : DecidableRel (H ⊔ edge u v).Adj,
      ¬ @IsDegenerate n (H ⊔ edge u v) dec 2) ∧
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c) ∧
    (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c → ∃ i,
      ((colorClass H c i).neighborSet u).ncard = 0 ∧
      ((colorClass H c i).neighborSet v).ncard = 0 ∧
      ∀ w, H.Adj u w ∨ H.Adj v w → ((colorClass H c i).neighborSet w).ncard = 2) := by
  have bound (w : Fin n) := (d_mono sub w).trans (bound_d G mx w)
  have mh : H.maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro w
    rw [degree_eq_ncard]
    exact bound w
  have dh := deg_sub sub deg
  have fit : Fits H := ih n H (by omega) dh mh
  obtain ⟨nonadj,high,colors⟩ := stuck hu hv fit bad
  refine ⟨dh,mh,uv,nonadj,(degree_eq_ncard H u).trans hu,(degree_eq_ncard H v).trans hv,
    fun w e => ?_,?_,?_,fit,colors⟩
  · rw [degree_eq_ncard]
    exact high w e
  · have same {w z : Fin n} (e : H.Adj w z) (wu : w ≠ u) (wv : w ≠ v) :
        G.degree w = H.degree w := by
      have wx : w ≠ x := by rintro rfl; exact no_nbr hx z e.symm
      have wy : w ≠ y := by rintro rfl; exact no_nbr hy z e.symm
      rw [degree_eq_ncard,degree_eq_ncard]
      change d G w = d H w
      rw [← g,off_edge _ wu wy,off_edge _ wu wx,off_edge _ wv wy,off_edge _ wv wx]
    intro w z e wu wv le
    have small : d H w ≤ 2 := (degree_eq_ncard H w).symm.le.trans le
    have zu : z ≠ u := by
      rintro rfl
      exact (by decide : ¬ 3 ≤ 2) ((high w (Or.inl e.symm)).trans small)
    have zv : z ≠ v := by
      rintro rfl
      exact (by decide : ¬ 3 ≤ 2) ((high w (Or.inr e.symm)).trans small)
    rw [← same e wu wv, ← same e.symm zu zv]
    exact critical w z (sub e) ((same e wu wv).le.trans le)
  · intro dec de
    let _ := dec
    exact bad (shortcut uv ux vx hu hv hx nonadj bound ih de)

-- Cubic contact descent by COBOL0825
-- Reinsert an isolated mark with one neighbor of degree two and one
-- of degree at most three. Any missing color of the restored mark
-- has EXACTLY its old graph, even if the other color joins components.
theorem lift_mark {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {u a w : Fin n} (ua : u ≠ a) (uw : u ≠ w) (aw : a ≠ w)
    (du : d K u = 0) (da : d K a ≤ 3) (dw : d K w = 2) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring (K ⊔ edge u a ⊔ edge u w) f ∧
      ∀ i, d (colorClass (K ⊔ edge u a ⊔ edge u w) f i) u = 0 →
        colorClass (K ⊔ edge u a ⊔ edge u w) f i = colorClass K c i := by
  have sum := split_d K c a
  obtain ⟨i,hi⟩ : ∃ i, d (colorClass K c i) a < 2 := by
    by_cases ok : d (colorClass K c 0) a < 2
    · exact ⟨0,ok⟩
    exact ⟨1, by omega⟩
  let M := K ⊔ edge u a
  let f := Function.update c s(u,a) i
  have fa := no_nbr du a
  have zero (j : Fin 2) : d (colorClass K c j) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le K c j) u).trans du.le)
  have step : IsLinearColoring M f :=
    extend hc (show ¬ K.Adj u a from fun h => fa h.symm) (by rw [zero]; decide) hi
      (fun h => (d_pos ua h).ne' (zero i))
  have fw : ¬ M.Adj u w := by
    have f0 : ¬ K.Adj u w := fun h => no_nbr du w h.symm
    simp [M,edge_adj,f0,ua,aw.symm]
  have one : d M u = 1 := by
    unfold M
    rw [d_one _ ua (fun h => fa h.symm),du]
  have two : d M w = 2 := (off_edge K uw.symm aw.symm).trans dw
  have sw := split_d M f w
  have su := split_d M f u
  obtain ⟨j,hj,sep⟩ : ∃ j, d (colorClass M f j) w < 2 ∧
      (d (colorClass M f j) w = 0 ∨ d (colorClass M f j) u = 0) := by
    by_cases ok : d (colorClass M f 0) w < 2 ∧
        (d (colorClass M f 0) w = 0 ∨ d (colorClass M f 0) u = 0)
    · exact ⟨0,ok⟩
    exact ⟨1, by omega⟩
  have sep' : ¬ (colorClass M f j).Reachable u w := by
    intro h
    exact sep.elim (d_pos uw.symm h.symm).ne' (d_pos uw h).ne'
  refine ⟨_,extend step fw (lt_of_le_of_lt (d_mono (colorClass_le M f j) u) (by omega))
    hj sep',?_⟩
  intro k hk
  change d (colorClass (M ⊔ edge u w) (Function.update f s(u,w) j) k) u = 0 at hk
  change colorClass (M ⊔ edge u w) (Function.update f s(u,w) j) k = _
  rw [paint_update f fw] at hk ⊢
  split_ifs at hk ⊢
  · exact False.elim ((d_pos uw ((adjacent uw).reachable.mono le_sup_right)).ne' hk)
  · unfold M f at hk ⊢
    rw [paint_update c (show ¬ K.Adj u a from fun h => fa h.symm)] at hk ⊢
    split_ifs at hk ⊢
    · exact False.elim ((d_pos ua ((adjacent ua).reachable.mono le_sup_right)).ne' hk)
    · rfl

-- A small replacement test. Two isolated vertices act as fresh twins.
private lemma new_arm (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {x u v : Fin n} (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v)
    (dx : d K x = 0) (du : d K u ≤ 3) (dv : d K v ≤ 3)
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    [DecidableRel (K ⊔ edge x u ⊔ edge x v).Adj] :
    let L := K ⊔ edge x u ⊔ edge x v
    IsDegenerate L 2 ∧ L.maxDegree ≤ 4 ∧ L.edgeSet.ncard = K.edgeSet.ncard + 2 ∧
    d L u = d K u + 1 ∧ d L v = d K v + 1 ∧ L.Adj x u ∧ L.Adj x v := by
  intro L
  have fu : ¬ K.Adj x u := fun h => no_nbr dx u h.symm
  have f0 : ¬ K.Adj x v := fun h => no_nbr dx v h.symm
  have fv : ¬ (K ⊔ edge x u).Adj x v := by simp [edge_adj, f0, uv.symm, xu]
  have ex : d L x = 2 := by
    unfold L
    rw [d_one _ xv fv,d_one _ xu fu,dx]
  have eu : d L u = d K u + 1 := by
    unfold L
    rw [off_edge _ xu.symm uv,d_two _ xu fu]
  have ev : d L v = d K v + 1 := by
    unfold L
    rw [d_two _ xv fv,off_edge _ xv.symm uv.symm]
  refine ⟨deg_promote deg ex.le ?_,?_,?_,eu,ev,?_,?_⟩
  · intro p q px qx e
    simpa [L,edge_adj,px,qx] using e
  · apply maxDegree_le_of_forall_degree_le
    intro t
    rw [degree_eq_ncard]
    change d L t ≤ 4
    by_cases tx : t = x
    · rw [tx,ex]; decide
    by_cases tu : t = u
    · rw [tu,eu]; omega
    by_cases tv : t = v
    · rw [tv,ev]; omega
    unfold L
    rw [off_edge _ tx tv,off_edge _ tx tu]
    exact bound_d K mx t
  · unfold L
    rw [count_edge _ xv fv,count_edge _ xu fu]
  · exact (sup_adj ..).mpr (Or.inl ((sup_adj ..).mpr (Or.inr (adjacent xu))))
  · exact (sup_adj ..).mpr (Or.inr (adjacent xv))

private lemma no_square {G : SimpleGraph (Fin n)} {x y w z : Fin n}
    (xy : x ≠ y) (wz : w ≠ z) (xw : G.Adj x w) (xz : G.Adj x z)
    (yw : G.Adj y w) (yz : G.Adj y z) (ac : G.IsAcyclic) : False := by
  have e1 : edge x w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr xw)
  have e2 : edge y w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr yw)
  have e3 : edge y z ≤ G := (edge_le_iff (G := G)).mpr (Or.inr yz)
  have e4 : edge x z ≤ G := (edge_le_iff (G := G)).mpr (Or.inr xz)
  have h := isAcyclic_sup_fromEdgeSet_iff.mp (ac.anti (sup_le (sup_le (sup_le e1 e2) e3) e4))
  have r : (edge x w ⊔ edge y w ⊔ edge y z).Reachable x z :=
    (((adjacent xw.ne).reachable.mono le_sup_left).trans
      ((adjacent yw.ne).symm.reachable.mono le_sup_right)).mono le_sup_left |>.trans
        ((adjacent yz.ne).reachable.mono le_sup_right)
  have no : ¬ (edge x w ⊔ edge y w ⊔ edge y z).Adj x z := by
    simp [edge_adj,xy,wz.symm,xw.ne,yz.ne.symm]
  exact (h.2 r).elim xz.ne no

theorem smaller_pair_compatible (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {x y w z : Fin n} (xy : x ≠ y) (wz : w ≠ z)
    (dx : d K x = 0) (dy : d K y = 0) (dw : d K w = 2) (dz : d K z = 2)
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    (ih : Smaller (K.edgeSet.ncard + 5)) : Compatible K w z := by
  classical
  have xw : x ≠ w := by rintro rfl; omega
  have xz : x ≠ z := by rintro rfl; omega
  have yw : y ≠ w := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  let L := K ⊔ edge x w ⊔ edge x z
  let N := L ⊔ edge y w ⊔ edge y z
  obtain ⟨dl,ml,sl,lw,lz,exw,exz⟩ := new_arm K xw xz wz dx (by omega) (by omega) deg mx
  have dyl : d L y = 0 := by
    unfold L
    rw [off_edge _ xy.symm yz,off_edge _ xy.symm yw,dy]
  have lw' : d L w ≤ 3 := by change d L w = _ at lw; omega
  have lz' : d L z ≤ 3 := by change d L z = _ at lz; omega
  obtain ⟨dn,mn,sn,_,_,eyw,eyz⟩ := new_arm L yw yz wz dyl lw' lz' dl ml
  change L.edgeSet.ncard = _ at sl
  change N.edgeSet.ncard = _ at sn
  obtain ⟨c,hc⟩ := ih n N (by omega) dn mn
  have sub : L ≤ N := le_sup_left.trans le_sup_left
  have sub' : K ≤ N := (le_sup_left.trans le_sup_left : K ≤ L).trans sub
  refine ⟨c,restrict sub' hc, fun i => ?_⟩
  by_contra! h
  exact no_square xy wz
    (extra sub' hc dw h.1 (sub exw.symm) (no_nbr dx w)).symm
    (extra sub' hc dz h.2 (sub exz.symm) (no_nbr dx z)).symm
    (extra sub' hc dw h.1 eyw.symm (no_nbr dy w)).symm
    (extra sub' hc dz h.2 eyz.symm (no_nbr dy z)).symm (hc i).1

private lemma other_contact {G : SimpleGraph (Fin n)} {u w : Fin n}
    (du : d G u = 2) (_uw : G.Adj u w) : ∃ a, G.Adj u a ∧ a ≠ w := by
  obtain ⟨a,b,ab,he⟩ := Set.ncard_eq_two.mp du
  have ha : G.Adj u a := show a ∈ G.neighborSet u by rw [he]; simp
  have hb : G.Adj u b := show b ∈ G.neighborSet u by rw [he]; simp
  by_cases aw : a = w
  · exact ⟨b,hb,by rw [← aw]; exact ab.symm⟩
  exact ⟨a,ha,aw⟩

-- Same-file continuation. A forced lock propagates through a cubic
-- neighbor with its polarity reversed. Two steps suffice.
private abbrev Polarity (G : SimpleGraph (Fin n)) (u v : Fin n) (k : ℕ) :=
  ∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c →
    ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = k

private lemma reverse_polarity {G : SimpleGraph (Fin n)} {u v : Fin n} {k : ℕ}
    (du : d G u = 2) (dv : d G v = 2) (kk : k = 0 ∨ k = 2)
    (pol : Polarity G u v k) : Polarity G v u k := by
  intro c hc
  obtain ⟨i,h,g⟩ := pol c hc
  rcases kk with rfl|rfl
  · exact ⟨i,g,h⟩
  have su := split_d G c u
  have sv := split_d G c v
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

private lemma propagate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (mx : G.maxDegree ≤ 4)
    {u v w : Fin n} {k : ℕ} (uv : u ≠ v)
    (du : d G u = 2) (dv : d G v = 2) (fit : Fits G)
    (pol : Polarity G u v k) (uw : G.Adj u w) (dw : d G w = 3) :
    ∃ K : SimpleGraph (Fin n),
      K.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ K ≤ G ∧
      d K u = 0 ∧ d K w = 2 ∧ d K v = 2 ∧ Polarity K w v (2-k) := by
  classical
  obtain ⟨c,hc⟩ := fit
  have force : ∀ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f →
      ∃ i, d (colorClass G f i) u = 0 := by
    intro f hf
    obtain ⟨i,a,_⟩ := pol f hf
    exact ⟨i,a⟩
  obtain ⟨a,ua,aw⟩ := other_contact du uw
  have va : v ≠ a := by
    obtain ⟨i,h,_⟩ := pol c hc
    have hi := (locked hc du force h ua).2
    rintro rfl
    omega
  have vw : v ≠ w := by rintro rfl; omega
  obtain ⟨K,_,_,eq,ku,ka,kw,sz,sub⟩ := strip ua uw aw
  have kv : d K v = 2 := by
    rwa [← eq,off_edge _ uv.symm vw,off_edge _ uv.symm va] at dv
  refine ⟨K,sz,sub,by omega,by omega,kv,?_⟩
  intro f hf
  have bound := bound_d G mx a
  obtain ⟨g,hg,off⟩ := lift_mark hf ua.ne uw.ne aw (by omega) (by omega) (by omega)
  rw [eq] at hg off
  obtain ⟨i,hu,hv⟩ := pol g hg
  have hw := (locked hg du force hu uw).1
  rw [off i hu] at hw hv
  have sw := split_d K f w
  have sv := split_d K f v
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

private lemma contact_bound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (mx : G.maxDegree ≤ 4) {u v w : Fin n} {k : ℕ}
    (du : d G u = 2) (fit : Fits G) (pol : Polarity G u v k)
    (uw : G.Adj u w) : d G w = 3 ∨ G.degree w = 4 := by
  obtain ⟨c,hc⟩ := fit
  obtain ⟨i,h,_⟩ := pol c hc
  have b := (locked hc du (fun f hf => (pol f hf).imp (fun _ h => h.1)) h uw).2
  have a := bound_d G mx w
  rw [degree_eq_ncard]
  change _ ∨ d G w = 4
  omega

-- Propagating one more time produces a forbidden same-color pair
-- in a graph small enough for the artificial twin test.
private lemma opposite_side (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (deg : IsDegenerate K 2) (mx : K.maxDegree ≤ 4)
    (ih : Smaller (K.edgeSet.ncard + 3)) {u v t : Fin n}
    (uv : u ≠ v) (du : d K u = 2) (dv : d K v = 2)
    (dt : d K t = 0) (pol : Polarity K u v 2) :
    ∀ w, K.Adj u w → K.degree w = 4 := by
  classical
  have fit := ih n K (by omega) deg mx
  intro w uw
  rcases contact_bound mx du fit pol uw with dw|four
  · obtain ⟨L,sz,sub,lu,lw,lv,p⟩ := propagate K mx uv du dv fit pol uw dw
    have lmx : L.maxDegree ≤ 4 := by
      apply maxDegree_le_of_forall_degree_le
      intro x
      rw [degree_eq_ncard]
      exact (d_mono sub x).trans (bound_d K mx x)
    have ut : u ≠ t := by rintro rfl; omega
    have wv : w ≠ v := by rintro rfl; omega
    have lt : d L t = 0 := Nat.eq_zero_of_le_zero ((d_mono sub t).trans dt.le)
    have small : Smaller (L.edgeSet.ncard + 5) := by
      rw [show L.edgeSet.ncard + 5 = K.edgeSet.ncard + 3 by omega]
      exact ih
    obtain ⟨c,hc,h⟩ := smaller_pair_compatible L ut wv lu lt lw lv (deg_sub sub deg) lmx small
    obtain ⟨i,hw,hv⟩ := p c hc
    exact ((h i).elim (fun e => e hw) (fun e => e hv)).elim
  · exact four

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n),
    (IsDegenerate G 2 ∧ G.maxDegree ≤ 4 ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        G.degree u = 2 ∧ G.degree v = 2 ∧
        (∀ w, G.Adj u w ∨ G.Adj v w → 3 ≤ G.degree w) ∧
        (∀ w z, G.Adj w z → w ≠ u → w ≠ v → G.degree w ≤ 2 →
          G.degree w = 2 ∧ G.degree z = 4) ∧
        (∀ dec : DecidableRel (G ⊔ edge u v).Adj,
          ¬ @IsDegenerate n (G ⊔ edge u v) dec 2) ∧
        (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c) ∧
        (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c → ∃ i,
          ((colorClass G c i).neighborSet u).ncard = 0 ∧
          ((colorClass G c i).neighborSet v).ncard = 0 ∧
          ∀ w, G.Adj u w ∨ G.Adj v w → ((colorClass G c i).neighborSet w).ncard = 2)) →
    (∀ w, G.Adj u w ∨ G.Adj v w → G.degree w = 4) → False

-- Opposite marks with only degree-four contacts in a strictly smaller graph.
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n),
    IsDegenerate G 2 → G.maxDegree ≤ 4 → u ≠ v →
    G.degree u = 2 → G.degree v = 2 →
    (∀ w, G.Adj u w ∨ G.Adj v w → G.degree w = 4) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c) →
    (∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c → ∃ i,
      ((colorClass G c i).neighborSet u).ncard = 0 ∧
      ((colorClass G c i).neighborSet v).ncard = 2) → False

lemma no_cubic (exclude : H2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ih : Smaller (G.edgeSet.ncard + 4)) {u v : Fin n} (uv : u ≠ v)
    (du : d G u = 2) (dv : d G v = 2) (pol : Polarity G u v 0) :
    ∀ w, G.Adj u w → G.degree w = 4 := by
  classical
  intro w uw
  have fit := ih n G (by omega) deg mx
  rcases contact_bound mx du fit pol uw with dw|four
  · obtain ⟨K,sz,sub,ku,kw,kv,p⟩ := propagate G mx uv du dv fit pol uw dw
    have km : K.maxDegree ≤ 4 := by
      apply maxDegree_le_of_forall_degree_le
      intro x
      rw [degree_eq_ncard]
      exact (d_mono sub x).trans (bound_d G mx x)
    have kd : IsDegenerate K 2 := deg_sub sub deg
    have wv : w ≠ v := by rintro rfl; omega
    have small : Smaller (K.edgeSet.ncard + 3) := by
      intro m M _ lt
      exact ih m M (by omega)
    have left := opposite_side K kd km small wv kw kv ku p
    have right := opposite_side K kd km small wv.symm kv kw ku
      (reverse_polarity kw kv (Or.inr rfl) p)
    exfalso
    exact exclude n K w v kd km wv ((degree_eq_ncard K w).trans kw)
      ((degree_eq_ncard K v).trans kv) (fun x h => h.elim (left x) (right x))
      (small n K (by omega) kd km) p
  · exact four

theorem main : H1 → H2 → OMA.R_arxiv_2007_06066_R1.H2 := by
  classical
  intro one two n G _ deg mx critical ih
  by_cases ne : ∃ v w, G.Adj v w
  · by_contra bad
    obtain ⟨u,x,y,ux,uy,xy,dx,dy⟩ := two_low G deg ne critical
    obtain ⟨M,v,_,_,g,vx,vy,vu,mu,mv,mx',my,sz,sub⟩ :=
      force_twin deg mx critical ih bad ux uy xy dx dy
    obtain ⟨H,_,_,m,hv',hx',hy',sz',sub'⟩ := strip vx vy xy
    have huv : u ≠ v := vu.symm
    have hu : d H u = 2 := by
      rwa [← m,off_edge _ huv uy.ne,off_edge _ huv ux.ne] at mu
    have hv : d H v = 2 := by omega
    have hx : d H x = 0 := by omega
    have hy : d H y = 0 := by omega
    have hh : H ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = G := by rw [m,g]
    have notFit : ¬ Compatible H u v := by
      rintro ⟨c,hc,h⟩
      apply bad
      rw [← hh]
      exact restore_twins hc vx.ne vy.ne xy ux.ne uy.ne huv hx hy hu hv
        (fun i => (h i).symm)
    have cut : H.edgeSet.ncard + 4 = G.edgeSet.ncard := by omega
    have small : Smaller (H.edgeSet.ncard + 4) := by rw [cut]; exact ih
    have stuckPair := residual hh (sub'.trans sub) deg mx critical small huv ux.ne vx.ne
      hu hv hx hy notFit

    have p : Polarity H u v 0 := by
      intro c hc
      obtain ⟨i,hm,hn,_⟩ := stuckPair.2.2.2.2.2.2.2.2.2.2 c hc
      exact ⟨i,hm,hn⟩
    have l := no_cubic two H stuckPair.1 stuckPair.2.1 small huv hu hv p
    have r := no_cubic two H stuckPair.1 stuckPair.2.1 small huv.symm hv hu
      (reverse_polarity hu hv (Or.inl rfl) p)
    exact one n H u v stuckPair (fun x h => h.elim (l x) (r x))
  · exact OMA.R_arxiv_2007_06066_R1.exists_isLinearColoring_of_edgeless G
      (fun v w e => ne ⟨v,w,e⟩)

end OMA.R_arxiv_2007_06066_R1_H2_R3
