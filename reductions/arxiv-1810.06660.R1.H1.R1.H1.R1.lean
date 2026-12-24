import OMAReductions.R_arxiv_1810_06660_R1_H1_R1

/-!
A regular graph of order 2h and degree at least h has a perfect matching, by Tutte's theorem and a lower bound on the size of every component after vertex deletion. Iterating leaves a regular spanning graph at the critical odd degree 2⌈n/4⌉−1. Every coloring of a reachable residual extends with one new color per deletion. The remaining choice is to find a colorable residual in the given graph. No strong regularity is assumed of the residual.

Credit: @ordinarybob
-/
namespace OMA.R_arxiv_1810_06660_R1_H1_R1_H1_R1
open Finset SimpleGraph
private theorem component_size {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : ∀ v, h ≤ G.degree v) (u : Set (Fin n))
    (C : (((⊤ : G.Subgraph).deleteVerts u).coe).ConnectedComponent) :
    h+1 ≤ u.ncard+C.supp.ncard := by
  classical
  let E := (⊤ : G.Subgraph).deleteVerts u
  obtain ⟨v,hv⟩ := C.nonempty_supp
  let A := C.supp.toFinset.image (fun x : E.verts => (x:Fin n))
  have sizeA : A.card=C.supp.ncard := by
    rw [show A.card=C.supp.toFinset.card from card_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_eq_toFinset_card' C.supp).symm
  have N : insert (v:Fin n) (G.neighborFinset v) ⊆ u.toFinset ∪ A := by
    intro y hy
    rcases mem_insert.mp hy with e|e
    · subst y;apply mem_union_right;exact mem_image.mpr ⟨v,Set.mem_toFinset.mpr hv,rfl⟩
    · by_cases yu : y∈u
      · exact mem_union_left _ (Set.mem_toFinset.mpr yu)
      · have yw : y∈E.verts := by simp [E,yu]
        let y' : E.verts := ⟨y,yw⟩
        have vw : (v:Fin n)∉u := v.prop.2
        have a : E.coe.Adj v y' := by
          change E.Adj v y
          rw [show E=(⊤ : G.Subgraph).deleteVerts u from rfl,Subgraph.deleteVerts_adj]
          exact ⟨Set.mem_univ _,vw,Set.mem_univ _,yu,(G.mem_neighborFinset _ _).mp e⟩
        apply mem_union_right
        exact mem_image.mpr ⟨y',Set.mem_toFinset.mpr ((C.mem_supp_congr_adj a).mp hv),rfl⟩
  have sz := (card_le_card N).trans (card_union_le _ _)
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self _),G.card_neighborFinset_eq_degree,
    sizeA,←Set.ncard_eq_toFinset_card'] at sz
  have := deg v
  omega

/-- The sharp elementary minimum-degree sufficient condition for a perfect
matching in an even graph follows from Tutte's component count. -/
theorem dense_matching {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : n=2*h) (deg : ∀ v, h ≤ G.degree v) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply (SimpleGraph.tutte (G:=G)).mpr
  intro u vv
  let E := (⊤ : G.Subgraph).deleteVerts u
  let H := E.coe
  let s := u.ncard
  let O := H.oddComponents.toFinset
  let c := O.card
  have bad : s < c := by
    change u.ncard < H.oddComponents.ncard at vv
    change u.ncard < H.oddComponents.toFinset.card
    simpa only [←Set.ncard_eq_toFinset_card'] using vv
  have total : Fintype.card E.verts + s=n := by
    change Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts+u.ncard=n
    rw [Set.fintypeCard_eq_ncard,Subgraph.deleteVerts_verts,Subgraph.verts_top,show (Set.univ \ u)=uᶜ from by ext x; simp,Set.ncard_compl_add_ncard,Nat.card_fin]
  have sumsize : (∑ C ∈ O, C.supp.ncard) ≤ Fintype.card E.verts := by
    have inj : ∀ C ∈ O, ∀ D ∈ O, C≠D → Disjoint C.supp.toFinset D.supp.toFinset :=
      fun C _ D _ neq => Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ neq)
    have cnt := Finset.card_biUnion (s:=O) (t:=fun C => C.supp.toFinset) inj
    have sz := Finset.card_le_univ (O.biUnion (fun C => C.supp.toFinset))
    rw [cnt] at sz;simpa only [←Set.ncard_eq_toFinset_card'] using sz
  have ctotal : c ≤ Fintype.card E.verts := by
    calc
      _ = ∑ _ ∈ O, 1 := by simp [c]
      _ ≤ ∑ C ∈ O,C.supp.ncard := sum_le_sum (fun C _ => ((Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp))
      _ ≤ _ := sumsize
  have lt : s < h := by omega
  have avg : c*(h+1-s) ≤ ∑ C ∈ O,C.supp.ncard := by
    calc
      _ = ∑ _ ∈ O,(h+1-s) := by simp [c]
      _ ≤ _ := by
        apply sum_le_sum
        intro C _
        have v := component_size G deg u C
        change h+1 ≤ s+C.supp.ncard at v;omega
  have incr : s+2 ≤ c := by
    by_contra! no
    have ce : c=s+1 := by omega
    have parity := SimpleGraph.odd_ncard_oddComponents (G:=H)
    have eqC : H.oddComponents.ncard=c := Set.ncard_eq_toFinset_card' H.oddComponents
    rw [eqC,Nat.card_eq_fintype_card] at parity
    by_cases even : Even s
    · obtain ⟨a,ha⟩ := even
      have oddc : Odd c := ⟨a,by omega⟩
      obtain ⟨b,hb⟩ := parity.mp oddc;omega
    · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp even
      have oddw : Odd (Fintype.card E.verts) := ⟨h-a-1,by omega⟩
      obtain ⟨b,hb⟩ := parity.mpr oddw;omega
  let v := h-s
  have vs : s+v=h := by dsimp [v];omega
  have eq : h+1-s=v+1 := by omega
  have z := (Nat.mul_le_mul_right (v+1) incr).trans (eq ▸ avg.trans sumsize)
  nlinarith only [z,total,order,vs,Nat.zero_le (s*v)]


private theorem remove_degree {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree k) (M : G.Subgraph) (perf : M.IsPerfectMatching) :
    letI : DecidableRel (G \ M.spanningCoe).Adj := Classical.decRel _
    (G \ M.spanningCoe).IsRegularOfDegree (k-1) := by
  classical
  intro v
  let R := M.spanningCoe
  have one : (R.neighborFinset v).card=1 := by
    obtain ⟨w,hw,uniq⟩ := Subgraph.isPerfectMatching_iff.mp perf v
    apply Finset.card_eq_one.mpr
    refine ⟨w,?_⟩
    ext z
    simp only [mem_neighborFinset,Finset.mem_singleton]
    exact ⟨fun a => uniq z a,fun e => e ▸ hw⟩
  have inc : R.neighborFinset v ⊆ G.neighborFinset v := by
    intro x ax
    exact (G.mem_neighborFinset v x).mpr (M.spanningCoe_le ((R.mem_neighborFinset v x).mp ax))
  rw [←card_neighborFinset_eq_degree,neighborFinset_sdiff,Finset.card_sdiff_of_subset inc,one,G.card_neighborFinset_eq_degree,reg v]

/-- Give the removed matching a fresh color. -/
theorem restore_color {n t : ℕ} (G : SimpleGraph (Fin n)) (M : G.Subgraph)
    (perf : M.IsPerfectMatching) (col : (G \ M.spanningCoe).lineGraph.Colorable t) :
    G.lineGraph.Colorable (t+1) := by
  classical
  let H := G \ M.spanningCoe
  obtain ⟨c⟩ := col
  let f (e : G.edgeSet) : Fin (t+1) :=
    if he : e.val∈H.edgeSet then (c ⟨e.val,he⟩).castSucc else Fin.last t
  refine ⟨Coloring.mk f ?_⟩
  intro a b ab
  obtain ⟨ne,v,va,vb⟩ := lineGraph_adj_iff_exists.mp ab
  by_cases ha : a.val∈H.edgeSet <;> by_cases hb : b.val∈H.edgeSet
  · have aa : H.lineGraph.Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩ :=
      lineGraph_adj_iff_exists.mpr ⟨fun e => ne (Subtype.ext (congrArg (fun w : H.edgeSet => w.val) e)),v,va,vb⟩
    simp only [f,dif_pos ha,dif_pos hb]
    exact (Fin.castSucc_injective _).ne (c.valid aa)
  · simp [f,ha,hb,Fin.castSucc_ne_last]
  · simp [f,ha,hb,Ne.symm (Fin.castSucc_ne_last _)]
  · have ma : a.val ∈ M.spanningCoe.edgeSet := by
      by_contra h;exact ha (by rw [show H=G \ M.spanningCoe from rfl,edgeSet_sdiff];exact ⟨a.prop,h⟩)
    have mb : b.val ∈ M.spanningCoe.edgeSet := by
      by_contra h;exact hb (by rw [show H=G \ M.spanningCoe from rfl,edgeSet_sdiff];exact ⟨b.prop,h⟩)
    obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp va
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp vb
    rw [hx] at ma;rw [hy] at mb
    have eq := (Subgraph.isPerfectMatching_iff.mp perf v).unique
      (M.spanningCoe.mem_edgeSet.mp ma) (M.spanningCoe.mem_edgeSet.mp mb)
    exact (ne (Subtype.ext (hx.trans ((eq ▸ rfl : s(v,x)=s(v,y)).trans hy.symm)))).elim


/-- A chain of deletions of spanning perfect matchings. All graphs retain
the original vertex set, and the matchings in different rounds are disjoint. -/
private inductive Removes {V : Type*} : ℕ → SimpleGraph V → SimpleGraph V → Prop
  | stop (G : SimpleGraph V) : Removes 0 G G
  | step {d : ℕ} {G F : SimpleGraph V} (M : G.Subgraph) (p : M.IsPerfectMatching)
      (tail : Removes d (G \ M.spanningCoe) F) : Removes (d+1) G F

/-- Zero matching deletions retain the original graph. -/
theorem deletion_zero {n : ℕ} {G F : SimpleGraph (Fin n)} : Removes 0 G F ↔ G=F := by
  constructor
  · intro z;cases z;rfl
  · rintro rfl;exact .stop G

/-- A nonempty chain consists precisely of one perfect matching followed
by the remaining deletions on its edge complement. -/
theorem deletion_succ {n d : ℕ} {G F : SimpleGraph (Fin n)} : Removes (d+1) G F ↔
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ Removes d (G \ M.spanningCoe) F := by
  constructor
  · intro z;cases z with | step M p tail => exact ⟨M,p,tail⟩
  · rintro ⟨M,p,tail⟩;exact .step M p tail

/-- A coloring of the last graph extends, with one new color per deleted matching. -/
theorem restore_chain {n d r : ℕ} {G H : SimpleGraph (Fin n)}
    (chain : Removes d G H) (c : H.lineGraph.Colorable r) : G.lineGraph.Colorable (r+d) := by
  induction chain with
  | stop => exact c
  | step M p _ ih => exact restore_color _ M p (ih c)
/-- At every degree down to r one can remove enough disjoint perfect matchings
to leave a regular spanning subgraph. Any r-edge-coloring of that subgraph
extends to a coloring at the original degree. -/
theorem peel {n h r d : ℕ} (order : n=2*h) (threshold : h≤r+1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree (r+d)) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj, H≤G ∧ H.IsRegularOfDegree r ∧
      Removes d G H := by
  classical
  induction d generalizing G with
  | zero => exact ⟨G,inferInstance,le_rfl,reg,.stop G⟩
  | succ d ih =>
    obtain ⟨M,p⟩ := dense_matching G order (fun v => by rw [reg v];omega)
    let H := G \ M.spanningCoe
    letI : DecidableRel H.Adj := Classical.decRel _
    have dec : H.IsRegularOfDegree (r+d) := by
      have z := remove_degree G reg M p
      simpa only [Nat.add_succ,Nat.succ_sub_one] using z
    obtain ⟨F,di,leF,rF,extend⟩ := ih H dec
    exact ⟨F,di,leF.trans (sdiff_le),rF,.step M p extend⟩


/-- At the critical odd degree, at least one residual reached by disjoint
perfect matching deletions has a coloring at its remaining degree. -/
private def core {n : ℕ} (G : SimpleGraph (Fin n)) (k r : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin n), Removes (k-r) G H ∧ H.lineGraph.Colorable r

/-- Every counterexample gives a regular counterexample at the prescribed
residual degree, on exactly the same vertices. -/
theorem residual_obstruction {n h r d : ℕ} (order : n=2*h) (threshold : h≤r+1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree (r+d))
    (bad : ¬G.lineGraph.Colorable (r+d)) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj, H≤G ∧ H.IsRegularOfDegree r ∧
      Removes d G H ∧ ¬H.lineGraph.Colorable r := by
  obtain ⟨H,di,sub,regH,chain⟩ := peel order threshold G reg
  exact ⟨H,di,sub,regH,chain,fun c => bad (restore_chain chain c)⟩

/-- For order 4m, select deletions ending at degree 2m-1. This requires
at least one deletion even when the starting degree is exactly half the order. -/
def H1 : Prop := ∀ (m k ℓ μ : ℕ) (G : SimpleGraph (Fin (4*m))) [DecidableRel G.Adj],
  G.IsSRGWith (4*m) k ℓ μ → 4≤k → k<4*m-1 → 1≤μ → μ<k → 2*m≤k → G.Connected →
    core G k (2*m-1)

/-- For order 4m+2 the critical valency is 2m+1. Starting graphs at that
valency themselves have to be colored. All higher valencies allow deletions. -/
def H2 : Prop := ∀ (m k ℓ μ : ℕ) (G : SimpleGraph (Fin (4*m+2))) [DecidableRel G.Adj],
  G.IsSRGWith (4*m+2) k ℓ μ → 4≤k → k<4*m+2-1 → 1≤μ → μ<k → 2*m+1≤k → G.Connected →
    core G k (2*m+1)

private theorem finish_core {n k r : ℕ} (G : SimpleGraph (Fin n)) (le : r≤k)
    (sol : core G k r) : G.lineGraph.Colorable k := by
  obtain ⟨H,chain,c⟩ := sol
  have v := restore_chain chain c
  simpa only [show r+(k-r)=k by omega] using v

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1_H1_R1.H1 := by
  intro a b n k ℓ μ G di reg low high pos prim dense conn even
  apply (OMA.R_arxiv_1810_06660_R1.lineGraph_chromaticNumber_eq_iff_colorable G reg.regular (by omega)).mpr
  obtain ⟨h,order⟩ := even
  rcases Nat.mod_two_eq_zero_or_one h with z|z
  · have rep : n=4*(h/2) := by omega
    clear order
    subst n
    exact finish_core G (by omega : 2*(h/2)-1≤k) (a _ _ _ _ G reg low high pos prim (by omega) conn)
  · have rep : n=4*(h/2)+2 := by omega
    clear order
    subst n
    exact finish_core G (by omega : 2*(h/2)+1≤k) (b _ _ _ _ G reg low high pos prim (by omega) conn)

end OMA.R_arxiv_1810_06660_R1_H1_R1_H1_R1

