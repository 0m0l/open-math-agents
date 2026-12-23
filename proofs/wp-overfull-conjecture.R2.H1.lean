import OMAReductions.R_wp_overfull_conjecture_R2
open SimpleGraph OMA.S_wp_overfull_conjecture
open scoped Classical
namespace Capacity
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph)
theorem endpoints (e : S.edgeSet) : ∃ f : Bool → S.verts,
    Function.Injective f ∧ ∀ i, (f i).val ∈ e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : S.Adj x y := he
    let f : Bool → S.verts := fun i => if i then ⟨x,h.fst_mem⟩ else ⟨y,h.snd_mem⟩
    refine ⟨f,?_,?_⟩
    · intro i j hij
      have hh := congrArg Subtype.val hij
      have hn : x ≠ y := h.adj_sub.ne
      cases i <;> cases j <;> simp_all [f,Ne.symm hn]
    · intro i
      cases i <;> simp [f]

theorem bound {n : ℕ} (C : G.lineGraph.Coloring (Fin n)) (i : Fin n) :
    Nat.card {e : S.edgeSet // C ⟨e.val,S.edgeSet_subset e.property⟩ = i} ≤ S.verts.ncard/2 := by
  let T := {e : S.edgeSet // C ⟨e.val,S.edgeSet_subset e.property⟩ = i}
  choose f inj mem using endpoints S
  let F : T × Bool → S.verts := fun p => f p.1.val p.2
  have hi : Function.Injective F := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    change f a.val x = f b.val y at h
    have hab : a = b := by
      by_contra hn
      have hh := mem a.val x
      rw [h] at hh
      apply C.valid (v := ⟨a.val.val,S.edgeSet_subset a.val.property⟩)
        (w := ⟨b.val.val,S.edgeSet_subset b.val.property⟩) _ (a.property.trans b.property.symm)
      exact lineGraph_adj_iff_exists.mpr ⟨fun e => hn (Subtype.ext (Subtype.ext (congrArg (fun z : G.edgeSet => z.val) e))),
        _,hh,mem b.val y⟩
    subst b
    rw [inj a.val h]
  have h := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at h
  exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr h

theorem capacity {n : ℕ} (C : G.lineGraph.Coloring (Fin n)) :
    S.edgeSet.ncard ≤ n * (S.verts.ncard/2) := by
  let c : S.edgeSet → Fin n := fun e => C ⟨e.val,S.edgeSet_subset e.property⟩
  letI := Fintype.ofFinite S.edgeSet
  have hc : Fintype.card S.edgeSet = ∑ i : Fin n, Fintype.card {e // c e = i} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv c).symm
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,hc]
  calc
    _ ≤ ∑ _i : Fin n, S.verts.ncard/2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Nat.card_eq_fintype_card]
      exact bound S C i
    _ = _ := by simp

theorem lower [DecidableRel G.Adj] (ho : IsOverfull S) (he : subMaxDegree S = G.maxDegree) :
    (G.maxDegree : ℕ∞) < G.lineGraph.chromaticNumber := by
  by_contra! h
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp h
  unfold IsOverfull at ho
  rw [he] at ho
  exact (not_lt_of_ge (capacity S C)) ho

theorem edge_bound [DecidableRel G.Adj] (h : G.maxDegree = 2) :
    Fintype.card G.edgeSet ≤ Fintype.card V := by
  have hh : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := by
    exact Finset.sum_le_sum fun v _ => (G.degree_le_maxDegree v).trans h.le
  rw [G.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card] at hh
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  omega

theorem two [DecidableRel G.Adj] (h : G.maxDegree = 2) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  classical
  by_contra! hh
  have hs : ({a,b,c} : Finset V) ⊆ G.neighborFinset v := by
    simp [Finset.insert_subset_iff, ha,hb,hc]
  have ht := (Finset.card_le_card hs).trans (show (G.neighborFinset v).card ≤ 2 by
    rw [card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree v).trans h.le)
  simp [hab,hh.1.symm,hh.2.symm] at ht
theorem greedy {W : Type} [Fintype W] (H : SimpleGraph W) (n : ℕ)
    (miss : ∀ (v : W) (f : W → Fin n), ∃ i, ∀ w, H.Adj v w → i ≠ f w)
    (hn : 0 < n) : H.Colorable n := by
  classical
  have aux (s : Finset W) : ∃ f : W → Fin n, ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → f a ≠ f b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hn⟩,by simp⟩
    | @insert v s _ ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨i,hi⟩ := miss v f
      refine ⟨fun w => if w = v then i else f w,?_⟩
      intro a ha b hb hab
      dsimp only
      split_ifs with h1 h2 h3
      · exact (hab.ne (h1.trans h2.symm)).elim
      · subst a; exact hi b hab
      · subst b; exact (hi a hab.symm).symm
      · exact hf a ((Finset.mem_insert.mp ha).resolve_left h1) b
          ((Finset.mem_insert.mp hb).resolve_left h3) hab
  obtain ⟨f,hf⟩ := aux Finset.univ
  exact ⟨Coloring.mk f (fun {a b} h => hf a (Finset.mem_univ _) b (Finset.mem_univ _) h)⟩

theorem three [DecidableRel G.Adj] (h : G.maxDegree = 2) : G.lineGraph.Colorable 3 := by
  apply greedy _ _ _ (by decide)
  rintro ⟨e,he⟩ f
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    have single (v w : V) (hv : G.Adj v w) :
        ∃ i : Fin 3, ∀ d : G.edgeSet, v ∈ d.val → d.val ≠ s(v,w) → f d = i := by
      by_cases hex : ∃ d : G.edgeSet, v ∈ d.val ∧ d.val ≠ s(v,w)
      · obtain ⟨d,hd,nd⟩ := hex
        obtain ⟨a,ha⟩ := Sym2.mem_iff_exists.mp hd
        have ea := d.property
        rw [ha] at ea
        refine ⟨f d,?_⟩
        intro b hb nb
        obtain ⟨c,hc⟩ := Sym2.mem_iff_exists.mp hb
        have ec := b.property
        rw [hc] at ec
        have eq := two h hv (show G.Adj v a from ea) (show G.Adj v c from ec)
          (by rintro rfl; exact nd ha)
        rcases eq with rfl|rfl
        · exact (nb hc).elim
        · exact congrArg f (Subtype.ext (hc.trans ha.symm))
      · exact ⟨0,fun d hd nd => (hex ⟨d,hd,nd⟩).elim⟩
    obtain ⟨i,hi⟩ := single x y hxy
    obtain ⟨j,hj⟩ := single y x hxy.symm
    have avail : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
    obtain ⟨k,ki,kj⟩ := avail i j
    refine ⟨k,?_⟩
    intro d hd
    obtain ⟨hn,v,hv,hdv⟩ := lineGraph_adj_iff_exists.mp hd
    have ne : d.val ≠ s(x,y) := fun h => hn (Subtype.ext h.symm)
    change v ∈ s(x,y) at hv
    simp at hv
    rcases hv with hv|hv <;> subst v
    · rw [hi d hdv ne]; exact ki
    · rw [hj d hdv (by rw [show s(y,x) = s(x,y) by simp]; exact ne)]; exact kj
theorem neighbor [DecidableRel G.Adj] (h : G.maxDegree = 2)
    (v : V) (hv : v ∈ S.verts) (hs : 2 ≤ (S.neighborSet v).ncard) :
    subMaxDegree S = 2 := by
  unfold subMaxDegree
  apply le_antisymm
  · refine S.coe.maxDegree_le_of_forall_degree_le 2 ?_
    intro u
    rw [Subgraph.coe_degree]
    exact (S.degree_le _).trans ((G.degree_le_maxDegree _).trans h.le)
  · apply le_trans _ (S.coe.degree_le_maxDegree ⟨v,hv⟩)
    rw [Subgraph.coe_degree]
    rw [Set.ncard_eq_toFinset_card', Subgraph.finset_card_neighborSet_eq_degree] at hs
    exact hs

theorem triangle [DecidableRel G.Adj] (h : G.maxDegree = 2)
    {x y z : V} (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x) :
    ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  classical
  let T : Set V := {x,y,z}
  let U := (⊤ : G.Subgraph).induce T
  have hx : x ∈ T := by simp [T]
  have hy : y ∈ T := by simp [T]
  have hz : z ∈ T := by simp [T]
  have ha : U.Adj x y := ⟨hx,hy,a⟩
  have hb : U.Adj y z := ⟨hy,hz,b⟩
  have hc : U.Adj z x := ⟨hz,hx,c⟩
  have hm : subMaxDegree U = 2 := by
    apply neighbor U h x hx
    have hs : ({y,z} : Set V) ⊆ U.neighborSet x := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|hw
      · exact ha
      · rw [Set.mem_singleton_iff.mp hw]; exact hc.symm
    have hh := Set.ncard_le_ncard hs
    simpa [b.ne] using hh
  refine ⟨U,?_,hm.trans h.symm⟩
  have ht : U.verts.ncard = 3 := by
    change T.ncard = _
    simp [T,a.ne,b.ne,c.ne.symm]
  have hed : ({s(x,y),s(y,z),s(z,x)} : Set (Sym2 V)) ⊆ U.edgeSet := by
    intro e he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  unfold IsOverfull
  rw [hm,ht]
  have hh := Set.ncard_le_ncard hed
  simp [a.ne,b.ne,c.ne,a.ne.symm,b.ne.symm,c.ne.symm] at hh
  omega

theorem four {W : Type} [Fintype W] (H : SimpleGraph W) (hn : Fintype.card W ≤ 4)
    (ht : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → False) : H.Colorable 2 := by
  classical
  by_cases hex : ∃ v a b, H.Adj v a ∧ H.Adj v b ∧ a ≠ b
  · obtain ⟨v,a,b,ha,hb,hab⟩ := hex
    by_cases h3 : ∃ c, H.Adj v c ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c,hc,hca,hcb⟩ := h3
      have all : ∀ w, w ≠ v → H.Adj v w := by
        intro w hw
        by_contra h
        have wa : w ≠ a := by rintro rfl; contradiction
        have wb : w ≠ b := by rintro rfl; contradiction
        have wc : w ≠ c := by rintro rfl; contradiction
        have hh := Finset.card_le_univ ({w,v,c,a,b} : Finset W)
        simp [hw,wa,wb,wc,ha.ne,hb.ne,hc.ne,hca,hcb,hab] at hh
        omega
      refine ⟨Coloring.mk (fun w => if w = v then (0 : Fin 2) else 1) ?_⟩
      intro x y h
      split_ifs with hx hy hz
      · exact (h.ne (hx.trans hy.symm)).elim
      · decide
      · decide
      · exact (ht v x y (all x hx) h (all y hz).symm).elim
    refine ⟨Coloring.mk (fun w => if H.Adj v w then (0 : Fin 2) else 1) ?_⟩
    intro x y h
    split_ifs with hx hy hz
    · exact (ht v x y hx h hy.symm).elim
    · decide
    · decide
    · have nx : x ≠ v := by rintro rfl; contradiction
      have ny : y ≠ v := by rintro rfl; exact hx h.symm
      have xa : x ≠ a := by rintro rfl; contradiction
      have xb : x ≠ b := by rintro rfl; contradiction
      have ya : y ≠ a := by rintro rfl; contradiction
      have yb : y ≠ b := by rintro rfl; contradiction
      have hh := Finset.card_le_univ ({x,y,v,a,b} : Finset W)
      simp [h.ne,nx,ny,xa,xb,ya,yb,ha.ne,hb.ne,hab] at hh
      omega
  apply greedy _ _ _ (by decide)
  intro v f
  by_contra! h
  obtain ⟨a,ha,ea⟩ := h 0
  obtain ⟨b,hb,eb⟩ := h 1
  exact hex ⟨v,a,b,ha,hb,by rintro rfl; exact (by decide : (0 : Fin 2) ≠ 1) (ea.trans eb.symm)⟩
theorem fromLine [DecidableRel G.Adj] (h : G.maxDegree = 2)
    (e d t : G.edgeSet) (ed : G.lineGraph.Adj e d) (dt : G.lineGraph.Adj d t)
    (te : G.lineGraph.Adj t e) :
    ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  obtain ⟨ned,v,ev,dv⟩ := lineGraph_adj_iff_exists.mp ed
  obtain ⟨ndt,w,dw,tw⟩ := lineGraph_adj_iff_exists.mp dt
  obtain ⟨nte,u,tu,eu⟩ := lineGraph_adj_iff_exists.mp te
  obtain ⟨a,ea⟩ := Sym2.mem_iff_exists.mp ev
  obtain ⟨b,db⟩ := Sym2.mem_iff_exists.mp dv
  have ha := e.property
  have hb := d.property
  rw [ea] at ha eu
  rw [db] at hb dw
  have hab : a ≠ b := by rintro rfl; exact ned (Subtype.ext (ea.trans db.symm))
  have tv : v ∉ t.val := by
    intro ht
    obtain ⟨c,tc⟩ := Sym2.mem_iff_exists.mp ht
    have hc := t.property
    rw [tc] at hc
    rcases two h (show G.Adj v a from ha) (show G.Adj v b from hb)
      (show G.Adj v c from hc) hab with rfl|rfl
    · exact nte (Subtype.ext (tc.trans ea.symm))
    · exact ndt (Subtype.ext (db.trans tc.symm))
  simp at eu dw
  have ua : u = a := eu.resolve_left (by rintro rfl; contradiction)
  have wb : w = b := dw.resolve_left (by rintro rfl; contradiction)
  subst u w
  obtain ⟨c,tc⟩ := Sym2.mem_iff_exists.mp tu
  rw [tc] at tw
  simp at tw
  have bc : b = c := tw.resolve_left hab.symm
  subst c
  have hc := t.property
  rw [tc] at hc
  exact triangle h (show G.Adj v a from ha) (show G.Adj a b from hc) (show G.Adj v b from hb).symm

end Capacity
theorem OMA.solution : OMA.R_wp_overfull_conjecture_R2.H1 := by
  intro V inst G dec hn hd he
  have h : G.maxDegree = 2 := by omega
  have hE := Capacity.edge_bound h
  constructor
  · intro hc
    by_cases small : Fintype.card G.edgeSet ≤ 4
    · by_contra no
      have c2 := Capacity.four G.lineGraph small (fun e d t ed dt te =>
        no (Capacity.fromLine h e d t ed dt te))
      have hh := chromaticNumber_le_iff_colorable.mpr c2
      unfold IsClassTwo at hc
      rw [hc,h,Nat.cast_le] at hh
      omega
    · haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
      have hm : subMaxDegree (⊤ : G.Subgraph) = 2 := by
        apply Capacity.neighbor _ h v (by simp)
        rw [Subgraph.neighborSet_top, Set.ncard_eq_toFinset_card', Set.toFinset_card,
            card_neighborSet_eq_degree, ← hv,h]
      refine ⟨⊤,?_,hm.trans h.symm⟩
      unfold IsOverfull
      rw [hm,Subgraph.edgeSet_top,Subgraph.verts_top,Set.ncard_univ,Nat.card_eq_fintype_card,
        Set.ncard_eq_toFinset_card', Set.toFinset_card]
      omega
  · rintro ⟨U,ho,hu⟩
    have low := Capacity.lower U ho hu
    unfold IsClassTwo
    apply le_antisymm
    · rw [h]
      exact chromaticNumber_le_iff_colorable.mpr (Capacity.three h)
    · rw [Nat.cast_add_one]
      exact Order.add_one_le_of_lt low
