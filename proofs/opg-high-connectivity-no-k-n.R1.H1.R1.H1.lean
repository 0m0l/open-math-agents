import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H1_R1

-- Step opg-high-connectivity-no-k-n.R1.H1.R1.H1
-- Credit: @drdedge
/-! Minimise the number of ordinary vertices, keeping at most two adjacent connected
bags as exceptional vertices. Merging the bags forces a triangle. Each component
outside this triangle must meet all three corners by the same minimality. -/

namespace OMA.DiracBags
open SimpleGraph S_opg_high_connectivity_no_k_n
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Hits (x : V) (A : Set V) := ∃ y ∈ A, G.Adj x y

def Join (A B : Set V) := ∃ x ∈ A, Hits G x B

omit [Fintype V] in
lemma flip {A B : Set V} : Join G A B → Join G B A := by
  rintro ⟨x,hx,y,hy,h⟩
  exact ⟨y,hy,x,hx,h.symm⟩

open Classical in
noncomputable def valAt (x : V) (A : Set V) : ℕ := if Hits G x A then 1 else 0

omit [Fintype V] in
lemma val_le (x : V) (A : Set V) : valAt G x A ≤ 1 := by
  unfold valAt
  split <;> decide

omit [Fintype V] in
lemma val_zero {x : V} {A : Set V} (h : ¬ Hits G x A) : valAt G x A = 0 := by
  simp [valAt,h]

noncomputable def countN (x : V) (S : Set V) := (G.neighborSet x ∩ S).ncard

lemma cut {S T : Set V} {c x : V}
    (h : ∀ y ∈ S, G.Adj x y → y = c ∨ y ∈ T) :
    countN G x S ≤ countN G x T + valAt G x {c} := by
  classical
  by_cases hx : G.Adj x c
  · have hv : Hits G x {c} := ⟨c,rfl,hx⟩
    simp only [valAt, if_pos hv, countN]
    apply le_trans _ (Set.ncard_insert_le c _)
    refine Set.ncard_le_ncard ?_
    intro y hy
    rcases h y hy.2 hy.1 with rfl | ht
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hy.1,ht⟩
  · apply le_trans _ (Nat.le_add_right _ _)
    refine Set.ncard_le_ncard ?_
    intro y hy
    exact ⟨hy.1,(h y hy.2 hy.1).resolve_left (fun e => hx (e ▸ (show G.Adj x y from hy.1)))⟩

structure Config (S A B : Set V) : Prop where
  alive : S.Nonempty
  sa : Disjoint S A
  sb : Disjoint S B
  ab : Disjoint A B
  ca : (G.induce A).Preconnected
  cb : (G.induce B).Preconnected
  link : A.Nonempty → B.Nonempty → Join G A B
  deg : ∀ x ∈ S, 3 ≤ countN G x S + valAt G x A + valAt G x B

omit [Fintype V] in
lemma single (x : V) : (G.induce ({x} : Set V)).Connected :=
  R_opg_high_connectivity_no_k_n_R1.induce_singleton_connected G x

omit [Fintype V] in
lemma rest {S A B : Set V} (d : Config G S A B) {c : V} (hc : c ∈ S) :
    (S \ {c}).Nonempty := by
  by_contra hn
  have he : G.neighborSet c ∩ S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    exact hn ⟨y,hy.2,(show G.Adj c y from hy.1).ne.symm⟩
  have h := d.deg c hc
  simp only [countN,he,Set.ncard_empty] at h
  have := val_le G c A
  have := val_le G c B
  omega

lemma component {U : Set V} (hu : U.Nonempty) :
    ∃ T ⊆ U, (G.induce T).Connected ∧ ∀ x ∈ T, ∀ y ∈ U, G.Adj x y → y ∈ T := by
  classical
  obtain ⟨u,hu⟩ := hu
  let F : Set (Set V) := {T | T ⊆ U ∧ (G.induce T).Connected}
  have hf : F.Nonempty := ⟨{u},Set.singleton_subset_iff.mpr hu,single G u⟩
  obtain ⟨T,ht,hm⟩ := Set.exists_max_image F Set.ncard F.toFinite hf
  refine ⟨T,ht.1,ht.2,?_⟩
  intro x hx y hy hxy
  by_contra hn
  have hw : T ∪ {y} ∈ F := ⟨Set.union_subset ht.1 (Set.singleton_subset_iff.mpr hy),
    connected_induce_union ht.2.preconnected (single G y).preconnected hx rfl hxy⟩
  exact (Set.ncard_lt_ncard (show T ⊂ T ∪ {y} from
    ⟨Set.subset_union_left,fun e => hn (e (Or.inr rfl))⟩)).not_ge (hm _ hw)

def Least (S : Set V) := ∀ T A B, Config G T A B → ¬ T ⊂ S

lemma triangle {S A B : Set V} (d : Config G S A B) (m : Least G S) :
    ∃ c ∈ S, Hits G c A ∧ Hits G c B := by
  classical
  by_contra hn
  have promote (C : Set V) (hc : Disjoint S C) (cc : (G.induce C).Preconnected)
      (v : V) (hv : v ∈ S) (j : C.Nonempty → Hits G v C)
      (q : ∀ x ∈ S, valAt G x A + valAt G x B ≤ valAt G x C) : False := by
    apply m (S \ {v}) {v} C
    · refine ⟨rest G d hv,Set.disjoint_sdiff_left, hc.mono_left Set.sdiff_subset,
        Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hc hv),
        (single G v).preconnected,cc,fun _ h => ⟨v,rfl,j h⟩,?_⟩
      intro x hx
      have h := d.deg x hx.1
      have hq := q x hx.1
      have hcut := cut G (S := S) (T := S \ {v}) (c := v) (x := x)
        (fun y hy _ => or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩)
      omega
    · exact ⟨Set.sdiff_subset,fun h => (h hv).2 rfl⟩
  by_cases h : ∃ v ∈ S, Hits G v (A ∪ B)
  · obtain ⟨v,hv,hj⟩ := h
    have cc : (G.induce (A ∪ B)).Preconnected := by
      rcases A.eq_empty_or_nonempty with e | ha
      · rw [e, Set.empty_union]; exact d.cb
      rcases B.eq_empty_or_nonempty with e | hb
      · rw [e, Set.union_empty]; exact d.ca
      obtain ⟨x,hx,y,hy,hxy⟩ := d.link ha hb
      exact (connected_induce_union d.ca d.cb hx hy hxy).preconnected
    apply promote (A ∪ B) (Set.disjoint_union_right.mpr ⟨d.sa,d.sb⟩) cc v hv (fun _ => hj)
    intro x hx
    have hh : Hits G x (A ∪ B) ↔ Hits G x A ∨ Hits G x B := by
      simp only [Hits, Set.mem_union]
      grind
    have no : ¬ (Hits G x A ∧ Hits G x B) := fun e => hn ⟨x,hx,e⟩
    simp only [valAt,hh]
    split_ifs <;> grind
  · obtain ⟨v,hv⟩ := d.alive
    apply promote ∅ (by simp) (by intro u; exact False.elim u.property) v hv
      (fun e => False.elim (Set.not_nonempty_empty e))
    intro x hx
    have ha : ¬ Hits G x A := by
      rintro ⟨y,hy,hyx⟩
      exact h ⟨x,hx,y,Or.inl hy,hyx⟩
    have hb : ¬ Hits G x B := by
      rintro ⟨y,hy,hyx⟩
      exact h ⟨x,hx,y,Or.inr hy,hyx⟩
    simp [val_zero G ha,val_zero G hb]
omit [Fintype V] in
lemma four {A B C T : Set V}
    (a : (G.induce A).Connected) (b : (G.induce B).Connected)
    (c : (G.induce C).Connected) (t : (G.induce T).Connected)
    (ab : Disjoint A B) (ca : Disjoint C A) (cb : Disjoint C B)
    (ta : Disjoint T A) (tb : Disjoint T B) (tc : Disjoint T C)
    (jab : Join G A B) (jca : Join G C A) (jcb : Join G C B)
    (jta : Join G T A) (jtb : Join G T B) (jtc : Join G T C) :
    IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
  let F : Fin 4 → Set V := ![A,B,C,T]
  have conn : ∀ i, (G.induce (F i)).Connected := by
    intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact t
  refine ⟨F,fun i => Set.nonempty_coe_sort.mp (conn i).nonempty,?_,conn,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact ab
    · exact ca.symm
    · exact ta.symm
    · exact ab.symm
    · exact absurd rfl h
    · exact cb.symm
    · exact tb.symm
    · exact ca
    · exact cb
    · exact absurd rfl h
    · exact tc.symm
    · exact ta
    · exact tb
    · exact tc
    · exact absurd rfl h
  · intro i j h
    have ne := (top_adj i j).mp h
    change Join G (F i) (F j)
    fin_cases i <;> fin_cases j
    · exact absurd rfl ne
    · exact jab
    · exact flip G jca
    · exact flip G jta
    · exact flip G jab
    · exact absurd rfl ne
    · exact flip G jcb
    · exact flip G jtb
    · exact jca
    · exact jcb
    · exact absurd rfl ne
    · exact flip G jtc
    · exact jta
    · exact jtb
    · exact jtc
    · exact absurd rfl ne

lemma finish {S A B : Set V} (d : Config G S A B) (m : Least G S) :
    IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
  obtain ⟨c,hc,ha,hb⟩ := triangle G d m
  have na : A.Nonempty := ⟨ha.choose,ha.choose_spec.1⟩
  have nb : B.Nonempty := ⟨hb.choose,hb.choose_spec.1⟩
  have ca : Disjoint ({c} : Set V) A :=
    Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp d.sa hc)
  have cb : Disjoint ({c} : Set V) B :=
    Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp d.sb hc)
  have jca : Join G {c} A := ⟨c,rfl,ha⟩
  have jcb : Join G {c} B := ⟨c,rfl,hb⟩
  obtain ⟨T,ht,ct,closed⟩ := component G (rest G d hc)
  have nt : T.Nonempty := Set.nonempty_coe_sort.mp ct.nonempty
  have ts : T ⊆ S := ht.trans Set.sdiff_subset
  have lt : T ⊂ S := ⟨ts,fun e => (ht (e hc)).2 rfl⟩
  have ta := d.sa.mono_left ts
  have tb := d.sb.mono_left ts
  have tc : Disjoint T ({c} : Set V) := Set.disjoint_left.mpr fun _ hx => (ht hx).2
  have lower (x : V) (hx : x ∈ T) :
      3 ≤ countN G x T + valAt G x {c} + valAt G x A + valAt G x B := by
    have h := d.deg x (ts hx)
    have q := cut G (S := S) (T := T) (c := c) (x := x)
      (fun y hy hxy => or_iff_not_imp_left.mpr fun hne => closed x hx y ⟨hy,hne⟩ hxy)
    omega
  have jta : Join G T A := by
    by_contra hn
    refine m T {c} B ⟨nt,tc,tb,cb,(single G c).preconnected,d.cb,fun _ _ => jcb,?_⟩ lt
    intro x hx
    have l := lower x hx
    rw [val_zero G (show ¬ Hits G x A from fun h => hn ⟨x,hx,h⟩)] at l
    omega
  have jtb : Join G T B := by
    by_contra hn
    refine m T {c} A ⟨nt,tc,ta,ca,(single G c).preconnected,d.ca,fun _ _ => jca,?_⟩ lt
    intro x hx
    have l := lower x hx
    rw [val_zero G (show ¬ Hits G x B from fun h => hn ⟨x,hx,h⟩)] at l
    omega
  have jtc : Join G T {c} := by
    by_contra hn
    refine m T A B ⟨nt,ta,tb,d.ab,d.ca,d.cb,d.link,?_⟩ lt
    intro x hx
    have l := lower x hx
    rw [val_zero G (show ¬ Hits G x {c} from fun h => hn ⟨x,hx,h⟩)] at l
    omega
  have cca : (G.induce A).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨d.ca,Set.nonempty_coe_sort.mpr na⟩
  have ccb : (G.induce B).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨d.cb,Set.nonempty_coe_sort.mpr nb⟩
  exact four G cca ccb
    (single G c) ct d.ab ca cb ta tb tc (d.link na nb) jca jcb jta jtb jtc

end OMA.DiracBags

open OMA.DiracBags in
theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H1_R1.H1 := by
  classical
  intro V _ G hv h
  let F : Set (Set V) := {S | ∃ A B, Config G S A B}
  have hf : F.Nonempty := by
    have pe : (G.induce (∅ : Set V)).Preconnected := by
      intro u
      exact False.elim u.property
    refine ⟨Set.univ,∅,∅,Set.univ_nonempty,by simp,by simp,by simp,pe,pe,?_,?_⟩
    · intro he
      exact False.elim (Set.not_nonempty_empty he)
    · intro x _
      have hx : 3 ≤ countN G x Set.univ := by simpa [countN] using h x
      omega
  obtain ⟨S,⟨A,B,d⟩,hm⟩ := Set.exists_min_image F Set.ncard F.toFinite hf
  exact finish G d fun T C D e lt => (Set.ncard_lt_ncard lt).not_ge (hm T ⟨C,D,e⟩)
