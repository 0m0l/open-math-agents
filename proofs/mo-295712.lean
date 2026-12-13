import OMAStatements.S_mo_295712

namespace SeparatorGame295712

open Set Topology TopologicalSpace OMA.S_mo_295712

private theorem expand (p : Position) : ∃ q, Follows p q := by
  obtain ⟨U,hu,ha,hcl⟩ := normal_exists_closure_subset p.closedA p.closedB.isOpen_compl
    (show p.A ⊆ p.Bᶜ from fun _ hx hy => Set.disjoint_left.mp p.apart hx hy)
  obtain ⟨V,hv,hb,hcl'⟩ := normal_exists_closure_subset p.closedB isClosed_closure.isOpen_compl
    (show p.B ⊆ (closure U)ᶜ from fun _ hx hy => hcl hy hx)
  refine ⟨⟨closure U,closure V,isClosed_closure,isClosed_closure,
    Set.disjoint_left.mpr (fun _ hU hV => hcl' hV hU)⟩,?_,?_⟩
  · exact ha.trans (interior_maximal subset_closure hu)
  · exact hb.trans (interior_maximal subset_closure hv)

private def Marks (U : Set Square) (p q : Position) : Prop :=
  (U \ (p.A ∪ p.B)).Nonempty → ∃ O : Set Square, IsOpen O ∧ O ⊆ U ∧
    (q.A ∩ O).Nonempty ∧ frontier O ⊆ q.B

private theorem move (U : Set Square) (hu : IsOpen U) (p : Position) :
    ∃ q : {q : Position // Follows p q}, Marks U p q.val := by
  classical
  by_cases h : (U \ (p.A ∪ p.B)).Nonempty
  · obtain ⟨x,hxu,hxf⟩ := h
    have ofree := hu.sdiff (p.closedA.union p.closedB)
    obtain ⟨O,ho,hxo,hcl⟩ := normal_exists_closure_subset (isClosed_singleton (X:=Square) (x:=x))
      ofree (singleton_subset_iff.mpr ⟨hxu,hxf⟩)
    have hx : x ∈ O := hxo (mem_singleton x)
    let m : Position := ⟨p.A ∪ {x},p.B ∪ frontier O,p.closedA.union isClosed_singleton,
      p.closedB.union isClosed_frontier,by
        apply Set.disjoint_left.mpr
        intro z hz he
        rcases hz with hz|hz <;> rcases he with he|he
        · exact Set.disjoint_left.mp p.apart hz he
        · exact (hcl (frontier_subset_closure he)).2 (Or.inl hz)
        · have := mem_singleton_iff.mp hz
          subst z; exact hxf (Or.inr he)
        · have := mem_singleton_iff.mp hz
          subst z; exact he.2 (ho.interior_eq.symm ▸ hx)⟩
    obtain ⟨q,hq⟩ := expand m
    refine ⟨⟨q,fun _ hz => hq.1 (Or.inl hz),fun _ hz => hq.2 (Or.inl hz)⟩,fun _ =>
      ⟨O,ho,fun z hz => (hcl (subset_closure hz)).1,⟨x,interior_subset (hq.1 (Or.inr rfl)),hx⟩,
      fun z hz => interior_subset (hq.2 (Or.inr hz))⟩⟩
  · obtain ⟨q,hq⟩ := expand p
    exact ⟨⟨q,hq⟩,fun w => (h w).elim⟩

private theorem baseSeq : ∃ U : ℕ → Set Square, (∀ k, IsOpen (U k)) ∧
    ∀ O : Set Square, IsOpen O → ∀ x ∈ O, ∃ k, x ∈ U k ∧ U k ⊆ O := by
  let B := countableBasis Square
  have hb := isBasis_countableBasis Square
  obtain ⟨V,hV,_,_⟩ := hb.exists_subset_of_mem_open (mem_univ (0:Square)) isOpen_univ
  obtain ⟨U,hU⟩ := (countable_countableBasis Square).exists_eq_range ⟨V,hV⟩
  have inB (k : ℕ) : U k ∈ countableBasis Square := hU.symm ▸ mem_range_self k
  refine ⟨U,fun k => hb.isOpen (inB k),?_⟩
  intro O ho x hx
  obtain ⟨V,hV,hxV,hvo⟩ := hb.exists_subset_of_mem_open hx ho
  obtain ⟨k,rfl⟩ : V ∈ range U := hU ▸ hV
  exact ⟨k,hxV,hvo⟩

private theorem encounter {A B O : Set Square} (aopen : IsOpen A) (bopen : IsOpen B)
    (apart : Disjoint A B) (other : B.Nonempty) (ho : IsOpen O)
    (marked : (A ∩ O).Nonempty) (wall : frontier O ⊆ B) :
    ((A ∪ B)ᶜ ∩ O).Nonempty := by
  by_contra empty
  have avoid : closure A ⊆ Bᶜ := closure_minimal
    (fun _ hA hB => Set.disjoint_left.mp apart hA hB) bopen.isClosed_compl
  have closed : IsClosed (A ∩ O) := by
    apply isClosed_of_closure_subset
    intro x hx
    have ha := closure_mono (inter_subset_left : A ∩ O ⊆ A) hx
    have hO := closure_mono (inter_subset_right : A ∩ O ⊆ O) hx
    have nb := avoid ha
    have xo : x ∈ O := by
      by_contra no
      exact nb (wall ⟨hO,fun h => no (interior_subset h)⟩)
    refine ⟨?_,xo⟩
    by_contra no
    exact empty ⟨x,fun h => h.elim no nb,xo⟩
  rcases isClopen_iff.mp (show IsClopen (A ∩ O) from ⟨closed,aopen.inter ho⟩) with h|h
  · exact marked.ne_empty h
  · obtain ⟨x,hx⟩ := other
    have mem : x ∈ A ∩ O := h.symm ▸ mem_univ _
    exact Set.disjoint_left.mp apart mem.1 hx

private theorem counter (p : Position) (pb : p.B.Nonempty) (s : Strategy) :
    ∃ t : Strategy, ∀ D : Set Square, D ⊆ separator s t p →
      IsClosed (separator s t p \ D) → IsPreconnected D → D.Subsingleton := by
  classical
  obtain ⟨U,hu,hbase⟩ := baseSeq
  let t : Strategy := fun k _ q => (move (U k) (hu k) q).choose
  let pos (k : ℕ) := (trace s t p k).2
  let mid (k : ℕ) := (s k (trace s t p k).1 (pos k)).val
  have first (k) : Follows (pos k) (mid k) := (s k _ _).property
  have second (k) : Follows (mid k) (pos (k+1)) := (t k (pos k :: (trace s t p k).1) (mid k)).property
  have mark (k : ℕ) : Marks (U k) (mid k) (pos (k+1)) :=
    (move (U k) (hu k) (mid k)).choose_spec
  have fa (k : ℕ) : (pos k).A ⊆ interior (pos (k+1)).A :=
    (first k).1.trans (interior_subset.trans (second k).1)
  have fb (k : ℕ) : (pos k).B ⊆ interior (pos (k+1)).B :=
    (first k).2.trans (interior_subset.trans (second k).2)
  have ma : Monotone (fun k => (pos k).A) := monotone_nat_of_le_succ (fun k => (fa k).trans interior_subset)
  have mb : Monotone (fun k => (pos k).B) := monotone_nat_of_le_succ (fun k => (fb k).trans interior_subset)
  let A := ⋃ k, (pos k).A
  let B := ⋃ k, (pos k).B
  let C := (A ∪ B)ᶜ
  have opUnion (S : ℕ → Set Square) (hS : ∀ k, S k ⊆ interior (S (k+1))) :
      IsOpen (⋃ k, S k) := by
    have eq : (⋃ k, S k) = ⋃ k, interior (S k) := by
      apply le_antisymm
      · exact iUnion_subset (fun k => (hS k).trans (subset_iUnion (fun j => interior (S j)) (k+1)))
      · exact iUnion_mono fun _ => interior_subset
    rw [eq]; exact isOpen_iUnion fun _ => isOpen_interior
  have oa : IsOpen A := opUnion _ fa
  have ob : IsOpen B := opUnion _ fb
  have dis : Disjoint A B := Set.disjoint_left.mpr fun x hx hy => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (pos (max i j)).apart (ma (le_max_left _ _) hi) (mb (le_max_right _ _) hj)
  have bn : B.Nonempty := pb.mono (subset_iUnion (fun k => (pos k).B) 0)
  refine ⟨t,?_⟩
  intro D hD hd hc x hx z hz
  by_contra ne
  let V := (C \ D)ᶜ ∩ ({z}:Set Square)ᶜ
  have ov : IsOpen V := hd.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have xv : x ∈ V := ⟨fun h => h.2 hx,ne⟩
  obtain ⟨k,xu,uv⟩ := hbase V ov x xv
  have xc : x ∈ C := hD hx
  have free : x ∉ (mid k).A ∪ (mid k).B := by
    rintro (h|h)
    · exact xc (Or.inl (mem_iUnion.mpr ⟨k+1,interior_subset ((second k).1 h)⟩))
    · exact xc (Or.inr (mem_iUnion.mpr ⟨k+1,interior_subset ((second k).2 h)⟩))
  obtain ⟨O,ho,ou,hit,barrier⟩ := mark k ⟨x,xu,free⟩
  have wall : frontier O ⊆ B := barrier.trans (subset_iUnion (fun j => (pos j).B) (k+1))
  obtain ⟨w,hwC,hwO⟩ := encounter oa ob dis bn ho
    (hit.mono (inter_subset_inter_left O (subset_iUnion (fun j => (pos j).A) (k+1)))) wall
  have wd : w ∈ D := by
    by_contra no
    exact (uv (ou hwO)).1 ⟨hwC,no⟩
  have zo : z ∉ O := fun h => (uv (ou h)).2 rfl
  have safe (v : Square) (hv : v ∈ D) : v ∉ frontier O :=
    fun h => hD hv (Or.inr (wall h))
  have sep : D ⊆ O ∪ (closure O)ᶜ := by
    intro v hv
    by_cases h : v ∈ O
    · exact Or.inl h
    · exact Or.inr fun hc => safe v hv ⟨hc,fun hi => h (interior_subset hi)⟩
  have left := hc.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h h' => h' (subset_closure h))) sep ⟨w,wd,hwO⟩
  exact zo (left hz)

end SeparatorGame295712

open Set OMA.S_mo_295712 SeparatorGame295712 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295712.main) := by
  intro win
  let mid : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  let a : Square := (mid,mid)
  have ha : a ∉ border := by
    have h0 : mid ≠ 0 := fun h => by have := congrArg Subtype.val h; norm_num [mid] at this
    have h1 : mid ≠ 1 := fun h => by have := congrArg Subtype.val h; norm_num [mid] at this
    simp [border,a,h0,h1]
  have closed : IsClosed border :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)))
  let p : Position := ⟨{a},border,isClosed_singleton,closed,Set.disjoint_singleton_left.mpr ha⟩
  obtain ⟨s,hs⟩ := win a p ha rfl Subset.rfl
  obtain ⟨t,ht⟩ := counter p (show border.Nonempty from ⟨(0,0),Or.inl rfl⟩) s
  obtain ⟨D,hD,_,hc,⟨f,hf,hfD⟩,_⟩ := hs t
  have con : IsPreconnected D := hfD ▸ isPreconnected_range hf.continuous
  have h := ht D hD hc con (hfD ▸ mem_range_self 1) (hfD ▸ mem_range_self (-1))
  have eq := hf.injective h
  have bad := congrArg (fun w : Circle => (w:ℂ)) eq
  norm_num at bad

