import OMAReductions.R_mo_510284_R1

-- Step mo-510284.R1.H1: hypothesis H1 of reduction mo-510284.R1
-- Credit: @minimumnz

/-! A scan of the rows, keeping exactly the overhang of pieces already
started. Translation, joining and vertical extent arguments adapted from
RectangleFrontier.strip_height in the parent reduction, PR 273471. -/
open OMA.S_mo_510284 RectangleFrontier
theorem OMA.solution : OMA.R_mo_510284_R1.H1 := by
  classical
  unfold OMA.R_mo_510284_R1.H1
  let piece (p a : Finset Cell) : Prop :=
    ∃ (s x y : Bool) (o : Cell), a = p.image (place s x y o)

  let shift (v : ℤ) (z : Cell) : Cell := (z.1,z.2+v)

  have shift_piece {p a : Finset Cell} (pa : piece p a) (v : ℤ) :
      piece p (a.image (shift v)) := by
    obtain ⟨s,x,y,⟨i,j⟩,rfl⟩ := pa
    refine ⟨s,x,y,(i,j+v),?_⟩
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z _
    rcases z with ⟨u,t⟩
    cases s <;> cases x <;> cases y <;> simp [shift,place] <;> omega

  have subtiles {p : Finset Cell} {family : Finset (Finset Cell)}
      (sep : ∀ a ∈ family, ∀ b ∈ family, a ≠ b → Disjoint a b)
      (shapes : ∀ a ∈ family, piece p a) {f : Finset (Finset Cell)} (sub : f ⊆ family) :
      Tiles p (f.biUnion id) :=
    ⟨f,rfl,fun _ ha _ hb => sep _ (sub ha) _ (sub hb),fun _ ha => shapes _ (sub ha)⟩

  have shift_mem {v : ℤ} {s : Finset Cell} {z : Cell} :
      z ∈ s.image (shift v) ↔ shift (-v) z ∈ s := by
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      simpa [shift] using hw
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,by cases z;simp [shift]⟩

  have shift_tiles {p a : Finset Cell} (h : Tiles p a) (v : ℤ) :
      Tiles p (a.image (shift v)) := by
    classical
    obtain ⟨f,rfl,sep,form⟩ := h
    refine ⟨f.image (fun s => s.image (shift v)),?_,?_,?_⟩
    · ext z
      constructor
      · intro hz
        obtain ⟨a,ha,za⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        apply shift_mem.mpr
        exact Finset.mem_biUnion.mpr ⟨u,hu,shift_mem.mp za⟩
      · intro hz
        obtain ⟨u,hu,zu⟩ := Finset.mem_biUnion.mp (shift_mem.mp hz)
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hu,shift_mem.mpr zu⟩
    · intro a ha b hb ne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      apply Finset.disjoint_left.mpr
      intro z za zb
      exact Finset.disjoint_left.mp (sep _ hu _ hs (fun eq => ne (eq ▸ rfl)))
        (shift_mem.mp za) (shift_mem.mp zb)
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact shift_piece (form _ hu) v

  have join_tiles {p a b : Finset Cell} (ha : Tiles p a) (hb : Tiles p b)
      (dis : Disjoint a b) : Tiles p (a ∪ b) := by
    classical
    obtain ⟨f,rfl,sf,pf⟩ := ha
    obtain ⟨g,rfl,sg,pg⟩ := hb
    refine ⟨f ∪ g,?_,?_,?_⟩
    · ext z
      simp only [Finset.mem_biUnion,Finset.mem_union, id_eq]
      constructor
      · rintro ⟨u,hu,hz⟩
        rcases hu with h|h
        · exact Or.inl ⟨u,h,hz⟩
        · exact Or.inr ⟨u,h,hz⟩
      · rintro (⟨u,h,hz⟩|⟨u,h,hz⟩)
        · exact ⟨u,Or.inl h,hz⟩
        · exact ⟨u,Or.inr h,hz⟩
    · have cross (u) (hu : u ∈ f) (s) (hs : s ∈ g) : Disjoint u s := by
        exact Finset.disjoint_left.mpr (fun z hz h => Finset.disjoint_left.mp dis
          (Finset.mem_biUnion.mpr ⟨u,hu,hz⟩) (Finset.mem_biUnion.mpr ⟨s,hs,h⟩))
      intro u hu s hs ne
      rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hs with hs|hs
      · exact sf _ hu _ hs ne
      · exact cross _ hu _ hs
      · exact (cross _ hs _ hu).symm
      · exact sg _ hu _ hs ne
    · intro u hu
      exact (Finset.mem_union.mp hu).elim (pf u) (pg u)

  let lower (f : Finset (Finset Cell)) (i : ℕ) :=
    f.filter (fun a => ∃ c ∈ a, c.2 < (i:ℤ))

  let bounded (p : Finset Cell) (d : ℕ) : Prop :=
    ∀ a, piece p a → ∀ u ∈ a, ∀ v ∈ a, u.2-v.2 ≤ (d:ℤ)

  have bounded_of_radius {p : Finset Cell} {r : ℕ}
      (h : ∀ z ∈ p, |z.1| ≤ (r:ℤ) ∧ |z.2| ≤ (r:ℤ)) : bounded p (2*r) := by
    intro a pa u hu v hv
    obtain ⟨s,x,y,o,rfl⟩ := pa
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ax,ay⟩ := h a ha
    obtain ⟨bx,by'⟩ := h b hb
    rw [abs_le] at ax ay bx by'
    cases s <;> cases y <;> simp [place] <;> omega

  intro p r extent accept w h _ _
  have size := bounded_of_radius extent
  constructor
  · rintro ⟨mask,h0,hh,step⟩
    have pre (j : ℕ) (hj : j ≤ h) :
        Tiles p (rectangle (w,j) ∪ (mask j).image (shift j)) := by
      induction j with
      | zero =>
        have he : rectangle (w,0) = ∅ := by simp [rectangle]
        rw [he,h0,Finset.image_empty,Finset.union_empty]
        exact ⟨∅,by simp,by simp,by simp⟩
      | succ j ih =>
        obtain ⟨_,_,add,hadd,tile,dis,eq⟩ := step j hj
        have hdis : Disjoint (rectangle (w,j) ∪ (mask j).image (shift j))
            (add.image (shift j)) := by
          apply Finset.disjoint_left.mpr
          intro z hz ha
          have ha' := shift_mem.mp ha
          rcases Finset.mem_union.mp hz with hr|hm
          · have h1 := (mem_rect.mp hr).2.2.2
            have h2 := (mem_rect.mp (hadd ha')).2.2.1
            dsimp [shift] at h2
            omega
          · exact Finset.disjoint_left.mp dis (shift_mem.mp hm) ha'
        have next := join_tiles (ih (by omega)) (shift_tiles tile j) hdis
        have hr : rectangle (w,j) ∪ (rectangle (w,1)).image (shift j) = rectangle (w,j+1) := by
          ext z
          rw [Finset.mem_union,shift_mem,mem_rect,mem_rect,mem_rect]
          dsimp [shift]
          omega
        rw [Finset.union_assoc,← Finset.image_union,eq,Finset.image_union,
          ← Finset.union_assoc,hr,Finset.image_image] at next
        have he : shift j ∘ (fun c : Cell => (c.1,c.2+1)) = shift (↑(j+1:ℕ)) := by
          funext z
          dsimp [shift]
          congr 1
          omega
        rwa [he] at next
    simpa [hh] using pre h le_rfl
  · rintro ⟨f,cover,sep,form⟩
    let L (a : ℕ) := (lower f a).biUnion id
    have inside {a : Finset Cell} (ha : a ∈ f) {z : Cell} (hz : z ∈ a) :
        z ∈ rectangle (w,h) := cover ▸ Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
    have low {a : ℕ} {z : Cell} (hz : z ∈ L a) :
        z ∈ rectangle (w,h) ∧ z.2 < (a:ℤ)+(↑(2*r:ℕ):ℤ) := by
      obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hs,c,hc,cy⟩ := Finset.mem_filter.mp hs
      have := size s (form _ hs) _ hz _ hc
      exact ⟨inside hs hz,by omega⟩
    have below {a : ℕ} {z : Cell} (board : z ∈ rectangle (w,h)) (y : z.2 < a) :
        z ∈ L a := by
      obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp (cover.symm ▸ board)
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,z,hz,y⟩,hz⟩
    have inc (j : ℕ) : L j ⊆ L (j+1) := by
      intro z hz
      obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hs,c,hc,cy⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,c,hc,by omega⟩,hz⟩
    have new_tiles (j : ℕ) : Tiles p (L (j+1) \ L j) := by
      have sub : lower f (j+1) \ lower f j ⊆ f :=
        fun _ ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
      have he : (lower f (j+1) \ lower f j).biUnion id = L (j+1) \ L j := by
        ext z
        constructor
        · intro hz
          obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨hs,hno⟩ := Finset.mem_sdiff.mp hs
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s,hs,hz⟩,?_⟩
          intro hz'
          obtain ⟨a,ha,haz⟩ := Finset.mem_biUnion.mp hz'
          have hn : s ≠ a := fun eq => hno (eq.symm ▸ ha)
          exact Finset.disjoint_left.mp (sep _ (Finset.mem_filter.mp hs).1 _
            (Finset.mem_filter.mp ha).1 hn) hz haz
        · intro hz
          obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp h1
          exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_sdiff.mpr ⟨hs,
            fun ha => h2 (Finset.mem_biUnion.mpr ⟨s,ha,hz⟩)⟩,hz⟩
      rw [← he]
      exact subtiles sep form sub
    let mask (j : ℕ) := ((L j).filter (fun z => (j:ℤ) ≤ z.2)).image (shift (-(j:ℤ)))
    have mem (j : ℕ) (z : Cell) : z ∈ mask j ↔ 0 ≤ z.2 ∧ shift j z ∈ L j := by
      dsimp only [mask]
      rw [shift_mem,neg_neg,Finset.mem_filter]
      dsimp [shift]
      rw [and_comm]
      exact and_congr (by omega) Iff.rfl
    have small (j : ℕ) : mask j ⊆ rectangle (w,2*r) := by
      intro z hz
      obtain ⟨hy,hz⟩ := (mem j z).mp hz
      obtain ⟨h1,h2⟩ := low hz
      have h3 := mem_rect.mp h1
      apply mem_rect.mpr
      dsimp [shift] at h2 h3
      omega
    refine ⟨mask,?_,?_,?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨s,hs,_⟩ := Finset.mem_biUnion.mp ((mem 0 z).mp hz).2
      obtain ⟨hf,c,hc,hy⟩ := Finset.mem_filter.mp hs
      have := (mem_rect.mp (inside hf hc)).2.2.1
      omega
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hy,hz⟩ := (mem h z).mp hz
      have hh := (mem_rect.mp (low hz).1).2.2.2
      dsimp [shift] at hh
      omega
    · intro j hj
      let add := (L (j+1) \ L j).image (shift (-(j:ℤ)))
      have am (z : Cell) : z ∈ add ↔ shift j z ∈ L (j+1) ∧ shift j z ∉ L j := by
        dsimp only [add]
        rw [shift_mem,neg_neg,Finset.mem_sdiff]
      have nonneg (z : Cell) (hz : z ∈ add) : 0 ≤ z.2 := by
        obtain ⟨h1,h2⟩ := (am z).mp hz
        by_contra! h
        exact h2 (below (low h1).1 (by dsimp [shift];omega))
      refine ⟨small _,small _,add,?_,shift_tiles (new_tiles j) _,?_,?_⟩
      · intro z hz
        have h0 := nonneg z hz
        obtain ⟨h1,h2⟩ := low ((am z).mp hz).1
        have h3 := mem_rect.mp h1
        apply mem_rect.mpr
        dsimp [shift] at h2 h3
        omega
      · exact Finset.disjoint_left.mpr (fun z hz hz' => ((am z).mp hz').2 ((mem j z).mp hz).2)
      · ext z
        have lhs : z ∈ mask j ∪ add ↔ 0 ≤ z.2 ∧ shift j z ∈ L (j+1) := by
          rw [Finset.mem_union,mem]
          constructor
          · rintro (⟨hy,hz⟩|hz)
            · exact ⟨hy,inc j hz⟩
            · exact ⟨nonneg z hz,((am z).mp hz).1⟩
          · rintro ⟨hy,hz⟩
            by_cases ho : shift j z ∈ L j
            · exact .inl ⟨hy,ho⟩
            · exact .inr ((am z).mpr ⟨hz,ho⟩)
        change z ∈ mask j ∪ add ↔ z ∈ rectangle (w,1) ∪ (mask (j+1)).image (shift 1)
        rw [lhs,Finset.mem_union,shift_mem,mem,mem_rect]
        have he : shift (↑(j+1:ℕ)) (shift (-1) z) = shift j z := by
          dsimp [shift];congr 1;omega
        rw [he]
        constructor
        · rintro ⟨hy,hz⟩
          have hr := mem_rect.mp (low hz).1
          dsimp [shift] at hr
          rcases hy.eq_or_lt with he|he
          · left;omega
          · exact .inr ⟨by dsimp [shift];omega,hz⟩
        · rintro (hr|⟨hy,hz⟩)
          · refine ⟨hr.2.2.1,below (mem_rect.mpr ?_) ?_⟩ <;> dsimp [shift] <;> omega
          · exact ⟨by dsimp [shift] at hy;omega,hz⟩
