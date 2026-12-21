import OMAStatements.S_mo_444410
open Set OMA.S_mo_444410
namespace Portal
noncomputable abbrev w : ℝ := 1 / 2
def room (a b c d : ℝ) : Set Point := Icc a b ×ˢ Icc c d
def inside (a b c d : ℝ) : Set Point := Ioo a b ×ˢ Ioo c d
noncomputable def verts (e : ℝ) : Fin 8 → Point := ![(0,0), (w,0), (w,w), (1-e,w), (1-e,1), (w-e,1), (w-e,w), (0,w)]
noncomputable def nextVerts (e : ℝ) : Fin 8 → Point := ![(w,0), (w,w), (1-e,w), (1-e,1), (w-e,1), (w-e,w), (0,w), (0,0)]
noncomputable def poly (e : ℝ) : Polygon where
  size := 4
  vertex := verts e
  carrier := room 0 w 0 w ∪ room (w-e) (1-e) w 1
lemma vertex_data (e : ℝ) (i : Fin 8) : (poly e).vertex i = verts e i := rfl
lemma next_val (e : ℝ) (i : Fin 8) : ((poly e).next i).val = (i.val+1)%8 := rfl
lemma next_data (e : ℝ) (i : Fin 8) : (poly e).vertex ((poly e).next i) = nextVerts e i := by
  fin_cases i <;> try rfl
  change (poly e).vertex ((poly e).next (7 : Fin 8)) = (0,0)
  have hh : (poly e).next (7 : Fin 8) = (0 : Fin 8) := by
    apply Fin.ext
    rw [next_val]
    change (7+1)%8 = (0 : ℕ)
    decide
  exact congrArg (poly e).vertex hh

lemma box {e : ℝ} (he : 0 < e) (he' : e < w) : (poly e).carrier ⊆ room 0 1 0 1 := by
  intro p hp
  simp only [poly, room, mem_union, mem_prod, mem_Icc] at hp ⊢
  norm_num [w] at hp he'
  grind (splits := 8) only

lemma clos_inside {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (inside a b c d) = room a b c d := by
  simp [inside, room, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]

lemma open_inside (a b c d : ℝ) : IsOpen (inside a b c d) := isOpen_Ioo.prod isOpen_Ioo

lemma mem_int {e : ℝ} (he : 0 < e) (he' : e < w) (z : Point) :
    z ∈ interior (poly e).carrier ↔
    0 < z.2 ∧ z.2 < 1 ∧ (z.2 ≤ w → 0 < z.1 ∧ z.1 < w) ∧
    (w ≤ z.2 → w-e < z.1 ∧ z.1 < 1-e) := by
  constructor
  · intro hz
    have hy := interior_mono (box he he') hz
    rw [room, interior_prod_eq, interior_Icc] at hy
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨r, hr, hball⟩
    let d := r / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hd' : d < r := by dsimp [d]; linarith
    have near (a b : ℝ) (ha : |a| = d) (hb : |b| = d) :
        (z.1+a,z.2+b) ∈ (poly e).carrier := by
      apply hball
      change dist (z.1+a,z.2+b) z < r
      simpa [Prod.dist_eq, Real.dist_eq, ha, hb] using hd'
    have hn : |-d| = d := by rw [abs_neg, abs_of_pos hd]
    have hp : |d| = d := abs_of_pos hd
    refine ⟨hy.2.1, hy.2.2, ?_, ?_⟩
    · intro h
      have h₁ := near (-d) (-d) hn hn
      have h₂ := near d (-d) hp hn
      simp only [poly, room, mem_union, mem_prod, mem_Icc] at h₁ h₂
      constructor
      · rcases h₁ with b | b
        · linarith only [b.1.1,hd]
        · linarith only [b.2.1,h,hd]
      · rcases h₂ with b | b
        · linarith only [b.1.2,hd]
        · linarith only [b.2.1,h,hd]
    · intro h
      have h₁ := near (-d) d hn hp
      have h₂ := near d d hp hp
      simp only [poly, room, mem_union, mem_prod, mem_Icc] at h₁ h₂
      constructor
      · rcases h₁ with b | b
        · linarith only [b.2.2,h,hd]
        · linarith only [b.1.1,hd]
      · rcases h₂ with b | b
        · linarith only [b.2.2,h,hd]
        · linarith only [b.1.2,hd]
  · rintro ⟨hy, hy', hb, ht⟩
    rcases lt_trichotomy z.2 w with hl | hl | hl
    · apply interior_maximal (t := inside 0 w 0 w) _ (open_inside ..)
      · exact ⟨hb hl.le, hy, hl⟩
      · intro p hp
        exact Or.inl ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
    · apply interior_maximal (t := inside (w-e) w 0 1) _ (open_inside ..)
      · exact ⟨⟨(ht hl.ge).1,(hb hl.le).2⟩,hy,hy'⟩
      · intro p hp
        simp only [inside, mem_prod, mem_Ioo] at hp
        simp only [poly, room, mem_union, mem_prod, mem_Icc]
        norm_num [w] at hp he' ⊢
        grind (splits := 15) only
    · apply interior_maximal (t := inside (w-e) (1-e) w 1) _ (open_inside ..)
      · exact ⟨ht hl.le,hl,hy'⟩
      · intro p hp
        exact Or.inr ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩

lemma connected_poly {e : ℝ} (he : 0 < e) (he' : e < w) : IsConnected (interior (poly e).carrier) := by
  have eq : interior (poly e).carrier = inside 0 w 0 w ∪ inside (w-e) w 0 1 ∪ inside (w-e) (1-e) w 1 := by
    ext z
    rw [mem_int he he' z]
    simp only [inside, mem_union, mem_prod, mem_Ioo]
    norm_num [w] at *
    grind (splits := 30) only
  rw [eq]
  have cv (a b c d : ℝ) : Convex ℝ (inside a b c d) := (convex_Ioo ..).prod (convex_Ioo ..)
  let p : Point := (w-e/2,1/4)
  let q : Point := (w-e/2,3/4)
  have hp : p ∈ inside 0 w 0 w ∩ inside (w-e) w 0 1 := by
    norm_num [p, inside, w] at *
    grind only
  have hq : q ∈ inside (w-e) w 0 1 ∩ inside (w-e) (1-e) w 1 := by
    norm_num [q, inside, w] at *
    grind only
  have hc₁ := (cv ..).isConnected ⟨p,hp.1⟩
  have hc₂ := (cv ..).isConnected ⟨p,hp.2⟩
  have hc₃ := (cv ..).isConnected ⟨q,hq.2⟩
  exact (hc₁.union ⟨p,hp⟩ hc₂).union ⟨q,Or.inr hq.1,hq.2⟩ hc₃

lemma closed_poly (e : ℝ) : IsClosed (poly e).carrier :=
  (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)

lemma regular_poly (e : ℝ) : (poly e).carrier = closure (interior (poly e).carrier) := by
  apply Subset.antisymm
  · have hh (a b c d : ℝ) (ha : a < b) (hc : c < d) (h : room a b c d ⊆ (poly e).carrier) :
        room a b c d ⊆ closure (interior (poly e).carrier) := by
      rw [← clos_inside ha hc]
      apply closure_mono
      apply interior_maximal _ (open_inside ..)
      intro z hz
      exact h ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
    exact union_subset (hh 0 w 0 w (by norm_num) (by norm_num) subset_union_left)
      (hh (w-e) (1-e) w 1 (by dsimp [w]; linarith) (by norm_num) subset_union_right)
  · exact closure_minimal interior_subset (closed_poly e)

lemma vert_iff {e : ℝ} (he' : e < w) (i : Fin 8) : (poly e).vertical i ↔ i.val%2=1 := by
  simp only [Polygon.vertical, next_data, vertex_data]
  fin_cases i <;> norm_num [verts,nextVerts,w] at he' ⊢ <;> linarith

lemma ortho {e : ℝ} : ∀ i, (poly e).vertical i ∨ ((poly e).vertex i).2 = ((poly e).vertex ((poly e).next i)).2 := by
  change ∀ i : Fin 8, _
  intro i
  simp only [Polygon.vertical, next_data, vertex_data]
  fin_cases i <;> simp [verts,nextVerts]

lemma altern {e : ℝ} (he' : e < w) : ∀ i, (poly e).vertical ((poly e).next i) ↔ ¬ (poly e).vertical i := by
  change ∀ i : Fin 8, _
  intro i
  rw [vert_iff he' ((poly e).next i), vert_iff he' i, next_val]
  fin_cases i <;> norm_num

set_option maxHeartbeats 2000000 in
lemma vertex_inj {e : ℝ} (he : 0 < e) (he' : e < w) : Function.Injective (poly e).vertex := by
  change Function.Injective (verts e)
  intro i j h
  rw [Prod.ext_iff] at h
  rw [Fin.ext_iff]
  norm_num [w] at he'
  fin_cases i <;> fin_cases j <;> (try norm_num [verts,w] at h) <;> norm_num <;> grind only

lemma hseg {a b c : ℝ} (hab : a ≤ b) (z : Point) :
    z ∈ segment ℝ (a,c) (b,c) ↔ (a ≤ z.1 ∧ z.1 ≤ b) ∧ z.2 = c := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc hab, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.1,hx,Prod.ext rfl hy.symm⟩

lemma vseg {a b c : ℝ} (hab : a ≤ b) (z : Point) :
    z ∈ segment ℝ (c,a) (c,b) ↔ z.1 = c ∧ a ≤ z.2 ∧ z.2 ≤ b := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc hab, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨rfl,hx⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.2,hy,Prod.ext hx.symm rfl⟩

lemma hsegO {a b c : ℝ} (hab : a < b) (z : Point) :
    z ∈ openSegment ℝ (a,c) (b,c) ↔ (a < z.1 ∧ z.1 < b) ∧ z.2 = c := by
  rw [← Prod.image_mk_openSegment_left, openSegment_eq_Ioo hab, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.1,hx,Prod.ext rfl hy.symm⟩

lemma vsegO {a b c : ℝ} (hab : a < b) (z : Point) :
    z ∈ openSegment ℝ (c,a) (c,b) ↔ z.1 = c ∧ a < z.2 ∧ z.2 < b := by
  rw [← Prod.image_mk_openSegment_right, openSegment_eq_Ioo hab, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨rfl,hx⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.2,hy,Prod.ext hx.symm rfl⟩

def edgeData (e : ℝ) (z : Point) : Fin 8 → Prop :=
  ![(0 ≤ z.1 ∧ z.1 ≤ w) ∧ z.2 = 0,
    z.1 = w ∧ 0 ≤ z.2 ∧ z.2 ≤ w,
    (w ≤ z.1 ∧ z.1 ≤ 1-e) ∧ z.2 = w,
    z.1 = 1-e ∧ w ≤ z.2 ∧ z.2 ≤ 1,
    (w-e ≤ z.1 ∧ z.1 ≤ 1-e) ∧ z.2 = 1,
    z.1 = w-e ∧ w ≤ z.2 ∧ z.2 ≤ 1,
    (0 ≤ z.1 ∧ z.1 ≤ w-e) ∧ z.2 = w,
    z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ w]

def edgeOpen (e : ℝ) (z : Point) : Fin 8 → Prop :=
  ![(0 < z.1 ∧ z.1 < w) ∧ z.2 = 0,
    z.1 = w ∧ 0 < z.2 ∧ z.2 < w,
    (w < z.1 ∧ z.1 < 1-e) ∧ z.2 = w,
    z.1 = 1-e ∧ w < z.2 ∧ z.2 < 1,
    (w-e < z.1 ∧ z.1 < 1-e) ∧ z.2 = 1,
    z.1 = w-e ∧ w < z.2 ∧ z.2 < 1,
    (0 < z.1 ∧ z.1 < w-e) ∧ z.2 = w,
    z.1 = 0 ∧ 0 < z.2 ∧ z.2 < w]

lemma edge_mem {e : ℝ} (he' : e < w) (z : Point) (i : Fin 8) :
    z ∈ (poly e).edge i ↔ edgeData e z i := by
  simp only [Polygon.edge, next_data, vertex_data]
  fin_cases i
  · exact hseg (by norm_num) z
  · exact vseg (by norm_num) z
  · exact hseg (by norm_num [w] at *; linarith) z
  · exact vseg (by norm_num) z
  · rw [segment_symm]; exact hseg (by dsimp [w]; linarith) z
  · rw [segment_symm]; exact vseg (by norm_num) z
  · rw [segment_symm]; exact hseg (by linarith) z
  · rw [segment_symm]; exact vseg (by norm_num) z

lemma edge_o {e : ℝ} (he' : e < w) (z : Point) (i : Fin 8) :
    z ∈ (poly e).openEdge i ↔ edgeOpen e z i := by
  simp only [Polygon.openEdge, next_data, vertex_data]
  fin_cases i
  · exact hsegO (by norm_num) z
  · exact vsegO (by norm_num) z
  · exact hsegO (by norm_num [w] at *; linarith) z
  · exact vsegO (by norm_num) z
  · rw [openSegment_symm]; exact hsegO (by dsimp [w]; linarith) z
  · rw [openSegment_symm]; exact vsegO (by norm_num) z
  · rw [openSegment_symm]; exact hsegO (by linarith) z
  · rw [openSegment_symm]; exact vsegO (by norm_num) z

lemma boundary {e : ℝ} (he : 0 < e) (he' : e < w) : frontier (poly e).carrier = ⋃ i, (poly e).edge i := by
  ext z
  rw [frontier, (closed_poly e).closure_eq, mem_sdiff, mem_int he he' z, mem_iUnion]
  change _ ↔ ∃ i : Fin 8, z ∈ (poly e).edge i
  refine Iff.trans ?_ (exists_congr (edge_mem he' z)).symm
  simp only [poly, room, mem_union, mem_prod, mem_Icc]
  have hw : 0 < w := by norm_num
  have hw' : w < 1 := by norm_num
  have hw₀ : 0 < w-e := sub_pos.mpr he'
  have hw₁ : w < 1-e := by norm_num [w] at he' ⊢; linarith
  constructor
  · rintro ⟨hc,hi⟩
    rcases lt_trichotomy z.2 w with hl | hl | hl
    · obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hc.resolve_right (fun h => (not_le_of_gt hl) h.2.1)
      by_cases hy0 : z.2 = 0
      · exact ⟨0,⟨⟨hx,hx'⟩,hy0⟩⟩
      by_cases hx0 : z.1 = 0
      · exact ⟨7,⟨hx0,hy,hy'⟩⟩
      by_cases hxw : z.1 = w
      · exact ⟨1,⟨hxw,hy,hy'⟩⟩
      exact (hi ⟨lt_of_le_of_ne hy (Ne.symm hy0), hl.trans hw',
        fun _ => ⟨lt_of_le_of_ne hx (Ne.symm hx0),lt_of_le_of_ne hx' hxw⟩,
        fun h => ((not_le_of_gt hl) h).elim⟩).elim
    · have hbox : 0 ≤ z.1 ∧ z.1 ≤ 1-e := by
        rcases hc with h | h
        · exact ⟨h.1.1,h.1.2.trans hw₁.le⟩
        · exact ⟨hw₀.le.trans h.1.1,h.1.2⟩
      by_cases hx : z.1 ≤ w-e
      · exact ⟨6,⟨⟨hbox.1,hx⟩,hl⟩⟩
      by_cases hx' : w ≤ z.1
      · exact ⟨2,⟨⟨hx',hbox.2⟩,hl⟩⟩
      have h := lt_of_not_ge hx'
      exact (hi ⟨hl ▸ hw,hl ▸ hw',fun _ => ⟨hw₀.trans (lt_of_not_ge hx),h⟩,
        fun _ => ⟨lt_of_not_ge hx,h.trans hw₁⟩⟩).elim
    · obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hc.resolve_left (fun h => (not_le_of_gt hl) h.2.2)
      by_cases hy1 : z.2 = 1
      · exact ⟨4,⟨⟨hx,hx'⟩,hy1⟩⟩
      by_cases hx0 : z.1 = w-e
      · exact ⟨5,⟨hx0,hy,hy'⟩⟩
      by_cases hx1 : z.1 = 1-e
      · exact ⟨3,⟨hx1,hy,hy'⟩⟩
      exact (hi ⟨hw.trans hl,lt_of_le_of_ne hy' hy1,fun h => ((not_le_of_gt hl) h).elim,
        fun _ => ⟨lt_of_le_of_ne hx (Ne.symm hx0),lt_of_le_of_ne hx' hx1⟩⟩).elim
  · rintro ⟨i,hi⟩
    fin_cases i
    · change (0 ≤ z.1 ∧ z.1 ≤ w) ∧ z.2 = 0 at hi
      rcases hi with ⟨hx,hy⟩
      rw [hy]
      exact ⟨Or.inl ⟨hx,le_rfl,hw.le⟩,fun h => lt_irrefl _ h.1⟩
    · change z.1 = w ∧ 0 ≤ z.2 ∧ z.2 ≤ w at hi
      rcases hi with ⟨hx,hy⟩
      rw [hx]
      exact ⟨Or.inl ⟨⟨hw.le,le_rfl⟩,hy⟩,fun h => lt_irrefl _ (h.2.2.1 hy.2).2⟩
    · change (w ≤ z.1 ∧ z.1 ≤ 1-e) ∧ z.2 = w at hi
      rcases hi with ⟨hx,hy⟩
      rw [hy]
      exact ⟨Or.inr ⟨⟨(sub_le_self _ he.le).trans hx.1,hx.2⟩,le_rfl,hw'.le⟩,
        fun h => (not_lt_of_ge hx.1) (h.2.2.1 le_rfl).2⟩
    · change z.1 = 1-e ∧ w ≤ z.2 ∧ z.2 ≤ 1 at hi
      rcases hi with ⟨hx,hy⟩
      rw [hx]
      exact ⟨Or.inr ⟨⟨by linarith only [hw'],le_rfl⟩,hy⟩,fun h => lt_irrefl _ (h.2.2.2 hy.1).2⟩
    · change (w-e ≤ z.1 ∧ z.1 ≤ 1-e) ∧ z.2 = 1 at hi
      rcases hi with ⟨hx,hy⟩
      rw [hy]
      exact ⟨Or.inr ⟨hx,hw'.le,le_rfl⟩,fun h => lt_irrefl _ h.2.1⟩
    · change z.1 = w-e ∧ w ≤ z.2 ∧ z.2 ≤ 1 at hi
      rcases hi with ⟨hx,hy⟩
      rw [hx]
      exact ⟨Or.inr ⟨⟨le_rfl,by linarith only [hw']⟩,hy⟩,fun h => lt_irrefl _ (h.2.2.2 hy.1).1⟩
    · change (0 ≤ z.1 ∧ z.1 ≤ w-e) ∧ z.2 = w at hi
      rcases hi with ⟨hx,hy⟩
      rw [hy]
      exact ⟨Or.inl ⟨⟨hx.1,hx.2.trans (sub_le_self _ he.le)⟩,hw.le,le_rfl⟩,
        fun h => (not_lt_of_ge hx.2) (h.2.2.2 le_rfl).1⟩
    · change z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ w at hi
      rcases hi with ⟨hx,hy⟩
      rw [hx]
      exact ⟨Or.inl ⟨⟨le_rfl,hw.le⟩,hy⟩,fun h => lt_irrefl _ (h.2.2.1 hy.2).1⟩

set_option maxHeartbeats 2000000 in
lemma simple_poly {e : ℝ} (he : 0 < e) (he' : e < w) : (∀ i j : Fin 8, i ≠ j → ∀ x ∈ (poly e).edge i ∩ (poly e).edge j,
    ((poly e).next i = j ∧ x = (poly e).vertex j) ∨ ((poly e).next j = i ∧ x = (poly e).vertex i)) := by
  intro i j hij z hz
  have h₁ := (edge_mem he' z i).mp hz.1
  have h₂ := (edge_mem he' z j).mp hz.2
  clear hz
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  clear hij
  suffices h : ((i.val+1)%8 = j.val ∧ z = verts e j) ∨ ((j.val+1)%8 = i.val ∧ z = verts e i) by
    exact h.imp (fun ⟨h,hz⟩ => ⟨Fin.ext ((next_val e i).trans h),hz⟩)
      (fun ⟨h,hz⟩ => ⟨Fin.ext ((next_val e j).trans h),hz⟩)
  simp only [Prod.ext_iff]
  norm_num [w] at he'
  fin_cases i <;> fin_cases j <;> (try norm_num at hn) <;>
    norm_num [edgeData,w] at h₁ h₂ <;> norm_num [verts,w] <;>
    (try simp only [and_assoc] at h₁ h₂) <;> rcases h₁ with ⟨_,_,_⟩ <;> rcases h₂ with ⟨_,_,_⟩ <;>
    first | linarith | (constructor <;> linarith)

lemma valid_poly {e : ℝ} (he : 0 < e) (he' : e < w) : (poly e).Valid :=
  ⟨box he he',regular_poly e,connected_poly he he',boundary he he',vertex_inj he he',ortho,altern he',simple_poly he he'⟩

set_option maxHeartbeats 2000000 in
lemma parallel_ge {e : ℝ} (he : 0 < e) (he' : e < w) (d : ℝ) (hd : d ∈ (poly e).visibleDistances) : w ≤ d := by
  rcases hd with ⟨i,j,u,v,hij,hu,hv,_,hd⟩
  change Fin 8 at i j
  rw [edge_o he'] at hu hv
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  clear hij
  rcases hd with ⟨hi,hj,hxy,rfl⟩ | ⟨hi,hj,hxy,rfl⟩
  · rw [vert_iff he' i] at hi
    rw [vert_iff he' j] at hj
    have h₁ := le_abs_self (u.1-v.1)
    have h₂ := neg_le_abs (u.1-v.1)
    fin_cases i <;> fin_cases j <;> (try norm_num at hn) <;> (try norm_num at hi) <;>
      (try norm_num at hj) <;> norm_num [edgeOpen,w] at hu hv <;> norm_num [w] at he' ⊢ <;>
      rcases hu with ⟨_,_,_⟩ <;> rcases hv with ⟨_,_,_⟩ <;> linarith
  · rw [vert_iff he' i] at hi
    rw [vert_iff he' j] at hj
    have h₁ := le_abs_self (u.2-v.2)
    have h₂ := neg_le_abs (u.2-v.2)
    fin_cases i <;> fin_cases j <;> (try norm_num at hn) <;> (try norm_num at hi) <;>
      (try norm_num at hj) <;> norm_num [edgeOpen,w] at hu hv <;> norm_num [w] at he' ⊢ <;>
      rcases hu with ⟨⟨_,_⟩,_⟩ <;> rcases hv with ⟨⟨_,_⟩,_⟩ <;> linarith

lemma distances {e : ℝ} (he : 0 < e) (he' : e < w) : IsLeast (poly e).visibleDistances w := by
  refine ⟨?_, fun d hd => parallel_ge he he' d hd⟩
  refine ⟨(7 : Fin 8),(1 : Fin 8),(0,1/4),(w,1/4),?_,?_,?_,?_,Or.inl ⟨?_,?_,rfl,?_⟩⟩
  · intro h
    have hh := congrArg Fin.val h
    change (7 : ℕ) = 1 at hh
    omega
  · exact (edge_o he' _ (7 : Fin 8)).mpr (by change (0:ℝ) = 0 ∧ 0 < (1:ℝ)/4 ∧ 1/4 < w; norm_num)
  · exact (edge_o he' _ (1 : Fin 8)).mpr (by change w = w ∧ 0 < (1:ℝ)/4 ∧ 1/4 < w; norm_num)
  · intro z hz
    obtain ⟨hx,hy⟩ := (hsegO (c := 1/4) (a := 0) (b := w) (by norm_num) z).mp hz
    apply (mem_int he he' z).mpr
    rw [hy]
    exact ⟨by norm_num,by norm_num,fun _ => hx,fun h => ((not_le_of_gt (by norm_num : (1:ℝ)/4 < w)) h).elim⟩
  · exact (vert_iff he' (7 : Fin 8)).mpr (by decide)
  · exact (vert_iff he' (1 : Fin 8)).mpr (by decide)
  · change w = |0-w|
    norm_num [w]

lemma noVert {e : ℝ} (he' : e < w) :
    ∀ (i : Fin ((poly e).size+4)) z, z ∈ (poly e).openEdge i → z.2 = w → ¬ (poly e).vertical i := by
  change ∀ (i : Fin 8) _, _
  intro i z hi hz
  rw [edge_o he'] at hi
  rw [vert_iff he' i]
  fin_cases i <;> norm_num [edgeOpen] at hi ⊢ <;> grind only

lemma walls {e : ℝ} (he : 0 < e) (he' : e < w) :
    ∀ (i : Fin ((poly e).size+4)) (z : Point), z ∈ (poly e).openEdge i →
      ((poly e).vertical i → ∃ (m : ℤ) (d : ℝ), |(m : ℝ)| ≤ 2 ∧ |d| ≤ e ∧ z.1 = (m : ℝ)/2+d) ∧
      (¬ (poly e).vertical i → ∃ m : ℤ, |(m : ℝ)| ≤ 2 ∧ z.2 = (m : ℝ)/2) := by
  change ∀ (i : Fin 8) _, _
  intro i z hi
  rw [edge_o he'] at hi
  rw [vert_iff he' i]
  fin_cases i <;> norm_num [edgeOpen] at hi ⊢
  · exact ⟨0, by norm_num [hi.2]⟩
  · exact ⟨1,by norm_num,0,by norm_num [hi.1,he.le,w]⟩
  · exact ⟨1,by norm_num [hi.2,w]⟩
  · exact ⟨2,by norm_num,-e,by norm_num [hi.1, abs_of_pos he, sub_eq_add_neg]⟩
  · exact ⟨2,by norm_num [hi.2]⟩
  · exact ⟨1,by norm_num,-e,by norm_num [hi.1, abs_of_pos he,w,sub_eq_add_neg]⟩
  · exact ⟨1,by norm_num [hi.2,w]⟩
  · exact ⟨0,by norm_num,0,by norm_num [hi.1,he.le]⟩

@[local simp] lemma sfst (a : ℝ) (b : Point) : (a • b).1 = a*b.1 := rfl
@[local simp] lemma ssnd (a : ℝ) (b : Point) : (a • b).2 = a*b.2 := rfl

def blend (a b : Point) (t : ℝ) : Point := (1-t) • a + t • b

lemma in_blend {a b z : Point} (hz : z ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = blend a b t := by
  rcases hz with ⟨u,t,hu,ht,hs,rfl⟩
  refine ⟨t,ht,by linarith,?_⟩
  rw [blend, show 1-t=u by linarith]

lemma seg_blend {a b : Point} {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    blend a b t ∈ openSegment ℝ a b :=
  ⟨1-t,t,by linarith,ht,by ring,rfl⟩

noncomputable def slope (e : ℝ) (m : ℕ) : ℝ := w / ((m : ℝ) + 1/4 - e/2)
noncomputable def rise (e : ℝ) (m : ℕ) : ℝ := slope e m * (1/4+e/2)
noncomputable def src : Point := (1/4,0)
noncomputable def dst (η : ℝ) : Point := (3/4,w+η)
noncomputable def route (e : ℝ) (m : ℕ) : ℕ → Point
  | 0 => src
  | a+1 => if a < 2*m then ((if a%2 = 0 then w else 0), slope e m * ((a : ℝ)/2+1/4)) else dst (rise e m)
noncomputable def stepLen (m a : ℕ) : ℝ := if a = 0 then 1/4 else if a = 2*m then 3/4 else w

lemma slope_info {e : ℝ} {m : ℕ} (hm : 0 < m) (he : e < 1/8) :
    0 < slope e m ∧ slope e m * ((m : ℝ)+1/4-e/2) = w := by
  have hmc : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ)+1/4-e/2 := by linarith
  exact ⟨div_pos (by norm_num [w]) hd, div_mul_cancel₀ _ hd.ne'⟩

lemma rise_small {e q : ℝ} (he : 0 < e) (he' : e < 1/8) (hq : 0 < q) :
    ∃ m : ℕ, 0 < m ∧ rise e m < q := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1/q+1)
  have hmq := (div_lt_iff₀ hq).mp (show 1/q < (m : ℝ) by linarith)
  have hm₀ : 0 < m := by
    have : 0 < (1:ℝ)/q := by positivity
    exact_mod_cast (show 0 < (m : ℝ) by linarith)
  use m, hm₀
  obtain ⟨hs, hf⟩ := slope_info hm₀ he'
  have hh : slope e m * (m : ℝ) < 1 := by
    have := mul_pos hs (show 0 < (1:ℝ)/4-e/2 by linarith)
    norm_num [w] at hf
    nlinarith
  have hsq : slope e m < q := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ m)
    nlinarith
  unfold rise
  have hh' := mul_pos hs (show 0 < 1-((1:ℝ)/4+e/2) by linarith)
  nlinarith

lemma route_motion {e : ℝ} {m : ℕ} (hm : 0 < m) (he : e < 1/8) (a : ℕ) (ha : a ≤ 2*m) :
    route e m (a+1) - route e m a =
      (if a%2=0 then stepLen m a else -stepLen m a, slope e m * stepLen m a) := by
  obtain ⟨hs,hf⟩ := slope_info hm he
  rcases a with _ | a
  · norm_num [route, src, stepLen, show 0 < 2*m by omega, w, Prod.mk_sub_mk]
  · by_cases h : a+1 < 2*m
    · have h' : a < 2*m := by omega
      have hne : a+1 ≠ 2*m := by omega
      simp only [route, if_pos h, if_pos h', stepLen, Nat.succ_ne_zero, if_false, hne]
      by_cases hp : a%2=0
      · have hp' : (a+1)%2 ≠ 0 := by omega
        simp only [hp, hp', if_true, if_false, Prod.mk_sub_mk, Nat.cast_add, Nat.cast_one]
        apply Prod.ext <;> simp only <;> ring
      · have hp' : (a+1)%2 = 0 := by omega
        simp only [hp, hp', if_true, if_false, Prod.mk_sub_mk, Nat.cast_add, Nat.cast_one]
        apply Prod.ext <;> simp only <;> ring
    · have hlast : a+1 = 2*m := by omega
      have h' : a < 2*m := by omega
      have hp : a%2 ≠ 0 := by omega
      have hp' : (a+1)%2 = 0 := by omega
      have hcast : (a : ℝ)+1 = 2*(m : ℝ) := by exact_mod_cast hlast
      simp only [route, if_neg h, if_pos h', if_neg hp, if_pos hp', stepLen, Nat.succ_ne_zero,
        if_false, if_pos hlast, dst, rise, Prod.mk_sub_mk]
      apply Prod.ext
      · norm_num
      · change w + slope e m * (1/4+e/2) - slope e m * ((a:ℝ)/2+1/4) = slope e m * (3/4)
        rw [show (a:ℝ)/2+1/4 = (m:ℝ)-1/4 by linarith]
        linear_combination -hf

lemma route_low {e : ℝ} {m : ℕ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8)
    {a : ℕ} (ha : a < 2*m) : 0 < (route e m (a+1)).2 ∧ (route e m (a+1)).2 < w := by
  obtain ⟨hs,hf⟩ := slope_info hm he'
  have ha' : (a : ℝ)+1 ≤ 2*(m : ℝ) := by exact_mod_cast (show a+1 ≤ 2*m by omega)
  simp only [route, if_pos ha]
  change 0 < slope e m * ((a:ℝ)/2+1/4) ∧ slope e m * ((a:ℝ)/2+1/4) < w
  refine ⟨mul_pos hs (by positivity), ?_⟩
  rw [← hf]
  exact mul_lt_mul_of_pos_left (by linarith) hs

lemma route_last {e : ℝ} {m : ℕ} (hm : 0 < m) :
    route e m (2*m) = (0,slope e m * ((m : ℝ)-1/4)) := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 2*m = a+1 := ⟨2*m-1,by omega⟩
  have hcast : 2*(m:ℝ) = (a:ℝ)+1 := by exact_mod_cast ha
  conv_lhs => rw [ha]
  simp only [route, if_pos (show a<2*m by omega), if_neg (show a%2≠0 by omega)]
  rw [show (a:ℝ)/2+1/4 = (m:ℝ)-1/4 by linarith]

lemma straight_bottom (a b : Point) (ha : 0 ≤ a.1 ∧ a.1 ≤ w ∧ 0 ≤ a.2 ∧ a.2 < w)
    (hb : 0 ≤ b.1 ∧ b.1 ≤ w ∧ 0 < b.2 ∧ b.2 < w) (hne : a.1 ≠ b.1)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < (blend a b t).1 ∧ (blend a b t).1 < w ∧ 0 < (blend a b t).2 ∧ (blend a b t).2 < w := by
  have aux (u v c : ℝ) (hu : u ≤ c) (hv : v ≤ c) (h : u ≠ v) : (1-t)*u + t*v < c := by
    have h₁ := mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hu)
    have h₂ := mul_nonneg ht.le (sub_nonneg.mpr hv)
    rcases lt_or_gt_of_ne h with hh | hh
    · have h₃ := mul_pos (show 0 < 1-t by linarith) (show 0 < c-u by linarith)
      nlinarith only [h₂,h₃]
    · have h₃ := mul_pos ht (show 0 < c-v by linarith)
      nlinarith only [h₁,h₃]
  simp only [blend, Prod.fst_add, Prod.snd_add, sfst, ssnd]
  have h₂ := aux (-a.1) (-b.1) 0 (by linarith [ha.1]) (by linarith [hb.1]) (by simpa using hne)
  have h₃ := aux a.1 b.1 w ha.2.1 hb.2.1 hne
  have h₄ := mul_nonneg (show 0 ≤ 1-t by linarith) ha.2.2.1
  have h₅ := mul_pos ht hb.2.2.1
  have h₆ := mul_pos ht (sub_pos.mpr hb.2.2.2)
  have h₇ := mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr ha.2.2.2.le)
  exact ⟨by linarith only [h₂],h₃,by linarith only [h₄,h₅],by linarith only [h₆,h₇]⟩

set_option maxHeartbeats 1000000 in
lemma construction {e : ℝ} {m : ℕ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8)
    (hη : rise e m < 1/4) : (poly e).HasPath src (dst (rise e m)) (2*m) := by
  classical
  obtain ⟨hs,hf⟩ := slope_info hm he'
  have hη₀ : 0 < rise e m := mul_pos hs (by linarith)
  have hh₀ : 0 < w := by norm_num
  have hh₁ : w < 1 := by norm_num
  have hsmall : e < w := by norm_num [w]; linarith
  have htopx : (3/4 : ℝ) < 1-e := by linarith only [he']
  have htopy : w+rise e m < 1 := by norm_num [w]; linarith only [hη]
  have pos (j : ℕ) : 0 < stepLen m j := by unfold stepLen; split_ifs <;> norm_num
  refine ⟨Or.inl ?_, Or.inr ?_, route e m, rfl, ?_, ?_, ?_⟩
  · norm_num [room,src,w]
  · exact ⟨⟨(sub_le_self _ he.le).trans (by norm_num [dst,w]),htopx.le⟩,le_add_of_nonneg_right hη₀.le,htopy.le⟩
  · simp [route]
  · intro a ha
    have hlen := pos a
    have hp := congrArg Prod.fst (route_motion hm he' a ha)
    change (route e m (a+1)).1 - (route e m a).1 = _ at hp
    have hx : (route e m a).1 ≠ (route e m (a+1)).1 := by
      intro hh
      rw [hh, sub_self] at hp
      split_ifs at hp <;> linarith
    refine ⟨fun eq => hx (congrArg Prod.fst eq), ?_⟩
    intro z hz
    obtain ⟨t,ht,ht',rfl⟩ := in_blend hz
    apply (mem_int he hsmall _).mpr
    by_cases hlt : a < 2*m
    · have aux (b : ℕ) (hb : b ≤ 2*m) :
          0 ≤ (route e m b).1 ∧ (route e m b).1 ≤ w ∧ 0 ≤ (route e m b).2 ∧ (route e m b).2 < w := by
        rcases b with _ | b
        · norm_num [route,src,w]
        · have hb' : b < 2*m := by omega
          obtain ⟨hl,hr⟩ := route_low hm he he' hb'
          refine ⟨?_,?_,hl.le,hr⟩ <;> simp only [route,if_pos hb'] <;> split_ifs <;> norm_num
      have hb := aux (a+1) (by omega)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := straight_bottom _ _ (aux a ha)
        ⟨hb.1,hb.2.1,(route_low hm he he' hlt).1,hb.2.2.2⟩ hx ht ht'
      exact ⟨h₃,h₄.trans hh₁,fun _ => ⟨h₁,h₂⟩,fun h => (not_lt_of_ge h h₄).elim⟩
    · have aeq : a=2*m := by omega
      subst a
      have hend : route e m (2*m+1) = dst (rise e m) := by simp [route]
      rw [route_last hm,hend]
      simp only [blend, dst, Prod.fst_add, Prod.snd_add,sfst,ssnd,mul_zero,zero_add]
      let X := t*(3/4 : ℝ)
      let V := slope e m * ((m : ℝ)-1/4)
      let W := w+rise e m
      let Y := (1-t)*V + t*W
      change 0 < Y ∧ Y < 1 ∧ (Y ≤ w → 0 < X ∧ X < w) ∧ (w ≤ Y → w-e < X ∧ X < 1-e)
      have hX₀ : 0 < X := by dsimp [X]; positivity
      have hX₁ : X < 3/4 := by dsimp [X]; linarith
      have hY : Y = w + slope e m * (X-(w-e/2)) := by
        dsimp [X,Y,V,W,rise,w]
        dsimp [w] at hf
        linear_combination (1-t)*hf
      have h₀ : 0 < V := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact mul_pos hs (by linarith)
      have h₁ : V < w := by
        dsimp [V]
        rw [← hf]
        exact mul_lt_mul_of_pos_left (by linarith) hs
      have h₂ : 0 < Y := add_pos (mul_pos (sub_pos.mpr ht') h₀) (mul_pos ht (add_pos hh₀ hη₀))
      have h₃ : Y < 1 := by
        have hsum := add_pos (mul_pos (sub_pos.mpr ht') (sub_pos.mpr (h₁.trans hh₁))) (mul_pos ht (sub_pos.mpr htopy))
        have eq : (1-t)*(1-V) + t*(1-W) = 1-Y := by dsimp only [Y]; ring
        exact sub_pos.mp (eq ▸ hsum)
      refine ⟨h₂,h₃,?_,?_⟩
      · intro hy
        refine ⟨hX₀,?_⟩
        by_contra! hx'
        have hp := mul_pos hs (sub_pos.mpr ((sub_lt_self w (half_pos he)).trans_le hx'))
        exact (not_lt_of_ge hy) (hY.symm ▸ lt_add_of_pos_right w hp)
      · intro hy
        refine ⟨?_,hX₁.trans htopx⟩
        by_contra! hx'
        have hp := mul_neg_of_pos_of_neg hs (sub_neg.mpr (hx'.trans_lt (sub_lt_sub_left (half_lt_self he) w)))
        exact (not_lt_of_ge hy) (hY.symm ▸ add_lt_of_neg_right w hp)
  · intro a ha
    obtain ⟨hl,hr⟩ := route_low hm he he' ha
    have hv (i : Fin 8) (hi : (poly e).vertical i) :
        route e m (a+2)-route e m (a+1) = (stepLen m (a+1) / stepLen m a) •
          (poly e).reflect i (route e m (a+1)-route e m a) := by
      have heq := div_mul_cancel₀ (stepLen m (a+1)) (pos a).ne'
      rw [route_motion hm he' (a+1) (by omega), route_motion hm he' a ha.le]
      simp only [Polygon.reflect, if_pos hi]
      by_cases hp : a%2=0
      · have hp' : (a+1)%2≠0 := by omega
        simp only [hp,hp',if_true,if_false]
        apply Prod.ext
        · simp only [sfst]; linear_combination heq
        · simp only [ssnd]; linear_combination -(slope e m)*heq
      · have hp' : (a+1)%2=0 := by omega
        simp only [hp,hp',if_true,if_false]
        apply Prod.ext
        · simp only [sfst]; linear_combination -heq
        · simp only [ssnd]; linear_combination -(slope e m)*heq
    have hp := div_pos (pos (a+1)) (pos a)
    by_cases parity : a%2=0
    · have vR := (vert_iff hsmall (1 : Fin 8)).mpr (by decide)
      refine ⟨(1 : Fin 8),_,(edge_o hsmall _ (1 : Fin 8)).mpr ?_,hp,hv _ vR⟩
      exact ⟨by simp [route,ha,parity],hl,hr⟩
    · have vL := (vert_iff hsmall (7 : Fin 8)).mpr (by decide)
      refine ⟨(7 : Fin 8),_,(edge_o hsmall _ (7 : Fin 8)).mpr ?_,hp,hv _ vL⟩
      exact ⟨by simp [route,ha,parity],hl,hr⟩

structure Axis where
  s : ℤ
  n : ℤ
  r : ℝ

def Axis.act (f : Axis) (x : ℝ) : ℝ := (f.s : ℝ) * x + f.n + f.r

def Axis.good (f : Axis) (j : ℕ) (e : ℝ) : Prop :=
  (f.s = 1 ∨ f.s = -1) ∧ |(f.n : ℝ)| ≤ 2*j ∧ |f.r| ≤ 2*j*e

def Axis.flip (f : Axis) (m : ℤ) (d : ℝ) : Axis :=
  ⟨-f.s, f.n + f.s*m, f.r + 2*(f.s : ℝ)*d⟩

lemma Axis.keep {f : Axis} {j : ℕ} {e : ℝ} (he : 0 ≤ e) (h : f.good j e) :
    f.good (j+1) e := by
  rcases h with ⟨hs, hn, hr⟩
  refine ⟨hs, ?_, ?_⟩ <;> push_cast <;> linarith

lemma Axis.flip_good {f : Axis} {j : ℕ} {e d : ℝ} {m : ℤ} (h : f.good j e)
    (hm : |(m : ℝ)| ≤ 2) (hd : |d| ≤ e) : (f.flip m d).good (j+1) e := by
  rcases h with ⟨hs, hn, hr⟩
  have hs' : |(f.s : ℝ)| = 1 := by rcases hs with hh | hh <;> norm_num [hh]
  refine ⟨?_, ?_, ?_⟩
  · rcases hs with hh | hh <;> simp [Axis.flip, hh]
  · simp only [Axis.flip, Int.cast_add, Int.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      |(f.n : ℝ) + (f.s : ℝ)*m| ≤ |(f.n : ℝ)| + |(f.s : ℝ)*m| := abs_add_le ..
      _ ≤ 2*((j : ℝ)+1) := by rw [abs_mul, hs', one_mul]; linarith
  · simp only [Axis.flip, Nat.cast_add, Nat.cast_one]
    calc
      |f.r + 2*(f.s : ℝ)*d| ≤ |f.r| + |2*(f.s : ℝ)*d| := abs_add_le ..
      _ ≤ 2*((j : ℝ)+1)*e := by rw [abs_mul, abs_mul, hs', mul_one, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]; linarith

lemma Axis.flip_act (f : Axis) (m : ℤ) (d u b : ℝ) (hb : b = (m : ℝ)/2 + d) :
    (f.flip m d).act u = 2*f.act b - f.act u := by
  simp only [Axis.flip, Axis.act, Int.cast_neg, Int.cast_add, Int.cast_mul]
  rw [hb]; ring

def pic (f g : Axis) (p : Point) : Point := (f.act p.1,g.act p.2)

def aligned (x v : Point) (f g : Axis) (p q : Point) : Prop :=
  ∃ u t : ℝ, pic f g p = x + u • v ∧ pic f g q = x + t • v

lemma extend_line {x v a b c : Point} {f g f' g' : Axis} {t : ℝ}
    (h : aligned x v f g a b) (h₁ : pic f' g' b = pic f g b)
    (h₂ : pic f' g' c - pic f' g' b = t • (pic f g b - pic f g a)) :
    aligned x v f' g' b c := by
  obtain ⟨u, s, hu, hs⟩ := h
  refine ⟨s, s+t*(s-u), h₁.trans hs, ?_⟩
  rw [h₁, hu, hs] at h₂
  rw [sub_eq_iff_eq_add.mp h₂]
  apply Prod.ext <;> simp only [sfst,ssnd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring

lemma unfold_aux (P : Polygon) (e : ℝ) (he : 0 ≤ e) (p : ℕ → Point) (k : ℕ)
    (walls : ∀ (i : Fin (P.size+4)) (z : Point), z ∈ P.openEdge i →
      (P.vertical i → ∃ (m : ℤ) (d : ℝ), |(m : ℝ)| ≤ 2 ∧ |d| ≤ e ∧ z.1 = (m : ℝ)/2+d) ∧
      (¬ P.vertical i → ∃ m : ℤ, |(m : ℝ)| ≤ 2 ∧ z.2 = (m : ℝ)/2))
    (bounces : ∀ a < k, ∃ (i : Fin (P.size + 4)) (t : ℝ),
      p (a + 1) ∈ P.openEdge i ∧ 0 < t ∧
      p (a + 2) - p (a + 1) = t • P.reflect i (p (a + 1) - p a)) :
    ∀ j ≤ k, ∃ f g, f.good j e ∧ g.good j 0 ∧ aligned (p 0) (p 1 - p 0) f g (p j) (p (j+1)) := by
  classical
  intro j
  induction j with
  | zero =>
    intro hj
    refine ⟨⟨1,0,0⟩, ⟨1,0,0⟩, by simp [Axis.good], by simp [Axis.good], 0, 1, ?_, ?_⟩
    · simp [pic, Axis.act]
    · simp [pic, Axis.act]
  | succ j ih =>
    intro hj
    obtain ⟨f,g,hf,hg,ha⟩ := ih (by omega)
    obtain ⟨i,t,hi,ht,hr⟩ := bounces j (by omega)
    obtain ⟨hv,hh⟩ := walls i (p (j+1)) hi
    by_cases hvi : P.vertical i
    · obtain ⟨m,d,hm,hd,hb⟩ := hv hvi
      refine ⟨f.flip m d,g,Axis.flip_good hf hm hd,Axis.keep (by norm_num) hg,extend_line (t := t) ha ?_ ?_⟩
      · apply Prod.ext
        · change (f.flip m d).act (p (j+1)).1 = f.act (p (j+1)).1
          rw [Axis.flip_act f m d _ _ hb]; ring
        · rfl
      · have h₁ := congrArg Prod.fst hr
        have h₂ := congrArg Prod.snd hr
        simp only [Polygon.reflect, if_pos hvi, sfst,ssnd,Prod.fst_sub, Prod.snd_sub] at h₁ h₂
        apply Prod.ext
        · simp only [pic, Prod.fst_sub, sfst]
          rw [Axis.flip_act f m d _ _ hb, Axis.flip_act f m d _ _ hb]
          unfold Axis.act
          linear_combination -(f.s : ℝ) * h₁
        · simp only [pic, Prod.snd_sub, ssnd, Axis.act]
          linear_combination (g.s : ℝ) * h₂
    · obtain ⟨m,hm,hb⟩ := hh hvi
      have hb' : (p (j+1)).2 = (m : ℝ)/2 + 0 := by simpa
      refine ⟨f,g.flip m 0,Axis.keep he hf,Axis.flip_good hg hm (by norm_num),extend_line (t := t) ha ?_ ?_⟩
      · apply Prod.ext
        · rfl
        · change (g.flip m 0).act (p (j+1)).2 = g.act (p (j+1)).2
          rw [Axis.flip_act g m 0 _ _ hb']; ring
      · have h₁ := congrArg Prod.fst hr
        have h₂ := congrArg Prod.snd hr
        simp only [Polygon.reflect, if_neg hvi, sfst,ssnd,Prod.fst_sub, Prod.snd_sub] at h₁ h₂
        apply Prod.ext
        · simp only [pic, Prod.fst_sub, sfst, Axis.act]
          linear_combination (f.s : ℝ) * h₁
        · simp only [pic, Prod.snd_sub, ssnd]
          rw [Axis.flip_act g m 0 _ _ hb', Axis.flip_act g m 0 _ _ hb']
          unfold Axis.act
          linear_combination -(g.s : ℝ) * h₂

lemma crossing (P : Polygon) (p : ℕ → Point) (k : ℕ)
    (h₀ : (p 0).2 < w) (h₁ : w < (p (k+1)).2)
    (noVert : ∀ (i : Fin (P.size+4)) z, z ∈ P.openEdge i → z.2 = w → ¬ P.vertical i)
    (bounces : ∀ a < k, ∃ (i : Fin (P.size + 4)) (t : ℝ),
      p (a + 1) ∈ P.openEdge i ∧ 0 < t ∧
      p (a + 2) - p (a + 1) = t • P.reflect i (p (a + 1) - p a)) :
    ∃ j ≤ k, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (blend (p j) (p (j+1)) t).2 = w := by
  classical
  let ex : ∃ j : ℕ, w < (p j).2 := ⟨k+1,h₁⟩
  have hb := Nat.find_spec ex
  have hm := Nat.find_min' ex h₁
  generalize hfind : Nat.find ex = J at hb hm
  obtain _ | j := J
  · linarith
  have hj : (p j).2 ≤ w := le_of_not_gt (Nat.find_min ex (by omega))
  have hj' : (p j).2 < w := by
    by_contra! hh
    have heq : (p j).2 = w := le_antisymm hj hh
    obtain _ | a := j
    · linarith
    have ha : (p a).2 ≤ w := le_of_not_gt (Nat.find_min ex (by omega))
    obtain ⟨i,t,hi,ht,hr⟩ := bounces a (by omega)
    have hv := noVert i (p (a+1)) hi heq
    have hy := congrArg Prod.snd hr
    simp only [Polygon.reflect, if_neg hv, Prod.snd_sub, ssnd] at hy
    rw [heq] at hy
    have hpos : 0 ≤ w-(p a).2 := sub_nonneg.mpr ha
    have := mul_nonneg (le_of_lt ht) hpos
    nlinarith
  let t := (w - (p j).2) / ((p (j+1)).2 - (p j).2)
  have den : 0 < (p (j+1)).2 - (p j).2 := by linarith
  refine ⟨j,by omega,t,div_pos (sub_pos.mpr hj') den, (div_lt_one den).mpr (by linarith),?_⟩
  change (1-t)*(p j).2 + t*(p (j+1)).2 = w
  have ht := (div_mul_cancel₀ (w - (p j).2) den.ne')
  change t * ((p (j+1)).2 - (p j).2) = w - (p j).2 at ht
  linear_combination ht

lemma aligned_blend {x v a b : Point} {f g : Axis} {t : ℝ} (h : aligned x v f g a b) :
    ∃ l : ℝ, pic f g (blend a b t) = x + l • v := by
  obtain ⟨u,s,hu,hs⟩ := h
  use (1-t)*u+t*s
  have hc : pic f g (blend a b t) = blend (pic f g a) (pic f g b) t := by
    apply Prod.ext
    · change f.act ((1-t)*a.1+t*b.1) = (1-t)*f.act a.1+t*f.act b.1
      unfold Axis.act; ring
    · change g.act ((1-t)*a.2+t*b.2) = (1-t)*g.act a.2+t*g.act b.2
      unfold Axis.act; ring
  rw [hc, hu, hs]
  apply Prod.ext <;> simp only [blend, Prod.fst_add, Prod.snd_add, sfst, ssnd] <;> ring

lemma col_det {v u z : Point} {l m : ℝ}
    (hu : u = src + l • v) (hz : z = src + m • v) :
    (4*u.1-1)*(2*z.2) = (2*u.2)*(4*z.1-1) := by
  rw [hu,hz]
  simp only [src,Prod.fst_add, Prod.snd_add, sfst, ssnd]
  ring

lemma parity_gap (a b c d : ℤ) (ha : ∃ n : ℤ, a = 2*n+1) (hb : ∃ n : ℤ, b = 2*n+1)
    (hc : ∃ n : ℤ, c = 2*n) (hd : ∃ n : ℤ, d = 2*n+1) :
    1 ≤ |(a : ℝ)*d - (b : ℝ)*c| := by
  obtain ⟨a',rfl⟩ := ha
  obtain ⟨b',rfl⟩ := hb
  obtain ⟨c',rfl⟩ := hc
  obtain ⟨d',rfl⟩ := hd
  have eq : (2*a'+1)*(2*d'+1)-(2*b'+1)*(2*c') =
      2*(2*a'*d'+a'+d'-2*b'*c'-c')+1 := by ring
  have nz : (2*a'+1)*(2*d'+1)-(2*b'+1)*(2*c') ≠ 0 := by omega
  have : (1 : ℤ) ≤ |(2*a'+1)*(2*d'+1)-(2*b'+1)*(2*c')| := by
    have := abs_pos.mpr nz
    omega
  exact_mod_cast this

lemma small_det {a b c d u v s t M E : ℝ}
    (hm : 0 ≤ M) (he : 0 ≤ E) (he' : E ≤ 1) (small : (3*M+1)*E < 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hd : |d| ≤ M)
    (hu : |u-a| ≤ E) (hs : |s-c| ≤ E) (ht : |t-d| ≤ E)
    (hv : v = b) (hdet : u*t = v*s) : |a*d-b*c| < 1 := by
  subst v
  have huc : |u| ≤ M+E := by
    have hh := abs_add_le a (u-a)
    rw [show a+(u-a)=u by ring] at hh
    linarith
  have hrew : a*d-b*c = (a-u)*d + u*(d-t) + b*(s-c) := by linear_combination hdet
  have hh₁ : |(a-u)*d| ≤ E*M := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hu hd (abs_nonneg _) he
  have hh₂ : |u*(d-t)| ≤ (M+E)*E := by
    rw [abs_mul, abs_sub_comm d t]
    exact mul_le_mul huc ht (abs_nonneg _) (by linarith)
  have hh₃ : |b*(s-c)| ≤ M*E := by
    rw [abs_mul]
    exact mul_le_mul hb hs (abs_nonneg _) hm
  rw [hrew]
  have h := abs_add_le ((a-u)*d + u*(d-t)) (b*(s-c))
  have h' := abs_add_le ((a-u)*d) (u*(d-t))
  have hEE := mul_le_mul_of_nonneg_right he' he
  nlinarith

lemma read_cross {f g : Axis} {k : ℕ} {e : ℝ} {z : Point} (hf : f.good k e) (hg : g.good k 0)
    (he : 0 ≤ e) (hz : |z.1-w| ≤ e) (hy : z.2 = w) :
    ∃ a b : ℤ, (∃ n : ℤ, a = 2*n+1) ∧ (∃ n : ℤ, b = 2*n+1) ∧
      |(a:ℝ)| ≤ 10*((k:ℝ)+1) ∧ |(b:ℝ)| ≤ 10*((k:ℝ)+1) ∧
      |4*(pic f g z).1-1-a| ≤ 8*((k:ℝ)+1)*e ∧ 2*(pic f g z).2 = (b:ℝ) := by
  obtain ⟨fs,fn,fr⟩ := hf
  obtain ⟨gs,gn,gr⟩ := hg
  have g0 : g.r = 0 := by simpa using gr
  refine ⟨2*f.s+4*f.n-1, g.s+2*g.n, ⟨f.s+2*f.n-1,by ring⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases gs with hh | hh
    · exact ⟨g.n,by rw [hh]; ring⟩
    · exact ⟨g.n-1,by rw [hh]; ring⟩
  · rw [abs_le] at fn ⊢
    rcases fs with hh | hh <;> push_cast <;> norm_num [hh] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [abs_le] at gn ⊢
    rcases gs with hh | hh <;> push_cast <;> norm_num [hh] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · change |4*f.act z.1-1-↑(2*f.s+4*f.n-1)| ≤ _
    have hh : 4*f.act z.1-1-↑(2*f.s+4*f.n-1) = 4*((f.s:ℝ)*(z.1-w)+f.r) := by
      unfold Axis.act
      push_cast
      dsimp [w]
      ring
    rw [hh,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    have hab := abs_add_le ((f.s:ℝ)*(z.1-w)) f.r
    have hs : |(f.s:ℝ)| = 1 := by rcases fs with hh | hh <;> norm_num [hh]
    rw [abs_mul,hs,one_mul] at hab
    nlinarith
  · change 2*g.act z.2 = ↑(g.s+2*g.n)
    rw [hy]
    unfold Axis.act
    push_cast
    rw [g0]
    dsimp [w]
    ring

lemma read_end {f g : Axis} {k : ℕ} {e η : ℝ} (hf : f.good k e) (hg : g.good k 0) (hη : 0 ≤ η) :
    ∃ c d : ℤ, (∃ n : ℤ, c = 2*n) ∧ (∃ n : ℤ, d = 2*n+1) ∧
      |(d:ℝ)| ≤ 10*((k:ℝ)+1) ∧
      |4*(pic f g (dst η)).1-1-c| ≤ 8*(k:ℝ)*e ∧ |2*(pic f g (dst η)).2-d| ≤ 2*η := by
  obtain ⟨fs,fn,fr⟩ := hf
  obtain ⟨gs,gn,gr⟩ := hg
  have g0 : g.r = 0 := by simpa using gr
  refine ⟨3*f.s+4*f.n-1, g.s+2*g.n, ?_, ?_, ?_, ?_, ?_⟩
  · rcases fs with hh | hh
    · exact ⟨2*f.n+1,by rw [hh]; ring⟩
    · exact ⟨2*f.n-2,by rw [hh]; ring⟩
  · rcases gs with hh | hh
    · exact ⟨g.n,by rw [hh]; ring⟩
    · exact ⟨g.n-1,by rw [hh]; ring⟩
  · rw [abs_le] at gn ⊢
    rcases gs with hh | hh <;> push_cast <;> norm_num [hh] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · change |4*f.act (3/4)-1-↑(3*f.s+4*f.n-1)| ≤ _
    have hh : 4*f.act (3/4)-1-↑(3*f.s+4*f.n-1) = 4*f.r := by unfold Axis.act; push_cast; ring
    rw [hh,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    nlinarith
  · change |2*g.act (w+η)-↑(g.s+2*g.n)| ≤ _
    have hh : 2*g.act (w+η)-↑(g.s+2*g.n) = 2*(g.s:ℝ)*η := by
      unfold Axis.act; push_cast; rw [g0]; dsimp [w]; ring
    rw [hh, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hη]
    rcases gs with hh | hh <;> norm_num [hh]

set_option maxHeartbeats 1000000 in
lemma no_short {e η : ℝ} {N k : ℕ} (he : 0 < e) (he' : e < w) (hη : 0 < η) (hk : k ≤ N)
    (hE : 8*((N:ℝ)+1)*e+2*η ≤ 1)
    (hsmall : (3*(10*((N:ℝ)+1))+1)*(8*((N:ℝ)+1)*e+2*η) < 1) :
    ¬ (poly e).HasPath src (dst η) k := by
  rintro ⟨_,_,p,hp₀,hpend,hsegs,hbounces⟩
  have h₀ : (p 0).2 < w := by rw [hp₀]; norm_num [src,w]
  have h₁ : w < (p (k+1)).2 := by rw [hpend]; exact lt_add_of_pos_right _ hη
  obtain ⟨j,hj,t,ht,ht',hy⟩ := crossing (poly e) p k h₀ h₁ (noVert he') hbounces
  let z := blend (p j) (p (j+1)) t
  change z.2 = w at hy
  have zi := (mem_int he he' z).mp ((hsegs j hj).2 (seg_blend ht ht'))
  have hz : |z.1-w| ≤ e := abs_le.mpr ⟨by linarith [(zi.2.2.2 hy.ge).1],by linarith [(zi.2.2.1 hy.le).2]⟩
  have U := unfold_aux (poly e) e he.le p k (walls he he') hbounces
  obtain ⟨f,g,hf,hg,ha⟩ := U j hj
  obtain ⟨f',g',hf',hg',ha'⟩ := U k le_rfl
  obtain ⟨l,hl⟩ := aligned_blend (t := t) ha
  obtain ⟨_,l',_,hl'⟩ := ha'
  change pic f g z = p 0 + l • (p 1 - p 0) at hl
  rw [hp₀] at hl hl'
  rw [hpend] at hl'
  have hdet := col_det hl hl'
  obtain ⟨a,b,pa,pb,hA,hB,hC,hY⟩ := read_cross hf hg he.le hz hy
  obtain ⟨c,d,pc,pd,hD,hF,hG⟩ := read_end hf' hg' hη.le
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj.trans hk
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hm : 0 ≤ 10*((N:ℝ)+1) := by positivity
  have hEn : 0 ≤ 8*((N:ℝ)+1)*e+2*η := by positivity
  have hCE : |4*(pic f g z).1-1-(a:ℝ)| ≤ 8*((N:ℝ)+1)*e+2*η := by
    nlinarith only [hC,hη,mul_nonneg (sub_nonneg.mpr hjN) he.le]
  have hFE : |4*(pic f' g' (dst η)).1-1-(c:ℝ)| ≤ 8*((N:ℝ)+1)*e+2*η := by
    nlinarith only [hF,hη,he,mul_nonneg (sub_nonneg.mpr hkN) he.le]
  have hGE : |2*(pic f' g' (dst η)).2-(d:ℝ)| ≤ 8*((N:ℝ)+1)*e+2*η := by
    have : 0 ≤ 8*((N:ℝ)+1)*e := by positivity
    linarith
  have h := small_det hm hEn hE hsmall (by linarith only [hA,hjN]) (by linarith only [hB,hjN])
    (by linarith only [hD,hkN]) hCE hFE hGE hY hdet
  exact (not_lt_of_ge (parity_gap a b c d pa pb pc pd)) h

end Portal
open Portal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444410.main) := by
  rintro ⟨bound,hbound⟩
  let N := bound w
  let L : ℝ := (N : ℝ)+1
  let M : ℝ := 10*L
  let q : ℝ := 1/(4*M+4)
  let e : ℝ := q/(16*L)
  have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hL' : 0 < L := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hden : 0 < 4*M+4 := by positivity
  have hq : 0 < q := div_pos (by norm_num) hden
  have hq' : q ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have he : 0 < e := div_pos hq (by positivity)
  have hmul : e*(16*L) = q := div_mul_cancel₀ q (mul_pos (by norm_num) hL').ne'
  have he' : e < 1/8 := by
    nlinarith only [hmul,hq',mul_nonneg he.le (show 0 ≤ L-1 by linarith)]
  have hew : e < w := by norm_num [w]; linarith
  obtain ⟨m,hm,hm'⟩ := rise_small he he' (show 0 < q/4 by positivity)
  let η := rise e m
  have hη : 0 < η := mul_pos (slope_info hm he').1 (by linarith)
  have hη' : η < q/4 := hm'
  have hreach := construction hm he he' (show η < 1/4 by linarith)
  obtain ⟨k,hk,hpath⟩ := hbound (poly e) w src (dst η) (valid_poly he hew) (distances he hew) ⟨2*m,hreach⟩
  have h8 : 8*L*e = q/2 := by linear_combination hmul / 2
  have hE : 8*L*e+2*η < q := by rw [h8]; linarith only [hη']
  have hE₀ : 0 ≤ 8*L*e+2*η := by positivity
  have ht := (lt_div_iff₀ hden).mp (show 8*L*e+2*η < 1/(4*M+4) from hE)
  have ht' : (3*M+1)*(8*L*e+2*η) < 1 :=
    (mul_le_mul_of_nonneg_right (show 3*M+1 ≤ 4*M+4 by linarith) hE₀).trans_lt (by simpa only [mul_comm] using ht)
  exact no_short he hew hη (show k ≤ N from hk) (hE.le.trans hq') ht' hpath