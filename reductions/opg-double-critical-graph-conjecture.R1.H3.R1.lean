import OMAReductions.R_opg_double_critical_graph_conjecture_R1

-- Reduction opg-double-critical-graph-conjecture.R1.H3.R1 of step opg-double-critical-graph-conjecture.R1.H3
-- Credit: @Falcury

/-! # Singletons and larger classes in optimal colorings

We show that every noncomplete double-critical graph has two vertex-disjoint
independent triples. The two remaining cases concern graphs with independence
number three and at least four.

First, superpose optimal colorings. A region meeting the singleton colors at
both ends of an edge must have a large class if a third singleton misses
both ends in the opposite coloring. Second, use the same count outside an
independent triple to rule out a nonadjacent pair meeting all independent
triples when these triples pairwise intersect. Finally, analyze the possible
intersections of three triples avoiding each pair of a fixed triple.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A component rooted at w in the incidence multigraph of two partitions.
The vertices of V are edges of this multigraph. -/
theorem region {α β : Type} [DecidableEq α] [DecidableEq β] (A : V → α) (B : V → β)
    (w : V) (ok : V → Prop) (good : ok w)
    (stable : ∀ v u, ok u → (A u = A v ∨ B u = B v) → ok v) :
    ∃ U : Finset V, w ∈ U ∧ (∀ u ∈ U, ok u) ∧
    (∀ v, A v ∈ U.image A → v ∈ U) ∧ (∀ v, B v ∈ U.image B → v ∈ U) ∧
    (U.image A).card + (U.image B).card ≤ U.card + 1 := by
  let P (U : Finset V) := w ∈ U ∧ (∀ u ∈ U, ok u) ∧ (U.image A).card + (U.image B).card ≤ U.card + 1
  obtain ⟨U,hU,maxU⟩ := exists_max_image (univ.filter P) card
    ⟨{w}, mem_filter.mpr ⟨mem_univ _, by simp [P,good]⟩⟩
  obtain ⟨hw,sub,hc⟩ := (mem_filter.mp hU).2
  have grow (v : V) (h : A v ∈ U.image A ∨ B v ∈ U.image B) : v ∈ U := by
    by_contra hv
    have ov : ok v := by
      rcases h with ha|hb
      · obtain ⟨u,hu,e⟩ := mem_image.mp ha
        exact stable v u (sub u hu) (.inl e)
      · obtain ⟨u,hu,e⟩ := mem_image.mp hb
        exact stable v u (sub u hu) (.inr e)
    have hi : P (insert v U) := by
      refine ⟨mem_insert_of_mem hw, ?_, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|e
        · exact ov
        · exact sub u e
      rw [image_insert, image_insert, card_insert_of_notMem hv]
      rcases h with ha|hb
      · rw [insert_eq_of_mem ha]
        have := card_insert_le (B v) (U.image B)
        omega
      · rw [insert_eq_of_mem hb]
        have := card_insert_le (A v) (U.image A)
        omega
    have := maxU _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    rw [card_insert_of_notMem hv] at this
    omega
  exact ⟨U,hw,sub,fun v h => grow v (.inl h),fun v h => grow v (.inr h),hc⟩

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype V] in
/-- Every proper coloring uses at least the chromatic number of colors. -/
theorem cost {β : Type} [DecidableEq β] (C : G.Coloring β) (S : Finset β)
    (hs : ∀ v, C v ∈ S) : G.chromaticNumber ≤ (S.card : ℕ∞) := by
  let D : G.Coloring S := Coloring.mk (fun v => ⟨C v,hs v⟩)
    fun {_ _} h e => C.valid h (congrArg Subtype.val e)
  simpa using D.colorable.chromaticNumber_le

omit [Fintype V] in
/-- On any union of optimal color classes, a different coloring cannot use fewer colors. -/
theorem splice (A B : G.Coloring α) (hc : G.chromaticNumber = (Fintype.card α : ℕ∞))
    (U : Finset V) (cl : ∀ v, A v ∈ U.image A → v ∈ U) :
    (U.image A).card ≤ (U.image B).card := by
  let C : G.Coloring (α ⊕ α) := Coloring.mk
    (fun v => if v ∈ U then Sum.inr (B v) else Sum.inl (A v)) (by
      intro v u h
      split_ifs <;> simp [A.valid h,B.valid h])
  let T := univ \ U.image A
  have h := cost C (T.image Sum.inl ∪ (U.image B).image Sum.inr) (by
    intro v
    change (if v ∈ U then Sum.inr (B v) else Sum.inl (A v)) ∈ _
    split
    · exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ ‹_›))
    · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,mt (cl v) ‹_›⟩)))
  rw [hc] at h
  have hd : Fintype.card α ≤ T.card + (U.image B).card :=
    le_trans (Nat.cast_le.mp h) ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have ht : T.card = Fintype.card α - (U.image A).card := by
    simp [T,card_sdiff_of_subset]
  have := card_le_univ (U.image A)
  omega

/-- Opposite nonadjacent singletons cannot be separated by a balanced region. -/
theorem together (A B : G.Coloring α) (hc : G.chromaticNumber = (Fintype.card α : ℕ∞))
    (U : Finset V) (cl : ∀ v, A v ∈ U.image A → v ∈ U)
    (bal : (U.image B).card ≤ (U.image A).card)
    (w : V) (hw : w ∈ U) (sw : ∀ v, B v = B w → v = w)
    (x : V) (sx : ∀ v, A v = A x → v = x) (no : ¬ G.Adj x w) : x ∈ U := by
  by_contra hx
  let C : G.Coloring α := Coloring.mk (fun v => if v = x then B w else B v) (by
    intro v u h
    split_ifs with hv hu hu
    · exact (h.ne (hv.trans hu.symm)).elim
    · intro e
      exact no (hv ▸ sw u e.symm ▸ h)
    · intro e
      exact no (hu ▸ sw v e ▸ h.symm)
    · exact B.valid h)
  have hc' := splice A C hc (insert x U) (by
    intro v hv
    rw [image_insert] at hv
    rcases mem_insert.mp hv with e|e
    · exact mem_insert.mpr (.inl (sx v e))
    · exact mem_insert_of_mem (cl v e))
  have sub : (insert x U).image C ⊆ U.image B := by
    intro c h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    change (if v = x then B w else B v) ∈ _
    split
    · exact mem_image_of_mem _ hw
    · exact mem_image_of_mem _ ((mem_insert.mp hv).resolve_left ‹_›)
  rw [image_insert,card_insert_of_notMem (mt (cl x) hx)] at hc'
  exact (Nat.not_succ_le_self _) (hc'.trans ((card_le_card sub).trans bal))

omit [Fintype V] [Fintype α] in
/-- The imbalance created by two singleton classes forces at least one
class of size three in this same region. -/
theorem large (A : V → α) (U : Finset V) (x y : V) (hx : x ∈ U) (hy : y ∈ U)
    (diff : A x ≠ A y) (sx : ∀ v, A v = A x → v = x) (sy : ∀ v, A v = A y → v = y)
    (cnt : (U.image A).card + (U.image A).card ≤ U.card + 1) :
    ∃ c ∈ U.image A, 2 < (U.filter fun v => A v = c).card := by
  let I := U.image A
  let f (c : α) := (U.filter fun v => A v = c).card
  have s : ∑ c ∈ I, f c = U.card := by
    unfold f
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun _ h => mem_image_of_mem _ h
  have one (u : V) (hu : ∀ v, A v = A u → v = u) : f (A u) ≤ 1 :=
    card_le_one.mpr fun a ha b hb =>
      (hu a (mem_filter.mp ha).2).trans (hu b (mem_filter.mp hb).2).symm
  have ix : A x ∈ I := mem_image_of_mem _ hx
  have iy : A y ∈ I.erase (A x) := mem_erase.mpr ⟨diff.symm,mem_image_of_mem _ hy⟩
  rw [← add_sum_erase _ f ix, ← add_sum_erase _ f iy] at s
  by_contra! h
  have rest : ∑ c ∈ (I.erase (A x)).erase (A y), f c ≤
      ((I.erase (A x)).erase (A y)).card * 2 := by
    simpa using sum_le_sum (s := (I.erase (A x)).erase (A y)) (f := f) (g := fun _ => 2)
      (fun c h' => h c (mem_of_mem_erase (mem_of_mem_erase h')))
  rw [card_erase_of_mem iy,card_erase_of_mem ix] at rest
  have := card_pos.mpr ⟨_,iy⟩
  rw [card_erase_of_mem ix] at this
  change I.card + I.card ≤ _ at cnt
  have ax := one x sx
  have ay := one y sy
  omega

/-- A singleton sees every other nonempty color class. -/
theorem sees (A : G.Coloring α) (hc : G.chromaticNumber = (Fintype.card α : ℕ∞))
    (x : V) (sx : ∀ v, A v = A x → v = x) (c : α) (ne : c ≠ A x) :
    ∃ v, A v = c ∧ G.Adj x v := by
  by_contra! h
  let C : G.Coloring α := Coloring.mk (fun v => if v = x then c else A v) (by
    intro v u adj
    split_ifs with hv hu hu
    · exact (adj.ne (hv.trans hu.symm)).elim
    · intro e
      exact h u e.symm (hv ▸ adj)
    · intro e
      exact h v e (hu ▸ adj.symm)
    · exact A.valid adj)
  have bd := cost C (univ.erase (A x)) (by
    intro v
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    change (if v = x then c else A v) ≠ A x
    split
    · exact ne
    · exact mt (sx v) ‹_›)
  rw [hc] at bd
  exact (not_lt_of_ge (Nat.cast_le.mp bd))
    (by simpa only [card_univ] using card_lt_card (erase_ssubset (mem_univ (A x))))

omit [Fintype V] in
/-- Optimal colorings with prescribed singleton ends. -/
theorem ends (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2) {x y : V} (xy : G.Adj x y) :
    ∃ A : G.Coloring (Option (Option (Fin k))), (∀ v, A v = A x → v = x) ∧
      (∀ v, A v = A y → v = y) := by
  let S := ({x,y} : Set V)ᶜ
  have eq := (dc.2 x y xy).trans hk
  have bound : (G.induce S).chromaticNumber ≤ (k : ℕ∞) :=
    (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp eq.le
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp bound
  let f (v : V) : Option (Option (Fin k)) :=
    if h : v ∈ S then some (some (C ⟨v,h⟩)) else if v = x then none else some none
  have fx : f x = none := by simp [f,S]
  have fy : f y = some none := by simp [f,S,xy.ne.symm]
  have sx (v : V) : f v = f x → v = x := by rw [fx]; unfold f; split_ifs <;> simp [*]
  have sy (v : V) : f v = f y → v = y := by
    rw [fy]
    unfold f
    split_ifs with h e
    · simp
    · simp
    · simpa [S,e] using h
  have valid : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v a e
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact C.valid (show (G.induce S).Adj ⟨u,hu⟩ ⟨v,hv⟩ from a)
          (by simpa only [f,dif_pos hu,dif_pos hv, Option.some.injEq] using e)
      · simp only [S, Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl|rfl
        · exact a.ne (sx u e)
        · exact a.ne (sy u e)
    · simp only [S, Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl
      · exact a.ne (sx v e.symm).symm
      · exact a.ne (sy v e.symm).symm
  exact ⟨Coloring.mk f valid,sx,sy⟩

/-- A common nonneighbor forces a large class in *every* optimal
coloring with the ends singleton. -/
theorem forced (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    {x y w : V} (xy : G.Adj x y) (xw : ¬ G.Adj x w) (yw : ¬ G.Adj y w)
    (A : G.Coloring (Option (Option (Fin k))))
    (sx : ∀ v, A v = A x → v = x) (sy : ∀ v, A v = A y → v = y) :
    ∃ c, 2 < (univ.filter fun v => A v = c).card := by
  let _ : Nontrivial V := ⟨x,y,xy.ne⟩
  obtain ⟨z,wz⟩ := dc.1.preconnected.exists_adj_of_nontrivial w
  obtain ⟨B,sw,_⟩ := ends dc hk wz
  have hc : G.chromaticNumber = (Fintype.card (Option (Option (Fin k))) : ℕ∞) := by
    rw [hk]
    simp [Fintype.card_option, add_assoc, one_add_one_eq_two]
  obtain ⟨U,hw,_,ca,cb,cnt⟩ := region A B w (fun _ => True) trivial (by simp)
  have bal := splice B A hc U cb
  have hx := together A B hc U ca bal w hw sw x sx xw
  have hy := together A B hc U ca bal w hw sw y sy yw
  obtain ⟨c,_,h⟩ := large A U x y hx hy (A.valid xy) sx sy
    ((Nat.add_le_add_left (splice A B hc U ca) _).trans cnt)
  exact ⟨c,h.trans_le (card_le_card (filter_subset_filter _ (subset_univ U)))⟩

/-- Each ordered nonedge has a private neighbor giving a forced triple.
The triple avoids the first vertex and contains a neighbor of it. -/
theorem local_triple (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    (x w : V) (ne : w ≠ x) (no : ¬ G.Adj x w) :
    ∃ a b c : V, G.Adj x a ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
  let _ : Nontrivial V := ⟨w,x,ne⟩
  have hc : G.chromaticNumber = (Fintype.card (Option (Option (Fin k))) : ℕ∞) := by
    rw [hk]
    simp [Fintype.card_option, add_assoc, one_add_one_eq_two]
  obtain ⟨z,xz⟩ := dc.1.preconnected.exists_adj_of_nontrivial x
  obtain ⟨D,sd,_⟩ := ends dc hk xz
  obtain ⟨y,ey,xy⟩ := sees D hc x sd (D w) (mt (sd w) ne)
  obtain ⟨A,sx,sy⟩ := ends dc hk xy
  obtain ⟨i,hi⟩ := forced dc hk xy no (fun h => D.valid h ey) A sx sy
  let F := univ.filter fun v => A v = i
  have eri (v) (hv : v ∈ F) : A v = i := (mem_filter.mp hv).2
  have ci : i ≠ A x := by
    intro e
    have le : F.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
      (sx p ((eri p hp).trans e)).trans (sx q ((eri q hq).trans e)).symm
    exact (not_lt_of_ge (le.trans (by decide : 1 ≤ 2))) hi
  obtain ⟨a,ea,xa⟩ := sees A hc x sx i ci
  have ha : a ∈ F := mem_filter.mpr ⟨mem_univ _,ea⟩
  have h : 1 < (F.erase a).card := by
    rw [card_erase_of_mem ha]
    change 2 < F.card at hi
    omega
  obtain ⟨b,hb,c,hc',bc⟩ := one_lt_card.mp h
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc'⟩ := mem_erase.mp hc'
  have eb := eri b hb
  have ec := eri c hc'
  refine ⟨a,b,c,xa,?_,?_,ba.symm,ca.symm,bc,fun e => A.valid e (ea.trans eb.symm),
    fun e => A.valid e (ea.trans ec.symm),fun e => A.valid e (eb.trans ec.symm)⟩
  · exact fun e => ci (eb.symm.trans (congrArg A e))
  · exact fun e => ci (ec.symm.trans (congrArg A e))

/-- A common class T can be split between two otherwise separated singleton
colors if the singletons collectively miss every member of T. -/
theorem split_core (A B : G.Coloring α) (hc : G.chromaticNumber = (Fintype.card α : ℕ∞))
    (U : Finset V) (cl : ∀ v, A v ∈ U.image A → v ∈ U)
    (bal : (U.image B).card ≤ (U.image A).card)
    (T : Finset V) (out : ∀ u ∈ U, u ∉ T)
    (a b : α) (ca : ∀ v, A v = a ↔ v ∈ T) (cb : ∀ v, B v = b ↔ v ∈ T)
    (y : V) (hy : y ∈ T) (w : V) (hw : w ∈ U) (sw : ∀ v, B v = B w → v = w)
    (miss : ∀ v ∈ T, v ≠ y → ¬ G.Adj w v)
    (p : V) (sp : ∀ v, A v = A p → v = p) (np : p ∉ T) (no : ¬ G.Adj p y) :
    p ∈ U := by
  by_contra hp
  let f (v : V) := if v = p ∨ v = y then b else if v ∈ T then B w else B v
  have bb : B w ≠ b := mt (cb w).mp (out _ hw)
  have old (v : V) (h : f v = b) : v = p ∨ v = y := by
    unfold f at h
    split_ifs at h with e g
    · exact e
    · exact (bb h).elim
    · exact (g ((cb v).mp h)).elim
  have mid (v : V) (h : f v = B w) : (v ∈ T ∧ v ≠ y) ∨ v = w := by
    unfold f at h
    split_ifs at h with e g
    · exact (bb h.symm).elim
    · exact .inl ⟨g,fun eq => e (.inr eq)⟩
    · exact .inr (sw v h)
  have base (v u : V) (hv : v ∈ T) (hu : u ∈ T) : ¬ G.Adj v u :=
    fun h => A.valid h (((ca v).mpr hv).trans ((ca u).mpr hu).symm)
  have valid : ∀ {v u}, G.Adj v u → f v ≠ f u := by
    intro v u h e
    by_cases eb : f v = b
    · rcases old v eb with rfl|rfl <;> rcases old u (e.symm.trans eb) with h'|h' <;>
        subst u <;> first | exact h.ne rfl | exact no h | exact no h.symm
    by_cases ew : f v = B w
    · rcases mid v ew with ⟨tv,nv⟩|rfl <;> rcases mid u (e.symm.trans ew) with ⟨tu,nu⟩|h'
      · exact base _ _ tv tu h
      · subst u; exact miss _ tv nv h.symm
      · exact miss _ tu nu h
      · exact h.ne h'.symm
    have same (z) (hz : f z = f v) : f z = B z := by
      have hb : f z ≠ b := fun h => eb (hz.symm.trans h)
      have hw' : f z ≠ B w := fun h => ew (hz.symm.trans h)
      unfold f at hb hw' ⊢
      split_ifs at hb hw' ⊢ <;> first | rfl | exact (hb rfl).elim | exact (hw' rfl).elim
    exact B.valid h ((same v rfl).symm.trans (e.trans (same u e.symm)))
  let C := Coloring.mk f valid
  have use := splice A C hc (insert p (T ∪ U)) (by
    intro v hv
    obtain ⟨u,hu,e⟩ := mem_image.mp hv
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_insert.mpr (.inl (sp v e.symm))
    rcases mem_union.mp hu with ht|hu
    · exact mem_insert_of_mem (mem_union_left _ ((ca v).mp (e.symm.trans ((ca u).mpr ht))))
    · exact mem_insert_of_mem (mem_union_right _ (cl v (mem_image.mpr ⟨_,hu,e⟩))))
  have lower : insert (A p) (insert a (U.image A)) ⊆ (insert p (T ∪ U)).image A := by
    refine insert_subset (mem_image_of_mem _ (mem_insert_self _ _)) (insert_subset ?_ ?_)
    · exact mem_image.mpr ⟨y,mem_insert_of_mem (mem_union_left _ hy),(ca _).mpr hy⟩
    · exact image_mono A (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  have upper : (insert p (T ∪ U)).image C ⊆ insert b (U.image B) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    change f u ∈ _
    unfold f
    split_ifs with e g
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ hw)
    · exact mem_insert_of_mem (mem_image_of_mem _
        ((mem_union.mp ((mem_insert.mp hu).resolve_left (fun h => e (.inl h)))).resolve_left g))
  have na : a ∉ U.image A := by
    intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    exact out _ hv ((ca v).mp e)
  have npa : A p ∉ insert a (U.image A) :=
    fun h => (mem_insert.mp h).elim (mt (ca p).mp np) (mt (cl p) hp)
  have le := (card_le_card lower).trans (use.trans ((card_le_card upper).trans
    (card_insert_le _ _)))
  rw [card_insert_of_notMem npa,card_insert_of_notMem na] at le
  omega

omit [Fintype V] [Fintype α] [DecidableEq α] in
/-- Move a whole independent set into a singleton's color. -/
theorem gather (A : G.Coloring α) (T : Finset V)
    (free : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) (x : V)
    (hx : x ∈ T) (sx : ∀ v, A v = A x → v = x) :
    ∃ B : G.Coloring α, (∀ v, B v = A x ↔ v ∈ T) ∧ (∀ v ∉ T, B v = A v) := by
  let f (v : V) := if v ∈ T then A x else A v
  have eq (v) : f v = A x ↔ v ∈ T := by
    unfold f
    split
    · simp [*]
    · rename_i h
      exact ⟨fun e => (sx v e).symm ▸ hx,fun e => (h e).elim⟩
  have valid : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v h e
    by_cases hu : u ∈ T
    · exact free _ hu _ ((eq v).mp (e.symm.trans ((eq u).mpr hu))) h
    by_cases hv : v ∈ T
    · exact hu ((eq u).mp (e.trans ((eq v).mpr hv)))
    exact A.valid h (by simpa [f,hu,hv] using e)
  exact ⟨Coloring.mk f valid,eq,fun v hv => if_neg hv⟩

/-- The superposition outside the common class, where classes of size three
are forbidden, cannot connect the singleton on one side to both singletons
on the other. -/
theorem two_ports (A B : G.Coloring α) (hc : G.chromaticNumber = (Fintype.card α : ℕ∞))
    (T : Finset V) (a b : α) (ca : ∀ v, A v = a ↔ v ∈ T) (cb : ∀ v, B v = b ↔ v ∈ T)
    (y : V) (hy : y ∈ T) (w : V) (nw : w ∉ T) (sw : ∀ v, B v = B w → v = w)
    (miss : ∀ v ∈ T, v ≠ y → ¬ G.Adj w v)
    (p q : V) (diff : p ≠ q)
    (sp : ∀ v, A v = A p → v = p) (np : p ∉ T) (no : ¬ G.Adj p y)
    (sq : ∀ v, A v = A q → v = q) (nq : q ∉ T) (nq' : ¬ G.Adj q y)
    (thin : ∀ S : Finset V, S.card = 3 → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
       ∃ z ∈ S, z ∈ T) : False := by
  obtain ⟨U,hw,out,cl,cl',cnt⟩ := region A B w (fun z => z ∉ T) nw (by
    intro v u h e hv
    rcases e with e|e
    · exact h ((ca u).mp (e.trans ((ca v).mpr hv)))
    · exact h ((cb u).mp (e.trans ((cb v).mpr hv))))
  have both := split_core A B hc U cl (splice B A hc U cl') T out a b ca cb y hy w hw sw miss
  have hp := both p sp np no
  have hq := both q sq nq nq'
  obtain ⟨c,_,h⟩ := large A U p q hp hq (fun e => diff (sq p e)) sp sq
    ((Nat.add_le_add_left (splice A B hc U cl) _).trans cnt)
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp h
  obtain ⟨ui,ei⟩ := mem_filter.mp hi
  obtain ⟨uj,ej⟩ := mem_filter.mp hj
  obtain ⟨ul,el⟩ := mem_filter.mp hl
  have e (v : V) (hv : v ∈ ({i,j,l} : Finset V)) : v ∈ U ∧ A v = c := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨z,hz,tz⟩ := thin {i,j,l} (by simp [ij,il,jl])
    (fun u hu v hv adj => A.valid adj ((e u hu).2.trans (e v hv).2.symm))
  exact out z (e z hz).1 tz

section Families

variable (P : Finset V → Prop)
    (triple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → P {a,b,c})
    (ind : ∀ S, P S → ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (meet : ∀ S, P S → ∀ T, P T → ∃ p, p ∈ S ∧ p ∈ T)
    (avoid : ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃ S, P S ∧ a ∉ S ∧ b ∉ S)

omit [Fintype V] in
include meet triple in
theorem few (Q : Finset V) (free : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (S : Finset V) (ps : P S) : (Q \ S).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨qa,sa⟩ := mem_sdiff.mp ha
  obtain ⟨qb,sb⟩ := mem_sdiff.mp hb
  obtain ⟨qc,sc⟩ := mem_sdiff.mp hc
  obtain ⟨p,hp,sp⟩ := meet _ (triple a b c ab ac bc
    (free _ qa _ qb) (free _ qa _ qc) (free _ qb _ qc)) S ps
  simp only [mem_insert, mem_singleton] at hp
  grind

include meet triple ind avoid in
theorem no_four (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    (Q : Finset V) (free : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (a b : V) (qa : a ∈ Q) (qb : b ∈ Q) (ne : b ≠ a) : Q.card ≤ 3 := by
  obtain ⟨d,e,f,ad,ea,fa,de,df,ef,nd,ne',nf⟩ :=
    local_triple dc hk a b ne (free _ qa _ qb)
  have pd := triple d e f de df ef nd ne' nf
  obtain ⟨E,pe,ee,fe⟩ := avoid e f ef nf
  obtain ⟨p,hp,ep⟩ := meet _ pd _ pe
  simp only [mem_insert,mem_singleton] at hp
  have ed : d ∈ E := by grind
  have ae : a ∉ E := fun h => ind E pe a h d ed ad
  have qd : d ∉ Q := fun h => free a qa d h ad
  let D : Finset V := {d,e,f}
  have cover : Q ⊆ (Q \ D) ∪ (Q \ E) := by
    intro x hx
    by_cases h : x ∈ D
    · simp only [D,mem_insert,mem_singleton] at h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,by grind⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have inside : a ∈ (Q \ D) ∩ (Q \ E) := by
    have da := ad.ne
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨qa,by simp [D,da,ea.symm,fa.symm]⟩,mem_sdiff.mpr ⟨qa,ae⟩⟩
  have u := card_le_card cover
  have i := card_pos.mpr ⟨a,inside⟩
  have j := card_union_add_card_inter (Q \ D) (Q \ E)
  have r := few P triple meet Q free D pd
  have t := few P triple meet Q free E pe
  omega

include meet triple ind avoid in
theorem no_cover_impossible (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) : False := by
  let T : Finset V := {a,b,c}
  have pt : P T := triple a b c ab ac bc nab nac nbc
  obtain ⟨U,pu,bu,cu⟩ := avoid b c bc nbc
  obtain ⟨V',pv,av,cv⟩ := avoid a c ac nac
  obtain ⟨W,pw,aw,bw⟩ := avoid a b ab nab
  obtain ⟨u,tu,hu⟩ := meet T pt U pu
  obtain ⟨v,tv,hv⟩ := meet T pt V' pv
  obtain ⟨w,tw,hw⟩ := meet T pt W pw
  simp only [T,mem_insert,mem_singleton] at tu tv tw
  have au : a ∈ U := by grind
  have bv : b ∈ V' := by grind
  have cw : c ∈ W := by grind
  have empty (d) (du : d ∈ U) (dv : d ∈ V') (dw : d ∈ W) : False := by
    have dt : d ∉ T := by simp only [T,mem_insert,mem_singleton]; grind
    have clean (z) (hz : z ∈ T) : ¬ G.Adj d z := by
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ind _ pu _ du _ au
      · exact ind _ pv _ dv _ bv
      · exact ind _ pw _ dw _ cw
    have free : ∀ i ∈ insert d T, ∀ j ∈ insert d T, ¬ G.Adj i j := by
      intro i hi0 j hj0
      rcases mem_insert.mp hi0 with e|hi
      · subst i
        rcases mem_insert.mp hj0 with e|hj
        · subst j
          exact G.loopless.irrefl _
        · exact clean _ hj
      rcases mem_insert.mp hj0 with e|hj
      · subst j
        exact fun h => clean _ hi h.symm
      · exact ind T pt _ hi _ hj
    have le := no_four P triple ind meet avoid dc hk _ free a b
      (by simp [T]) (by simp [T]) ab.symm
    rw [card_insert_of_notMem dt] at le
    simp [T,ab,ac,bc] at le
  obtain ⟨p,pu',pv'⟩ := meet U pu V' pv
  obtain ⟨q,qv,qw⟩ := meet V' pv W pw
  obtain ⟨r,rw',ru⟩ := meet W pw U pu
  have pq : p ≠ q := by rintro rfl; exact empty _ pu' pv' qw
  have pr : p ≠ r := by rintro rfl; exact empty _ pu' pv' rw'
  have qr : q ≠ r := by rintro rfl; exact empty _ ru qv qw
  have other := triple p q r pq pr qr (ind _ pv _ pv' _ qv)
    (ind _ pu _ pu' _ ru) (ind _ pw _ qw _ rw')
  obtain ⟨z,hz,hz'⟩ := meet T pt _ other
  simp only [T,mem_insert,mem_singleton] at hz hz'
  grind



include meet triple ind in
theorem clash (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    (x y r p q : V) (xy : x ≠ y) (rx : r ≠ x) (ry : r ≠ y)
    (xp : G.Adj x p) (yq : G.Adj y q)
    (nxy : ¬ G.Adj x y) (nxr : ¬ G.Adj x r) (nyr : ¬ G.Adj y r)
    (npy : ¬ G.Adj p y) (nqx : ¬ G.Adj q x) (nqr : ¬ G.Adj q r)
    (cover : ∀ S, P S → x ∈ S ∨ y ∈ S) : False := by
  let T : Finset V := {x,y,r}
  have pt : P T := triple x y r xy rx.symm ry.symm nxy nxr nyr
  have tx : x ∈ T := by simp [T]
  have ty : y ∈ T := by simp [T]
  have tr : r ∈ T := by simp [T]
  have np : p ∉ T := fun h => ind _ pt _ tx _ h xp
  have nq : q ∉ T := fun h => ind _ pt _ ty _ h yq
  have eqx : q ≠ x := fun e => nq (e.symm ▸ tx)
  have eqr : q ≠ r := fun e => nq (e.symm ▸ tr)
  have pe := triple q x r eqx eqr rx.symm nqx nqr nxr
  have hc : G.chromaticNumber = (Fintype.card (Option (Option (Fin k))) : ℕ∞) := by
    rw [hk]
    simp [Fintype.card_option, add_assoc, one_add_one_eq_two]
  obtain ⟨A,sx,sp⟩ := ends dc hk xp
  obtain ⟨B,sy,sq⟩ := ends dc hk yq
  obtain ⟨A',ca,oa⟩ := gather A T (ind _ pt) x tx sx
  obtain ⟨B',cb,ob⟩ := gather B T (ind _ pt) y ty sy
  obtain ⟨i,hi⟩ := forced dc hk xp nxy npy A sx sp
  have ci : i ≠ A x := by
    intro e
    have le : (univ.filter fun v => A v = i).card ≤ 1 :=
      card_le_one.mpr fun u hu v hv =>
        (sx u ((mem_filter.mp hu).2.trans e)).trans (sx v ((mem_filter.mp hv).2.trans e)).symm
    omega
  have yi : A y = i := by
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp hi
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    have ew := (mem_filter.mp hw).2
    have ps := triple u v w uv uw vw (fun h => A.valid h (eu.trans ev.symm))
      (fun h => A.valid h (eu.trans ew.symm)) (fun h => A.valid h (ev.trans ew.symm))
    have either := cover _ ps
    simp only [mem_insert,mem_singleton] at either
    grind
  obtain ⟨z,zi,xz⟩ := sees A hc x sx i ci
  have nz : z ∉ T := fun h => ind _ pt _ tx _ h xz
  have zy : ¬ G.Adj z y := fun h => A.valid h (zi.trans yi.symm)
  have pz : p ≠ z := by
    intro e
    have ey := sp y (yi.trans (zi.symm.trans (congrArg A e.symm)))
    exact np (ey ▸ ty)
  have fresh (v) (nv : v ∉ T) (e : A v = i) : v = z := by
    by_contra vz
    have vy : v ≠ y := fun h => nv (h.symm ▸ ty)
    have zy' : z ≠ y := fun h => nz (h.symm ▸ ty)
    have ps := triple v z y vz vy zy' (fun h => A.valid h (e.trans zi.symm))
      (fun h => A.valid h (e.trans yi.symm)) zy
    obtain ⟨t,ht,ht'⟩ := meet _ ps _ pe
    have tq : t ≠ q := by
      intro et
      exact ind _ ps _ (by simp) _ ht (show G.Adj y t from et.symm ▸ yq)
    have tt : t ∈ T := by
      simp only [mem_insert,mem_singleton] at ht'
      rcases ht' with h|h|h
      · exact (tq h).elim
      · exact h.symm ▸ tx
      · exact h.symm ▸ tr
    have yt : t ≠ y := by
      intro e'
      exact ind _ pe _ ht' q (by simp) (show G.Adj t q from e'.symm ▸ yq)
    simp only [mem_insert,mem_singleton] at ht
    grind
  have outside {C : G.Coloring (Option (Option (Fin k)))} {d}
      (cc : ∀ v, C v = d ↔ v ∈ T) {u v} (h : C u = C v) (hv : v ∉ T) : u ∉ T :=
    fun hu => hv ((cc v).mp (h.symm.trans ((cc u).mpr hu)))
  refine two_ports A' B' hc T _ _ ca cb y ty q nq ?_ ?_ p z pz ?_ np npy ?_ nz zy ?_
  rotate_left 4
  · intro S hs free
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp (show 2 < S.card by omega)
    have ps := triple u v w uv uw vw (free _ hu _ hv) (free _ hu _ hw) (free _ hv _ hw)
    rcases cover _ ps with h|h
    · exact ⟨x,by simp only [mem_insert,mem_singleton] at h; grind,tx⟩
    · exact ⟨y,by simp only [mem_insert,mem_singleton] at h; grind,ty⟩
  · intro v e
    exact sq v ((ob v (outside cb e nq)).symm.trans (e.trans (ob _ nq)))
  · intro v hv ne
    simp only [T,mem_insert,mem_singleton] at hv
    rcases hv with rfl|e|rfl
    · exact nqx
    · exact (ne e).elim
    · exact nqr
  · intro v e
    exact sp v ((oa v (outside ca e np)).symm.trans (e.trans (oa _ np)))
  · intro v e
    have h := outside ca e nz
    exact fresh v h ((oa v h).symm.trans (e.trans ((oa _ nz).trans zi)))

include meet triple ind in
theorem no_cover (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    (x y : V) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (cover : ∀ S, P S → x ∈ S ∨ y ∈ S) : False := by
  obtain ⟨p,b,c,xp,bx,cx,pb,pc,bc,npb,npc,nbc⟩ := local_triple dc hk x y ne.symm no
  obtain ⟨q,d,e,yq,dy,ey,qd,qe,de,nqd,nqe,nde⟩ :=
    local_triple dc hk y x ne (fun h => no h.symm)
  have pd := triple p b c pb pc bc npb npc nbc
  have pe := triple q d e qd qe de nqd nqe nde
  have nx : x ∉ ({p,b,c} : Finset V) := by simp [xp.ne,bx.symm,cx.symm]
  have ny : y ∉ ({q,d,e} : Finset V) := by simp [yq.ne,dy.symm,ey.symm]
  have yd := (cover _ pd).resolve_left nx
  have xe := (cover _ pe).resolve_right ny
  obtain ⟨r,dr,er⟩ := meet _ pd _ pe
  exact clash P triple ind meet dc hk x y r p q ne
    (fun h => nx (h ▸ dr)) (fun h => ny (h ▸ er)) xp yq no
    (ind _ pe _ xe _ er) (ind _ pd _ yd _ dr)
    (ind _ pd p (by simp) _ yd) (ind _ pe q (by simp) _ xe) (ind _ pe q (by simp) _ er) cover

end Families
/-- If independent triples pairwise intersect, a double-critical graph is complete. -/
theorem intersecting (dc : IsDoubleCritical G) {k : ℕ}
    (hk : G.chromaticNumber = (k : ℕ∞) + 2)
    (meet : ∀ S : Finset V, (S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      ∀ T : Finset V, (T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) →
      ∃ z, z ∈ S ∧ z ∈ T) : G = ⊤ := by
  let P := fun S : Finset V => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  have tri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → P {a,b,c} := by
    intro a b c ab ac bc nab nac nbc
    refine ⟨by simp [ab,ac,bc],?_⟩
    intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact G.loopless.irrefl _ | assumption | exact fun h => nab h.symm |
        exact fun h => nac h.symm | exact fun h => nbc h.symm
  by_contra ng
  have g := local_triple dc hk
  have avoid : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ S, P S ∧ x ∉ S ∧ y ∉ S := by
    intro x y ne no
    by_contra! h
    exact no_cover P tri (fun S a => a.2) meet dc hk x y ne no
      (fun S ps => or_iff_not_imp_left.mpr (h S ps))
  have miss : ∃ x w, w ≠ x ∧ ¬ G.Adj x w := by
    by_contra! all
    apply ng
    ext x y
    rw [top_adj]
    exact ⟨fun h => h.ne,fun h => all x y h.symm⟩
  obtain ⟨x,w,ne,no⟩ := miss
  obtain ⟨a,b,c,_,_,_,ab,ac,bc,nab,nac,nbc⟩ := g x w ne no
  exact no_cover_impossible P tri (fun S h => h.2) meet avoid dc hk ab ac bc nab nac nbc


/-- Independence number three with two disjoint maximum independent sets. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    6 ≤ G.chromaticNumber → ∀ k : ℕ, G.chromaticNumber = (k : ℕ∞) + 2 →
    let P := fun S : Finset V => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
    (∀ x y w, G.Adj x y → ¬ G.Adj x w → ¬ G.Adj y w →
      ∀ A : G.Coloring (Option (Option (Fin k))), (∀ v, A v = A x → v = x) →
        (∀ v, A v = A y → v = y) → ∃ i, 2 < (univ.filter fun v => A v = i).card) →
    (∀ x w, w ≠ x → ¬ G.Adj x w → ∃ a b c, G.Adj x a ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c) →
    (∃ S T, P S ∧ P T ∧ Disjoint S T) →
    (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 3) → G = ⊤

/-- Larger independence number, still with two disjoint triples. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    6 ≤ G.chromaticNumber → ∀ k : ℕ, G.chromaticNumber = (k : ℕ∞) + 2 →
    let P := fun S : Finset V => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
    (∀ x y w, G.Adj x y → ¬ G.Adj x w → ¬ G.Adj y w →
      ∀ A : G.Coloring (Option (Option (Fin k))), (∀ v, A v = A x → v = x) →
        (∀ v, A v = A y → v = y) → ∃ i, 2 < (univ.filter fun v => A v = i).card) →
    (∀ x w, w ≠ x → ¬ G.Adj x w → ∃ a b c, G.Adj x a ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c) →
    (∃ S T, P S ∧ P T ∧ Disjoint S T) →
    (∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ 3 < S.card) → G = ⊤

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1.H3 := by
  intro small big V _ G dc six
  have ht := (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨k,hk⟩ : ∃ k : ℕ, G.chromaticNumber = (k : ℕ∞) + 2 := by
    refine ⟨G.chromaticNumber.toNat - 2,?_⟩
    have e := ENat.natCast_toNat ht
    have h : 2 ≤ G.chromaticNumber.toNat := by
      have l : (2 : ℕ∞) ≤ G.chromaticNumber := le_trans (by norm_num) six
      exact Nat.cast_le.mp (by simpa using l.trans e.ge : ((2 : ℕ) : ℕ∞) ≤ ↑G.chromaticNumber.toNat)
    calc
      _ = (G.chromaticNumber.toNat : ℕ∞) := e.symm
      _ = ((↑(G.chromaticNumber.toNat - 2 + 2 : ℕ)) : ℕ∞) := by rw [Nat.sub_add_cancel h]
      _ = _ := by simp
  let P := fun S : Finset V => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  have f := fun (x y w : V) => forced dc hk (x:=x) (y:=y) (w:=w)
  have g := local_triple dc hk
  by_cases meet : ∀ S, P S → ∀ T, P T → ∃ p, p ∈ S ∧ p ∈ T
  · exact intersecting dc hk meet
  push Not at meet
  obtain ⟨S,ps,T,pt,dis⟩ := meet
  have pack : ∃ S T, P S ∧ P T ∧ Disjoint S T :=
    ⟨S,T,ps,pt,disjoint_left.mpr fun _ h h' => dis _ h h'⟩
  by_cases low : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 3
  · exact small V G dc six k hk f g pack low
  push Not at low
  exact big V G dc six k hk f g pack low

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1
