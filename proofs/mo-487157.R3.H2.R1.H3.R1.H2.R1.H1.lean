import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1

-- Module: DenseStrips

namespace DenseStrips

def seg (lo hi : Nat) : List Nat := (List.range (hi-lo)).map (fun x => lo+x)

theorem seg_mem (lo hi x : Nat) : x ∈ seg lo hi ↔ lo ≤ x ∧ x < hi := by
  unfold seg
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hj
    omega
  · intro hx
    apply List.mem_map.mpr
    exact ⟨x-lo,List.mem_range.mpr (by omega),by omega⟩

theorem seg_length (lo hi : Nat) : (seg lo hi).length = hi-lo := by simp [seg]

theorem map_nd {α β : Type} {l : List α} (h : l.Nodup) (g : α → β)
    (inj : ∀ x y, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact h.1 (inj y x he ▸ hy)

theorem seg_nd (lo hi : Nat) : (seg lo hi).Nodup := by
  exact map_nd List.nodup_range _ (by intro x y h; omega)

theorem cover2 (xs : List Nat) (p q : Nat → Bool)
    (h : ∀ x ∈ xs, p x = true ∨ q x = true) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at hx ⊢ <;> omega

theorem cover3 (xs : List Nat) (p q r : Nat → Bool)
    (h : ∀ x ∈ xs, p x = true ∨ q x = true ∨ r x = true) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length + (xs.filter r).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
      simp [hp,hq,hr] at hx ⊢ <;> omega

structure Packing (α : Type) where
  ids : List α
  bw : Nat
  bh : Nat
  f : Nat
  x0 : α → Nat
  x1 : α → Nat
  y0 : α → Nat
  y1 : α → Nat
  occ : α → Nat → Nat → Prop
  positive : 0 < bw ∧ 0 < bh
  boxWithin : ∀ i ∈ ids, x1 i ≤ bw ∧ y1 i ≤ bh
  wide : ∀ i ∈ ids, 2*f < x1 i-x0 i ∧ 2*f < y1 i-y0 i
  inside : ∀ i ∈ ids, ∀ x y, occ i x y → x0 i ≤ x ∧ x < x1 i ∧ y0 i ≤ y ∧ y < y1 i
  cover : ∀ x y, x < bw → y < bh → ∃ i ∈ ids, occ i x y
  disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y, occ i x y → ¬occ j x y
  rowBudget : ∀ i ∈ ids, ∀ y, y0 i ≤ y → y < y1 i → ∀ xs : List Nat,
    xs.Nodup → (∀ x ∈ xs, x0 i ≤ x ∧ x < x1 i ∧ ¬occ i x y) → xs.length ≤ f
  colBudget : ∀ i ∈ ids, ∀ x, x0 i ≤ x → x < x1 i → ∀ ys : List Nat,
    ys.Nodup → (∀ y ∈ ys, y0 i ≤ y ∧ y < y1 i ∧ ¬occ i x y) → ys.length ≤ f

def InX {α : Type} (F : Packing α) (i : α) (x : Nat) : Prop := F.x0 i ≤ x ∧ x < F.x1 i
def InY {α : Type} (F : Packing α) (i : α) (y : Nat) : Prop := F.y0 i ≤ y ∧ y < F.y1 i

noncomputable def rowHole {α : Type} (F : Packing α) (i : α) (y x : Nat) : Bool :=
  @decide (InX F i x ∧ ¬F.occ i x y) (Classical.propDecidable _)
noncomputable def colHole {α : Type} (F : Packing α) (i : α) (x y : Nat) : Bool :=
  @decide (InY F i y ∧ ¬F.occ i x y) (Classical.propDecidable _)

theorem rowHole_true {α : Type} (F : Packing α) (i : α) (y x : Nat) :
    rowHole F i y x = true ↔ InX F i x ∧ ¬F.occ i x y := by
  unfold rowHole
  exact @decide_eq_true_iff _ (Classical.propDecidable _)
theorem colHole_true {α : Type} (F : Packing α) (i : α) (x y : Nat) :
    colHole F i x y = true ↔ InY F i y ∧ ¬F.occ i x y := by
  unfold colHole
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem row_filter_bound {α : Type} (F : Packing α) (i : α) (hi : i ∈ F.ids)
    (y : Nat) (hy : InY F i y) (xs : List Nat) (nd : xs.Nodup) :
    (xs.filter (rowHole F i y)).length ≤ F.f := by
  classical
  let p := rowHole F i y
  change (xs.filter p).length ≤ F.f
  apply F.rowBudget i hi y hy.1 hy.2 _ (nd.filter _)
  intro x hx
  have h := (List.mem_filter.mp hx).2
  have hh : InX F i x ∧ ¬F.occ i x y := (rowHole_true F i y x).mp h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem col_filter_bound {α : Type} (F : Packing α) (i : α) (hi : i ∈ F.ids)
    (x : Nat) (hx : InX F i x) (ys : List Nat) (nd : ys.Nodup) :
    (ys.filter (colHole F i x)).length ≤ F.f := by
  classical
  let p := colHole F i x
  change (ys.filter p).length ≤ F.f
  apply F.colBudget i hi x hx.1 hx.2 _ (nd.filter _)
  intro y hy
  have h := (List.mem_filter.mp hy).2
  have hh : InY F i y ∧ ¬F.occ i x y := (colHole_true F i x y).mp h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem row_overlap {α : Type} (F : Packing α) (i j : α)
    (hi : i ∈ F.ids) (hj : j ∈ F.ids) (ne : i ≠ j)
    (y : Nat) (hyi : InY F i y) (hyj : InY F j y) :
    min (F.x1 i) (F.x1 j) - max (F.x0 i) (F.x0 j) ≤ 2*F.f := by
  classical
  let xs := seg (max (F.x0 i) (F.x0 j)) (min (F.x1 i) (F.x1 j))
  let p := rowHole F i y
  let q := rowHole F j y
  have hc : ∀ x ∈ xs, p x = true ∨ q x = true := by
    intro x hx
    have h := (seg_mem _ _ _).mp hx
    have hxi : InX F i x := by unfold InX; omega
    have hxj : InX F j x := by unfold InX; omega
    by_cases ho : F.occ i x y
    · right
      exact (rowHole_true F j y x).mpr ⟨hxj,F.disjoint i hi j hj ne x y ho⟩
    · left
      exact (rowHole_true F i y x).mpr ⟨hxi,ho⟩
  have hcount := cover2 xs p q hc
  have hp : (xs.filter p).length ≤ F.f := row_filter_bound F i hi y hyi xs (seg_nd _ _)
  have hq : (xs.filter q).length ≤ F.f := row_filter_bound F j hj y hyj xs (seg_nd _ _)
  have hl : xs.length = min (F.x1 i) (F.x1 j) - max (F.x0 i) (F.x0 j) := seg_length _ _
  omega

theorem col_overlap {α : Type} (F : Packing α) (i j : α)
    (hi : i ∈ F.ids) (hj : j ∈ F.ids) (ne : i ≠ j)
    (x : Nat) (hxi : InX F i x) (hxj : InX F j x) :
    min (F.y1 i) (F.y1 j) - max (F.y0 i) (F.y0 j) ≤ 2*F.f := by
  classical
  let ys := seg (max (F.y0 i) (F.y0 j)) (min (F.y1 i) (F.y1 j))
  let p := colHole F i x
  let q := colHole F j x
  have hc : ∀ y ∈ ys, p y = true ∨ q y = true := by
    intro y hy
    have h := (seg_mem _ _ _).mp hy
    have hyi : InY F i y := by unfold InY; omega
    have hyj : InY F j y := by unfold InY; omega
    by_cases ho : F.occ i x y
    · right
      exact (colHole_true F j x y).mpr ⟨hyj,F.disjoint i hi j hj ne x y ho⟩
    · left
      exact (colHole_true F i x y).mpr ⟨hyi,ho⟩
  have hcount := cover2 ys p q hc
  have hp : (ys.filter p).length ≤ F.f := col_filter_bound F i hi x hxi ys (seg_nd _ _)
  have hq : (ys.filter q).length ≤ F.f := col_filter_bound F j hj x hxj ys (seg_nd _ _)
  have hl : ys.length = min (F.y1 i) (F.y1 j) - max (F.y0 i) (F.y0 j) := seg_length _ _
  omega

-- Three boxes, Q overlapping B or C at every point of a single interval.
theorem triple_overlap {α : Type} (F : Packing α) (B C Q : α)
    (hB : B ∈ F.ids) (hC : C ∈ F.ids) (hQ : Q ∈ F.ids)
    (nBQ : B ≠ Q) (nCQ : C ≠ Q)
    (y : Nat) (hyB : InY F B y) (hyC : InY F C y) (hyQ : InY F Q y)
    (lo hi : Nat)
    (h : ∀ x ∈ seg lo hi, InX F Q x ∧ (InX F B x ∨ InX F C x)) :
    hi-lo ≤ 3*F.f := by
  classical
  let xs := seg lo hi
  let p := rowHole F B y
  let q := rowHole F C y
  let r := rowHole F Q y
  have hc : ∀ x ∈ xs, p x = true ∨ q x = true ∨ r x = true := by
    intro x hx
    have hh := h x hx
    by_cases ho : F.occ Q x y
    · rcases hh.2 with hb | hc
      · left
        exact (rowHole_true F B y x).mpr ⟨hb, F.disjoint Q hQ B hB (Ne.symm nBQ) x y ho⟩
      · right; left
        exact (rowHole_true F C y x).mpr ⟨hc, F.disjoint Q hQ C hC (Ne.symm nCQ) x y ho⟩
    · right; right
      exact (rowHole_true F Q y x).mpr ⟨hh.1,ho⟩
  have hcount := cover3 xs p q r hc
  have hp : (xs.filter p).length ≤ F.f := row_filter_bound F B hB y hyB xs (seg_nd _ _)
  have hq : (xs.filter q).length ≤ F.f := row_filter_bound F C hC y hyC xs (seg_nd _ _)
  have hr : (xs.filter r).length ≤ F.f := row_filter_bound F Q hQ y hyQ xs (seg_nd _ _)
  have hl : xs.length = hi-lo := seg_length _ _
  omega


theorem minimum_witness {α : Type} (ids : List α) (P : α → Prop) (height : α → Nat)
    (h : ∃ i ∈ ids, P i) : ∃ i ∈ ids, P i ∧ ∀ j ∈ ids, P j → height i ≤ height j := by
  classical
  induction ids with
  | nil => simp at h
  | cons i ids ih =>
    by_cases ht : ∃ j ∈ ids, P j
    · obtain ⟨j,hj,hp,hm⟩ := ih ht
      by_cases hi : P i
      · by_cases hc : height i ≤ height j
        · refine ⟨i,by simp,hi,?_⟩
          intro k hk hpk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have := hm k hk hpk; omega
        · refine ⟨j,by simp [hj],hp,?_⟩
          intro k hk hpk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · exact hm k hk hpk
      · refine ⟨j,by simp [hj],hp,?_⟩
        intro k hk hpk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact False.elim (hi hpk)
        · exact hm k hk hpk
    · have hi : P i := by
        obtain ⟨k,hk,hpk⟩ := h
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hpk
        · exact False.elim (ht ⟨k,hk,hpk⟩)
      refine ⟨i,by simp,hi,?_⟩
      intro k hk hpk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · exact False.elim (ht ⟨k,hk,hpk⟩)

theorem bottom_exists {α : Type} (F : Packing α) :
    ∃ i ∈ F.ids, F.y0 i = 0 := by
  obtain ⟨i,hi,ho⟩ := F.cover 0 0 F.positive.1 F.positive.2
  have h := F.inside i hi 0 0 ho
  exact ⟨i,hi,by omega⟩

theorem bottom_disjoint {α : Type} (F : Packing α) (B C : α)
    (hB : B ∈ F.ids) (hC : C ∈ F.ids) (ne : B ≠ C)
    (bottomB : F.y0 B = 0) (bottomC : F.y0 C = 0) :
    F.x1 B ≤ F.x0 C ∨ F.x1 C ≤ F.x0 B := by
  have wB := F.wide B hB
  have wC := F.wide C hC
  apply Classical.byContradiction
  intro hh
  have hxB : InX F B (max (F.x0 B) (F.x0 C)) := by unfold InX; omega
  have hxC : InX F C (max (F.x0 B) (F.x0 C)) := by unfold InX; omega
  have h := col_overlap F B C hB hC ne _ hxB hxC
  omega


-- Every box that touches the board bottom owns its entire bottom contact interval.
theorem bottom_row_full {α : Type} (F : Packing α) (B : α) (hB : B ∈ F.ids)
    (bottomB : F.y0 B = 0) (x : Nat) (hx : InX F B x) : F.occ B x 0 := by
  apply Classical.byContradiction
  intro hmissing
  have hbounds := F.boxWithin B hB
  obtain ⟨Q,hQ,hoQ⟩ := F.cover x 0 (by have := hx.2; omega) F.positive.2
  have ne : B ≠ Q := by intro he; subst Q; exact hmissing hoQ
  have hboxQ := F.inside Q hQ x 0 hoQ
  have bottomQ : F.y0 Q=0 := by omega
  have disj := bottom_disjoint F B Q hB hQ ne bottomB bottomQ
  have hxl := hx.1; have hxr := hx.2
  omega

-- If a single column is owned by Q throughout a common vertical interval,
-- then the other box I must omit that same interval, of length at most f.
theorem column_interval_conflict {α : Type} (F : Packing α) (I Q : α)
    (hI : I ∈ F.ids) (hQ : Q ∈ F.ids) (ne : I ≠ Q)
    (x lo hi : Nat) (hxI : InX F I x)
    (hline : ∀ y ∈ seg lo hi, InY F I y ∧ F.occ Q x y) :
    hi-lo ≤ F.f := by
  have h := F.colBudget I hI x hxI.1 hxI.2 (seg lo hi) (seg_nd _ _) (by
    intro y hy
    have hh := hline y hy
    exact ⟨hh.1.1,hh.1.2,F.disjoint Q hQ I hI (Ne.symm ne) x y hh.2⟩)
  rw [seg_length] at h
  exact h

-- New uniform boundary-strip theorem. Both dimensions are at least m>2f,
-- and each piece owns at least one extreme column. No congruence or prime
-- hypothesis is needed for this geometric implication.
theorem bottom_strip_full {α : Type} (F : Packing α) (m : Nat)
    (hm : 2*F.f < m)
    (minSide : ∀ i ∈ F.ids, m ≤ F.x1 i-F.x0 i ∧ m ≤ F.y1 i-F.y0 i)
    (fullCol : ∀ i ∈ F.ids,
      (∀ y, InY F i y → F.occ i (F.x0 i) y) ∨
      (∀ y, InY F i y → F.occ i (F.x1 i-1) y))
    (B : α) (hB : B ∈ F.ids) (bottomB : F.y0 B=0) :
    ∀ x y, InX F B x → InY F B y → y < m-F.f → F.occ B x y := by
  classical
  intro x y hxB hyB hySmall
  apply Classical.byContradiction
  intro hmissing
  have wB := minSide B hB
  have boundsB := F.boxWithin B hB
  obtain ⟨Q,hQ,hoQ⟩ := F.cover x y (by have := hxB.2; omega) (by have := hyB.2; omega)
  have neBQ : B ≠ Q := by intro he; subst Q; exact hmissing hoQ
  have hboxQ := F.inside Q hQ x y hoQ
  have hxQ : InX F Q x := ⟨hboxQ.1,hboxQ.2.1⟩
  have hyQ : InY F Q y := ⟨hboxQ.2.2.1,hboxQ.2.2.2⟩
  have wQ := minSide Q hQ
  have boundsQ := F.boxWithin Q hQ
  have nBottomQ : F.y0 Q ≠ 0 := by
    intro he
    have h := bottom_disjoint F B Q hB hQ neBQ bottomB he
    have h1 := hxB.1; have h2 := hxB.2
    have h3 := hxQ.1; have h4 := hxQ.2
    omega
  have vertOverlap := col_overlap F B Q hB hQ neBQ x hxB hxQ
  have qAbove : F.y1 B < F.y1 Q := by omega
  have horizOverlap := row_overlap F B Q hB hQ neBQ y hyB hyQ
  have bxlo := hxB.1; have bxhi := hxB.2
  have qxlo := hxQ.1; have qxhi := hxQ.2
  have qylo := hyQ.1
  have hSides : F.x0 Q < F.x0 B ∨ F.x1 B < F.x1 Q := by omega
  rcases hSides with hLeft | hRight
  · have qRight : F.x1 Q < F.x1 B := by omega
    let z := F.x0 B-1
    obtain ⟨C,hC,hoC⟩ := F.cover z 0 (by dsimp [z]; omega) F.positive.2
    have boxC := F.inside C hC z 0 hoC
    have bottomC : F.y0 C = 0 := by omega
    have neBC : B ≠ C := by
      intro he; subst C
      have h := boxC.1
      dsimp [z] at h
      omega
    have neCQ : C ≠ Q := by intro he; subst C; exact nBottomQ bottomC
    have disjBC := bottom_disjoint F B C hB hC neBC bottomB bottomC
    have adj : F.x1 C = F.x0 B := by
      have h1 := boxC.1; have h2 := boxC.2.1
      dsimp [z] at h1 h2
      omega
    have wC := minSide C hC
    have hyCtop : InY F C (m-1) := by unfold InY; omega
    have hyQtop : InY F Q (m-1) := by unfold InY; omega
    have hcOverlap := row_overlap F C Q hC hQ neCQ (m-1) hyCtop hyQtop
    have qLeftInside : F.x0 C < F.x0 Q := by omega
    rcases fullCol Q hQ with hf | hf
    · have hxC : InX F C (F.x0 Q) := by unfold InX; omega
      have hlen := column_interval_conflict F C Q hC hQ neCQ (F.x0 Q) (F.y0 Q) m hxC (by
        intro t ht
        have ht' := (seg_mem _ _ _).mp ht
        exact ⟨by unfold InY; omega,hf t (by unfold InY; omega)⟩)
      omega
    · have hxB' : InX F B (F.x1 Q-1) := by unfold InX; omega
      have hlen := column_interval_conflict F B Q hB hQ neBQ (F.x1 Q-1) (F.y0 Q) m hxB' (by
        intro t ht
        have ht' := (seg_mem _ _ _).mp ht
        exact ⟨by unfold InY; omega,hf t (by unfold InY; omega)⟩)
      omega
  · have qLeft : F.x0 B < F.x0 Q := by omega
    let z := F.x1 B
    obtain ⟨C,hC,hoC⟩ := F.cover z 0 (by dsimp [z]; omega) F.positive.2
    have boxC := F.inside C hC z 0 hoC
    have bottomC : F.y0 C = 0 := by omega
    have neBC : B ≠ C := by
      intro he; subst C
      have h := boxC.2.1
      dsimp [z] at h
      omega
    have neCQ : C ≠ Q := by intro he; subst C; exact nBottomQ bottomC
    have disjBC := bottom_disjoint F B C hB hC neBC bottomB bottomC
    have adj : F.x0 C = F.x1 B := by
      have h1 := boxC.1; have h2 := boxC.2.1
      dsimp [z] at h1 h2
      omega
    have wC := minSide C hC
    have hyCtop : InY F C (m-1) := by unfold InY; omega
    have hyQtop : InY F Q (m-1) := by unfold InY; omega
    have hcOverlap := row_overlap F C Q hC hQ neCQ (m-1) hyCtop hyQtop
    have qRightInside : F.x1 Q < F.x1 C := by omega
    rcases fullCol Q hQ with hf | hf
    · have hxB' : InX F B (F.x0 Q) := by unfold InX; omega
      have hlen := column_interval_conflict F B Q hB hQ neBQ (F.x0 Q) (F.y0 Q) m hxB' (by
        intro t ht
        have ht' := (seg_mem _ _ _).mp ht
        exact ⟨by unfold InY; omega,hf t (by unfold InY; omega)⟩)
      omega
    · have hxC : InX F C (F.x1 Q-1) := by unfold InX; omega
      have hlen := column_interval_conflict F C Q hC hQ neCQ (F.x1 Q-1) (F.y0 Q) m hxC (by
        intro t ht
        have ht' := (seg_mem _ _ _).mp ht
        exact ⟨by unfold InY; omega,hf t (by unfold InY; omega)⟩)
      omega

end DenseStrips

-- Module: DenseStripsD4

namespace DenseStrips

theorem nd_subset_len {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub x (by simp)
    have hh : ∀ t ∈ xs, t ∈ ys.erase x := by
      intro t ht
      have ne : t ≠ x := by intro he; subst t; exact hnd.1 ht
      exact (List.mem_erase_of_ne ne).mpr (sub t (by simp [ht]))
    have h := ih hnd.2 hh
    have hlen := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem map_nd_on {α β : Type} {l : List α} (h : l.Nodup) (g : α → β)
    (inj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) :
    (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 (fun y hy z hz he => inj y (by simp [hy]) z (by simp [hz]) he)⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact h.1 (inj y (by simp [hy]) x (by simp) he ▸ hy)

structure Shape where
  w : Nat
  h : Nat
  f : Nat
  occ : Nat → Nat → Prop
  wide : 2*f < w ∧ 2*f < h
  missing : ∃ x y, x < w ∧ y < h ∧ ¬occ x y
  rowBudget : ∀ y, y < h → ∀ xs : List Nat, xs.Nodup →
    (∀ x ∈ xs, x < w ∧ ¬occ x y) → xs.length ≤ f
  colBudget : ∀ x, x < w → ∀ ys : List Nat, ys.Nodup →
    (∀ y ∈ ys, y < h ∧ ¬occ x y) → ys.length ≤ f

noncomputable def missRow (occ : Nat → Nat → Prop) (w y : Nat) : List Nat :=
  (List.range w).filter (fun x => @decide (¬occ x y) (Classical.propDecidable _))
noncomputable def missCol (occ : Nat → Nat → Prop) (h x : Nat) : List Nat :=
  (List.range h).filter (fun y => @decide (¬occ x y) (Classical.propDecidable _))

theorem missRow_mem (occ : Nat → Nat → Prop) (w y x : Nat) :
    x ∈ missRow occ w y ↔ x < w ∧ ¬occ x y := by
  unfold missRow
  rw [List.mem_filter,List.mem_range]
  constructor
  · intro hh; exact ⟨hh.1,@of_decide_eq_true _ (Classical.propDecidable _) hh.2⟩
  · intro hh; exact ⟨hh.1,@decide_eq_true _ (Classical.propDecidable _) hh.2⟩

theorem missCol_mem (occ : Nat → Nat → Prop) (h x y : Nat) :
    y ∈ missCol occ h x ↔ y < h ∧ ¬occ x y := by
  unfold missCol
  rw [List.mem_filter,List.mem_range]
  constructor
  · intro hh; exact ⟨hh.1,@of_decide_eq_true _ (Classical.propDecidable _) hh.2⟩
  · intro hh; exact ⟨hh.1,@decide_eq_true _ (Classical.propDecidable _) hh.2⟩

-- The ordinary exact finite count of holes implies the list budget used above.
noncomputable def shapeFromCounts (w h f : Nat) (occ : Nat → Nat → Prop)
    (wide : 2*f < w ∧ 2*f < h)
    (missing : ∃ x y, x < w ∧ y < h ∧ ¬occ x y)
    (rc : ∀ y, y < h → (missRow occ w y).length ≤ f)
    (cc : ∀ x, x < w → (missCol occ h x).length ≤ f) : Shape where
  w := w
  h := h
  f := f
  occ := occ
  wide := wide
  missing := missing
  rowBudget := by
    intro y hy xs nd hs
    exact Nat.le_trans (nd_subset_len nd (fun x hx => (missRow_mem occ w y x).mpr (hs x hx))) (rc y hy)
  colBudget := by
    intro x hx ys nd hs
    exact Nat.le_trans (nd_subset_len nd (fun y hy => (missCol_mem occ h x y).mpr (hs y hy))) (cc x hx)

structure Pose where
  x0 : Nat
  y0 : Nat
  swap : Bool
  flipX : Bool
  flipY : Bool

def width (S : Shape) (p : Pose) : Nat := if p.swap then S.h else S.w
def height (S : Shape) (p : Pose) : Nat := if p.swap then S.w else S.h

def reflect (flip : Bool) (n t : Nat) : Nat := if flip then n-1-t else t

theorem reflect_bounded (flip : Bool) (n t : Nat) (ht : t < n) :
    reflect flip n t < n := by cases flip <;> simp [reflect] <;> omega

theorem reflect_inv (flip : Bool) (n t : Nat) (ht : t < n) :
    reflect flip n (reflect flip n t) = t := by cases flip <;> simp [reflect] <;> omega

theorem reflect_inj (flip : Bool) (n u v : Nat) (hu : u < n) (hv : v < n)
    (he : reflect flip n u = reflect flip n v) : u = v := by
  have h := congrArg (reflect flip n) he
  rw [reflect_inv flip n u hu,reflect_inv flip n v hv] at h
  exact h

def localX (S : Shape) (p : Pose) (x : Nat) : Nat :=
  reflect p.flipX (width S p) (x-p.x0)
def localY (S : Shape) (p : Pose) (y : Nat) : Nat :=
  reflect p.flipY (height S p) (y-p.y0)
def inPX (S : Shape) (p : Pose) (x : Nat) : Prop := p.x0 ≤ x ∧ x < p.x0+width S p
def inPY (S : Shape) (p : Pose) (y : Nat) : Prop := p.y0 ≤ y ∧ y < p.y0+height S p

def placedOcc (S : Shape) (p : Pose) (x y : Nat) : Prop :=
  inPX S p x ∧ inPY S p y ∧
    (if p.swap then S.occ (localY S p y) (localX S p x)
     else S.occ (localX S p x) (localY S p y))

theorem localX_bound (S : Shape) (p : Pose) (x : Nat) (hx : inPX S p x) :
    localX S p x < width S p := by
  unfold localX
  apply reflect_bounded
  unfold inPX at hx; omega

theorem localY_bound (S : Shape) (p : Pose) (y : Nat) (hy : inPY S p y) :
    localY S p y < height S p := by
  unfold localY
  apply reflect_bounded
  unfold inPY at hy; omega

theorem localX_inj (S : Shape) (p : Pose) (x z : Nat)
    (hx : inPX S p x) (hz : inPX S p z) (he : localX S p x = localX S p z) : x = z := by
  unfold inPX at hx hz
  have h := reflect_inj p.flipX (width S p) (x-p.x0) (z-p.x0) (by omega) (by omega) he
  omega

theorem localY_inj (S : Shape) (p : Pose) (y z : Nat)
    (hy : inPY S p y) (hz : inPY S p z) (he : localY S p y = localY S p z) : y = z := by
  unfold inPY at hy hz
  have h := reflect_inj p.flipY (height S p) (y-p.y0) (z-p.y0) (by omega) (by omega) he
  omega

theorem placed_row_budget (S : Shape) (p : Pose) (y : Nat) (hy : inPY S p y)
    (xs : List Nat) (nd : xs.Nodup)
    (hx : ∀ x ∈ xs, inPX S p x ∧ ¬placedOcc S p x y) :
    xs.length ≤ S.f := by
  let ys := xs.map (localX S p)
  have ndy : ys.Nodup := map_nd_on nd _ (fun x hx' z hz' he =>
    localX_inj S p x z (hx x hx').1 (hx z hz').1 he)
  have ly : ys.length = xs.length := by simp [ys]
  have yb := localY_bound S p y hy
  cases hp : p.swap
  · have yb' : localY S p y < S.h := by simpa [height,hp] using yb
    have hb := S.rowBudget (localY S p y) yb' ys ndy
    apply Nat.le_trans (Nat.le_of_eq ly.symm)
    apply hb
    intro x hx'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx'
    have h := hx z hz
    have b := localX_bound S p z h.1
    refine ⟨by simpa [width,hp] using b,?_⟩
    intro ho
    exact h.2 ⟨h.1,hy,by simpa [hp] using ho⟩
  · have yb' : localY S p y < S.w := by simpa [height,hp] using yb
    have hb := S.colBudget (localY S p y) yb' ys ndy
    apply Nat.le_trans (Nat.le_of_eq ly.symm)
    apply hb
    intro x hx'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx'
    have h := hx z hz
    have b := localX_bound S p z h.1
    refine ⟨by simpa [width,hp] using b,?_⟩
    intro ho
    exact h.2 ⟨h.1,hy,by simpa [hp] using ho⟩

theorem placed_col_budget (S : Shape) (p : Pose) (x : Nat) (hx : inPX S p x)
    (ys : List Nat) (nd : ys.Nodup)
    (hy : ∀ y ∈ ys, inPY S p y ∧ ¬placedOcc S p x y) :
    ys.length ≤ S.f := by
  let xs := ys.map (localY S p)
  have ndx : xs.Nodup := map_nd_on nd _ (fun y hy' z hz' he =>
    localY_inj S p y z (hy y hy').1 (hy z hz').1 he)
  have lx : xs.length = ys.length := by simp [xs]
  have xb := localX_bound S p x hx
  cases hp : p.swap
  · have xb' : localX S p x < S.w := by simpa [width,hp] using xb
    have hb := S.colBudget (localX S p x) xb' xs ndx
    apply Nat.le_trans (Nat.le_of_eq lx.symm)
    apply hb
    intro y hy'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    have h := hy z hz
    have b := localY_bound S p z h.1
    refine ⟨by simpa [height,hp] using b,?_⟩
    intro ho
    exact h.2 ⟨hx,h.1,by simpa [hp] using ho⟩
  · have xb' : localX S p x < S.h := by simpa [width,hp] using xb
    have hb := S.rowBudget (localX S p x) xb' xs ndx
    apply Nat.le_trans (Nat.le_of_eq lx.symm)
    apply hb
    intro y hy'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    have h := hy z hz
    have b := localY_bound S p z h.1
    refine ⟨by simpa [height,hp] using b,?_⟩
    intro ho
    exact h.2 ⟨hx,h.1,by simpa [hp] using ho⟩


theorem placed_missing (S : Shape) (p : Pose) :
    ∃ x y, inPX S p x ∧ inPY S p y ∧ ¬placedOcc S p x y := by
  obtain ⟨u,v,hu,hv,hn⟩ := S.missing
  let a := if p.swap then v else u
  let b := if p.swap then u else v
  have ha : a < width S p := by cases h : p.swap <;> simp [a,width,h,hu,hv]
  have hb : b < height S p := by cases h : p.swap <;> simp [b,height,h,hu,hv]
  let x := p.x0+reflect p.flipX (width S p) a
  let y := p.y0+reflect p.flipY (height S p) b
  have hx : inPX S p x := by
    have hh := reflect_bounded p.flipX (width S p) a ha
    unfold inPX
    dsimp [x]
    omega
  have hy : inPY S p y := by
    have hh := reflect_bounded p.flipY (height S p) b hb
    unfold inPY
    dsimp [y]
    omega
  have lx : localX S p x = a := by
    unfold localX
    have hh : x-p.x0 = reflect p.flipX (width S p) a := by dsimp [x]; omega
    rw [hh,reflect_inv _ _ _ ha]
  have ly : localY S p y = b := by
    unfold localY
    have hh : y-p.y0 = reflect p.flipY (height S p) b := by dsimp [y]; omega
    rw [hh,reflect_inv _ _ _ hb]
  refine ⟨x,y,hx,hy,?_⟩
  intro ho
  have hh := ho.2.2
  cases hp : p.swap <;> simp [hp,lx,ly,a,b] at hh <;> exact hn hh


-- Side strips are measured inward from one of the two extreme sides.
def StripX (S : Shape) (side : Bool) (k : Nat) : Prop :=
  ∀ u v, u < S.w → v < S.h → reflect side S.w u < k → S.occ u v
def StripY (S : Shape) (side : Bool) (k : Nat) : Prop :=
  ∀ u v, u < S.w → v < S.h → reflect side S.h v < k → S.occ u v

theorem preimage_X (S : Shape) (p : Pose) (u : Nat) (hu : u < width S p) :
    inPX S p (p.x0+reflect p.flipX (width S p) u) ∧
    localX S p (p.x0+reflect p.flipX (width S p) u)=u := by
  constructor
  · have hh := reflect_bounded p.flipX (width S p) u hu
    unfold inPX; omega
  · unfold localX
    rw [Nat.add_sub_cancel_left,reflect_inv _ _ _ hu]

theorem preimage_Y (S : Shape) (p : Pose) (v : Nat) (hv : v < height S p) :
    inPY S p (p.y0+reflect p.flipY (height S p) v) ∧
    localY S p (p.y0+reflect p.flipY (height S p) v)=v := by
  constructor
  · have hh := reflect_bounded p.flipY (height S p) v hv
    unfold inPY; omega
  · unfold localY
    rw [Nat.add_sub_cancel_left,reflect_inv _ _ _ hv]

theorem strip_to_template_y (S : Shape) (p : Pose) (k : Nat)
    (hs : p.swap=false) (hb : p.y0=0)
    (full : ∀ x y, inPX S p x → inPY S p y → y < k → placedOcc S p x y) :
    StripY S p.flipY k := by
  intro u v hu hv hvk
  have hu' : u < width S p := by simpa [width,hs] using hu
  have hv' : v < height S p := by simpa [height,hs] using hv
  let x := p.x0+reflect p.flipX (width S p) u
  let y := p.y0+reflect p.flipY (height S p) v
  have hx := preimage_X S p u hu'
  have hy := preimage_Y S p v hv'
  have hyk : y < k := by simpa [y,hb,height,hs] using hvk
  have ho := (full x y hx.1 hy.1 hyk).2.2
  have hx' : localX S p x=u := hx.2
  have hy' : localY S p y=v := hy.2
  simpa [hs,hx',hy'] using ho

theorem strip_to_template_x (S : Shape) (p : Pose) (k : Nat)
    (hs : p.swap=true) (hb : p.y0=0)
    (full : ∀ x y, inPX S p x → inPY S p y → y < k → placedOcc S p x y) :
    StripX S p.flipY k := by
  intro u v hu hv huk
  have hv' : v < width S p := by simpa [width,hs] using hv
  have hu' : u < height S p := by simpa [height,hs] using hu
  let x := p.x0+reflect p.flipX (width S p) v
  let y := p.y0+reflect p.flipY (height S p) u
  have hx := preimage_X S p v hv'
  have hy := preimage_Y S p u hu'
  have hyk : y < k := by simpa [y,hb,height,hs] using huk
  have ho := (full x y hx.1 hy.1 hyk).2.2
  have hx' : localX S p x=v := hx.2
  have hy' : localY S p y=u := hy.2
  simpa [hs,hx',hy'] using ho

-- Two perpendicular full extreme sides of the prototype guarantee a full
-- extreme column in every D4 image.
theorem full_col_from_two_sides (S : Shape) (p : Pose) (bx byy : Bool)
    (sx : StripX S bx 1) (sy : StripY S byy 1) :
    (∀ y, inPY S p y → placedOcc S p p.x0 y) ∨
    (∀ y, inPY S p y → placedOcc S p (p.x0+width S p-1) y) := by
  let side := if p.swap then byy else bx
  let n := width S p
  have hn : 0 < n := by have h := S.wide; cases hswap : p.swap <;> simp [n,width,hswap] <;> omega
  let u := reflect side n 0
  have hu : u < n := reflect_bounded side n 0 hn
  let x := p.x0+reflect p.flipX n u
  have hx := preimage_X S p u hu
  have hdist : reflect side n u=0 := reflect_inv side n 0 hn
  have hOcc : ∀ y, inPY S p y → placedOcc S p x y := by
    intro y hy
    have hY := localY_bound S p y hy
    refine ⟨hx.1,hy,?_⟩
    have hx' : localX S p x=u := hx.2
    cases hs : p.swap
    · have hu' : u < S.w := by simpa [n,width,hs] using hu
      have hv' : localY S p y < S.h := by simpa [height,hs] using hY
      have hd' : reflect bx S.w u < 1 := by
        have hh : reflect bx S.w u=0 := by simpa [side,n,width,hs] using hdist
        omega
      simpa [hs,hx'] using sx u (localY S p y) hu' hv' hd'
    · have hu' : u < S.h := by simpa [n,width,hs] using hu
      have hv' : localY S p y < S.w := by simpa [height,hs] using hY
      have hd' : reflect byy S.h u < 1 := by
        have hh : reflect byy S.h u=0 := by simpa [side,n,width,hs] using hdist
        omega
      simpa [hs,hx'] using sy (localY S p y) u hv' hu' hd'
  have hex : x=p.x0 ∨ x=p.x0+width S p-1 := by
    dsimp [x,u]
    cases h1 : p.flipX <;> cases h2 : side <;> simp [reflect,h1,h2,n] <;> omega
  rcases hex with h | h
  · left; simpa [h] using hOcc
  · right; simpa [h] using hOcc

def d4Packing {α : Type} (S : Shape) (ids : List α) (p : α → Pose) (W H : Nat)
    (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0 + width S (p i) ≤ W ∧ (p i).y0 + height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i ∈ ids, placedOcc S (p i) x y)
    (disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y,
      placedOcc S (p i) x y → ¬placedOcc S (p j) x y) : Packing α :=
    { ids := ids
      bw := W
      bh := H
      f := S.f
      x0 := fun i => (p i).x0
      x1 := fun i => (p i).x0 + width S (p i)
      y0 := fun i => (p i).y0
      y1 := fun i => (p i).y0 + height S (p i)
      occ := fun i => placedOcc S (p i)
      positive := positive
      boxWithin := boxWithin
      wide := by
        intro i hi
        have hw := S.wide
        cases hp : (p i).swap <;> simp [width,height,hp] <;> omega
      inside := by
        intro i hi x y ho
        exact ⟨ho.1.1,ho.1.2,ho.2.1.1,ho.2.1.2⟩
      cover := cover
      disjoint := disjoint
      rowBudget := by
        intro i hi y hy0 hy1 xs nd h
        exact placed_row_budget S (p i) y ⟨hy0,hy1⟩ xs nd
          (fun x hx => ⟨⟨(h x hx).1,(h x hx).2.1⟩,(h x hx).2.2⟩)
      colBudget := by
        intro i hi x hx0 hx1 ys nd h
        exact placed_col_budget S (p i) x ⟨hx0,hx1⟩ ys nd
          (fun y hy => ⟨⟨(h y hy).1,(h y hy).2.1⟩,(h y hy).2.2⟩) }

-- Given one bottom contact of each axis orientation, all tile images
-- have a full extreme column, and the prototype has two perpendicular
-- full side strips of thickness min(w,h)-f.
theorem two_full_strips {α : Type} (S : Shape) (ids : List α) (p : α → Pose) (W H : Nat)
    (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0 + width S (p i) ≤ W ∧ (p i).y0 + height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i ∈ ids, placedOcc S (p i) x y)
    (disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y,
      placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (B C : α) (hB : B ∈ ids) (hC : C ∈ ids)
    (swapB : (p B).swap=false) (swapC : (p C).swap=true)
    (bottomB : (p B).y0=0) (bottomC : (p C).y0=0) :
    StripX S (p C).flipY (min S.w S.h-S.f) ∧
    StripY S (p B).flipY (min S.w S.h-S.f) := by
  let F := d4Packing S ids p W H positive boxWithin cover disjoint
  have row (i : α) (hi : i ∈ ids) (bot : (p i).y0=0) :
      ∀ x y, inPX S (p i) x → inPY S (p i) y → y < 1 → placedOcc S (p i) x y := by
    intro x y hx hy hy1
    have h : y=0 := by omega
    subst y
    exact bottom_row_full F i hi bot x hx
  have sy := strip_to_template_y S (p B) 1 swapB bottomB (row B hB bottomB)
  have sx := strip_to_template_x S (p C) 1 swapC bottomC (row C hC bottomC)
  have fullCol : ∀ i ∈ F.ids,
      (∀ y, InY F i y → F.occ i (F.x0 i) y) ∨
      (∀ y, InY F i y → F.occ i (F.x1 i-1) y) := by
    intro i hi
    exact full_col_from_two_sides S (p i) (p C).flipY (p B).flipY sx sy
  let m := min S.w S.h
  have hm : 2*F.f < m := by dsimp [F,d4Packing,m]; have h := S.wide; omega
  have hmin : ∀ i ∈ F.ids, m ≤ F.x1 i-F.x0 i ∧ m ≤ F.y1 i-F.y0 i := by
    intro i hi
    dsimp [F,d4Packing,m]
    cases hs : (p i).swap <;> simp [width,height,hs] <;> omega
  have fB := bottom_strip_full F m hm hmin fullCol B hB bottomB
  have fC := bottom_strip_full F m hm hmin fullCol C hC bottomC
  exact ⟨strip_to_template_x S (p C) (m-S.f) swapC bottomC fC,
         strip_to_template_y S (p B) (m-S.f) swapB bottomB fB⟩


-- Uniform width of all bottom boxes divides the board width, by stepping
-- to the immediately preceding bottom box. No cardinality formalism needed.
theorem bottom_uniform_dvd {α : Type} (F : Packing α) (d : Nat)
    (uniform : ∀ i ∈ F.ids, F.y0 i=0 → F.x1 i-F.x0 i=d) :
    d ∣ F.bw := by
  have starts : ∀ a : Nat, ∀ B ∈ F.ids, F.y0 B=0 → F.x0 B=a → d ∣ a := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro B hB bottomB hxB
      by_cases hzero : a=0
      · exact ⟨0,by omega⟩
      · have boundsB := F.boxWithin B hB
        have wB := F.wide B hB
        obtain ⟨C,hC,hoC⟩ := F.cover (a-1) 0 (by omega) F.positive.2
        have boxC := F.inside C hC (a-1) 0 hoC
        have bottomC : F.y0 C=0 := by omega
        have ne : B ≠ C := by
          intro he; subst C; omega
        have disj := bottom_disjoint F B C hB hC ne bottomB bottomC
        have adj : F.x1 C=a := by omega
        have hlt : F.x0 C < a := by omega
        obtain ⟨k,hk⟩ := ih (F.x0 C) hlt C hC bottomC rfl
        have wC := uniform C hC bottomC
        have hw := F.wide C hC
        refine ⟨k+1,?_⟩
        rw [Nat.mul_add,Nat.mul_one]
        omega
  obtain ⟨B,hB,hoB⟩ := F.cover (F.bw-1) 0 (by have := F.positive.1; omega) F.positive.2
  have boxB := F.inside B hB (F.bw-1) 0 hoB
  have bottomB : F.y0 B=0 := by omega
  have boundsB := F.boxWithin B hB
  have rightB : F.x1 B=F.bw := by omega
  obtain ⟨k,hk⟩ := starts (F.x0 B) B hB bottomB rfl
  have wB := uniform B hB bottomB
  have hw := F.wide B hB
  refine ⟨k+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

-- Abstract prime divisor property suffices to derive both bottom orientations,
-- for a nonbar tile (both dimensions strictly between 1 and board width).
theorem both_bottom_orientations {α : Type} (S : Shape) (ids : List α) (p : α → Pose) (W H : Nat)
    (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0 + width S (p i) ≤ W ∧ (p i).y0 + height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i ∈ ids, placedOcc S (p i) x y)
    (disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y,
      placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (primeDiv : ∀ d, d ∣ W → d=1 ∨ d=W)
    (small : 1 < S.w ∧ S.w < W ∧ 1 < S.h ∧ S.h < W) :
    (∃ i ∈ ids, (p i).y0=0 ∧ (p i).swap=false) ∧
    (∃ i ∈ ids, (p i).y0=0 ∧ (p i).swap=true) := by
  classical
  let F := d4Packing S ids p W H positive boxWithin cover disjoint
  constructor
  · apply Classical.byContradiction
    intro hn
    have un : ∀ i ∈ F.ids, F.y0 i=0 → F.x1 i-F.x0 i=S.h := by
      intro i hi hb
      have hs : (p i).swap=true := by
        cases h : (p i).swap
        · exfalso; exact hn ⟨i,hi,hb,h⟩
        · rfl
      change (p i).x0 + width S (p i) - (p i).x0 = _
      simp [width,hs] <;> omega
    have hv : S.h ∣ W := bottom_uniform_dvd F S.h un
    have h := primeDiv S.h hv
    omega
  · apply Classical.byContradiction
    intro hn
    have un : ∀ i ∈ F.ids, F.y0 i=0 → F.x1 i-F.x0 i=S.w := by
      intro i hi hb
      have hs : (p i).swap=false := by
        cases h : (p i).swap
        · rfl
        · exfalso; exact hn ⟨i,hi,hb,h⟩
      change (p i).x0 + width S (p i) - (p i).x0 = _
      simp [width,hs] <;> omega
    have hv : S.w ∣ W := bottom_uniform_dvd F S.w un
    have h := primeDiv S.w hv
    omega

theorem prime_two_strips {α : Type} (S : Shape) (ids : List α) (p : α → Pose) (W H : Nat)
    (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0 + width S (p i) ≤ W ∧ (p i).y0 + height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i ∈ ids, placedOcc S (p i) x y)
    (disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y,
      placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (primeDiv : ∀ d, d ∣ W → d=1 ∨ d=W)
    (small : 1 < S.w ∧ S.w < W ∧ 1 < S.h ∧ S.h < W) :
    ∃ bx byy, StripX S bx (min S.w S.h-S.f) ∧ StripY S byy (min S.w S.h-S.f) := by
  obtain ⟨⟨B,hB,bottomB,swapB⟩,⟨C,hC,bottomC,swapC⟩⟩ :=
    both_bottom_orientations S ids p W H positive boxWithin cover disjoint primeDiv small
  exact ⟨(p C).flipY,(p B).flipY,
    two_full_strips S ids p W H positive boxWithin cover disjoint B C hB hC swapB swapC bottomB bottomC⟩

end DenseStrips

-- Module: CornerPair

namespace CornerPair

def seg (lo hi : Nat) : List Nat := (List.range (hi-lo)).map (fun x => lo+x)

theorem seg_mem (lo hi x : Nat) : x ∈ seg lo hi ↔ lo ≤ x ∧ x < hi := by
  unfold seg
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hj
    omega
  · intro hx
    apply List.mem_map.mpr
    exact ⟨x-lo,List.mem_range.mpr (by omega),by omega⟩

theorem seg_length (lo hi : Nat) : (seg lo hi).length = hi-lo := by simp [seg]

theorem map_nd {α β : Type} {l : List α} (h : l.Nodup) (g : α → β)
    (inj : ∀ x y, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact h.1 (inj y x he ▸ hy)

theorem seg_nd (lo hi : Nat) : (seg lo hi).Nodup := by
  exact map_nd List.nodup_range _ (by intro x y h; omega)

theorem cover2 (xs : List Nat) (p q : Nat → Bool)
    (h : ∀ x ∈ xs, p x = true ∨ q x = true) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at hx ⊢ <;> omega

theorem cover3 (xs : List Nat) (p q r : Nat → Bool)
    (h : ∀ x ∈ xs, p x = true ∨ q x = true ∨ r x = true) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length + (xs.filter r).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
      simp [hp,hq,hr] at hx ⊢ <;> omega

structure Packing (α : Type) where
  ids : List α
  bw : Nat
  bh : Nat
  f : Nat
  x0 : α → Nat
  x1 : α → Nat
  y0 : α → Nat
  y1 : α → Nat
  occ : α → Nat → Nat → Prop
  positive : 0 < bw ∧ 0 < bh
  boxWithin : ∀ i ∈ ids, x1 i ≤ bw ∧ y1 i ≤ bh
  wide : ∀ i ∈ ids, 2*f < x1 i-x0 i ∧ 2*f < y1 i-y0 i
  inside : ∀ i ∈ ids, ∀ x y, occ i x y → x0 i ≤ x ∧ x < x1 i ∧ y0 i ≤ y ∧ y < y1 i
  cover : ∀ x y, x < bw → y < bh → ∃ i ∈ ids, occ i x y
  disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x y, occ i x y → ¬occ j x y
  rowBudget : ∀ i ∈ ids, ∀ y, y0 i ≤ y → y < y1 i → ∀ xs : List Nat,
    xs.Nodup → (∀ x ∈ xs, x0 i ≤ x ∧ x < x1 i ∧ ¬occ i x y) → xs.length ≤ f
  colBudget : ∀ i ∈ ids, ∀ x, x0 i ≤ x → x < x1 i → ∀ ys : List Nat,
    ys.Nodup → (∀ y ∈ ys, y0 i ≤ y ∧ y < y1 i ∧ ¬occ i x y) → ys.length ≤ f

def InX {α : Type} (F : Packing α) (i : α) (x : Nat) : Prop := F.x0 i ≤ x ∧ x < F.x1 i
def InY {α : Type} (F : Packing α) (i : α) (y : Nat) : Prop := F.y0 i ≤ y ∧ y < F.y1 i

noncomputable def rowHole {α : Type} (F : Packing α) (i : α) (y x : Nat) : Bool :=
  @decide (InX F i x ∧ ¬F.occ i x y) (Classical.propDecidable _)
noncomputable def colHole {α : Type} (F : Packing α) (i : α) (x y : Nat) : Bool :=
  @decide (InY F i y ∧ ¬F.occ i x y) (Classical.propDecidable _)

theorem rowHole_true {α : Type} (F : Packing α) (i : α) (y x : Nat) :
    rowHole F i y x = true ↔ InX F i x ∧ ¬F.occ i x y := by
  unfold rowHole
  exact @decide_eq_true_iff _ (Classical.propDecidable _)
theorem colHole_true {α : Type} (F : Packing α) (i : α) (x y : Nat) :
    colHole F i x y = true ↔ InY F i y ∧ ¬F.occ i x y := by
  unfold colHole
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem row_filter_bound {α : Type} (F : Packing α) (i : α) (hi : i ∈ F.ids)
    (y : Nat) (hy : InY F i y) (xs : List Nat) (nd : xs.Nodup) :
    (xs.filter (rowHole F i y)).length ≤ F.f := by
  classical
  let p := rowHole F i y
  change (xs.filter p).length ≤ F.f
  apply F.rowBudget i hi y hy.1 hy.2 _ (nd.filter _)
  intro x hx
  have h := (List.mem_filter.mp hx).2
  have hh : InX F i x ∧ ¬F.occ i x y := (rowHole_true F i y x).mp h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem col_filter_bound {α : Type} (F : Packing α) (i : α) (hi : i ∈ F.ids)
    (x : Nat) (hx : InX F i x) (ys : List Nat) (nd : ys.Nodup) :
    (ys.filter (colHole F i x)).length ≤ F.f := by
  classical
  let p := colHole F i x
  change (ys.filter p).length ≤ F.f
  apply F.colBudget i hi x hx.1 hx.2 _ (nd.filter _)
  intro y hy
  have h := (List.mem_filter.mp hy).2
  have hh : InY F i y ∧ ¬F.occ i x y := (colHole_true F i x y).mp h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem row_overlap {α : Type} (F : Packing α) (i j : α)
    (hi : i ∈ F.ids) (hj : j ∈ F.ids) (ne : i ≠ j)
    (y : Nat) (hyi : InY F i y) (hyj : InY F j y) :
    min (F.x1 i) (F.x1 j) - max (F.x0 i) (F.x0 j) ≤ 2*F.f := by
  classical
  let xs := seg (max (F.x0 i) (F.x0 j)) (min (F.x1 i) (F.x1 j))
  let p := rowHole F i y
  let q := rowHole F j y
  have hc : ∀ x ∈ xs, p x = true ∨ q x = true := by
    intro x hx
    have h := (seg_mem _ _ _).mp hx
    have hxi : InX F i x := by unfold InX; omega
    have hxj : InX F j x := by unfold InX; omega
    by_cases ho : F.occ i x y
    · right
      exact (rowHole_true F j y x).mpr ⟨hxj,F.disjoint i hi j hj ne x y ho⟩
    · left
      exact (rowHole_true F i y x).mpr ⟨hxi,ho⟩
  have hcount := cover2 xs p q hc
  have hp : (xs.filter p).length ≤ F.f := row_filter_bound F i hi y hyi xs (seg_nd _ _)
  have hq : (xs.filter q).length ≤ F.f := row_filter_bound F j hj y hyj xs (seg_nd _ _)
  have hl : xs.length = min (F.x1 i) (F.x1 j) - max (F.x0 i) (F.x0 j) := seg_length _ _
  omega

theorem col_overlap {α : Type} (F : Packing α) (i j : α)
    (hi : i ∈ F.ids) (hj : j ∈ F.ids) (ne : i ≠ j)
    (x : Nat) (hxi : InX F i x) (hxj : InX F j x) :
    min (F.y1 i) (F.y1 j) - max (F.y0 i) (F.y0 j) ≤ 2*F.f := by
  classical
  let ys := seg (max (F.y0 i) (F.y0 j)) (min (F.y1 i) (F.y1 j))
  let p := colHole F i x
  let q := colHole F j x
  have hc : ∀ y ∈ ys, p y = true ∨ q y = true := by
    intro y hy
    have h := (seg_mem _ _ _).mp hy
    have hyi : InY F i y := by unfold InY; omega
    have hyj : InY F j y := by unfold InY; omega
    by_cases ho : F.occ i x y
    · right
      exact (colHole_true F j x y).mpr ⟨hyj,F.disjoint i hi j hj ne x y ho⟩
    · left
      exact (colHole_true F i x y).mpr ⟨hyi,ho⟩
  have hcount := cover2 ys p q hc
  have hp : (ys.filter p).length ≤ F.f := col_filter_bound F i hi x hxi ys (seg_nd _ _)
  have hq : (ys.filter q).length ≤ F.f := col_filter_bound F j hj x hxj ys (seg_nd _ _)
  have hl : ys.length = min (F.y1 i) (F.y1 j) - max (F.y0 i) (F.y0 j) := seg_length _ _
  omega


def BoxMem {α : Type} (F : Packing α) (i : α) (x y : Nat) : Prop := InX F i x ∧ InY F i y
def Missing {α : Type} (F : Packing α) (i : α) (x y : Nat) : Prop := BoxMem F i x y ∧ ¬F.occ i x y

def XLT {α : Type} (F : Packing α) (i j : α) : Prop :=
  F.x0 i < F.x0 j ∧ F.x1 i < F.x1 j
def YLT {α : Type} (F : Packing α) (i j : α) : Prop :=
  F.y0 i < F.y0 j ∧ F.y1 i < F.y1 j

structure Strips {α : Type} (F : Packing α) where
  right : α → Bool
  above : α → Bool
  fullX : ∀ i ∈ F.ids, ∀ x y, BoxMem F i x y →
    (if right i then x < F.x0 i+F.f+1 else F.x1 i ≤ x+F.f+1) → F.occ i x y
  fullY : ∀ i ∈ F.ids, ∀ x y, BoxMem F i x y →
    (if above i then y < F.y0 i+F.f+1 else F.y1 i ≤ y+F.f+1) → F.occ i x y

namespace Strips
variable {α : Type} {F : Packing α} (S : Strips F)

def CX (i : α) : Nat := if S.right i then F.x1 i-1 else F.x0 i
def CY (i : α) : Nat := if S.above i then F.y1 i-1 else F.y0 i

def OutX (i j : α) : Prop := if S.right i then XLT F i j else XLT F j i
def OutY (i j : α) : Prop := if S.above i then YLT F i j else YLT F j i

theorem both_axes_order {i j : α} (hi : i ∈ F.ids) (hj : j ∈ F.ids)
    (ne : i≠j) {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) :
    (XLT F i j ∨ XLT F j i) ∧ (YLT F i j ∨ YLT F j i) := by
  have hwi := F.wide i hi
  have hwj := F.wide j hj
  have hx := row_overlap F i j hi hj ne y hpi.2 hpj.2
  have hy := col_overlap F i j hi hj ne x hpi.1 hpj.1
  unfold XLT YLT
  omega

theorem miss_outX {i j : α} (hi : i∈F.ids) (hj : j∈F.ids) (ne : i≠j)
    {x y : Nat} (hmi : Missing F i x y) (hpj : BoxMem F j x y) : S.OutX i j := by
  have hr := (both_axes_order hi hj ne hmi.1 hpj).1
  have hwi := (F.wide i hi).1
  have hxi := hmi.1.1
  have hxj := hpj.1
  have hyi := hmi.1.2
  have hyj := hpj.2
  unfold InX at hxi hxj
  by_cases he : S.right i = true
  · simp [OutX,he]
    rcases hr with h|h
    · exact h
    · have hnot : F.x0 i+F.f+1 ≤ x := by
        by_cases hlt : x < F.x0 i+F.f+1
        · exact False.elim (hmi.2 (S.fullX i hi x y hmi.1 (by simpa [he] using hlt)))
        · omega
      unfold XLT at h
      let xs := seg (F.x0 i) (F.x0 i+F.f+1)
      have hcount := F.rowBudget j hj y hyj.1 hyj.2 xs (seg_nd _ _) (by
        intro z hz
        have hz' := (seg_mem _ _ _).mp hz
        have hzbox : BoxMem F i z y := ⟨⟨hz'.1,by omega⟩,hyi⟩
        have hzo := S.fullX i hi z y hzbox (by simpa [he] using hz'.2)
        exact ⟨by omega,by omega,F.disjoint i hi j hj ne z y hzo⟩)
      have hlen : xs.length=F.f+1 := by dsimp [xs]; rw [seg_length]; omega
      omega
  · have he' : S.right i = false := by cases h : S.right i <;> simp_all
    simp [OutX,he']
    rcases hr with h|h
    · have hnot : x+F.f+1 < F.x1 i := by
        by_cases hge : F.x1 i ≤ x+F.f+1
        · exact False.elim (hmi.2 (S.fullX i hi x y hmi.1 (by simpa [he'] using hge)))
        · omega
      unfold XLT at h
      let xs := seg (F.x1 i-(F.f+1)) (F.x1 i)
      have hcount := F.rowBudget j hj y hyj.1 hyj.2 xs (seg_nd _ _) (by
        intro z hz
        have hz' := (seg_mem _ _ _).mp hz
        have hzbox : BoxMem F i z y := ⟨⟨by omega,hz'.2⟩,hyi⟩
        have hzo := S.fullX i hi z y hzbox (by simp [he']; omega)
        exact ⟨by omega,by omega,F.disjoint i hi j hj ne z y hzo⟩)
      have hlen : xs.length=F.f+1 := by dsimp [xs]; rw [seg_length]; omega
      omega
    · exact h

theorem miss_outY {i j : α} (hi : i∈F.ids) (hj : j∈F.ids) (ne : i≠j)
    {x y : Nat} (hmi : Missing F i x y) (hpj : BoxMem F j x y) : S.OutY i j := by
  have hr := (both_axes_order hi hj ne hmi.1 hpj).2
  have hwi := (F.wide i hi).2
  have hxi := hmi.1.1
  have hxj := hpj.1
  have hyi := hmi.1.2
  have hyj := hpj.2
  unfold InY at hyi hyj
  by_cases he : S.above i = true
  · simp [OutY,he]
    rcases hr with h|h
    · exact h
    · have hnot : F.y0 i+F.f+1 ≤ y := by
        by_cases hlt : y < F.y0 i+F.f+1
        · exact False.elim (hmi.2 (S.fullY i hi x y hmi.1 (by simpa [he] using hlt)))
        · omega
      unfold YLT at h
      let ys := seg (F.y0 i) (F.y0 i+F.f+1)
      have hcount := F.colBudget j hj x hxj.1 hxj.2 ys (seg_nd _ _) (by
        intro z hz
        have hz' := (seg_mem _ _ _).mp hz
        have hzbox : BoxMem F i x z := ⟨hxi,⟨hz'.1,by omega⟩⟩
        have hzo := S.fullY i hi x z hzbox (by simpa [he] using hz'.2)
        exact ⟨by omega,by omega,F.disjoint i hi j hj ne x z hzo⟩)
      have hlen : ys.length=F.f+1 := by dsimp [ys]; rw [seg_length]; omega
      omega
  · have he' : S.above i = false := by cases h : S.above i <;> simp_all
    simp [OutY,he']
    rcases hr with h|h
    · have hnot : y+F.f+1 < F.y1 i := by
        by_cases hge : F.y1 i ≤ y+F.f+1
        · exact False.elim (hmi.2 (S.fullY i hi x y hmi.1 (by simpa [he'] using hge)))
        · omega
      unfold YLT at h
      let ys := seg (F.y1 i-(F.f+1)) (F.y1 i)
      have hcount := F.colBudget j hj x hxj.1 hxj.2 ys (seg_nd _ _) (by
        intro z hz
        have hz' := (seg_mem _ _ _).mp hz
        have hzbox : BoxMem F i x z := ⟨hxi,⟨by omega,hz'.2⟩⟩
        have hzo := S.fullY i hi x z hzbox (by simp [he']; omega)
        exact ⟨by omega,by omega,F.disjoint i hi j hj ne x z hzo⟩)
      have hlen : ys.length=F.f+1 := by dsimp [ys]; rw [seg_length]; omega
      omega
    · exact h


theorem miss_corner {i j : α} (hi : i∈F.ids) (hj : j∈F.ids) (ne : i≠j)
    {x y : Nat} (hmi : Missing F i x y) (hpj : BoxMem F j x y) :
    BoxMem F i (S.CX i) (S.CY i) ∧ BoxMem F j (S.CX i) (S.CY i) := by
  have hwi := F.wide i hi
  have hx := S.miss_outX hi hj ne hmi hpj
  have hy := S.miss_outY hi hj ne hmi hpj
  have hxi := hmi.1.1
  have hyi := hmi.1.2
  have hxj := hpj.1
  have hyj := hpj.2
  cases hr : S.right i <;> cases ht : S.above i <;>
    simp [OutX,OutY,hr,ht,XLT,YLT] at hx hy <;>
    simp [BoxMem,CX,CY,hr,ht,InX,InY] at * <;> omega

include S in
theorem middle_x_occ {i j k : α} (hi : i∈F.ids) (hj : j∈F.ids) (hk : k∈F.ids)
    (hij : i≠j) (hjk : j≠k) (h1 : XLT F i j) (h2 : XLT F j k)
    {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) (hpk : BoxMem F k x y) :
    F.occ j x y := by
  by_cases he : F.occ j x y
  · exact he
  · have o1 := S.miss_outX hj hi (Ne.symm hij) ⟨hpj,he⟩ hpi
    have o2 := S.miss_outX hj hk hjk ⟨hpj,he⟩ hpk
    cases hr : S.right j <;> simp [OutX,hr,XLT] at o1 o2 <;> unfold XLT at h1 h2 <;> omega

include S in
theorem middle_y_occ {i j k : α} (hi : i∈F.ids) (hj : j∈F.ids) (hk : k∈F.ids)
    (hij : i≠j) (hjk : j≠k) (h1 : YLT F i j) (h2 : YLT F j k)
    {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) (hpk : BoxMem F k x y) :
    F.occ j x y := by
  by_cases he : F.occ j x y
  · exact he
  · have o1 := S.miss_outY hj hi (Ne.symm hij) ⟨hpj,he⟩ hpi
    have o2 := S.miss_outY hj hk hjk ⟨hpj,he⟩ hpk
    cases hr : S.above j <;> simp [OutY,hr,YLT] at o1 o2 <;> unfold YLT at h1 h2 <;> omega

include S in
theorem triple_middle_y {i j k : α} (hi : i∈F.ids) (hj : j∈F.ids) (hk : k∈F.ids)
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (h1 : XLT F i j) (h2 : XLT F j k)
    {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) (hpk : BoxMem F k x y) :
    (YLT F i j ∧ YLT F j k) ∨ (YLT F k j ∧ YLT F j i) := by
  have hyij := (both_axes_order hi hj hij hpi hpj).2
  have hyik := (both_axes_order hi hk hik hpi hpk).2
  have hyjk := (both_axes_order hj hk hjk hpj hpk).2
  have ho := S.middle_x_occ hi hj hk hij hjk h1 h2 hpi hpj hpk
  have ni : ¬ ((YLT F j i ∧ YLT F i k) ∨ (YLT F k i ∧ YLT F i j)) := by
    intro hh
    have he : F.occ i x y := by
      rcases hh with ⟨h3,h4⟩|⟨h3,h4⟩
      · exact S.middle_y_occ hj hi hk (Ne.symm hij) hik h3 h4 hpj hpi hpk
      · exact S.middle_y_occ hk hi hj (Ne.symm hik) hij h3 h4 hpk hpi hpj
    exact F.disjoint j hj i hi (Ne.symm hij) x y ho he
  have nk : ¬ ((YLT F i k ∧ YLT F k j) ∨ (YLT F j k ∧ YLT F k i)) := by
    intro hh
    have he : F.occ k x y := by
      rcases hh with ⟨h3,h4⟩|⟨h3,h4⟩
      · exact S.middle_y_occ hi hk hj hik (Ne.symm hjk) h3 h4 hpi hpk hpj
      · exact S.middle_y_occ hj hk hi hjk (Ne.symm hik) h3 h4 hpj hpk hpi
    exact F.disjoint j hj k hk hjk x y ho he
  rcases hyij with a|a <;> rcases hyik with b|b <;> rcases hyjk with c|c <;>
    first
    | exact Or.inl ⟨a,c⟩
    | exact Or.inr ⟨c,a⟩
    | exact False.elim (ni (Or.inl ⟨a,b⟩))
    | exact False.elim (ni (Or.inr ⟨b,a⟩))
    | exact False.elim (nk (Or.inl ⟨b,c⟩))
    | exact False.elim (nk (Or.inr ⟨c,b⟩))
    | have aa := a.1; have bb := b.1; have cc := c.1; omega

include S in
theorem middle_covers_outer {i j k : α} (hi : i∈F.ids) (hj : j∈F.ids) (hk : k∈F.ids)
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (h1 : XLT F i j) (h2 : XLT F j k)
    {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) (hpk : BoxMem F k x y)
    (u v : Nat) (hpu : BoxMem F i u v) (hpv : BoxMem F k u v) : F.occ j u v := by
  have hY := S.triple_middle_y hi hj hk hij hjk hik h1 h2 hpi hpj hpk
  have hpj' : BoxMem F j u v := by
    unfold BoxMem InX InY at hpu hpv ⊢
    unfold XLT at h1 h2
    unfold YLT at hY
    omega
  exact S.middle_x_occ hi hj hk hij hjk h1 h2 hpu hpj' hpv

def Edge (i j : α) : Prop := ∃ x y, Missing F i x y ∧ F.occ j x y

theorem edge_ne {i j : α} (e : Edge (F := F) i j) : i≠j := by
  intro h; subst j
  obtain ⟨x,y,hm,ho⟩ := e
  exact hm.2 ho

theorem edge_box {i j : α} (hi : i∈F.ids) (hj : j∈F.ids) (e : Edge (F := F) i j) :
    BoxMem F i (S.CX i) (S.CY i) ∧ BoxMem F j (S.CX i) (S.CY i) ∧ S.OutX i j ∧ S.OutY i j := by
  obtain ⟨x,y,hm,ho⟩ := e
  have hpj := F.inside j hj x y ho
  have hpj' : BoxMem F j x y := ⟨⟨hpj.1,hpj.2.1⟩,hpj.2.2⟩
  have ne : i≠j := edge_ne ⟨x,y,hm,ho⟩
  have h := S.miss_corner hi hj ne hm hpj'
  exact ⟨h.1,h.2,S.miss_outX hi hj ne hm hpj',S.miss_outY hi hj ne hm hpj'⟩

include S in
theorem unique_successor {i j k : α} (hi : i∈F.ids) (hj : j∈F.ids) (hk : k∈F.ids)
    (e1 : Edge (F := F) i j) (e2 : Edge (F := F) i k) : j=k := by
  by_cases e : j=k
  · exact e
  · have hij := edge_ne e1
    have hik := edge_ne e2
    have he1 := S.edge_box hi hj e1
    have he2 := S.edge_box hi hk e2
    have hpi := he1.1
    have hpj := he1.2.1
    have hpk := he2.2.1
    have hjk := (both_axes_order hj hk e hpj hpk).1
    have hjout := he1.2.2.1
    have hkout := he2.2.2.1
    have fail_outer (l m o : α) (hl : l∈F.ids) (hm : m∈F.ids) (ho : o∈F.ids)
        (nlm : l≠m) (nmo : m≠o) (nlo : l≠o) (h1 : XLT F l m) (h2 : XLT F m o)
        (hpl : BoxMem F l (S.CX i) (S.CY i)) (hpm : BoxMem F m (S.CX i) (S.CY i))
        (hpo : BoxMem F o (S.CX i) (S.CY i))
        (ei : (Edge (F := F) l o) ∨ (Edge (F := F) o l)) : False := by
      rcases ei with e'|e'
      · obtain ⟨x,y,hmiss,hocc⟩ := e'
        have hb := F.inside o ho x y hocc
        have hmid := S.middle_covers_outer hl hm ho nlm nmo nlo h1 h2 hpl hpm hpo x y hmiss.1 ⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩
        exact F.disjoint m hm o ho nmo x y hmid hocc
      · obtain ⟨x,y,hmiss,hocc⟩ := e'
        have hb := F.inside l hl x y hocc
        have hmid := S.middle_covers_outer hl hm ho nlm nmo nlo h1 h2 hpl hpm hpo x y ⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩ hmiss.1
        exact F.disjoint m hm l hl (Ne.symm nlm) x y hmid hocc
    apply False.elim
    cases hr : S.right i
    · simp [OutX,hr] at hjout hkout
      rcases hjk with h|h
      · exact fail_outer j k i hj hk hi e (Ne.symm hik) (Ne.symm hij) h hkout hpj hpk hpi (Or.inr e1)
      · exact fail_outer k j i hk hj hi (Ne.symm e) (Ne.symm hij) (Ne.symm hik) h hjout hpk hpj hpi (Or.inr e2)
    · simp [OutX,hr] at hjout hkout
      rcases hjk with h|h
      · exact fail_outer i j k hi hj hk hij e hik hjout h hpi hpj hpk (Or.inl e2)
      · exact fail_outer i k j hi hk hj hik (Ne.symm e) hij hkout h hpi hpk hpj (Or.inl e1)


include S in
theorem no_double_missing {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Edge (F := F) i j) {x y : Nat} (hpi : BoxMem F i x y) (hpj : BoxMem F j x y) :
    F.occ i x y ∨ F.occ j x y := by
  by_cases hoi : F.occ i x y
  · exact Or.inl hoi
  · by_cases hoj : F.occ j x y
    · exact Or.inr hoj
    · apply False.elim
      have hb := F.boxWithin i hi
      obtain ⟨k,hk,hok⟩ := F.cover x y (by have h := hpi.1.2; omega) (by have h := hpi.2.2; omega)
      have hik : i≠k := by intro he; subst k; exact hoi hok
      have hjk : j≠k := by intro he; subst k; exact hoj hok
      have hij := edge_ne e
      have hkbox := F.inside k hk x y hok
      have hpk : BoxMem F k x y := ⟨⟨hkbox.1,hkbox.2.1⟩,hkbox.2.2⟩
      have oij := (both_axes_order hi hj hij hpi hpj).1
      have oik := (both_axes_order hi hk hik hpi hpk).1
      have ojk := (both_axes_order hj hk hjk hpj hpk).1
      have ni : ¬ ((XLT F j i ∧ XLT F i k) ∨ (XLT F k i ∧ XLT F i j)) := by
        intro hh
        rcases hh with ⟨h3,h4⟩|⟨h3,h4⟩
        · exact hoi (S.middle_x_occ hj hi hk (Ne.symm hij) hik h3 h4 hpj hpi hpk)
        · exact hoi (S.middle_x_occ hk hi hj (Ne.symm hik) hij h3 h4 hpk hpi hpj)
      have nj : ¬ ((XLT F i j ∧ XLT F j k) ∨ (XLT F k j ∧ XLT F j i)) := by
        intro hh
        rcases hh with ⟨h3,h4⟩|⟨h3,h4⟩
        · exact hoj (S.middle_x_occ hi hj hk hij hjk h3 h4 hpi hpj hpk)
        · exact hoj (S.middle_x_occ hk hj hi (Ne.symm hjk) (Ne.symm hij) h3 h4 hpk hpj hpi)
      have mk : (XLT F i k ∧ XLT F k j) ∨ (XLT F j k ∧ XLT F k i) := by
        rcases oij with a|a <;> rcases oik with b|b <;> rcases ojk with c|c <;>
          first
          | exact Or.inl ⟨b,c⟩
          | exact Or.inr ⟨c,b⟩
          | exact False.elim (ni (Or.inl ⟨a,b⟩))
          | exact False.elim (ni (Or.inr ⟨b,a⟩))
          | exact False.elim (nj (Or.inl ⟨a,c⟩))
          | exact False.elim (nj (Or.inr ⟨c,a⟩))
          | have aa := a.1; have bb := b.1; have cc := c.1; omega
      obtain ⟨u,v,hm,ho⟩ := e
      have hbj := F.inside j hj u v ho
      have hpj' : BoxMem F j u v := ⟨⟨hbj.1,hbj.2.1⟩,hbj.2.2⟩
      have hoK : F.occ k u v := by
        rcases mk with ⟨a,b⟩ | ⟨a,b⟩
        · exact S.middle_covers_outer hi hk hj hik (Ne.symm hjk) hij a b hpi hpk hpj u v hm.1 hpj'
        · exact S.middle_covers_outer hj hk hi hjk (Ne.symm hik) (Ne.symm hij) a b hpj hpk hpi u v hpj' hm.1
      exact F.disjoint k hk j hj (Ne.symm hjk) u v hoK ho

def CornerRect (i : α) : Prop :=
  ∃ lx hx ly hy : Nat, lx < hx ∧ ly < hy ∧
    F.x0 i ≤ lx ∧ hx ≤ F.x1 i ∧ F.y0 i ≤ ly ∧ hy ≤ F.y1 i ∧
    (if S.right i then hx=F.x1 i else lx=F.x0 i) ∧
    (if S.above i then hy=F.y1 i else ly=F.y0 i) ∧
    ∀ x y, Missing F i x y ↔ lx ≤ x ∧ x < hx ∧ ly ≤ y ∧ y < hy

include S in
theorem edge_missing_iff {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Edge (F := F) i j) {x y : Nat} (hmi : Missing F i x y) : F.occ j x y := by
  have hwithin := F.boxWithin i hi
  obtain ⟨k,hk,hok⟩ := F.cover x y (by have h:=hmi.1.1.2;omega) (by have h:=hmi.1.2.2;omega)
  have eq := S.unique_successor hi hj hk e ⟨x,y,hmi,hok⟩
  subst k
  exact hok

theorem nonreciprocal_corner_rectangle {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Edge (F := F) i j) (nrev : ¬Edge (F := F) j i) : S.CornerRect i := by
  have ebox := S.edge_box hi hj e
  have hX := ebox.2.2.1
  have hY := ebox.2.2.2
  obtain ⟨u,v,hm,ho⟩ := e
  have hbj := F.inside j hj u v ho
  have hbi := hm.1
  unfold BoxMem InX InY at hbi
  refine ⟨max (F.x0 i) (F.x0 j),min (F.x1 i) (F.x1 j),
    max (F.y0 i) (F.y0 j),min (F.y1 i) (F.y1 j),by omega,by omega,
    by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · cases he : S.right i <;> simp [OutX,he,XLT] at hX <;> simp [he] <;> omega
  · cases he : S.above i <;> simp [OutY,he,YLT] at hY <;> simp [he] <;> omega
  · intro x y
    constructor
    · intro hmiss
      have hocc := S.edge_missing_iff hi hj ⟨u,v,hm,ho⟩ hmiss
      have hjb := F.inside j hj x y hocc
      have hib := hmiss.1
      unfold BoxMem InX InY at hib
      omega
    · intro h
      have hi' : BoxMem F i x y := by unfold BoxMem InX InY; omega
      have hj' : BoxMem F j x y := by unfold BoxMem InX InY; omega
      refine ⟨hi',?_⟩
      intro ho'
      have hjocc : F.occ j x y := by
        by_cases he : F.occ j x y
        · exact he
        · exact False.elim (nrev ⟨x,y,⟨hj',he⟩,ho'⟩)
      exact F.disjoint i hi j hj (edge_ne ⟨u,v,hm,ho⟩) x y ho' hjocc


theorem involution_even_on {α : Type} [DecidableEq α] (f : α → α)
    (xs : List α) (hnd : xs.Nodup) (hclosed : ∀ a, a ∈ xs → f a ∈ xs)
    (hinv : ∀ a ∈ xs, f (f a) = a) (hfix : ∀ a ∈ xs, f a ≠ a) :
    xs.length % 2 = 0 := by
  let motive := fun k => ∀ ys : List α, ys.length = k → ys.Nodup →
      (∀ a, a ∈ ys → f a ∈ ys) → (∀ a ∈ ys, f (f a) = a) →
      (∀ a ∈ ys, f a ≠ a) → ys.length % 2 = 0
  have hall : ∀ k, motive k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro ys hy hn hc hv hf0
      cases ys with
      | nil => simp
      | cons a ys =>
        have hna := List.nodup_cons.mp hn
        have hfa : f a ∈ ys := by
          have hf := hc a (by simp)
          rcases List.mem_cons.mp hf with he|he
          · exact False.elim (hf0 a (by simp) he)
          · exact he
        have hlen := List.length_erase_of_mem hfa
        have hne : ∀ b, b ∈ ys.erase (f a) → b ≠ f a := by
          intro b hb e
          subst b
          exact hna.2.not_mem_erase hb
        have hnew : ∀ b, b ∈ ys.erase (f a) → f b ∈ ys.erase (f a) := by
          intro b hb
          have hb' := List.mem_of_mem_erase hb
          have hbna : b ≠ a := fun e => hna.1 (e ▸ hb')
          have hfbfa : f b ≠ f a := by
            intro e
            have ee := congrArg f e
            rw [hv b (by simp [hb']),hv a (by simp)] at ee
            exact hbna ee
          have hfba : f b ≠ a := by
            intro e
            have ee := congrArg f e
            rw [hv b (by simp [hb'])] at ee
            exact hne b hb ee
          have hfb := hc b (List.mem_cons.mpr (Or.inr hb'))
          have hfb' : f b ∈ ys := (List.mem_cons.mp hfb).resolve_left hfba
          exact (List.mem_erase_of_ne hfbfa).mpr hfb'
        have hlt : (ys.erase (f a)).length < k := by
          simp at hy
          omega
        have hh := ih _ hlt (ys.erase (f a)) rfl (hna.2.erase _) hnew
          (fun b hb => hv b (List.mem_cons_of_mem _ (List.mem_of_mem_erase hb)))
          (fun b hb => hf0 b (List.mem_cons_of_mem _ (List.mem_of_mem_erase hb)))
        have hp : 0 < ys.length := by
          cases ys with
          | nil => simp at hfa
          | cons => simp
        simp at *
        omega
  exact hall xs.length xs rfl hnd hclosed hinv hfix


theorem odd_pairing_impossible (nd : F.ids.Nodup) (odd : F.ids.length%2=1)
    (missing : ∀ i∈F.ids, ∃ x y, Missing F i x y)
    (nonrect : ∀ i∈F.ids, ¬S.CornerRect i) : False := by
  classical
  have hex : ∀ i∈F.ids, ∃ j∈F.ids, Edge (F := F) i j := by
    intro i hi
    obtain ⟨x,y,hm⟩ := missing i hi
    have hbox := F.boxWithin i hi
    obtain ⟨j,hj,ho⟩ := F.cover x y (by have h:=hm.1.1.2;omega) (by have h:=hm.1.2.2;omega)
    exact ⟨j,hj,x,y,hm,ho⟩
  let q : α → α := fun i => if hi : i∈F.ids then Classical.choose (hex i hi) else i
  have hQ : ∀ i∈F.ids, q i∈F.ids ∧ Edge (F := F) i (q i) := by
    intro i hi
    have hh := Classical.choose_spec (hex i hi)
    simpa [q,hi] using hh
  have hrev : ∀ i∈F.ids, Edge (F := F) (q i) i := by
    intro i hi
    have hq := hQ i hi
    by_cases he : Edge (F := F) (q i) i
    · exact he
    · exact False.elim ((nonrect i hi) (S.nonreciprocal_corner_rectangle hi hq.1 hq.2 he))
  have hinv : ∀ i∈F.ids, q (q i)=i := by
    intro i hi
    have hq := hQ i hi
    have hqq := hQ (q i) hq.1
    exact S.unique_successor hq.1 hqq.1 hi hqq.2 (hrev i hi)
  have hfix : ∀ i∈F.ids, q i≠i := by
    intro i hi
    exact Ne.symm (edge_ne (hQ i hi).2)
  have he := involution_even_on q F.ids nd (fun i hi => (hQ i hi).1) hinv hfix
  omega


include S in
theorem mutual_overlap {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Edge (F := F) i j) (rev : Edge (F := F) j i) (x y : Nat) :
    (BoxMem F i x y ∧ BoxMem F j x y) ↔
      (Missing F i x y ∨ Missing F j x y) := by
  constructor
  · rintro ⟨hbi,hbj⟩
    by_cases hoi : F.occ i x y
    · exact Or.inr ⟨hbj,F.disjoint i hi j hj (edge_ne e) x y hoi⟩
    · exact Or.inl ⟨hbi,hoi⟩
  · intro hh
    rcases hh with hm|hm
    · have ho := S.edge_missing_iff hi hj e hm
      have hb := F.inside j hj x y ho
      exact ⟨hm.1,⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩⟩
    · have ho := S.edge_missing_iff hj hi rev hm
      have hb := F.inside i hi x y ho
      exact ⟨⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩,hm.1⟩

include S in
theorem mutual_no_common_missing {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Edge (F := F) i j) (x y : Nat) : ¬(Missing F i x y ∧ Missing F j x y) := by
  intro h
  rcases S.no_double_missing hi hj e h.1.1 h.2.1 with ho | ho
  · exact h.1.2 ho
  · exact h.2.2 ho

include S in
theorem odd_has_nonreciprocal (nd : F.ids.Nodup) (odd : F.ids.length%2=1)
    (missing : ∀ i∈F.ids, ∃ x y, Missing F i x y) :
    ∃ i∈F.ids, ∃ j∈F.ids, Edge (F := F) i j ∧ ¬Edge (F := F) j i := by
  classical
  by_cases hex' : ∃ i∈F.ids, ∃ j∈F.ids, Edge (F := F) i j ∧ ¬Edge (F := F) j i
  · exact hex'
  · apply False.elim
    have hex : ∀ i∈F.ids, ∃ j∈F.ids, Edge (F := F) i j := by
      intro i hi
      obtain ⟨x,y,hm⟩ := missing i hi
      have hbox := F.boxWithin i hi
      obtain ⟨j,hj,ho⟩ := F.cover x y (by have h:=hm.1.1.2;omega) (by have h:=hm.1.2.2;omega)
      exact ⟨j,hj,x,y,hm,ho⟩
    let q : α → α := fun i => if hi : i∈F.ids then Classical.choose (hex i hi) else i
    have hQ : ∀ i∈F.ids, q i∈F.ids ∧ Edge (F := F) i (q i) := by
      intro i hi
      have hh := Classical.choose_spec (hex i hi)
      simpa [q,hi] using hh
    have hrev : ∀ i∈F.ids, Edge (F := F) (q i) i := by
      intro i hi
      have hq := hQ i hi
      by_cases he : Edge (F := F) (q i) i
      · exact he
      · exact False.elim (hex' ⟨i,hi,q i,hq.1,hq.2,he⟩)
    have hinv : ∀ i∈F.ids, q (q i)=i := by
      intro i hi
      have hq := hQ i hi
      have hqq := hQ (q i) hq.1
      exact S.unique_successor hq.1 hqq.1 hi hqq.2 (hrev i hi)
    have hfix : ∀ i∈F.ids, q i≠i := by
      intro i hi
      exact Ne.symm (edge_ne (hQ i hi).2)
    have he := involution_even_on q F.ids nd (fun i hi => (hQ i hi).1) hinv hfix
    omega

end Strips
end CornerPair


-- Module: CornerBridge

namespace DenseStrips

def toCornerPacking {α : Type} (F : Packing α) : CornerPair.Packing α :=
  { ids := F.ids
    bw := F.bw
    bh := F.bh
    f := F.f
    x0 := F.x0
    x1 := F.x1
    y0 := F.y0
    y1 := F.y1
    occ := F.occ
    positive := F.positive
    boxWithin := F.boxWithin
    wide := F.wide
    inside := F.inside
    cover := F.cover
    disjoint := F.disjoint
    rowBudget := F.rowBudget
    colBudget := F.colBudget }

def boardSideX (p : Pose) (bx byy : Bool) : Bool :=
  let s := if p.swap then byy else bx
  if p.flipX then !s else s

def boardSideY (p : Pose) (bx byy : Bool) : Bool :=
  let s := if p.swap then bx else byy
  if p.flipY then !s else s

theorem reflect_comp (s f : Bool) (n t : Nat) (ht : t < n) :
    reflect s n (reflect f n t) = reflect (if f then !s else s) n t := by
  cases s <;> cases f <;> simp [reflect] <;> omega

theorem placed_stripX (S : Shape) (p : Pose) (bx byy : Bool) (k : Nat)
    (sx : StripX S bx k) (sy : StripY S byy k)
    (x y : Nat) (hx : inPX S p x) (hy : inPY S p y)
    (h : reflect (boardSideX p bx byy) (width S p) (x-p.x0) < k) :
    placedOcc S p x y := by
  have xb := localX_bound S p x hx
  have yb := localY_bound S p y hy
  have hr : x-p.x0 < width S p := by unfold inPX at hx; omega
  have hd : reflect (if p.swap then byy else bx) (width S p) (localX S p x) < k := by
    unfold localX
    rw [reflect_comp _ _ _ _ hr]
    exact h
  refine ⟨hx,hy,?_⟩
  cases hs : p.swap
  · have hx' : localX S p x < S.w := by simpa [width,hs] using xb
    have hy' : localY S p y < S.h := by simpa [height,hs] using yb
    have hd' : reflect bx S.w (localX S p x) < k := by simpa [width,hs] using hd
    simpa [hs] using sx _ _ hx' hy' hd'
  · have hx' : localX S p x < S.h := by simpa [width,hs] using xb
    have hy' : localY S p y < S.w := by simpa [height,hs] using yb
    have hd' : reflect byy S.h (localX S p x) < k := by simpa [width,hs] using hd
    simpa [hs] using sy _ _ hy' hx' hd'

theorem placed_stripY (S : Shape) (p : Pose) (bx byy : Bool) (k : Nat)
    (sx : StripX S bx k) (sy : StripY S byy k)
    (x y : Nat) (hx : inPX S p x) (hy : inPY S p y)
    (h : reflect (boardSideY p bx byy) (height S p) (y-p.y0) < k) :
    placedOcc S p x y := by
  have xb := localX_bound S p x hx
  have yb := localY_bound S p y hy
  have hr : y-p.y0 < height S p := by unfold inPY at hy; omega
  have hd : reflect (if p.swap then bx else byy) (height S p) (localY S p y) < k := by
    unfold localY
    rw [reflect_comp _ _ _ _ hr]
    exact h
  refine ⟨hx,hy,?_⟩
  cases hs : p.swap
  · have hx' : localX S p x < S.w := by simpa [width,hs] using xb
    have hy' : localY S p y < S.h := by simpa [height,hs] using yb
    have hd' : reflect byy S.h (localY S p y) < k := by simpa [height,hs] using hd
    simpa [hs] using sy _ _ hx' hy' hd'
  · have hx' : localX S p x < S.h := by simpa [width,hs] using xb
    have hy' : localY S p y < S.w := by simpa [height,hs] using yb
    have hd' : reflect bx S.w (localY S p y) < k := by simpa [height,hs] using hd
    simpa [hs] using sx _ _ hy' hx' hd'

-- D4 angle flags map prototype full side strips to the exact geometric
-- CornerPair.Strips fields: the defect corner is opposite the full sides.
def cornerStripsFromTemplate {α : Type} (S : Shape) (ids : List α) (p : α → Pose)
    (W H : Nat) (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0+width S (p i) ≤ W ∧ (p i).y0+height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i∈ids, placedOcc S (p i) x y)
    (disjoint : ∀ i∈ids, ∀ j∈ids, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (bx byy : Bool) (sx : StripX S bx (min S.w S.h-S.f)) (sy : StripY S byy (min S.w S.h-S.f)) :
    CornerPair.Strips (toCornerPacking (d4Packing S ids p W H positive boxWithin cover disjoint)) where
  right := fun i => !(boardSideX (p i) bx byy)
  above := fun i => !(boardSideY (p i) bx byy)
  fullX := by
    intro i hi x y hbox h
    have hx : inPX S (p i) x := hbox.1
    have hy : inPY S (p i) y := hbox.2
    change (if !(boardSideX (p i) bx byy) then x < (p i).x0+S.f+1
      else (p i).x0+width S (p i) ≤ x+S.f+1) at h
    have hk : S.f+1 ≤ min S.w S.h-S.f := by have := S.wide; omega
    have hdist : reflect (boardSideX (p i) bx byy) (width S (p i)) (x-(p i).x0) < min S.w S.h-S.f := by
      unfold inPX at hx
      cases hs : boardSideX (p i) bx byy <;> simp [hs,reflect] at h ⊢ <;> omega
    exact placed_stripX S (p i) bx byy _ sx sy x y hx hy hdist
  fullY := by
    intro i hi x y hbox h
    have hx : inPX S (p i) x := hbox.1
    have hy : inPY S (p i) y := hbox.2
    change (if !(boardSideY (p i) bx byy) then y < (p i).y0+S.f+1
      else (p i).y0+height S (p i) ≤ y+S.f+1) at h
    have hk : S.f+1 ≤ min S.w S.h-S.f := by have := S.wide; omega
    have hdist : reflect (boardSideY (p i) bx byy) (height S (p i)) (y-(p i).y0) < min S.w S.h-S.f := by
      unfold inPY at hy
      cases hs : boardSideY (p i) bx byy <;> simp [hs,reflect] at h ⊢ <;> omega
    exact placed_stripY S (p i) bx byy _ sx sy x y hx hy hdist

theorem prime_corner_structure {α : Type} (S : Shape) (ids : List α) (p : α → Pose)
    (W H : Nat) (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0+width S (p i) ≤ W ∧ (p i).y0+height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i∈ids, placedOcc S (p i) x y)
    (disjoint : ∀ i∈ids, ∀ j∈ids, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (primeDiv : ∀ d, d∣W → d=1 ∨ d=W)
    (small : 1 < S.w ∧ S.w < W ∧ 1 < S.h ∧ S.h < W) :
    Nonempty (CornerPair.Strips (toCornerPacking (d4Packing S ids p W H positive boxWithin cover disjoint))) := by
  obtain ⟨bx,byy,sx,sy⟩ := prime_two_strips S ids p W H positive boxWithin cover disjoint primeDiv small
  exact ⟨cornerStripsFromTemplate S ids p W H positive boxWithin cover disjoint bx byy sx sy⟩


-- Pull a physical corner rectangle back through a D4 image.
def invLo (f : Bool) (n base l h : Nat) : Nat :=
  if f then n-(h-base) else l-base
def invHi (f : Bool) (n base l h : Nat) : Nat :=
  if f then n-(l-base) else h-base

theorem inverse_interval (flip : Bool) (n base l h u : Nat)
    (hl : base ≤ l) (hlt : l < h) (hh : h ≤ base+n) (hu : u < n) :
    (l ≤ base+reflect flip n u ∧ base+reflect flip n u < h) ↔
    (invLo flip n base l h ≤ u ∧ u < invHi flip n base l h) := by
  cases flip <;> simp [reflect,invLo,invHi] <;> omega

theorem inverse_interval_bounds (flip : Bool) (n base l h : Nat)
    (hl : base ≤ l) (hlt : l < h) (hh : h ≤ base+n) :
    invLo flip n base l h < invHi flip n base l h ∧ invHi flip n base l h ≤ n := by
  cases flip <;> simp [invLo,invHi] <;> omega

theorem inverse_corner (flip : Bool) (n base l h : Nat)
    (hl : base ≤ l) (hlt : l < h) (hh : h ≤ base+n) (corner : l=base ∨ h=base+n) :
    invLo flip n base l h=0 ∨ invHi flip n base l h=n := by
  cases flip <;> simp [invLo,invHi] <;> omega

def TemplateCornerRect (S : Shape) : Prop :=
  ∃ lx hx ly hy : Nat,
    lx < hx ∧ ly < hy ∧ hx ≤ S.w ∧ hy ≤ S.h ∧
    (lx=0 ∨ hx=S.w) ∧ (ly=0 ∨ hy=S.h) ∧
    ∀ u v, u < S.w → v < S.h → (¬S.occ u v ↔ lx ≤ u ∧ u < hx ∧ ly ≤ v ∧ v < hy)

theorem placed_corner_to_template (S : Shape) (p : Pose) (lx hx ly hy : Nat)
    (hlx : p.x0 ≤ lx) (hltx : lx < hx) (hhx : hx ≤ p.x0+width S p)
    (hly : p.y0 ≤ ly) (hlty : ly < hy) (hhy : hy ≤ p.y0+height S p)
    (cornerX : lx=p.x0 ∨ hx=p.x0+width S p)
    (cornerY : ly=p.y0 ∨ hy=p.y0+height S p)
    (hm : ∀ x y, inPX S p x ∧ inPY S p y ∧ ¬placedOcc S p x y ↔
      lx ≤ x ∧ x < hx ∧ ly ≤ y ∧ y < hy) :
    TemplateCornerRect S := by
  let ax := invLo p.flipX (width S p) p.x0 lx hx
  let bx := invHi p.flipX (width S p) p.x0 lx hx
  let ay := invLo p.flipY (height S p) p.y0 ly hy
  let byy := invHi p.flipY (height S p) p.y0 ly hy
  have boundsX := inverse_interval_bounds p.flipX (width S p) p.x0 lx hx hlx hltx hhx
  have boundsY := inverse_interval_bounds p.flipY (height S p) p.y0 ly hy hly hlty hhy
  have cx := inverse_corner p.flipX (width S p) p.x0 lx hx hlx hltx hhx cornerX
  have cy := inverse_corner p.flipY (height S p) p.y0 ly hy hly hlty hhy cornerY
  cases hs : p.swap
  · have bxw : bx ≤ S.w := by simpa [bx,width,hs] using boundsX.2
    have byh : byy ≤ S.h := by simpa [byy,height,hs] using boundsY.2
    have cx' : ax=0 ∨ bx=S.w := by simpa [ax,bx,width,hs] using cx
    have cy' : ay=0 ∨ byy=S.h := by simpa [ay,byy,height,hs] using cy
    refine ⟨ax,bx,ay,byy,boundsX.1,boundsY.1,bxw,byh,cx',cy',?_⟩
    intro u v hu hv
    have hu' : u < width S p := by simpa [width,hs] using hu
    have hv' : v < height S p := by simpa [height,hs] using hv
    let x := p.x0+reflect p.flipX (width S p) u
    let y := p.y0+reflect p.flipY (height S p) v
    have xpre := preimage_X S p u hu'
    have ypre := preimage_Y S p v hv'
    have xu : localX S p x=u := xpre.2
    have yv : localY S p y=v := ypre.2
    have xok : inPX S p x := xpre.1
    have yok : inPY S p y := ypre.1
    have hiff := hm x y
    have hleft : (inPX S p x ∧ inPY S p y ∧ ¬placedOcc S p x y) ↔ ¬S.occ u v := by
      simp [placedOcc,xok,yok,hs,xu,yv]
    have hxi : (lx ≤ x ∧ x < hx) ↔ (ax ≤ u ∧ u < bx) := inverse_interval _ _ _ _ _ _ hlx hltx hhx hu'
    have hyi : (ly ≤ y ∧ y < hy) ↔ (ay ≤ v ∧ v < byy) := inverse_interval _ _ _ _ _ _ hly hlty hhy hv'
    constructor
    · intro hn
      have hh := hiff.mp (hleft.mpr hn)
      exact ⟨(hxi.mp ⟨hh.1,hh.2.1⟩).1,(hxi.mp ⟨hh.1,hh.2.1⟩).2,(hyi.mp hh.2.2).1,(hyi.mp hh.2.2).2⟩
    · intro hh
      have xx := hxi.mpr ⟨hh.1,hh.2.1⟩
      have yy := hyi.mpr hh.2.2
      exact hleft.mp (hiff.mpr ⟨xx.1,xx.2,yy.1,yy.2⟩)
  · have bxh : bx ≤ S.h := by simpa [bx,width,hs] using boundsX.2
    have byw : byy ≤ S.w := by simpa [byy,height,hs] using boundsY.2
    have cx' : ax=0 ∨ bx=S.h := by simpa [ax,bx,width,hs] using cx
    have cy' : ay=0 ∨ byy=S.w := by simpa [ay,byy,height,hs] using cy
    refine ⟨ay,byy,ax,bx,boundsY.1,boundsX.1,byw,bxh,cy',cx',?_⟩
    intro u v hu hv
    have hv' : v < width S p := by simpa [width,hs] using hv
    have hu' : u < height S p := by simpa [height,hs] using hu
    let x := p.x0+reflect p.flipX (width S p) v
    let y := p.y0+reflect p.flipY (height S p) u
    have xpre := preimage_X S p v hv'
    have ypre := preimage_Y S p u hu'
    have xv : localX S p x=v := xpre.2
    have yu : localY S p y=u := ypre.2
    have xok : inPX S p x := xpre.1
    have yok : inPY S p y := ypre.1
    have hiff := hm x y
    have hleft : (inPX S p x ∧ inPY S p y ∧ ¬placedOcc S p x y) ↔ ¬S.occ u v := by
      simp [placedOcc,xok,yok,hs,xv,yu]
    have hxi : (lx ≤ x ∧ x < hx) ↔ (ax ≤ v ∧ v < bx) := inverse_interval _ _ _ _ _ _ hlx hltx hhx hv'
    have hyi : (ly ≤ y ∧ y < hy) ↔ (ay ≤ u ∧ u < byy) := inverse_interval _ _ _ _ _ _ hly hlty hhy hu'
    constructor
    · intro hn
      have hh := hiff.mp (hleft.mpr hn)
      exact ⟨(hyi.mp hh.2.2).1,(hyi.mp hh.2.2).2,(hxi.mp ⟨hh.1,hh.2.1⟩).1,(hxi.mp ⟨hh.1,hh.2.1⟩).2⟩
    · intro hh
      have xx := hxi.mpr hh.2.2
      have yy := hyi.mpr ⟨hh.1,hh.2.1⟩
      exact hleft.mp (hiff.mpr ⟨xx.1,xx.2,yy.1,yy.2⟩)


-- Prime board and odd tile count force a true rectangular corner notch in
-- the normalized prototype. No rectangular-notch exclusion assumed here.
theorem prime_template_corner_rect {α : Type} (S : Shape) (ids : List α) (p : α → Pose)
    (W H : Nat) (positive : 0 < W ∧ 0 < H)
    (boxWithin : ∀ i ∈ ids, (p i).x0+width S (p i) ≤ W ∧ (p i).y0+height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i∈ids, placedOcc S (p i) x y)
    (disjoint : ∀ i∈ids, ∀ j∈ids, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y)
    (primeDiv : ∀ d, d∣W → d=1 ∨ d=W)
    (small : 1 < S.w ∧ S.w < W ∧ 1 < S.h ∧ S.h < W)
    (nd : ids.Nodup) (odd : ids.length%2=1) :
    TemplateCornerRect S := by
  classical
  let F := toCornerPacking (d4Packing S ids p W H positive boxWithin cover disjoint)
  obtain ⟨C⟩ : Nonempty (CornerPair.Strips F) :=
    prime_corner_structure S ids p W H positive boxWithin cover disjoint primeDiv small
  have hmis : ∀ i∈F.ids, ∃ x y, CornerPair.Missing F i x y := by
    intro i hi
    obtain ⟨x,y,hx,hy,hn⟩ := placed_missing S (p i)
    exact ⟨x,y,⟨hx,hy⟩,hn⟩
  have hr : ∃ i∈F.ids, C.CornerRect i := by
    apply Classical.byContradiction
    intro hn
    exact C.odd_pairing_impossible nd odd hmis (fun i hi h => hn ⟨i,hi,h⟩)
  obtain ⟨i,hi,hr⟩ := hr
  obtain ⟨lx,hx,ly,hy,hltx,hlty,hlx,hhx,hly,hhy,cx,cy,hm⟩ := hr
  have cornerX : lx=F.x0 i ∨ hx=F.x1 i := by
    cases h : C.right i <;> simp [h] at cx
    · exact Or.inl cx
    · exact Or.inr cx
  have cornerY : ly=F.y0 i ∨ hy=F.y1 i := by
    cases h : C.above i <;> simp [h] at cy
    · exact Or.inl cy
    · exact Or.inr cy
  apply placed_corner_to_template S (p i) lx hx ly hy hlx hltx hhx hly hlty hhy cornerX cornerY
  intro x y
  have h := hm x y
  change ((inPX S (p i) x ∧ inPY S (p i) y) ∧ ¬placedOcc S (p i) x y) ↔
    lx ≤ x ∧ x < hx ∧ ly ≤ y ∧ y < hy at h
  simpa only [and_assoc] using h


-- The actual notch side lengths are bounded by the supplied line budget;
-- no assumption that the bound f is attained is required.
theorem template_notch_sides_le {S : Shape} {lx hx ly hy : Nat}
    (hltx : lx < hx) (hlty : ly < hy) (hhx : hx ≤ S.w) (hhy : hy ≤ S.h)
    (notch : ∀ u v, u < S.w → v < S.h →
      (¬S.occ u v ↔ lx ≤ u ∧ u < hx ∧ ly ≤ v ∧ v < hy)) :
    hx-lx ≤ S.f ∧ hy-ly ≤ S.f := by
  have hrow := S.rowBudget ly (by omega) (seg lx hx) (seg_nd _ _) (by
    intro u hu
    have h := (seg_mem _ _ _).mp hu
    have hu' : u < S.w := by omega
    exact ⟨hu',(notch u ly hu' (by omega)).mpr ⟨h.1,h.2,by omega,hlty⟩⟩)
  have hcol := S.colBudget lx (by omega) (seg ly hy) (seg_nd _ _) (by
    intro v hv
    have h := (seg_mem _ _ _).mp hv
    have hv' : v < S.h := by omega
    exact ⟨hv',(notch lx v (by omega) hv').mpr ⟨by omega,hltx,h.1,h.2⟩⟩)
  rw [seg_length] at hrow hcol
  exact ⟨hrow,hcol⟩
end DenseStrips

-- Module: NotchBridge
namespace RectSplit
structure Rect where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat

def Good (r : Rect) : Prop := r.x0 < r.x1 ∧ r.y0 < r.y1
def mem (r : Rect) (x y : Nat) : Prop := r.x0 ≤ x ∧ x < r.x1 ∧ r.y0 ≤ y ∧ y < r.y1
def w (r : Rect) : Nat := r.x1-r.x0
def h (r : Rect) : Nat := r.y1-r.y0
def sub (a b : Rect) : Prop := ∀ x y, mem a x y → mem b x y

theorem sub_bounds {a b : Rect} (ha : Good a) (hs : sub a b) :
    b.x0 ≤ a.x0 ∧ a.x1 ≤ b.x1 ∧ b.y0 ≤ a.y0 ∧ a.y1 ≤ b.y1 := by
  have hp := hs a.x0 a.y0 (by unfold Good at ha; unfold mem; omega)
  have hq := hs (a.x1-1) (a.y1-1) (by unfold Good at ha; unfold mem; omega)
  unfold mem at hp hq
  unfold Good at ha
  omega

theorem equal_dims {a b : Rect} (ha : Good a) (hb : Good b)
    (he : ∀ x y, mem a x y ↔ mem b x y) : w a=w b ∧ h a=h b := by
  have h1 := sub_bounds ha (fun x y => (he x y).mp)
  have h2 := sub_bounds hb (fun x y => (he x y).mpr)
  unfold w h
  omega

theorem x_partition {R A B : Rect} (hr : Good R) (ha : Good A) (hb : Good B)
    (hA : sub A R) (hB : sub B R)
    (cover : ∀ x y, mem R x y → mem A x y ∨ mem B x y)
    (ord : A.x1 ≤ B.x0) :
    w R=w A+w B ∧ h R=h A ∧ h R=h B := by
  have sa := sub_bounds ha hA
  have sb := sub_bounds hb hB
  unfold Good at hr ha hb
  have hAx : A.x0=R.x0 := by
    obtain h | h := cover R.x0 R.y0 (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hBx : B.x1=R.x1 := by
    obtain h | h := cover (R.x1-1) R.y0 (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hjoin : A.x1=B.x0 := by
    by_cases e : A.x1=B.x0
    · exact e
    · obtain h | h := cover A.x1 R.y0 (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hAy0 : A.y0=R.y0 := by
    obtain h | h := cover A.x0 R.y0 (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hAy1 : A.y1=R.y1 := by
    obtain h | h := cover A.x0 (R.y1-1) (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hBy0 : B.y0=R.y0 := by
    obtain h | h := cover B.x0 R.y0 (by unfold mem; omega) <;> unfold mem at h <;> omega
  have hBy1 : B.y1=R.y1 := by
    obtain h | h := cover B.x0 (R.y1-1) (by unfold mem; omega) <;> unfold mem at h <;> omega
  unfold w h
  omega

def swap (r : Rect) : Rect := ⟨r.y0,r.y1,r.x0,r.x1⟩
theorem swap_good (r : Rect) (h : Good r) : Good (swap r) := ⟨h.2,h.1⟩
theorem swap_mem (r : Rect) (x y : Nat) : mem (swap r) x y ↔ mem r y x := by
  simp [swap,mem]
  omega

theorem two_rect_split {R A B : Rect} (hr : Good R) (ha : Good A) (hb : Good B)
    (hA : sub A R) (hB : sub B R)
    (cover : ∀ x y, mem R x y → mem A x y ∨ mem B x y)
    (disj : ∀ x y, mem A x y → ¬mem B x y) :
    (w R=w A+w B ∧ h R=h A ∧ h R=h B) ∨
    (h R=h A+h B ∧ w R=w A ∧ w R=w B) := by
  by_cases hx : A.x1 ≤ B.x0
  · exact Or.inl (x_partition hr ha hb hA hB cover hx)
  · by_cases hx' : B.x1 ≤ A.x0
    · have hh := x_partition hr hb ha hB hA (fun x y e => (cover x y e).symm) hx'
      exact Or.inl (by omega)
    · have hy : A.y1 ≤ B.y0 ∨ B.y1 ≤ A.y0 := by
        by_cases e : A.y1 ≤ B.y0
        · exact Or.inl e
        · by_cases e' : B.y1 ≤ A.y0
          · exact Or.inr e'
          · unfold Good at ha hb
            exact False.elim (disj (max A.x0 B.x0) (max A.y0 B.y0)
              (by unfold mem;omega) (by unfold mem;omega))
      have sa : sub (swap A) (swap R) := fun x y e => (swap_mem R x y).mpr (hA y x ((swap_mem A x y).mp e))
      have sb : sub (swap B) (swap R) := fun x y e => (swap_mem R x y).mpr (hB y x ((swap_mem B x y).mp e))
      have sc : ∀ x y, mem (swap R) x y → mem (swap A) x y ∨ mem (swap B) x y := by
        intro x y e
        rcases cover y x ((swap_mem R x y).mp e) with he|he
        · exact Or.inl ((swap_mem A x y).mpr he)
        · exact Or.inr ((swap_mem B x y).mpr he)
      rcases hy with he|he
      · have hh := x_partition (swap_good R hr) (swap_good A ha) (swap_good B hb) sa sb sc he
        exact Or.inr hh
      · have hh := x_partition (swap_good R hr) (swap_good B hb) (swap_good A ha) sb sa (fun x y e => (sc x y e).symm) he
        exact Or.inr (by change h R=h B+h A ∧ w R=w B ∧ w R=w A at hh; omega)
end RectSplit

namespace NotchBridge
open CornerPair
open RectSplit

def box {α : Type} (F : Packing α) (i : α) : Rect :=
  ⟨F.x0 i,F.x1 i,F.y0 i,F.y1 i⟩
def inter {α : Type} (F : Packing α) (i j : α) : Rect :=
  ⟨max (F.x0 i) (F.x0 j),min (F.x1 i) (F.x1 j),
    max (F.y0 i) (F.y0 j),min (F.y1 i) (F.y1 j)⟩
theorem inter_mem {α : Type} (F : Packing α) (i j : α) (x y : Nat) :
    mem (inter F i j) x y ↔ BoxMem F i x y ∧ BoxMem F j x y := by
  simp [inter,mem,BoxMem,InX,InY]
  omega
theorem inter_good {α : Type} {F : Packing α} {i j : α} {x y : Nat}
    (hi : BoxMem F i x y) (hj : BoxMem F j x y) : Good (inter F i j) := by
  unfold BoxMem InX InY at hi hj
  unfold Good inter
  simp
  omega

structure Notches {α : Type} (F : Packing α) where
  holes : α → Rect
  good : ∀ i∈F.ids, Good (holes i)
  exactMem : ∀ i∈F.ids, ∀ x y, mem (holes i) x y ↔ Missing F i x y

namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F) (S : Strips F)

theorem edge_inter_good {i j : α} (hj : j∈F.ids) (e : Strips.Edge (F := F) i j) :
    Good (inter F i j) := by
  obtain ⟨x,y,hm,ho⟩ := e
  have hh := F.inside j hj x y ho
  exact inter_good hm.1 ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩

include S in
theorem edge_sub {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Strips.Edge (F := F) i j) :
    sub (N.holes i) (inter F i j) := by
  intro x y h
  have hm := (N.exactMem i hi x y).mp h
  have ho := S.edge_missing_iff hi hj e hm
  have hbox := F.inside j hj x y ho
  exact (inter_mem F i j x y).mpr ⟨hm.1,⟨⟨hbox.1,hbox.2.1⟩,hbox.2.2⟩⟩

include S in
theorem nonrecip_dims {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Strips.Edge (F := F) i j) (nr : ¬Strips.Edge (F := F) j i) :
    w (inter F i j)=w (N.holes i) ∧ h (inter F i j)=h (N.holes i) := by
  have hr := edge_inter_good hj e
  have hh := N.good i hi
  apply equal_dims hr hh
  intro x y
  constructor
  · intro hp
    have hp' := (inter_mem F i j x y).mp hp
    have hmiss : ¬F.occ i x y := by
      intro hoi
      have hoj : F.occ j x y := by
        by_cases he : F.occ j x y
        · exact he
        · exact False.elim (nr ⟨x,y,⟨hp'.2,he⟩,hoi⟩)
      exact F.disjoint i hi j hj (Strips.edge_ne e) x y hoi hoj
    exact (N.exactMem i hi x y).mpr ⟨hp'.1,hmiss⟩
  · exact N.edge_sub S hi hj e x y

include S in
theorem mutual_dims {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (e : Strips.Edge (F := F) i j) (rev : Strips.Edge (F := F) j i) :
    (w (inter F i j)=w (N.holes i)+w (N.holes j) ∧
      h (inter F i j)=h (N.holes i) ∧ h (inter F i j)=h (N.holes j)) ∨
    (h (inter F i j)=h (N.holes i)+h (N.holes j) ∧
      w (inter F i j)=w (N.holes i) ∧ w (inter F i j)=w (N.holes j)) := by
  have hr := edge_inter_good hj e
  have hi' := N.good i hi
  have hj' := N.good j hj
  have hsub1 := N.edge_sub S hi hj e
  have hsub2 : sub (N.holes j) (inter F i j) := by
    intro x y hh
    have hp := N.edge_sub S hj hi rev x y hh
    exact (inter_mem F i j x y).mpr ((inter_mem F j i x y).mp hp).symm
  have hc : ∀ x y, mem (inter F i j) x y → mem (N.holes i) x y ∨ mem (N.holes j) x y := by
    intro x y hm
    have he := (S.mutual_overlap hi hj e rev x y).mp ((inter_mem F i j x y).mp hm)
    exact he.elim (fun h => Or.inl ((N.exactMem i hi x y).mpr h)) (fun h => Or.inr ((N.exactMem j hj x y).mpr h))
  have hd : ∀ x y, mem (N.holes i) x y → ¬mem (N.holes j) x y := by
    intro x y h1 h2
    exact S.mutual_no_common_missing hi hj e x y ⟨(N.exactMem i hi x y).mp h1,(N.exactMem j hj x y).mp h2⟩
  exact two_rect_split hr hi' hj' hsub1 hsub2 hc hd

end Notches
end NotchBridge


-- Module: NotchSeamCases
namespace NotchSeamCases

def Direct (a b l h : Nat) : Prop := l=a ∧ h=b
def Mutual (a b c d l h : Nat) : Prop :=
  (l=a+c ∧ h=b ∧ h=d) ∨ (h=b+d ∧ l=a ∧ l=c)
def OneDirect (a b c d qa qb l r h g : Nat) : Prop :=
  (Direct a b l h ∧ (Direct c d r g ∨ Mutual c d qa qb r g)) ∨
  (Mutual a b qa qb l h ∧ Direct c d r g)

theorem tall_cases (a b f W H w qa qb l r h : Nat)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ f) (hb' : b ≤ f)
    (large : 2*f < H) (hw : H < W) (hwq : H ≤ w)
    (sum : w=l+r)
    (ori : (w=W ∧ qa=a ∧ qb=b) ∨ (w=H ∧ qa=b ∧ qb=a))
    (cases : OneDirect a b b a qa qb l r h (h+(W-H))) :
    (l=a∧r=b) ∨ (l=2*a∧h=b∧r=b∧h+(W-H)=a∧w=W) ∨
      (l=a∧h=b∧r=2*b∧h+(W-H)=a∧w=H) := by
  unfold OneDirect Direct Mutual at cases
  omega

theorem short_linear (a b qa qb w l r h : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (ori : (qa=a ∧ qb=b) ∨ (qa=b ∧ qb=a))
    (sum : w=l+r)
    (cases : OneDirect a b a b qa qb l r h h) :
    h=b ∧ (w=2*a ∨ w=3*a) := by
  unfold OneDirect Direct Mutual at cases
  omega

theorem short_area (a b qa qb w l r h : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (ori : (qa=a ∧ qb=b) ∨ (qa=b ∧ qb=a))
    (sum : w=l+r)
    (cases : OneDirect a b a b qa qb l r h h) :
    w*h=2*(a*b) ∨ w*h=3*(a*b) := by
  obtain ⟨hh,hw⟩ := short_linear a b qa qb w l r h ha hb ori sum cases
  rcases hw with hw|hw
  · exact Or.inl (by rw [hw,hh,Nat.mul_assoc])
  · exact Or.inr (by rw [hw,hh,Nat.mul_assoc])
end NotchSeamCases


-- Module: NotchArithmetic

namespace NotchArithmetic

theorem tall_area_identity (a b : Nat) :
    (2*a+b)*(a+2*b) = 2*((a+b)*(a+b))+a*b := by
  have h1 : (2*a)*a = 2*(a*a) := by rw [Nat.mul_assoc]
  have h2 : (2*a)*(2*b) = 4*(a*b) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h3 : b*(2*b) = 2*(b*b) := by rw [Nat.mul_left_comm]
  have h4 : b*a = a*b := Nat.mul_comm b a
  simp only [Nat.add_mul,Nat.mul_add,h1,h2,h3,h4]
  omega

theorem tall_notch_even (a b W H n : Nat)
    (hW : W=2*a+b) (hH : H=a+2*b) (area : n=W*H-a*b) : n%2=0 := by
  subst W
  subst H
  rw [tall_area_identity] at area
  have hn : n=2*((a+b)*(a+b)) := by omega
  omega

-- In the tall adjacent-tile case, the geometric overlap calculation forces
-- exactly one of the following width/height alternatives.
theorem no_tall_notch (a b W H n f w l r h : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (fmax : f=max a b) (dense : 2*f < H) (tall : H < W) (wmin : H ≤ w)
    (rowWidth : w=l+r) (area : n=W*H-a*b) (odd : n%2=1)
    (cases :
      (l=a ∧ r=b) ∨
      (l=2*a ∧ h=b ∧ r=b ∧ h+(W-H)=a ∧ w=W) ∨
      (l=a ∧ h=b ∧ r=2*b ∧ h+(W-H)=a ∧ w=H)) : False := by
  rcases cases with c | c | c
  · omega
  · have hW : W=2*a+b := by omega
    have hH : H=a+2*b := by omega
    have he := tall_notch_even a b W H n hW hH area
    omega
  · have hW : W=2*a+b := by omega
    have hH : H=a+2*b := by omega
    have he := tall_notch_even a b W H n hW hH area
    omega

-- In the equal-height adjacent-tile case, the fully shared horizontal
-- strip has area 2ab or 3ab. Cancellation of ab (coprime to the bbox side w)
-- leaves precisely the earlier single-defect terminal.
theorem short_notch_terminal (a b f H w h : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (fmax : f=max a b) (dense : 2*f < H) (wmin : H ≤ w)
    (cancel : ∀ k, w ∣ k*(a*b) → w ∣ k)
    (area : w*h=2*(a*b) ∨ w*h=3*(a*b)) :
    w=3 ∧ H=3 ∧ f=1 ∧ a=1 ∧ b=1 := by
  rcases area with area | area
  · have hw : w ∣ 2*(a*b) := ⟨h,area.symm⟩
    have h2 := cancel 2 hw
    have hh := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have hw : w ∣ 3*(a*b) := ⟨h,area.symm⟩
    have h3 := cancel 3 hw
    have hh := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega


-- The bbox-defect area equation and the prime-divisor property imply that
-- either bbox side, strictly between 0 and n, is coprime to the notch area.
theorem notch_coprime_cancel (W H d n w : Nat)
    (area : n=W*H-d) (hw : w=W ∨ w=H)
    (wpos : 0 < w) (wsmall : w < n)
    (primeDiv : ∀ q, q ∣ n → q=1 ∨ q=n) :
    ∀ k, w ∣ k*d → w ∣ k := by
  let g := Nat.gcd w d
  have hwg : g ∣ w := Nat.gcd_dvd_left _ _
  have hdg : g ∣ d := Nat.gcd_dvd_right _ _
  have hprod : g ∣ W*H := by
    rcases hw with he | he
    · have hW : g ∣ W := he ▸ hwg
      obtain ⟨j,hj⟩ := hW
      exact ⟨j*H,calc
        W*H = (g*j)*H := congrArg (fun t=>t*H) hj
        _ = g*(j*H) := Nat.mul_assoc _ _ _⟩
    · have hH : g ∣ H := he ▸ hwg
      obtain ⟨j,hj⟩ := hH
      exact ⟨W*j,calc
        W*H = W*(g*j) := congrArg (fun t=>W*t) hj
        _ = g*(W*j) := Nat.mul_left_comm _ _ _⟩
  have hn : g ∣ n := area ▸ Nat.dvd_sub hprod hdg
  have hprime := primeDiv g hn
  have gle : g ≤ w := Nat.gcd_le_left _ wpos
  have hg : Nat.gcd w d=1 := by change g=1; omega
  intro k hk
  have hh := (Nat.dvd_mul_gcd_iff_dvd_mul (k:=w) (n:=k) (m:=d)).mpr hk
  rw [hg,Nat.mul_one] at hh
  exact hh

theorem short_notch_terminal_prime (a b f H W w h n : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (fmax : f=max a b) (dense : 2*f < H) (wmin : H ≤ w)
    (hw : w=W ∨ w=H) (wsmall : w < n)
    (narea : n=W*H-a*b)
    (primeDiv : ∀ q, q ∣ n → q=1 ∨ q=n)
    (area : w*h=2*(a*b) ∨ w*h=3*(a*b)) :
    w=3 ∧ H=3 ∧ f=1 ∧ a=1 ∧ b=1 := by
  exact short_notch_terminal a b f H w h apos bpos fmax dense wmin
    (notch_coprime_cancel W H (a*b) n w narea hw (by omega) wsmall primeDiv) area

theorem no_tall_notch_bounds (a b W H n f w l r h : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (amax : a ≤ f) (bmax : b ≤ f) (dense : 2*f < H) (tall : H < W) (wmin : H ≤ w)
    (rowWidth : w=l+r) (area : n=W*H-a*b) (odd : n%2=1)
    (cases :
      (l=a ∧ r=b) ∨
      (l=2*a ∧ h=b ∧ r=b ∧ h+(W-H)=a ∧ w=W) ∨
      (l=a ∧ h=b ∧ r=2*b ∧ h+(W-H)=a ∧ w=H)) : False := by
  rcases cases with c | c | c
  · omega
  · have hW : W=2*a+b := by omega
    have hH : H=a+2*b := by omega
    have he := tall_notch_even a b W H n hW hH area
    omega
  · have hW : W=2*a+b := by omega
    have hH : H=a+2*b := by omega
    have he := tall_notch_even a b W H n hW hH area
    omega

theorem short_notch_terminal_bounds (a b f H w h : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (amax : a ≤ f) (bmax : b ≤ f) (dense : 2*f < H) (wmin : H ≤ w)
    (cancel : ∀ k, w ∣ k*(a*b) → w ∣ k)
    (area : w*h=2*(a*b) ∨ w*h=3*(a*b)) :
    w=3 ∧ H=3 ∧ f=1 ∧ a=1 ∧ b=1 := by
  rcases area with area | area
  · have hw : w ∣ 2*(a*b) := ⟨h,area.symm⟩
    have h2 := cancel 2 hw
    have hh := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have hw : w ∣ 3*(a*b) := ⟨h,area.symm⟩
    have h3 := cancel 3 hw
    have hh := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem short_notch_terminal_prime_bounds (a b f H W w h n : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (amax : a ≤ f) (bmax : b ≤ f) (dense : 2*f < H) (wmin : H ≤ w)
    (hw : w=W ∨ w=H) (wsmall : w < n)
    (narea : n=W*H-a*b)
    (primeDiv : ∀ q, q ∣ n → q=1 ∨ q=n)
    (area : w*h=2*(a*b) ∨ w*h=3*(a*b)) :
    w=3 ∧ H=3 ∧ f=1 ∧ a=1 ∧ b=1 := by
  exact short_notch_terminal_bounds a b f H w h apos bpos amax bmax dense wmin
    (notch_coprime_cancel W H (a*b) n w narea hw (by omega) wsmall primeDiv) area

end NotchArithmetic

-- Module: DefectOneNeeded
namespace DefectOne
structure Box where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  hole : Nat × Nat

def inside (b : Box) (p : Nat × Nat) : Prop :=
  b.x ≤ p.1 ∧ p.1 < b.x + b.w ∧ b.y ≤ p.2 ∧ p.2 < b.y + b.h
def occupied (b : Box) (p : Nat × Nat) : Prop := inside b p ∧ p ≠ b.hole

theorem interval_mem (s w x : Nat) : x ∈ List.range' s w ↔ s ≤ x ∧ x < s+w := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨x-s, by omega, by omega⟩

def IsCorner (b : Box) : Prop :=
  (b.hole.1 = b.x ∨ b.hole.1+1 = b.x+b.w) ∧
  (b.hole.2 = b.y ∨ b.hole.2+1 = b.y+b.h)

end DefectOne

namespace CornerThree
theorem length_le_of_cover {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ a, a ∈ xs → a ∈ ys) : xs.length ≤ ys.length := by
  letI : BEq α := instBEqOfDecidableEq
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ham : a ∈ ys := hsub a (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ b, b ∈ xs → b ∈ ys.erase a := by
      intro b hb
      have hne : b ≠ a := by intro e; subst b; exact hnd'.1 hb
      exact (List.mem_erase_of_ne hne).mpr (hsub b (by simp [hb]))
    have hh := ih (ys := ys.erase a) hnd'.2 hsub'
    rw [List.length_erase_of_mem ham] at hh
    have hpos : 0 < ys.length := by
      cases ys with
      | nil => simp at ham
      | cons => simp
    simp
    omega


end CornerThree

namespace CornerThree
open DefectOne

structure Packing (n a : Nat) where
  r : Fin n → Box
  hw : ∀ i, ((r i).w=a ∧ (r i).h=3) ∨ ((r i).w=3 ∧ (r i).h=a)
  fit : ∀ i, (r i).x+(r i).w ≤ n ∧ (r i).y+(r i).h ≤ n
  marker : ∀ i, inside (r i) (r i).hole
  corner : ∀ i, DefectOne.IsCorner (r i)
  disj : ∀ i j, i≠j → ∀ p, occupied (r i) p → occupied (r j) p → False
  cover : ∀ p : Nat×Nat, p.1 < n → p.2 < n → ∃ i, occupied (r i) p

namespace Packing
variable {n a : Nat} (P : Packing n a)

def top (i : Fin n) : Prop := (P.r i).y=0
def shallow (i : Fin n) : Prop := P.top i ∧ (P.r i).w=a
def inX (i : Fin n) (x : Nat) : Prop := (P.r i).x ≤ x ∧ x < (P.r i).x+(P.r i).w

theorem dims_ge (ha : 3 ≤ a) (i : Fin n) : 3 ≤ (P.r i).w ∧ 3 ≤ (P.r i).h := by
  have h := P.hw i
  omega

theorem common_hole {i j : Fin n} (hij : i≠j) (p : Nat×Nat)
    (hi : inside (P.r i) p) (hj : inside (P.r j) p) :
    p=(P.r i).hole ∨ p=(P.r j).hole := by
  by_cases h : p=(P.r i).hole
  · exact Or.inl h
  · by_cases h' : p=(P.r j).hole
    · exact Or.inr h'
    · exact False.elim (P.disj i j hij p ⟨hi,h⟩ ⟨hj,h'⟩)

theorem no_three_common {i j : Fin n} (hij : i≠j) (p q t : Nat×Nat)
    (hpq : p≠q) (hpt : p≠t) (hqt : q≠t)
    (hpi : inside (P.r i) p) (hpj : inside (P.r j) p)
    (hqi : inside (P.r i) q) (hqj : inside (P.r j) q)
    (hti : inside (P.r i) t) (htj : inside (P.r j) t) : False := by
  rcases P.common_hole hij p hpi hpj with h | h <;>
    rcases P.common_hole hij q hqi hqj with h' | h' <;>
    rcases P.common_hole hij t hti htj with h'' | h'' <;>
    first | exact hpq (h.trans h'.symm) | exact hpt (h.trans h''.symm) | exact hqt (h'.trans h''.symm)

theorem no_top_hole (ha : 3 ≤ a) (i : Fin n) : (P.r i).hole.2 ≠ 0 := by
  intro hzero
  have hm := P.marker i
  have hf := P.fit i
  have hxi : (P.r i).hole.1 < n := by unfold inside at hm; omega
  have hn : 0 < n := by omega
  obtain ⟨j,hj⟩ := P.cover (P.r i).hole hxi (by omega)
  have hij : i≠j := by intro e; subst j; exact hj.2 rfl
  have hdi := P.dims_ge ha i
  have hdj := P.dims_ge ha j
  let x := (P.r i).hole.1
  have hmi := hm
  have hmj := hj.1
  unfold inside at hmi hmj
  have hyi : (P.r i).y=0 := by omega
  have hyj : (P.r j).y=0 := by omega
  have hi' : ∀ y, y < 3 → inside (P.r i) (x,y) := by
    intro y hy; unfold inside; dsimp [x]; omega
  have hj' : ∀ y, y < 3 → inside (P.r j) (x,y) := by
    intro y hy; unfold inside; dsimp [x]; omega
  exact P.no_three_common hij (x,0) (x,1) (x,2) (by simp) (by simp) (by simp)
    (hi' 0 (by decide)) (hj' 0 (by decide)) (hi' 1 (by decide)) (hj' 1 (by decide))
    (hi' 2 (by decide)) (hj' 2 (by decide))

theorem top_cover (x : Nat) (hx : x < n) : ∃ i, P.top i ∧ P.inX i x := by
  obtain ⟨i,hi⟩ := P.cover (x,0) hx (by omega)
  have hh := hi.1
  unfold inside at hh
  exact ⟨i,by unfold top; omega, ⟨hh.1,hh.2.1⟩⟩

theorem top_disjoint (ha : 3 ≤ a) {i j : Fin n} (hij : i≠j) (hi : P.top i)
    (hj : P.top j) (x : Nat) (hxi : P.inX i x) (hxj : P.inX j x) : False := by
  have hdi := P.dims_ge ha i
  have hdj := P.dims_ge ha j
  have hmi := P.no_top_hole ha i
  have hmj := P.no_top_hole ha j
  unfold top at hi hj
  exact P.disj i j hij (x,0)
    ⟨⟨hxi.1,hxi.2,by omega,by omega⟩,fun e => hmi (congrArg Prod.snd e).symm⟩
    ⟨⟨hxj.1,hxj.2,by omega,by omega⟩,fun e => hmj (congrArg Prod.snd e).symm⟩

theorem top_separated (ha : 3 ≤ a) {i j : Fin n} (hij : i≠j) (hi : P.top i)
    (hj : P.top j) :
    (P.r i).x+(P.r i).w ≤ (P.r j).x ∨ (P.r j).x+(P.r j).w ≤ (P.r i).x := by
  have hdi := P.dims_ge ha i
  have hdj := P.dims_ge ha j
  by_cases hx : (P.r i).x ≤ (P.r j).x
  · by_cases he : (P.r i).x+(P.r i).w ≤ (P.r j).x
    · exact Or.inl he
    · exact False.elim (P.top_disjoint ha hij hi hj (P.r j).x (by unfold inX; omega) (by unfold inX; omega))
  · by_cases he : (P.r j).x+(P.r j).w ≤ (P.r i).x
    · exact Or.inr he
    · exact False.elim (P.top_disjoint ha hij hi hj (P.r i).x (by unfold inX; omega) (by unfold inX; omega))

theorem at_most_two_shallow (ha : 3 ≤ a) (hn : n=3*a-1)
    {i j k : Fin n} (hi : P.shallow i) (hj : P.shallow j) (hk : P.shallow k)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : False := by
  have hijx := P.top_separated ha hij hi.1 hj.1
  have hikx := P.top_separated ha hik hi.1 hk.1
  have hjkx := P.top_separated ha hjk hj.1 hk.1
  have hiw := hi.2
  have hjw := hj.2
  have hkw := hk.2
  have hfi := P.fit i
  have hfj := P.fit j
  have hfk := P.fit k
  omega

theorem shallow_marker_row (ha : 4 ≤ a) {i : Fin n} (hi : P.shallow i) :
    (P.r i).hole.2=2 := by
  have hdim := P.hw i
  have hc := (P.corner i).2
  have hnt := P.no_top_hole (by omega) i
  have hy := hi.1
  have hw := hi.2
  unfold top at hy
  omega

theorem owner_row_cell_hole (ha : 4 ≤ a) {j : Fin n} (hjt : ¬P.top j)
    (x : Nat) (hx : occupied (P.r j) (x,2)) :
    ∃ k, P.shallow k ∧ (P.r k).hole=(x,2) := by
  have hfj := P.fit j
  have hxi := hx.1
  unfold inside at hxi
  obtain ⟨k,hkt,hkx⟩ := P.top_cover x (by omega)
  have hkj : k≠j := by intro e; subst k; exact hjt hkt
  have hkd := P.dims_ge (by omega) k
  have hky := hkt
  unfold top at hky
  have hkbox : inside (P.r k) (x,2) :=
    ⟨hkx.1,hkx.2,by omega,by omega⟩
  have hq := P.common_hole hkj (x,2) hkbox hx.1
  have hkhole := hq.resolve_right hx.2
  have hcorner := (P.corner k).2
  have hdim := P.hw k
  have hmarkerY := congrArg Prod.snd hkhole
  simp at hmarkerY
  refine ⟨k,⟨hkt,?_⟩,hkhole.symm⟩
  omega

theorem find_second_cell (b : Box) (hw : 3 ≤ b.w) (p : Nat×Nat) (hp : occupied b p) :
    ∃ x, x≠p.1 ∧ occupied b (x,p.2) := by
  have h1 : ∃ x, b.x ≤ x ∧ x < b.x+b.w ∧ x≠p.1 ∧ x≠b.hole.1 := by
    by_cases h : b.x=p.1
    · by_cases h' : b.x+1=b.hole.1
      · exact ⟨b.x+2,by omega,by omega,by omega,by omega⟩
      · exact ⟨b.x+1,by omega,by omega,by omega,h'⟩
    · by_cases h' : b.x=b.hole.1
      · by_cases h'' : b.x+1=p.1
        · exact ⟨b.x+2,by omega,by omega,by omega,by omega⟩
        · exact ⟨b.x+1,by omega,by omega,h'',by omega⟩
      · exact ⟨b.x,by omega,by omega,h,h'⟩
  obtain ⟨x,hxl,hxu,hxp,hxh⟩ := h1
  exact ⟨x,hxp,⟨⟨hxl,hxu,hp.1.2.2⟩,fun e => hxh (congrArg Prod.fst e)⟩⟩


theorem shallow_pair (ha : 4 ≤ a) (hn : n=3*a-1) {i : Fin n} (hi : P.shallow i) :
    ∃ k j, k≠i ∧ P.shallow k ∧ occupied (P.r j) (P.r i).hole ∧
      occupied (P.r j) (P.r k).hole ∧ (P.r j).w=3 ∧ (P.r j).h=a ∧
      (P.r j).y=2 ∧
      (((P.r i).x+a=(P.r k).x ∧ (P.r i).hole.1=(P.r i).x+a-1 ∧ (P.r k).hole.1=(P.r k).x) ∨
       ((P.r k).x+a=(P.r i).x ∧ (P.r k).hole.1=(P.r k).x+a-1 ∧ (P.r i).hole.1=(P.r i).x)) := by
  have hm := P.marker i
  have hf := P.fit i
  have hnxy : (P.r i).hole.1 < n ∧ (P.r i).hole.2 < n := by unfold inside at hm; omega
  have hrow := P.shallow_marker_row ha hi
  obtain ⟨j,hj⟩ := P.cover (P.r i).hole hnxy.1 hnxy.2
  have hij : i≠j := by intro e; subst j; exact hj.2 rfl
  have hjt : ¬P.top j := by
    intro hjt
    exact P.top_disjoint (by omega) hij hi.1 hjt (P.r i).hole.1 ⟨hm.1,hm.2.1⟩ ⟨hj.1.1,hj.1.2.1⟩
  obtain ⟨x,hx,hxocc⟩ := find_second_cell (P.r j) (P.dims_ge (by omega) j).1 (P.r i).hole hj
  have hxocc' : occupied (P.r j) (x,2) := by rw [← hrow]; exact hxocc
  obtain ⟨k,hk,hkhole⟩ := P.owner_row_cell_hole ha hjt x hxocc'
  have hki : k≠i := by
    intro e; subst k; exact hx (congrArg Prod.fst hkhole).symm
  have hkocc : occupied (P.r j) (P.r k).hole := by rw [hkhole]; exact hxocc'
  have hrowk : (P.r k).hole.2=2 := congrArg Prod.snd hkhole
  have honly : ∀ q, P.shallow q → q=i ∨ q=k := by
    intro q hq
    by_cases e : q=i
    · exact Or.inl e
    · by_cases e' : q=k
      · exact Or.inr e'
      · exact False.elim (P.at_most_two_shallow (by omega) hn hi hk hq (Ne.symm hki) (Ne.symm e) (Ne.symm e'))
  have hall : ∀ z, P.inX j z → (z,2)=(P.r j).hole ∨ (z,2)=(P.r i).hole ∨ (z,2)=(P.r k).hole := by
    intro z hz
    by_cases e : (z,2)=(P.r j).hole
    · exact Or.inl e
    · have hzocc : occupied (P.r j) (z,2) := by
        refine ⟨⟨hz.1,hz.2,?_⟩,e⟩
        rw [← hrow]
        exact hj.1.2.2
      obtain ⟨q,hq,hqhole⟩ := P.owner_row_cell_hole ha hjt z hzocc
      rcases honly q hq with e | e
      · subst q; exact Or.inr (Or.inl hqhole.symm)
      · subst q; exact Or.inr (Or.inr hqhole.symm)
  let xs := (List.range' (P.r j).x (P.r j).w).map fun z => (z,2)
  have hnd : xs.Nodup := by
    change List.Pairwise (· ≠ ·) ((List.range' (P.r j).x (P.r j).w).map (fun z => (z,2)))
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun e e' => e (congrArg Prod.fst e')) (List.nodup_range')
  have hsub : ∀ p, p∈xs → p∈[(P.r j).hole,(P.r i).hole,(P.r k).hole] := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact (by simpa using hall z ((interval_mem _ _ _).mp hz))
  have hlen := length_le_of_cover xs _ hnd hsub
  simp [xs] at hlen
  have hwj : (P.r j).w=3 := by have h := P.dims_ge (by omega) j; omega
  have hdj : (P.r j).h=a := by have h := P.hw j; omega
  have hcond : (P.r j).hole.2=2 := by
    have hthree : ∃ z, P.inX j z ∧ z ≠ (P.r i).hole.1 ∧ z ≠ (P.r k).hole.1 := by
      let l := (P.r j).x
      have hxw : (P.r j).w=3 := hwj
      by_cases e : l=(P.r i).hole.1
      · by_cases e' : l+1=(P.r k).hole.1
        · exact ⟨l+2,by unfold inX; dsimp [l] at *; omega,by omega,by omega⟩
        · exact ⟨l+1,by unfold inX; dsimp [l] at *; omega,by omega,e'⟩
      · by_cases e' : l=(P.r k).hole.1
        · by_cases e'' : l+1=(P.r i).hole.1
          · exact ⟨l+2,by unfold inX; dsimp [l] at *; omega,by omega,by omega⟩
          · exact ⟨l+1,by unfold inX; dsimp [l] at *; omega,e'',by omega⟩
        · exact ⟨l,by unfold inX; dsimp [l] at *; omega,e,e'⟩
    obtain ⟨z,hzx,hzi,hzk⟩ := hthree
    rcases hall z hzx with h | h | h
    · exact (congrArg Prod.snd h).symm
    · exact False.elim (hzi (congrArg Prod.fst h))
    · exact False.elim (hzk (congrArg Prod.fst h))
  have hyj : (P.r j).y=2 := by
    have hh := (P.corner j).2
    omega
  have hsep := P.top_separated (by omega) (Ne.symm hki) hi.1 hk.1
  have hwi := hi.2
  have hwk := hk.2
  have hic := (P.corner i).1
  have hkc := (P.corner k).1
  have hpij := hj.1
  have hpkj := hkocc.1
  unfold inside at hpij hpkj
  have gap : ∀ l r : Fin n, P.shallow l → P.shallow r → (P.r l).x+a ≤ (P.r r).x →
      (P.r r).x ≤ (P.r l).x+a+1 → (P.r l).x+a=(P.r r).x := by
    intro l r hl hr hle hclose
    by_cases e : (P.r l).x+a=(P.r r).x
    · exact e
    · have hfr := P.fit r
      have hlw := hl.2
      have hrw := hr.2
      obtain ⟨v,hvt,hvx⟩ := P.top_cover ((P.r l).x+a) (by omega)
      have hvl : v≠l := by intro e'; subst v; unfold inX at hvx; omega
      have hvr : v≠r := by intro e'; subst v; unfold inX at hvx; omega
      have hsepL := P.top_separated (by omega) hvl hvt hl.1
      have hsepR := P.top_separated (by omega) hvr hvt hr.1
      have hvdim := P.dims_ge (by omega) v
      unfold inX at hvx
      omega
  refine ⟨k,j,hki,hk,hj,hkocc,hwj,hdj,hyj,?_⟩
  rcases hsep with h|h
  · have ha1 : (P.r i).hole.1=(P.r i).x+a-1 := by omega
    have ha2 : (P.r k).hole.1=(P.r k).x := by omega
    exact Or.inl ⟨gap i k hi hk (by omega) (by omega),ha1,ha2⟩
  · have ha1 : (P.r k).hole.1=(P.r k).x+a-1 := by omega
    have ha2 : (P.r i).hole.1=(P.r i).x := by omega
    exact Or.inr ⟨gap k i hk hi (by omega) (by omega),ha1,ha2⟩


def swapBox (b : Box) : Box := ⟨b.y,b.x,b.h,b.w,(b.hole.2,b.hole.1)⟩

theorem occupied_swap (b : Box) (p : Nat×Nat) :
    occupied (swapBox b) p ↔ occupied b (p.2,p.1) := by
  rcases p with ⟨x,y⟩
  unfold occupied inside swapBox
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,hn⟩
    exact ⟨⟨h3,h4,h1,h2⟩,fun h => hn (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  · rintro ⟨⟨h1,h2,h3,h4⟩,hn⟩
    exact ⟨⟨h3,h4,h1,h2⟩,fun h => hn (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩

def swap : Packing n a where
  r i := swapBox (P.r i)
  hw i := by
    have h := P.hw i
    simp only [swapBox]
    omega
  fit i := by
    have h := P.fit i
    simp only [swapBox]
    omega
  marker i := by
    have h := P.marker i
    simp only [inside,swapBox] at *
    omega
  corner i := by
    have h := P.corner i
    unfold DefectOne.IsCorner at h ⊢
    simp only [swapBox] at *
    omega
  disj i j hij p hpi hpj := P.disj i j hij _ ((occupied_swap _ _).mp hpi) ((occupied_swap _ _).mp hpj)
  cover p h1 h2 := by
    obtain ⟨i,hi⟩ := P.cover (p.2,p.1) h2 h1
    exact ⟨i,(occupied_swap _ _).mpr hi⟩

def flipPoint (n : Nat) (p : Nat×Nat) : Nat×Nat := (p.1,n-1-p.2)
def flipBox (n : Nat) (b : Box) : Box := ⟨b.x,n-(b.y+b.h),b.w,b.h,flipPoint n b.hole⟩

theorem flipPoint_invol (n : Nat) (p : Nat×Nat) (hp : p.2 < n) :
    flipPoint n (flipPoint n p)=p := by
  rcases p with ⟨x,y⟩
  simp [flipPoint]
  omega

theorem inside_flip (n : Nat) (b : Box) (p : Nat×Nat) (hf : b.y+b.h ≤ n)
    (hp : p.2 < n) : inside (flipBox n b) p ↔ inside b (flipPoint n p) := by
  simp only [inside,flipBox,flipPoint]
  omega

theorem occupied_flip (n : Nat) (b : Box) (p : Nat×Nat) (hf : b.y+b.h ≤ n)
    (hm : inside b b.hole) (hp : p.2 < n) :
    occupied (flipBox n b) p ↔ occupied b (flipPoint n p) := by
  have hmh : b.hole.2 < n := by unfold inside at hm; omega
  unfold occupied
  rw [inside_flip n b p hf hp]
  constructor
  · rintro ⟨hi,hne⟩
    exact ⟨hi,fun e => hne (by
      change p = flipPoint n b.hole
      rw [← e,flipPoint_invol n p hp])⟩
  · rintro ⟨hi,hne⟩
    exact ⟨hi,fun e => hne (by
      change p = flipPoint n b.hole at e
      rw [e,flipPoint_invol n b.hole hmh])⟩

def flipY : Packing n a where
  r i := flipBox n (P.r i)
  hw i := by simpa [flipBox] using P.hw i
  fit i := by
    have h := P.fit i
    simp only [flipBox]
    omega
  marker i := by
    have hf := P.fit i
    have hm := P.marker i
    simp only [inside,flipBox,flipPoint] at *
    omega
  corner i := by
    have hf := P.fit i
    have hm := P.marker i
    have hc := P.corner i
    unfold DefectOne.IsCorner at hc ⊢
    simp only [inside,flipBox,flipPoint] at *
    omega
  disj i j hij p hpi hpj := by
    have hf := P.fit i
    have hf' := P.fit j
    have hy : p.2 < n := by
      have h := hpi.1
      simp only [inside,flipBox] at h
      omega
    exact P.disj i j hij _ ((occupied_flip n _ _ hf.2 (P.marker i) hy).mp hpi)
      ((occupied_flip n _ _ hf'.2 (P.marker j) hy).mp hpj)
  cover p h1 h2 := by
    have hq : (flipPoint n p).2 < n := by unfold flipPoint; omega
    obtain ⟨i,hi⟩ := P.cover (flipPoint n p) h1 hq
    exact ⟨i,(occupied_flip n _ _ (P.fit i).2 (P.marker i) h2).mpr hi⟩

theorem top_endpoints_not_both (ha : 4 ≤ a) (hn : n=3*a-1) {i k : Fin n}
    (hi : P.shallow i) (hk : P.shallow k) (hx : (P.r i).x=0)
    (hx' : (P.r k).x+a=n) : False := by
  obtain ⟨l,j,hli,hl,_,_,_,_,_,hpair⟩ := P.shallow_pair ha hn hi
  have hik : i≠k := by intro e; subst k; omega
  have hkl : k=l := by
    by_cases e : k=l
    · exact e
    · exact False.elim (P.at_most_two_shallow (by omega) hn hi hl hk (Ne.symm hli) hik (Ne.symm e))
  subst k
  omega

theorem top_left_owner (ha : 4 ≤ a) (hn : n=3*a-1) {i : Fin n}
    (hi : P.shallow i) (hx : (P.r i).x=0) :
    ∃ j, (P.r j).w=3 ∧ (P.r j).h=a ∧ (P.r j).y=2 ∧
      ((P.r j).x=a-2 ∨ (P.r j).x=a-1) := by
  obtain ⟨k,j,hki,hk,hji,hjk,hwj,hdj,hyj,hpair⟩ := P.shallow_pair ha hn hi
  have hpij := hji.1
  have hpkj := hjk.1
  unfold inside at hpij hpkj
  refine ⟨j,hwj,hdj,hyj,?_⟩
  omega



theorem corner_dimensions (ha : 4 ≤ a) (hn : n=3*a-1)
    {i : Fin n} (hi : P.shallow i) (hix : (P.r i).x=0) :
    ∃ t l, (P.r t).y=0 ∧ (P.r t).x+(P.r t).w=n ∧
      (P.r t).w=3 ∧ (P.r t).h=a ∧
      (P.r l).x=0 ∧ (P.r l).y+(P.r l).h=n ∧ (P.r l).w=3 ∧ (P.r l).h=a := by
  have hn0 : 0 < n := by omega
  obtain ⟨t,ht⟩ := P.cover (n-1,0) (by omega) hn0
  have htf := P.fit t
  have htbox := ht.1
  unfold inside at htbox
  have hty : (P.r t).y=0 := by omega
  have htx : (P.r t).x+(P.r t).w=n := by omega
  clear ht htbox htf
  have htwh : (P.r t).w=3 ∧ (P.r t).h=a := by
    by_cases e : (P.r t).w=a
    · exact False.elim (P.top_endpoints_not_both ha hn hi ⟨hty,e⟩ hix (by omega))
    · have hh := P.hw t; omega
  obtain ⟨r,hr⟩ := P.cover (n-1,n-1) (by omega) (by omega)
  have hrf := P.fit r
  have hrbox := hr.1
  unfold inside at hrbox
  have hrx : (P.r r).x+(P.r r).w=n := by omega
  have hry : (P.r r).y+(P.r r).h=n := by omega
  clear hr hrbox hrf
  let Q := P.swap.flipY
  have Qt : Q.shallow t := by
    simp only [Q,shallow,top,flipY,swap,flipBox,swapBox]
    omega
  have Qtx : (Q.r t).x=0 := by simpa [Q,flipY,swap,flipBox,swapBox] using hty
  have hrwh : (P.r r).w=a ∧ (P.r r).h=3 := by
    by_cases e : (P.r r).h=a
    · have Qr : Q.shallow r := by
        simp only [Q,shallow,top,flipY,swap,flipBox,swapBox]
        omega
      have Qrx : (Q.r r).x+a=n := by
        simp only [Q,flipY,swap,flipBox,swapBox]
        omega
      exact False.elim (Q.top_endpoints_not_both ha hn Qt Qr Qtx Qrx)
    · have hh := P.hw r; omega
  clear Qt Qtx Q
  obtain ⟨l,hl⟩ := P.cover (0,n-1) hn0 (by omega)
  have hlf := P.fit l
  have hlbox := hl.1
  unfold inside at hlbox
  have hlx : (P.r l).x=0 := by omega
  have hly : (P.r l).y+(P.r l).h=n := by omega
  clear hl hlbox hlf
  have hlwh : (P.r l).w=3 ∧ (P.r l).h=a := by
    by_cases e : (P.r l).w=a
    · have Pl : P.flipY.shallow l := by
        simp only [shallow,top,flipY,flipBox]
        omega
      have Pr : P.flipY.shallow r := by
        simp only [shallow,top,flipY,flipBox]
        omega
      have Plx : (P.flipY.r l).x=0 := by simpa [flipY,flipBox] using hlx
      have Prx : (P.flipY.r r).x+a=n := by
        simp only [flipY,flipBox]
        omega
      exact False.elim (P.flipY.top_endpoints_not_both ha hn Pl Pr Plx Prx)
    · have hh := P.hw l; omega
  exact ⟨t,l,hty,htx,htwh.1,htwh.2,hlx,hly,hlwh.1,hlwh.2⟩

theorem next_left (ha : 4 ≤ a) (hn : n=3*a-1) {i : Fin n}
    (hix : (P.r i).x=0) (hiy : (P.r i).y=0) (hih : (P.r i).h=3) :
    ∃ J, (P.r J).x=0 ∧ (P.r J).y=3 := by
  obtain ⟨J,hJ⟩ := P.cover (0,3) (by omega) (by omega)
  have hJbox := hJ.1
  unfold inside at hJbox
  have hJx : (P.r J).x=0 := by omega
  have hJi : J≠i := by intro e; subst J; omega
  have SJtop : P.swap.top J := by simpa [top,swap,swapBox] using hJx
  have Sitop : P.swap.top i := by simpa [top,swap,swapBox] using hix
  have hsep := P.swap.top_separated (by omega) hJi SJtop Sitop
  have hJdim := P.hw J
  simp only [swap,swapBox] at hsep
  exact ⟨J,hJx,by omega⟩

theorem left_next_shallow (ha : 4 ≤ a) (hn : n=3*a-1) {l J : Fin n}
    (hlx : (P.r l).x=0) (hly : (P.r l).y+(P.r l).h=n) (hlh : (P.r l).h=a)
    (hJx : (P.r J).x=0) (hJy : (P.r J).y=3) (hJh : (P.r J).h=a) : a=4 := by
  let S := P.swap
  have Sl : S.shallow l := by simp [S,shallow,top,swap,swapBox,hlx,hlh]
  obtain ⟨k,j,hkl,Sk,_,_,_,_,_,hpair⟩ := S.shallow_pair ha hn Sl
  have hkf := P.fit k
  have hkw : (P.r k).h=a := by simpa [S,swap,swapBox] using Sk.2
  simp only [S,swap,swapBox] at hpair
  have hky : (P.r k).y = a-1 := by omega
  clear hpair hkf
  have SJ : S.shallow J := by simp [S,shallow,top,swap,swapBox,hJx,hJh]
  have hJk : J=k := by
    by_cases e : J=k
    · exact e
    · have hJl : J≠l := by intro e'; subst J; omega
      exact False.elim (S.at_most_two_shallow (by omega) hn Sl Sk SJ (Ne.symm hkl) (Ne.symm hJl) (Ne.symm e))
  subst J
  omega

theorem deep_next_bad (ha : 4 ≤ a) {K J : Fin n}
    (hKw : (P.r K).w=3) (hKh : (P.r K).h=a) (hKy : (P.r K).y=2)
    (hKx : (P.r K).x=a-2 ∨ (P.r K).x=a-1)
    (hJx : (P.r J).x=0) (hJy : (P.r J).y=3)
    (hJw : (P.r J).w=a) (hJh : (P.r J).h=3) : False := by
  have hKJ : K≠J := by intro e; subst J; omega
  have hK' : ∀ y, 3 ≤ y → y ≤ 5 → inside (P.r K) (a-1,y) := by
    intro y h1 h2; unfold inside; omega
  have hJ' : ∀ y, 3 ≤ y → y ≤ 5 → inside (P.r J) (a-1,y) := by
    intro y h1 h2; unfold inside; omega
  exact P.no_three_common hKJ (a-1,3) (a-1,4) (a-1,5) (by simp) (by simp) (by simp)
    (hK' 3 (by decide) (by decide)) (hJ' 3 (by decide) (by decide))
    (hK' 4 (by decide) (by decide)) (hJ' 4 (by decide) (by decide))
    (hK' 5 (by decide) (by decide)) (hJ' 5 (by decide) (by decide))

theorem shallow_next_Kx (he : a=4) {K J : Fin n}
    (hKw : (P.r K).w=3) (hKh : (P.r K).h=a) (hKy : (P.r K).y=2)
    (hKx : (P.r K).x=a-2 ∨ (P.r K).x=a-1)
    (hJx : (P.r J).x=0) (hJy : (P.r J).y=3)
    (hJw : (P.r J).w=3) (hJh : (P.r J).h=a) : (P.r K).x=3 := by
  by_cases e : (P.r K).x=3
  · exact e
  · have hKJ : K≠J := by intro e'; subst J; omega
    have hK' : ∀ y, 3 ≤ y → y ≤ 5 → inside (P.r K) (2,y) := by
      intro y h1 h2; unfold inside; omega
    have hJ' : ∀ y, 3 ≤ y → y ≤ 5 → inside (P.r J) (2,y) := by
      intro y h1 h2; unfold inside; omega
    exact False.elim (P.no_three_common hKJ (2,3) (2,4) (2,5) (by simp) (by simp) (by simp)
      (hK' 3 (by decide) (by decide)) (hJ' 3 (by decide) (by decide))
      (hK' 4 (by decide) (by decide)) (hJ' 4 (by decide) (by decide))
      (hK' 5 (by decide) (by decide)) (hJ' 5 (by decide) (by decide)))

theorem small_corner_conflict (he : a=4) (hn : n=3*a-1)
    {K t : Fin n} (hKw : (P.r K).w=3) (hKh : (P.r K).h=a) (hKy : (P.r K).y=2)
    (hKx : (P.r K).x=3)
    (hty : (P.r t).y=0) (htx : (P.r t).x+(P.r t).w=n)
    (htw : (P.r t).w=3) (hth : (P.r t).h=a) : False := by
  let Q := P.swap.flipY
  have Qt : Q.shallow t := by
    simp only [Q,shallow,top,flipY,swap,flipBox,swapBox]
    omega
  have Qtx : (Q.r t).x=0 := by simpa [Q,flipY,swap,flipBox,swapBox] using hty
  obtain ⟨L,hLw,hLh,hLy,hLx⟩ := Q.top_left_owner (by omega) hn Qt Qtx
  simp only [Q,flipY,swap,flipBox,swapBox] at hLw hLh hLy hLx
  clear Qt Qtx Q
  have hLx5 : (P.r L).x=5 := by omega
  have hKL : K≠L := by intro e; subst L; omega
  let y := (P.r L).y
  have hK' : ∀ z, y ≤ z → z ≤ y+2 → inside (P.r K) (5,z) := by
    intro z h1 h2; unfold inside; dsimp [y] at *; omega
  have hL' : ∀ z, y ≤ z → z ≤ y+2 → inside (P.r L) (5,z) := by
    intro z h1 h2; unfold inside; dsimp [y] at *; omega
  exact P.no_three_common hKL (5,y) (5,y+1) (5,y+2)
    (fun e => by have hh := congrArg Prod.snd e; dsimp at hh; omega)
    (fun e => by have hh := congrArg Prod.snd e; dsimp at hh; omega)
    (fun e => by have hh := congrArg Prod.snd e; dsimp at hh; omega)
    (hK' y (by omega) (by omega)) (hL' y (by omega) (by omega))
    (hK' (y+1) (by omega) (by omega)) (hL' (y+1) (by omega) (by omega))
    (hK' (y+2) (by omega) (by omega)) (hL' (y+2) (by omega) (by omega))

theorem no_corner_three_TL (ha : 4 ≤ a) (hn : n=3*a-1)
    {i : Fin n} (hi : P.shallow i) (hix : (P.r i).x=0) : False := by
  have hiw := hi.2
  have hiy := hi.1
  unfold top at hiy
  have hih : (P.r i).h=3 := by have hd := P.hw i; omega
  obtain ⟨K,hKw,hKh,hKy,hKx⟩ := P.top_left_owner ha hn hi hix
  obtain ⟨t,l,hty,htx,htw,hth,hlx,hly,hlw,hlh⟩ := P.corner_dimensions ha hn hi hix
  obtain ⟨J,hJx,hJy⟩ := P.next_left ha hn hix hiy hih
  rcases P.hw J with ⟨hJw,hJh⟩ | ⟨hJw,hJh⟩
  · exact P.deep_next_bad ha hKw hKh hKy hKx hJx hJy hJw hJh
  · have he := P.left_next_shallow ha hn hlx hly hlh hJx hJy hJh
    have hKx3 := P.shallow_next_Kx he hKw hKh hKy hKx hJx hJy hJw hJh
    exact P.small_corner_conflict he hn hKw hKh hKy hKx3 hty htx htw hth

include P in
theorem no_corner_three (ha : 4 ≤ a) (hn : n=3*a-1) : False := by
  have hn0 : 0 < n := by omega
  obtain ⟨i,hi⟩ := P.cover (0,0) hn0 hn0
  have hb := hi.1
  unfold inside at hb
  have hx : (P.r i).x=0 := by omega
  have hy : (P.r i).y=0 := by omega
  rcases P.hw i with ⟨hw,hh⟩|⟨hw,hh⟩
  · exact P.no_corner_three_TL ha hn ⟨hy,hw⟩ hx
  · have hs : P.swap.shallow i := by simp [shallow,top,swap,swapBox,hx,hh]
    exact P.swap.no_corner_three_TL ha hn hs (by simpa [swap,swapBox] using hy)
end Packing
end CornerThree

-- Module: D4Notch

namespace DenseStrips

structure TNotch (S : Shape) where
  lx : Nat
  hx : Nat
  ly : Nat
  hy : Nat
  goodX : lx < hx
  goodY : ly < hy
  boundX : hx ≤ S.w
  boundY : hy ≤ S.h
  cornerX : lx=0 ∨ hx=S.w
  cornerY : ly=0 ∨ hy=S.h
  exactMem : ∀ u v, u < S.w → v < S.h →
    (¬S.occ u v ↔ lx ≤ u ∧ u < hx ∧ ly ≤ v ∧ v < hy)

def TNotch.a {S : Shape} (T : TNotch S) : Nat := T.hx-T.lx
def TNotch.b {S : Shape} (T : TNotch S) : Nat := T.hy-T.ly

theorem TNotch.pos {S : Shape} (T : TNotch S) : 0 < T.a ∧ 0 < T.b := by
  unfold TNotch.a TNotch.b
  have := T.goodX; have := T.goodY; omega

theorem TNotch.le_f {S : Shape} (T : TNotch S) : T.a ≤ S.f ∧ T.b ≤ S.f :=
  template_notch_sides_le T.goodX T.goodY T.boundX T.boundY T.exactMem

def forwardLo (f : Bool) (n base l h : Nat) : Nat :=
  base+(if f then n-h else l)
def forwardHi (f : Bool) (n base l h : Nat) : Nat :=
  base+(if f then n-l else h)

theorem forward_interval (f : Bool) (n base l h x : Nat) (hlt : l < h) (hbound : h ≤ n) :
    (forwardLo f n base l h ≤ x ∧ x < forwardHi f n base l h) ↔
    (base ≤ x ∧ x < base+n ∧ l ≤ reflect f n (x-base) ∧ reflect f n (x-base) < h) := by
  cases f <;> simp [forwardLo,forwardHi,reflect] <;> omega

theorem forward_bounds (f : Bool) (n base l h : Nat) (hlt : l < h) (hbound : h ≤ n) :
    base ≤ forwardLo f n base l h ∧ forwardLo f n base l h < forwardHi f n base l h ∧
    forwardHi f n base l h ≤ base+n := by
  cases f <;> simp [forwardLo,forwardHi] <;> omega

theorem forward_length (f : Bool) (n base l h : Nat) (hlt : l < h) (hbound : h ≤ n) :
    forwardHi f n base l h-forwardLo f n base l h=h-l := by
  cases f <;> simp [forwardLo,forwardHi] <;> omega

theorem forward_corner (f : Bool) (n base l h : Nat) (hlt : l < h) (hbound : h ≤ n)
    (corner : l=0 ∨ h=n) :
    forwardLo f n base l h=base ∨ forwardHi f n base l h=base+n := by
  cases f <;> simp [forwardLo,forwardHi] <;> omega

def sx0 {S : Shape} (T : TNotch S) (p : Pose) : Nat := if p.swap then T.ly else T.lx
def sx1 {S : Shape} (T : TNotch S) (p : Pose) : Nat := if p.swap then T.hy else T.hx
def sy0 {S : Shape} (T : TNotch S) (p : Pose) : Nat := if p.swap then T.lx else T.ly
def sy1 {S : Shape} (T : TNotch S) (p : Pose) : Nat := if p.swap then T.hx else T.hy

theorem sourceX {S : Shape} (T : TNotch S) (p : Pose) :
    sx0 T p < sx1 T p ∧ sx1 T p ≤ width S p := by
  cases hs : p.swap <;> simp [sx0,sx1,width,hs,T.goodX,T.goodY,T.boundX,T.boundY]

theorem sourceY {S : Shape} (T : TNotch S) (p : Pose) :
    sy0 T p < sy1 T p ∧ sy1 T p ≤ height S p := by
  cases hs : p.swap <;> simp [sy0,sy1,height,hs,T.goodX,T.goodY,T.boundX,T.boundY]

def TNotch.rect {S : Shape} (T : TNotch S) (p : Pose) : RectSplit.Rect :=
  ⟨forwardLo p.flipX (width S p) p.x0 (sx0 T p) (sx1 T p),
   forwardHi p.flipX (width S p) p.x0 (sx0 T p) (sx1 T p),
   forwardLo p.flipY (height S p) p.y0 (sy0 T p) (sy1 T p),
   forwardHi p.flipY (height S p) p.y0 (sy0 T p) (sy1 T p)⟩

theorem TNotch.rect_good {S : Shape} (T : TNotch S) (p : Pose) :
    RectSplit.Good (T.rect p) := by
  have hx := sourceX T p
  have hy := sourceY T p
  exact ⟨(forward_bounds _ _ _ _ _ hx.1 hx.2).2.1,
          (forward_bounds _ _ _ _ _ hy.1 hy.2).2.1⟩

theorem TNotch.rect_dims_false {S : Shape} (T : TNotch S) (p : Pose) (hs : p.swap=false) :
    RectSplit.w (T.rect p)=T.a ∧ RectSplit.h (T.rect p)=T.b := by
  have sx := sourceX T p; have sy := sourceY T p
  have hx := forward_length p.flipX (width S p) p.x0 (sx0 T p) (sx1 T p) sx.1 sx.2
  have hy := forward_length p.flipY (height S p) p.y0 (sy0 T p) (sy1 T p) sy.1 sy.2
  exact ⟨by simpa [TNotch.rect,RectSplit.w,sx0,sx1,TNotch.a,hs] using hx,
         by simpa [TNotch.rect,RectSplit.h,sy0,sy1,TNotch.b,hs] using hy⟩

theorem TNotch.rect_dims_true {S : Shape} (T : TNotch S) (p : Pose) (hs : p.swap=true) :
    RectSplit.w (T.rect p)=T.b ∧ RectSplit.h (T.rect p)=T.a := by
  have sx := sourceX T p; have sy := sourceY T p
  have hx := forward_length p.flipX (width S p) p.x0 (sx0 T p) (sx1 T p) sx.1 sx.2
  have hy := forward_length p.flipY (height S p) p.y0 (sy0 T p) (sy1 T p) sy.1 sy.2
  exact ⟨by simpa [TNotch.rect,RectSplit.w,sx0,sx1,TNotch.b,hs] using hx,
         by simpa [TNotch.rect,RectSplit.h,sy0,sy1,TNotch.a,hs] using hy⟩

theorem TNotch.rect_corner {S : Shape} (T : TNotch S) (p : Pose) :
    ((T.rect p).x0=p.x0 ∨ (T.rect p).x1=p.x0+width S p) ∧
    ((T.rect p).y0=p.y0 ∨ (T.rect p).y1=p.y0+height S p) := by
  have sx := sourceX T p; have sy := sourceY T p
  have cx : sx0 T p=0 ∨ sx1 T p=width S p := by
    cases hs : p.swap
    · simpa [sx0,sx1,width,hs] using T.cornerX
    · simpa [sx0,sx1,width,hs] using T.cornerY
  have cy : sy0 T p=0 ∨ sy1 T p=height S p := by
    cases hs : p.swap
    · simpa [sy0,sy1,height,hs] using T.cornerY
    · simpa [sy0,sy1,height,hs] using T.cornerX
  exact ⟨forward_corner _ _ _ _ _ sx.1 sx.2 cx, forward_corner _ _ _ _ _ sy.1 sy.2 cy⟩

theorem TNotch.rect_mem {S : Shape} (T : TNotch S) (p : Pose) (x y : Nat) :
    RectSplit.mem (T.rect p) x y ↔ inPX S p x ∧ inPY S p y ∧ ¬placedOcc S p x y := by
  have sx := sourceX T p; have sy := sourceY T p
  have xi := forward_interval p.flipX (width S p) p.x0 (sx0 T p) (sx1 T p) x sx.1 sx.2
  have yi := forward_interval p.flipY (height S p) p.y0 (sy0 T p) (sy1 T p) y sy.1 sy.2
  constructor
  · intro hr
    have hx := xi.mp ⟨hr.1,hr.2.1⟩
    have hy := yi.mp hr.2.2
    have hxP : inPX S p x := ⟨hx.1,hx.2.1⟩
    have hyP : inPY S p y := ⟨hy.1,hy.2.1⟩
    have xb := localX_bound S p x hxP
    have yb := localY_bound S p y hyP
    refine ⟨hxP,hyP,?_⟩
    intro ho
    have ho' := ho.2.2
    cases hs : p.swap
    · have xb' : localX S p x < S.w := by simpa [width,hs] using xb
      have yb' : localY S p y < S.h := by simpa [height,hs] using yb
      have hxi : T.lx ≤ localX S p x ∧ localX S p x < T.hx := by simpa [sx0,sx1,localX,hs] using hx.2.2
      have hyi : T.ly ≤ localY S p y ∧ localY S p y < T.hy := by simpa [sy0,sy1,localY,hs] using hy.2.2
      exact (T.exactMem _ _ xb' yb').mpr ⟨hxi.1,hxi.2,hyi.1,hyi.2⟩ (by simpa [hs] using ho')
    · have xb' : localX S p x < S.h := by simpa [width,hs] using xb
      have yb' : localY S p y < S.w := by simpa [height,hs] using yb
      have hxi : T.ly ≤ localX S p x ∧ localX S p x < T.hy := by simpa [sx0,sx1,localX,hs] using hx.2.2
      have hyi : T.lx ≤ localY S p y ∧ localY S p y < T.hx := by simpa [sy0,sy1,localY,hs] using hy.2.2
      exact (T.exactMem _ _ yb' xb').mpr ⟨hyi.1,hyi.2,hxi.1,hxi.2⟩ (by simpa [hs] using ho')
  · intro hh
    have hxP := hh.1
    have hyP := hh.2.1
    have xb := localX_bound S p x hxP
    have yb := localY_bound S p y hyP
    have hm : ¬(if p.swap then S.occ (localY S p y) (localX S p x) else S.occ (localX S p x) (localY S p y)) :=
      fun ho => hh.2.2 ⟨hxP,hyP,ho⟩
    cases hs : p.swap
    · have xb' : localX S p x < S.w := by simpa [width,hs] using xb
      have yb' : localY S p y < S.h := by simpa [height,hs] using yb
      have hm' : ¬S.occ (localX S p x) (localY S p y) := by simpa [hs] using hm
      obtain ⟨hxl,hxh,hyl,hyh⟩ := (T.exactMem _ _ xb' yb').mp hm'
      have hxi := xi.mpr ⟨hxP.1,hxP.2,by simpa [sx0,localX,hs] using hxl,by simpa [sx1,localX,hs] using hxh⟩
      have hyi := yi.mpr ⟨hyP.1,hyP.2,by simpa [sy0,localY,hs] using hyl,by simpa [sy1,localY,hs] using hyh⟩
      exact ⟨hxi.1,hxi.2,hyi.1,hyi.2⟩
    · have xb' : localX S p x < S.h := by simpa [width,hs] using xb
      have yb' : localY S p y < S.w := by simpa [height,hs] using yb
      have hm' : ¬S.occ (localY S p y) (localX S p x) := by simpa [hs] using hm
      obtain ⟨hxl,hxh,hyl,hyh⟩ := (T.exactMem _ _ yb' xb').mp hm'
      have hxi := xi.mpr ⟨hxP.1,hxP.2,by simpa [sx0,localX,hs] using hyl,by simpa [sx1,localX,hs] using hyh⟩
      have hyi := yi.mpr ⟨hyP.1,hyP.2,by simpa [sy0,localY,hs] using hxl,by simpa [sy1,localY,hs] using hxh⟩
      exact ⟨hxi.1,hxi.2,hyi.1,hyi.2⟩

def TNotch.notches {α : Type} {S : Shape} (T : TNotch S) (ids : List α) (p : α→Pose)
    (W H : Nat) (positive : 0 < W ∧ 0 < H)
    (bounds : ∀ i∈ids, (p i).x0+width S (p i) ≤ W ∧ (p i).y0+height S (p i) ≤ H)
    (cover : ∀ x y, x < W → y < H → ∃ i∈ids, placedOcc S (p i) x y)
    (disj : ∀ i∈ids, ∀ j∈ids, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y) :
    NotchBridge.Notches (toCornerPacking (d4Packing S ids p W H positive bounds cover disj)) where
  holes := fun i => T.rect (p i)
  good := fun i _ => T.rect_good (p i)
  exactMem := by
    intro i hi x y
    have h := T.rect_mem (p i) x y
    change RectSplit.mem (T.rect (p i)) x y ↔
      (inPX S (p i) x ∧ inPY S (p i) y) ∧ ¬placedOcc S (p i) x y
    simpa only [and_assoc] using h

end DenseStrips

-- Module: D4NotchArea

namespace DenseStrips

def gridCells (lx hx ly hy : Nat) : List (Nat×Nat) :=
  (seg lx hx).flatMap (fun x => (seg ly hy).map (fun y => (x,y)))

theorem grid_mem (lx hx ly hy : Nat) (p : Nat×Nat) :
    p ∈ gridCells lx hx ly hy ↔ lx ≤ p.1 ∧ p.1 < hx ∧ ly ≤ p.2 ∧ p.2 < hy := by
  rcases p with ⟨x,y⟩
  unfold gridCells
  constructor
  · intro hp
    obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hh
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    change u=x at e1
    change v=y at e2
    subst u; subst v
    have hx := (seg_mem _ _ _).mp hu
    have hy := (seg_mem _ _ _).mp hv
    exact ⟨hx.1,hx.2,hy.1,hy.2⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨x,(seg_mem _ _ _).mpr ⟨h.1,h.2.1⟩,
      List.mem_map.mpr ⟨y,(seg_mem _ _ _).mpr h.2.2,rfl⟩⟩

theorem grid_nodup (lx hx ly hy : Nat) : (gridCells lx hx ly hy).Nodup := by
  unfold gridCells List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x hx'
    exact map_nd (seg_nd _ _) _ (by intro u v he; exact congrArg Prod.snd he)
  · apply List.Pairwise.imp (R:=fun x y : Nat => x≠y) _ (seg_nd lx hx)
    intro x y ne p hp q hq he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst he)

theorem flatMap_const_len {α β : Type} (xs : List α) (g : α→List β) (k : Nat)
    (h : ∀ x∈xs, (g x).length=k) : (xs.flatMap g).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    omega

theorem grid_len (lx hx ly hy : Nat) :
    (gridCells lx hx ly hy).length=(hx-lx)*(hy-ly) := by
  unfold gridCells
  rw [flatMap_const_len _ _ (hy-ly) (by intro x hx; simp [seg_length]),seg_length]

theorem filter_partition_len {α : Type} (xs : List α) (f : α→Bool) :
    (xs.filter f).length+(xs.filter (fun x=> !(f x))).length=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hs : f x <;> simp [hs] <;> omega

noncomputable def occBool (S : Shape) (p : Nat×Nat) : Bool :=
  @decide (S.occ p.1 p.2) (Classical.propDecidable _)

theorem occBool_true (S : Shape) (p : Nat×Nat) :
    occBool S p=true ↔ S.occ p.1 p.2 := by
  unfold occBool
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem occBool_false (S : Shape) (p : Nat×Nat) :
    Bool.not (occBool S p)=true ↔ ¬S.occ p.1 p.2 := by
  cases hs : occBool S p
  · simp
    intro h
    have hh := (occBool_true S p).mpr h
    simp [hs] at hh
  · simp
    exact (occBool_true S p).mp hs

noncomputable def Shape.occupiedCount (S : Shape) : Nat :=
  ((gridCells 0 S.w 0 S.h).filter (occBool S)).length

theorem TNotch.area {S : Shape} (T : TNotch S) :
    S.occupiedCount=S.w*S.h-T.a*T.b := by
  classical
  let A := gridCells 0 S.w 0 S.h
  let O := A.filter (occBool S)
  let M := A.filter (fun p=> !(occBool S p))
  let R := gridCells T.lx T.hx T.ly T.hy
  have hmem : ∀ p, p∈M ↔ p∈R := by
    intro p
    constructor
    · intro hp
      obtain ⟨ha,hm⟩ := List.mem_filter.mp hp
      have hbox := (grid_mem _ _ _ _ _).mp ha
      have hno := (occBool_false S p).mp hm
      exact (grid_mem _ _ _ _ _).mpr ((T.exactMem _ _ hbox.2.1 hbox.2.2.2).mp hno)
    · intro hp
      have h := (grid_mem _ _ _ _ _).mp hp
      have hu : p.1 < S.w := by have := T.boundX; omega
      have hv : p.2 < S.h := by have := T.boundY; omega
      have hno := (T.exactMem _ _ hu hv).mpr h
      exact List.mem_filter.mpr ⟨(grid_mem _ _ _ _ _).mpr ⟨by omega,hu,by omega,hv⟩,
        (occBool_false S p).mpr hno⟩
  have ndM : M.Nodup := (grid_nodup 0 S.w 0 S.h).filter _
  have ndR : R.Nodup := grid_nodup _ _ _ _
  have heq : M.length=R.length :=
    Nat.le_antisymm (CornerThree.length_le_of_cover M R ndM (fun p hp=>(hmem p).mp hp))
      (CornerThree.length_le_of_cover R M ndR (fun p hp=>(hmem p).mpr hp))
  have hR : R.length=T.a*T.b := grid_len _ _ _ _
  have hA : A.length=S.w*S.h := by simpa [A] using grid_len 0 S.w 0 S.h
  have hsum : O.length+M.length=A.length := filter_partition_len A (occBool S)
  change O.length=S.w*S.h-T.a*T.b
  omega

-- Single-cell notch physical boxes for the already verified CornerThree exclusion.
def TNotch.singleBox {S : Shape} (T : TNotch S) (p : Pose) : DefectOne.Box :=
  ⟨p.x0,p.y0,width S p,height S p,((T.rect p).x0,(T.rect p).y0)⟩

theorem TNotch.single_dims {S : Shape} (T : TNotch S) (p : Pose) (ha : T.a=1) (hb : T.b=1) :
    (T.rect p).x1=(T.rect p).x0+1 ∧ (T.rect p).y1=(T.rect p).y0+1 := by
  have hg := T.rect_good p
  cases hs : p.swap
  · have h := T.rect_dims_false p hs
    unfold RectSplit.w RectSplit.h at h
    unfold RectSplit.Good at hg
    omega
  · have h := T.rect_dims_true p hs
    unfold RectSplit.w RectSplit.h at h
    unfold RectSplit.Good at hg
    omega

theorem TNotch.single_member {S : Shape} (T : TNotch S) (p : Pose) (ha : T.a=1) (hb : T.b=1)
    (x y : Nat) :
    RectSplit.mem (T.rect p) x y ↔ (x,y)=(T.singleBox p).hole := by
  have hh := T.single_dims p ha hb
  unfold RectSplit.mem TNotch.singleBox
  constructor
  · intro h
    change (x,y)=((T.rect p).x0,(T.rect p).y0)
    exact Prod.ext (by change x=(T.rect p).x0; omega) (by change y=(T.rect p).y0; omega)
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change x=(T.rect p).x0 at hx
    change y=(T.rect p).y0 at hy
    omega

theorem TNotch.single_occupied {S : Shape} (T : TNotch S) (p : Pose) (ha : T.a=1) (hb : T.b=1)
    (x y : Nat) :
    DefectOne.occupied (T.singleBox p) (x,y) ↔ placedOcc S p x y := by
  have hr := T.rect_mem p x y
  have hm := T.single_member p ha hb x y
  constructor
  · intro hh
    have hx : inPX S p x := ⟨hh.1.1,hh.1.2.1⟩
    have hy : inPY S p y := hh.1.2.2
    apply Classical.byContradiction
    intro hn
    exact hh.2 (hm.mp (hr.mpr ⟨hx,hy,hn⟩))
  · intro ho
    refine ⟨⟨ho.1.1,ho.1.2,ho.2.1.1,ho.2.1.2⟩,?_⟩
    intro he
    exact (hr.mp (hm.mpr he)).2.2 ho

theorem TNotch.single_marker {S : Shape} (T : TNotch S) (p : Pose) (ha : T.a=1) (hb : T.b=1) :
    DefectOne.inside (T.singleBox p) (T.singleBox p).hole := by
  have hr := T.rect_mem p (T.rect p).x0 (T.rect p).y0
  have hm := T.single_member p ha hb (T.rect p).x0 (T.rect p).y0
  have h := hr.mp (hm.mpr rfl)
  exact ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2⟩

theorem TNotch.single_corner {S : Shape} (T : TNotch S) (p : Pose) (ha : T.a=1) (hb : T.b=1) :
    DefectOne.IsCorner (T.singleBox p) := by
  have hc := T.rect_corner p
  have hd := T.single_dims p ha hb
  change ((T.rect p).x0=p.x0 ∨ (T.rect p).x0+1=p.x0+width S p) ∧
    ((T.rect p).y0=p.y0 ∨ (T.rect p).y0+1=p.y0+height S p)
  exact ⟨by omega,by omega⟩

theorem no_single_three (S : Shape) (T : TNotch S) (n : Nat) (p : Fin n→Pose)
    (hw : 4 ≤ S.w) (hh : S.h=3) (ha : T.a=1) (hb : T.b=1)
    (area : S.occupiedCount=n)
    (bounds : ∀ i, (p i).x0+width S (p i) ≤ n ∧ (p i).y0+height S (p i) ≤ n)
    (cover : ∀ x y, x < n → y < n → ∃ i, placedOcc S (p i) x y)
    (disj : ∀ i j, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y) : False := by
  have harea := T.area
  have hn : n=3*S.w-1 := by rw [hh,ha,hb,Nat.mul_one,Nat.mul_comm] at harea; omega
  let P : CornerThree.Packing n S.w :=
    { r := fun i => T.singleBox (p i)
      hw := by
        intro i
        cases hs : (p i).swap
        · left; simp [TNotch.singleBox,width,height,hs,hh]
        · right; simp [TNotch.singleBox,width,height,hs,hh]
      fit := bounds
      marker := fun i => T.single_marker (p i) ha hb
      corner := fun i => T.single_corner (p i) ha hb
      disj := by
        intro i j hij q hi hj
        exact disj i j hij q.1 q.2 ((T.single_occupied (p i) ha hb q.1 q.2).mp hi)
          ((T.single_occupied (p j) ha hb q.1 q.2).mp hj)
      cover := by
        intro q hx hy
        obtain ⟨i,hi⟩ := cover q.1 q.2 hx hy
        exact ⟨i,(T.single_occupied (p i) ha hb q.1 q.2).mpr hi⟩ }
  exact P.no_corner_three hw hn

end DenseStrips

-- Module: NotchTerminal

-- Append after prime-corner-pair-full-verified.lean and prime-notch-overlap-dims-verified.lean. Exact Lean4.19 replay exit0; standard axioms only.

namespace NotchBridge
open CornerPair
open RectSplit

structure Seam {α : Type} (F : Packing α) (B J Q : α) where
  hB : B∈F.ids
  hJ : J∈F.ids
  hQ : Q∈F.ids
  neBJ : B≠J
  neBQ : B≠Q
  neJQ : J≠Q
  eBQ : Strips.Edge (F := F) B Q
  eJQ : Strips.Edge (F := F) J Q
  bxq : F.x0 B < F.x0 Q
  qxb : F.x0 Q < F.x1 B
  adj : F.x1 B = F.x0 J
  jxq : F.x0 J < F.x1 Q
  qxj : F.x1 Q < F.x1 J
  bottomB : F.y0 B=0
  bottomJ : F.y0 J=0
  qpos : 0 < F.y0 Q
  qyb : F.y0 Q < F.y1 B
  byj : F.y1 B ≤ F.y1 J
  jyq : F.y1 J < F.y1 Q

namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F) (S : Strips F)

theorem notch_width_le_f {i : α} (hi : i∈F.ids) : w (N.holes i) ≤ F.f := by
  let r := N.holes i
  have hg := N.good i hi
  change Good r at hg
  have hm : Missing F i r.x0 r.y0 := (N.exactMem i hi _ _).mp (by change mem r r.x0 r.y0; unfold Good at hg; unfold mem; omega)
  let xs := seg r.x0 r.x1
  have hcount := F.rowBudget i hi r.y0 hm.1.2.1 hm.1.2.2 xs (seg_nd _ _) (by
    intro x hx
    have hx' := (seg_mem _ _ _).mp hx
    have hm' : Missing F i x r.y0 := (N.exactMem i hi _ _).mp (by change mem r x r.y0; unfold Good at hg; unfold mem; omega)
    exact ⟨hm'.1.1.1,hm'.1.1.2,hm'.2⟩)
  rw [seg_length] at hcount
  exact hcount

theorem bottom_sep {i j : α} (hi : i∈F.ids) (hj : j∈F.ids)
    (ne : i≠j) (hyi : F.y0 i=0) (hyj : F.y0 j=0) :
    F.x1 i ≤ F.x0 j ∨ F.x1 j ≤ F.x0 i := by
  have hwi := F.wide i hi
  have hwj := F.wide j hj
  by_cases h : F.x1 i ≤ F.x0 j
  · exact Or.inl h
  · by_cases h' : F.x1 j ≤ F.x0 i
    · exact Or.inr h'
    · have hx : InX F i (max (F.x0 i) (F.x0 j)) := by unfold InX; omega
      have hx' : InX F j (max (F.x0 i) (F.x0 j)) := by unfold InX; omega
      have hc := col_overlap F i j hi hj ne _ hx hx'
      omega

include N S in
theorem bottom_seam {B : α} (hB : B∈F.ids) (bottomB : F.y0 B=0)
    (least : ∀ i∈F.ids, F.y0 i=0 → F.y1 B ≤ F.y1 i)
    (rightB : S.right B = true) : ∃ J Q, Seam F B J Q := by
  let r := N.holes B
  have hg := N.good B hB
  change Good r at hg
  have hm : Missing F B r.x0 r.y0 := (N.exactMem B hB _ _).mp (by change mem r r.x0 r.y0; unfold Good at hg; unfold mem; omega)
  have hFB := F.boxWithin B hB
  obtain ⟨Q,hQ,hoQ⟩ := F.cover r.x0 r.y0 (by have h:=hm.1.1.2;omega) (by have h:=hm.1.2.2;omega)
  have eBQ : Strips.Edge (F := F) B Q := ⟨r.x0,r.y0,hm,hoQ⟩
  have neBQ := Strips.edge_ne eBQ
  have hQbox := F.inside Q hQ r.x0 r.y0 hoQ
  have hpq : BoxMem F Q r.x0 r.y0 := ⟨⟨hQbox.1,hQbox.2.1⟩,hQbox.2.2⟩
  have hOX := S.miss_outX hB hQ neBQ hm hpq
  have hOY := S.miss_outY hB hQ neBQ hm hpq
  have aboveB : S.above B=true := by
    cases he : S.above B
    · simp [Strips.OutY,he,YLT] at hOY; omega
    · rfl
  simp [Strips.OutX,rightB,XLT] at hOX
  simp [Strips.OutY,aboveB,YLT] at hOY
  have bxq := hOX.1
  have qpos : 0 < F.y0 Q := by omega
  have qxb : F.x0 Q < F.x1 B := by have hx := hm.1.1.2; omega
  have qyb : F.y0 Q < F.y1 B := by have hx := hm.1.2.2; omega
  have hFQ := F.boxWithin Q hQ
  obtain ⟨J,hJ,hoJ⟩ := F.cover (F.x1 B) 0 (by omega) F.positive.2
  have hJbox := F.inside J hJ (F.x1 B) 0 hoJ
  have bottomJ : F.y0 J=0 := by omega
  have neBJ : B≠J := by intro he; subst J; omega
  have neJQ : J≠Q := by intro he; subst J; omega
  have sep := bottom_sep hB hJ neBJ bottomB bottomJ
  have adj : F.x1 B=F.x0 J := by omega
  have byj := least J hJ bottomJ
  have jxq : F.x0 J < F.x1 Q := by omega
  have hQJbox : BoxMem F Q (F.x1 B) (F.y1 B-1) := by
    unfold BoxMem InX InY
    omega
  have hJJbox : BoxMem F J (F.x1 B) (F.y1 B-1) := by
    unfold BoxMem InX InY
    omega
  have ord := Strips.both_axes_order hJ hQ neJQ hJJbox hQJbox
  have qxj : F.x1 Q < F.x1 J := by
    have h := ord.1
    unfold XLT at h
    omega
  have jyq : F.y1 J < F.y1 Q := by
    have h := ord.2
    unfold YLT at h
    omega
  clear ord
  have eJQ : Strips.Edge (F := F) J Q := by
    by_cases rev : Strips.Edge (F := F) Q B
    · have hocc : F.occ Q (F.x1 B) (F.y1 B-1) := by
        by_cases he : F.occ Q (F.x1 B) (F.y1 B-1)
        · exact he
        · have hwrong := S.edge_missing_iff hQ hB rev ⟨hQJbox,he⟩
          have hb := F.inside B hB _ _ hwrong
          omega
      exact ⟨_,_,⟨hJJbox, F.disjoint Q hQ J hJ (Ne.symm neJQ) _ _ hocc⟩,hocc⟩
    · have hwidth := (N.nonrecip_dims S hB hQ eBQ rev).1
      have hbudget := N.notch_width_le_f hB
      have hover : F.x1 B - F.x0 Q ≤ F.f := by
        simp [inter,w] at hwidth hbudget
        omega
      have hQwide := (F.wide Q hQ).1
      have huge : F.f < F.x1 Q-F.x1 B := by omega
      let xs := seg (F.x1 B) (F.x1 Q)
      by_cases he : ∃ x∈xs, F.occ Q x (F.y1 B-1)
      · obtain ⟨x,hx,hocc⟩ := he
        have hxx := (seg_mem _ _ _).mp hx
        have hjbox : BoxMem F J x (F.y1 B-1) := by unfold BoxMem InX InY; omega
        exact ⟨x,_,⟨hjbox,F.disjoint Q hQ J hJ (Ne.symm neJQ) _ _ hocc⟩,hocc⟩
      · have hcount := F.rowBudget Q hQ (F.y1 B-1) hQJbox.2.1 hQJbox.2.2 xs (seg_nd _ _) (by
          intro x hx
          have hxx := (seg_mem _ _ _).mp hx
          exact ⟨by omega,hxx.2,fun ho => he ⟨x,hx,ho⟩⟩)
        rw [seg_length] at hcount
        omega
  exact ⟨J,Q,⟨hB,hJ,hQ,neBJ,neBQ,neJQ,eBQ,eJQ,bxq,qxb,adj,jxq,qxj,bottomB,bottomJ,qpos,qyb,byj,jyq⟩⟩

end Notches
end NotchBridge

-- Append after CornerPair, NotchBridge, seam, NotchSeamCases. Entire source replayed Lean 4.19, standard axioms only.

namespace CornerPair
theorem map_nd_local {α β : Type} {xs : List α} (nd : xs.Nodup) (f : α→β)
    (inj : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hn := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2 (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    exact hn.1 ((inj x (by simp [hx]) a (by simp) he) ▸ hx)

namespace Packing
variable {α : Type} (F : Packing α)

def fx (x : Nat) : Nat := F.bw-1-x
theorem fx_lt (x : Nat) (hx : x < F.bw) : F.fx x < F.bw := by unfold fx; omega
theorem fx_inv (x : Nat) (hx : x < F.bw) : F.fx (F.fx x)=x := by unfold fx; omega
theorem fx_inj (x y : Nat) (hx : x < F.bw) (hy : y < F.bw) (he : F.fx x=F.fx y) : x=y := by
  unfold fx at he; omega

def reflectX : Packing α :=
  { ids := F.ids
    bw := F.bw
    bh := F.bh
    f := F.f
    x0 := fun i => F.bw-F.x1 i
    x1 := fun i => F.bw-F.x0 i
    y0 := F.y0
    y1 := F.y1
    occ := fun i x y => x < F.bw ∧ F.occ i (F.fx x) y
    positive := F.positive
    boxWithin := by
      intro i hi
      have hh := F.boxWithin i hi
      omega
    wide := by
      intro i hi
      have hh := F.boxWithin i hi
      have hw := F.wide i hi
      change 2*F.f < (F.bw-F.x0 i)-(F.bw-F.x1 i) ∧ 2*F.f < F.y1 i-F.y0 i
      omega
    inside := by
      intro i hi x y ho
      have hb := F.boxWithin i hi
      have hw := F.wide i hi
      have hx := ho.1
      have hh := F.inside i hi (F.fx x) y ho.2
      unfold fx at hh
      omega
    cover := by
      intro x y hx hy
      obtain ⟨i,hi,ho⟩ := F.cover (F.fx x) y (F.fx_lt x hx) hy
      exact ⟨i,hi,hx,ho⟩
    disjoint := by
      intro i hi j hj ne x y h1 h2
      exact F.disjoint i hi j hj ne _ _ h1.2 h2.2
    rowBudget := by
      intro i hi y hy0 hy1 xs nd hs
      have hf := F.boxWithin i hi
      have hw := F.wide i hi
      have hx : ∀ x∈xs, x < F.bw := by
        intro x h
        have he := (hs x h).2.1
        omega
      have newND := map_nd_local nd F.fx (fun x hx' y hy' he => F.fx_inj x y (hx x hx') (hx y hy') he)
      have hcount := F.rowBudget i hi y hy0 hy1 (xs.map F.fx) newND (by
        intro z hz
        obtain ⟨x,hxm,rfl⟩ := List.mem_map.mp hz
        have hh := hs x hxm
        have hxb := hx x hxm
        refine ⟨?_,?_,?_⟩
        · unfold fx; omega
        · unfold fx; omega
        · intro he
          exact hh.2.2 ⟨hxb,he⟩)
      simpa using hcount
    colBudget := by
      intro i hi x hx0 hx1 ys nd hs
      have hf := F.boxWithin i hi
      have hw := F.wide i hi
      have hxb : x < F.bw := by omega
      apply F.colBudget i hi (F.fx x) (by unfold fx; omega) (by unfold fx; omega) ys nd
      intro y hy
      have hh := hs y hy
      exact ⟨hh.1,hh.2.1,fun he => hh.2.2 ⟨hxb,he⟩⟩ }

theorem reflect_boxMem {i : α} (hi : i∈F.ids) {x y : Nat} (hx : x < F.bw) :
    BoxMem F.reflectX i x y ↔ BoxMem F i (F.fx x) y := by
  have hf := F.boxWithin i hi
  have hw := F.wide i hi
  simp [reflectX,BoxMem,InX,InY,fx]
  omega

theorem reflect_xvalid {i : α} (hi : i∈F.ids) {x y : Nat} (hp : BoxMem F.reflectX i x y) :
    x < F.bw := by
  have hh := hp.1.2
  change x < F.bw-F.x0 i at hh
  omega

theorem reflect_width (i : α) (hi : i∈F.ids) :
    F.reflectX.x1 i-F.reflectX.x0 i=F.x1 i-F.x0 i := by
  have hf := F.boxWithin i hi
  have hw := F.wide i hi
  change (F.bw-F.x0 i)-(F.bw-F.x1 i)=F.x1 i-F.x0 i
  omega

theorem reflect_missing {i : α} (hi : i∈F.ids) {x y : Nat} (hx : x < F.bw) :
    Missing F.reflectX i x y ↔ Missing F i (F.fx x) y := by
  unfold Missing
  rw [F.reflect_boxMem hi hx]
  simp [reflectX,hx]

end Packing

namespace Strips
variable {α : Type} {F : Packing α} (S : Strips F)

def reflectX : Strips F.reflectX :=
  { right := fun i => !S.right i
    above := S.above
    fullX := by
      intro i hi x y hp hs
      have hxb := F.reflect_xvalid hi hp
      have hp' := (F.reflect_boxMem hi hxb).mp hp
      have hF := F.boxWithin i hi
      have hS := S.fullX i hi (F.fx x) y hp'
      refine ⟨hxb,hS ?_⟩
      cases he : S.right i <;> simp [he,Packing.reflectX,Packing.fx] at hs ⊢ <;> omega
    fullY := by
      intro i hi x y hp hs
      have hxb := F.reflect_xvalid hi hp
      have hp' := (F.reflect_boxMem hi hxb).mp hp
      exact ⟨hxb,S.fullY i hi (F.fx x) y hp' hs⟩ }

end Strips
end CornerPair

namespace NotchBridge
open CornerPair RectSplit

def reflectRect (n : Nat) (r : Rect) : Rect := ⟨n-r.x1,n-r.x0,r.y0,r.y1⟩

theorem reflectRect_good {n : Nat} {r : Rect} (hr : Good r) (hf : r.x1 ≤ n) :
    Good (reflectRect n r) := by
  unfold Good at hr
  simp [Good,reflectRect]
  omega

theorem reflectRect_mem {n : Nat} {r : Rect} (hr : Good r) (hf : r.x1 ≤ n)
    {x y : Nat} (hx : x < n) : mem (reflectRect n r) x y ↔ mem r (n-1-x) y := by
  unfold Good at hr
  simp [mem,reflectRect]
  omega

namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F)

theorem hole_box_sub {i : α} (hi : i∈F.ids) : sub (N.holes i) (box F i) := by
  intro x y hp
  have hh := ((N.exactMem i hi x y).mp hp).1
  exact ⟨hh.1.1,hh.1.2,hh.2.1,hh.2.2⟩

theorem hole_xwithin {i : α} (hi : i∈F.ids) : (N.holes i).x1 ≤ F.bw := by
  have hh := sub_bounds (N.good i hi) (N.hole_box_sub hi)
  have hf := F.boxWithin i hi
  simp [box] at hh
  omega

def reflectX : Notches F.reflectX :=
  { holes := fun i => reflectRect F.bw (N.holes i)
    good := by
      intro i hi
      exact reflectRect_good (N.good i hi) (N.hole_xwithin hi)
    exactMem := by
      intro i hi x y
      by_cases hx : x < F.bw
      · rw [reflectRect_mem (N.good i hi) (N.hole_xwithin hi) hx,
          N.exactMem i hi, F.reflect_missing hi hx]
        rfl
      · constructor
        · intro e
          simp [mem,reflectRect] at e
          omega
        · intro e
          exact False.elim (hx (F.reflect_xvalid hi e.1)) }

theorem reflect_hole_width {i : α} (hi : i∈F.ids) :
    w (N.reflectX.holes i)=w (N.holes i) := by
  have hf := N.hole_xwithin hi
  have hg := N.good i hi
  unfold Good at hg
  simp [reflectX,reflectRect,w]
  omega
theorem reflect_hole_height (i : α) : h (N.reflectX.holes i)=h (N.holes i) := rfl

end Notches
end NotchBridge

namespace NotchBridge
open CornerPair RectSplit NotchSeamCases
namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F) (S : Strips F)

theorem seam_dims {B J Q : α} (D : Seam F B J Q) :
    w (inter F B Q)=F.x1 B-F.x0 Q ∧
    h (inter F B Q)=F.y1 B-F.y0 Q ∧
    w (inter F J Q)=F.x1 Q-F.x1 B ∧
    h (inter F J Q)=F.y1 J-F.y0 Q := by
  have b1 := D.bxq
  have b2 := D.qxb
  have b3 := D.adj
  have b4 := D.jxq
  have b5 := D.qxj
  have b6 := D.bottomB
  have b7 := D.bottomJ
  have b8 := D.qpos
  have b9 := D.qyb
  have b10 := D.byj
  have b11 := D.jyq
  simp [inter,w,h]
  omega

include S in
theorem seam_one_direct {B J Q : α} (D : Seam F B J Q) :
    OneDirect (w (N.holes B)) (h (N.holes B)) (w (N.holes J)) (h (N.holes J))
      (w (N.holes Q)) (h (N.holes Q))
      (F.x1 B-F.x0 Q) (F.x1 Q-F.x1 B) (F.y1 B-F.y0 Q) (F.y1 J-F.y0 Q) := by
  have hd := seam_dims D
  by_cases revB : Strips.Edge (F := F) Q B
  · have revJ : ¬Strips.Edge (F := F) Q J := by
      intro e
      exact D.neBJ (S.unique_successor D.hQ D.hB D.hJ revB e)
    have hB := N.mutual_dims S D.hB D.hQ D.eBQ revB
    have hJ := N.nonrecip_dims S D.hJ D.hQ D.eJQ revJ
    rw [hd.1,hd.2.1] at hB
    rw [hd.2.2.1,hd.2.2.2] at hJ
    exact Or.inr ⟨hB,hJ⟩
  · have hB := N.nonrecip_dims S D.hB D.hQ D.eBQ revB
    rw [hd.1,hd.2.1] at hB
    by_cases revJ : Strips.Edge (F := F) Q J
    · have hJ := N.mutual_dims S D.hJ D.hQ D.eJQ revJ
      rw [hd.2.2.1,hd.2.2.2] at hJ
      exact Or.inl ⟨hB,Or.inr hJ⟩
    · have hJ := N.nonrecip_dims S D.hJ D.hQ D.eJQ revJ
      rw [hd.2.2.1,hd.2.2.2] at hJ
      exact Or.inl ⟨hB,Or.inl hJ⟩

end Notches
end NotchBridge

namespace NotchBridge
open CornerPair RectSplit NotchSeamCases
namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F) (S : Strips F)

def Summary (B J Q : α) (l r h0 : Nat) : Prop :=
  F.x1 Q-F.x0 Q=l+r ∧
  F.y1 B-F.y0 B ≤ F.y1 J-F.y0 J ∧
  OneDirect (w (N.holes B)) (h (N.holes B)) (w (N.holes J)) (h (N.holes J))
    (w (N.holes Q)) (h (N.holes Q)) l r h0
    (h0+((F.y1 J-F.y0 J)-(F.y1 B-F.y0 B)))

include S in
theorem seam_summary {B J Q : α} (D : Seam F B J Q) :
    ∃ l r h0, N.Summary B J Q l r h0 := by
  let l := F.x1 B-F.x0 Q
  let r := F.x1 Q-F.x1 B
  let h0 := F.y1 B-F.y0 Q
  have b2 := D.qxb
  have b3 := D.adj
  have b4 := D.jxq
  have b6 := D.bottomB
  have b7 := D.bottomJ
  have b9 := D.qyb
  have b10 := D.byj
  have hcase := N.seam_one_direct S D
  have he : F.y1 J-F.y0 Q=h0+((F.y1 J-F.y0 J)-(F.y1 B-F.y0 B)) := by dsimp [h0]; omega
  rw [he] at hcase
  refine ⟨l,r,h0,?_⟩
  unfold Summary
  exact ⟨by dsimp [l,r];omega,by omega,hcase⟩

include S in
theorem bottom_seam_either {B : α} (hB : B∈F.ids) (bottomB : F.y0 B=0)
    (least : ∀ i∈F.ids, F.y0 i=0 → F.y1 B ≤ F.y1 i) :
    ∃ J∈F.ids, ∃ Q∈F.ids, ∃ l r h0, N.Summary B J Q l r h0 := by
  by_cases hr : S.right B=true
  · obtain ⟨J,Q,D⟩ := N.bottom_seam S hB bottomB least hr
    exact ⟨J,D.hJ,Q,D.hQ,N.seam_summary S D⟩
  · have hrr : S.reflectX.right B=true := by
      cases e : S.right B <;> simp [Strips.reflectX,e] at hr ⊢
    have hB' : B∈F.reflectX.ids := hB
    have bottomB' : F.reflectX.y0 B=0 := bottomB
    have least' : ∀ i∈F.reflectX.ids, F.reflectX.y0 i=0 → F.reflectX.y1 B ≤ F.reflectX.y1 i := least
    obtain ⟨J,Q,D⟩ := N.reflectX.bottom_seam S.reflectX hB' bottomB' least' hrr
    have hJ : J∈F.ids := D.hJ
    have hQ : Q∈F.ids := D.hQ
    obtain ⟨l,r,h0,hd⟩ := N.reflectX.seam_summary S.reflectX D
    refine ⟨J,hJ,Q,hQ,l,r,h0,?_⟩
    unfold Summary at hd ⊢
    rw [F.reflect_width Q hQ,
      N.reflect_hole_width hB,N.reflect_hole_width hJ,N.reflect_hole_width hQ,
      N.reflect_hole_height B,N.reflect_hole_height J,N.reflect_hole_height Q] at hd
    exact hd

end Notches
end NotchBridge

-- Append after NotchArithmetic and all seam/reflection sources. Replay via imports NotchBridge, NotchSeamCases, NotchArithmetic passed Lean4.19, standard axioms only.

namespace NotchBridge
open CornerPair RectSplit NotchSeamCases
namespace Notches
variable {α : Type} {F : Packing α} (N : Notches F) (S : Strips F)

include S in
theorem notch_terminal {B : α} (W H a b n : Nat)
    (apos : 0 < a) (bpos : 0 < b)
    (amax : a ≤ F.f) (bmax : b ≤ F.f) (dense : 2*F.f < H) (tall : H < W)
    (wsmall : W < n) (area : n=W*H-a*b) (odd : n%2=1)
    (primeDiv : ∀ q, q∣n → q=1∨q=n)
    (dims : ∀ i∈F.ids,
      ((F.x1 i-F.x0 i=W ∧ F.y1 i-F.y0 i=H ∧ w (N.holes i)=a ∧ h (N.holes i)=b) ∨
       (F.x1 i-F.x0 i=H ∧ F.y1 i-F.y0 i=W ∧ w (N.holes i)=b ∧ h (N.holes i)=a)))
    (hB : B∈F.ids) (bottomB : F.y0 B=0) (hheightB : F.y1 B-F.y0 B=H)
    (least : ∀ i∈F.ids, F.y0 i=0 → F.y1 B ≤ F.y1 i) :
    H=3 ∧ F.f=1 ∧ a=1 ∧ b=1 := by
  have hBa : w (N.holes B)=a := by have hh := dims B hB; omega
  have hBb : h (N.holes B)=b := by have hh := dims B hB; omega
  obtain ⟨J,hJ,Q,hQ,l,r,h0,hs⟩ := N.bottom_seam_either S hB bottomB least
  let wq := F.x1 Q-F.x0 Q
  let qa := w (N.holes Q)
  let qb := h (N.holes Q)
  have dw := dims Q hQ
  have hQorientation : (wq=W ∧ qa=a ∧ qb=b) ∨ (wq=H ∧ qa=b ∧ qb=a) := by
    dsimp [wq,qa,qb]
    omega
  have hQw : wq=W∨wq=H := by omega
  have wmin : H ≤ wq := by omega
  have wsmall' : wq < n := by omega
  have hqa : (qa=a ∧ qb=b) ∨ (qa=b ∧ qb=a) := by omega
  have hsum : wq=l+r := hs.1
  have hcase := hs.2.2
  rw [hBa,hBb,hheightB] at hcase
  change OneDirect a b (w (N.holes J)) (h (N.holes J)) qa qb l r h0
    (h0+(F.y1 J-F.y0 J-H)) at hcase
  rcases dims J hJ with ⟨hJw,hJh,hJa,hJb⟩ | ⟨hJw,hJh,hJa,hJb⟩
  · rw [hJa,hJb,hJh,Nat.sub_self,Nat.add_zero] at hcase
    have ha := NotchSeamCases.short_area a b qa qb wq l r h0 apos bpos hqa hsum hcase
    have hfin := NotchArithmetic.short_notch_terminal_prime_bounds a b F.f H W wq h0 n
      apos bpos amax bmax dense wmin hQw wsmall' area primeDiv ha
    exact ⟨hfin.2.1,hfin.2.2.1,hfin.2.2.2.1,hfin.2.2.2.2⟩
  · rw [hJa,hJb,hJh] at hcase
    have ht := NotchSeamCases.tall_cases a b F.f W H wq qa qb l r h0
      apos bpos amax bmax dense tall wmin hsum hQorientation hcase
    exact False.elim (NotchArithmetic.no_tall_notch_bounds a b W H n F.f wq l r h0
      apos bpos amax bmax dense tall wmin hsum area odd ht)
end Notches
end NotchBridge


-- Module: DenseFinal

namespace DenseStrips

theorem finRange_member {n : Nat} (i : Fin n) : i∈List.finRange n := by
  have h : i.val < (List.finRange n).length := by simpa using i.isLt
  have hm := List.getElem_mem (l:=List.finRange n) h
  have he : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  rw [he] at hm
  exact hm

theorem finRange_nd (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,map_nd ih Fin.succ (by intro u v h; exact Fin.succ_inj.mp h)⟩
    intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero i he

-- Complete ordered-dimension dense prime-square exclusion. This is the
-- actual D4 model: finite mask of area n, n placements, exact covering and
-- disjointness, bbox inside the n by n board. Line deficits are exact upper
-- bounds in Shape; no connectivity hypothesis is needed here.
theorem no_dense_prime_square_ordered (S : Shape) (n : Nat) (p : Fin n→Pose)
    (area : S.occupiedCount=n)
    (primeDiv : ∀ d, d∣n → d=1 ∨ d=n)
    (odd : n%2=1)
    (ordered : S.h ≤ S.w)
    (small : 1 < S.w ∧ S.w < n ∧ 1 < S.h ∧ S.h < n)
    (bounds : ∀ i, (p i).x0+width S (p i) ≤ n ∧ (p i).y0+height S (p i) ≤ n)
    (cover : ∀ x y, x < n → y < n → ∃ i, placedOcc S (p i) x y)
    (disj : ∀ i j, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y) :
    False := by
  classical
  let ids := List.finRange n
  have positive : 0 < n ∧ 0 < n := by omega
  have bounds' : ∀ i∈ids, (p i).x0+width S (p i) ≤ n ∧ (p i).y0+height S (p i) ≤ n :=
    fun i _ => bounds i
  have cover' : ∀ x y, x < n → y < n → ∃ i∈ids, placedOcc S (p i) x y := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := cover x y hx hy
    exact ⟨i,finRange_member i,hi⟩
  have disj' : ∀ i∈ids, ∀ j∈ids, i≠j → ∀ x y,
      placedOcc S (p i) x y → ¬placedOcc S (p j) x y :=
    fun i _ j _ => disj i j
  have nd : ids.Nodup := finRange_nd n
  have odd' : ids.length%2=1 := by simpa [ids] using odd
  let D := d4Packing S ids p n n positive bounds' cover' disj'
  let F := toCornerPacking D
  have tall : S.h < S.w := by
    apply Classical.byContradiction
    intro hn
    have he : S.h=S.w := by omega
    have uniform : ∀ i∈D.ids, D.y0 i=0 → D.x1 i-D.x0 i=S.w := by
      intro i hi hb
      change (p i).x0+width S (p i)-(p i).x0=S.w
      cases hs : (p i).swap <;> simp [width,hs,he] <;> omega
    have hv : S.w∣n := bottom_uniform_dvd D S.w uniform
    have h := primeDiv S.w hv
    omega
  obtain ⟨lx,hx,ly,hy,hltx,hlty,hhx,hhy,cx,cy,hm⟩ :=
    prime_template_corner_rect S ids p n n positive bounds' cover' disj' primeDiv small nd odd'
  let T : TNotch S := ⟨lx,hx,ly,hy,hltx,hlty,hhx,hhy,cx,cy,hm⟩
  let N : NotchBridge.Notches F := T.notches ids p n n positive bounds' cover' disj'
  obtain ⟨bx,byy,sx,sy⟩ := prime_two_strips S ids p n n positive bounds' cover' disj' primeDiv small
  let C : CornerPair.Strips F := cornerStripsFromTemplate S ids p n n positive bounds' cover' disj' bx byy sx sy
  obtain ⟨⟨B,hB,bottomB,swapB⟩,⟨J,hJ,bottomJ,swapJ⟩⟩ :=
    both_bottom_orientations S ids p n n positive bounds' cover' disj' primeDiv small
  have hheightB : F.y1 B-F.y0 B=S.h := by
    change (p B).y0+height S (p B)-(p B).y0=S.h
    simp [height,swapB] <;> omega
  have least : ∀ i∈F.ids, F.y0 i=0 → F.y1 B ≤ F.y1 i := by
    intro i hi hb
    change (p i).y0=0 at hb
    change (p B).y0+height S (p B) ≤ (p i).y0+height S (p i)
    cases hs : (p i).swap <;> simp [bottomB,hb,height,swapB,hs] <;> omega
  have dims : ∀ i∈F.ids,
      (F.x1 i-F.x0 i=S.w ∧ F.y1 i-F.y0 i=S.h ∧ RectSplit.w (N.holes i)=T.a ∧ RectSplit.h (N.holes i)=T.b) ∨
      (F.x1 i-F.x0 i=S.h ∧ F.y1 i-F.y0 i=S.w ∧ RectSplit.w (N.holes i)=T.b ∧ RectSplit.h (N.holes i)=T.a) := by
    intro i hi
    change ((p i).x0+width S (p i)-(p i).x0=S.w ∧ (p i).y0+height S (p i)-(p i).y0=S.h ∧
      RectSplit.w (T.rect (p i))=T.a ∧ RectSplit.h (T.rect (p i))=T.b) ∨
      ((p i).x0+width S (p i)-(p i).x0=S.h ∧ (p i).y0+height S (p i)-(p i).y0=S.w ∧
        RectSplit.w (T.rect (p i))=T.b ∧ RectSplit.h (T.rect (p i))=T.a)
    cases hs : (p i).swap
    · left
      have hr := T.rect_dims_false (p i) hs
      exact ⟨by simp [width,hs] <;> omega,by simp [height,hs] <;> omega,hr.1,hr.2⟩
    · right
      have hr := T.rect_dims_true (p i) hs
      exact ⟨by simp [width,hs] <;> omega,by simp [height,hs] <;> omega,hr.1,hr.2⟩
  have narea : n=S.w*S.h-T.a*T.b := area.symm.trans T.area
  have posAB := T.pos
  have maxAB := T.le_f
  have terminal := N.notch_terminal C S.w S.h T.a T.b n posAB.1 posAB.2
    maxAB.1 maxAB.2 S.wide.2 tall small.2.1 narea odd primeDiv dims hB bottomB hheightB least
  obtain ⟨hH,hF,hA,hB'⟩ := terminal
  have hw4 : 4 ≤ S.w := by omega
  exact no_single_three S T n p hw4 hH hA hB' area bounds cover disj

end DenseStrips

-- Module: DenseUnordered

namespace DenseStrips

def transposeShape (S : Shape) : Shape where
  w := S.h
  h := S.w
  f := S.f
  occ := fun x y => S.occ y x
  wide := ⟨S.wide.2,S.wide.1⟩
  missing := by
    obtain ⟨x,y,hx,hy,hn⟩ := S.missing
    exact ⟨y,x,hy,hx,hn⟩
  rowBudget := S.colBudget
  colBudget := S.rowBudget

def transposePose (p : Pose) : Pose := {p with swap := !p.swap}

theorem transpose_width (S : Shape) (p : Pose) :
    width (transposeShape S) (transposePose p)=width S p := by
  rcases p with ⟨x,y,s,fx,fy⟩
  cases s <;> rfl

theorem transpose_height (S : Shape) (p : Pose) :
    height (transposeShape S) (transposePose p)=height S p := by
  rcases p with ⟨x,y,s,fx,fy⟩
  cases s <;> rfl

theorem transpose_placed (S : Shape) (p : Pose) (x y : Nat) :
    placedOcc (transposeShape S) (transposePose p) x y ↔ placedOcc S p x y := by
  rcases p with ⟨px,py,s,fx,fy⟩
  cases s <;> rfl

noncomputable def occupiedList (S : Shape) : List (Nat×Nat) :=
  (gridCells 0 S.w 0 S.h).filter (occBool S)

theorem occupiedList_mem (S : Shape) (p : Nat×Nat) :
    p∈occupiedList S ↔ p.1 < S.w ∧ p.2 < S.h ∧ S.occ p.1 p.2 := by
  unfold occupiedList
  rw [List.mem_filter,grid_mem,occBool_true]
  simp [and_assoc]

theorem transpose_count (S : Shape) :
    (transposeShape S).occupiedCount=S.occupiedCount := by
  classical
  let A := occupiedList S
  let B := occupiedList (transposeShape S)
  have ndA : A.Nodup := (grid_nodup 0 S.w 0 S.h).filter _
  have ndB : B.Nodup := (grid_nodup 0 S.h 0 S.w).filter _
  have ndMap : (A.map Prod.swap).Nodup := map_nd ndA Prod.swap (by
    intro u v h
    have hh := congrArg Prod.swap h
    exact hh)
  have hm : ∀ q, q∈A.map Prod.swap ↔ q∈B := by
    intro q
    constructor
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have hh := (occupiedList_mem S r).mp hr
      exact (occupiedList_mem (transposeShape S) r.swap).mpr ⟨hh.2.1,hh.1,hh.2.2⟩
    · intro h
      have hh := (occupiedList_mem (transposeShape S) q).mp h
      exact List.mem_map.mpr ⟨q.swap,(occupiedList_mem S q.swap).mpr ⟨hh.2.1,hh.1,hh.2.2⟩,rfl⟩
  have heq : (A.map Prod.swap).length=B.length :=
    Nat.le_antisymm
      (CornerThree.length_le_of_cover _ _ ndMap (fun q h => (hm q).mp h))
      (CornerThree.length_le_of_cover _ _ ndB (fun q h => (hm q).mpr h))
  rw [List.length_map] at heq
  exact heq.symm

-- Fully un-ordered version: no choice of bbox axes is required.
theorem no_dense_prime_square (S : Shape) (n : Nat) (p : Fin n→Pose)
    (area : S.occupiedCount=n)
    (primeDiv : ∀ d, d∣n → d=1 ∨ d=n)
    (odd : n%2=1)
    (small : 1 < S.w ∧ S.w < n ∧ 1 < S.h ∧ S.h < n)
    (bounds : ∀ i, (p i).x0+width S (p i) ≤ n ∧ (p i).y0+height S (p i) ≤ n)
    (cover : ∀ x y, x < n → y < n → ∃ i, placedOcc S (p i) x y)
    (disj : ∀ i j, i≠j → ∀ x y, placedOcc S (p i) x y → ¬placedOcc S (p j) x y) :
    False := by
  by_cases h : S.h ≤ S.w
  · exact no_dense_prime_square_ordered S n p area primeDiv odd h small bounds cover disj
  · apply no_dense_prime_square_ordered (transposeShape S) n (fun i=>transposePose (p i))
    · exact (transpose_count S).trans area
    · exact primeDiv
    · exact odd
    · change S.w ≤ S.h; omega
    · exact ⟨small.2.2.1,small.2.2.2,small.1,small.2.1⟩
    · intro i
      change (p i).x0+width (transposeShape S) (transposePose (p i)) ≤ n ∧
        (p i).y0+height (transposeShape S) (transposePose (p i)) ≤ n
      rw [transpose_width,transpose_height]
      exact bounds i
    · intro x y hx hy
      obtain ⟨i,hi⟩ := cover x y hx hy
      exact ⟨i,(transpose_placed S (p i) x y).mpr hi⟩
    · intro i j ne x y hi hj
      exact disj i j ne x y ((transpose_placed S (p i) x y).mp hi) ((transpose_placed S (p j) x y).mp hj)

end DenseStrips

-- Module: AxisTransport

namespace DenseStrips

structure AxisMap where
  lo : Nat
  hi : Nat
  shift : Int
  flip : Bool

def AxisMap.width (A : AxisMap) : Nat := A.hi-A.lo
def AxisMap.originI (A : AxisMap) : Int :=
  if A.flip then A.shift-((A.hi:Int)-1) else A.shift+A.lo
def AxisMap.originN (A : AxisMap) : Nat := A.originI.toNat
def AxisMap.image (A : AxisMap) (u : Nat) : Int :=
  if A.flip then A.shift-((A.lo+u:Nat):Int) else A.shift+((A.lo+u:Nat):Int)

theorem axis_forward (A : AxisMap) (good : A.lo < A.hi) (origin : 0 ≤ A.originI) (u : Nat)
    (hu : u < A.width) :
    ((A.originN+reflect A.flip A.width u : Nat):Int)=A.image u := by
  rcases A with ⟨lo,hi,shift,flip⟩
  cases flip <;> simp [AxisMap.originN,AxisMap.originI,AxisMap.image,AxisMap.width,reflect] at * <;> omega

theorem axis_bounds (A : AxisMap) (n : Nat) (good : A.lo < A.hi)
    (loBoard : 0 ≤ A.image 0 ∧ A.image 0 < (n:Int))
    (hiBoard : 0 ≤ A.image (A.width-1) ∧ A.image (A.width-1) < (n:Int)) :
    0 ≤ A.originI ∧ A.originN+A.width ≤ n := by
  rcases A with ⟨lo,hi,shift,flip⟩
  cases flip <;> simp [AxisMap.originN,AxisMap.originI,AxisMap.image,AxisMap.width] at * <;> omega

theorem axis_preimage (A : AxisMap) (good : A.lo < A.hi) (origin : 0 ≤ A.originI)
    (x u : Nat) (hu : u < A.width) :
    (x:Int)=A.image u ↔
    A.originN ≤ x ∧ x < A.originN+A.width ∧ reflect A.flip A.width (x-A.originN)=u := by
  have he := axis_forward A good origin u hu
  constructor
  · intro h
    have hh : x=A.originN+reflect A.flip A.width u := by omega
    have hb := reflect_bounded A.flip A.width u hu
    refine ⟨by omega,by omega,?_⟩
    have h' : x-A.originN=reflect A.flip A.width u := by omega
    rw [h',reflect_inv _ _ _ hu]
  · intro hh
    have hsub : x-A.originN < A.width := by omega
    have h' := reflect_inv A.flip A.width (x-A.originN) hsub
    rw [hh.2.2] at h'
    omega

def axesPose (A B : AxisMap) (swap : Bool) : Pose :=
  ⟨A.originN,B.originN,swap,A.flip,B.flip⟩

theorem axes_placed_iff (S : Shape) (A B : AxisMap) (swap : Bool) (x y : Nat)
    (goodA : A.lo < A.hi) (goodB : B.lo < B.hi)
    (originA : 0 ≤ A.originI) (originB : 0 ≤ B.originI)
    (wA : A.width=(if swap then S.h else S.w))
    (wB : B.width=(if swap then S.w else S.h)) :
    placedOcc S (axesPose A B swap) x y ↔
    ∃ u v, u < S.w ∧ v < S.h ∧ S.occ u v ∧
      (x:Int)=A.image (if swap then v else u) ∧
      (y:Int)=B.image (if swap then u else v) := by
  let p := axesPose A B swap
  have pw : width S p=A.width := by simpa [p,axesPose,width] using wA.symm
  have ph : height S p=B.width := by simpa [p,axesPose,height] using wB.symm
  constructor
  · intro ho
    have hx := ho.1
    have hy := ho.2.1
    have xu := localX_bound S p x hx
    have yv := localY_bound S p y hy
    have huA : localX S p x < A.width := by rwa [pw] at xu
    have hvB : localY S p y < B.width := by rwa [ph] at yv
    have ax : (x:Int)=A.image (localX S p x) := by
      apply (axis_preimage A goodA originA x _ huA).mpr
      refine ⟨hx.1,?_,?_⟩
      · have hh := hx.2
        change x < A.originN+width S p at hh
        rwa [pw] at hh
      · change reflect A.flip A.width (x-A.originN)=reflect A.flip (width S p) (x-A.originN)
        rw [pw]
    have byeq : (y:Int)=B.image (localY S p y) := by
      apply (axis_preimage B goodB originB y _ hvB).mpr
      refine ⟨hy.1,?_,?_⟩
      · have hh := hy.2
        change y < B.originN+height S p at hh
        rwa [ph] at hh
      · change reflect B.flip B.width (y-B.originN)=reflect B.flip (height S p) (y-B.originN)
        rw [ph]
    cases hs : swap
    · exact ⟨localX S p x,localY S p y,
        by simpa [p,axesPose,width,hs] using xu,
        by simpa [p,axesPose,height,hs] using yv,
        by simpa [p,axesPose,hs] using ho.2.2,
        by simpa [hs] using ax,by simpa [hs] using byeq⟩
    · exact ⟨localY S p y,localX S p x,
        by simpa [p,axesPose,height,hs] using yv,
        by simpa [p,axesPose,width,hs] using xu,
        by simpa [p,axesPose,hs] using ho.2.2,
        by simpa [hs] using ax,by simpa [hs] using byeq⟩
  · rintro ⟨u,v,hu,hv,ho,ax,byeq⟩
    have huA : (if swap then v else u) < A.width := by cases hs : swap <;> simp [hs] at wA ⊢ <;> omega
    have hvB : (if swap then u else v) < B.width := by cases hs : swap <;> simp [hs] at wB ⊢ <;> omega
    have hx := (axis_preimage A goodA originA x _ huA).mp ax
    have hy := (axis_preimage B goodB originB y _ hvB).mp byeq
    have hxP : inPX S p x := ⟨hx.1,by change x < A.originN+width S p; rw [pw]; exact hx.2.1⟩
    have hyP : inPY S p y := ⟨hy.1,by change y < B.originN+height S p; rw [ph]; exact hy.2.1⟩
    have xu : localX S p x=(if swap then v else u) := by
      change reflect A.flip (width S p) (x-A.originN) = _
      rw [pw]
      exact hx.2.2
    have yv : localY S p y=(if swap then u else v) := by
      change reflect B.flip (height S p) (y-B.originN) = _
      rw [ph]
      exact hy.2.2
    refine ⟨hxP,hyP,?_⟩
    change (if swap then S.occ (localY S p y) (localX S p x) else S.occ (localX S p x) (localY S p y))
    rw [xu,yv]
    cases swap <;> exact ho

end DenseStrips

namespace DenseStrongLTS

open OMA.S_mo_487157
open DenseStrips

structure BoxData (piece : Finset Cell) where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  f : Nat
  dense : 2*f < x1-x0 ∧ 2*f < y1-y0
  inside : ∀ z∈piece, (x0:Int) ≤ z.1 ∧ z.1 < (x1:Int) ∧ (y0:Int) ≤ z.2 ∧ z.2 < (y1:Int)
  extX0 : ∃ z∈piece, z.1=(x0:Int)
  extX1 : ∃ z∈piece, z.1+1=(x1:Int)
  extY0 : ∃ z∈piece, z.2=(y0:Int)
  extY1 : ∃ z∈piece, z.2+1=(y1:Int)
  missing : ∃ x y : Nat, x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1 ∧ ((x:Int),(y:Int))∉piece
  rowDef : ∀ y : Nat, y0 ≤ y → y < y1 →
    ((Finset.Ico x0 x1).filter (fun x : Nat => ((x:Int),(y:Int))∉piece)).card ≤ f
  colDef : ∀ x : Nat, x0 ≤ x → x < x1 →
    ((Finset.Ico y0 y1).filter (fun y : Nat => ((x:Int),(y:Int))∉piece)).card ≤ f

def BoxData.toCell {piece : Finset Cell} (D : BoxData piece) (q : Nat×Nat) : Cell :=
  (((D.x0+q.1:Nat):Int),((D.y0+q.2:Nat):Int))

def BoxData.norm {piece : Finset Cell} (D : BoxData piece) (z : Cell) : Nat×Nat :=
  (z.1.toNat-D.x0,z.2.toNat-D.y0)

theorem BoxData.norm_spec {piece : Finset Cell} (D : BoxData piece) (z : Cell) (hz : z∈piece) :
    (D.norm z).1 < D.x1-D.x0 ∧ (D.norm z).2 < D.y1-D.y0 ∧ D.toCell (D.norm z)=z := by
  have h := D.inside z hz
  refine ⟨?_,?_,?_⟩
  · dsimp [BoxData.norm]; omega
  · dsimp [BoxData.norm]; omega
  · apply Prod.ext
    · dsimp [BoxData.toCell,BoxData.norm]; omega
    · dsimp [BoxData.toCell,BoxData.norm]; omega

theorem BoxData.toCell_injective {piece : Finset Cell} (D : BoxData piece) :
    Function.Injective D.toCell := by
  intro q r h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [BoxData.toCell] at h1 h2
  exact Prod.ext (by omega) (by omega)

noncomputable def BoxData.mask {piece : Finset Cell} (D : BoxData piece) : Shape where
  w := D.x1-D.x0
  h := D.y1-D.y0
  f := D.f
  occ := fun x y => D.toCell (x,y)∈piece
  wide := D.dense
  missing := by
    obtain ⟨x,y,hxl,hxh,hyl,hyh,hn⟩ := D.missing
    refine ⟨x-D.x0,y-D.y0,by omega,by omega,?_⟩
    have he : D.toCell (x-D.x0,y-D.y0)=((x:Int),(y:Int)) := by
      apply Prod.ext <;> dsimp [BoxData.toCell] <;> omega
    rwa [he]
  rowBudget := by
    intro y hy xs nd h
    let ys := xs.map (fun x => D.x0+x)
    have ndy : ys.Nodup := DenseStrips.map_nd nd _ (by intro x z he; omega)
    have sub : ys.toFinset ⊆ (Finset.Ico D.x0 D.x1).filter
        (fun x : Nat => ((x:Int),((D.y0+y:Nat):Int))∉piece) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have hh := h z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      exact hh.2
    have hc := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup ndy] at hc
    have hlen : ys.length=xs.length := by simp [ys]
    have hbound := D.rowDef (D.y0+y) (by omega) (by omega)
    omega
  colBudget := by
    intro x hx ys nd h
    let xs := ys.map (fun y => D.y0+y)
    have ndx : xs.Nodup := DenseStrips.map_nd nd _ (by intro y z he; omega)
    have sub : xs.toFinset ⊆ (Finset.Ico D.y0 D.y1).filter
        (fun y : Nat => (((D.x0+x:Nat):Int),(y:Int))∉piece) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      have hh := h z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      exact hh.2
    have hc := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup ndx] at hc
    have hlen : xs.length=ys.length := by simp [xs]
    have hbound := D.colDef (D.x0+x) (by omega) (by omega)
    omega

theorem BoxData.mask_area {piece : Finset Cell} (D : BoxData piece) :
    D.mask.occupiedCount=piece.card := by
  classical
  let ls := occupiedList D.mask
  let cells := ls.map D.toCell
  have nd : ls.Nodup := (grid_nodup 0 D.mask.w 0 D.mask.h).filter _
  have ndc : cells.Nodup := DenseStrips.map_nd nd D.toCell D.toCell_injective
  have heq : cells.toFinset=piece := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact (occupiedList_mem D.mask q).mp hq |>.2.2
    · intro hz
      have hn := D.norm_spec z hz
      have he := hn.2.2
      have ho : D.mask.occ (D.norm z).1 (D.norm z).2 := by
        change D.toCell ((D.norm z).1,(D.norm z).2)∈piece
        rw [show ((D.norm z).1,(D.norm z).2)=D.norm z from Prod.eta (D.norm z)]
        rwa [he]
      have hmem : D.norm z∈ls := (occupiedList_mem D.mask _).mpr ⟨hn.1,hn.2.1,ho⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨D.norm z,hmem,he⟩)
  have hc := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup ndc] at hc
  change ls.length=piece.card
  simpa [cells] using hc

def orient (s : Bool) (z : Cell) : Cell := if s then (z.2,z.1) else z

theorem axis_image_signed (lo hi : Nat) (shift sign : Int) (hs : sign=1 ∨ sign= -1) (u : Nat) :
    (AxisMap.mk lo hi shift (decide (sign= -1))).image u =
      shift+sign*((lo+u:Nat):Int) := by
  rcases hs with rfl | rfl <;> simp [AxisMap.image] <;> omega

theorem BoxData.choose_pose {piece second : Finset Cell} (D : BoxData piece) (n : Nat)
    (cong : Congruent piece second)
    (hboard : ∀ z∈second, 0 ≤ z.1 ∧ z.1 < (n:Int) ∧ 0 ≤ z.2 ∧ z.2 < (n:Int)) :
    ∃ P : Pose, (P.x0+width D.mask P ≤ n ∧ P.y0+height D.mask P ≤ n) ∧
      ∀ x y : Nat, placedOcc D.mask P x y ↔ ((x:Int),(y:Int))∈second := by
  classical
  obtain ⟨sh,sx,sy,sw,hsx,hsy,hmem⟩ := cong
  let A : AxisMap := ⟨if sw then D.y0 else D.x0,if sw then D.y1 else D.x1,sh.1,decide (sx= -1)⟩
  let B : AxisMap := ⟨if sw then D.x0 else D.y0,if sw then D.x1 else D.y1,sh.2,decide (sy= -1)⟩
  let P := axesPose A B sw
  have goodA : A.lo < A.hi := by have h := D.dense; cases hs : sw <;> simp [A,hs] <;> omega
  have goodB : B.lo < B.hi := by have h := D.dense; cases hs : sw <;> simp [B,hs] <;> omega
  have wA : A.width=(if sw then D.mask.h else D.mask.w) := by cases sw <;> rfl
  have wB : B.width=(if sw then D.mask.w else D.mask.h) := by cases sw <;> rfl
  have pw : width D.mask P=A.width := by simpa [P,axesPose,width] using wA.symm
  have ph : height D.mask P=B.width := by simpa [P,axesPose,height] using wB.symm
  have aImage (u : Nat) : A.image u=sh.1+sx*((A.lo+u:Nat):Int) :=
    axis_image_signed A.lo A.hi sh.1 sx hsx u
  have bImage (v : Nat) : B.image v=sh.2+sy*((B.lo+v:Nat):Int) :=
    axis_image_signed B.lo B.hi sh.2 sy hsy v
  have imgBounds (z : Cell) (hz : z∈piece) :
      0 ≤ sh.1+sx*(orient sw z).1 ∧ sh.1+sx*(orient sw z).1 < (n:Int) ∧
      0 ≤ sh.2+sy*(orient sw z).2 ∧ sh.2+sy*(orient sw z).2 < (n:Int) :=
    hboard _ ((hmem _).mpr ⟨z,hz,rfl⟩)
  have eAlo : ∃ z∈piece, (orient sw z).1=(A.lo:Int) := by
    cases hs : sw
    · simpa [A,orient,hs] using D.extX0
    · simpa [A,orient,hs] using D.extY0
  have eAhi : ∃ z∈piece, (orient sw z).1+1=(A.hi:Int) := by
    cases hs : sw
    · simpa [A,orient,hs] using D.extX1
    · simpa [A,orient,hs] using D.extY1
  have eBlo : ∃ z∈piece, (orient sw z).2=(B.lo:Int) := by
    cases hs : sw
    · simpa [B,orient,hs] using D.extY0
    · simpa [B,orient,hs] using D.extX0
  have eBhi : ∃ z∈piece, (orient sw z).2+1=(B.hi:Int) := by
    cases hs : sw
    · simpa [B,orient,hs] using D.extY1
    · simpa [B,orient,hs] using D.extX1
  have abounds : 0 ≤ A.originI ∧ A.originN+A.width ≤ n := by
    obtain ⟨z0,hz0,e0⟩ := eAlo
    obtain ⟨z1,hz1,e1⟩ := eAhi
    have hb0 := imgBounds z0 hz0
    have hb1 := imgBounds z1 hz1
    have eq0 : ((A.lo+0:Nat):Int)=(orient sw z0).1 := by omega
    have eq1 : ((A.lo+(A.width-1):Nat):Int)=(orient sw z1).1 := by
      unfold AxisMap.width; omega
    apply axis_bounds A n goodA
    · rw [aImage,eq0]; exact ⟨hb0.1,hb0.2.1⟩
    · rw [aImage,eq1]; exact ⟨hb1.1,hb1.2.1⟩
  have bbounds : 0 ≤ B.originI ∧ B.originN+B.width ≤ n := by
    obtain ⟨z0,hz0,e0⟩ := eBlo
    obtain ⟨z1,hz1,e1⟩ := eBhi
    have hb0 := imgBounds z0 hz0
    have hb1 := imgBounds z1 hz1
    have eq0 : ((B.lo+0:Nat):Int)=(orient sw z0).2 := by omega
    have eq1 : ((B.lo+(B.width-1):Nat):Int)=(orient sw z1).2 := by
      unfold AxisMap.width; omega
    apply axis_bounds B n goodB
    · rw [bImage,eq0]; exact hb0.2.2
    · rw [bImage,eq1]; exact hb1.2.2
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · change A.originN+width D.mask P ≤ n
    rw [pw]; exact abounds.2
  · change B.originN+height D.mask P ≤ n
    rw [ph]; exact bbounds.2
  intro x y
  have hAxis := axes_placed_iff D.mask A B sw x y goodA goodB abounds.1 bbounds.1 wA wB
  have tx (u v : Nat) :
      ((A.lo+(if sw then v else u):Nat):Int)=(orient sw (D.toCell (u,v))).1 := by
    cases sw <;> rfl
  have ty (u v : Nat) :
      ((B.lo+(if sw then u else v):Nat):Int)=(orient sw (D.toCell (u,v))).2 := by
    cases sw <;> rfl
  constructor
  · intro hp
    obtain ⟨u,v,hu,hv,ho,hx,hy⟩ := hAxis.mp hp
    rw [aImage,tx] at hx
    rw [bImage,ty] at hy
    apply (hmem _).mpr
    refine ⟨D.toCell (u,v),ho,?_⟩
    exact Prod.ext hx hy
  · intro hz
    obtain ⟨z,hz,he⟩ := (hmem _).mp hz
    let q := D.norm z
    have hq := D.norm_spec z hz
    have eqz : D.toCell (q.1,q.2)=z := by
      change D.toCell (D.norm z)=z
      exact hq.2.2
    have hocc : D.mask.occ q.1 q.2 := by change D.toCell (q.1,q.2)∈piece; rwa [eqz]
    change ((x:Int),(y:Int))=(sh.1+sx*(orient sw z).1,sh.2+sy*(orient sw z).2) at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change (x:Int)=sh.1+sx*(orient sw z).1 at hx
    change (y:Int)=sh.2+sy*(orient sw z).2 at hy
    apply hAxis.mpr
    refine ⟨q.1,q.2,hq.1,hq.2.1,hocc,?_,?_⟩
    · rw [aImage,tx,eqz]; exact hx
    · rw [bImage,ty,eqz]; exact hy

end DenseStrongLTS

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro n tiles hp hp5 ht hc hd hb hDense
  obtain ⟨i,f,x0,x1,y0,y1,fitX,fitY,wx1,wxn,hy1,hyn,denseX,denseY,hinside,ex0,ex1,ey0,ey1,hmiss,hr,hc'⟩ := hDense
  let D : DenseStrongLTS.BoxData (tiles i) :=
    ⟨x0,x1,y0,y1,f,⟨denseX,denseY⟩,hinside,ex0,ex1,ey0,ey1,hmiss,hr,hc'⟩
  have choose : ∀ j : Fin n, ∃ P : DenseStrips.Pose,
      (P.x0+DenseStrips.width D.mask P ≤ n ∧ P.y0+DenseStrips.height D.mask P ≤ n) ∧
      ∀ x y : Nat, DenseStrips.placedOcc D.mask P x y ↔ ((x:Int),(y:Int))∈tiles j := by
    intro j
    exact D.choose_pose n (hc i j) (fun z hz => (hb z).mp ⟨j,hz⟩)
  let p : Fin n → DenseStrips.Pose := fun j => Classical.choose (choose j)
  have hP (j : Fin n) := Classical.choose_spec (choose j)
  have bounds : ∀ j, (p j).x0+DenseStrips.width D.mask (p j) ≤ n ∧
      (p j).y0+DenseStrips.height D.mask (p j) ≤ n := fun j => (hP j).1
  have cover : ∀ x y, x < n → y < n → ∃ j, DenseStrips.placedOcc D.mask (p j) x y := by
    intro x y hx hy
    obtain ⟨j,hj⟩ := (hb ((x:Int),(y:Int))).mpr (by simp only [Prod.fst,Prod.snd]; omega)
    exact ⟨j,((hP j).2 x y).mpr hj⟩
  have disj : ∀ j k, j≠k → ∀ x y, DenseStrips.placedOcc D.mask (p j) x y →
      ¬DenseStrips.placedOcc D.mask (p k) x y := by
    intro j k ne x y hj hk
    exact Finset.disjoint_left.mp (hd j k ne) (((hP j).2 x y).mp hj) (((hP k).2 x y).mp hk)
  exact DenseStrips.no_dense_prime_square D.mask n p (D.mask_area.trans (ht i).1)
    (fun d hdiv => hp.eq_one_or_self_of_dvd d hdiv)
    (hp.eq_two_or_odd.resolve_left (by omega)) ⟨wx1,wxn,hy1,hyn⟩ bounds cover disj
