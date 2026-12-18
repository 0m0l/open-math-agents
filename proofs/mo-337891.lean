import OMAStatements.S_mo_337891

/- Crux (the finite form of the involution in Fayers, Proposition 3.6).
For all Young diagrams α and β, let W(α,β) be zero unless β ≤ α,
β is strict, and ∀ i : ℕ, α.rowLen (i+1) ≤ β.rowLen i. In that case
W(α,β) is 2 raised to stripStarts α β. For every strict Young diagram
λ and every strict Young diagram ν with ν ≤ λ, in ℚ,
  ∑ μ ∈ subdiagrams λ with IsStrict μ,
    (-1) ^ (λ.cells.card - μ.cells.card) * W(λ,μ) * W(μ,ν)
  = if λ = ν then 1 else 0.
Fayers's first step identifies W by classifying the markings of a
strip of largest letters. The displayed identity supplies the inverse
of the resulting one-variable transfer at the negative variable. -/

namespace OMA.S_mo_337891

open MvPolynomial

private theorem mem_cell {a : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ a.cells ↔ j < a.rowLen i :=
  (YoungDiagram.mem_cells _).trans YoungDiagram.mem_iff_lt_rowLen

private theorem strict_iff_row {a : YoungDiagram} :
    IsStrict a ↔ ∀ i j : ℕ, i < j → 0 < a.rowLen j → a.rowLen j < a.rowLen i := by
  rw [IsStrict, List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    have hj' : j < a.rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_iff_lt_rowLen]
      exact hj
    have hi' : i < a.rowLens.length := by omega
    have hh := h i j hi' hj' hij
    rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hh
    exact hh
  · intro h i j hi hj hij
    rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens]
    apply h i j hij
    rwa [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen] at hj

private theorem strict_of_succ {a : YoungDiagram}
    (h : ∀ i, 0 < a.rowLen (i + 1) → a.rowLen (i + 1) < a.rowLen i) :
    IsStrict a := by
  rw [strict_iff_row]
  intro i j hij hj
  have h₁ := h i (lt_of_lt_of_le hj (a.rowLen_anti (i + 1) j (by omega)))
  exact (a.rowLen_anti (i + 1) j (by omega)).trans_lt h₁

private theorem rowLen_gap {a : YoungDiagram} (ha : IsStrict a)
    {i j : ℕ} (hij : i ≤ j) (hj : 0 < a.rowLen j) :
    a.rowLen j + (j - i) ≤ a.rowLen i := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    by_cases e : i = j + 1
    · simp [e]
    have hle : i ≤ j := by omega
    have hlt := strict_iff_row.mp ha j (j + 1) (by omega) hj
    have hgap := ih hle (by omega)
    omega

private theorem rowLen_le_of_le {a b : YoungDiagram} (h : a ≤ b) (i : ℕ) :
    a.rowLen i ≤ b.rowLen i := by
  by_contra! hn
  have hc : (i, b.rowLen i) ∈ a := YoungDiagram.mem_iff_lt_rowLen.mpr hn
  exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (h hc))

private theorem mem_subdiagrams_iff {a b : YoungDiagram} : b ∈ subdiagrams a ↔ b ≤ a := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp x.property).1
    exact YoungDiagram.cells_subset_iff.mp (show b.cells ⊆ a.cells by
      simpa only [← hx] using hs)
  · intro h
    have hs : b.cells ∈ a.cells.powerset.filter (fun s : Finset (ℕ × ℕ) => IsLowerSet (s : Set (ℕ × ℕ))) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (YoungDiagram.cells_subset_iff.mpr h), b.isLowerSet⟩
    exact Finset.mem_image.mpr ⟨⟨b.cells, hs⟩, Finset.mem_attach _ _, rfl⟩

private abbrev Strip (a b : YoungDiagram) := ↥(a.cells \ b.cells)

private theorem mem_strip {a b : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ a.cells \ b.cells ↔ b.rowLen i ≤ j ∧ j < a.rowLen i := by
  simp only [Finset.mem_sdiff, mem_cell, not_lt]
  exact and_comm

private def Interlaces (a b : YoungDiagram) : Prop :=
  ∀ i : ℕ, a.rowLen (i + 1) ≤ b.rowLen i

private theorem interlaces_iff_card {a b : YoungDiagram} :
    Interlaces a b ↔ (removedColumns a b).card = (a.cells \ b.cells).card := by
  classical
  rw [removedColumns, Finset.card_image_iff]
  constructor
  · intro h x hx y hy e
    obtain ⟨i, k⟩ := x
    obtain ⟨j, l⟩ := y
    dsimp at e
    subst l
    simp only [Finset.mem_coe, mem_strip] at hx hy
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := (a.rowLen_anti (i + 1) j (by omega)).trans (h i)
      omega
    · rfl
    · have := (a.rowLen_anti (j + 1) i (by omega)).trans (h j)
      omega
  · intro h i
    by_contra! hn
    have hp : (i, b.rowLen i) ∈ a.cells \ b.cells :=
      mem_strip.mpr ⟨le_rfl, hn.trans_le (a.rowLen_anti i (i + 1) (by omega))⟩
    have hq : (i + 1, b.rowLen i) ∈ a.cells \ b.cells :=
      mem_strip.mpr ⟨b.rowLen_anti i (i + 1) (by omega), hn⟩
    have he := congrArg Prod.fst (h hp hq rfl)
    dsimp at he
    omega

private def StripMarks {a b : YoungDiagram} (m : Strip a b → Bool) : Prop :=
  (∀ x y : Strip a b, x.val.1 = y.val.1 → x.val.2 < y.val.2 → m y = false) ∧
  (∀ x y : Strip a b, x.val.1 < y.val.1 → x.val.1 + x.val.2 = y.val.1 + y.val.2 → m x = true) ∧
  (∀ x : Strip a b, x.val.2 = 0 → m x = false)

private def ForcedPrime (a : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ p.2 = a.rowLen (p.1 + 1)

private def ForcedPlain (b : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  p.2 = 0 ∨ b.rowLen p.1 < p.2

private theorem shifted_col_prime {a b : YoungDiagram} (ha : IsStrict a)
    (hab : Interlaces a b) {x y : Strip a b}
    (hxy : x.val.1 < y.val.1) (hcol : x.val.1 + x.val.2 = y.val.1 + y.val.2) :
    ForcedPrime a x.val := by
  obtain ⟨⟨i,j⟩, hx⟩ := x
  obtain ⟨⟨k,l⟩, hy⟩ := y
  have hx' := mem_strip.mp hx
  have hy' := mem_strip.mp hy
  change i < k at hxy
  change i + j = k + l at hcol
  have hgap := rowLen_gap ha (i := i + 1) (j := k) (by omega) (by omega)
  have hinter := hab i
  change 0 < j ∧ j = a.rowLen (i + 1)
  omega

private theorem stripMarks_iff {a b : YoungDiagram} (ha : IsStrict a) (hb : IsStrict b)
    (hab : Interlaces a b) (m : Strip a b → Bool) :
    StripMarks m ↔
      (∀ x, ForcedPrime a x.val → m x = true) ∧
      (∀ x, ForcedPlain b x.val → m x = false) := by
  constructor
  · rintro ⟨hr, hc, hd⟩
    constructor
    · intro x hx
      rcases x with ⟨⟨i,j⟩, hxcell⟩
      obtain ⟨hj, heq⟩ := hx
      dsimp at hj heq
      have hrow := (mem_strip.mp hxcell).1
      have hlt : b.rowLen (i + 1) < j := by
        by_cases hzero : 0 < b.rowLen (i + 1)
        · exact (strict_iff_row.mp hb i (i + 1) (by omega) hzero).trans_le hrow
        · omega
      have hycell : (i + 1, j - 1) ∈ a.cells \ b.cells :=
        mem_strip.mpr ⟨by omega, by omega⟩
      exact hc ⟨(i,j), hxcell⟩ ⟨(i + 1, j - 1), hycell⟩
        (by dsimp; omega) (by dsimp; omega)
    · intro y hy
      rcases hy with h | h
      · exact hd y h
      · have hycell := mem_strip.mp y.property
        have hxcell : (y.val.1, b.rowLen y.val.1) ∈ a.cells \ b.cells :=
          mem_strip.mpr ⟨le_rfl, h.trans hycell.2⟩
        exact hr ⟨_, hxcell⟩ y rfl h
  · rintro ⟨hp, hu⟩
    refine ⟨?_, ?_, fun x hx => hu x (Or.inl hx)⟩
    · intro x y hr hc
      have hx := (mem_strip.mp x.property).1
      exact hu y (Or.inr (hr ▸ hx.trans_lt hc))
    · intro x y hr hc
      exact hp x (shifted_col_prime ha hab hr hc)

private theorem stripMarks_interlaces {a b : YoungDiagram} (ha : IsStrict a)
    {m : Strip a b → Bool} (hm : StripMarks m) : Interlaces a b := by
  intro i
  by_contra! h
  let j := b.rowLen i
  have ha' := strict_iff_row.mp ha i (i + 1) (by omega) (by omega)
  have hl : b.rowLen (i + 1) ≤ j := b.rowLen_anti i (i + 1) (by omega)
  let x : Strip a b := ⟨(i, j), mem_strip.mpr ⟨le_rfl, by omega⟩⟩
  let y : Strip a b := ⟨(i, j + 1), mem_strip.mpr ⟨by omega, by omega⟩⟩
  let z : Strip a b := ⟨(i + 1, j), mem_strip.mpr ⟨hl, h⟩⟩
  have h₁ := hm.1 x y rfl (Nat.lt_succ_self j)
  have h₂ := hm.2.1 y z (Nat.lt_succ_self i) (by dsimp [y, z]; omega)
  rw [h₁] at h₂
  contradiction

private def FreeMark (a b : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  ¬ ForcedPrime a p ∧ ¬ ForcedPlain b p

private noncomputable def freeMarks (a b : YoungDiagram) : Finset (ℕ × ℕ) := by
  classical
  exact (a.cells \ b.cells).filter (FreeMark a b)

private theorem forced_disjoint {a b : YoungDiagram} (hab : Interlaces a b)
    {p : ℕ × ℕ} (hp : ForcedPrime a p) : ¬ ForcedPlain b p := by
  have hi := hab p.1
  rcases hp with ⟨hpos, he⟩
  rintro (h | h) <;> omega

private theorem freeMark_iff_start {a b : YoungDiagram} (hb : IsStrict b)
    (hab : Interlaces a b) {p : ℕ × ℕ} (hp : p ∈ a.cells \ b.cells) :
    FreeMark a b p ↔ 0 < p.2 ∧ p.2 - 1 ∉ removedColumns a b := by
  obtain ⟨i,j⟩ := p
  have hj := mem_strip.mp hp
  have hi := hab i
  constructor
  · rintro ⟨hnp, hnu⟩
    unfold ForcedPrime at hnp
    unfold ForcedPlain at hnu
    dsimp at hnp hnu ⊢
    have hpos : 0 < j := by omega
    have hnext : a.rowLen (i + 1) < j := by omega
    have he : b.rowLen i = j := by omega
    refine ⟨hpos, ?_⟩
    intro h
    obtain ⟨⟨k,l⟩, hkl, rfl : l = j - 1⟩ := Finset.mem_image.mp h
    have hk := mem_strip.mp hkl
    rcases lt_trichotomy k i with hki | rfl | hik
    · have := (a.rowLen_anti (k + 1) i (by omega)).trans (hab k)
      omega
    · omega
    · have := a.rowLen_anti (i + 1) k (by omega)
      omega
  · rintro ⟨hpos, hprev⟩
    dsimp at hpos hprev
    constructor
    · rintro ⟨_, he⟩
      dsimp at he
      have hlt : b.rowLen (i + 1) < j := by
        by_cases hz : 0 < b.rowLen (i + 1)
        · exact (strict_iff_row.mp hb i (i + 1) (by omega) hz).trans_le hj.1
        · omega
      apply hprev
      exact Finset.mem_image.mpr
        ⟨(i + 1, j - 1), mem_strip.mpr ⟨by omega, by omega⟩, rfl⟩
    · rintro (he | hlt)
      · dsimp at he
        omega
      · dsimp at hlt
        apply hprev
        exact Finset.mem_image.mpr
          ⟨(i, j - 1), mem_strip.mpr ⟨by omega, by omega⟩, rfl⟩

private theorem freeMarks_card {a b : YoungDiagram} (hb : IsStrict b)
    (hab : Interlaces a b) : (freeMarks a b).card = stripStarts a b := by
  classical
  have hinj : Set.InjOn Prod.snd (↑(a.cells \ b.cells) : Set (ℕ × ℕ)) :=
    Finset.card_image_iff.mp (interlaces_iff_card.mp hab)
  have he : (freeMarks a b).image Prod.snd =
      (removedColumns a b).filter (fun c => 0 < c ∧ c - 1 ∉ removedColumns a b) := by
    ext c
    simp only [freeMarks, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hfree⟩, rfl⟩
      exact ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, (freeMark_iff_start hb hab hp).mp hfree⟩
    · rintro ⟨hc, hstart⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨p, ⟨hp, (freeMark_iff_start hb hab hp).mpr hstart⟩, rfl⟩
  rw [stripStarts, ← he]
  exact (Finset.card_image_of_injOn (hinj.mono (by
    intro p hp
    exact (Finset.mem_filter.mp hp).1))).symm

private noncomputable def stripMarksEquiv {a b : YoungDiagram} (ha : IsStrict a)
    (hb : IsStrict b) (hab : Interlaces a b) :
    {m : Strip a b → Bool // StripMarks m} ≃ (↥(freeMarks a b) → Bool) := by
  classical
  let restrict : ↥(freeMarks a b) → Strip a b := fun x =>
    ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  let extend : (↥(freeMarks a b) → Bool) → (Strip a b → Bool) := fun u x =>
    if h : x.val ∈ freeMarks a b then u ⟨x.val, h⟩
    else if ForcedPrime a x.val then true else false
  refine
    { toFun := fun m x => m.val (restrict x)
      invFun := fun u => ⟨extend u, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (stripMarks_iff ha hb hab _).mpr
    constructor
    · intro x hx
      have hn : x.val ∉ freeMarks a b := fun h => (Finset.mem_filter.mp h).2.1 hx
      simp [extend, hn, hx]
    · intro x hx
      have hn : x.val ∉ freeMarks a b := fun h => (Finset.mem_filter.mp h).2.2 hx
      have hp : ¬ ForcedPrime a x.val := fun h => forced_disjoint hab h hx
      simp [extend, hn, hp]
  · intro m
    apply Subtype.ext
    funext x
    change extend (fun p => m.val (restrict p)) x = m.val x
    by_cases h : x.val ∈ freeMarks a b
    · simp [extend, h, restrict]
    · obtain ⟨hp, hu⟩ := (stripMarks_iff ha hb hab _).mp m.property
      by_cases hc : ForcedPrime a x.val
      · simp [extend, h, hc, hp x hc]
      · have hplain : ForcedPlain b x.val := by
          by_contra h'
          exact h (Finset.mem_filter.mpr ⟨x.property, hc, h'⟩)
        simp [extend, h, hc, hu x hplain]
  · intro u
    funext x
    change extend u (restrict x) = u x
    simpa only [extend, restrict, dif_pos x.property]

private theorem stripMarks_card {a b : YoungDiagram} (ha : IsStrict a)
    (hb : IsStrict b) (hab : Interlaces a b) [Fintype {m : Strip a b → Bool // StripMarks m}] :
    Fintype.card {m : Strip a b → Bool // StripMarks m} = 2 ^ stripStarts a b := by
  classical
  rw [Fintype.card_congr (stripMarksEquiv ha hb hab), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, freeMarks_card hb hab]

private theorem entryOrder_lt_cut {n : ℕ} {x y : Fin (n + 1) × Bool}
    (h : entryOrder x ≤ entryOrder y) (hy : y.1.val < n) : x.1.val < n := by
  unfold entryOrder at h
  cases hx : x.2 <;> cases hy' : y.2 <;> simp [hx, hy'] at h <;> omega

private noncomputable def cutCells {a : YoungDiagram} {n : ℕ}
    (T : ↥a.cells → Fin (n + 1) × Bool) : Finset (ℕ × ℕ) :=
  (a.cells.attach.filter (fun x => (T x).1.val < n)).map (Function.Embedding.subtype _)

private theorem mem_cutCells {a : YoungDiagram} {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} {p : ℕ × ℕ} :
    p ∈ cutCells T ↔ ∃ hp : p ∈ a.cells, (T ⟨p,hp⟩).1.val < n := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
    exact ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hp, hT⟩
    exact Finset.mem_map.mpr
      ⟨⟨p,hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hT⟩, rfl⟩

private theorem cut_left {a : YoungDiagram} {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} (hT : IsShiftedTableau T)
    {i j k : ℕ} (hjk : j ≤ k) (hq : (i,k) ∈ cutCells T) : (i,j) ∈ cutCells T := by
  obtain rfl | hlt := hjk.eq_or_lt
  · exact hq
  obtain ⟨hq, hsmall⟩ := mem_cutCells.mp hq
  have hp : (i,j) ∈ a.cells := mem_cell.mpr (hlt.trans (mem_cell.mp hq))
  exact mem_cutCells.mpr ⟨hp,
    entryOrder_lt_cut ((hT.1 ⟨(i,j),hp⟩ ⟨(i,k),hq⟩ rfl hlt).1) hsmall⟩

private theorem cut_above {a : YoungDiagram} (ha : IsStrict a) {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} (hT : IsShiftedTableau T)
    {i j k : ℕ} (hik : i < k) (hq : (k,j) ∈ cutCells T) :
    (i,j + (k - i)) ∈ cutCells T := by
  obtain ⟨hq, hsmall⟩ := mem_cutCells.mp hq
  have hj := mem_cell.mp hq
  have hgap := rowLen_gap ha hik.le (by omega)
  have hp : (i,j + (k - i)) ∈ a.cells := mem_cell.mpr (by omega)
  exact mem_cutCells.mpr ⟨hp,
    entryOrder_lt_cut ((hT.2.1 ⟨_,hp⟩ ⟨_,hq⟩ hik (by dsimp; omega)).1) hsmall⟩

private noncomputable def cut {a : YoungDiagram} (ha : IsStrict a) {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} (hT : IsShiftedTableau T) : YoungDiagram where
  cells := cutCells T
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h hq
    obtain ⟨hik,hjl⟩ := Prod.mk_le_mk.mp h
    obtain rfl | hik := hik.eq_or_lt
    · exact cut_left hT hjl hq
    · exact cut_left hT (by omega) (cut_above ha hT hik hq)

private theorem cut_le {a : YoungDiagram} (ha : IsStrict a) {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} (hT : IsShiftedTableau T) : cut ha hT ≤ a :=
  YoungDiagram.cells_subset_iff.mp (fun _ h => (mem_cutCells.mp h).choose)

private theorem cut_strict {a : YoungDiagram} (ha : IsStrict a) {n : ℕ}
    {T : ↥a.cells → Fin (n + 1) × Bool} (hT : IsShiftedTableau T) : IsStrict (cut ha hT) := by
  apply strict_of_succ
  intro i hi
  let j := (cut ha hT).rowLen (i + 1)
  have hq : (i + 1, j - 1) ∈ (cut ha hT).cells := mem_cell.mpr (by change j - 1 < j; omega)
  have hp := cut_above ha hT (Nat.lt_succ_self i) hq
  have hs : j - 1 + (i + 1 - i) < (cut ha hT).rowLen i := mem_cell.mp hp
  change 0 < j at hi
  omega

private abbrev Table (a : YoungDiagram) (n : ℕ) :=
  {T : ↥a.cells → Fin n × Bool // IsShiftedTableau T}

private abbrev Mark (a b : YoungDiagram) := {m : Strip a b → Bool // StripMarks m}

private noncomputable instance (a : YoungDiagram) (n : ℕ) : Fintype (Table a n) := by
  classical
  exact Subtype.fintype _

private noncomputable instance (a b : YoungDiagram) : Fintype (Mark a b) := by
  classical
  exact Subtype.fintype _

private def liftEntry {n : ℕ} (e : Fin n × Bool) : Fin (n + 1) × Bool :=
  (e.1.castSucc, e.2)

private theorem liftEntry_mark {n : ℕ} (e : Fin n × Bool) : (liftEntry e).2 = e.2 := rfl

private def lastEntry (n : ℕ) (m : Bool) : Fin (n + 1) × Bool := (Fin.last n, m)

private theorem liftEntry_inj {n : ℕ} {x y : Fin n × Bool} :
    liftEntry x = liftEntry y ↔ x = y := by
  cases x
  cases y
  simp [liftEntry]

private theorem order_liftEntry {n : ℕ} (x : Fin n × Bool) :
    entryOrder (liftEntry x) = entryOrder x := rfl

private theorem order_lift_last {n : ℕ} (x : Fin n × Bool) (m : Bool) :
    entryOrder (liftEntry x) < entryOrder (lastEntry n m) := by
  have hn := x.1.isLt
  cases hx : x.2 <;> cases m <;>
    simp [entryOrder, liftEntry, lastEntry, hx] <;> omega

private theorem last_row {n : ℕ} {x y : Bool} :
    (entryOrder (lastEntry n x) ≤ entryOrder (lastEntry n y) ∧
      (lastEntry n x = lastEntry n y → x = false)) ↔ y = false := by
  cases x <;> cases y <;> simp [entryOrder, lastEntry] <;> omega

private theorem last_col {n : ℕ} {x y : Bool} :
    (entryOrder (lastEntry n x) ≤ entryOrder (lastEntry n y) ∧
      (lastEntry n x = lastEntry n y → x = true)) ↔ x = true := by
  cases x <;> cases y <;> simp [entryOrder, lastEntry] <;> omega

private def tableRestrict {a b : YoungDiagram} {n : ℕ} (hab : b ≤ a)
    (T : Table a (n + 1)) (hsmall : ∀ x : ↥b.cells,
      (T.val ⟨x.val, (YoungDiagram.cells_subset_iff.mpr hab) x.property⟩).1.val < n) :
    Table b n := by
  let e : ↥b.cells → ↥a.cells := fun x =>
    ⟨x.val, (YoungDiagram.cells_subset_iff.mpr hab) x.property⟩
  let U : ↥b.cells → Fin n × Bool := fun x =>
    (⟨(T.val (e x)).1.val, hsmall x⟩, (T.val (e x)).2)
  have he (x) : liftEntry (U x) = T.val (e x) := by
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x y hr hc
    have h := T.property.1 (e x) (e y) hr hc
    simpa only [← he, order_liftEntry, liftEntry_inj, liftEntry_mark] using h
  · intro x y hr hc
    have h := T.property.2.1 (e x) (e y) hr hc
    simpa only [← he, order_liftEntry, liftEntry_inj, liftEntry_mark] using h
  · intro x hx
    exact T.property.2.2 (e x) hx

private def tableMarks {a b : YoungDiagram} {n : ℕ}
    (T : Table a (n + 1)) (hlarge : ∀ x : Strip a b,
      (T.val ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).1.val = n) :
    Mark a b := by
  let e : Strip a b → ↥a.cells := fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩
  let m : Strip a b → Bool := fun x => (T.val (e x)).2
  have he (x) : lastEntry n (m x) = T.val (e x) := by
    exact Prod.ext (Fin.ext (hlarge x).symm) rfl
  refine ⟨m, ?_, ?_, ?_⟩
  · intro x y hr hc
    have h := T.property.1 (e x) (e y) hr hc
    rw [← he, ← he] at h
    exact last_row.mp h
  · intro x y hr hc
    have h := T.property.2.1 (e x) (e y) hr hc
    rw [← he, ← he] at h
    exact last_col.mp h
  · intro x hx
    exact T.property.2.2 (e x) hx

private theorem in_cut_lt {a : YoungDiagram} {n : ℕ} {T : Table a (n + 1)}
    (ha : IsStrict a) (x : ↥(cut ha T.property).cells) :
    (T.val ⟨x.val, (YoungDiagram.cells_subset_iff.mpr (cut_le ha T.property)) x.property⟩).1.val < n :=
  (mem_cutCells.mp x.property).choose_spec

private theorem out_cut_eq {a : YoungDiagram} {n : ℕ} {T : Table a (n + 1)}
    (ha : IsStrict a) (x : Strip a (cut ha T.property)) :
    (T.val ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).1.val = n := by
  have h := Finset.mem_sdiff.mp x.property
  have hle := (T.val ⟨x.val, h.1⟩).1.isLt
  have hn : ¬ (T.val ⟨x.val, h.1⟩).1.val < n :=
    fun hc => h.2 (mem_cutCells.mpr ⟨h.1,hc⟩)
  omega

private noncomputable def glueEntry {a b : YoungDiagram} {n : ℕ}
    (U : Table b n) (m : Mark a b) (x : ↥a.cells) : Fin (n + 1) × Bool :=
  if h : x.val ∈ b.cells then liftEntry (U.val ⟨x.val,h⟩)
  else lastEntry n (m.val ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,h⟩⟩)

private theorem shifted_above_mem {b : YoungDiagram} (hb : IsStrict b)
    {x y : ℕ × ℕ} (hr : x.1 < y.1) (hc : x.1 + x.2 = y.1 + y.2)
    (hy : y ∈ b.cells) : x ∈ b.cells := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change i < k at hr
  change i + j = k + l at hc
  have h := mem_cell.mp hy
  have hgap := rowLen_gap hb (i := i) (j := k) hr.le (by omega)
  exact mem_cell.mpr (by omega)

private theorem glue_order_lt {a b : YoungDiagram} {n : ℕ} (U : Table b n) (m : Mark a b)
    {x y : ↥a.cells} (hx : x.val ∈ b.cells) (hy : y.val ∉ b.cells) :
    entryOrder (glueEntry U m x) < entryOrder (glueEntry U m y) := by
  simp only [glueEntry, dif_pos hx, dif_neg hy]
  exact order_lift_last _ _

private noncomputable def glueTable {a b : YoungDiagram} (hb : IsStrict b) {n : ℕ}
    (U : Table b n) (m : Mark a b) : Table a (n + 1) := by
  refine ⟨glueEntry U m, ?_, ?_, ?_⟩
  · intro x y hr hc
    by_cases hy : y.val ∈ b.cells
    · have hx : x.val ∈ b.cells := b.isLowerSet (Prod.le_def.mpr ⟨hr.le, hc.le⟩) hy
      simpa only [glueEntry, dif_pos hx, dif_pos hy, order_liftEntry, liftEntry_inj, liftEntry_mark]
        using U.property.1 ⟨x.val,hx⟩ ⟨y.val,hy⟩ hr hc
    · by_cases hx : x.val ∈ b.cells
      · have h := glue_order_lt U m hx hy
        exact ⟨h.le, fun e => (h.ne (congrArg entryOrder e)).elim⟩
      · simp only [glueEntry, dif_neg hx, dif_neg hy]
        exact last_row.mpr (m.property.1 ⟨_, Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩
          ⟨_, Finset.mem_sdiff.mpr ⟨y.property,hy⟩⟩ hr hc)
  · intro x y hr hc
    by_cases hy : y.val ∈ b.cells
    · have hx := shifted_above_mem hb hr hc hy
      simpa only [glueEntry, dif_pos hx, dif_pos hy, order_liftEntry, liftEntry_inj, liftEntry_mark]
        using U.property.2.1 ⟨x.val,hx⟩ ⟨y.val,hy⟩ hr hc
    · by_cases hx : x.val ∈ b.cells
      · have h := glue_order_lt U m hx hy
        exact ⟨h.le, fun e => (h.ne (congrArg entryOrder e)).elim⟩
      · simp only [glueEntry, dif_neg hx, dif_neg hy]
        exact last_col.mpr (m.property.2.1 ⟨_, Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩
          ⟨_, Finset.mem_sdiff.mpr ⟨y.property,hy⟩⟩ hr hc)
  · intro x hx
    by_cases h : x.val ∈ b.cells
    · simpa [glueEntry, h, liftEntry] using U.property.2.2 ⟨x.val,h⟩ hx
    · simpa [glueEntry, h, lastEntry] using
        m.property.2.2 ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property,h⟩⟩ hx

private theorem glue_cutCells {a b : YoungDiagram} (hab : b ≤ a) {n : ℕ}
    (U : Table b n) (m : Mark a b) : cutCells (glueEntry U m) = b.cells := by
  ext p
  rw [mem_cutCells]
  constructor
  · rintro ⟨hp,h⟩
    by_contra hn
    simpa [glueEntry, hn, lastEntry] using h
  · intro hp
    refine ⟨(YoungDiagram.cells_subset_iff.mpr hab) hp, ?_⟩
    simp [glueEntry, hp, liftEntry, Fin.isLt]

private noncomputable def branchShapes (a : YoungDiagram) : Finset YoungDiagram := by
  classical
  exact (subdiagrams a).filter (fun b => IsStrict b ∧ Interlaces a b)

private theorem mem_branchShapes {a b : YoungDiagram} :
    b ∈ branchShapes a ↔ b ≤ a ∧ IsStrict b ∧ Interlaces a b := by
  classical
  simp only [branchShapes, Finset.mem_filter, mem_subdiagrams_iff]

private noncomputable def splitTable {a : YoungDiagram} (ha : IsStrict a) (n : ℕ) :
    Table a (n + 1) ≃ (Σ b : ↥(branchShapes a), Table b.val n × Mark a b.val) := by
  classical
  refine (Equiv.ofBijective (fun S => glueTable (mem_branchShapes.mp S.1.property).2.1
    S.2.1 S.2.2) ⟨?_, ?_⟩).symm
  · rintro ⟨b,U,m⟩ ⟨b',U',m'⟩ h
    have hb := (glue_cutCells (mem_branchShapes.mp b.property).1 U m).symm.trans
      ((congrArg (fun T : Table a (n + 1) => cutCells T.val) h).trans
        (glue_cutCells (mem_branchShapes.mp b'.property).1 U' m'))
    have he : b = b' := Subtype.ext (YoungDiagram.ext_iff.mpr hb)
    subst b'
    have hU : U = U' := by
      apply Subtype.ext
      funext x
      let y : ↥a.cells := ⟨x.val, (YoungDiagram.cells_subset_iff.mpr
        (mem_branchShapes.mp b.property).1) x.property⟩
      have h' := congrArg (fun T : Table a (n + 1) => T.val y) h
      change glueEntry U m y = glueEntry U' m' y at h'
      have hy : y.val ∈ b.val.cells := x.property
      simpa only [glueEntry, dif_pos hy, liftEntry_inj] using h'
    have hm : m = m' := by
      apply Subtype.ext
      funext x
      have hx := Finset.mem_sdiff.mp x.property
      let y : ↥a.cells := ⟨x.val,hx.1⟩
      have h' := congrArg (fun T : Table a (n + 1) => (T.val y).2) h
      change (glueEntry U m y).2 = (glueEntry U' m' y).2 at h'
      have hy : y.val ∉ b.val.cells := hx.2
      simpa only [glueEntry, dif_neg hy, lastEntry] using h'
    subst U'
    subst m'
    rfl
  · intro T
    let b := cut ha T.property
    let U := tableRestrict (cut_le ha T.property) T (in_cut_lt ha)
    let m := tableMarks T (out_cut_eq ha)
    have hb : b ∈ branchShapes a := mem_branchShapes.mpr
      ⟨cut_le ha T.property, cut_strict ha T.property, stripMarks_interlaces ha m.property⟩
    refine ⟨⟨⟨b,hb⟩,U,m⟩, ?_⟩
    apply Subtype.ext
    funext x
    change glueEntry U m x = T.val x
    by_cases hx : x.val ∈ (cut ha T.property).cells
    · rw [glueEntry, dif_pos hx]
      apply Prod.ext (Fin.ext rfl) rfl
    · simp only [glueEntry, dif_neg hx, m, tableMarks, lastEntry]
      apply Prod.ext
      · exact Fin.ext (out_cut_eq ha ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩).symm
      · rfl

private noncomputable def cellSumEquiv {a b : YoungDiagram} (hab : b ≤ a) :
    ↥b.cells ⊕ Strip a b ≃ ↥a.cells where
  toFun := Sum.elim
    (fun x => ⟨x.val, (YoungDiagram.cells_subset_iff.mpr hab) x.property⟩)
    (fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
  invFun x :=
    if h : x.val ∈ b.cells then .inl ⟨x.val,h⟩
    else .inr ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,h⟩⟩
  left_inv := by
    rintro (x | x)
    · have hx := x.property
      change (if h : x.val ∈ b.cells then _ else _) = _
      rw [dif_pos hx]
      rfl
    · have hx := (Finset.mem_sdiff.mp x.property).2
      change (if h : x.val ∈ b.cells then _ else _) = _
      rw [dif_neg hx]
      rfl
  right_inv := by
    intro x
    dsimp
    split <;> rfl

private theorem schurP_eq_sum_table (a : YoungDiagram) (n : ℕ) :
    schurP a n = ∑ T : Table a n, ∏ x : ↥a.cells, X (T.val x).1 := by
  classical
  unfold schurP
  exact Finset.sum_subtype (p := IsShiftedTableau (lam := a) (n := n)) _
    (fun _ => Finset.mem_filter_univ _) _

private theorem glue_weight {a b : YoungDiagram} (hab : b ≤ a) (hb : IsStrict b) {n : ℕ}
    (U : Table b n) (m : Mark a b) :
    (∏ x : ↥a.cells, X ((glueTable hb U m).val x).1 : MvPolynomial (Fin (n + 1)) ℚ) =
      (rename Fin.castSucc (∏ x : ↥b.cells, X (U.val x).1)) *
      X (Fin.last n) ^ (a.cells \ b.cells).card := by
  let e := cellSumEquiv hab
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_sum_type, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    have hx : (e (Sum.inl x)).val ∈ b.cells := x.property
    change X (glueEntry U m (e (Sum.inl x))).1 = _
    rw [glueEntry, dif_pos hx, rename_X]
    rfl
  · rw [← Fintype.card_coe (a.cells \ b.cells), ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro x _
    have hx : (e (Sum.inr x)).val ∉ b.cells := (Finset.mem_sdiff.mp x.property).2
    change X (glueEntry U m (e (Sum.inr x))).1 = _
    rw [glueEntry, dif_neg hx]
    rfl

private theorem schurP_branch {a : YoungDiagram} (ha : IsStrict a) (n : ℕ) :
    schurP a (n + 1) =
      ∑ b ∈ branchShapes a,
        C ((2 : ℚ) ^ stripStarts a b) * rename Fin.castSucc (schurP b n) *
          X (Fin.last n) ^ (a.cells \ b.cells).card := by
  classical
  rw [schurP_eq_sum_table,
    ← Fintype.sum_equiv (splitTable ha n).symm _ _ (fun _ => rfl), Fintype.sum_sigma]
  rw [Finset.sum_subtype (branchShapes a) (p := (· ∈ branchShapes a)) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro b hb
  let hb' := mem_branchShapes.mp b.property
  change (∑ p : Table b.val n × Mark a b.val,
    ∏ x : ↥a.cells, X ((glueTable hb'.2.1 p.1 p.2).val x).1) = _
  rw [Fintype.sum_prod_type]
  simp only [glue_weight hb'.1, Finset.sum_const, Finset.card_univ,
    stripMarks_card ha hb'.2.1 hb'.2.2, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [schurP_eq_sum_table, map_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, map_pow, map_ofNat, mul_assoc]


private def intervalWeight (a l b : ℕ) : ℚ :=
  if l ≤ b ∧ b ≤ a then if l < b ∧ b < a then 2 else 1 else 0

private theorem intervalWeight_split (a l b : ℕ) (hl : l < a) :
    intervalWeight a l b =
      (if l < b ∧ b ≤ a then 1 else 0) + (if l ≤ b ∧ b < a then 1 else 0) := by
  unfold intervalWeight
  split_ifs <;> first | omega | norm_num

private theorem signed_interval_sum_zero {B a l : ℕ} (ha : a ≤ B) (hl : l < a) :
    ∑ b ∈ Finset.range (B + 1), (-1 : ℚ) ^ (a-b) * intervalWeight a l b = 0 := by
  have hpair :
      (∑ b ∈ (Finset.range (B + 1)).filter (fun b => l ≤ b ∧ b < a),
        (-1 : ℚ) ^ (a-b)) =
      ∑ b ∈ (Finset.range (B + 1)).filter (fun b => l < b ∧ b ≤ a),
        -((-1 : ℚ) ^ (a-b)) := by
    refine Finset.sum_bij (fun b _ => b+1) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      omega
    · intro b _ c _ h
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c-1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      rw [show a - b = a - (b + 1) + 1 by omega, pow_succ, mul_neg_one]
  simp_rw [intervalWeight_split a l _ hl, mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hpair,
    Finset.sum_neg_distrib, add_neg_cancel]

private def edgeWeight (a a' b v c : ℕ) : ℚ :=
  if v = 0 ∨ v < b then intervalWeight a a' b * intervalWeight b v c else 0

private theorem edgeWeight_eq_head_strict {a a' b v : ℕ} (ha : a' ≤ a)
    (hs : 0 < a → a' < a) (hv : v ≤ a') :
    edgeWeight a a' b v a = if b = a then 1 else 0 := by
  by_cases he : b = a
  · subst b
    have hv' : v = 0 ∨ v < a := by
      by_cases h : 0 < a
      · exact Or.inr (hv.trans_lt (hs h))
      · omega
    have hva := hv.trans ha
    simp [edgeWeight, intervalWeight, ha, hv', hva]
  · unfold edgeWeight intervalWeight
    split_ifs <;> first | omega | norm_num

private theorem edgeWeight_zero_of_lt {a a' b v c : ℕ} (h : a < c ∨ c < v) :
    edgeWeight a a' b v c = 0 := by
  unfold edgeWeight intervalWeight
  split_ifs <;> first | omega | norm_num

private theorem edgeWeight_profile {a a' b v c : ℕ} (hv : v ≤ a') (hvc : v ≤ c)
    (ha' : a' < a) (hc : c < a) :
    edgeWeight a a' b v c =
      (if v = c then 1 else 2) * intervalWeight a (max a' c) b -
        if c = a' ∧ 0 < c ∧ b = c then 1 else 0 := by
  have hL : max a' c < a := max_lt ha' hc
  by_cases hb : max a' c ≤ b ∧ b ≤ a
  · have hab : a' ≤ b ∧ b ≤ a := ⟨(le_max_left _ _).trans hb.1, hb.2⟩
    have hcb : v ≤ c ∧ c ≤ b := ⟨hvc, (le_max_right _ _).trans hb.1⟩
    unfold edgeWeight intervalWeight
    rw [if_pos hb, if_pos hab, if_pos hcb]
    rcases lt_trichotomy a' c with hc' | rfl | hc'
    · have hvc' : v < c := hv.trans_lt hc'
      have hab' : a' < b := hc'.trans_le hcb.2
      rw [max_eq_right hc'.le]
      simp only [hvc'.ne, hc'.ne', false_and, if_false, if_true, sub_zero,
        true_and, hab', hvc', hv.trans_lt hab', or_true]
      split_ifs <;> first | omega | norm_num
    · rw [max_self]
      by_cases hb' : b = a'
      · subst b
        by_cases hpos : 0 < a'
        · by_cases hv' : v < a'
          · norm_num [hv', hv'.ne, hpos]
          · have he : v = a' := by omega
            simp [he, hpos, show a' ≠ 0 by omega]
        · have hz : a' = 0 := by omega
          have hz' : v = 0 := by omega
          simp [hz,hz']
      · have hb'' : a' < b := lt_of_le_of_ne hab.1 (Ne.symm hb')
        simp only [hb'', hv.trans_lt hb'', true_or, or_true, if_true, true_and,
          hb', and_false, if_false, sub_zero]
        by_cases he : v = a'
        · simp [he]
        · simp [he, lt_of_le_of_ne hv he]
    · have hc'': c < b := hc'.trans_le hab.1
      rw [max_eq_left hc'.le]
      simp only [hc'.ne, false_and, if_false, sub_zero, hc'', and_true,
        hvc.trans_lt hc'', or_true, if_true]
      by_cases he : v = c
      · simp [he]
      · rw [if_neg he, if_pos (lt_of_le_of_ne hvc he)]
        ac_rfl
  · have hn : ¬ (c = a' ∧ 0 < c ∧ b = c) := by
      rintro ⟨rfl, _, rfl⟩
      exact hb ⟨max_self _ |>.le, ha'.le⟩
    have hdisj : ¬ (a' ≤ b ∧ b ≤ a) ∨ ¬ (v ≤ c ∧ c ≤ b) := by
      rw [max_le_iff] at hb
      omega
    rcases hdisj with h | h <;> simp only [edgeWeight, intervalWeight, if_neg hb, if_neg hn, if_neg h, mul_zero, zero_mul, sub_zero, ite_self]

private theorem sum_edgeWeight {B a a' v c : ℕ} (ha : a ≤ B) (ha' : a' ≤ a)
    (hs : 0 < a → a' < a) (hv : v ≤ a') :
    (∑ b ∈ Finset.range (B + 1), (-1 : ℚ) ^ (a-b) * edgeWeight a a' b v c) =
      if a = c then 1 else
        if c = a' ∧ 0 < c ∧ c < a then -((-1 : ℚ) ^ (a-c)) else 0 := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · simp [edgeWeight_zero_of_lt (a' := a') (b := _) (Or.inl hac),
      hac.ne, show ¬ c < a by omega]
  · rw [if_pos (rfl : a = a)]
    simp_rw [edgeWeight_eq_head_strict ha' hs hv, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    simp
  · rw [if_neg hca.ne']
    by_cases hcv : c < v
    · simp [edgeWeight_zero_of_lt (a' := a') (b := _) (Or.inr hcv),
        show c ≠ a' by omega]
    · have hvc : v ≤ c := by omega
      have haa : a' < a := hs (by omega)
      simp_rw [edgeWeight_profile hv hvc haa hca, mul_sub]
      rw [Finset.sum_sub_distrib]
      simp_rw [mul_left_comm ((-1 : ℚ) ^ _), ← Finset.mul_sum,
        signed_interval_sum_zero ha (max_lt haa hca), mul_zero, zero_sub]
      by_cases he : c = a' ∧ 0 < c
      · obtain ⟨rfl,hpos⟩ := he
        simp only [true_and, hpos, hca, if_true, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      · simp [he, show ¬ (c = a' ∧ 0 < c ∧ c < a) from fun h => he ⟨h.1,h.2.1⟩,
          fun b => show ¬ (c = a' ∧ 0 < c ∧ b = c) from fun h => he ⟨h.1,h.2.1⟩]

private abbrev Rows (B m : ℕ) := Fin m → Fin (B + 1)

private def rowAt {B m : ℕ} (x : Rows B m) (i : ℕ) : ℕ :=
  if h : i < m then (x ⟨i,h⟩).val else 0

private def StrictRows {B m : ℕ} (x : Rows B m) : Prop :=
  ∀ i : ℕ, 0 < rowAt x (i+1) → rowAt x (i+1) < rowAt x i

private theorem rowAt_head {B m : ℕ} (x : Rows B (m+1)) :
    rowAt x 0 = (x 0).val := by simp [rowAt]

private theorem rowAt_tail {B m : ℕ} (x : Rows B (m+1)) (i : ℕ) :
    rowAt (Fin.tail x) i = rowAt x (i+1) := by
  unfold rowAt
  by_cases h : i < m
  · rw [dif_pos h, dif_pos (by omega)]
    rfl
  · rw [dif_neg h, dif_neg (by omega)]

private theorem strictRows_tail {B m : ℕ} {x : Rows B (m+1)} (h : StrictRows x) :
    StrictRows (Fin.tail x) := by
  intro i hi
  simpa only [rowAt_tail, Nat.add_assoc] using h (i+1) (by simpa only [rowAt_tail, Nat.add_assoc] using hi)

private theorem strictRows_next_le {B m : ℕ} {x : Rows B m} (h : StrictRows x) (i : ℕ) :
    rowAt x (i+1) ≤ rowAt x i := by
  by_cases hz : 0 < rowAt x (i+1)
  · exact (h i hz).le
  · omega

private theorem strictRows_next_lt {B m : ℕ} {x : Rows B m} (h : StrictRows x)
    (i : ℕ) (hi : 0 < rowAt x i) : rowAt x (i+1) < rowAt x i := by
  by_cases hz : 0 < rowAt x (i+1)
  · exact h i hz
  · omega

private def signedRows {B : ℕ} : {m : ℕ} → Rows B m → Rows B m → Rows B m → ℚ
  | 0, _, _, _ => 1
  | m+1, a, b, c =>
    (-1) ^ (rowAt a 0 - rowAt b 0) *
      edgeWeight (rowAt a 0) (rowAt a 1) (rowAt b 0) (rowAt b 1) (rowAt c 0) *
      signedRows (Fin.tail a) (Fin.tail b) (Fin.tail c)

private theorem signedRows_head_gt {B m : ℕ} {a b c : Rows B m}
    (h : rowAt a 0 < rowAt b 0) : signedRows a b c = 0 := by
  cases m with
  | zero => simp [rowAt] at h
  | succ m =>
    have he : edgeWeight (rowAt a 0) (rowAt a 1) (rowAt b 0) (rowAt b 1) (rowAt c 0) = 0 := by
      have hn : ¬ (rowAt a 1 ≤ rowAt b 0 ∧ rowAt b 0 ≤ rowAt a 0) := by omega
      simp [edgeWeight, intervalWeight, hn]
    simp [signedRows, he]

private theorem sum_signedRows {B m : ℕ} (a c : Rows B m) (ha : StrictRows a) (hc : StrictRows c) :
    ∑ b : Rows B m, signedRows a b c = if a = c then 1 else 0 := by
  classical
  induction m with
  | zero =>
    have he : a = c := Subsingleton.elim _ _
    letI : Unique (Rows B 0) := ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
    simp [signedRows, he]
  | succ m ih =>
    let a₀ := rowAt a 0
    let a₁ := rowAt a 1
    let c₀ := rowAt c 0
    let K : ℚ := if a₀ = c₀ then 1 else
      if c₀ = a₁ ∧ 0 < c₀ ∧ c₀ < a₀ then -((-1 : ℚ) ^ (a₀-c₀)) else 0
    have hB : a₀ ≤ B := by
      rw [show a₀ = (a 0).val from rowAt_head a]
      exact Nat.le_of_lt_succ (a 0).isLt
    have hle : a₁ ≤ a₀ := strictRows_next_le ha 0
    have hlt : 0 < a₀ → a₁ < a₀ := strictRows_next_lt ha 0
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin (B+1))
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    have hs (b : Rows B m) :
        (∑ x : Fin (B+1), signedRows a (e (x,b)) c) =
          K * signedRows (Fin.tail a) b (Fin.tail c) := by
      have hhead (x : Fin (B+1)) : rowAt (e (x,b)) 0 = x.val := by
        rw [rowAt_head]
        simp [e, Fin.consEquiv]
      have htail (x : Fin (B+1)) : Fin.tail (e (x,b)) = b := by simp [e, Fin.consEquiv]
      have hn (x : Fin (B+1)) : rowAt (e (x,b)) 1 = rowAt b 0 := by
        rw [← rowAt_tail, htail]
      simp only [signedRows, hhead, htail, hn, ← Finset.sum_mul]
      by_cases hv : rowAt b 0 ≤ a₁
      · have hsum := sum_edgeWeight hB hle hlt hv (c := c₀)
        have he := Fin.sum_univ_eq_sum_range (n := B+1) (fun x =>
          (-1 : ℚ) ^ (a₀-x) * edgeWeight a₀ a₁ x (rowAt b 0) c₀)
        exact congrArg (fun t => t * signedRows (Fin.tail a) b (Fin.tail c)) (he.trans hsum)
      · have hbad : signedRows (Fin.tail a) b (Fin.tail c) = 0 :=
          signedRows_head_gt (by rw [rowAt_tail]; exact lt_of_not_ge hv)
        simp [hbad]
    simp_rw [hs, ← Finset.mul_sum, ih _ _ (strictRows_tail ha) (strictRows_tail hc)]
    by_cases htail : Fin.tail a = Fin.tail c
    · have he : a = c ↔ a₀ = c₀ := by
        constructor
        · intro h
          subst c
          rfl
        · intro h
          funext i
          refine Fin.cases ?_ (fun j => congrFun htail j) i
          exact Fin.ext (by simpa only [a₀, c₀, rowAt_head] using h)
      by_cases hhead : a₀ = c₀
      · simp [K, htail, he, hhead]
      · have hno : ¬ (c₀ = a₁ ∧ 0 < c₀ ∧ c₀ < a₀) := by
          rintro ⟨h, hp, _⟩
          have ht := congrArg (fun w => rowAt w 0) htail
          rw [rowAt_tail, rowAt_tail] at ht
          have h₁ : rowAt c 1 = c₀ := ht.symm.trans h.symm
          have hc' := hc 0 (by rw [h₁]; exact hp)
          rw [h₁] at hc'
          exact (lt_irrefl _ hc')
        simp [K, htail, he, hhead, hno]
    · have hne : a ≠ c := fun h => htail (congrArg Fin.tail h)
      simp [htail, hne]


private theorem rowLen_eq_zero_of_ge {a : YoungDiagram} {i : ℕ} (hi : a.colLen 0 ≤ i) :
    a.rowLen i = 0 := by
  by_contra! h
  have hc : (i, 0) ∈ a := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact (not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp hc)

private theorem rowCount_le {a b : YoungDiagram} (h : b ≤ a) : b.colLen 0 ≤ a.colLen 0 := by
  by_contra! hlt
  have hc : (a.colLen 0, 0) ∈ b := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (h hc))

private theorem diagram_le_of_rows {a b : YoungDiagram} (h : ∀ i, a.rowLen i ≤ b.rowLen i) :
    a ≤ b := by
  change (a : Set (ℕ × ℕ)) ⊆ b
  rintro ⟨i,j⟩ hp
  exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le (h i))

private def rowVector {m B : ℕ} (a : YoungDiagram) (h : a.rowLen 0 ≤ B) : Rows B m :=
  fun i => ⟨a.rowLen i, Nat.lt_succ_of_le ((a.rowLen_anti 0 i (Nat.zero_le _)).trans h)⟩

private theorem rowAt_rowVector {m B : ℕ} {a : YoungDiagram} (h : a.rowLen 0 ≤ B)
    (hm : a.colLen 0 ≤ m) (i : ℕ) : rowAt (rowVector (m := m) a h) i = a.rowLen i := by
  unfold rowAt
  split
  · rfl
  · rw [rowLen_eq_zero_of_ge (by omega : a.colLen 0 ≤ i)]

private theorem rowVector_strict {m B : ℕ} {a : YoungDiagram} (h : a.rowLen 0 ≤ B)
    (hm : a.colLen 0 ≤ m) (ha : IsStrict a) : StrictRows (rowVector (m := m) a h) := by
  intro i hi
  simp only [rowAt_rowVector h hm] at hi ⊢
  exact strict_iff_row.mp ha i (i+1) (Nat.lt_succ_self _) hi

private theorem strictRows_anti {B m : ℕ} {v : Rows B m} (hv : StrictRows v) :
    Antitone (rowAt v) :=
  antitone_nat_of_succ_le (strictRows_next_le hv)

private def diagramOfRows {B m : ℕ} (b : Rows B m) (hb : StrictRows b) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn fun i => (b i).val) (by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    simpa only [rowAt, dif_pos (show i < m by simpa using hi),
      dif_pos (show j < m by simpa using hj)] using strictRows_anti hb hij.le)

private theorem rowLen_diagramOfRows {B m : ℕ} (b : Rows B m) (hb : StrictRows b) (i : ℕ) :
    (diagramOfRows b hb).rowLen i = rowAt b i := by
  have he (j : ℕ) : j < (diagramOfRows b hb).rowLen i ↔ j < rowAt b i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, diagramOfRows, YoungDiagram.mem_ofRowLens]
    by_cases h : i < m <;> simp [rowAt, h]
  have h₁ := he ((diagramOfRows b hb).rowLen i)
  have h₂ := he (rowAt b i)
  omega

private theorem strict_diagramOfRows {B m : ℕ} (b : Rows B m) (hb : StrictRows b) :
    IsStrict (diagramOfRows b hb) := by
  apply strict_of_succ
  simpa only [rowLen_diagramOfRows] using (show ∀ i, 0 < rowAt b (i+1) → rowAt b (i+1) < rowAt b i from hb)

private theorem rowVector_diagramOfRows {B m : ℕ} (b : Rows B m) (hb : StrictRows b)
    (h : (diagramOfRows b hb).rowLen 0 ≤ B) : rowVector (m := m) _ h = b := by
  funext i
  apply Fin.ext
  change (diagramOfRows b hb).rowLen i = (b i).val
  rw [rowLen_diagramOfRows]
  simp [rowAt, i.isLt]

private theorem signedRows_eq_prod {B m : ℕ} (a b c : Rows B m) :
    signedRows a b c = ∏ i : Fin m,
      (-1) ^ (rowAt a i - rowAt b i) *
        edgeWeight (rowAt a i) (rowAt a (i+1)) (rowAt b i) (rowAt b (i+1)) (rowAt c i) := by
  induction m with
  | zero => simp [signedRows]
  | succ m ih =>
    rw [signedRows, Fin.prod_univ_succ, ih]
    simp only [Fin.val_zero, Fin.val_succ, rowAt_tail]

private theorem edgeWeight_support {a a' b v c : ℕ} (h : edgeWeight a a' b v c ≠ 0) :
    (a' ≤ b ∧ b ≤ a) ∧ (v ≤ c ∧ c ≤ b) ∧ (0 < v → v < b) := by
  unfold edgeWeight intervalWeight at h
  split_ifs at h <;> try norm_num at h
  all_goals omega

private theorem signedRows_support {B m : ℕ} {a b c : Rows B m}
    (h : signedRows a b c ≠ 0) (i : ℕ) :
    (rowAt a (i+1) ≤ rowAt b i ∧ rowAt b i ≤ rowAt a i) ∧
      (rowAt b (i+1) ≤ rowAt c i ∧ rowAt c i ≤ rowAt b i) ∧
      (0 < rowAt b (i+1) → rowAt b (i+1) < rowAt b i) := by
  by_cases hi : i < m
  · rw [signedRows_eq_prod] at h
    have he : edgeWeight (rowAt a i) (rowAt a (i+1)) (rowAt b i) (rowAt b (i+1))
        (rowAt c i) ≠ 0 := by
      intro he
      apply h
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨i,hi⟩) (by simp [he])
    exact edgeWeight_support he
  · have hn : ¬ i+1 < m := by omega
    simp [rowAt, hi, hn]

private theorem strip_card_rows {a b : YoungDiagram} {m : ℕ} (hm : a.colLen 0 ≤ m) :
    (a.cells \ b.cells).card = ∑ i : Fin m, (a.rowLen i - b.rowLen i) := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => a.rowLen i - b.rowLen i)]
  have hs : (↑(a.cells \ b.cells) : Set (ℕ × ℕ)).MapsTo Prod.fst (↑(Finset.range m) : Set ℕ) := by
    rintro ⟨i,j⟩ hp
    have hi := YoungDiagram.mem_iff_lt_colLen.mp
      (a.up_left_mem (i1 := i) (j1 := 0) le_rfl (Nat.zero_le j) (Finset.mem_sdiff.mp hp).1)
    exact Finset.mem_range.mpr (hi.trans_le hm)
  rw [Finset.card_eq_sum_card_fiberwise hs]
  apply Finset.sum_congr rfl
  intro i _
  have he : (a.cells \ b.cells).filter (fun p => p.1 = i) =
      {i} ×ˢ Finset.Ico (b.rowLen i) (a.rowLen i) := by
    ext ⟨k,j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨rfl, mem_strip.mp h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨mem_strip.mpr h,rfl⟩
  simp [he]

private theorem freeMark_row_iff {a b : YoungDiagram} (hi : Interlaces a b)
    {i j : ℕ} : (i,j) ∈ freeMarks a b ↔
      j = b.rowLen i ∧ a.rowLen (i+1) < j ∧ j < a.rowLen i := by
  classical
  simp only [freeMarks, Finset.mem_filter, mem_strip, FreeMark, ForcedPrime, ForcedPlain]
  have h := hi i
  omega

private theorem stripStarts_rows {a b : YoungDiagram} (hb : IsStrict b) (hi : Interlaces a b)
    {m : ℕ} (hm : a.colLen 0 ≤ m) :
    stripStarts a b =
      ∑ i : Fin m, if a.rowLen (i+1) < b.rowLen i ∧ b.rowLen i < a.rowLen i then 1 else 0 := by
  classical
  rw [← freeMarks_card hb hi, Fin.sum_univ_eq_sum_range (fun i =>
    if a.rowLen (i+1) < b.rowLen i ∧ b.rowLen i < a.rowLen i then 1 else 0),
    ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  let f : ℕ ↪ ℕ × ℕ := ⟨fun i => (i,b.rowLen i), fun _ _ h => congrArg Prod.fst h⟩
  rw [← Finset.card_map f]
  congr 1
  ext ⟨i,j⟩
  rw [freeMark_row_iff hi, Finset.mem_map]
  constructor
  · rintro ⟨rfl, hh, h⟩
    have hp : (i, 0) ∈ a := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hp).trans_le hm),hh,h⟩,rfl⟩
  · rintro ⟨k,hk,he⟩
    change (k,b.rowLen k) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,(Finset.mem_filter.mp hk).2⟩

private noncomputable def branchWeight (a b : YoungDiagram) : ℚ := by
  classical
  exact if b ∈ branchShapes a then 2 ^ stripStarts a b else 0

private theorem branchWeight_eq {a b : YoungDiagram} (hb : b ∈ branchShapes a) :
    branchWeight a b = 2 ^ stripStarts a b := by
  classical
  simp [branchWeight, hb]

private theorem branchWeight_of_notMem {a b : YoungDiagram} (hb : b ∉ branchShapes a) :
    branchWeight a b = 0 := by
  classical
  simp [branchWeight, hb]

private theorem branchWeight_prod {a b : YoungDiagram} (hb : b ∈ branchShapes a)
    {m : ℕ} (hm : a.colLen 0 ≤ m) :
    branchWeight a b =
      ∏ i : Fin m, intervalWeight (a.rowLen i) (a.rowLen (i+1)) (b.rowLen i) := by
  classical
  obtain ⟨hle, hs, hi⟩ := mem_branchShapes.mp hb
  rw [branchWeight_eq hb, stripStarts_rows hs hi hm, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [intervalWeight, if_pos (show a.rowLen (i+1) ≤ b.rowLen i ∧ b.rowLen i ≤ a.rowLen i from
    ⟨hi i,rowLen_le_of_le hle i⟩)]
  split <;> norm_num

private theorem signedRows_diagrams {a b c : YoungDiagram} {m B : ℕ}
    (hA : a.rowLen 0 ≤ B) (hB : b.rowLen 0 ≤ B) (hC : c.rowLen 0 ≤ B)
    (hmA : a.colLen 0 ≤ m) (hmB : b.colLen 0 ≤ m) (hmC : c.colLen 0 ≤ m)
    (hb : IsStrict b) (hc : IsStrict c) :
    signedRows (rowVector a hA : Rows B m) (rowVector b hB) (rowVector c hC) =
      (-1 : ℚ) ^ (a.cells \ b.cells).card * branchWeight a b * branchWeight b c := by
  classical
  by_cases hboth : b ∈ branchShapes a ∧ c ∈ branchShapes b
  · obtain ⟨hba,hcb⟩ := hboth
    rw [signedRows_eq_prod, strip_card_rows hmA, branchWeight_prod hba hmA,
      branchWeight_prod hcb hmB, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hs : b.rowLen (i+1) = 0 ∨ b.rowLen (i+1) < b.rowLen i := by
      by_cases hz : b.rowLen (i+1) = 0
      · exact Or.inl hz
      · exact Or.inr (strict_iff_row.mp hb i (i+1) (Nat.lt_succ_self _) (by omega))
    simp only [rowAt_rowVector hA hmA, rowAt_rowVector hB hmB, rowAt_rowVector hC hmC,
      edgeWeight, if_pos hs, mul_assoc]
  · have hzero : signedRows (rowVector a hA : Rows B m) (rowVector b hB) (rowVector c hC) = 0 := by
      by_contra hn
      have he (i : ℕ) := signedRows_support hn i
      simp only [rowAt_rowVector hA hmA,rowAt_rowVector hB hmB,rowAt_rowVector hC hmC] at he
      exact hboth ⟨mem_branchShapes.mpr ⟨diagram_le_of_rows (fun i => (he i).1.2),hb,
        fun i => (he i).1.1⟩, mem_branchShapes.mpr ⟨diagram_le_of_rows (fun i => (he i).2.1.2),hc,
        fun i => (he i).2.1.1⟩⟩
    rw [hzero]
    push_neg at hboth
    by_cases hm : b ∈ branchShapes a
    · simp [branchWeight_of_notMem (hboth hm)]
    · simp [branchWeight_of_notMem hm]

private theorem inverseBranchWeight {a c : YoungDiagram} (ha : IsStrict a) (hc : IsStrict c)
    (hca : c ≤ a) :
    by classical exact (∑ b ∈ (subdiagrams a).filter IsStrict,
      (-1 : ℚ) ^ (a.cells \ b.cells).card * branchWeight a b * branchWeight b c) =
      if a = c then 1 else 0 := by
  classical
  let B := a.rowLen 0
  let m := a.colLen 0
  let av : Rows B m := rowVector a le_rfl
  let cv : Rows B m := rowVector c (rowLen_le_of_le hca 0)
  let S := (Finset.univ : Finset (Rows B m)).filter fun b =>
    StrictRows b ∧ ∀ i, rowAt b i ≤ rowAt av i
  have hS : (∑ b ∈ S, signedRows av b cv) = ∑ b : Rows B m, signedRows av b cv := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb
    by_contra hne
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (signedRows_support hne i).2.2,
      fun i => (signedRows_support hne i).1.2⟩)
  have hev (b : Rows B m) (hb : b ∈ S) : diagramOfRows b ((Finset.mem_filter.mp hb).2.1) ≤ a :=
    diagram_le_of_rows (fun i => by
      rw [rowLen_diagramOfRows, ← rowAt_rowVector (m := m) (B := B) (a := a) le_rfl le_rfl]
      exact (Finset.mem_filter.mp hb).2.2 i)
  have he : (∑ b ∈ S, signedRows av b cv) =
      ∑ b ∈ (subdiagrams a).filter IsStrict,
        (-1 : ℚ) ^ (a.cells \ b.cells).card * branchWeight a b * branchWeight b c := by
    apply Finset.sum_bij (fun b hb => diagramOfRows b ((Finset.mem_filter.mp hb).2.1))
    · intro b hb
      exact Finset.mem_filter.mpr ⟨mem_subdiagrams_iff.mpr (hev b hb), strict_diagramOfRows _ _⟩
    · intro x hx y hy h
      funext i
      apply Fin.ext
      have hi := congrArg (fun d : YoungDiagram => d.rowLen i) h
      simpa [rowLen_diagramOfRows, rowAt, i.isLt] using hi
    · intro b hb
      have hba := mem_subdiagrams_iff.mp (Finset.mem_filter.mp hb).1
      let bv : Rows B m := rowVector b (rowLen_le_of_le hba 0)
      have hsb : StrictRows bv := rowVector_strict _ (rowCount_le hba) (Finset.mem_filter.mp hb).2
      have hmem : bv ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsb,fun i => by
        simp only [bv, av, rowAt_rowVector _ (rowCount_le hba), rowAt_rowVector _ (le_rfl : a.colLen 0 ≤ m)]
        exact rowLen_le_of_le hba i⟩
      refine ⟨bv,hmem, le_antisymm ?_ ?_⟩ <;> apply diagram_le_of_rows <;> intro i <;>
        simp [bv, rowLen_diagramOfRows, rowAt_rowVector _ (rowCount_le hba)]
    · intro b hb
      let d₀ := diagramOfRows b ((Finset.mem_filter.mp hb).2.1)
      have hda : d₀ ≤ a := hev b hb
      have hrow : rowVector (m := m) d₀ (rowLen_le_of_le hda 0) = b :=
        rowVector_diagramOfRows _ _ _
      change signedRows av b cv =
        (-1 : ℚ) ^ (a.cells \ d₀.cells).card * branchWeight a d₀ * branchWeight d₀ c
      calc
        signedRows av b cv = signedRows av (rowVector d₀ (rowLen_le_of_le hda 0)) cv :=
          congrArg (fun v => signedRows av v cv) hrow.symm
        _ = _ := signedRows_diagrams le_rfl (rowLen_le_of_le hda 0) (rowLen_le_of_le hca 0)
          le_rfl (rowCount_le hda) (rowCount_le hca) (strict_diagramOfRows _ _) hc
  rw [← he,hS,sum_signedRows av cv
    (rowVector_strict _ le_rfl ha) (rowVector_strict _ (rowCount_le hca) hc)]
  have hiff : av = cv ↔ a = c := by
    constructor
    · intro h
      have hr (i : ℕ) := congrArg (fun v => rowAt v i) h
      simp only [av, cv, rowAt_rowVector _ (le_rfl : a.colLen 0 ≤ m),
        rowAt_rowVector _ (rowCount_le hca)] at hr
      exact le_antisymm (diagram_le_of_rows fun i => (hr i).le)
        (diagram_le_of_rows fun i => (hr i).ge)
    · rintro rfl
      rfl
  exact if_congr hiff rfl rfl


private abbrev StrictDiagram := {a : YoungDiagram // IsStrict a}

private noncomputable def strictBelow (a : StrictDiagram) : Finset StrictDiagram := by
  classical
  exact ((subdiagrams a.val).filter IsStrict).attach.map
    ⟨(fun (b : ↑((subdiagrams a.val).filter IsStrict)) =>
      (⟨b.val, (Finset.mem_filter.mp b.property).2⟩ : StrictDiagram)),
      fun _ _ h => Subtype.ext (congrArg (fun b : StrictDiagram => b.val) h)⟩

private theorem mem_strictBelow {a b : StrictDiagram} :
    b ∈ strictBelow a ↔ b.val ≤ a.val := by
  classical
  constructor
  · rw [strictBelow, Finset.mem_map]
    rintro ⟨x,_,rfl⟩
    exact mem_subdiagrams_iff.mp (Finset.mem_filter.mp x.property).1
  · intro hab
    let x : ↑((subdiagrams a.val).filter IsStrict) :=
      ⟨b.val, Finset.mem_filter.mpr ⟨mem_subdiagrams_iff.mpr hab,b.property⟩⟩
    rw [strictBelow, Finset.mem_map]
    refine ⟨x,Finset.mem_attach _ _,?_⟩
    apply Subtype.ext
    rfl

private theorem sum_strictBelow {M : Type*} [AddCommMonoid M]
    (a : StrictDiagram) (f : YoungDiagram → M) :
    by classical exact (∑ b ∈ strictBelow a, f b.val) = ∑ b ∈ ((subdiagrams a.val).filter IsStrict : Finset YoungDiagram), f b := by
  classical
  rw [strictBelow, Finset.sum_map]
  exact Finset.sum_attach _ f

private theorem strip_size_add {a b c : YoungDiagram} (hba : b ≤ a) (hcb : c ≤ b) :
    (a.cells \ b.cells).card + (b.cells \ c.cells).card = (a.cells \ c.cells).card := by
  have hb := YoungDiagram.cells_subset_iff.mpr hba
  have hc := YoungDiagram.cells_subset_iff.mpr hcb
  rw [Finset.card_sdiff_of_subset hb, Finset.card_sdiff_of_subset hc,
    Finset.card_sdiff_of_subset (hc.trans hb)]
  have hab := Finset.card_le_card hb
  have hbc := Finset.card_le_card hc
  omega

private abbrev strictStripSize (a b : StrictDiagram) := (a.val.cells \ b.val.cells).card

private noncomputable def transfer {M : Type*} [AddCommMonoid M] [Module ℚ M] (j : ℕ) :
    Module.End ℚ (StrictDiagram → M) where
  toFun f a := ∑ b ∈ strictBelow a, (if strictStripSize a b = j then branchWeight a.val b.val else 0) • f b
  map_add' f g := by
    ext a
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    ext a
    simp [Finset.smul_sum, smul_comm q]

private theorem transfer_apply {M : Type*} [AddCommMonoid M] [Module ℚ M] (j : ℕ)
    (f : StrictDiagram → M) (a : StrictDiagram) :
    transfer j f a = ∑ b ∈ strictBelow a,
      (if strictStripSize a b = j then branchWeight a.val b.val else 0) • f b := rfl

private theorem branchWeight_self (a : StrictDiagram) : branchWeight a.val a.val = 1 := by
  classical
  have hb : a.val ∈ branchShapes a.val := mem_branchShapes.mpr
    ⟨le_rfl,a.property, fun i => a.val.rowLen_anti i (i+1) (Nat.le_succ i)⟩
  rw [branchWeight_eq hb]
  simp [stripStarts, removedColumns]

private theorem transfer_zero {M : Type*} [AddCommMonoid M] [Module ℚ M] :
    transfer (M := M) 0 = 1 := by
  classical
  ext f a
  rw [transfer_apply]
  have ha : a ∈ strictBelow a := mem_strictBelow.mpr le_rfl
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [branchWeight_self]
  · intro b hb hne
    have hab := YoungDiagram.cells_subset_iff.mpr (mem_strictBelow.mp hb)
    have hz : strictStripSize a b ≠ 0 := by
      intro h
      have hc := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
      exact hne (Subtype.ext (le_antisymm (YoungDiagram.cells_subset_iff.mp hab)
        (YoungDiagram.cells_subset_iff.mp hc)))
    simp [hz]

private theorem transfer_strip {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (j : ℕ) (f : StrictDiagram → M) (a : StrictDiagram) :
    by classical exact transfer j f a = ∑ b ∈ ((strictBelow a).filter
        (fun b => b.val ∈ branchShapes a.val ∧ strictStripSize a b = j)),
      (2 : ℚ) ^ stripStarts a.val b.val • f b := by
  classical
  rw [transfer_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b.val ∈ branchShapes a.val
  · simp [hb, branchWeight_eq hb, ite_smul]
  · simp [hb, branchWeight_of_notMem hb]

private theorem transfer_convolution_apply {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (r : ℕ) (f : StrictDiagram → M) (a : StrictDiagram) :
    ((∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) • (transfer (M := M) i * transfer (r-i))) : Module.End ℚ (StrictDiagram → M)) f a =
      if r = 0 then f a else 0 := by
  classical
  let S := strictBelow a
  let q (i : ℕ) (x y : StrictDiagram) : ℚ :=
    if strictStripSize x y = i then branchWeight x.val y.val else 0
  have hzero {i : ℕ} {b c : StrictDiagram} (h : c ∉ strictBelow b) : q i b c = 0 := by
    have hn : c.val ∉ branchShapes b.val := by
      intro hc
      exact h (mem_strictBelow.mpr (mem_branchShapes.mp hc).1)
    simp [q, branchWeight_of_notMem hn]
  have hterm (i : ℕ) :
      ((((-1 : ℚ)^i) • (transfer (M := M) i * transfer (r-i))) : Module.End ℚ (StrictDiagram → M)) f a =
      ∑ b ∈ S, ∑ c ∈ S, (((-1 : ℚ)^i) * q i a b * q (r-i) b c) • f c := by
    change ((-1 : ℚ)^i) • transfer i (transfer (r-i) f) a = _
    simp only [transfer_apply, Finset.smul_sum, smul_smul, mul_assoc]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_subset
    · intro c hc
      exact mem_strictBelow.mpr ((mem_strictBelow.mp hc).trans (mem_strictBelow.mp hb))
    · intro c _ hc
      change (((-1 : ℚ)^i) * (q i a b * q (r-i) b c)) • f c = 0
      rw [hzero hc, mul_zero, mul_zero, zero_smul]
  have hinner {b c : StrictDiagram} (hb : b ∈ S) :
      (∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) * q i a b * q (r-i) b c) =
      if strictStripSize a c = r then
        ((-1 : ℚ) ^ strictStripSize a b) * branchWeight a.val b.val * branchWeight b.val c.val
      else 0 := by
    by_cases hc : c ∈ strictBelow b
    · have hsize := strip_size_add (mem_strictBelow.mp hb) (mem_strictBelow.mp hc)
      change strictStripSize a b + strictStripSize b c = strictStripSize a c at hsize
      by_cases hr : strictStripSize a c = r
      · have hi : strictStripSize a b ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
        rw [if_pos hr, Finset.sum_eq_single_of_mem _ hi]
        · have he : strictStripSize b c = r - strictStripSize a b := by omega
          simp [q, he]
        · intro i _ hi'
          simp [q, Ne.symm hi']
      · rw [if_neg hr]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        by_cases he : strictStripSize a b = i
        · have hn : strictStripSize b c ≠ r-i := by omega
          simp [q, he, hn]
        · simp [q, he]
    · have hbc : branchWeight b.val c.val = 0 :=
        branchWeight_of_notMem (fun h => hc (mem_strictBelow.mpr (mem_branchShapes.mp h).1))
      simp [hzero hc, hbc]
  have hinv {c : StrictDiagram} (hc : c ∈ S) :
      (∑ b ∈ S, ((-1 : ℚ) ^ strictStripSize a b) * branchWeight a.val b.val * branchWeight b.val c.val)
        = if a = c then 1 else 0 := by
    rw [sum_strictBelow a
      (fun b => ((-1 : ℚ) ^ (a.val.cells \ b.cells).card) * branchWeight a.val b * branchWeight b c.val)]
    rw [inverseBranchWeight a.property c.property (mem_strictBelow.mp hc)]
    by_cases h : a = c
    · simp [h]
    · have hn : a.val ≠ c.val := fun he => h (Subtype.ext he)
      rw [if_neg hn, if_neg h]
  calc
    _ = ∑ i ∈ Finset.range (r+1), ∑ b ∈ S, ∑ c ∈ S,
        (((-1 : ℚ)^i) * q i a b * q (r-i) b c) • f c := by
          simp only [LinearMap.sum_apply, Finset.sum_apply, hterm]
    _ = ∑ c ∈ S, ∑ b ∈ S, ∑ i ∈ Finset.range (r+1),
        (((-1 : ℚ)^i) * q i a b * q (r-i) b c) • f c := by
          calc
            _ = ∑ b ∈ S, ∑ i ∈ Finset.range (r+1), ∑ c ∈ S, _ := Finset.sum_comm
            _ = ∑ b ∈ S, ∑ c ∈ S, ∑ i ∈ Finset.range (r+1), _ :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
    _ = ∑ c ∈ S, (if strictStripSize a c = r then if a = c then (1 : ℚ) else 0 else 0) • f c := by
          apply Finset.sum_congr rfl
          intro c hc
          have he : (∑ b ∈ S, ∑ i ∈ Finset.range (r+1),
              ((-1 : ℚ)^i) * q i a b * q (r-i) b c) =
                if strictStripSize a c = r then if a = c then 1 else 0 else 0 := by
            by_cases hz : strictStripSize a c = r
            · rw [if_pos hz, ← hinv hc]
              exact Finset.sum_congr rfl (fun b hb => (hinner hb).trans (if_pos hz))
            · rw [if_neg hz]
              exact Finset.sum_eq_zero (fun b hb => (hinner hb).trans (if_neg hz))
          simp only [← Finset.sum_smul]
          exact congrArg (fun q : ℚ => q • f c) he
    _ = _ := by
          rw [Finset.sum_eq_single_of_mem a (mem_strictBelow.mpr le_rfl)]
          · by_cases h : r = 0
            · simp [strictStripSize, h]
            · simp [strictStripSize, h, Ne.symm h]
          · intro b _ h
            simp [Ne.symm h]

open MvPolynomial

private def splitIndex (n r : ℕ) : Fin (n+r) ≃ Fin r ⊕ Fin n :=
  finSumFinEquiv.symm.trans (Equiv.sumComm _ _)

private noncomputable def splitPoly (n r : ℕ) :
    MvPolynomial (Fin (n+r)) ℚ →+* MvPolynomial (Fin r) (MvPolynomial (Fin n) ℚ) :=
  (sumRingEquiv ℚ (Fin r) (Fin n)).toRingHom.comp (rename (splitIndex n r)).toRingHom

private theorem splitPoly_C (n r : ℕ) (q : ℚ) :
    splitPoly n r (C q) = C (C q) := by
  simp [splitPoly]

private theorem splitPoly_X_base {n r : ℕ} (i : Fin n) :
    splitPoly n r (X (Fin.castAdd r i)) = C (X i) := by
  simp [splitPoly, splitIndex]

private theorem splitPoly_X_extra {n r : ℕ} (i : Fin r) :
    splitPoly n r (X (Fin.natAdd n i)) = X i := by
  simp [splitPoly, splitIndex]

private theorem splitPoly_rename {n r : ℕ} (p : MvPolynomial (Fin (n+r)) ℚ) :
    splitPoly n (r+1) (rename Fin.castSucc p) = rename Fin.castSucc (splitPoly n r p) := by
  let f := (splitPoly n (r+1)).comp (rename (R := ℚ) (@Fin.castSucc (n+r))).toRingHom
  let g := (rename (R := MvPolynomial (Fin n) ℚ) (@Fin.castSucc r)).toRingHom.comp (splitPoly n r)
  change f p = g p
  have he : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [f, g, splitPoly_C]
    · intro i
      obtain ⟨x,hx⟩ := finSumFinEquiv.surjective i
      rcases x with j | j
      · have hj : Fin.castAdd r j = i := hx
        have hcast : (Fin.castSucc (Fin.castAdd r j) : Fin (n+(r+1))) = Fin.castAdd (r+1) j := rfl
        simp [f, g, ← hj, hcast, splitPoly_X_base]
      · have hj : Fin.natAdd n j = i := hx
        have hcast : (Fin.castSucc (Fin.natAdd n j) : Fin (n+(r+1))) = Fin.natAdd n j.castSucc := rfl
        simp [f, g, ← hj, hcast, splitPoly_X_extra]
  rw [he]

private theorem splitPoly_X_last (n r : ℕ) :
    splitPoly n (r+1) (X (Fin.last (n+r))) = X (Fin.last r) :=
  splitPoly_X_extra (Fin.last r)

private noncomputable def exponentVector {r : ℕ} (u : Fin r → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm u

private theorem exponentVector_apply {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    exponentVector u i = u i := rfl

private theorem last_notMem_castSucc {r : ℕ} : Fin.last r ∉ Set.range (@Fin.castSucc r) := by
  rintro ⟨i,hi⟩
  have h := congrArg Fin.val hi
  exact (Nat.ne_of_lt i.isLt) h

private theorem coeff_rename_mul_last {R : Type*} [CommSemiring R]
    {r : ℕ} (u : Fin (r+1) → ℕ) (p : MvPolynomial (Fin r) R) (k : ℕ) :
    coeff (exponentVector u) (rename Fin.castSucc p * X (Fin.last r) ^ k) =
      if k = u (Fin.last r) then coeff (exponentVector (u ∘ Fin.castSucc)) p else 0 := by
  classical
  let s := Finsupp.single (Fin.last r) k
  have hle : s ≤ exponentVector u ↔ k ≤ u (Fin.last r) := by
    constructor
    · intro h
      simpa [s, exponentVector_apply] using h (Fin.last r)
    · intro h i
      by_cases hi : i = Fin.last r
      · simpa [hi, s, exponentVector_apply] using h
      · simp [s, Finsupp.single_eq_of_ne hi]
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  change (if s ≤ exponentVector u then _ else _) = _
  simp only [mul_one, hle]
  by_cases hk : k = u (Fin.last r)
  · rw [if_pos hk.le, if_pos hk]
    have hm : exponentVector u - s = (exponentVector (u ∘ Fin.castSucc)).mapDomain Fin.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Finsupp.mapDomain_of_notMem_range, last_notMem_castSucc, exponentVector_apply, s, hk]
      · rw [Finsupp.mapDomain_apply (Fin.castSucc_injective r)]
        simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), s, exponentVector_apply]
    rw [hm, coeff_rename_mapDomain _ (Fin.castSucc_injective r)]
  · rw [if_neg hk]
    split_ifs with h <;> try rfl
    apply MvPolynomial.coeff_rename_eq_zero
    intro v hv
    have hz := congrArg (fun u : Fin (r+1) →₀ ℕ => u (Fin.last r)) hv
    have hp := Finsupp.mapDomain_of_notMem_range (f := @Fin.castSucc r) v (Fin.last r) last_notMem_castSucc
    rw [hp] at hz
    simp only [Finsupp.tsub_apply, exponentVector_apply, s, Finsupp.single_eq_same] at hz
    omega


private def Admissible {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val ≤ (σ i).val + 1

private abbrev AdmissiblePerm (n : ℕ) := {σ : Equiv.Perm (Fin n) // Admissible σ}

private noncomputable instance (n : ℕ) : Fintype (AdmissiblePerm n) := by
  classical
  exact Subtype.fintype _

private theorem admissible_inv_prefix {n : ℕ} (σ : AdmissiblePerm (n+1)) {j : Fin (n+1)}
    (hj : j < σ.val 0) : (σ.val.symm j).val = j.val + 1 := by
  obtain ⟨j,hjn⟩ := j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let i := σ.val.symm ⟨j,hjn⟩
    have hei : σ.val i = ⟨j,hjn⟩ := σ.val.apply_symm_apply _
    have hle := σ.property i
    change i.val ≤ (σ.val i).val + 1 at hle
    rw [hei] at hle
    change i.val ≤ j + 1 at hle
    change i.val = j + 1
    by_contra! hn
    have hil : i.val ≤ j := by omega
    by_cases hiz : i.val = 0
    · have h0 : i = 0 := Fin.ext hiz
      rw [h0] at hei
      exact (Fin.ne_of_lt hj) hei.symm
    · let j' : Fin (n+1) := ⟨i.val-1,by omega⟩
      have hlt : j'.val < j := by change i.val - 1 < j; omega
      have hj' : j' < σ.val 0 := lt_trans (show j' < ⟨j,hjn⟩ from hlt) hj
      have hu := ih j'.val hlt j'.isLt hj'
      have hsame : σ.val.symm j' = i := Fin.ext (by
        change (σ.val.symm j').val = i.val
        change (σ.val.symm j').val = i.val - 1 + 1 at hu
        omega)
      have hcontra : j' = ⟨j,hjn⟩ := by rw [← hei, ← hsame, Equiv.apply_symm_apply]
      exact (Fin.ne_of_lt (show j' < ⟨j,hjn⟩ from hlt)) hcontra

private theorem admissible_prefix {n : ℕ} (σ : AdmissiblePerm (n+1)) {i : Fin (n+1)}
    (hi : 0 < i.val) (hik : i ≤ σ.val 0) : (σ.val i).val + 1 = i.val := by
  let j : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
  have hj : j < σ.val 0 := by
    change i.val - 1 < (σ.val 0).val
    change i.val ≤ (σ.val 0).val at hik
    omega
  have h := admissible_inv_prefix σ hj
  have hi' : σ.val.symm j = i := Fin.ext (h.trans (by change i.val - 1 + 1 = i.val; omega))
  have he : σ.val i = j := by calc
    σ.val i = σ.val (σ.val.symm j) := congrArg σ.val hi'.symm
    _ = j := σ.val.apply_symm_apply j
  rw [he]
  change i.val - 1 + 1 = i.val
  omega

private def tailIndices {n : ℕ} (k : Fin (n+1)) :
    Fin (n-k.val) ≃ {i : Fin (n+1) // k < i} where
  toFun j := ⟨⟨k.val+1+j.val,by have := j.isLt; omega⟩,by
    change k.val < k.val+1+j.val
    omega⟩
  invFun i := ⟨i.val.val-(k.val+1),by
    have hp : k.val < i.val.val := i.property
    have hn := i.val.isLt
    omega⟩
  left_inv j := Fin.ext (by dsimp; omega)
  right_inv i := Subtype.ext (Fin.ext (by
    have hp : k.val < i.val.val := i.property
    dsimp
    omega))

private theorem tailIndices_val {n : ℕ} (k : Fin (n+1)) (j : Fin (n-k.val)) :
    ((tailIndices k j).val).val = k.val + 1 + j.val := rfl

private def prependCycle {n : ℕ} (k : Fin (n+1)) (τ : Equiv.Perm (Fin (n-k.val))) :
    Equiv.Perm (Fin (n+1)) :=
  τ.extendDomain (tailIndices k) * k.cycleRange⁻¹

private theorem prependCycle_zero {n : ℕ} (k : Fin (n+1)) (τ : Equiv.Perm (Fin (n-k.val))) :
    prependCycle k τ 0 = k := by
  change τ.extendDomain (tailIndices k) (k.cycleRange.symm 0) = k
  rw [Fin.cycleRange_symm_zero,
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (lt_irrefl k)]

private theorem prependCycle_prefix {n : ℕ} (k : Fin (n+1)) (τ : Equiv.Perm (Fin (n-k.val)))
    {i : Fin (n+1)} (hi : 0 < i.val) (hik : i ≤ k) :
    (prependCycle k τ i).val + 1 = i.val := by
  let j : Fin (n+1) := ⟨i.val - 1,by have := i.isLt; omega⟩
  have hj : j < k := by
    change i.val ≤ k.val at hik
    change i.val - 1 < k.val
    omega
  have hj' : k.cycleRange j = i := Fin.ext
    ((Fin.coe_cycleRange_of_lt hj).trans (by change i.val - 1 + 1 = i.val; omega))
  have hj'' : k.cycleRange.symm i = j := by rw [← hj', Equiv.symm_apply_apply]
  change (τ.extendDomain (tailIndices k) (k.cycleRange.symm i)).val + 1 = i.val
  rw [hj'',
    Equiv.Perm.extendDomain_apply_not_subtype _ _ hj.le.not_gt]
  change i.val - 1 + 1 = i.val
  omega

private theorem prependCycle_tail {n : ℕ} (k : Fin (n+1)) (τ : Equiv.Perm (Fin (n-k.val)))
    (i : Fin (n-k.val)) :
    prependCycle k τ (tailIndices k i).val = (tailIndices k (τ i)).val := by
  have h := Fin.cycleRange_of_gt (tailIndices k i).property
  have h' := congrArg k.cycleRange.symm h
  rw [Equiv.symm_apply_apply] at h'
  change τ.extendDomain (tailIndices k) (k.cycleRange.symm (tailIndices k i).val) = _
  rw [← h',
    Equiv.Perm.extendDomain_apply_image]

private theorem prependCycle_admissible {n : ℕ} (k : Fin (n+1)) (τ : AdmissiblePerm (n-k.val)) :
    Admissible (prependCycle k τ.val) := by
  intro i
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hk : i ≤ k
  · exact (prependCycle_prefix k τ.val (Fin.pos_iff_ne_zero.mpr h0) hk).ge
  · have hi : k < i := lt_of_not_ge hk
    obtain ⟨j,hj⟩ := (tailIndices k).surjective ⟨i,hi⟩
    have he : (tailIndices k j).val = i := congrArg Subtype.val hj
    rw [← he, prependCycle_tail, tailIndices_val, tailIndices_val]
    have h := τ.property j
    omega

private theorem admissible_tail_iff {n : ℕ} (σ : AdmissiblePerm (n+1)) (i : Fin (n+1)) :
    σ.val 0 < i ↔ σ.val 0 < σ.val i := by
  constructor
  · intro h
    by_contra! h'
    obtain he | hl := h'.eq_or_lt
    · have hi : i = 0 := σ.val.injective he
      rw [hi] at h
      exact (not_lt_of_ge (Fin.zero_le _)) h
    · have hpre := admissible_inv_prefix σ hl
      rw [Equiv.symm_apply_apply] at hpre
      change (σ.val i).val < (σ.val 0).val at hl
      change (σ.val 0).val < i.val at h
      omega
  · intro h
    by_contra! h'
    by_cases hi : i = 0
    · simpa [hi] using h
    · have hpre := admissible_prefix σ (Fin.pos_iff_ne_zero.mpr hi) h'
      change (σ.val 0).val < (σ.val i).val at h
      change i.val ≤ (σ.val 0).val at h'
      omega

private theorem prependCycle_bijective (n : ℕ) : Function.Bijective
    (fun S : Σ k : Fin (n+1), AdmissiblePerm (n-k.val) =>
      (⟨prependCycle S.1 S.2.val, prependCycle_admissible S.1 S.2⟩ : AdmissiblePerm (n+1))) := by
  constructor
  · rintro ⟨k,τ⟩ ⟨k',τ'⟩ h
    have h' := congrArg Subtype.val h
    have hk := congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ 0) h'
    simp only [prependCycle_zero] at hk
    subst k'
    have ht : τ = τ' := by
      apply Subtype.ext
      ext i
      have he := congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ (tailIndices k i).val) h'
      simp only [prependCycle_tail] at he
      exact congrArg Fin.val ((tailIndices k).injective (Subtype.ext he))
    subst τ'
    rfl
  · intro σ
    let k := σ.val 0
    let e := tailIndices k
    let τ := e.symm.permCongr (σ.val.subtypeEquiv (admissible_tail_iff σ))
    have ht (j : Fin (n-k.val)) : (e (τ j)).val = σ.val (e j).val := by
      simp [τ, Equiv.permCongr_apply, Equiv.subtypeEquiv]
    have had : Admissible τ := by
      intro i
      have h := σ.property (e i).val
      have he := congrArg Fin.val (ht i)
      change k.val+1+(τ i).val = _ at he
      change k.val+1+i.val ≤ _ at h
      omega
    refine ⟨⟨k,⟨τ,had⟩⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change prependCycle k τ i = σ.val i
    by_cases h0 : i = 0
    · simp [h0, prependCycle_zero, k]
    by_cases hi : i ≤ k
    · apply Fin.ext
      have h₁ := prependCycle_prefix k τ (Fin.pos_iff_ne_zero.mpr h0) hi
      have h₂ := admissible_prefix σ (Fin.pos_iff_ne_zero.mpr h0) hi
      omega
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,lt_of_not_ge hi⟩
      have he : (e j).val = i := congrArg Subtype.val hj
      rw [← he]
      exact (prependCycle_tail k τ j).trans (ht j)

private noncomputable def admissiblePermEquiv (n : ℕ) :
    (Σ k : Fin (n+1), AdmissiblePerm (n-k.val)) ≃ AdmissiblePerm (n+1) :=
  Equiv.ofBijective _ (prependCycle_bijective n)

private theorem sign_prependCycle {n : ℕ} (k : Fin (n+1)) (τ : Equiv.Perm (Fin (n-k.val))) :
    Equiv.Perm.sign (prependCycle k τ) = Equiv.Perm.sign τ * (-1) ^ k.val := by
  rw [prependCycle, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_inv,
    Fin.sign_cycleRange]


open MvPolynomial

private def degreeAt {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) : ℕ :=
  (σ i).val + 1 - i.val

private theorem degreeWord_prependCycle {n : ℕ} (k : Fin (n+1))
    (τ : Equiv.Perm (Fin (n-k.val))) :
    List.ofFn (degreeAt (prependCycle k τ)) =
      (k.val+1) :: (List.replicate k.val 0 ++ List.ofFn (degreeAt τ)) := by
  have hk : k.val ≤ n := by have := k.isLt; omega
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    cases i with
    | zero =>
      change degreeAt (prependCycle k τ) 0 = _
      simp [degreeAt, prependCycle_zero]
    | succ j =>
      have hj : j + 1 < n+1 := by simpa using hi
      change degreeAt (prependCycle k τ) ⟨j+1,hj⟩ = _
      rw [List.getElem_cons_succ]
      by_cases hc : j < k.val
      · have hh : j < (List.replicate k.val (0 : ℕ)).length := by simpa using hc
        rw [List.getElem_append_left hh, List.getElem_replicate]
        have he := prependCycle_prefix k τ
          (i := (⟨j+1,hj⟩ : Fin (n+1))) (by simp) (by change j+1 ≤ k.val; omega)
        simp [degreeAt, he]
      · have hh : (List.replicate k.val (0 : ℕ)).length ≤ j := by simpa using Nat.le_of_not_gt hc
        rw [List.getElem_append_right hh]
        simp only [List.length_replicate, List.getElem_ofFn]
        let l : Fin (n-k.val) := ⟨j-k.val, by omega⟩
        have he : (tailIndices k l).val = (⟨j+1,hj⟩ : Fin (n+1)) := Fin.ext (by
          change k.val + 1 + (j-k.val) = j+1
          omega)
        change degreeAt (prependCycle k τ) _ = degreeAt τ l
        rw [← he]
        simp only [degreeAt, prependCycle_tail, tailIndices_val]
        omega

private noncomputable def alternant {R : Type*} [CommRing R] (r : ℕ) : MvPolynomial (Fin r) R :=
  ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)

private theorem alternant_det {R : Type*} [CommRing R] (r : ℕ) :
    alternant (R := R) r = (Matrix.projVandermonde 1 (X : Fin r → MvPolynomial (Fin r) R)).det := by
  rw [Matrix.det_projVandermonde]
  simp only [alternant, Pi.one_apply, one_mul, ← Finset.filter_lt_eq_Ioi]

private theorem prod_pow_monomial {R : Type*} [CommSemiring R] {r : ℕ} (u : Fin r →₀ ℕ) :
    (∏ i : Fin r, X i ^ u i : MvPolynomial (Fin r) R) = monomial u 1 := by
  classical
  rw [← prod_X_pow_eq_monomial]
  symm
  exact Finset.prod_subset (Finset.subset_univ _) (fun i _ h => by
    rw [Finsupp.notMem_support_iff.mp h, pow_zero])

private theorem le_alternant_degree {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    exponentVector (fun i => (σ i).rev.val) ≤ exponentVector (fun i : Fin r => r - i.val)
      ↔ Admissible σ := by
  change (∀ i : Fin r, exponentVector _ i ≤ exponentVector _ i) ↔ _
  simp only [exponentVector_apply, Admissible, Fin.val_rev]
  constructor <;> intro h i <;> have := h i <;>
    have := i.isLt <;> have := (σ i).isLt <;> omega

private theorem alternant_degree_sub {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    exponentVector (fun i : Fin r => r - i.val) - exponentVector (fun i => (σ i).rev.val) =
      exponentVector (degreeAt σ) := by
  ext i
  simp only [Finsupp.tsub_apply, exponentVector_apply, degreeAt, Fin.val_rev]
  have := i.isLt
  have := (σ i).isLt
  omega

private theorem coeff_alternant_mul {R : Type*} [CommRing R] {r : ℕ}
    (p : MvPolynomial (Fin r) R) :
    coeff (exponentVector (fun i : Fin r => r - i.val)) (alternant r * p) =
      ∑ σ : AdmissiblePerm r, ((Equiv.Perm.sign σ.val : ℤ) : R) *
        coeff (exponentVector (degreeAt σ.val)) p := by
  classical
  rw [alternant_det, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.projVandermonde_apply, Pi.one_apply, one_pow, one_mul,
    Finset.sum_mul, coeff_sum]
  let m := exponentVector (fun i : Fin r => r - i.val)
  have hs (σ : Equiv.Perm (Fin r)) :
      coeff m ((((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r) R) *
        ∏ i : Fin r, X i ^ (σ i).rev.val) * p) =
        if Admissible σ then ((Equiv.Perm.sign σ : ℤ) : R) *
          coeff (exponentVector (degreeAt σ)) p else 0 := by
    let u := exponentVector (fun i => (σ i).rev.val)
    have he : (∏ i : Fin r, X i ^ (σ i).rev.val : MvPolynomial (Fin r) R) = monomial u 1 :=
      prod_pow_monomial u
    rw [he, mul_assoc, ← map_intCast (C : R →+* MvPolynomial (Fin r) R), coeff_C_mul,
      coeff_monomial_mul']
    by_cases hσ : Admissible σ
    · rw [if_pos ((le_alternant_degree σ).mpr hσ), if_pos hσ, one_mul,
        alternant_degree_sub]
    · rw [if_neg (fun h => hσ ((le_alternant_degree σ).mp h)), if_neg hσ, mul_zero]
  change (∑ σ : Equiv.Perm (Fin r), coeff m
    ((((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r) R) *
      ∏ i : Fin r, X i ^ (σ i).rev.val) * p)) = _
  simp_rw [hs]
  rw [← Finset.sum_filter, Finset.sum_subtype]
  intro σ
  simp

private def transferWord {E : Type*} [Monoid E] (A : ℕ → E) : List ℕ → E
  | [] => 1
  | j :: t => transferWord A t * A j

private theorem transferWord_append {E : Type*} [Monoid E] (A : ℕ → E) (l t : List ℕ) :
    transferWord A (l ++ t) = transferWord A t * transferWord A l := by
  induction l with
  | nil => simp [transferWord]
  | cons j l ih => simp [transferWord, ih, mul_assoc]

private theorem transferWord_replicate {E : Type*} [Monoid E] (A : ℕ → E) (h : A 0 = 1) (k : ℕ) :
    transferWord A (List.replicate k 0) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, transferWord, h, ih]

private noncomputable def alternatingTransfers {E : Type*} [Ring E] [Algebra ℚ E] (A : ℕ → E)
    (r : ℕ) : E :=
  ∑ σ : AdmissiblePerm r,
    (((Equiv.Perm.sign σ.val : ℤ) : ℚ)) • transferWord A (List.ofFn (degreeAt σ.val))

private theorem alternatingTransfers_zero {E : Type*} [Ring E] [Algebra ℚ E] (A : ℕ → E) :
    alternatingTransfers A 0 = 1 := by
  classical
  let e : AdmissiblePerm 0 := ⟨1, fun i => Fin.elim0 i⟩
  rw [alternatingTransfers, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · simp [e, transferWord]
  · intro b _ h
    exfalso
    apply h
    apply Subtype.ext
    ext i
    exact Fin.elim0 i

private theorem alternatingTransfers_succ {E : Type*} [Ring E] [Algebra ℚ E] (A : ℕ → E)
    (hA : A 0 = 1) (n : ℕ) :
    alternatingTransfers A (n+1) =
      ∑ k : Fin (n+1), ((-1 : ℚ) ^ k.val) • (alternatingTransfers A (n-k.val) * A (k.val+1)) := by
  classical
  unfold alternatingTransfers
  rw [← Equiv.sum_comp (admissiblePermEquiv n), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  change ((Equiv.Perm.sign (prependCycle k τ.val) : ℤ) : ℚ) •
      transferWord A (List.ofFn (degreeAt (prependCycle k τ.val))) = _
  rw [sign_prependCycle, degreeWord_prependCycle, transferWord, transferWord_append,
    transferWord_replicate A hA, mul_one]
  push_cast
  rw [smul_mul_assoc, smul_smul, mul_comm ((-1 : ℚ) ^ k.val)]

private theorem transfer_recursion {E : Type*} [Ring E] [Algebra ℚ E] (A : ℕ → E)
    (hA : A 0 = 1)
    (hconv : ∀ r > 0, ∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) • (A i * A (r-i)) = 0)
    (n : ℕ) :
    A (n+1) = ∑ k : Fin (n+1), ((-1 : ℚ)^k.val) • (A (n-k.val) * A (k.val+1)) := by
  let r := n+1
  have h := (Finset.sum_range_reflect (fun i => ((-1 : ℚ)^i) • (A i * A (r-i))) (r+1)).trans
    (hconv r (Nat.succ_pos _))
  have hs := congrArg (fun v : E => ((-1 : ℚ)^r) • v) h
  simp only [Finset.smul_sum, smul_zero, smul_smul, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hs
  have hrev : (∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) • (A (r-i) * A i)) = 0 := by
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ r := by have := Finset.mem_range.mp hi; omega
    have hsub : r-(r-i) = i := by omega
    have hr : (-1 : ℚ)^r = (-1 : ℚ)^i * (-1 : ℚ)^(r-i) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    simp only [hsub]
    congr 1
    rw [hr, mul_assoc, ← mul_pow]
    norm_num
  rw [Finset.sum_range_succ'] at hrev
  simp only [pow_zero, one_smul, Nat.sub_zero, hA, mul_one, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib] at hrev
  apply eq_of_sub_eq_zero
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((-1 : ℚ)^i) • (A (n-i) * A (i+1))),
    sub_eq_neg_add]
  have he : (∑ i ∈ Finset.range r, ((-1 : ℚ)^i) • (A (r-(i+1)) * A (i+1))) =
      ∑ i ∈ Finset.range (n+1), ((-1 : ℚ)^i) • (A (n-i) * A (i+1)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show r-(i+1) = n-i by dsimp [r]; omega]
  rw [he] at hrev
  exact hrev

private theorem alternatingTransfers_eq {E : Type*} [Ring E] [Algebra ℚ E] (A : ℕ → E)
    (hA : A 0 = 1)
    (hconv : ∀ r > 0, ∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) • (A i * A (r-i)) = 0)
    (r : ℕ) : alternatingTransfers A r = A r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => rw [alternatingTransfers_zero, hA]
    | succ n =>
      rw [alternatingTransfers_succ _ hA, transfer_recursion _ hA hconv]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih _ (by omega)]

private theorem splitPoly_zero (n : ℕ) :
    splitPoly n 0 = (C : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin 0) _) := by
  apply MvPolynomial.ringHom_ext
  · exact splitPoly_C n 0
  · intro i
    exact splitPoly_X_base (r := 0) i

private theorem coeff_split_succ (n r : ℕ) (u : Fin (r+1) → ℕ) (a : StrictDiagram) :
    coeff (exponentVector u) (splitPoly n (r+1) (schurP a.val (n+(r+1)))) =
      transfer (u (Fin.last r))
        (fun b => coeff (exponentVector (u ∘ Fin.castSucc))
          (splitPoly n r (schurP b.val (n+r)))) a := by
  classical
  change coeff (exponentVector u) (splitPoly n (r+1) (schurP a.val ((n+r)+1))) = _
  rw [schurP_branch a.property (n+r)]
  have hx (k : ℕ) : splitPoly n (r+1) (X (Fin.last (n+r)) ^ k) = X (Fin.last r) ^ k := by
    rw [map_pow, splitPoly_X_last]
  simp only [map_sum, map_mul, splitPoly_C, splitPoly_rename (n := n) (r := r), hx, coeff_sum]
  simp only [mul_assoc, coeff_C_mul, coeff_rename_mul_last, mul_ite, mul_zero]
  rw [← Finset.sum_filter, transfer_strip]
  refine Finset.sum_bij (fun b hb => ⟨b, (mem_branchShapes.mp (Finset.mem_filter.mp hb).1).2.1⟩) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨mem_strictBelow.mpr (mem_branchShapes.mp hm).1, hm, hs⟩
  · intro b hb c hc h
    exact congrArg (fun b : StrictDiagram => b.val) h
  · intro b hb
    obtain ⟨_, hm, hs⟩ := Finset.mem_filter.mp hb
    exact ⟨b.val, Finset.mem_filter.mpr ⟨hm,hs⟩, Subtype.ext rfl⟩
  · intro b hb
    rw [MvPolynomial.smul_eq_C_mul]

private theorem coeff_split_word (n r : ℕ) (u : Fin r → ℕ) (a : StrictDiagram) :
    coeff (exponentVector u) (splitPoly n r (schurP a.val (n+r))) =
      transferWord (transfer (M := MvPolynomial (Fin n) ℚ)) (List.ofFn u)
        (fun b => schurP b.val n) a := by
  induction r generalizing a with
  | zero =>
    rw [splitPoly_zero, List.ofFn_zero]
    have he : exponentVector u = 0 := by ext i; exact Fin.elim0 i
    simp [he, transferWord]
  | succ r ih =>
    rw [coeff_split_succ, List.ofFn_succ', List.concat_eq_append, transferWord_append]
    simp only [transferWord, one_mul]
    let A := transfer (M := MvPolynomial (Fin n) ℚ)
    change A (u (Fin.last r)) _ a = A (u (Fin.last r))
      (transferWord A (List.ofFn (u ∘ Fin.castSucc)) (fun b => schurP b.val n)) a
    exact congrArg (fun f => A (u (Fin.last r)) f a)
      (funext fun b => ih (u ∘ Fin.castSucc) b)

private theorem transfer_convolution {M : Type*} [AddCommGroup M] [Module ℚ M] (r : ℕ) (hr : 0 < r) :
    (∑ i ∈ Finset.range (r+1), ((-1 : ℚ)^i) • (transfer (M := M) i * transfer (r-i))) = 0 := by
  ext f a
  simpa [Nat.ne_of_gt hr] using transfer_convolution_apply r f a

set_option maxHeartbeats 800000 in
private theorem d_eq_transfer (a : StrictDiagram) (n r : ℕ) :
    d r (schurP a.val) n =
      transfer r (fun b => schurP b.val n) a := by
  classical
  change coeff (exponentVector (fun i : Fin r => r - i.val))
    (alternant r * splitPoly n r (schurP a.val (n+r))) = _
  rw [coeff_alternant_mul]
  simp only [coeff_split_word]
  let M := MvPolynomial (Fin n) ℚ
  let f : StrictDiagram → M := fun b => schurP b.val n
  have he : (∑ σ : AdmissiblePerm r, ((Equiv.Perm.sign σ.val : ℤ) : M) *
      transferWord (transfer (M := M)) (List.ofFn (degreeAt σ.val)) f a) =
        alternatingTransfers (transfer (M := M)) r f a := by
    unfold alternatingTransfers
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      ← map_intCast (C : ℚ →+* M)]
    apply Finset.sum_congr rfl
    intro σ _
    exact (MvPolynomial.smul_eq_C_mul _ _).symm
  change (∑ σ : AdmissiblePerm r, ((Equiv.Perm.sign σ.val : ℤ) : M) *
    transferWord (transfer (M := M)) (List.ofFn (degreeAt σ.val)) f a) = transfer r f a
  rw [he, alternatingTransfers_eq (transfer (M := M)) (transfer_zero (M := M))
    (transfer_convolution (M := M))]

private theorem transfer_eq_removals (a : StrictDiagram) (n r : ℕ) :
    transfer r (fun b => schurP b.val n) a =
      ∑ b ∈ horizontalRemovals a.val r, C ((2 : ℚ) ^ stripStarts a.val b) * schurP b n := by
  classical
  rw [transfer_strip]
  have equiv_mem (b : StrictDiagram) :
      b ∈ ((strictBelow a).filter (fun b => b.val ∈ branchShapes a.val ∧ strictStripSize a b = r)) ↔
        b.val ∈ horizontalRemovals a.val r := by
    simp only [Finset.mem_filter, mem_strictBelow, mem_branchShapes, horizontalRemovals,
      mem_subdiagrams_iff, interlaces_iff_card]
    constructor
    · rintro ⟨hle, ⟨_, hs, hcol⟩, he⟩
      exact ⟨hle,hs,he,hcol.trans he⟩
    · rintro ⟨hle,hs,he,hcol⟩
      exact ⟨hle,⟨hle,hs,hcol.trans he.symm⟩,he⟩
  refine Finset.sum_bij (fun b _ => b.val) (fun b hb => (equiv_mem b).mp hb)
    (fun b _ c _ h => Subtype.ext h) ?_ ?_
  · intro b hb
    let B : StrictDiagram := ⟨b,(Finset.mem_filter.mp hb).2.1⟩
    exact ⟨B,(equiv_mem B).mpr hb,rfl⟩
  · intro b _
    rw [MvPolynomial.smul_eq_C_mul]

end OMA.S_mo_337891

theorem OMA.solution : type_of% @OMA.S_mo_337891.main := by
  intro a ha r _
  funext n
  exact (OMA.S_mo_337891.d_eq_transfer ⟨a,ha⟩ n r).trans
    (OMA.S_mo_337891.transfer_eq_removals ⟨a,ha⟩ n r)
