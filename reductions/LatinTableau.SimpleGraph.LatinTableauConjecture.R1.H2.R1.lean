import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1

/-!
For a hook, partition the cells into the shorter arm without the corner and
the longer arm with the corner. Each part is a clique. Assign consecutive
colors to each part and put the corner last in the longer part. The first
`k` colors meet both clique bounds for the union of `k` independent sets.
See Chow and Tiefenbruck, arXiv:2408.04086, for the conjecture.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

open SimpleGraph BigOperators

private theorem ncardFinBelow (m k : ℕ) :
    ({i : Fin m | i.val < k} : Set (Fin m)).ncard = min k m := by
  let e : ↥({i : Fin m | i.val < k} : Set (Fin m)) ≃ Fin (min k m) :=
    { toFun := fun i => ⟨i.val.val, lt_min i.property i.val.isLt⟩
      invFun := fun i => ⟨⟨i.val, i.isLt.trans_le (min_le_right _ _)⟩,
        i.isLt.trans_le (min_le_left _ _)⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e, Fintype.card_fin]

private theorem unionInClique {V : Type} [Fintype V] (G : SimpleGraph V)
    {m k : ℕ} (e : Fin m ↪ V)
    (hclique : ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    (⋃ i, f i ∩ Set.range e).ncard ≤ min k m := by
  classical
  apply le_min
  · have hsingle (i : Fin k) : (f i ∩ Set.range e).ncard ≤ 1 := by
      apply Set.ncard_le_one_iff_subsingleton.mpr
      rintro x ⟨hx, a, rfl⟩ y ⟨hy, b, rfl⟩
      by_contra hne
      exact hf i hx hy hne (hclique a b (fun h => hne (congrArg e h)))
    calc
      (⋃ i, f i ∩ Set.range e).ncard ≤
          ∑ i : Fin k, (f i ∩ Set.range e).ncard :=
        Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hsingle i
      _ = k := by simp
  · calc
      (⋃ i, f i ∩ Set.range e).ncard ≤ (Set.range e).ncard := by
        apply Set.ncard_le_ncard (ht := Set.toFinite _)
        intro x hx
        obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hx
        exact hi.2
      _ = m := (Set.ncard_range_of_injective e.injective).trans (by simp)

private theorem cdsOfTwoCliques {V : Type} [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (left : Fin s ↪ V) (right : Fin t ↪ V)
    (hcover : ∀ x : V, x ∈ Set.range left ∨ x ∈ Set.range right)
    (hdisj : Disjoint (Set.range left) (Set.range right))
    (hleft : ∀ i j, i ≠ j → G.Adj (left i) (left j))
    (hright : ∀ i j, i ≠ j → G.Adj (right i) (right j))
    (C : G.Coloring ℕ) (hCL : ∀ i, C (left i) = i.val)
    (hCR : ∀ i, C (right i) = i.val) : G.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let earlyClasses : Set V := ⋃ i : Fin k, C.colorClass i.val
  have hEarlyClasses : earlyClasses = {x : V | C x < k} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      change C x = i.val at hi
      change C x < k
      rw [hi]
      exact i.isLt
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨C x, hx⟩, rfl⟩
  have hparts : {x : V | C x < k} =
      left '' {i | i.val < k} ∪ right '' {i | i.val < k} := by
    ext x
    constructor
    · intro hx
      change C x < k at hx
      rcases hcover x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine Or.inl ⟨i, ?_, rfl⟩
        change i.val < k
        simpa only [hCL] using hx
      · refine Or.inr ⟨j, ?_, rfl⟩
        change j.val < k
        simpa only [hCR] using hx
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · change C (left i) < k
        rw [hCL]
        exact hi
      · change C (right j) < k
        rw [hCR]
        exact hj
  have hcard : earlyClasses.ncard = min k s + min k t := by
    have hd : Disjoint (left '' {i | i.val < k}) (right '' {i | i.val < k}) := by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨i, _, rfl⟩ ⟨j, _, hj⟩
      exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hj⟩
    rw [hEarlyClasses, hparts, Set.ncard_union_eq hd,
      Set.ncard_image_of_injective _ left.injective,
      Set.ncard_image_of_injective _ right.injective, ncardFinBelow, ncardFinBelow]
  have hsum : earlyClasses.ncard = ∑ i < k, (C.colorClass i).ncard := by
    change (⋃ i : Fin k, C.colorClass i.val).ncard = _
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set V,
    (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbdd : BddAbove sizes := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨f, _, rfl⟩
    simpa using Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i))
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbdd
    exact ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, hsum⟩
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    rintro n ⟨f, hf, rfl⟩
    rw [← hsum, hcard]
    have heq : (⋃ i, f i) =
        (⋃ i, f i ∩ Set.range left) ∪ (⋃ i, f i ∩ Set.range right) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rcases hcover x with hL | hR
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi, hL⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hR⟩)
      · rintro (hL | hR)
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
          exact Set.mem_iUnion.mpr ⟨i, hi.1⟩
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hR
          exact Set.mem_iUnion.mpr ⟨i, hi.1⟩
    rw [heq]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (unionInClique G left hleft f hf) (unionInClique G right hright f hf))

private theorem hookColoring {V : Type} [Fintype V] (G : SimpleGraph V)
    {a b : ℕ} (hab : a ≤ b) (p : V ↪ ℕ × ℕ)
    (hshape : ∀ q : ℕ × ℕ, q ∈ Set.range p ↔
      (q.1 = 0 ∧ q.2 < b) ∨ (q.2 = 0 ∧ q.1 < a))
    (hAdj : ∀ x y, G.Adj x y ↔
      x ≠ y ∧ ((p x).1 = (p y).1 ∨ (p x).2 = (p y).2)) :
    G.CDSColorable := by
  classical
  have rowCell (i : Fin b) : ∃ v, p v = (0, b - 1 - i.val) := by
    apply (hshape _).mpr
    have hi := i.isLt
    refine Or.inl ⟨rfl, ?_⟩
    change b - 1 - i.val < b
    omega
  have colCell (i : Fin (a - 1)) : ∃ v, p v = (i.val + 1, 0) := by
    apply (hshape _).mpr
    have hi := i.isLt
    refine Or.inr ⟨rfl, ?_⟩
    change i.val + 1 < a
    omega
  let row : Fin b ↪ V :=
    ⟨fun i => (rowCell i).choose, by
      intro i j hij
      have h := congrArg (fun v => (p v).2) hij
      change (p (rowCell i).choose).2 = (p (rowCell j).choose).2 at h
      rw [(rowCell i).choose_spec, (rowCell j).choose_spec] at h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      change b - 1 - i.val = b - 1 - j.val at h
      omega⟩
  let col : Fin (a - 1) ↪ V :=
    ⟨fun i => (colCell i).choose, by
      intro i j hij
      have h := congrArg (fun v => (p v).1) hij
      change (p (colCell i).choose).1 = (p (colCell j).choose).1 at h
      rw [(colCell i).choose_spec, (colCell j).choose_spec] at h
      apply Fin.ext
      change i.val + 1 = j.val + 1 at h
      omega⟩
  have hrow (i) : p (row i) = (0, b - 1 - i.val) := (rowCell i).choose_spec
  have hcol (i) : p (col i) = (i.val + 1, 0) := (colCell i).choose_spec
  have haxes (x : V) := (hshape (p x)).mp ⟨x, rfl⟩
  have rowBound (x : V) (hx : (p x).1 = 0) : (p x).2 < b := by
    rcases haxes x with h | h <;> omega
  have colBound (x : V) (hx : (p x).1 ≠ 0) : (p x).2 = 0 ∧ (p x).1 < a := by
    exact (haxes x).resolve_left (fun h => hx h.1)
  let color (x : V) : ℕ := if (p x).1 = 0 then b - 1 - (p x).2 else (p x).1 - 1
  let C : G.Coloring ℕ := Coloring.mk color (by
    intro x y hxy hcolor
    obtain ⟨hne, hline⟩ := (hAdj x y).mp hxy
    apply hne
    apply p.injective
    by_cases hx : (p x).1 = 0
    · by_cases hy : (p y).1 = 0
      · have hbX := rowBound x hx
        have hbY := rowBound y hy
        simp only [color, if_pos hx, if_pos hy] at hcolor
        exact Prod.ext (hx.trans hy.symm) (by omega)
      · obtain ⟨hyc, hya⟩ := colBound y hy
        have hxc : (p x).2 = 0 := by rcases hline with h | h <;> omega
        simp only [color, if_pos hx, if_neg hy] at hcolor
        omega
    · obtain ⟨hxc, hxa⟩ := colBound x hx
      by_cases hy : (p y).1 = 0
      · have hyc : (p y).2 = 0 := by rcases hline with h | h <;> omega
        simp only [color, if_neg hx, if_pos hy] at hcolor
        omega
      · obtain ⟨hyc, _⟩ := colBound y hy
        simp only [color, if_neg hx, if_neg hy] at hcolor
        exact Prod.ext (by omega) (hxc.trans hyc.symm))
  refine cdsOfTwoCliques G col row ?_ ?_ ?_ ?_ C ?_ ?_
  · intro x
    by_cases hx : (p x).1 = 0
    · right
      have hb := rowBound x hx
      refine ⟨⟨b - 1 - (p x).2, by omega⟩, p.injective ?_⟩
      rw [hrow]
      refine Prod.ext hx.symm ?_
      change b - 1 - (b - 1 - (p x).2) = (p x).2
      omega
    · left
      obtain ⟨hxc, hxa⟩ := colBound x hx
      refine ⟨⟨(p x).1 - 1, by omega⟩, p.injective ?_⟩
      rw [hcol]
      refine Prod.ext ?_ hxc.symm
      change (p x).1 - 1 + 1 = (p x).1
      omega
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have h := congrArg (fun v => (p v).1) hj
    change (p (row j)).1 = (p (col i)).1 at h
    rw [hrow, hcol] at h
    change 0 = i.val + 1 at h
    omega
  · intro i j hij
    exact (hAdj _ _).mpr ⟨fun h => hij (col.injective h), Or.inr (by simp only [hcol])⟩
  · intro i j hij
    exact (hAdj _ _).mpr ⟨fun h => hij (row.injective h), Or.inl (by simp only [hrow])⟩
  · intro i
    change color (col i) = i.val
    simp [color, hcol]
  · intro i
    have hi := i.isLt
    change color (row i) = i.val
    simp [color, hrow] <;> omega

private theorem hookYoungDiagram (μ : YoungDiagram) (hhook : (1, 1) ∉ μ) :
    μ.toSimpleGraph.CDSColorable := by
  have haxes (i j : ℕ) : (i, j) ∈ μ ↔
      (i = 0 ∧ j < μ.rowLen 0) ∨ (j = 0 ∧ i < μ.colLen 0) := by
    constructor
    · intro hmem
      by_cases hi : i = 0
      · subst i
        exact Or.inl ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩
      · have hj : j = 0 := by
          by_contra h
          exact hhook (μ.up_left_mem (by omega) (by omega) hmem)
        subst j
        exact Or.inr ⟨rfl, YoungDiagram.mem_iff_lt_colLen.mp hmem⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr h
      · exact YoungDiagram.mem_iff_lt_colLen.mpr h
  have hAdj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  by_cases hab : μ.colLen 0 ≤ μ.rowLen 0
  · let p : μ.Cell ↪ ℕ × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    refine hookColoring _ hab p ?_ hAdj
    rintro ⟨i, j⟩
    rw [← haxes]
    constructor
    · rintro ⟨x, hx⟩
      change x.val = (i, j) at hx
      exact hx ▸ x.property
    · exact fun h => ⟨⟨(i, j), h⟩, rfl⟩
  · let p : μ.Cell ↪ ℕ × ℕ := ⟨fun x => x.val.swap, by
      intro x y h
      exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
    refine hookColoring _ (Nat.le_of_not_ge hab) p ?_ ?_
    · rintro ⟨i, j⟩
      have hm : (i, j) ∈ Set.range p ↔ (j, i) ∈ μ := by
        constructor
        · rintro ⟨x, hx⟩
          have hx' : x.val = (j, i) :=
            Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)
          exact hx' ▸ x.property
        · exact fun h => ⟨⟨(j, i), h⟩, rfl⟩
      rw [hm, haxes, or_comm]
    · intro x y
      change μ.toSimpleGraph.Adj x y ↔
        x ≠ y ∧ (x.val.2 = y.val.2 ∨ x.val.1 = y.val.1)
      rw [hAdj x y, or_comm]

/-- Diagrams containing a two-by-two square whose first two rows have equal length. -/
def H1 : Prop := ∀ (μ : YoungDiagram), (1, 1) ∈ μ → μ.rowLen 1 = μ.rowLen 0 →
  (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
  μ.toSimpleGraph.CDSColorable

/-- Diagrams containing a two-by-two square whose second row is shorter. -/
def H2 : Prop := ∀ (μ : YoungDiagram), (1, 1) ∈ μ → μ.rowLen 1 < μ.rowLen 0 →
  (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
  μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H2 := by
  intro same shorter μ hnonrect
  by_cases hs : (1, 1) ∈ μ
  · by_cases h : μ.rowLen 1 = μ.rowLen 0
    · exact same μ hs h hnonrect
    · have hle := μ.rowLen_anti 0 1 (by decide)
      exact shorter μ hs (by omega) hnonrect
  · exact hookYoungDiagram μ hs

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1
