import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H2

/-
If each nonempty row is at least as long as the height, the color of a cell
is its column index plus its row index, reduced modulo its row length. Each
row uses its initial interval of colors. In a column the sums wrap at most
once, and the monotone row lengths prevent equal colors in distinct rows.
The row cliques bound the size of every union of independent sets.
The row-cardinality argument generalizes the hook proof in
https://github.com/lefttosolve2/open-math-agents/pull/230992.
See Chow and Tiefenbruck, https://arxiv.org/abs/2408.04086, for the conjecture.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2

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

private theorem cdsOfCliques {R V : Type} [Fintype R] [Fintype V] (G : SimpleGraph V)
    (size : R → ℕ) (e : ∀ r, Fin (size r) ↪ V)
    (hcover : ∀ x : V, ∃ r, x ∈ Set.range (e r))
    (hdisj : Pairwise fun r s => Disjoint (Set.range (e r)) (Set.range (e s)))
    (hclique : ∀ r i j, i ≠ j → G.Adj (e r i) (e r j))
    (C : G.Coloring ℕ) (hColor : ∀ r i, C (e r i) = i.val) : G.CDSColorable := by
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
  have hparts : {x : V | C x < k} = ⋃ r, e r '' {i | i.val < k} := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, i, rfl⟩ := hcover x
      change C (e r i) < k at hx
      rw [hColor] at hx
      exact Set.mem_iUnion.mpr ⟨r, i, hx, rfl⟩
    · intro hx
      obtain ⟨r, i, hi, rfl⟩ := Set.mem_iUnion.mp hx
      change C (e r i) < k
      rw [hColor]
      exact hi
  have hd : Pairwise (fun r s => Disjoint (e r '' {i | i.val < k}) (e s '' {i | i.val < k})) := by
    intro r s hrs
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, _, rfl⟩ ⟨j, _, hj⟩
    exact Set.disjoint_left.mp (hdisj hrs) ⟨i, rfl⟩ ⟨j, hj⟩
  have hcard : earlyClasses.ncard = ∑ r, min k (size r) := by
    rw [hEarlyClasses, hparts, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd,
      finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro r _
    rw [Set.ncard_image_of_injective _ (e r).injective, ncardFinBelow]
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
    have heq : (⋃ i, f i) = ⋃ r, (⋃ i, f i ∩ Set.range (e r)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨r, hr⟩ := hcover x
        exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨i, hi, hr⟩⟩
      · intro hx
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
        exact Set.mem_iUnion.mpr ⟨i, hi.1⟩
    rw [heq]
    exact (Set.ncard_iUnion_le_of_fintype _).trans
      (Finset.sum_le_sum (fun r _ => unionInClique G (e r) (hclique r) f hf))

private theorem mod_after_one_wrap {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  by_cases h : a + b < m
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · have hle : m ≤ a + b := by omega
    rw [if_neg h, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : a + b - m < m)]

private theorem shifted_row_injective {a b i m : ℕ} (ha : a < m) (hb : b < m) (hi : i < m)
    (he : (a + i) % m = (b + i) % m) : a = b := by
  rw [mod_after_one_wrap ha hi, mod_after_one_wrap hb hi] at he
  by_cases h₁ : a + i < m <;> by_cases h₂ : b + i < m <;>
    simp [h₁, h₂] at he <;> omega

private theorem distinct_column_colors {a i j r s : ℕ}
    (hij : i < j) (hj : j < s) (ha : a < s) (hrs : s ≤ r) :
    (a + i) % r ≠ (a + j) % s := by
  intro he
  have hi : i < r := by omega
  rw [mod_after_one_wrap (ha.trans_le hrs) hi, mod_after_one_wrap ha hj] at he
  by_cases h₁ : a + i < r <;> by_cases h₂ : a + j < s <;>
    simp [h₁, h₂] at he <;> omega

private theorem color_by_row_shifts (μ : YoungDiagram)
    (hwidth : ∀ i < μ.colLen 0, μ.colLen 0 ≤ μ.rowLen i) : μ.toSimpleGraph.CDSColorable := by
  classical
  have rowBound (x : μ.Cell) : x.val.1 < μ.colLen 0 := by
    have h : (x.val.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) x.property
    exact YoungDiagram.mem_iff_lt_colLen.mp h
  have columnBound (x : μ.Cell) : x.val.2 < μ.rowLen x.val.1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp x.property
  have row_lt_width (i : ℕ) (hi : i < μ.colLen 0) : i < μ.rowLen i :=
    hi.trans_le (hwidth i hi)
  have hAdj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  let color (x : μ.Cell) : ℕ := (x.val.2 + x.val.1) % μ.rowLen x.val.1
  have columns {x y : μ.Cell} (hi : x.val.1 < y.val.1) (hj : x.val.2 = y.val.2) :
      color x ≠ color y := by
    have hcol : x.val.2 < μ.rowLen y.val.1 := by
      rw [hj]
      exact columnBound y
    have hh := distinct_column_colors hi (row_lt_width _ (rowBound y)) hcol
      (μ.rowLen_anti x.val.1 y.val.1 hi.le)
    change (x.val.2 + x.val.1) % μ.rowLen x.val.1 ≠ (y.val.2 + y.val.1) % μ.rowLen y.val.1
    simpa only [hj] using hh
  let C : μ.toSimpleGraph.Coloring ℕ := SimpleGraph.Coloring.mk color (by
    intro x y hab he
    obtain ⟨hne, hr | hc⟩ := (hAdj _ _).mp hab
    · have hcol : y.val.2 < μ.rowLen x.val.1 := by
        rw [hr]
        exact columnBound y
      have heq : (x.val.2 + x.val.1) % μ.rowLen x.val.1 =
          (y.val.2 + x.val.1) % μ.rowLen x.val.1 := by
        simpa only [color, hr] using he
      have hj := shifted_row_injective (columnBound x) hcol (row_lt_width _ (rowBound x)) heq
      exact hne (Subtype.ext (Prod.ext hr hj))
    · have hr : x.val.1 ≠ y.val.1 := fun hh => hne (Subtype.ext (Prod.ext hh hc))
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · exact columns hlt hc he
      · exact columns hgt hc.symm he.symm)
  let Row := Fin (μ.colLen 0)
  let rowEmb (i : Row) : Fin (μ.rowLen i.val) ↪ μ.Cell :=
    ⟨fun j => ⟨(i.val, j.val), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩,
      fun _ _ h => Fin.ext (congrArg (fun x : μ.Cell => x.val.2) h)⟩
  let shift (i : Row) (j : Fin (μ.rowLen i.val)) : Fin (μ.rowLen i.val) :=
    ⟨(j.val + i.val) % μ.rowLen i.val, Nat.mod_lt _ j.pos⟩
  have shift_inj (i : Row) : Function.Injective (shift i) := by
    intro j k heq
    exact Fin.ext (shifted_row_injective j.isLt k.isLt (row_lt_width _ i.isLt) (congrArg Fin.val heq))
  let perm (i : Row) : Fin (μ.rowLen i.val) ≃ Fin (μ.rowLen i.val) :=
    Equiv.ofBijective (shift i) ⟨shift_inj i, Finite.surjective_of_injective (shift_inj i)⟩
  let e (i : Row) : Fin (μ.rowLen i.val) ↪ μ.Cell := (perm i).symm.toEmbedding.trans (rowEmb i)
  refine cdsOfCliques μ.toSimpleGraph (fun i : Row => μ.rowLen i.val) e ?_ ?_ ?_ C ?_
  · intro x
    let i : Row := ⟨x.val.1, rowBound x⟩
    let j : Fin (μ.rowLen i.val) := ⟨x.val.2, columnBound x⟩
    refine ⟨i, perm i j, ?_⟩
    change rowEmb i ((perm i).symm (perm i j)) = x
    have hx : rowEmb i j = x := Subtype.ext (Prod.ext rfl rfl)
    simpa only [(perm i).symm_apply_apply] using hx
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨p, hp⟩ ⟨q, hq⟩
    exact hij (Fin.ext ((congrArg (fun y : μ.Cell => y.val.1) hp).trans
      (congrArg (fun y : μ.Cell => y.val.1) hq).symm))
  · intro i j k hjk
    exact (hAdj _ _).mpr ⟨fun he => hjk ((e i).injective he), Or.inl rfl⟩
  · intro i j
    change (shift i ((perm i).symm j)).val = j.val
    exact congrArg Fin.val ((perm i).apply_symm_apply j)

/-- A remaining diagram whose third row has at most two cells. -/
def H1 : Prop := ∀ (μ : YoungDiagram), (1, 1) ∈ μ → μ.rowLen 1 < μ.rowLen 0 →
  (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
  3 ≤ μ.colLen 0 → (∃ i < μ.colLen 0, μ.rowLen i < μ.colLen 0) →
  μ.rowLen 2 ≤ 2 → μ.toSimpleGraph.CDSColorable

/-- A remaining diagram whose third row has at least three cells. -/
def H2 : Prop := ∀ (μ : YoungDiagram), (1, 1) ∈ μ → μ.rowLen 1 < μ.rowLen 0 →
  (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
  3 ≤ μ.colLen 0 → (∃ i < μ.colLen 0, μ.rowLen i < μ.colLen 0) →
  3 ≤ μ.rowLen 2 → μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1.H2 := by
  classical
  intro hShort hLong μ hSquare hRow hNonRect
  by_cases hw : ∀ i < μ.colLen 0, μ.colLen 0 ≤ μ.rowLen i
  · exact color_by_row_shifts μ hw
  · push_neg at hw
    have hh : 3 ≤ μ.colLen 0 := by
      obtain ⟨i, hi, hshort⟩ := hw
      have hlen : 1 < μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp hSquare
      by_contra! h
      have hi' : i ≤ 1 := by omega
      have hmono := μ.rowLen_anti i 1 hi'
      omega
    by_cases h : μ.rowLen 2 ≤ 2
    · exact hShort μ hSquare hRow hNonRect hh hw h
    · exact hLong μ hSquare hRow hNonRect hh hw (by omega)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2
