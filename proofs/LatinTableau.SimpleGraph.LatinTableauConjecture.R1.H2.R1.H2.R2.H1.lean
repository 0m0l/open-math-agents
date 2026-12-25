import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2
import Mathlib

/-! # Latin tableaux whose third row has at most two cells

The Chow–Tiefenbruck conjecture (https://arxiv.org/abs/2408.04086) in the
Formal Conjectures formulation. This continues @TheBeems's #285807 and
#242195, building on the clique argument in #230992.

Split the cells into ends of rows and columns. For a corner prefer the
longer line, with a tie rule favoring the two columns if both reach the
width of the diagram. Count backwards from the end of each line. For
equal column heights, rotate the second column by one to avoid collisions.
Two singleton tails in the third row instead form one horizontal clique.
Each clique uses an initial interval, giving every independent-set bound
at once by injection.
-/
-- Credit: @pankajarm
open SimpleGraph BigOperators

private def shape (a b c d : ℕ) : Prop :=
  2 ≤ b ∧ b < a ∧ 3 ≤ c ∧ 2 ≤ d ∧ d ≤ c

private def inside (a b c d i j : ℕ) : Prop :=
  (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < b) ∨ (j = 0 ∧ i < c) ∨ (j = 1 ∧ i < d)

private def byRow (a b c d i j : ℕ) : Prop :=
  (i < 2 ∧ (2 ≤ j ∨ (d < a ∧ (if j = 0 then c else d) ≤ (if i = 0 then a else b)))) ∨
  (i = 2 ∧ c = 3 ∧ d = 3 ∧ 3 ≤ b)

private def cut (a b d : ℕ) : ℕ :=
  if a ≤ d then 0 else if b < d then 1 else 2

open scoped Classical in
private noncomputable def shade (a b c d i j : ℕ) : ℕ :=
  if byRow a b c d i j then (if i = 0 then a else if i = 1 then b else 2) - 1 - j
  else if j = 0 then c - 1 - i
  else if c ≠ d then d - 1 - i
  else if i+1 = d then d - 1 - cut a b d else d - 2 - i

open scoped Classical in
private noncomputable def arm (a b c d i j : ℕ) : Bool × ℕ :=
  if byRow a b c d i j then (true, i) else (false, j)

/-- The counting setup follows @TheBeems (#285807). Here the cliques can
have arbitrary labels. Compare a union of independent sets with the early
colors by moving points within their own clique. -/
private theorem cdsByArms {V R : Type} [Fintype V]
    (G : SimpleGraph V) (C : G.Coloring ℕ) (A : V → R)
    (hc : ∀ x y : V, A x = A y → x ≠ y → G.Adj x y)
    (hd : ∀ x : V, ∀ k : ℕ, k < C x → ∃ y : V, A y = A x ∧ C y = k) :
    G.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  have hsum : (⋃ i : Fin k, C.colorClass i.val).ncard =
      ∑ i < k, (C.colorClass i).ncard := by
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hx hy => hij (Fin.ext (hx.symm.trans hy)))]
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
  apply csSup_le
  · exact ⟨0, fun _ => ∅, by simp⟩
  rintro n ⟨f, hf, rfl⟩
  rw [← hsum]
  let high (r : R) : Prop := ∃ z : V, A z = r ∧ k ≤ C z
  -- On a high arm send a point in f i to the point of color i.
  -- On every other arm all colors are already below k.
  have move (x : V) : ∃ y : V, A y = A x ∧ (x ∈ ⋃ i, f i →
      C y < k ∧ (high (A x) → ∃ i : Fin k, x ∈ f i ∧ C y = i.val) ∧
        (¬high (A x) → y = x)) := by
    by_cases hx : x ∈ ⋃ i, f i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hh : high (A x)
      · obtain ⟨z, hz, hzk⟩ := hh
        obtain ⟨y, hy, hcol⟩ := hd z i.val (i.isLt.trans_le hzk)
        exact ⟨y, hy.trans hz, fun _ => ⟨hcol.symm ▸ i.isLt,
          fun _ => ⟨i, hi, hcol⟩, fun bad => (bad ⟨z, hz, hzk⟩).elim⟩⟩
      · exact ⟨x, rfl, fun _ => ⟨lt_of_not_ge fun h => hh ⟨x, rfl, h⟩,
          fun bad => (hh bad).elim, fun _ => rfl⟩⟩
    · exact ⟨x, rfl, fun bad => (hx bad).elim⟩
  choose g hg hg' using move
  apply Set.ncard_le_ncard_of_injOn g
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨C (g x), (hg' x hx).1⟩, rfl⟩
  intro x hx y hy h
  have ha : A x = A y := (hg x).symm.trans ((congrArg A h).trans (hg y))
  by_cases hh : high (A x)
  · obtain ⟨i, hi, hix⟩ := (hg' x hx).2.1 hh
    obtain ⟨j, hj, hjy⟩ := (hg' y hy).2.1 (ha ▸ hh)
    have hij : i = j := Fin.ext (hix.symm.trans ((congrArg C h).trans hjy))
    subst j
    by_contra hne
    exact hf i hi hj hne (hc x y ha hne)
  · exact ((hg' x hx).2.2 hh).symm.trans (h.trans ((hg' y hy).2.2 (ha ▸ hh)))

private theorem rowNe (a b c d i j l : ℕ) (H : shape a b c d)
    (_V : inside a b c d i j) (W : inside a b c d i l) (hl : j < l) :
    shade a b c d i j ≠ shade a b c d i l := by
  unfold shape at H
  unfold inside at W
  unfold shade
  have hne : l ≠ 0 := by omega
  by_cases R : byRow a b c d i j
  · have S : byRow a b c d i l := by
      unfold byRow at R ⊢
      rw [if_neg hne]
      split at R <;> omega
    rw [if_pos R, if_pos S]
    split_ifs <;> omega
  rw [if_neg R]
  by_cases S : byRow a b c d i l
  · rw [if_pos S]
    unfold byRow at R S
    rw [if_neg hne] at S
    have hi : i < 2 := by omega
    have hd : i + 1 ≠ d ∨ c ≠ d := by omega
    by_cases hj : j = 0
    · rw [if_pos hj]
      rw [if_pos hj] at R
      split_ifs at R ⊢ <;> omega
    · rw [if_neg hj]
      rw [if_neg hj] at R
      split_ifs at R ⊢ <;> omega
  rw [if_neg S, if_neg hne]
  unfold byRow at R S
  have hj : j = 0 := by omega
  rw [if_pos hj]
  unfold cut
  split_ifs <;> omega

private theorem colNe (a b c d i j l : ℕ) (H : shape a b c d) (V : inside a b c d i j)
    (W : inside a b c d l j) (hl : i < l) : shade a b c d i j ≠ shade a b c d l j := by
  unfold shape at H
  unfold inside at V W
  have loc (r : ℕ) (v : (r = 0 ∧ j < a) ∨ (r = 1 ∧ j < b) ∨ (j = 0 ∧ r < c) ∨ (j = 1 ∧ r < d))
      (u : ¬ byRow a b c d r j) : (j = 0 ∧ r < c) ∨ (j = 1 ∧ r < d) := by
    unfold byRow at u
    omega
  unfold shade
  by_cases ri : byRow a b c d i j
  · rw [if_pos ri]
    by_cases rl : byRow a b c d l j
    · rw [if_pos rl]
      unfold byRow at ri rl
      split_ifs <;> omega
    rw [if_neg rl]
    have vl := loc l W rl
    unfold byRow at ri
    unfold cut
    split_ifs at ri ⊢ <;> omega
  rw [if_neg ri]
  have vi := loc i V ri
  have nl : ¬ byRow a b c d l j := by
    unfold byRow at ri ⊢
    split_ifs at ri ⊢ <;> omega
  rw [if_neg nl]
  have vl := loc l W nl
  unfold byRow at ri
  unfold cut
  split_ifs at ri ⊢ <;> omega

private theorem downCol (a b c d i j k : ℕ) (H : shape a b c d)
    (V : inside a b c d i j) (R : ¬ byRow a b c d i j)
    (L : k < shade a b c d i j) :
    ∃ u : ℕ, inside a b c d u j ∧ ¬ byRow a b c d u j ∧ shade a b c d u j = k := by
  unfold shape at H
  unfold inside at V
  rw [shade, if_neg R] at L
  have hj : j = 0 ∨ j = 1 := by
    unfold byRow at R
    omega
  rcases hj with rfl | rfl
  · rw [if_pos rfl] at L
    have hr : ¬ byRow a b c d (c - 1 - k) 0 := by
      simp only [byRow, ite_true] at R ⊢
      split_ifs at R ⊢ <;> omega
    refine ⟨c - 1 - k, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)), hr, ?_⟩
    rw [shade, if_neg hr, if_pos rfl]
    omega
  · have hd : cut a b d ≤ i ∧ i < d ∧ ¬ (c = 3 ∧ d = 3 ∧ 3 ≤ b) := by
      simp only [byRow, if_neg one_ne_zero] at R
      unfold cut
      split_ifs at R ⊢ <;> omega
    have hr (u : ℕ) (hu : cut a b d ≤ u) (hv : u < d) : ¬ byRow a b c d u 1 := by
      simp only [byRow, if_neg one_ne_zero]
      unfold cut at hu
      split_ifs at hu ⊢ <;> omega
    rw [if_neg one_ne_zero] at L
    by_cases he : c ≠ d
    · rw [if_pos he] at L
      have h := hr (d - 1 - k) (by omega) (by omega)
      refine ⟨d - 1 - k, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), h, ?_⟩
      rw [shade, if_neg h, if_neg one_ne_zero, if_pos he]
      omega
    · rw [if_neg he] at L
      have hk : k < d - 1 - cut a b d := by split at L <;> omega
      have h := hr (d - 2 - k) (by omega) (by omega)
      refine ⟨d - 2 - k, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), h, ?_⟩
      rw [shade, if_neg h, if_neg one_ne_zero, if_neg he, if_neg (by omega)]
      omega

private theorem downRow (a b c d i j k : ℕ) (H : shape a b c d) (_V : inside a b c d i j)
    (R : byRow a b c d i j) (L : k < shade a b c d i j) :
    ∃ v : ℕ, inside a b c d i v ∧ byRow a b c d i v ∧ shade a b c d i v = k := by
  classical
  unfold shape at H
  let len := if i = 0 then a else if i = 1 then b else 2
  have hk : k < len - 1 - j := by simpa only [shade, if_pos R] using L
  let v := len - 1 - k
  have hj : j < v := by dsimp [v]; omega
  have hv : v < len := by dsimp [v]; omega
  have hmem : inside a b c d i v := by
    unfold inside
    unfold byRow at R
    dsimp [len] at hv
    split_ifs at hv <;> omega
  have hrow : byRow a b c d i v := by
    unfold byRow at R ⊢
    split_ifs at R ⊢ <;> omega
  refine ⟨v, hmem, hrow, ?_⟩
  rw [shade, if_pos hrow]
  change len - 1 - v = k
  dsimp [v]
  omega

private theorem shortShape (μ : YoungDiagram) (h : μ.rowLen 2 ≤ 2) (i j : ℕ) :
    (i,j) ∈ μ ↔ inside (μ.rowLen 0) (μ.rowLen 1) (μ.colLen 0) (μ.colLen 1) i j := by
  constructor
  · intro hc
    have hr : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hv : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
    by_cases h0 : i = 0
    · exact Or.inl ⟨h0, h0 ▸ hr⟩
    by_cases h1 : i = 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ hr⟩)
    have h2 := μ.rowLen_anti 2 i (by omega)
    right; right
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hv⟩
  · rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h0⟩ | ⟨rfl, h1⟩)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr h0
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr h1
    · exact YoungDiagram.mem_iff_lt_colLen.mpr h0
    · exact YoungDiagram.mem_iff_lt_colLen.mpr h1

private theorem shortTableau (μ : YoungDiagram) (sq : (1, 1) ∈ μ)
    (hr : μ.rowLen 1 < μ.rowLen 0) (hc : 3 ≤ μ.colLen 0) (ht : μ.rowLen 2 ≤ 2) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let a := μ.rowLen 0
  let b := μ.rowLen 1
  let c := μ.colLen 0
  let d := μ.colLen 1
  have H : shape a b c d :=
    ⟨YoungDiagram.mem_iff_lt_rowLen.mp sq, hr, hc,
      YoungDiagram.mem_iff_lt_colLen.mp sq, μ.colLen_anti 0 1 (by decide)⟩
  have V (x : μ.Cell) : inside a b c d x.val.1 x.val.2 :=
    (shortShape μ ht _ _).mp x.property
  have adj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  let C : μ.toSimpleGraph.Coloring ℕ := SimpleGraph.Coloring.mk
    (fun x => shade a b c d x.val.1 x.val.2) (by
      rintro ⟨⟨i,j⟩, h⟩ ⟨⟨u,v⟩, g⟩ e
      have s := (shortShape μ ht i j).mp h
      have t := (shortShape μ ht u v).mp g
      obtain ⟨ne, same⟩ := (adj _ _).mp e
      change i = u ∨ j = v at same
      change shade a b c d i j ≠ shade a b c d u v
      rcases same with rfl | rfl
      · rcases lt_trichotomy j v with lt | rfl | gt
        · exact rowNe a b c d i j v H s t lt
        · exact (ne rfl).elim
        · exact (rowNe a b c d i v j H t s gt).symm
      · rcases lt_trichotomy i u with lt | rfl | gt
        · exact colNe a b c d i j u H s t lt
        · exact (ne rfl).elim
        · exact (colNe a b c d u j i H t s gt).symm)
  apply cdsByArms μ.toSimpleGraph C (fun x => arm a b c d x.val.1 x.val.2)
  · intro x y e n
    refine (adj x y).mpr ⟨n, ?_⟩
    unfold arm at e
    split_ifs at e <;> simp at e <;> tauto
  · intro x k hk
    change k < shade a b c d x.val.1 x.val.2 at hk
    by_cases r : byRow a b c d x.val.1 x.val.2
    · obtain ⟨j,h,hj,hk'⟩ := downRow a b c d _ _ k H (V x) r hk
      refine ⟨⟨(x.val.1,j), (shortShape μ ht _ _).mpr h⟩, ?_, hk'⟩
      simp only [arm, if_pos hj, if_pos r]
    · obtain ⟨i,h,hi,hk'⟩ := downCol a b c d _ _ k H (V x) r hk
      refine ⟨⟨(i,x.val.2), (shortShape μ ht _ _).mpr h⟩, ?_, hk'⟩
      simp only [arm, if_neg hi, if_neg r]

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2.H1 := by
  intro μ sq hr _ hc _ ht
  exact shortTableau μ sq hr hc ht
