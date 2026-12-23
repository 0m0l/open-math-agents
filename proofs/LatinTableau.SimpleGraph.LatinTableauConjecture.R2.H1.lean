import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2
import Mathlib

-- Step LatinTableau.SimpleGraph.LatinTableauConjecture.R2.H1: hypothesis H1 of reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R2
-- Credit: @chenyangsu
-- Reuses verified rectangular, 2-step (L-shape), and 3-step CDS-colorability lemmas from LTS Wiki.

/- ### Part 1: Rectangular Young diagrams (0 or 1 distinct positive row lengths) -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01f54bc9e20f36a05787734b9d0feaf9acd08ef1/proofs/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H1.lean (via LTS Wiki)

namespace OMA.Proof_LatinTableau_R2_H1.Rect

open SimpleGraph BigOperators

private theorem rectangleColoring {V : Type} [Fintype V] {s t : ℕ}
    (hst : s ≤ t) (e : V ≃ Fin s × Fin t) (G : SimpleGraph V)
    (hAdj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ((e x).1 = (e y).1 ∨ (e x).2 = (e y).2)) :
    G.CDSColorable := by
  classical
  by_cases ht : t = 0
  · subst t
    have : IsEmpty V := ⟨fun v => Fin.elim0 (e v).2⟩
    refine ⟨Coloring.ofIsEmpty, fun k => ?_⟩
    have hzero (A : Set V) : A.ncard = 0 := by
      have : IsEmpty A := ⟨fun a => isEmptyElim a.val⟩
      simp [Set.eq_empty_of_isEmpty A]
    have hsets : ∃ f : Fin k → Set V, ∀ i, G.IsIndepSet (f i) := ⟨fun _ => ∅, by simp⟩
    simp [indepNumK, hzero, hsets, eq_comm]
  have : NeZero t := ⟨ht⟩
  let z := ZMod.finEquiv t
  let row (a : Fin s) : ZMod t := z (Fin.castLE hst a)
  have hrow : Function.Injective row := fun _ _ h => Fin.ext (congrArg (fun i : Fin t => i.val) (z.injective h))
  let colorFin (x : V) : Fin t := z.symm (row (e x).1 + z (e x).2)
  let C : G.Coloring ℕ := Coloring.mk (fun x => (colorFin x).val) (by
    intro x y hxy hcol
    obtain ⟨hne, h⟩ := (hAdj x y).mp hxy
    have heq := z.symm.injective (Fin.ext hcol : colorFin x = colorFin y)
    apply hne
    apply e.injective
    rcases h with h₁ | h₂
    · rw [h₁] at heq
      exact Prod.ext h₁ (z.injective (add_left_cancel heq))
    · rw [h₂] at heq
      exact Prod.ext (hrow (add_right_cancel heq)) h₂)
  have hcard (i : Fin t) : (C.colorClass i.val).ncard = s := by
    let col : {x : V // x ∈ C.colorClass i.val} ≃ Fin s :=
      { toFun := fun x => (e x.1).1
        invFun := fun a => ⟨e.symm (a, z.symm (z i - row a)), by
          change (colorFin (e.symm (a, z.symm (z i - row a)))).val = i.val
          simp [colorFin, add_sub_cancel]⟩
        left_inv := by
          intro x
          apply Subtype.ext
          apply e.injective
          simp only [Equiv.apply_symm_apply]
          refine Prod.ext rfl ?_
          have hi : colorFin x.val = i := Fin.ext x.property
          have hi' : row (e x.val).1 + z (e x.val).2 = z i := by
            simpa [colorFin] using congrArg z hi
          rw [← hi', add_comm, add_sub_cancel_right, RingEquiv.symm_apply_apply]
        right_inv := by intro a; simp }
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr col, Fintype.card_fin]
  have hsmall (k : ℕ) (hk : k ≤ t) : (∑ i < k, (C.colorClass i).ncard) = k * s := by
    calc
      (∑ i < k, (C.colorClass i).ncard) = ∑ _i ∈ Finset.range k, s := Finset.sum_congr (Nat.Iio_eq_range k) fun i hi =>
        hcard ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩
      _ = _ := by simp
  have hindep (A : Set V) (hA : G.IsIndepSet A) : A.ncard ≤ s := by
    simpa using Set.ncard_le_ncard_of_injOn (fun x => (e x).1)
      (t := (Set.univ : Set (Fin s))) (fun _ _ => Set.mem_univ _) (by
        intro x hx y hy h
        by_contra hne
        exact hA hx hy hne ((hAdj x y).mpr ⟨hne, Or.inl h⟩))
  refine ⟨C, fun k => ?_⟩
  simp only [Nat.Iio_eq_range]
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have htotal (A : Set V) : A.ncard ≤ s * t := by
    have hc : A.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ A)
    simpa [Fintype.card_congr e] using hc
  have hbound : BddAbove sizes := ⟨s * t, by
    rintro n ⟨f, _, rfl⟩
    exact htotal _⟩
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbound
    refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    rintro n ⟨f, hf, rfl⟩
    by_cases hk : k ≤ t
    · rw [← Nat.Iio_eq_range, hsmall k hk]
      exact (Set.ncard_iUnion_le_of_fintype f).trans (by
        calc
          _ ≤ ∑ _i : Fin k, s := Finset.sum_le_sum fun i _ => hindep _ (hf i)
          _ = _ := by simp)
    · calc
        _ ≤ s * t := htotal _
        _ = (∑ i ∈ Finset.range t, (C.colorClass i).ncard) := by
          rw [← Nat.Iio_eq_range, hsmall t le_rfl, mul_comm]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem cdsColorable_of_rect :
    ∀ (μ : YoungDiagram) (a b : ℕ),
      (∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
      μ.toSimpleGraph.CDSColorable := by
  intro μ a b hab
  let e : μ.Cell ≃ Fin a × Fin b :=
    { toFun := fun x => ⟨⟨x.val.1, ((hab x.val).mp x.property).1⟩,
        ⟨x.val.2, ((hab x.val).mp x.property).2⟩⟩
      invFun := fun x => ⟨(x.1.val, x.2.val), (hab _).mpr ⟨x.1.isLt, x.2.isLt⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl }
  have hAdj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ ((e x).1 = (e y).1 ∨ (e x).2 = (e y).2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    have h₁ : (e x).1 = (e y).1 ↔ x.val.1 = y.val.1 := Fin.ext_iff
    have h₂ : (e x).2 = (e y).2 ↔ x.val.2 = y.val.2 := Fin.ext_iff
    rw [h₁, h₂]
    grind
  by_cases h : a ≤ b
  · exact rectangleColoring h e _ hAdj
  · apply rectangleColoring (Nat.le_of_not_ge h) (e.trans (Equiv.prodComm _ _))
    intro x y
    change μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ ((e x).2 = (e y).2 ∨ (e x).1 = (e y).1)
    rw [hAdj x y, or_comm]

end OMA.Proof_LatinTableau_R2_H1.Rect

/- ### Part 2: General CDS / cut / König-Birkhoff helpers and 2-step (L-shape) Young diagrams -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01f54bc9e20f36a05787734b9d0feaf9acd08ef1/reductions/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2.lean (via LTS Wiki)

namespace OMA.Proof_LatinTableau_R2_H1.LShape

open SimpleGraph BigOperators

/- ### 1. General Young-diagram and CDS-colorability lemmas -/

private theorem adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

theorem cdsColorable_of_coloring_bound (μ : YoungDiagram)
    (C : μ.toSimpleGraph.Coloring ℕ)
    (hupper : ∀ (k : ℕ) (f : Fin k → Set μ.Cell),
      (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) →
      (⋃ i, f i).ncard ≤ ∑ i < k, (C.colorClass i).ncard) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let sizes : Set ℕ :=
    {n | ∃ f : Fin k → Set μ.Cell, (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbound : BddAbove sizes := ⟨Fintype.card μ.Cell, by
    rintro n ⟨f, _, rfl⟩
    calc
      (⋃ i, f i).ncard ≤ (Set.univ : Set μ.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card μ.Cell := by simp⟩
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbound
    refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    · rintro n ⟨f, hf, rfl⟩
      exact hupper k f hf

theorem cdsColorable_of_transpose (μ : YoungDiagram)
    (h : μ.transpose.toSimpleGraph.CDSColorable) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  obtain ⟨C', hC'⟩ := h
  let e : μ.Cell ≃ μ.transpose.Cell :=
    { toFun := fun x => ⟨x.val.swap, by
        simpa [YoungDiagram.mem_transpose] using x.property⟩
      invFun := fun y => ⟨y.val.swap, by
        have hy := y.property
        simpa [YoungDiagram.mem_transpose] using hy⟩
      left_inv := fun x => Subtype.ext (Prod.swap_swap x.val)
      right_inv := fun y => Subtype.ext (Prod.swap_swap y.val) }
  have hAdj : ∀ x y : μ.Cell, μ.toSimpleGraph.Adj x y ↔ μ.transpose.toSimpleGraph.Adj (e x) (e y) := by
    intro x y
    rw [adj_iff, adj_iff]
    have hne : x ≠ y ↔ e x ≠ e y := e.injective.ne_iff.symm
    have h1 : (e x).val.1 = x.val.2 := rfl
    have h2 : (e x).val.2 = x.val.1 := rfl
    have h3 : (e y).val.1 = y.val.2 := rfl
    have h4 : (e y).val.2 = y.val.1 := rfl
    rw [hne, h1, h2, h3, h4, or_comm]
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => C' (e x)) (by
    intro x y hxy
    exact C'.valid ((hAdj x y).mp hxy))
  have hclass (i : ℕ) : (C.colorClass i).ncard = (C'.colorClass i).ncard := by
    have himg : e '' (C.colorClass i) = C'.colorClass i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by change C' (e (e.symm y)) = i; rw [e.apply_symm_apply]; exact hy, e.apply_symm_apply y⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hsum : (∑ i < k, (C.colorClass i).ncard) = (∑ i < k, (C'.colorClass i).ncard) :=
    Finset.sum_congr rfl fun i _ => hclass i
  rw [hsum, hC' k]
  let g : Fin k → Set μ.transpose.Cell := fun i => e '' (f i)
  have hg : ∀ i, μ.transpose.toSimpleGraph.IsIndepSet (g i) := by
    intro i u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    intro hadj
    exact hf i hx hy (fun hxy => huv (congrArg e hxy)) ((hAdj x y).mpr hadj)
  have hunion : (⋃ i, g i) = e '' (⋃ i, f i) := by
    ext y
    simp [g]
  have hbound : BddAbove {n | ∃ f' : Fin k → Set μ.transpose.Cell,
      (∀ i, μ.transpose.toSimpleGraph.IsIndepSet (f' i)) ∧ (⋃ i, f' i).ncard = n} :=
    ⟨Fintype.card μ.transpose.Cell, by
      rintro n ⟨f', _, rfl⟩
      calc
        (⋃ i, f' i).ncard ≤ (Set.univ : Set μ.transpose.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card μ.transpose.Cell := by simp⟩
  have hcard : (⋃ i, g i).ncard = (⋃ i, f i).ncard := by
    rw [hunion, Set.ncard_image_of_injective _ e.injective]
  rw [← hcard]
  exact le_csSup hbound ⟨g, hg, rfl⟩

theorem ncard_iUnion_le_cut (μ : YoungDiagram) (a b k : ℕ)
    (f : Fin k → Set μ.Cell) (hf : ∀ i, μ.toSimpleGraph.IsIndepSet (f i)) :
    (⋃ i, f i).ncard ≤ k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard := by
  classical
  let R : Set μ.Cell := {x | x.val.1 < a}
  let L : Set μ.Cell := {x | x.val.2 < b}
  let T : Set μ.Cell := {x | a ≤ x.val.1 ∧ b ≤ x.val.2}
  have hsub : (⋃ i, f i) ⊆ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T := by
    intro x hx
    by_cases ha : x.val.1 < a
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hi, ha⟩))
    · by_cases hb : x.val.2 < b
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hb⟩))
      · exact Or.inr ⟨by omega, by omega⟩
  have hR (i : Fin k) : (f i ∩ R).ncard ≤ a := by
    have hmap : ∀ x ∈ f i ∩ R, x.val.1 ∈ (Finset.range a : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, R] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.1) (f i ∩ R) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inl hxy⟩)
    calc
      (f i ∩ R).ncard ≤ (Finset.range a : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.1) hmap hinj (Set.toFinite _)
      _ = a := by simp
  have hL (i : Fin k) : (f i ∩ L).ncard ≤ b := by
    have hmap : ∀ x ∈ f i ∩ L, x.val.2 ∈ (Finset.range b : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, L] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) (f i ∩ L) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inr hxy⟩)
    calc
      (f i ∩ L).ncard ≤ (Finset.range b : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
      _ = b := by simp
  have hUR : (⋃ i, f i ∩ R).ncard ≤ k * a := by
    calc
      (⋃ i, f i ∩ R).ncard ≤ ∑ i : Fin k, (f i ∩ R).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, a := Finset.sum_le_sum fun i _ => hR i
      _ = k * a := by simp
  have hUL : (⋃ i, f i ∩ L).ncard ≤ k * b := by
    calc
      (⋃ i, f i ∩ L).ncard ≤ ∑ i : Fin k, (f i ∩ L).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, b := Finset.sum_le_sum fun i _ => hL i
      _ = k * b := by simp
  calc
    (⋃ i, f i).ncard ≤ (((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)).ncard + T.ncard := Set.ncard_union_le _ _
    _ ≤ ((⋃ i, f i ∩ R).ncard + (⋃ i, f i ∩ L).ncard) + T.ncard := by
      have := Set.ncard_union_le (⋃ i, f i ∩ R) (⋃ i, f i ∩ L)
      omega
    _ ≤ (k * a + k * b) + T.ncard := by omega
    _ = k * (a + b) + T.ncard := by ring

/- ### 2. Combinatorial building blocks (König via Hall, cyclic weights, greedy top-up) -/

theorem exists_regular_matrix_decomp {m d : ℕ} (M : Fin m → Fin m → ℕ)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, M i j = d)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, M i j = d) :
    ∃ σ : Fin d → Equiv.Perm (Fin m),
      ∀ i j : Fin m, (Finset.univ.filter (fun c : Fin d => σ c i = j)).card = M i j := by
  classical
  induction d generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h0 : M i j = 0 := by
      have hsum := hrow i
      exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    simp [h0]
  | succ d ih =>
    let t : Fin m → Finset (Fin m) := fun i => Finset.univ.filter (fun j => 0 < M i j)
    have hHall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
      intro s
      have hmul : (d + 1) * s.card ≤ (d + 1) * (s.biUnion t).card := by
        calc
          (d + 1) * s.card = ∑ _i ∈ s, (d + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ i ∈ s, ∑ j : Fin m, M i j :=
            Finset.sum_congr rfl fun i _ => (hrow i).symm
          _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            by_contra hne
            apply hj
            exact Finset.mem_biUnion.mpr
              ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
          _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j := Finset.sum_comm
          _ ≤ ∑ j ∈ s.biUnion t, ∑ i : Fin m, M i j :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ _j ∈ s.biUnion t, (d + 1) :=
            Finset.sum_congr rfl fun j _ => hcol j
          _ = (d + 1) * (s.biUnion t).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    let π : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hπ_pos : ∀ i : Fin m, 1 ≤ M i (π i) := fun i => by
      have hmem : π i ∈ t i := hf_mem i
      exact Nat.succ_le_of_lt (by simpa [t, Finset.mem_filter] using hmem)
    let M' : Fin m → Fin m → ℕ := fun i j => if π i = j then M i j - 1 else M i j
    have hrow' : ∀ i : Fin m, ∑ j : Fin m, M' i j = d := by
      intro i
      have hsplit : ∑ j : Fin m, M i j = ∑ j : Fin m, (M' i j + if π i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [M']
        split_ifs with h
        · subst h; have := hπ_pos i; omega
        · omega
      rw [Finset.sum_add_distrib] at hsplit
      have h1 : (∑ j : Fin m, if π i = j then (1 : ℕ) else 0) = 1 := by simp
      rw [hrow i, h1] at hsplit
      omega
    have hcol' : ∀ j : Fin m, ∑ i : Fin m, M' i j = d := by
      intro j
      have hsplit : ∑ i : Fin m, M i j = ∑ i : Fin m, (M' i j + if π i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [M']
        split_ifs with h
        · subst h; have := hπ_pos i; omega
        · omega
      rw [Finset.sum_add_distrib] at hsplit
      have h1 : (∑ i : Fin m, if π i = j then (1 : ℕ) else 0) = 1 := by
        have hiff : ∀ i : Fin m, (π i = j) ↔ (i = π.symm j) := fun i =>
          ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
           fun h => by rw [h, Equiv.apply_symm_apply]⟩
        simp only [hiff]
        simp
      rw [hcol j, h1] at hsplit
      omega
    obtain ⟨σ', hσ'⟩ := ih M' hrow' hcol'
    refine ⟨Fin.cons π σ', fun i j => ?_⟩
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, hσ' i j]
    simp only [M']
    split_ifs with h
    · subst h; have := hπ_pos i; omega
    · omega

private theorem mod_add_inj_nat {P j₁ j₂ k : ℕ} (h1 : j₁ < k) (h2 : j₂ < k)
    (h : (P + j₁) % k = (P + j₂) % k) : j₁ = j₂ := by
  have hk : 0 < k := by omega
  have hP : P % k < k := Nat.mod_lt P hk
  have heq : (P % k + j₁) % k = (P % k + j₂) % k := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
  have hsimp (a : ℕ) (ha : a < k) :
      (P % k + a) % k = if P % k + a < k then P % k + a else P % k + a - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsimp j₁ h1, hsimp j₂ h2] at heq
  split_ifs at heq <;> omega

private theorem card_filter_range_add (a b : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range (a + b)).filter Q).card =
      ((Finset.range a).filter Q).card +
        ((Finset.range b).filter (fun j => Q (a + j))).card := by
  have hunion :
      (Finset.range (a + b)).filter Q =
        (Finset.range a).filter Q ∪
          ((Finset.range b).filter (fun j => Q (a + j))).image (a + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hQx⟩
      by_cases hlt : x < a
      · exact Or.inl ⟨hlt, hQx⟩
      · exact Or.inr ⟨x - a, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩, by omega⟩
    · rintro (⟨hlt, hQx⟩ | ⟨j, ⟨hj, hQj⟩, rfl⟩)
      · exact ⟨by omega, hQx⟩
      · exact ⟨by omega, hQj⟩
  have hdisj :
      Disjoint ((Finset.range a).filter Q)
        (((Finset.range b).filter (fun j => Q (a + j))).image (a + ·)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

private theorem card_filter_mod_mul {k s r : ℕ} (hr : r < k) :
    ((Finset.range (k * s)).filter (fun x => x % k = r)).card = s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hmul : k * (s + 1) = k * s + k := by ring
    rw [hmul, card_filter_range_add, ih]
    have hblock : ((Finset.range k).filter (fun j => (k * s + j) % k = r)).card = 1 := by
      have heq : (Finset.range k).filter (fun j => (k * s + j) % k = r) = {r} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hmod⟩
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
          exact hmod
        · rintro rfl
          exact ⟨hr, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      rw [heq, Finset.card_singleton]
    rw [hblock]

private theorem exists_cyclic_weight (k n s : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (hsum : ∑ t ∈ Finset.range n, f t = k * s) :
    ∃ W : ℕ → ℕ → ℕ,
      (∀ t r, f t ≤ k → W t r ≤ 1) ∧
      (∀ t, ∑ r ∈ Finset.range k, W t r = f t) ∧
      (∀ r, r < k → ∑ t ∈ Finset.range n, W t r = s) := by
  let psum : ℕ → ℕ := fun i => ∑ u ∈ Finset.range i, f u
  let W : ℕ → ℕ → ℕ := fun t r =>
    ((Finset.range (f t)).filter (fun j => (psum t + j) % k = r)).card
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t r hf
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    exact mod_add_inj_nat (by omega) (by omega) (hj₁.2.trans hj₂.2.symm)
  · intro t
    rw [← Finset.card_range (f t)]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun j => (psum t + j) % k)
      (t := Finset.range k)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))]
  · intro r hr
    have hrange : ∀ m : ℕ, ∑ t ∈ Finset.range m, W t r =
        ((Finset.range (psum m)).filter (fun x => x % k = r)).card := by
      intro m
      induction m with
      | zero => simp [psum]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hps : psum (m + 1) = psum m + f m := Finset.sum_range_succ f m
        rw [hps, card_filter_range_add]
    rw [hrange n]
    change ((Finset.range (∑ t ∈ Finset.range n, f t)).filter (fun x => x % k = r)).card = s
    rw [hsum]
    exact card_filter_mod_mul hr

private theorem exists_top_up {m : ℕ} (L : Fin m → ℕ) (cap Δ : ℕ)
    (hL : ∀ t, L t ≤ cap) (hΔ : ∑ t : Fin m, L t + Δ ≤ m * cap) :
    ∃ b : Fin m → ℕ, (∀ t, L t ≤ b t ∧ b t ≤ cap) ∧ ∑ t : Fin m, b t = ∑ t : Fin m, L t + Δ := by
  classical
  induction Δ with
  | zero =>
    exact ⟨L, fun t => ⟨le_rfl, hL t⟩, by simp⟩
  | succ Δ ih =>
    obtain ⟨b₀, hb₀, hsum₀⟩ := ih (by omega)
    have hlt : ∑ t : Fin m, b₀ t < ∑ _t : Fin m, cap := by
      rw [hsum₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_lt_of_sum_lt hlt
    let b : Fin m → ℕ := fun t => if t = t₀ then b₀ t + 1 else b₀ t
    refine ⟨b, fun t => ?_, ?_⟩
    · simp only [b]
      split_ifs with h
      · subst h; exact ⟨by have := (hb₀ t).1; omega, by omega⟩
      · exact hb₀ t
    · have hstep : ∑ t : Fin m, b t = ∑ t : Fin m, b₀ t + 1 := by
        have hsplit : ∑ t : Fin m, b t = ∑ t : Fin m, (b₀ t + if t = t₀ then 1 else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [b]
          split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib]
        simp
      omega

private theorem filter_range_eq_range_card {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ u t, u < t → t < m → P t → P u) :
    (Finset.range m).filter P = Finset.range ((Finset.range m).filter P).card := by
  set S := (Finset.range m).filter P
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hle : S.card ≤ x := by omega
    have hxm : x < m := (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    have hPx : P x := (Finset.mem_filter.mp hx).2
    have hsub2 : Finset.range (x + 1) ⊆ S := by
      intro u hu
      have hux : u ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_cases heq : u = x
      · rwa [heq]
      · exact hdown u x (by omega) hxm hPx
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

/- ### 3. Complete two-row-length (L-shape) CDS-colorability theorem -/

private theorem cdsColorable_of_lshape_le (μ : YoungDiagram)
    (r₁ r₂ c₂ w : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc₂ : 1 ≤ c₂) (hw : 1 ≤ w)
    (hRC : r₁ + r₂ ≤ c₂ + w)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₂ + w) ∨ (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let R : ℕ := r₁ + r₂
  let m : ℕ := c₂ + w
  let p : ℕ := min c₂ r₂
  have hm_pos : 0 < m := by omega
  -- Cumulative coverage target F k = k * r₁ + D k
  let F : ℕ → ℕ := fun k =>
    min (k * (r₁ + p)) (min (k * c₂ + r₁ * w) (k * r₁ + r₂ * c₂))
  let D : ℕ → ℕ := fun k => F k - k * r₁
  let d : ℕ → ℕ := fun t => D (t + 1) - D t
  -- Basic arithmetic inequalities for F, D, d
  have hmid_ge_right : ∀ k, k ≤ m → r₁ ≥ c₂ → k * r₁ + r₂ * c₂ ≤ k * c₂ + r₁ * w := by
    intro k hk hge
    have hk' : k ≤ c₂ + w := hk
    have h1 : r₁ + r₂ ≤ c₂ + w := hRC
    zify at hk' h1 hge ⊢
    nlinarith
  have hF_ge : ∀ k, k ≤ m → k * r₁ ≤ F k := by
    intro k hk
    refine le_min ?_ (le_min ?_ ?_)
    · exact Nat.mul_le_mul_left k (Nat.le_add_right r₁ p)
    · by_cases hge : c₂ ≤ r₁
      · have := hmid_ge_right k hk hge; omega
      · have hlt : r₁ ≤ c₂ := by omega
        have := Nat.mul_le_mul_left k hlt
        omega
    · exact Nat.le_add_right _ _
  have hD_add : ∀ k, k ≤ m → k * r₁ + D k = F k := fun k hk => by
    have := hF_ge k hk
    dsimp only [D]
    omega
  have hD_zero : D 0 = 0 := by simp [D, F]
  have hD_m : D m = r₂ * c₂ := by
    have hFm : F m = m * r₁ + r₂ * c₂ := by
      have h1 : m * r₁ + r₂ * c₂ ≤ m * (r₁ + p) := by
        have hmp : r₂ * c₂ ≤ m * p := by
          by_cases hcr : c₂ ≤ r₂
          · have hp : p = c₂ := min_eq_left hcr
            rw [hp]
            have : r₂ ≤ m := by omega
            exact Nat.mul_le_mul_right c₂ this
          · have hp : p = r₂ := min_eq_right (by omega)
            rw [hp]
            have : c₂ ≤ m := by omega
            calc
              r₂ * c₂ = c₂ * r₂ := mul_comm _ _
              _ ≤ m * r₂ := Nat.mul_le_mul_right r₂ this
        calc
          m * r₁ + r₂ * c₂ ≤ m * r₁ + m * p := Nat.add_le_add_left hmp _
          _ = m * (r₁ + p) := (Nat.mul_add m r₁ p).symm
      have h2 : m * r₁ + r₂ * c₂ ≤ m * c₂ + r₁ * w := by
        have hRle : R ≤ m := hRC
        calc
          m * r₁ + r₂ * c₂ = (c₂ + w) * r₁ + r₂ * c₂ := rfl
          _ = (r₁ + r₂) * c₂ + r₁ * w := by ring
          _ ≤ m * c₂ + r₁ * w := Nat.add_le_add_right (Nat.mul_le_mul_right c₂ hRle) _
      dsimp only [F]
      have hmin2 : min (m * c₂ + r₁ * w) (m * r₁ + r₂ * c₂) = m * r₁ + r₂ * c₂ := min_eq_right h2
      rw [hmin2, min_eq_right h1]
    dsimp only [D]
    rw [hFm]
    omega
  have hD_mono : ∀ t, t < m → D t ≤ D (t + 1) := by
    intro t ht
    have hstep : F t + r₁ ≤ F (t + 1) := by
      have hFt1 : F t ≤ t * (r₁ + p) := min_le_left _ _
      have hFt2 : F t ≤ t * c₂ + r₁ * w := le_trans (min_le_right _ _) (min_le_left _ _)
      have hFt3 : F t ≤ t * r₁ + r₂ * c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
      refine le_min ?_ (le_min ?_ ?_)
      · calc
          F t + r₁ ≤ t * (r₁ + p) + r₁ := Nat.add_le_add_right hFt1 _
          _ ≤ t * (r₁ + p) + (r₁ + p) := Nat.add_le_add_left (Nat.le_add_right _ _) _
          _ = (t + 1) * (r₁ + p) := by ring
      · by_cases hge : c₂ ≤ r₁
        · have hmid := hmid_ge_right (t + 1) (by omega) hge
          calc
            F t + r₁ ≤ (t * r₁ + r₂ * c₂) + r₁ := Nat.add_le_add_right hFt3 _
            _ = (t + 1) * r₁ + r₂ * c₂ := by ring
            _ ≤ (t + 1) * c₂ + r₁ * w := hmid
        · calc
            F t + r₁ ≤ (t * c₂ + r₁ * w) + c₂ := by omega
            _ = (t + 1) * c₂ + r₁ * w := by ring
      · calc
          F t + r₁ ≤ (t * r₁ + r₂ * c₂) + r₁ := Nat.add_le_add_right hFt3 _
          _ = (t + 1) * r₁ + r₂ * c₂ := by ring
    have h1 := hD_add t (by omega)
    have h2 := hD_add (t + 1) (by omega)
    have hr_mul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
    omega
  have hd_le_p : ∀ t, t < m → d t ≤ p := by
    intro t ht
    have hstep : F (t + 1) ≤ F t + r₁ + p := by
      rcases min_choice (t * (r₁ + p)) (min (t * c₂ + r₁ * w) (t * r₁ + r₂ * c₂)) with hA | hBC
      · have hFt : F t = t * (r₁ + p) := hA
        have hle : F (t + 1) ≤ (t + 1) * (r₁ + p) := min_le_left _ _
        have hexp : (t + 1) * (r₁ + p) = t * (r₁ + p) + r₁ + p := by ring
        omega
      · rcases min_choice (t * c₂ + r₁ * w) (t * r₁ + r₂ * c₂) with hB | hC
        · have hFt : F t = t * c₂ + r₁ * w := hBC.trans hB
          have hFt_le : t * c₂ + r₁ * w ≤ t * (r₁ + p) := by
            rw [← hFt]; exact min_le_left _ _
          have ht_pos : 0 < t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            subst ht0
            simp only [zero_mul, zero_add] at hFt_le
            have : 1 ≤ r₁ * w := Nat.mul_pos hr₁ hw
            omega
          have hc2_lt : c₂ ≤ r₁ + p := by
            by_contra hgt
            have : t * (r₁ + p) < t * c₂ := Nat.mul_lt_mul_of_pos_left (by omega) ht_pos
            omega
          have hle : F (t + 1) ≤ (t + 1) * c₂ + r₁ * w :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hexp : (t + 1) * c₂ + r₁ * w = (t * c₂ + r₁ * w) + c₂ := by ring
          omega
        · have hFt : F t = t * r₁ + r₂ * c₂ := hBC.trans hC
          have hle : F (t + 1) ≤ (t + 1) * r₁ + r₂ * c₂ :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hexp : (t + 1) * r₁ + r₂ * c₂ = (t * r₁ + r₂ * c₂) + r₁ := by ring
          omega
    have h1 := hD_add t (by omega)
    have h2 := hD_add (t + 1) (by omega)
    have hmono := hD_mono t ht
    have hr_mul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
    dsimp only [d]
    omega
  have hd_anti : ∀ t, t + 1 < m → d (t + 1) ≤ d t := by
    intro t ht
    have hconc : F t + F (t + 2) ≤ 2 * F (t + 1) := by
      rcases min_choice ((t + 1) * (r₁ + p))
          (min ((t + 1) * c₂ + r₁ * w) ((t + 1) * r₁ + r₂ * c₂)) with hA | hBC
      · have h1 : F t ≤ t * (r₁ + p) := min_le_left _ _
        have h2 : F (t + 2) ≤ (t + 2) * (r₁ + p) := min_le_left _ _
        have hlin : t * (r₁ + p) + (t + 2) * (r₁ + p) = 2 * ((t + 1) * (r₁ + p)) := by ring
        have hEq : F (t + 1) = (t + 1) * (r₁ + p) := hA
        omega
      · rcases min_choice ((t + 1) * c₂ + r₁ * w) ((t + 1) * r₁ + r₂ * c₂) with hB | hC
        · have h1 : F t ≤ t * c₂ + r₁ * w := le_trans (min_le_right _ _) (min_le_left _ _)
          have h2 : F (t + 2) ≤ (t + 2) * c₂ + r₁ * w :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hlin : (t * c₂ + r₁ * w) + ((t + 2) * c₂ + r₁ * w) =
              2 * ((t + 1) * c₂ + r₁ * w) := by ring
          have hEq : F (t + 1) = (t + 1) * c₂ + r₁ * w := hBC.trans hB
          omega
        · have h1 : F t ≤ t * r₁ + r₂ * c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
          have h2 : F (t + 2) ≤ (t + 2) * r₁ + r₂ * c₂ :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hlin : (t * r₁ + r₂ * c₂) + ((t + 2) * r₁ + r₂ * c₂) =
              2 * ((t + 1) * r₁ + r₂ * c₂) := by ring
          have hEq : F (t + 1) = (t + 1) * r₁ + r₂ * c₂ := hBC.trans hC
          omega
    have h0 := hD_add t (by omega)
    have h1 := hD_add (t + 1) (by omega)
    have h2 := hD_add (t + 2) (by omega)
    have hm1 := hD_mono t (by omega)
    have hm2 : D (t + 1) ≤ D (t + 2) := hD_mono (t + 1) ht
    have hlin : t * r₁ + (t + 2) * r₁ = 2 * ((t + 1) * r₁) := by ring
    change D (t + 2) - D (t + 1) ≤ D (t + 1) - D t
    omega
  have hd_anti_le : ∀ u t, u ≤ t → t < m → d t ≤ d u := by
    intro u t hut htm
    induction t with
    | zero =>
      have : u = 0 := by omega
      subst this; exact le_rfl
    | succ t ih =>
      by_cases heq : u = t + 1
      · subst heq; exact le_rfl
      · exact le_trans (hd_anti t htm) (ih (by omega) (by omega))
  have hsum_d : ∀ k, k ≤ m → ∑ t ∈ Finset.range k, d t = D k := by
    intro k hk
    induction k with
    | zero => simp [hD_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hm := hD_mono k (by omega)
      dsimp only [d]
      omega
  -- Target multiplicities L_t, b_t, a_t, e_t
  let L : Fin m → ℕ := fun t => d t.val + r₁ - c₂
  let cap : ℕ := min r₁ w
  have hL_le_cap : ∀ t : Fin m, L t ≤ cap := by
    intro t
    have hdp : d t.val ≤ p := hd_le_p t.val t.isLt
    have h1 : d t.val ≤ c₂ := le_trans hdp (min_le_left _ _)
    have h2 : d t.val ≤ r₂ := le_trans hdp (min_le_right _ _)
    dsimp only [L, cap]
    omega
  have hL_sum_le : ∑ t : Fin m, L t ≤ r₁ * w := by
    rw [Fin.sum_univ_eq_sum_range (fun t => d t + r₁ - c₂) m]
    set S := (Finset.range m).filter (fun t => c₂ < d t + r₁)
    let k₀ : ℕ := S.card
    have hS_eq : S = Finset.range k₀ := by
      refine filter_range_eq_range_card (fun t => c₂ < d t + r₁) fun u t hut htm hPt => ?_
      have := hd_anti_le u t (by omega) htm
      omega
    have hS_card_le : k₀ ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => c₂ < d t + r₁) (Finset.range m))
      simpa [k₀] using this
    have hsum_filter :
        ∑ t ∈ Finset.range m, (d t + r₁ - c₂) = ∑ t ∈ S, (d t + r₁ - c₂) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot
      push Not at hnot
      have := hnot ht
      omega
    have hadd_back :
        ∑ t ∈ S, (d t + r₁ - c₂) + k₀ * c₂ = F k₀ := by
      have hterm : ∑ t ∈ S, ((d t + r₁ - c₂) + c₂) = ∑ t ∈ S, (d t + r₁) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hgt : c₂ < d t + r₁ := (Finset.mem_filter.mp ht).2
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      change ∑ t ∈ S, (d t + r₁ - c₂) + k₀ * c₂ = ∑ t ∈ S, (d t + r₁) at hterm
      rw [hterm, hS_eq, Finset.sum_add_distrib, hsum_d k₀ hS_card_le,
        Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm, hD_add k₀ hS_card_le]
    have hF_le : F k₀ ≤ k₀ * c₂ + r₁ * w :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    omega
  have htarget_le : r₁ * w ≤ m * cap := by
    by_cases h : r₁ ≤ w
    · have hcap : cap = r₁ := min_eq_left h
      rw [hcap]
      have hwle : w ≤ m := by omega
      calc
        r₁ * w = w * r₁ := mul_comm _ _
        _ ≤ m * r₁ := Nat.mul_le_mul_right r₁ hwle
    · have hcap : cap = w := min_eq_right (by omega)
      rw [hcap]
      have hrle : r₁ ≤ m := by omega
      exact Nat.mul_le_mul_right w hrle
  obtain ⟨b, hb_bounds, hb_sum⟩ :=
    exists_top_up L cap (r₁ * w - ∑ t : Fin m, L t) hL_le_cap (by omega)
  have hb_sum_eq : ∑ t : Fin m, b t = r₁ * w := by omega
  have hb_le_r1 : ∀ t : Fin m, b t ≤ r₁ := fun t => le_trans (hb_bounds t).2 (min_le_left _ _)
  have hb_le_w : ∀ t : Fin m, b t ≤ w := fun t => le_trans (hb_bounds t).2 (min_le_right _ _)
  let a : Fin m → ℕ := fun t => r₁ - b t
  let e : Fin m → ℕ := fun t => c₂ - a t - d t.val
  have ha_le : ∀ t : Fin m, a t ≤ r₁ := fun t => Nat.sub_le _ _
  have ha_add_b : ∀ t : Fin m, a t + b t = r₁ := fun t => by
    have := hb_le_r1 t; dsimp only [a]; omega
  have ha_add_d_le : ∀ t : Fin m, a t + d t.val ≤ c₂ := fun t => by
    have hLb := (hb_bounds t).1
    have hbr := hb_le_r1 t
    dsimp only [L, a] at hLb ⊢
    omega
  have ha_d_e : ∀ t : Fin m, a t + d t.val + e t = c₂ := fun t => by
    have := ha_add_d_le t; dsimp only [e]; omega
  have hsum_a : ∑ t : Fin m, a t = r₁ * c₂ := by
    have htot : ∑ t : Fin m, (a t + b t) = m * r₁ := by
      simp only [ha_add_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, hb_sum_eq] at htot
    have hm_eq : m * r₁ = r₁ * c₂ + r₁ * w := by
      change (c₂ + w) * r₁ = r₁ * c₂ + r₁ * w
      ring
    omega
  have hsum_d_fin : ∑ t : Fin m, d t.val = r₂ * c₂ := by
    rw [Fin.sum_univ_eq_sum_range d m, hsum_d m le_rfl, hD_m]
  have hsum_e : ∑ t : Fin m, e t = (m - R) * c₂ := by
    have htot : ∑ t : Fin m, (a t + d t.val + e t) = m * c₂ := by
      simp only [ha_d_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_a, hsum_d_fin] at htot
    have hmul : r₁ * c₂ + r₂ * c₂ + (m - R) * c₂ = m * c₂ := by
      have hRm : R ≤ m := hRC
      calc
        r₁ * c₂ + r₂ * c₂ + (m - R) * c₂ = (R + (m - R)) * c₂ := by
          change r₁ * c₂ + r₂ * c₂ + (m - (r₁ + r₂)) * c₂ = (r₁ + r₂ + (m - (r₁ + r₂))) * c₂
          ring
        _ = m * c₂ := by rw [Nat.add_sub_cancel' hRm]
    omega
  -- Extend Fin m functions to ℕ → ℕ for cweight
  let bf : ℕ → ℕ := fun t => if h : t < m then b ⟨t, h⟩ else 0
  let bcf : ℕ → ℕ := fun t => if h : t < m then w - b ⟨t, h⟩ else 0
  let df : ℕ → ℕ := fun t => if h : t < m then d t else 0
  let ef : ℕ → ℕ := fun t => if h : t < m then e ⟨t, h⟩ else 0
  have hsum_bf : ∑ t ∈ Finset.range m, bf t = r₁ * w := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [bf] using hb_sum_eq
  have hsum_bcf : ∑ t ∈ Finset.range m, bcf t = (m - r₁) * w := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ t : Fin m, (w - b t + b t) = m * w := by
      have heq : ∀ t : Fin m, w - b t + b t = w := fun t => Nat.sub_add_cancel (hb_le_w t)
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, hb_sum_eq] at h1
    have hmul : (m - r₁) * w + r₁ * w = m * w := by
      have hr1m : r₁ ≤ m := by omega
      calc
        (m - r₁) * w + r₁ * w = (m - r₁ + r₁) * w := (Nat.add_mul _ _ _).symm
        _ = m * w := by rw [Nat.sub_add_cancel hr1m]
    have hbf_eq : (∑ t : Fin m, bcf t.val) = ∑ t : Fin m, (w - b t) :=
      Finset.sum_congr rfl fun t _ => by simp [bcf, t.isLt]
    rw [hbf_eq]
    omega
  have hsum_df : ∑ t ∈ Finset.range m, df t = r₂ * c₂ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [df] using hsum_d_fin
  have hsum_ef : ∑ t ∈ Finset.range m, ef t = (m - R) * c₂ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [ef] using hsum_e
  -- Obtain cyclic multi-assignment weight functions via exists_cyclic_weight
  obtain ⟨W_bf, hW_bf_le, hW_bf_right, hW_bf_left⟩ :=
    exists_cyclic_weight r₁ m w (by omega) bf hsum_bf
  obtain ⟨W_bcf, _, hW_bcf_right, hW_bcf_left⟩ :=
    exists_cyclic_weight (m - r₁) m w (by omega) bcf hsum_bcf
  obtain ⟨W_df, hW_df_le, hW_df_right, hW_df_left⟩ :=
    exists_cyclic_weight r₂ m c₂ (by omega) df hsum_df
  have hW_ef_ex : ∃ W_ef : ℕ → ℕ → ℕ,
      (R < m → ∀ t, ∑ r ∈ Finset.range (m - R), W_ef t r = ef t) ∧
      (∀ r, r < m - R → ∑ t ∈ Finset.range m, W_ef t r = c₂) := by
    by_cases hRm : R < m
    · obtain ⟨W, _, hright, hleft⟩ := exists_cyclic_weight (m - R) m c₂ (by omega) ef hsum_ef
      exact ⟨W, fun _ => hright, hleft⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hRm, fun _ hr => by omega⟩
  obtain ⟨W_ef, hW_ef_right, hW_ef_left⟩ := hW_ef_ex
  -- Construct w-regular matrix M_B : Fin m → Fin m → ℕ
  let M_B : Fin m → Fin m → ℕ := fun t r =>
    if r.val < r₁ then W_bf t.val r.val
    else W_bcf t.val (r.val - r₁)
  have hM_B_le_one : ∀ (t r : Fin m), r.val < r₁ → M_B t r ≤ 1 := by
    intro t r hr
    simp only [M_B, hr, ↓reduceIte]
    exact hW_bf_le t.val r.val (by simp only [bf, t.isLt, ↓reduceDIte]; exact hb_le_r1 t)
  have hM_B_top_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_B t r = b t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_B t r =
        ∑ r ∈ Finset.range r₁, W_bf t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro x _ y _ hxy
        exact Fin.ext hxy
      · intro r hr
        have hlt : r < r₁ := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro r hr
        have hlt : r.val < r₁ := (Finset.mem_filter.mp hr).2
        simp [M_B, hlt]
    rw [hbi, hW_bf_right t.val]
    simp [bf, t.isLt]
  have hM_B_bot_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M_B t r = w - b t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M_B t r =
        ∑ r ∈ Finset.range (m - r₁), W_bcf t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - r₁) ?_ ?_ ?_ ?_
      · intro r hr
        have hge : ¬ r.val < r₁ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' : ¬ x.val < r₁ := (Finset.mem_filter.mp hx).2
        have hy' : ¬ y.val < r₁ := (Finset.mem_filter.mp hy).2
        dsimp only at hxy
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < m - r₁ := Finset.mem_range.mp hr
        refine ⟨⟨r₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have hge : ¬ r.val < r₁ := (Finset.mem_filter.mp hr).2
        simp [M_B, hge]
    rw [hbi, hW_bcf_right t.val]
    simp [bcf, t.isLt]
  have hM_B_row : ∀ t : Fin m, ∑ r : Fin m, M_B t r = w := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < r₁)]
    rw [hM_B_top_sum t, hM_B_bot_sum t]
    exact Nat.add_sub_of_le (hb_le_w t)
  have hM_B_col : ∀ r : Fin m, ∑ t : Fin m, M_B t r = w := by
    intro r
    by_cases hr : r.val < r₁
    · have heq : ∑ t : Fin m, M_B t r = ∑ t ∈ Finset.range m, W_bf t r.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W_bf t r.val) m]
        refine Finset.sum_congr rfl fun t _ => by simp [M_B, hr]
      rw [heq]
      exact hW_bf_left r.val hr
    · have heq : ∑ t : Fin m, M_B t r =
          ∑ t ∈ Finset.range m, W_bcf t (r.val - r₁) := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W_bcf t (r.val - r₁)) m]
        refine Finset.sum_congr rfl fun t _ => by simp [M_B, hr]
      rw [heq]
      exact hW_bcf_left (r.val - r₁) (by omega)
  -- Construct c₂-regular matrix M_AD : Fin m → Fin m → ℕ
  let M_AD : Fin m → Fin m → ℕ := fun t r =>
    if r.val < r₁ then 1 - M_B t r
    else if r.val < R then W_df t.val (r.val - r₁)
    else W_ef t.val (r.val - R)
  have hM_AD_le_one : ∀ (t r : Fin m), r.val < R → M_AD t r ≤ 1 := by
    intro t r hr
    by_cases h1 : r.val < r₁
    · simp only [M_AD, h1, ↓reduceIte]; omega
    · simp only [M_AD, h1, hr, ↓reduceIte]
      refine hW_df_le t.val (r.val - r₁) ?_
      simp only [df, t.isLt, ↓reduceDIte]
      exact le_trans (hd_le_p t.val t.isLt) (min_le_right _ _)
  have hM_AD_top_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_AD t r = a t := by
    intro t
    have hadd : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), (M_AD t r + M_B t r) = r₁ := by
      have heq : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_AD t r + M_B t r = 1 := by
        intro r hr
        have hlt : r.val < r₁ := (Finset.mem_filter.mp hr).2
        have hle := hM_B_le_one t r hlt
        simp only [M_AD, hlt, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun r : Fin m => r.val < r₁)).card = r₁ := by
        calc
          (Finset.univ.filter (fun r : Fin m => r.val < r₁)).card = (Finset.range r₁).card := by
            refine Finset.card_nbij (fun r : Fin m => r.val) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
            · intro x _ y _ hxy; exact Fin.ext hxy
            · intro r hr
              have hlt : r < r₁ := Finset.mem_range.mp hr
              exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          _ = r₁ := Finset.card_range r₁
      exact hcard
    rw [Finset.sum_add_distrib, hM_B_top_sum t] at hadd
    have := ha_add_b t
    omega
  have hM_AD_mid_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R), M_AD t r = d t.val := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R), M_AD t r =
        ∑ r ∈ Finset.range r₂, W_df t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - r₁) ?_ ?_ ?_ ?_
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < r₂ := Finset.mem_range.mp hr
        refine ⟨⟨r₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        simp [M_AD, h.1, h.2]
    rw [hbi, hW_df_right t.val]
    simp [df, t.isLt]
  have hM_AD_bot_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M_AD t r = e t := by
    intro t
    by_cases hRm : R < m
    · have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M_AD t r =
          ∑ r ∈ Finset.range (m - R), W_ef t.val r := by
        refine Finset.sum_nbij (fun r : Fin m => r.val - R) ?_ ?_ ?_ ?_
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          exact Finset.mem_range.mpr (by omega)
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          dsimp only at hxy
          exact Fin.ext (by omega)
        · intro r hr
          have hlt : r < m - R := Finset.mem_range.mp hr
          refine ⟨⟨R + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          have h1 : ¬ r.val < r₁ := by omega
          simp [M_AD, h1, h]
      rw [hbi, hW_ef_right hRm t.val]
      simp [ef, t.isLt]
    · have hReq : R = m := by omega
      have hempty : Finset.univ.filter (fun r : Fin m => ¬ r.val < R) = ∅ := by
        ext r; simp [hReq]
      have he0 : e t = 0 := by
        have hse : ∑ u : Fin m, e u = 0 := by rw [hsum_e, hReq]; simp
        exact (Finset.sum_eq_zero_iff.mp hse) t (Finset.mem_univ t)
      rw [hempty, Finset.sum_empty, he0]
  have hM_AD_real_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R), M_AD t r = a t + d t.val := by
    intro t
    have hpart : Finset.univ.filter (fun r : Fin m => r.val < R) =
        Finset.univ.filter (fun r : Fin m => r.val < r₁) ∪
          Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin m => r.val < r₁))
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R)) := by
      refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2.1 h1.2
    rw [hpart, Finset.sum_union hdisj, hM_AD_top_sum t, hM_AD_mid_sum t]
  have hM_AD_row : ∀ t : Fin m, ∑ r : Fin m, M_AD t r = c₂ := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < R)]
    rw [hM_AD_real_sum t, hM_AD_bot_sum t]
    exact ha_d_e t
  have hM_AD_col : ∀ r : Fin m, ∑ t : Fin m, M_AD t r = c₂ := by
    intro r
    by_cases h1 : r.val < r₁
    · have hadd : ∑ t : Fin m, (M_AD t r + M_B t r) = m := by
        have heq : ∀ t : Fin m, M_AD t r + M_B t r = 1 := fun t => by
          have hle := hM_B_le_one t r h1
          simp only [M_AD, h1, ↓reduceIte]
          omega
        simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, hM_B_col r] at hadd
      omega
    · by_cases h2 : r.val < R
      · have heq : ∑ t : Fin m, M_AD t r =
            ∑ t ∈ Finset.range m, W_df t (r.val - r₁) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W_df t (r.val - r₁)) m]
          refine Finset.sum_congr rfl fun t _ => by simp [M_AD, h1, h2]
        rw [heq]
        exact hW_df_left (r.val - r₁) (by omega)
      · have heq : ∑ t : Fin m, M_AD t r =
            ∑ t ∈ Finset.range m, W_ef t (r.val - R) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W_ef t (r.val - R)) m]
          refine Finset.sum_congr rfl fun t _ => by simp [M_AD, h1, h2]
        rw [heq]
        exact hW_ef_left (r.val - R) (by omega)
  -- Decompose M_B and M_AD into permutations
  obtain ⟨σ_B, hσ_B⟩ := exists_regular_matrix_decomp M_B hM_B_row hM_B_col
  obtain ⟨σ_AD, hσ_AD⟩ := exists_regular_matrix_decomp M_AD hM_AD_row hM_AD_col
  -- Helper bounds for cells of μ
  have hcell_row : ∀ x : μ.Cell, x.val.1 < R := fun x => by
    have := (hμ x.val).mp x.property; omega
  have hcell_col : ∀ x : μ.Cell, x.val.2 < c₂ + w := fun x => by
    have := (hμ x.val).mp x.property; omega
  have hcell_top_of_right : ∀ x : μ.Cell, ¬ x.val.2 < c₂ → x.val.1 < r₁ := fun x hx => by
    have := (hμ x.val).mp x.property; omega
  -- Define the explicit coloring C : μ.toSimpleGraph.Coloring ℕ
  let colorFn : μ.Cell → ℕ := fun x =>
    if h : x.val.2 < c₂ then
      ((σ_AD ⟨x.val.2, h⟩).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
    else
      ((σ_B ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩).symm
        ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
  have hcolor_lt : ∀ x : μ.Cell, colorFn x < m := fun x => by
    dsimp only [colorFn]
    split_ifs <;> exact Fin.isLt _
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colorFn (by
    intro x y hadj heq
    have hxy := (adj_iff μ x y).mp hadj
    rcases hxy with ⟨hne, hrow_eq | hcol_eq⟩
    · -- Same row: x.val.1 = y.val.1, x.val.2 ≠ y.val.2
      have hcol_ne : x.val.2 ≠ y.val.2 := fun h => hne (Subtype.ext (Prod.ext hrow_eq h))
      let r : Fin m := ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩
      let t : Fin m := ⟨colorFn x, hcolor_lt x⟩
      have hry : (⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ : Fin m) = r :=
        Fin.ext hrow_eq.symm
      by_cases hx2 : x.val.2 < c₂
      · by_cases hy2 : y.val.2 < c₂
        · let j₁ : Fin c₂ := ⟨x.val.2, hx2⟩
          let j₂ : Fin c₂ := ⟨y.val.2, hy2⟩
          have hj_ne : j₁ ≠ j₂ := fun h => hcol_ne (congrArg Fin.val h)
          have h1 : σ_AD j₁ t = r := by
            have ht : t = (σ_AD j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_AD j₂ t = r := by
            have ht : t = (σ_AD j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hsub : ({j₁, j₂} : Finset (Fin c₂)) ⊆ Finset.univ.filter (fun j => σ_AD j t = r) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hj_ne, hσ_AD t r] at hcard
          have hle := hM_AD_le_one t r (hcell_row x)
          omega
        · -- x in A, y in B: contradicts M_AD t r + M_B t r = 1
          have hr1 : r.val < r₁ := by
            have := hcell_top_of_right y hy2
            simpa [r, hrow_eq] using this
          let j₁ : Fin c₂ := ⟨x.val.2, hx2⟩
          let j₂ : Fin w := ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩
          have h1 : σ_AD j₁ t = r := by
            have ht : t = (σ_AD j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_B j₂ t = r := by
            have ht : t = (σ_B j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hp1 : 1 ≤ M_AD t r := by
            rw [← hσ_AD t r]
            exact Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          have hp2 : 1 ≤ M_B t r := by
            rw [← hσ_B t r]
            exact Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          have hcomp : M_AD t r = 1 - M_B t r := by simp [M_AD, hr1]
          omega
      · by_cases hy2 : y.val.2 < c₂
        · -- x in B, y in A
          have hr1 : r.val < r₁ := hcell_top_of_right x hx2
          let j₁ : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          let j₂ : Fin c₂ := ⟨y.val.2, hy2⟩
          have h1 : σ_B j₁ t = r := by
            have ht : t = (σ_B j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_AD j₂ t = r := by
            have ht : t = (σ_AD j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hp1 : 1 ≤ M_B t r := by
            rw [← hσ_B t r]
            exact Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          have hp2 : 1 ≤ M_AD t r := by
            rw [← hσ_AD t r]
            exact Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          have hcomp : M_AD t r = 1 - M_B t r := by simp [M_AD, hr1]
          omega
        · -- both x, y in B
          have hr1 : r.val < r₁ := hcell_top_of_right x hx2
          let j₁ : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          let j₂ : Fin w := ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩
          have hj_ne : j₁ ≠ j₂ := fun h => hcol_ne (by
            have hval := congrArg Fin.val h
            dsimp only [j₁, j₂] at hval
            omega)
          have h1 : σ_B j₁ t = r := by
            have ht : t = (σ_B j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_B j₂ t = r := by
            have ht : t = (σ_B j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hsub : ({j₁, j₂} : Finset (Fin w)) ⊆ Finset.univ.filter (fun j => σ_B j t = r) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hj_ne, hσ_B t r] at hcard
          have hle := hM_B_le_one t r hr1
          omega
    · -- Same column: x.val.2 = y.val.2, x.val.1 ≠ y.val.1
      have hrow_ne : x.val.1 ≠ y.val.1 := fun h => hne (Subtype.ext (Prod.ext h hcol_eq))
      by_cases hx2 : x.val.2 < c₂
      · have hy2 : y.val.2 < c₂ := by omega
        simp only [colorFn, hx2, hy2, ↓reduceDIte] at heq
        have hj_eq : (⟨x.val.2, hx2⟩ : Fin c₂) = ⟨y.val.2, hy2⟩ := Fin.ext hcol_eq
        rw [hj_eq] at heq
        have hfin : (σ_AD ⟨y.val.2, hy2⟩).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ =
            (σ_AD ⟨y.val.2, hy2⟩).symm ⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ := Fin.ext heq
        have hinj := (σ_AD ⟨y.val.2, hy2⟩).symm.injective hfin
        exact hrow_ne (congrArg Fin.val hinj)
      · have hy2 : ¬ y.val.2 < c₂ := by omega
        simp only [colorFn, hx2, hy2, ↓reduceDIte] at heq
        have hj_eq : (⟨x.val.2 - c₂, by have := hcell_col x; omega⟩ : Fin w) =
            ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq] at heq
        have hfin : (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm
              ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ =
            (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm
              ⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ := Fin.ext heq
        have hinj := (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm.injective hfin
        exact hrow_ne (congrArg Fin.val hinj))
  -- Exact color class cardinality: (C.colorClass t).ncard = r₁ + d t for t < m
  let valFn : μ.Cell → ℕ × ℕ := fun x => x.val
  have hval_inj : Function.Injective valFn := Subtype.val_injective
  have hclass_card : ∀ t : Fin m, (C.colorClass t.val).ncard = r₁ + d t.val := by
    intro t
    let S_AD : Set μ.Cell := {x | C x = t.val ∧ x.val.2 < c₂}
    let S_B : Set μ.Cell := {x | C x = t.val ∧ ¬ x.val.2 < c₂}
    have hunion : C.colorClass t.val = S_AD ∪ S_B := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, S_AD, S_B]
      change C x = t.val ↔ (C x = t.val ∧ x.val.2 < c₂) ∨ (C x = t.val ∧ ¬ x.val.2 < c₂)
      by_cases h2 : x.val.2 < c₂
      · exact ⟨fun h => Or.inl ⟨h, h2⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun h => Or.inr ⟨h, h2⟩, fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint S_AD S_B := by
      refine Set.disjoint_left.mpr fun x h1 h2 => h2.2 h1.2
    have hcard_AD : S_AD.ncard = a t + d t.val := by
      let T_AD : Finset (Fin c₂) := Finset.univ.filter (fun j : Fin c₂ => (σ_AD j t).val < R)
      have hcard_T : T_AD.card = a t + d t.val := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin c₂ => σ_AD j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < R))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R),
            (T_AD.filter (fun j => σ_AD j t = r)).card = M_AD t r := by
          intro r hr
          have hrR : r.val < R := (Finset.mem_filter.mp hr).2
          have hfeq : T_AD.filter (fun j => σ_AD j t = r) =
              Finset.univ.filter (fun j => σ_AD j t = r) := by
            ext j
            simp only [T_AD, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h]; exact hrR, h⟩
          rw [hfeq, hσ_AD t r]
        rw [Finset.sum_congr rfl hcongr, hM_AD_real_sum t]
      rw [← hcard_T, ← Set.ncard_coe_finset T_AD]
      let φ : Fin c₂ → ℕ × ℕ := fun j => ((σ_AD j t).val, j.val)
      have himg : valFn '' S_AD = φ '' (T_AD : Set (Fin c₂)) := by
        ext q
        constructor
        · rintro ⟨x, ⟨hxC, hx2⟩, rfl⟩
          change colorFn x = t.val at hxC
          have htx : t = (σ_AD ⟨x.val.2, hx2⟩).symm
              ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            Fin.ext (by simpa [colorFn, hx2] using hxC.symm)
          have hsig : σ_AD ⟨x.val.2, hx2⟩ t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ := by
            rw [htx, Equiv.apply_symm_apply]
          refine ⟨⟨x.val.2, hx2⟩, ?_, Prod.ext (congrArg Fin.val hsig) rfl⟩
          simp only [Finset.mem_coe, T_AD, Finset.mem_filter, Finset.mem_univ, true_and, hsig]
          exact hcell_row x
        · rintro ⟨j, hj, rfl⟩
          have hjR : (σ_AD j t).val < R := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]
            dsimp only [φ]
            by_cases h1 : (σ_AD j t).val < r₁
            · exact Or.inl ⟨h1, by omega⟩
            · exact Or.inr ⟨by omega, hjR, j.isLt⟩
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, j.isLt⟩, rfl⟩
          have hfin : (⟨(σ_AD j t).val, lt_of_lt_of_le hjR hRC⟩ : Fin m) = σ_AD j t := Fin.ext rfl
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, j.isLt, ↓reduceDIte]
          rw [show (⟨j.val, j.isLt⟩ : Fin c₂) = j from Fin.ext rfl, hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun j₁ j₂ h => Fin.ext (congrArg Prod.snd h)
      rw [← Set.ncard_image_of_injective S_AD hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj]
    have hcard_B : S_B.ncard = b t := by
      let T_B : Finset (Fin w) := Finset.univ.filter (fun j : Fin w => (σ_B j t).val < r₁)
      have hcard_T : T_B.card = b t := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin w => σ_B j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < r₁))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁),
            (T_B.filter (fun j => σ_B j t = r)).card = M_B t r := by
          intro r hr
          have hrr1 : r.val < r₁ := (Finset.mem_filter.mp hr).2
          have hfeq : T_B.filter (fun j => σ_B j t = r) =
              Finset.univ.filter (fun j => σ_B j t = r) := by
            ext j
            simp only [T_B, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h]; exact hrr1, h⟩
          rw [hfeq, hσ_B t r]
        rw [Finset.sum_congr rfl hcongr, hM_B_top_sum t]
      rw [← hcard_T, ← Set.ncard_coe_finset T_B]
      let φ : Fin w → ℕ × ℕ := fun j => ((σ_B j t).val, c₂ + j.val)
      have himg : valFn '' S_B = φ '' (T_B : Set (Fin w)) := by
        ext q
        constructor
        · rintro ⟨x, ⟨hxC, hx2⟩, rfl⟩
          change colorFn x = t.val at hxC
          let j : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          have htx : t = (σ_B j).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            Fin.ext (by simpa [colorFn, hx2, j] using hxC.symm)
          have hsig : σ_B j t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ := by
            rw [htx, Equiv.apply_symm_apply]
          refine ⟨j, ?_, ?_⟩
          · simp only [Finset.mem_coe, T_B, Finset.mem_filter, Finset.mem_univ, true_and, hsig]
            exact hcell_top_of_right x hx2
          · exact Prod.ext (congrArg Fin.val hsig) (by dsimp only [φ, j, valFn]; omega)
        · rintro ⟨j, hj, rfl⟩
          have hjr1 : (σ_B j t).val < r₁ := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]
            dsimp only [φ]
            exact Or.inl ⟨hjr1, by omega⟩
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, by dsimp only [φ]; omega⟩, rfl⟩
          have hfin : (⟨(σ_B j t).val, lt_of_lt_of_le (lt_of_lt_of_le hjr1 (by omega)) hRC⟩ : Fin m) =
              σ_B j t := Fin.ext rfl
          have hnot : ¬ (c₂ + j.val < c₂) := by omega
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, hnot, ↓reduceDIte]
          rw [show (⟨c₂ + j.val - c₂, by omega⟩ : Fin w) = j from Fin.ext (by dsimp only; omega),
            hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun j₁ j₂ h => by
        have h2 := congrArg Prod.snd h
        dsimp only [φ] at h2
        exact Fin.ext (by omega)
      rw [← Set.ncard_image_of_injective S_B hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard_AD, hcard_B]
    have := ha_add_b t
    omega
  -- Cut cardinality helper calculations for the 5 corners
  have hcut_r1_c2 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = 0 := by
    have hempty : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell) = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have := (hμ x.val).mp x.property
      omega
    rw [hempty, Set.ncard_empty]
  have hcut_R_0 : ({x : μ.Cell | R ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = 0 := by
    have hempty : ({x : μ.Cell | R ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _⟩
      have := hcell_row x
      omega
    rw [hempty, Set.ncard_empty]
  have hcut_0_c2 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = r₁ * w := by
    let φ : Fin r₁ × Fin w → ℕ × ℕ := fun q => (q.1.val, c₂ + q.2.val)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [φ] at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    have himg : valFn '' ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell) =
        φ '' (Set.univ : Set (Fin r₁ × Fin w)) := by
      ext q
      constructor
      · rintro ⟨x, ⟨_, hx2⟩, rfl⟩
        have hx1 : x.val.1 < r₁ := hcell_top_of_right x (by omega)
        have hxc : x.val.2 < c₂ + w := hcell_col x
        exact ⟨(⟨x.val.1, hx1⟩, ⟨x.val.2 - c₂, by omega⟩), Set.mem_univ _,
          Prod.ext rfl (by dsimp only [φ, valFn]; omega)⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        have hqmem : φ (i, j) ∈ μ := by
          rw [hμ]
          dsimp only [φ]
          exact Or.inl ⟨i.isLt, by omega⟩
        exact ⟨⟨φ (i, j), hqmem⟩, ⟨Nat.zero_le _, by dsimp only [φ]; omega⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ hval_inj, himg,
      Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcut_r1_0 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = r₂ * c₂ := by
    let φ : Fin r₂ × Fin c₂ → ℕ × ℕ := fun q => (r₁ + q.1.val, q.2.val)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [φ] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
    have himg : valFn '' ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) =
        φ '' (Set.univ : Set (Fin r₂ × Fin c₂)) := by
      ext q
      constructor
      · rintro ⟨x, ⟨hx1, _⟩, rfl⟩
        have hxm := (hμ x.val).mp x.property
        have hxR : x.val.1 < r₁ + r₂ := by omega
        have hx2 : x.val.2 < c₂ := by omega
        exact ⟨(⟨x.val.1 - r₁, by omega⟩, ⟨x.val.2, hx2⟩), Set.mem_univ _,
          Prod.ext (by dsimp only [φ, valFn]; omega) rfl⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        have hqmem : φ (i, j) ∈ μ := by
          rw [hμ]
          dsimp only [φ]
          exact Or.inr ⟨by omega, by omega, j.isLt⟩
        exact ⟨⟨φ (i, j), hqmem⟩, ⟨by dsimp only [φ]; omega, Nat.zero_le _⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ hval_inj, himg,
      Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcut_0_0 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard =
      r₁ * m + r₂ * c₂ := by
    let T1 : Set μ.Cell := {x | x.val.1 < r₁}
    let T2 : Set μ.Cell := {x | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2}
    have hunion : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = T1 ∪ T2 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, T1, T2]
      omega
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq, T1, T2] at h1 h2; omega
    have hT1 : T1.ncard = r₁ * m := by
      let φ : Fin r₁ × Fin m → ℕ × ℕ := fun q => (q.1.val, q.2.val)
      have hφ_inj : Function.Injective φ := fun q₁ q₂ h =>
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      have himg : valFn '' T1 = φ '' (Set.univ : Set (Fin r₁ × Fin m)) := by
        ext q
        constructor
        · rintro ⟨x, hx1, rfl⟩
          exact ⟨(⟨x.val.1, hx1⟩, ⟨x.val.2, hcell_col x⟩), Set.mem_univ _, rfl⟩
        · rintro ⟨⟨i, j⟩, _, rfl⟩
          have hqmem : φ (i, j) ∈ μ := (hμ _).mpr (Or.inl ⟨i.isLt, j.isLt⟩)
          exact ⟨⟨φ (i, j), hqmem⟩, i.isLt, rfl⟩
      rw [← Set.ncard_image_of_injective _ hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin,
        Nat.card_fin]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT1, hcut_r1_0]
  -- Apply cdsColorable_of_coloring_bound
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hpref : ∀ n, n ≤ m → ∑ t ∈ Finset.range n, (C.colorClass t).ncard = F n := by
    intro n hn
    have hcongr : ∑ t ∈ Finset.range n, (C.colorClass t).ncard =
        ∑ t ∈ Finset.range n, (r₁ + d t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t < m := lt_of_lt_of_le (Finset.mem_range.mp ht) hn
      exact hclass_card ⟨t, htm⟩
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      hsum_d n hn, hD_add n hn]
  by_cases hkm : k ≤ m
  · rw [Nat.Iio_eq_range, hpref k hkm]
    have hb1 : (⋃ i, f i).ncard ≤ k * (r₁ + c₂) := by
      have := ncard_iUnion_le_cut μ r₁ c₂ k f hf
      rw [hcut_r1_c2, add_zero] at this
      exact this
    have hb2 : (⋃ i, f i).ncard ≤ k * R := by
      have := ncard_iUnion_le_cut μ R 0 k f hf
      rw [hcut_R_0, add_zero, add_zero] at this
      exact this
    have hb3 : (⋃ i, f i).ncard ≤ k * c₂ + r₁ * w := by
      have := ncard_iUnion_le_cut μ 0 c₂ k f hf
      rw [zero_add, hcut_0_c2] at this
      exact this
    have hb4 : (⋃ i, f i).ncard ≤ k * r₁ + r₂ * c₂ := by
      have := ncard_iUnion_le_cut μ r₁ 0 k f hf
      rw [add_zero, hcut_r1_0] at this
      exact this
    have hb_p : (⋃ i, f i).ncard ≤ k * (r₁ + p) := by
      by_cases hcr : c₂ ≤ r₂
      · have hp : p = c₂ := min_eq_left hcr
        rw [hp]; exact hb1
      · have hp : p = r₂ := min_eq_right (by omega)
        rw [hp]; exact hb2
    exact le_min hb_p (le_min hb3 hb4)
  · have hmk : m ≤ k := by omega
    have hball : (⋃ i, f i).ncard ≤ r₁ * m + r₂ * c₂ := by
      have := ncard_iUnion_le_cut μ 0 0 k f hf
      rw [add_zero, mul_zero, zero_add, hcut_0_0] at this
      exact this
    have hFm : F m = r₁ * m + r₂ * c₂ := by
      have := hD_add m le_rfl
      rw [hD_m] at this
      have hcomm : m * r₁ = r₁ * m := mul_comm m r₁
      omega
    calc
      (⋃ i, f i).ncard ≤ F m := by omega
      _ = ∑ t ∈ Finset.range m, (C.colorClass t).ncard := (hpref m le_rfl).symm
      _ ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun _ _ _ => Nat.zero_le _
      _ = ∑ t < k, (C.colorClass t).ncard := by rw [Nat.Iio_eq_range]

theorem cdsColorable_of_lshape (μ : YoungDiagram)
    (r₁ r₂ c₁ c₂ : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc₂ : 1 ≤ c₂) (hc21 : c₂ < c₁)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₁) ∨ (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂)) :
    μ.toSimpleGraph.CDSColorable := by
  by_cases hRC : r₁ + r₂ ≤ c₁
  · have hc1_eq : c₂ + (c₁ - c₂) = c₁ := by omega
    refine cdsColorable_of_lshape_le μ r₁ r₂ c₂ (c₁ - c₂) hr₁ hr₂ hc₂ (by omega) (by omega) ?_
    intro p
    rw [hc1_eq]
    exact hμ p
  · apply cdsColorable_of_transpose μ
    refine cdsColorable_of_lshape_le μ.transpose c₂ (c₁ - c₂) r₁ r₂ hc₂ (by omega) hr₁ hr₂
      (by omega) ?_
    intro p
    rw [YoungDiagram.mem_transpose, hμ p.swap]
    dsimp only [Prod.swap]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp1 : p.1 < c₂
        · exact Or.inl ⟨hp1, by omega⟩
        · exact Or.inr ⟨by omega, by omega, h1⟩
      · exact Or.inl ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp2 : p.2 < r₁
        · exact Or.inl ⟨hp2, by omega⟩
        · exact Or.inr ⟨by omega, h2, h1⟩
      · exact Or.inl ⟨h3, by omega⟩


end OMA.Proof_LatinTableau_R2_H1.LShape

/- ### Part 3: 3-step Young diagrams (exactly 3 distinct positive row lengths) -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01f54bc9e20f36a05787734b9d0feaf9acd08ef1/proofs/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2.H1.lean (via LTS Wiki)

namespace OMA.Proof_LatinTableau_R2_H1.ThreeStep

open SimpleGraph BigOperators
open OMA.Proof_LatinTableau_R2_H1.LShape (cdsColorable_of_coloring_bound cdsColorable_of_transpose
  ncard_iUnion_le_cut exists_regular_matrix_decomp)

/- ### 1. General combinatorial and arithmetic helpers -/

private theorem adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

private theorem le_mul_min {a k b c : ℕ} (h1 : a ≤ k * b) (h2 : a ≤ k * c) :
    a ≤ k * min b c := by
  rcases min_choice b c with h | h <;> rw [h] <;> assumption

private theorem le_min_add {a b c d : ℕ} (h1 : a ≤ b + d) (h2 : a ≤ c + d) :
    a ≤ min b c + d := by
  omega

private theorem le_mul_min_add {a k b c d : ℕ} (h1 : a ≤ k * b + d) (h2 : a ≤ k * c + d) :
    a ≤ k * min b c + d := by
  rcases min_choice b c with h | h <;> rw [h] <;> assumption

private theorem mod_add_inj_nat {P j₁ j₂ k : ℕ} (h1 : j₁ < k) (h2 : j₂ < k)
    (h : (P + j₁) % k = (P + j₂) % k) : j₁ = j₂ := by
  have hk : 0 < k := by omega
  have hP : P % k < k := Nat.mod_lt P hk
  have heq : (P % k + j₁) % k = (P % k + j₂) % k := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
  have hsimp (a : ℕ) (ha : a < k) :
      (P % k + a) % k = if P % k + a < k then P % k + a else P % k + a - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsimp j₁ h1, hsimp j₂ h2] at heq
  split_ifs at heq <;> omega

private theorem card_filter_range_add (a b : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range (a + b)).filter Q).card =
      ((Finset.range a).filter Q).card +
        ((Finset.range b).filter (fun j => Q (a + j))).card := by
  have hunion :
      (Finset.range (a + b)).filter Q =
        (Finset.range a).filter Q ∪
          ((Finset.range b).filter (fun j => Q (a + j))).image (a + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hQx⟩
      by_cases hlt : x < a
      · exact Or.inl ⟨hlt, hQx⟩
      · exact Or.inr ⟨x - a, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩, by omega⟩
    · rintro (⟨hlt, hQx⟩ | ⟨j, ⟨hj, hQj⟩, rfl⟩)
      · exact ⟨by omega, hQx⟩
      · exact ⟨by omega, hQj⟩
  have hdisj :
      Disjoint ((Finset.range a).filter Q)
        (((Finset.range b).filter (fun j => Q (a + j))).image (a + ·)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

private theorem card_filter_mod_mul {k s r : ℕ} (hr : r < k) :
    ((Finset.range (k * s)).filter (fun x => x % k = r)).card = s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hmul : k * (s + 1) = k * s + k := by ring
    rw [hmul, card_filter_range_add, ih]
    have hblock : ((Finset.range k).filter (fun j => (k * s + j) % k = r)).card = 1 := by
      have heq : (Finset.range k).filter (fun j => (k * s + j) % k = r) = {r} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hmod⟩
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
          exact hmod
        · rintro rfl
          exact ⟨hr, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      rw [heq, Finset.card_singleton]
    rw [hblock]

private theorem exists_cyclic_weight (k n s : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (hsum : ∑ t ∈ Finset.range n, f t = k * s) :
    ∃ W : ℕ → ℕ → ℕ,
      (∀ t r, f t ≤ k → W t r ≤ 1) ∧
      (∀ t, ∑ r ∈ Finset.range k, W t r = f t) ∧
      (∀ r, r < k → ∑ t ∈ Finset.range n, W t r = s) := by
  let psum : ℕ → ℕ := fun i => ∑ u ∈ Finset.range i, f u
  let W : ℕ → ℕ → ℕ := fun t r =>
    ((Finset.range (f t)).filter (fun j => (psum t + j) % k = r)).card
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t r hf
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    exact mod_add_inj_nat (by omega) (by omega) (hj₁.2.trans hj₂.2.symm)
  · intro t
    rw [← Finset.card_range (f t)]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun j => (psum t + j) % k)
      (t := Finset.range k)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))]
  · intro r hr
    have hrange : ∀ m : ℕ, ∑ t ∈ Finset.range m, W t r =
        ((Finset.range (psum m)).filter (fun x => x % k = r)).card := by
      intro m
      induction m with
      | zero => simp [psum]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hps : psum (m + 1) = psum m + f m := Finset.sum_range_succ f m
        rw [hps, card_filter_range_add]
    rw [hrange n]
    change ((Finset.range (∑ t ∈ Finset.range n, f t)).filter (fun x => x % k = r)).card = s
    rw [hsum]
    exact card_filter_mod_mul hr

private theorem exists_top_up_between {m : ℕ} (L U : Fin m → ℕ) (target : ℕ)
    (hLU : ∀ t, L t ≤ U t) (hlo : ∑ t : Fin m, L t ≤ target) (hhi : target ≤ ∑ t : Fin m, U t) :
    ∃ b : Fin m → ℕ, (∀ t, L t ≤ b t ∧ b t ≤ U t) ∧ ∑ t : Fin m, b t = target := by
  classical
  have haux : ∀ Δ : ℕ, ∑ t : Fin m, L t + Δ ≤ ∑ t : Fin m, U t →
      ∃ b : Fin m → ℕ, (∀ t, L t ≤ b t ∧ b t ≤ U t) ∧ ∑ t : Fin m, b t = ∑ t : Fin m, L t + Δ := by
    intro Δ
    induction Δ with
    | zero =>
      intro _
      exact ⟨L, fun t => ⟨le_rfl, hLU t⟩, by simp⟩
    | succ Δ ih =>
      intro hΔ
      obtain ⟨b₀, hb₀, hsum₀⟩ := ih (by omega)
      have hlt : ∑ t : Fin m, b₀ t < ∑ t : Fin m, U t := by omega
      obtain ⟨t₀, _, ht₀⟩ := Finset.exists_lt_of_sum_lt hlt
      let b : Fin m → ℕ := fun t => if t = t₀ then b₀ t + 1 else b₀ t
      refine ⟨b, fun t => ?_, ?_⟩
      · simp only [b]
        split_ifs with h
        · subst h; exact ⟨by have := (hb₀ t).1; omega, by omega⟩
        · exact hb₀ t
      · have hstep : ∑ t : Fin m, b t = ∑ t : Fin m, b₀ t + 1 := by
          have hsplit : ∑ t : Fin m, b t = ∑ t : Fin m, (b₀ t + if t = t₀ then 1 else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [b]
            split_ifs <;> omega
          rw [hsplit, Finset.sum_add_distrib]
          simp
        omega
  obtain ⟨b, hb, hsum⟩ := haux (target - ∑ t : Fin m, L t) (by omega)
  exact ⟨b, hb, by omega⟩

private theorem exists_three_phase_top_up {m : ℕ} (L M₁ M₂ U : Fin m → ℕ) (target : ℕ)
    (hLM1 : ∀ t, L t ≤ M₁ t) (hM12 : ∀ t, M₁ t ≤ M₂ t) (hM2U : ∀ t, M₂ t ≤ U t)
    (hlo : ∑ t : Fin m, L t ≤ target) (hhi : target ≤ ∑ t : Fin m, U t) :
    ∃ v : Fin m → ℕ,
      (∀ t, L t ≤ v t ∧ v t ≤ U t) ∧
      (∑ t : Fin m, v t = target) ∧
      ((∀ t, v t ≤ M₁ t) ∨
       (∀ t, M₁ t ≤ v t ∧ v t ≤ M₂ t) ∨
       (∀ t, M₂ t ≤ v t)) := by
  by_cases h1 : target ≤ ∑ t : Fin m, M₁ t
  · obtain ⟨v, hv, hsum⟩ := exists_top_up_between L M₁ target hLM1 hlo h1
    exact ⟨v, fun t => ⟨(hv t).1, le_trans (hv t).2 (le_trans (hM12 t) (hM2U t))⟩,
      hsum, Or.inl fun t => (hv t).2⟩
  · by_cases h2 : target ≤ ∑ t : Fin m, M₂ t
    · obtain ⟨v, hv, hsum⟩ := exists_top_up_between M₁ M₂ target hM12 (by omega) h2
      exact ⟨v, fun t => ⟨le_trans (hLM1 t) (hv t).1, le_trans (hv t).2 (hM2U t)⟩,
        hsum, Or.inr (Or.inl hv)⟩
    · obtain ⟨v, hv, hsum⟩ := exists_top_up_between M₂ U target hM2U (by omega) hhi
      exact ⟨v, fun t => ⟨le_trans (hLM1 t) (le_trans (hM12 t) (hv t).1), (hv t).2⟩,
        hsum, Or.inr (Or.inr fun t => (hv t).1)⟩

private theorem filter_range_eq_range_card {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ u t, u < t → t < m → P t → P u) :
    (Finset.range m).filter P = Finset.range ((Finset.range m).filter P).card := by
  set S := (Finset.range m).filter P
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hxm : x < m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hPx : P x := (Finset.mem_filter.mp hx).2
    have hsub2 : Finset.range (x + 1) ⊆ S := by
      intro u hu
      have hux : u ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_cases heq : u = x
      · rwa [heq]
      · exact hdown u x (by omega) hxm hPx
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

private theorem sum_sub_le_of_cap {m K A B : ℕ} (f : Fin m → ℕ)
    (hf_le : ∀ t, f t ≤ A + B) (hsum : ∑ t : Fin m, f t = K * (A + B)) :
    ∑ t : Fin m, (f t - A) ≤ K * B := by
  classical
  set Q := Finset.univ.filter (fun t : Fin m => A < f t)
  have hfilt : ∑ t : Fin m, (f t - A) = ∑ t ∈ Q, (f t - A) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    omega
  rw [hfilt]
  by_cases hQK : Q.card ≤ K
  · calc
      ∑ t ∈ Q, (f t - A) ≤ ∑ _t ∈ Q, B := Finset.sum_le_sum fun t _ => by
        have := hf_le t; omega
      _ = Q.card * B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * B := Nat.mul_le_mul_right B hQK
  · have hKQ : K ≤ Q.card := by omega
    have hadd : ∑ t ∈ Q, (f t - A) + Q.card * A = ∑ t ∈ Q, f t := by
      have hterm : ∑ t ∈ Q, ((f t - A) + A) = ∑ t ∈ Q, f t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hgt : A < f t := (Finset.mem_filter.mp ht).2
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      exact hterm
    have hQle : ∑ t ∈ Q, f t ≤ ∑ t : Fin m, f t :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hKA : K * A ≤ Q.card * A := Nat.mul_le_mul_right A hKQ
    have hmul : K * (A + B) = K * A + K * B := Nat.mul_add K A B
    omega

/- ### 2. Three-way 0-1 band partitioning via cyclic weights and König/Birkhoff -/

private theorem exists_three_way_band {m h s₁ s₂ s₃ : ℕ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hs : s₁ + s₂ + s₃ = m)
    (f₁ f₂ f₃ : Fin m → ℕ)
    (hrow : ∀ t : Fin m, f₁ t + f₂ t + f₃ t = h)
    (hsum₁ : ∑ t : Fin m, f₁ t = s₁ * h)
    (hsum₂ : ∑ t : Fin m, f₂ t = s₂ * h)
    (hsum₃ : ∑ t : Fin m, f₃ t = s₃ * h) :
    ∃ (B₁ B₂ B₃ : Fin m → Fin h → ℕ),
      (∀ t r, B₁ t r + B₂ t r + B₃ t r = 1) ∧
      (∀ t, ∑ r : Fin h, B₁ t r = f₁ t) ∧
      (∀ t, ∑ r : Fin h, B₂ t r = f₂ t) ∧
      (∀ t, ∑ r : Fin h, B₃ t r = f₃ t) ∧
      (∀ r, ∑ t : Fin m, B₁ t r = s₁) ∧
      (∀ r, ∑ t : Fin m, B₂ t r = s₂) ∧
      (∀ r, ∑ t : Fin m, B₃ t r = s₃) := by
  classical
  let g₁ : ℕ → ℕ := fun t => if ht : t < m then f₁ ⟨t, ht⟩ else 0
  let g₂ : ℕ → ℕ := fun t => if ht : t < m then f₂ ⟨t, ht⟩ else 0
  let g₃ : ℕ → ℕ := fun t => if ht : t < m then f₃ ⟨t, ht⟩ else 0
  have hg₁ : ∑ t ∈ Finset.range m, g₁ t = s₁ * h := by
    rw [← Fin.sum_univ_eq_sum_range]; simpa [g₁] using hsum₁
  have hg₂ : ∑ t ∈ Finset.range m, g₂ t = s₂ * h := by
    rw [← Fin.sum_univ_eq_sum_range]; simpa [g₂] using hsum₂
  have hg₃ : ∑ t ∈ Finset.range m, g₃ t = s₃ * h := by
    rw [← Fin.sum_univ_eq_sum_range]; simpa [g₃] using hsum₃
  obtain ⟨W₁, _, hW₁_row, hW₁_col⟩ := exists_cyclic_weight s₁ m h hs₁ g₁ hg₁
  obtain ⟨W₂, _, hW₂_row, hW₂_col⟩ := exists_cyclic_weight s₂ m h hs₂ g₂ hg₂
  obtain ⟨W₃, _, hW₃_row, hW₃_col⟩ := exists_cyclic_weight s₃ m h hs₃ g₃ hg₃
  let N : Fin m → Fin m → ℕ := fun t u =>
    if u.val < s₁ then W₁ t.val u.val
    else if u.val < s₁ + s₂ then W₂ t.val (u.val - s₁)
    else W₃ t.val (u.val - (s₁ + s₂))
  have hN_part1 : ∀ t : Fin m,
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < s₁), N t u = f₁ t := by
    intro t
    have hbi : ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < s₁), N t u =
        ∑ u ∈ Finset.range s₁, W₁ t.val u := by
      refine Finset.sum_nbij (fun u : Fin m => u.val) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro u hu
        have hlt : u < s₁ := Finset.mem_range.mp hu
        exact ⟨⟨u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro u hu
        have hlt : u.val < s₁ := (Finset.mem_filter.mp hu).2
        simp [N, hlt]
    rw [hbi, hW₁_row t.val]; simp [g₁, t.isLt]
  have hN_part2 : ∀ t : Fin m,
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂), N t u = f₂ t := by
    intro t
    have hbi : ∑ u ∈ Finset.univ.filter (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂), N t u =
        ∑ u ∈ Finset.range s₂, W₂ t.val u := by
      refine Finset.sum_nbij (fun u : Fin m => u.val - s₁) ?_ ?_ ?_ ?_
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy; exact Fin.ext (by omega)
      · intro u hu
        have hlt : u < s₂ := Finset.mem_range.mp hu
        refine ⟨⟨s₁ + u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        have hn : ¬ u.val < s₁ := by omega
        simp [N, hn, h.2]
    rw [hbi, hW₂_row t.val]; simp [g₂, t.isLt]
  have hN_part3 : ∀ t : Fin m,
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => s₁ + s₂ ≤ u.val), N t u = f₃ t := by
    intro t
    have hbi : ∑ u ∈ Finset.univ.filter (fun u : Fin m => s₁ + s₂ ≤ u.val), N t u =
        ∑ u ∈ Finset.range s₃, W₃ t.val u := by
      refine Finset.sum_nbij (fun u : Fin m => u.val - (s₁ + s₂)) ?_ ?_ ?_ ?_
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy; exact Fin.ext (by omega)
      · intro u hu
        have hlt : u < s₃ := Finset.mem_range.mp hu
        refine ⟨⟨s₁ + s₂ + u, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        have hn1 : ¬ u.val < s₁ := by omega
        have hn2 : ¬ u.val < s₁ + s₂ := by omega
        simp [N, hn1, hn2]
    rw [hbi, hW₃_row t.val]; simp [g₃, t.isLt]
  have hN_row : ∀ t : Fin m, ∑ u : Fin m, N t u = h := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m => u.val < s₁ + s₂)]
    have hnot : Finset.univ.filter (fun u : Fin m => ¬ u.val < s₁ + s₂) =
        Finset.univ.filter (fun u : Fin m => s₁ + s₂ ≤ u.val) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hlt_split : Finset.univ.filter (fun u : Fin m => u.val < s₁ + s₂) =
        Finset.univ.filter (fun u : Fin m => u.val < s₁) ∪
          Finset.univ.filter (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin m => u.val < s₁))
        (Finset.univ.filter (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂)) := by
      refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hnot, hlt_split, Finset.sum_union hdisj, hN_part1 t, hN_part2 t, hN_part3 t, hrow t]
  have hN_col : ∀ u : Fin m, ∑ t : Fin m, N t u = h := by
    intro u
    by_cases h1 : u.val < s₁
    · have heq : ∑ t : Fin m, N t u = ∑ t ∈ Finset.range m, W₁ t u.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W₁ t u.val) m]
        exact Finset.sum_congr rfl fun t _ => by simp [N, h1]
      rw [heq]; exact hW₁_col u.val h1
    · by_cases h2 : u.val < s₁ + s₂
      · have heq : ∑ t : Fin m, N t u = ∑ t ∈ Finset.range m, W₂ t (u.val - s₁) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W₂ t (u.val - s₁)) m]
          exact Finset.sum_congr rfl fun t _ => by simp [N, h1, h2]
        rw [heq]; exact hW₂_col (u.val - s₁) (by omega)
      · have heq : ∑ t : Fin m, N t u = ∑ t ∈ Finset.range m, W₃ t (u.val - (s₁ + s₂)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W₃ t (u.val - (s₁ + s₂))) m]
          exact Finset.sum_congr rfl fun t _ => by simp [N, h1, h2]
        rw [heq]; exact hW₃_col (u.val - (s₁ + s₂)) (by omega)
  obtain ⟨π, hπ⟩ := exists_regular_matrix_decomp N hN_row hN_col
  let B₁ : Fin m → Fin h → ℕ := fun t r => if (π r t).val < s₁ then 1 else 0
  let B₂ : Fin m → Fin h → ℕ := fun t r => if s₁ ≤ (π r t).val ∧ (π r t).val < s₁ + s₂ then 1 else 0
  let B₃ : Fin m → Fin h → ℕ := fun t r => if s₁ + s₂ ≤ (π r t).val then 1 else 0
  have hrow_fib : ∀ (P : Fin m → Prop) [DecidablePred P] (t : Fin m),
      (∑ r : Fin h, if P (π r t) then (1 : ℕ) else 0) =
        ∑ u ∈ Finset.univ.filter P, N t u := by
    intro P _ t
    rw [← Finset.card_filter]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun r : Fin h => π r t)
      (t := Finset.univ.filter P)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hPu : P u := (Finset.mem_filter.mp hu).2
    have hfeq : (Finset.univ.filter (fun r : Fin h => P (π r t))).filter (fun r => π r t = u) =
        Finset.univ.filter (fun r : Fin h => π r t = u) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨by rwa [h], h⟩⟩
    rw [hfeq, hπ t u]
  have hcol_card : ∀ (P : Fin m → Prop) [DecidablePred P] (r : Fin h),
      (∑ t : Fin m, if P (π r t) then (1 : ℕ) else 0) = (Finset.univ.filter P).card := by
    intro P _ r
    rw [← Finset.card_filter]
    refine Finset.card_nbij (fun t : Fin m => π r t) ?_ ?_ ?_
    · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro x _ y _ hxy; exact (π r).injective hxy
    · intro u hu
      exact ⟨(π r).symm u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hu).2⟩,
        Equiv.apply_symm_apply _ _⟩
  refine ⟨B₁, B₂, B₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t r; dsimp only [B₁, B₂, B₃]; split_ifs <;> omega
  · intro t; rw [hrow_fib (fun u : Fin m => u.val < s₁) t, hN_part1 t]
  · intro t; rw [hrow_fib (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂) t, hN_part2 t]
  · intro t; rw [hrow_fib (fun u : Fin m => s₁ + s₂ ≤ u.val) t, hN_part3 t]
  · intro r
    rw [hcol_card (fun u : Fin m => u.val < s₁) r]
    calc
      (Finset.univ.filter (fun u : Fin m => u.val < s₁)).card = (Finset.range s₁).card := by
        refine Finset.card_nbij (fun u : Fin m => u.val) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro x _ y _ hxy; exact Fin.ext hxy
        · intro u hu
          have hlt : u < s₁ := Finset.mem_range.mp hu
          exact ⟨⟨u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      _ = s₁ := Finset.card_range s₁
  · intro r
    rw [hcol_card (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂) r]
    calc
      (Finset.univ.filter (fun u : Fin m => s₁ ≤ u.val ∧ u.val < s₁ + s₂)).card =
          (Finset.range s₂).card := by
        refine Finset.card_nbij (fun u : Fin m => u.val - s₁) ?_ ?_ ?_
        · intro u hu; have h := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
          dsimp only at hxy; exact Fin.ext (by omega)
        · intro u hu
          have hlt : u < s₂ := Finset.mem_range.mp hu
          exact ⟨⟨s₁ + u, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      _ = s₂ := Finset.card_range s₂
  · intro r
    rw [hcol_card (fun u : Fin m => s₁ + s₂ ≤ u.val) r]
    calc
      (Finset.univ.filter (fun u : Fin m => s₁ + s₂ ≤ u.val)).card = (Finset.range s₃).card := by
        refine Finset.card_nbij (fun u : Fin m => u.val - (s₁ + s₂)) ?_ ?_ ?_
        · intro u hu; have h := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
          dsimp only at hxy; exact Fin.ext (by omega)
        · intro u hu
          have hlt : u < s₃ := Finset.mem_range.mp hu
          exact ⟨⟨s₁ + s₂ + u, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      _ = s₃ := Finset.card_range s₃

/- ### 3. Existence of a valid 6-block allocation for every normalized 3-step diagram -/

private theorem cut_env_props
    (r₁ r₂ r₃ c₃ w₂ w₁ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (hw₁ : 1 ≤ w₁)
    (hRC : r₁ + r₂ + r₃ ≤ c₃ + w₂ + w₁)
    (F : ℕ → ℕ)
    (hF : ∀ k, F k =
      min (k * min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
        (min (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃)
          (min (k * (r₁ + r₂) + r₃ * c₃)
            (min (k * (c₃ + w₂) + r₁ * w₁)
              (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                (k * (r₁ + c₃) + r₂ * w₂)))))) :
    let m := c₃ + w₂ + w₁
    ∃ (D d : ℕ → ℕ),
      (∀ k, k ≤ m → k * r₁ + D k = F k) ∧
      (∀ t, t < m → D t ≤ D (t + 1)) ∧
      (∀ t, d t = D (t + 1) - D t) ∧
      (∀ u t, u ≤ t → t < m → d t ≤ d u) ∧
      (∀ t, t < m → r₁ + d t ≤ min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂)))) ∧
      (∀ n, n ≤ m → ∑ t ∈ Finset.range n, d t = D n) ∧
      (∀ n, n ≤ m → ∑ t ∈ Finset.range n, (r₁ + d t) = F n) ∧
      (D m = r₂ * (c₃ + w₂) + r₃ * c₃) ∧
      (∑ t : Fin m, (d t.val - r₂) ≤ r₃ * c₃) ∧
      (∑ t : Fin m, (r₁ + d t.val - (c₃ + w₂)) ≤ r₁ * w₁) ∧
      (∑ t : Fin m, (r₁ + d t.val - c₃) ≤ r₁ * (w₁ + w₂) + r₂ * w₂) ∧
      (∑ t : Fin m, (d t.val - c₃) ≤ r₂ * w₂) := by
  classical
  let R : ℕ := r₁ + r₂ + r₃
  let c₂ : ℕ := c₃ + w₂
  let m : ℕ := c₃ + w₂ + w₁
  let pmax : ℕ := min R (min (r₁ + r₂ + c₃) (r₁ + c₂))
  let D : ℕ → ℕ := fun k => F k - k * r₁
  let d : ℕ → ℕ := fun t => D (t + 1) - D t
  -- Shorthand cut bounds
  have hF_L0 : ∀ k, F k ≤ k * pmax := fun k => by rw [hF k]; exact min_le_left _ _
  have hF_L1 : ∀ k, F k ≤ k * r₁ + r₂ * c₂ + r₃ * c₃ := fun k => by
    rw [hF k]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hF_L2 : ∀ k, F k ≤ k * (r₁ + r₂) + r₃ * c₃ := fun k => by
    rw [hF k]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hF_L3 : ∀ k, F k ≤ k * c₂ + r₁ * w₁ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hF_L4 : ∀ k, F k ≤ k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hF_L5 : ∀ k, F k ≤ k * (r₁ + c₃) + r₂ * w₂ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hpmax_ge : r₁ ≤ pmax :=
    le_min (by omega) (le_min (by omega) (by omega))
  -- Key dominance inequalities when c₂ ≤ r₁ or c₃ ≤ r₁
  have hL3_ge_L1 : ∀ k, k ≤ m → c₂ ≤ r₁ → k * r₁ + r₂ * c₂ + r₃ * c₃ ≤ k * c₂ + r₁ * w₁ := by
    intro k hk hge
    dsimp only [m, c₂] at hk hge ⊢
    zify at hk hge hRC ⊢
    have hpos : (0 : ℤ) ≤
        ((c₃ : ℤ) + w₂ + w₁ - k) * ((r₁ : ℤ) - (c₃ + w₂)) +
        ((c₃ : ℤ) + w₂) * ((c₃ : ℤ) + w₂ + w₁ - r₁ - r₂ - r₃) +
        (r₃ : ℤ) * (w₂ : ℤ) :=
      add_nonneg (add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega)))
        (mul_nonneg (by omega) (by omega))
    have hid : ((k : ℤ) * (c₃ + w₂) + r₁ * w₁) - (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃) =
        ((c₃ : ℤ) + w₂ + w₁ - k) * ((r₁ : ℤ) - (c₃ + w₂)) +
        ((c₃ : ℤ) + w₂) * ((c₃ : ℤ) + w₂ + w₁ - r₁ - r₂ - r₃) +
        (r₃ : ℤ) * (w₂ : ℤ) := by ring
    linarith
  have hL4_ge_L1 : ∀ k, k ≤ m → c₃ ≤ r₁ →
      k * r₁ + r₂ * c₂ + r₃ * c₃ ≤ k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ := by
    intro k hk hge
    dsimp only [m, c₂] at hk hge ⊢
    zify at hk hge hRC ⊢
    have hpos : (0 : ℤ) ≤
        ((c₃ : ℤ) + w₂ + w₁ - k) * ((r₁ : ℤ) - c₃) +
        (c₃ : ℤ) * ((c₃ : ℤ) + w₂ + w₁ - r₁ - r₂ - r₃) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    have hid : ((k : ℤ) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂) - (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃) =
        ((c₃ : ℤ) + w₂ + w₁ - k) * ((r₁ : ℤ) - c₃) +
        (c₃ : ℤ) * ((c₃ : ℤ) + w₂ + w₁ - r₁ - r₂ - r₃) := by ring
    linarith
  -- Basic properties of F, D, d
  have hF_ge : ∀ k, k ≤ m → k * r₁ ≤ F k := by
    intro k hk
    rw [hF k]
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
    · exact Nat.mul_le_mul_left k hpmax_ge
    · omega
    · exact le_trans (Nat.mul_le_mul_left k (Nat.le_add_right r₁ r₂)) (Nat.le_add_right _ _)
    · by_cases hge : c₂ ≤ r₁
      · have h3 := hL3_ge_L1 k hk hge; dsimp only [c₂] at h3; omega
      · have hlt : r₁ ≤ c₃ + w₂ := by dsimp only [c₂] at hge; omega
        have := Nat.mul_le_mul_left k hlt; omega
    · by_cases hge : c₃ ≤ r₁
      · have h4 := hL4_ge_L1 k hk hge; dsimp only [c₂] at h4; omega
      · have := Nat.mul_le_mul_left k (by omega : r₁ ≤ c₃); omega
    · exact le_trans (Nat.mul_le_mul_left k (Nat.le_add_right r₁ c₃)) (Nat.le_add_right _ _)
  have hD_add : ∀ k, k ≤ m → k * r₁ + D k = F k := fun k hk => by
    have := hF_ge k hk; dsimp only [D]; omega
  have hD_zero : D 0 = 0 := by
    have hF0 : F 0 = 0 := by rw [hF 0]; simp
    simp [D, hF0]
  have hF_m : F m = m * r₁ + r₂ * c₂ + r₃ * c₃ := by
    apply le_antisymm (hF_L1 m)
    rw [hF m]
    have hc3_le_c2 : c₃ ≤ c₂ := by dsimp only [c₂]; omega
    have hc2_le_m : c₂ ≤ m := by dsimp only [c₂, m]; omega
    have hc3_le_m : c₃ ≤ m := le_trans hc3_le_c2 hc2_le_m
    have h1 : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * pmax := by
      have h1a : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * R := by
        have ha : r₂ * c₂ ≤ r₂ * m := Nat.mul_le_mul_left r₂ hc2_le_m
        have hb : r₃ * c₃ ≤ r₃ * m := Nat.mul_le_mul_left r₃ hc3_le_m
        have hmul : m * R = m * r₁ + r₂ * m + r₃ * m := by dsimp only [R]; ring
        omega
      have h1b : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * (r₁ + r₂ + c₃) := by
        have ha : r₂ * c₂ ≤ r₂ * m := Nat.mul_le_mul_left r₂ hc2_le_m
        have hb : r₃ * c₃ ≤ m * c₃ := Nat.mul_le_mul_right c₃ (by dsimp only [m]; omega)
        have hmul : m * (r₁ + r₂ + c₃) = m * r₁ + r₂ * m + m * c₃ := by ring
        omega
      have h1c : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * (r₁ + c₂) := by
        have ha : r₃ * c₃ ≤ r₃ * c₂ := Nat.mul_le_mul_left r₃ hc3_le_c2
        have hb : (r₂ + r₃) * c₂ ≤ m * c₂ := Nat.mul_le_mul_right c₂ (by dsimp only [m]; omega)
        have hmul1 : (r₂ + r₃) * c₂ = r₂ * c₂ + r₃ * c₂ := by ring
        have hmul2 : m * (r₁ + c₂) = m * r₁ + m * c₂ := by ring
        omega
      change _ ≤ m * min R (min (r₁ + r₂ + c₃) (r₁ + c₂))
      exact le_mul_min h1a (le_mul_min h1b h1c)
    have h2 : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * (r₁ + r₂) + r₃ * c₃ := by
      have ha : r₂ * c₂ ≤ r₂ * m := Nat.mul_le_mul_left r₂ hc2_le_m
      have hmul : m * (r₁ + r₂) = m * r₁ + r₂ * m := by ring
      omega
    have h3 : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * c₂ + r₁ * w₁ := by
      have ha : r₃ * c₃ ≤ r₃ * c₂ := Nat.mul_le_mul_left r₃ hc3_le_c2
      have hb : (r₁ + r₂ + r₃) * c₂ ≤ m * c₂ := Nat.mul_le_mul_right c₂ hRC
      have hmul1 : (r₁ + r₂ + r₃) * c₂ = r₁ * c₂ + r₂ * c₂ + r₃ * c₂ := by ring
      have hmul2 : m * r₁ = r₁ * c₂ + r₁ * w₁ := by dsimp only [m, c₂]; ring
      omega
    have h4 : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ := by
      have ha : (r₁ + r₂ + r₃) * c₃ ≤ m * c₃ := Nat.mul_le_mul_right c₃ hRC
      have hmul1 : (r₁ + r₂ + r₃) * c₃ = r₁ * c₃ + r₂ * c₃ + r₃ * c₃ := by ring
      have hmul2 : m * r₁ + r₂ * c₂ + r₃ * c₃ =
          (r₁ * c₃ + r₂ * c₃ + r₃ * c₃) + r₁ * (w₁ + w₂) + r₂ * w₂ := by
        dsimp only [m, c₂]; ring
      omega
    have h5 : m * r₁ + r₂ * c₂ + r₃ * c₃ ≤ m * (r₁ + c₃) + r₂ * w₂ := by
      have ha : (r₂ + r₃) * c₃ ≤ m * c₃ := Nat.mul_le_mul_right c₃ (by dsimp only [m]; omega)
      have hmul1 : (r₂ + r₃) * c₃ = r₂ * c₃ + r₃ * c₃ := by ring
      have hmul2 : m * (r₁ + c₃) + r₂ * w₂ = m * r₁ + m * c₃ + r₂ * w₂ := by ring
      have hmul3 : r₂ * c₂ = r₂ * c₃ + r₂ * w₂ := by dsimp only [c₂]; ring
      omega
    exact le_min h1 (le_min le_rfl (le_min h2 (le_min h3 (le_min h4 h5))))
  have hD_m : D m = r₂ * c₂ + r₃ * c₃ := by
    dsimp only [D]; rw [hF_m]; omega
  have hD_mono : ∀ t, t < m → D t ≤ D (t + 1) := by
    intro t ht
    have hstep : F t + r₁ ≤ F (t + 1) := by
      rw [hF (t + 1)]
      refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
      · have := hF_L0 t; have hmul : (t + 1) * pmax = t * pmax + pmax := by ring
        change F t + r₁ ≤ (t + 1) * pmax; omega
      · have := hF_L1 t; have hmul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
        dsimp only [c₂] at this; omega
      · have := hF_L2 t; have hmul : (t + 1) * (r₁ + r₂) = t * (r₁ + r₂) + (r₁ + r₂) := by ring
        omega
      · by_cases hge : c₂ ≤ r₁
        · have h1 := hF_L1 t
          have h2 := hL3_ge_L1 (t + 1) (by omega) hge
          have hmul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
          dsimp only [c₂] at h1 h2; omega
        · have := hF_L3 t; have hmul : (t + 1) * (c₃ + w₂) = t * (c₃ + w₂) + (c₃ + w₂) := by ring
          dsimp only [c₂] at this hge; omega
      · by_cases hge : c₃ ≤ r₁
        · have h1 := hF_L1 t
          have h2 := hL4_ge_L1 (t + 1) (by omega) hge
          have hmul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
          omega
        · have := hF_L4 t; have hmul : (t + 1) * c₃ = t * c₃ + c₃ := by ring
          omega
      · have := hF_L5 t; have hmul : (t + 1) * (r₁ + c₃) = t * (r₁ + c₃) + (r₁ + c₃) := by ring
        omega
    have h1 := hD_add t (by omega)
    have h2 := hD_add (t + 1) (by omega)
    have hmul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
    omega
  have hd_anti : ∀ t, t + 1 < m → d (t + 1) ≤ d t := by
    intro t ht
    have hconc : F t + F (t + 2) ≤ 2 * F (t + 1) := by
      have hEq := hF (t + 1)
      rcases min_choice ((t + 1) * pmax)
          (min ((t + 1) * r₁ + r₂ * c₂ + r₃ * c₃)
            (min ((t + 1) * (r₁ + r₂) + r₃ * c₃)
              (min ((t + 1) * c₂ + r₁ * w₁)
                (min ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                  ((t + 1) * (r₁ + c₃) + r₂ * w₂))))) with h0 | h12345
      · have ha := hF_L0 t; have hb := hF_L0 (t + 2)
        have hlin : t * pmax + (t + 2) * pmax = 2 * ((t + 1) * pmax) := by ring
        rw [h0] at hEq; omega
      · rw [h12345] at hEq
        rcases min_choice ((t + 1) * r₁ + r₂ * c₂ + r₃ * c₃)
            (min ((t + 1) * (r₁ + r₂) + r₃ * c₃)
              (min ((t + 1) * c₂ + r₁ * w₁)
                (min ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                  ((t + 1) * (r₁ + c₃) + r₂ * w₂)))) with h1 | h2345
        · have ha := hF_L1 t; have hb := hF_L1 (t + 2)
          have hlin : (t * r₁ + r₂ * c₂ + r₃ * c₃) + ((t + 2) * r₁ + r₂ * c₂ + r₃ * c₃) =
              2 * ((t + 1) * r₁ + r₂ * c₂ + r₃ * c₃) := by ring
          rw [h1] at hEq; omega
        · rw [h2345] at hEq
          rcases min_choice ((t + 1) * (r₁ + r₂) + r₃ * c₃)
              (min ((t + 1) * c₂ + r₁ * w₁)
                (min ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                  ((t + 1) * (r₁ + c₃) + r₂ * w₂))) with h2 | h345
          · have ha := hF_L2 t; have hb := hF_L2 (t + 2)
            have hlin : (t * (r₁ + r₂) + r₃ * c₃) + ((t + 2) * (r₁ + r₂) + r₃ * c₃) =
                2 * ((t + 1) * (r₁ + r₂) + r₃ * c₃) := by ring
            rw [h2] at hEq; omega
          · rw [h345] at hEq
            rcases min_choice ((t + 1) * c₂ + r₁ * w₁)
                (min ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                  ((t + 1) * (r₁ + c₃) + r₂ * w₂)) with h3 | h45
            · have ha := hF_L3 t; have hb := hF_L3 (t + 2)
              have hlin : (t * c₂ + r₁ * w₁) + ((t + 2) * c₂ + r₁ * w₁) =
                  2 * ((t + 1) * c₂ + r₁ * w₁) := by ring
              rw [h3] at hEq; omega
            · rw [h45] at hEq
              rcases min_choice ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                  ((t + 1) * (r₁ + c₃) + r₂ * w₂) with h4 | h5
              · have ha := hF_L4 t; have hb := hF_L4 (t + 2)
                have hlin : (t * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂) +
                    ((t + 2) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂) =
                    2 * ((t + 1) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂) := by ring
                rw [h4] at hEq; omega
              · have ha := hF_L5 t; have hb := hF_L5 (t + 2)
                have hlin : (t * (r₁ + c₃) + r₂ * w₂) + ((t + 2) * (r₁ + c₃) + r₂ * w₂) =
                    2 * ((t + 1) * (r₁ + c₃) + r₂ * w₂) := by ring
                rw [h5] at hEq; omega
    have h0 := hD_add t (by omega)
    have h1 := hD_add (t + 1) (by omega)
    have h2 := hD_add (t + 2) (by omega)
    have hm1 := hD_mono t (by omega)
    have hm2 := hD_mono (t + 1) ht
    have hlin : t * r₁ + (t + 2) * r₁ = 2 * ((t + 1) * r₁) := by ring
    change D (t + 2) - D (t + 1) ≤ D (t + 1) - D t
    omega
  have hd_anti_le : ∀ u t, u ≤ t → t < m → d t ≤ d u := by
    intro u t hut htm
    induction t with
    | zero =>
      have hu0 : u = 0 := by omega
      subst hu0; exact le_rfl
    | succ t ih =>
      by_cases heq : u = t + 1
      · subst heq; exact le_rfl
      · exact le_trans (hd_anti t htm) (ih (by omega) (by omega))
  have hd0_le : r₁ + d 0 ≤ pmax := by
    have h0 := hD_add 1 (by omega)
    have hL0 := hF_L0 1
    have hdz := hD_zero
    dsimp only [d]; rw [Nat.zero_add]; omega
  have hd_le_pmax : ∀ t, t < m → r₁ + d t ≤ pmax := fun t ht => by
    have := hd_anti_le 0 t (Nat.zero_le _) ht; omega
  have hsum_d : ∀ n, n ≤ m → ∑ t ∈ Finset.range n, d t = D n := by
    intro n hn
    induction n with
    | zero => simp [hD_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hm := hD_mono n (by omega)
      dsimp only [d]; omega
  have hsum_r1d : ∀ n, n ≤ m → ∑ t ∈ Finset.range n, (r₁ + d t) = F n := by
    intro n hn
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      hsum_d n hn, hD_add n hn]
  -- Prefix excess inequalities from cuts L₂, L₃, L₄, L₅
  have hcut_excess_L2 : ∑ t : Fin m, (d t.val - r₂) ≤ r₃ * c₃ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => d t - r₂) m]
    set S := (Finset.range m).filter (fun t => r₂ < d t)
    have hSe : S = Finset.range S.card :=
      filter_range_eq_range_card (fun t => r₂ < d t) fun u t hut htm hPt => by
        have := hd_anti_le u t (by omega) htm; omega
    have hSc : S.card ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => r₂ < d t) (Finset.range m))
      simpa using this
    have hfilt : ∑ t ∈ Finset.range m, (d t - r₂) = ∑ t ∈ S, (d t - r₂) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot; push Not at hnot; have := hnot ht; omega
    have hadd : ∑ t ∈ S, (d t - r₂) + S.card * r₂ = D S.card := by
      have hterm : ∑ t ∈ S, ((d t - r₂) + r₂) = ∑ t ∈ S, d t :=
        Finset.sum_congr rfl fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      rw [hterm, Finset.sum_congr hSe fun _ _ => rfl, hsum_d S.card hSc]
    have hL2 := hF_L2 S.card
    have hDa := hD_add S.card hSc
    have hmul : S.card * (r₁ + r₂) = S.card * r₁ + S.card * r₂ := Nat.mul_add _ _ _
    omega
  have hcut_excess_L3 : ∑ t : Fin m, (r₁ + d t.val - c₂) ≤ r₁ * w₁ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => r₁ + d t - c₂) m]
    set S := (Finset.range m).filter (fun t => c₂ < r₁ + d t)
    have hSe : S = Finset.range S.card :=
      filter_range_eq_range_card (fun t => c₂ < r₁ + d t) fun u t hut htm hPt => by
        have := hd_anti_le u t (by omega) htm; omega
    have hSc : S.card ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => c₂ < r₁ + d t) (Finset.range m))
      simpa using this
    have hfilt : ∑ t ∈ Finset.range m, (r₁ + d t - c₂) = ∑ t ∈ S, (r₁ + d t - c₂) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot; push Not at hnot; have := hnot ht; omega
    have hadd : ∑ t ∈ S, (r₁ + d t - c₂) + S.card * c₂ = F S.card := by
      have hterm : ∑ t ∈ S, ((r₁ + d t - c₂) + c₂) = ∑ t ∈ S, (r₁ + d t) :=
        Finset.sum_congr rfl fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      rw [hterm, Finset.sum_congr hSe fun _ _ => rfl, hsum_r1d S.card hSc]
    have hL3 := hF_L3 S.card
    omega
  have hcut_excess_L4 : ∑ t : Fin m, (r₁ + d t.val - c₃) ≤ r₁ * (w₁ + w₂) + r₂ * w₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => r₁ + d t - c₃) m]
    set S := (Finset.range m).filter (fun t => c₃ < r₁ + d t)
    have hSe : S = Finset.range S.card :=
      filter_range_eq_range_card (fun t => c₃ < r₁ + d t) fun u t hut htm hPt => by
        have := hd_anti_le u t (by omega) htm; omega
    have hSc : S.card ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => c₃ < r₁ + d t) (Finset.range m))
      simpa using this
    have hfilt : ∑ t ∈ Finset.range m, (r₁ + d t - c₃) = ∑ t ∈ S, (r₁ + d t - c₃) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot; push Not at hnot; have := hnot ht; omega
    have hadd : ∑ t ∈ S, (r₁ + d t - c₃) + S.card * c₃ = F S.card := by
      have hterm : ∑ t ∈ S, ((r₁ + d t - c₃) + c₃) = ∑ t ∈ S, (r₁ + d t) :=
        Finset.sum_congr rfl fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      rw [hterm, Finset.sum_congr hSe fun _ _ => rfl, hsum_r1d S.card hSc]
    have hL4 := hF_L4 S.card
    omega
  have hcut_excess_L5 : ∑ t : Fin m, (d t.val - c₃) ≤ r₂ * w₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => d t - c₃) m]
    set S := (Finset.range m).filter (fun t => c₃ < d t)
    have hSe : S = Finset.range S.card :=
      filter_range_eq_range_card (fun t => c₃ < d t) fun u t hut htm hPt => by
        have := hd_anti_le u t (by omega) htm; omega
    have hSc : S.card ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => c₃ < d t) (Finset.range m))
      simpa using this
    have hfilt : ∑ t ∈ Finset.range m, (d t - c₃) = ∑ t ∈ S, (d t - c₃) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot; push Not at hnot; have := hnot ht; omega
    have hadd : ∑ t ∈ S, (d t - c₃) + S.card * c₃ = D S.card := by
      have hterm : ∑ t ∈ S, ((d t - c₃) + c₃) = ∑ t ∈ S, d t :=
        Finset.sum_congr rfl fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      rw [hterm, Finset.sum_congr hSe fun _ _ => rfl, hsum_d S.card hSc]
    have hL5 := hF_L5 S.card
    have hDa := hD_add S.card hSc
    have hmul : S.card * (r₁ + c₃) = S.card * r₁ + S.card * c₃ := Nat.mul_add _ _ _
    omega
  exact ⟨D, d, hD_add, hD_mono, fun _ => rfl, hd_anti_le, hd_le_pmax, hsum_d, hsum_r1d,
    hD_m, hcut_excess_L2, hcut_excess_L3, hcut_excess_L4, hcut_excess_L5⟩

private theorem lemma4_c3_le_K
    (r₁ r₂ r₃ c₃ w₂ w₁ : ℕ)
    (_hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (hw₁ : 1 ≤ w₁)
    (hRC : r₁ + r₂ + r₃ ≤ c₃ + w₂ + w₁)
    (hw2_lt_r2 : w₂ < r₂)
    (F D d : ℕ → ℕ)
    (hF : ∀ k, F k =
      min (k * min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
        (min (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃)
          (min (k * (r₁ + r₂) + r₃ * c₃)
            (min (k * (c₃ + w₂) + r₁ * w₁)
              (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                (k * (r₁ + c₃) + r₂ * w₂))))))
    (hD_add : ∀ k, k ≤ c₃ + w₂ + w₁ → k * r₁ + D k = F k)
    (hD_mono : ∀ t, t < c₃ + w₂ + w₁ → D t ≤ D (t + 1))
    (hd_def : ∀ t, d t = D (t + 1) - D t)
    (hd_anti_le : ∀ u t, u ≤ t → t < c₃ + w₂ + w₁ → d t ≤ d u) :
    c₃ ≤ ((Finset.range (c₃ + w₂ + w₁)).filter (fun t => w₂ ≤ d t)).card := by
  let R : ℕ := r₁ + r₂ + r₃
  let c₂ : ℕ := c₃ + w₂
  let m : ℕ := c₃ + w₂ + w₁
  let pmax : ℕ := min R (min (r₁ + r₂ + c₃) (r₁ + c₂))
  have hF_L0 : ∀ k, F k ≤ k * pmax := fun k => by rw [hF k]; exact min_le_left _ _
  have hF_L2 : ∀ k, F k ≤ k * (r₁ + r₂) + r₃ * c₃ := fun k => by
    rw [hF k]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hF_L3 : ∀ k, F k ≤ k * c₂ + r₁ * w₁ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hF_L4 : ∀ k, F k ≤ k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hF_L5 : ∀ k, F k ≤ k * (r₁ + c₃) + r₂ * w₂ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hpmax_R : pmax ≤ R := min_le_left _ _
  have hpmax_c2 : pmax ≤ r₁ + c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  set K := (Finset.range m).filter (fun t => w₂ ≤ d t)
  have hKe : K = Finset.range K.card :=
    filter_range_eq_range_card _ fun u t hut htm hPt => by
      have := hd_anti_le u t (by omega) htm; omega
  by_contra hlt
  have hK_lt_c3 : K.card < c₃ := by omega
  have hc3_lt_m : c₃ - 1 < m := by dsimp only [m]; omega
  have hnot : c₃ - 1 ∉ K := by rw [hKe, Finset.mem_range]; omega
  simp only [K, Finset.mem_filter, Finset.mem_range] at hnot
  push Not at hnot
  have hd_small : d (c₃ - 1) < w₂ := hnot hc3_lt_m
  have hstep_lt : F c₃ < F (c₃ - 1) + (r₁ + w₂) := by
    have h1 := hD_add (c₃ - 1) (by omega)
    have h2 := hD_add c₃ (by omega)
    have hm := hD_mono (c₃ - 1) hc3_lt_m
    have hsub : c₃ - 1 + 1 = c₃ := by omega
    have hmul : c₃ * r₁ = (c₃ - 1) * r₁ + r₁ := by
      conv_lhs => rw [← hsub]
      ring
    rw [hd_def, hsub] at hd_small
    rw [hsub] at hm
    omega
  have hc3_sub : (c₃ - 1) + 1 = c₃ := by omega
  have hc3_mul : ∀ X : ℕ, c₃ * X = (c₃ - 1) * X + X := fun X => by
    calc
      c₃ * X = ((c₃ - 1) + 1) * X := congrArg (· * X) hc3_sub.symm
      _ = (c₃ - 1) * X + X := by ring
  have hEq := hF c₃
  rcases min_choice (c₃ * pmax)
      (min (c₃ * r₁ + r₂ * c₂ + r₃ * c₃)
        (min (c₃ * (r₁ + r₂) + r₃ * c₃)
          (min (c₃ * c₂ + r₁ * w₁)
            (min (c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (c₃ * (r₁ + c₃) + r₂ * w₂))))) with h0 | h12345
  · have hprev := hF_L0 (c₃ - 1)
    have hp_ge : r₁ + w₂ ≤ pmax :=
      le_min (by omega) (le_min (by omega) (by dsimp only [c₂]; omega))
    have hmul := hc3_mul pmax
    rw [h0] at hEq; omega
  · rw [h12345] at hEq
    rcases min_choice (c₃ * r₁ + r₂ * c₂ + r₃ * c₃)
        (min (c₃ * (r₁ + r₂) + r₃ * c₃)
          (min (c₃ * c₂ + r₁ * w₁)
            (min (c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (c₃ * (r₁ + c₃) + r₂ * w₂)))) with h1 | h2345
    · have hL0 := le_trans (hF_L0 c₃) (Nat.mul_le_mul_left c₃ hpmax_R)
      rw [h1] at hEq
      have hpos : 0 < r₂ * w₂ := Nat.mul_pos (by omega) (by omega)
      have hid : c₃ * r₁ + r₂ * c₂ + r₃ * c₃ = c₃ * R + r₂ * w₂ := by dsimp only [R, c₂]; ring
      omega
    · rw [h2345] at hEq
      rcases min_choice (c₃ * (r₁ + r₂) + r₃ * c₃)
          (min (c₃ * c₂ + r₁ * w₁)
            (min (c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (c₃ * (r₁ + c₃) + r₂ * w₂))) with h2 | h345
      · have hprev := hF_L2 (c₃ - 1)
        have hmul := hc3_mul (r₁ + r₂)
        rw [h2] at hEq; omega
      · rw [h345] at hEq
        rcases min_choice (c₃ * c₂ + r₁ * w₁)
            (min (c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (c₃ * (r₁ + c₃) + r₂ * w₂)) with h3 | h45
        · by_cases hr1c3 : r₁ ≤ c₃
          · have hprev := hF_L3 (c₃ - 1)
            have hmul := hc3_mul c₂
            rw [h3] at hEq; dsimp only [c₂] at *; omega
          · have hL0 := le_trans (hF_L0 c₃) (Nat.mul_le_mul_left c₃ hpmax_R)
            rw [h3] at hEq
            have h1 : c₃ * R ≤ c₃ * (c₂ + w₁) := Nat.mul_le_mul_left c₃ hRC
            have h2 : c₃ * w₁ < r₁ * w₁ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            have hmul : c₃ * (c₂ + w₁) = c₃ * c₂ + c₃ * w₁ := Nat.mul_add _ _ _
            omega
        · rw [h45] at hEq
          rcases min_choice (c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (c₃ * (r₁ + c₃) + r₂ * w₂) with h4 | h5
          · by_cases hc3big : r₁ + w₂ ≤ c₃
            · have hprev := hF_L4 (c₃ - 1)
              have hmul := hc3_mul c₃
              rw [h4] at hEq; omega
            · have hL3 := hF_L3 c₃
              rw [h4] at hEq
              have hlt' : c₃ * w₂ < (r₁ + r₂) * w₂ :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              have hid1 : c₃ * c₂ + r₁ * w₁ = c₃ * c₃ + c₃ * w₂ + r₁ * w₁ := by
                dsimp only [c₂]; ring
              have hid2 : c₃ * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ =
                  c₃ * c₃ + (r₁ + r₂) * w₂ + r₁ * w₁ := by ring
              omega
          · by_cases hc3w2 : w₂ ≤ c₃
            · have hprev := hF_L5 (c₃ - 1)
              have hmul := hc3_mul (r₁ + c₃)
              rw [h5] at hEq; omega
            · have hL0 := le_trans (hF_L0 c₃) (Nat.mul_le_mul_left c₃ hpmax_c2)
              rw [h5] at hEq
              have hlt' : c₃ * w₂ < r₂ * w₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              have hid : c₃ * (r₁ + c₂) = c₃ * (r₁ + c₃) + c₃ * w₂ := by dsimp only [c₂]; ring
              omega

private theorem lemma4_Fq_ge
    (r₁ r₂ r₃ c₃ w₂ w₁ J : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (_hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (_hw₁ : 1 ≤ w₁)
    (hw2_lt_r2 : w₂ < r₂) (hJr2 : J < r₂)
    (hR_gt_c2 : c₃ + w₂ < r₁ + r₂ + r₃)
    (F : ℕ → ℕ)
    (hF : ∀ k, F k =
      min (k * min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
        (min (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃)
          (min (k * (r₁ + r₂) + r₃ * c₃)
            (min (k * (c₃ + w₂) + r₁ * w₁)
              (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                (k * (r₁ + c₃) + r₂ * w₂)))))) :
    r₂ * w₂ + F J + (r₂ + r₃) * c₃ ≤ F (r₂ + r₃) + J * (c₃ + w₂) := by
  let R : ℕ := r₁ + r₂ + r₃
  let c₂ : ℕ := c₃ + w₂
  let q : ℕ := r₂ + r₃
  have hFJ_R : F J ≤ J * R := by
    rw [hF J]
    exact le_trans (min_le_left _ _) (Nat.mul_le_mul_left J (min_le_left _ _))
  have hFJ_c2 : F J ≤ J * (r₁ + c₂) := by
    rw [hF J]
    exact le_trans (min_le_left _ _)
      (Nat.mul_le_mul_left J (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hFJ_L3 : F J ≤ J * c₂ + r₁ * w₁ := by
    rw [hF J]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  rw [hF q]
  refine le_min_add ?_ (le_min_add ?_ (le_min_add ?_ (le_min_add ?_ (le_min_add ?_ ?_))))
  · change _ ≤ q * min R (min (r₁ + r₂ + c₃) (r₁ + c₂)) + J * c₂
    refine le_mul_min_add ?_ (le_mul_min_add ?_ ?_)
    · dsimp only [R, c₂, q] at hFJ_R ⊢
      zify at hFJ_R hR_gt_c2 hJr2 hr₃ ⊢
      have hpos : (0 : ℤ) ≤
          ((r₂ : ℤ) - J) * ((r₁ : ℤ) + r₂ + r₃ - (c₃ + w₂)) +
          (r₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - c₃) :=
        add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
      have hid : (((r₂ : ℤ) + r₃) * (r₁ + r₂ + r₃) + J * (c₃ + w₂)) -
          (r₂ * w₂ + J * (r₁ + r₂ + r₃) + (r₂ + r₃) * c₃) =
          ((r₂ : ℤ) - J) * ((r₁ : ℤ) + r₂ + r₃ - (c₃ + w₂)) +
          (r₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - c₃) := by ring
      linarith
    · dsimp only [c₂, q] at hFJ_c2 ⊢
      zify at hFJ_c2 hJr2 hw2_lt_r2 hr₁ hr₃ ⊢
      have hpos : (0 : ℤ) ≤
          ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₂ : ℤ) * ((r₂ : ℤ) - w₂) +
          (r₃ : ℤ) * ((r₁ : ℤ) + r₂) :=
        add_nonneg (add_nonneg (mul_nonneg (by omega) (by omega))
          (mul_nonneg (by omega) (by omega))) (mul_nonneg (by omega) (by omega))
      have hid : (((r₂ : ℤ) + r₃) * (r₁ + r₂ + c₃) + J * (c₃ + w₂)) -
          (r₂ * w₂ + J * (r₁ + (c₃ + w₂)) + (r₂ + r₃) * c₃) =
          ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₂ : ℤ) * ((r₂ : ℤ) - w₂) +
          (r₃ : ℤ) * ((r₁ : ℤ) + r₂) := by ring
      linarith
    · dsimp only [c₂, q] at hFJ_c2 ⊢
      zify at hFJ_c2 hJr2 hr₁ hr₃ hw₂ ⊢
      have hpos : (0 : ℤ) ≤ ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * ((r₁ : ℤ) + w₂) :=
        add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
      have hid : (((r₂ : ℤ) + r₃) * (r₁ + (c₃ + w₂)) + J * (c₃ + w₂)) -
          (r₂ * w₂ + J * (r₁ + (c₃ + w₂)) + (r₂ + r₃) * c₃) =
          ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * ((r₁ : ℤ) + w₂) := by ring
      linarith
  · dsimp only [c₂, q] at hFJ_c2 ⊢
    zify at hFJ_c2 hJr2 hr₁ hr₃ ⊢
    have hpos : (0 : ℤ) ≤ ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * (r₁ : ℤ) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    have hid : (((r₂ : ℤ) + r₃) * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃ + J * (c₃ + w₂)) -
        (r₂ * w₂ + J * (r₁ + (c₃ + w₂)) + (r₂ + r₃) * c₃) =
        ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * (r₁ : ℤ) := by ring
    linarith
  · dsimp only [R, c₂, q] at hFJ_R ⊢
    zify at hFJ_R hR_gt_c2 hJr2 hr₁ hr₃ ⊢
    have hpos : (0 : ℤ) ≤
        ((r₂ : ℤ) - J) * ((r₁ : ℤ) + r₂ + r₃ - (c₃ + w₂)) + (r₁ : ℤ) * (r₃ : ℤ) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    have hid : (((r₂ : ℤ) + r₃) * (r₁ + r₂) + r₃ * c₃ + J * (c₃ + w₂)) -
        (r₂ * w₂ + J * (r₁ + r₂ + r₃) + (r₂ + r₃) * c₃) =
        ((r₂ : ℤ) - J) * ((r₁ : ℤ) + r₂ + r₃ - (c₃ + w₂)) + (r₁ : ℤ) * (r₃ : ℤ) := by ring
    linarith
  · dsimp only [c₂, q] at hFJ_L3 ⊢
    have hpos : 0 ≤ r₃ * w₂ := Nat.zero_le _
    have hid : (r₂ + r₃) * (c₃ + w₂) + r₁ * w₁ + J * (c₃ + w₂) =
        r₂ * w₂ + (J * (c₃ + w₂) + r₁ * w₁) + (r₂ + r₃) * c₃ + r₃ * w₂ := by ring
    omega
  · dsimp only [c₂, q] at hFJ_L3 ⊢
    have hpos : 0 ≤ r₁ * w₂ := Nat.zero_le _
    have hid : (r₂ + r₃) * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ + J * (c₃ + w₂) =
        r₂ * w₂ + (J * (c₃ + w₂) + r₁ * w₁) + (r₂ + r₃) * c₃ + r₁ * w₂ := by ring
    omega
  · dsimp only [c₂, q] at hFJ_c2 ⊢
    zify at hFJ_c2 hJr2 hr₁ hr₃ ⊢
    have hpos : (0 : ℤ) ≤ ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * (r₁ : ℤ) :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    have hid : (((r₂ : ℤ) + r₃) * (r₁ + c₃) + r₂ * w₂ + J * (c₃ + w₂)) -
        (r₂ * w₂ + J * (r₁ + (c₃ + w₂)) + (r₂ + r₃) * c₃) =
        ((r₂ : ℤ) - J) * (r₁ : ℤ) + (r₃ : ℤ) * (r₁ : ℤ) := by ring
    linarith

private theorem exists_v_stage1
    (r₁ r₂ r₃ c₃ w₂ w₁ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (hw₁ : 1 ≤ w₁)
    (hRC : r₁ + r₂ + r₃ ≤ c₃ + w₂ + w₁)
    (F D d : ℕ → ℕ)
    (hF : ∀ k, F k =
      min (k * min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
        (min (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃)
          (min (k * (r₁ + r₂) + r₃ * c₃)
            (min (k * (c₃ + w₂) + r₁ * w₁)
              (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                (k * (r₁ + c₃) + r₂ * w₂))))))
    (hD_add : ∀ k, k ≤ c₃ + w₂ + w₁ → k * r₁ + D k = F k)
    (hD_mono : ∀ t, t < c₃ + w₂ + w₁ → D t ≤ D (t + 1))
    (hd_def : ∀ t, d t = D (t + 1) - D t)
    (hd_anti_le : ∀ u t, u ≤ t → t < c₃ + w₂ + w₁ → d t ≤ d u)
    (hd_le_pmax : ∀ t, t < c₃ + w₂ + w₁ →
      r₁ + d t ≤ min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
    (hsum_d : ∀ n, n ≤ c₃ + w₂ + w₁ → ∑ t ∈ Finset.range n, d t = D n)
    (hsum_r1d : ∀ n, n ≤ c₃ + w₂ + w₁ → ∑ t ∈ Finset.range n, (r₁ + d t) = F n)
    (hD_m : D (c₃ + w₂ + w₁) = r₂ * (c₃ + w₂) + r₃ * c₃)
    (hcut_excess_L2 : ∑ t : Fin (c₃ + w₂ + w₁), (d t.val - r₂) ≤ r₃ * c₃)
    (hcut_excess_L3 : ∑ t : Fin (c₃ + w₂ + w₁), (r₁ + d t.val - (c₃ + w₂)) ≤ r₁ * w₁)
    (hcut_excess_L4 : ∑ t : Fin (c₃ + w₂ + w₁), (r₁ + d t.val - c₃) ≤ r₁ * (w₁ + w₂) + r₂ * w₂)
    (hcut_excess_L5 : ∑ t : Fin (c₃ + w₂ + w₁), (d t.val - c₃) ≤ r₂ * w₂) :
    let m := c₃ + w₂ + w₁
    let Lv : Fin m → ℕ := fun t => r₁ + d t.val - c₃
    let Uy : Fin m → ℕ := fun t => min r₂ (min w₂ (d t.val))
    let Uv : Fin m → ℕ := fun t => min (w₁ + w₂) (r₁ + Uy t)
    ∃ v : Fin m → ℕ,
      (∀ t, Lv t ≤ v t ∧ v t ≤ Uv t) ∧
      (∑ t : Fin m, v t = r₁ * (w₁ + w₂) + r₂ * w₂) ∧
      (∑ t : Fin m, (v t - r₁) ≤ r₂ * w₂) ∧
      (∑ t : Fin m, (v t - w₂) ≤ r₁ * w₁) ∧
      (∑ t : Fin m, (v t - Uy t) ≤ r₁ * (w₁ + w₂)) := by
  classical
  let R : ℕ := r₁ + r₂ + r₃
  let c₂ : ℕ := c₃ + w₂
  let m : ℕ := c₃ + w₂ + w₁
  let pmax : ℕ := min R (min (r₁ + r₂ + c₃) (r₁ + c₂))
  have hF_L0 : ∀ k, F k ≤ k * pmax := fun k => by rw [hF k]; exact min_le_left _ _
  have hF_L3 : ∀ k, F k ≤ k * c₂ + r₁ * w₁ := fun k => by
    rw [hF k]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hpmax_R : pmax ≤ R := min_le_left _ _
  have hpmax_r2c3 : pmax ≤ r₁ + r₂ + c₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hpmax_c2 : pmax ≤ r₁ + c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hd_le_r2r3 : ∀ t, t < m → d t ≤ r₂ + r₃ := fun t ht => by
    have := le_trans (hd_le_pmax t ht) hpmax_R; dsimp only [R] at this; omega
  have hd_le_r2c3 : ∀ t, t < m → d t ≤ r₂ + c₃ := fun t ht => by
    have := le_trans (hd_le_pmax t ht) hpmax_r2c3; omega
  have hd_le_c2 : ∀ t, t < m → d t ≤ c₂ := fun t ht => by
    have := le_trans (hd_le_pmax t ht) hpmax_c2; omega
  have hsum_d_fin : ∑ t : Fin m, d t.val = r₂ * c₂ + r₃ * c₃ := by
    rw [Fin.sum_univ_eq_sum_range d m, hsum_d m le_rfl, hD_m]
  -- Definitions for Stage 1 (v = x₁ + y₁ + y₂)
  let Lv : Fin m → ℕ := fun t => r₁ + d t.val - c₃
  let Uy : Fin m → ℕ := fun t => min r₂ (min w₂ (d t.val))
  let Uv : Fin m → ℕ := fun t => min (w₁ + w₂) (r₁ + Uy t)
  let Sv : ℕ := r₁ * (w₁ + w₂) + r₂ * w₂
  have hUy_le_r2 : ∀ t : Fin m, Uy t ≤ r₂ := fun t => min_le_left _ _
  have hUy_le_w2 : ∀ t : Fin m, Uy t ≤ w₂ := fun t => le_trans (min_le_right _ _) (min_le_left _ _)
  have hUy_le_d : ∀ t : Fin m, Uy t ≤ d t.val := fun t => le_trans (min_le_right _ _) (min_le_right _ _)
  have hUy_le_Uv : ∀ t : Fin m, Uy t ≤ Uv t := fun t =>
    le_min (le_trans (hUy_le_w2 t) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  have hLv_le_Uv : ∀ t : Fin m, Lv t ≤ Uv t := by
    intro t
    have h1 := hd_le_r2r3 t.val t.isLt
    have h2 := hd_le_r2c3 t.val t.isLt
    have h3 := hd_le_c2 t.val t.isLt
    dsimp only [Lv, Uv, Uy, c₂] at *
    refine le_min (by omega) ?_
    have : d t.val - c₃ ≤ min r₂ (min w₂ (d t.val)) :=
      le_min (by omega) (le_min (by omega) (by omega))
    omega
  -- Lemma 1a: lower bound on ∑ Uy
  have hsum_Uy_ge_r2c2 : r₂ ≤ w₂ → r₂ * c₂ ≤ ∑ t : Fin m, Uy t := by
    intro hr2w2
    have hadd : ∑ t : Fin m, Uy t + ∑ t : Fin m, (d t.val - r₂) = ∑ t : Fin m, d t.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [Uy]; omega
    rw [hsum_d_fin] at hadd
    dsimp only [m, c₂] at hadd ⊢
    omega
  have hsum_Uy_ge : r₂ * w₂ ≤ ∑ t : Fin m, Uy t := by
    by_cases hr2w2 : r₂ ≤ w₂
    · have := hsum_Uy_ge_r2c2 hr2w2
      have : r₂ * w₂ ≤ r₂ * c₂ := Nat.mul_le_mul_left r₂ (by dsimp only [c₂]; omega)
      omega
    · rw [Fin.sum_univ_eq_sum_range (fun t => min r₂ (min w₂ (d t))) m]
      set K := (Finset.range m).filter (fun t => w₂ ≤ d t)
      have hKe : K = Finset.range K.card :=
        filter_range_eq_range_card (fun t => w₂ ≤ d t) fun u t hut htm hPt => by
          have := hd_anti_le u t (by omega) htm; omega
      have hKc : K.card ≤ m := by
        have := Finset.card_le_card (Finset.filter_subset (fun t => w₂ ≤ d t) (Finset.range m))
        simpa using this
      have hsplit : ∑ t ∈ Finset.range m, min r₂ (min w₂ (d t)) =
          K.card * w₂ + (D m - D K.card) := by
        rw [← Finset.sum_range_add_sum_Ico _ hKc]
        have hleft : ∑ t ∈ Finset.range K.card, min r₂ (min w₂ (d t)) = K.card * w₂ := by
          have hcongr : ∀ t ∈ Finset.range K.card, min r₂ (min w₂ (d t)) = w₂ := fun t ht => by
            have hmem : t ∈ K := by rwa [hKe]
            have hge : w₂ ≤ d t := (Finset.mem_filter.mp hmem).2
            omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hright : ∑ t ∈ Finset.Ico K.card m, min r₂ (min w₂ (d t)) = D m - D K.card := by
          have hcongr : ∀ t ∈ Finset.Ico K.card m, min r₂ (min w₂ (d t)) = d t := fun t ht => by
            have hmem := Finset.mem_Ico.mp ht
            have hnot : t ∉ K := by rw [hKe, Finset.mem_range]; omega
            simp only [K, Finset.mem_filter, Finset.mem_range] at hnot
            push Not at hnot
            have hlt : d t < w₂ := hnot hmem.2
            omega
          rw [Finset.sum_congr rfl hcongr]
          have hadd := Finset.sum_range_add_sum_Ico d hKc
          rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
          exact Nat.eq_sub_of_add_eq' hadd
        rw [hleft, hright]
      rw [hsplit]
      have hDKm : D K.card ≤ D m := by
        have hadd := Finset.sum_range_add_sum_Ico d hKc
        rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
        omega
      have hDm_exp : D m = r₂ * w₂ + (r₂ + r₃) * c₃ := by
        rw [hD_m]; ring
      by_cases hKr2 : r₂ ≤ K.card
      · have : r₂ * w₂ ≤ K.card * w₂ := Nat.mul_le_mul_right w₂ hKr2
        omega
      · have hFK0 : F K.card ≤ K.card * (r₁ + c₂) :=
          le_trans (hF_L0 K.card) (Nat.mul_le_mul_left _ hpmax_c2)
        have hDa := hD_add K.card hKc
        have hmul : K.card * (r₁ + c₂) = K.card * r₁ + K.card * w₂ + K.card * c₃ := by
          dsimp only [c₂]; ring
        have hKc3 : K.card * c₃ ≤ (r₂ + r₃) * c₃ := Nat.mul_le_mul_right c₃ (by omega)
        omega
  -- Lemma 1b: upper bound Sv ≤ ∑ Uv
  have hsum_Uv_ge : Sv ≤ ∑ t : Fin m, Uv t := by
    rw [Fin.sum_univ_eq_sum_range (fun t => min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t)))) m]
    set K := (Finset.range m).filter (fun t => w₁ + w₂ ≤ r₁ + min r₂ (min w₂ (d t)))
    have hKe : K = Finset.range K.card :=
      filter_range_eq_range_card _ fun u t hut htm hPt => by
        have := hd_anti_le u t (by omega) htm; omega
    have hKc : K.card ≤ m := by
      have : K.card ≤ (Finset.range m).card := Finset.card_le_card (Finset.filter_subset _ _)
      simpa using this
    by_cases hK0 : K.card = 0
    · have hall : ∀ t ∈ Finset.range m,
          min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = r₁ + min r₂ (min w₂ (d t)) := by
        intro t ht
        have hnot : t ∉ K := by rw [hKe, hK0]; simp
        simp only [K, Finset.mem_filter] at hnot; push Not at hnot
        have := hnot ht; omega
      rw [Finset.sum_congr rfl hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, ← Fin.sum_univ_eq_sum_range (fun t => min r₂ (min w₂ (d t))) m]
      have hmr1 : r₁ * (w₁ + w₂) ≤ m * r₁ := by
        rw [mul_comm m r₁]; exact Nat.mul_le_mul_left r₁ (by dsimp only [m]; omega)
      change Sv ≤ m * r₁ + ∑ t : Fin m, Uy t
      dsimp only [Sv]
      omega
    · by_cases hKbig : r₁ + r₂ ≤ K.card
      · rw [← Finset.sum_range_add_sum_Ico _ hKc]
        have hleft : ∑ t ∈ Finset.range K.card,
            min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = K.card * (w₁ + w₂) := by
          have hcongr : ∀ t ∈ Finset.range K.card,
              min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = w₁ + w₂ := fun t ht => by
            have hmem : t ∈ K := by rwa [hKe]
            have hge := (Finset.mem_filter.mp hmem).2
            omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [hleft]
        have h1 : r₁ * (w₁ + w₂) + r₂ * w₂ ≤ (r₁ + r₂) * (w₁ + w₂) := by
          have ha : r₂ * w₂ ≤ r₂ * (w₁ + w₂) := Nat.mul_le_mul_left r₂ (Nat.le_add_left _ _)
          have hmul : (r₁ + r₂) * (w₁ + w₂) = r₁ * (w₁ + w₂) + r₂ * (w₁ + w₂) := by ring
          omega
        have h2 : (r₁ + r₂) * (w₁ + w₂) ≤ K.card * (w₁ + w₂) :=
          Nat.mul_le_mul_right (w₁ + w₂) hKbig
        dsimp only [Sv]; omega
      · -- 1 ≤ K.card < r₁ + r₂ < m
        have h0K : 0 ∈ K := by rw [hKe, Finset.mem_range]; omega
        have h0_ge : w₁ + w₂ ≤ r₁ + min r₂ (min w₂ (d 0)) := (Finset.mem_filter.mp h0K).2
        have hKltm : K.card < m := by dsimp only [m]; omega
        have hKnot : K.card ∉ K := fun h =>
          lt_irrefl K.card (Finset.mem_range.mp (Eq.mp (congrArg (K.card ∈ ·) hKe) h))
        have hK_lt : r₁ + min r₂ (min w₂ (d K.card)) < w₁ + w₂ := by
          simp only [K, Finset.mem_filter, Finset.mem_range] at hKnot
          push Not at hKnot; exact hKnot hKltm
        rw [← Finset.sum_range_add_sum_Ico _ hKc]
        have hleft : ∑ t ∈ Finset.range K.card,
            min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = K.card * (w₁ + w₂) := by
          have hcongr : ∀ t ∈ Finset.range K.card,
              min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = w₁ + w₂ := fun t ht => by
            have hmem : t ∈ K := by rwa [hKe]
            have hge := (Finset.mem_filter.mp hmem).2
            omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hright : ∑ t ∈ Finset.Ico K.card m,
            min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = (m - K.card) * r₁ + (D m - D K.card) := by
          have hcongr : ∀ t ∈ Finset.Ico K.card m,
              min (w₁ + w₂) (r₁ + min r₂ (min w₂ (d t))) = r₁ + d t := fun t ht => by
            have hmem := Finset.mem_Ico.mp ht
            have hdt : d t ≤ d K.card := hd_anti_le K.card t hmem.1 hmem.2
            omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
            Nat.card_Ico, smul_eq_mul]
          have hadd := Finset.sum_range_add_sum_Ico d hKc
          rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
          omega
        rw [hleft, hright]
        have hDKm : D K.card ≤ D m := by
          have hadd := Finset.sum_range_add_sum_Ico d hKc
          rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
          omega
        have hFK0 : F K.card ≤ K.card * R :=
          le_trans (hF_L0 K.card) (Nat.mul_le_mul_left _ hpmax_R)
        have hDa := hD_add K.card hKc
        have hDm_exp : D m = r₂ * w₂ + (r₂ + r₃) * c₃ := by
          rw [hD_m]; ring
        have hRC' : R ≤ m := hRC
        dsimp only [Sv]
        dsimp only [R, m] at hFK0 hDa hRC' hKc hDm_exp hDKm ⊢
        zify [hKc, hDKm] at hFK0 hDa hDm_exp hRC' hKbig ⊢
        have hpos : (0 : ℤ) ≤
            (K.card : ℤ) * ((c₃ : ℤ) + w₂ + w₁ - (r₁ + r₂ + r₃)) +
            (c₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - K.card) :=
          add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
        have hid : ((K.card : ℤ) * (w₁ + w₂) + (c₃ + w₂ + w₁ - K.card) * r₁ +
            ((r₂ * w₂ + (r₂ + r₃) * c₃) - (K.card * (r₁ + r₂ + r₃) - K.card * r₁))) -
            (r₁ * (w₁ + w₂) + r₂ * w₂) =
            (K.card : ℤ) * ((c₃ : ℤ) + w₂ + w₁ - (r₁ + r₂ + r₃)) +
            (c₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - K.card) := by ring
        linarith
  -- Construct v via three-phase top-up through a = min r₁ w₂ and b = max r₁ w₂
  let a : ℕ := min r₁ w₂
  let b : ℕ := max r₁ w₂
  let M₁ : Fin m → ℕ := fun t => min (Uv t) (max (Lv t) a)
  let M₂ : Fin m → ℕ := fun t => min (Uv t) (max (Lv t) b)
  have hLM1 : ∀ t, Lv t ≤ M₁ t := fun t => le_min (hLv_le_Uv t) (le_max_left _ _)
  have hM12 : ∀ t, M₁ t ≤ M₂ t := fun t =>
    le_min (min_le_left _ _)
      (le_trans (min_le_right _ _) (max_le_max_left _ (le_trans (min_le_left _ _) (le_max_left _ _))))
  have hM2U : ∀ t, M₂ t ≤ Uv t := fun t => min_le_left _ _
  obtain ⟨v, hv_box, hv_sum, hv_phase⟩ :=
    exists_three_phase_top_up Lv M₁ M₂ Uv Sv hLM1 hM12 hM2U hcut_excess_L4 hsum_Uv_ge
  -- Extract unified phase dichotomies for r₁ and w₂
  have hv_r1_dich : (∀ t, v t ≤ max (Lv t) r₁) ∨ (∀ t, min (Uv t) r₁ ≤ v t) := by
    rcases hv_phase with hP1 | hP2 | hP3
    · left; intro t
      have := le_trans (hP1 t) (min_le_right _ _)
      have ha : a ≤ r₁ := min_le_left _ _
      omega
    · by_cases hrw : r₁ ≤ w₂
      · right; intro t
        have ha : a = r₁ := min_eq_left hrw
        have hge := (hP2 t).1
        dsimp only [M₁] at hge; rw [ha] at hge
        exact le_trans (min_le_min_left (Uv t) (le_max_right _ _)) hge
      · left; intro t
        have hb : b = r₁ := max_eq_left (by omega)
        have hle := le_trans (hP2 t).2 (min_le_right _ _)
        rw [hb] at hle; exact hle
    · right; intro t
      have hb : r₁ ≤ b := le_max_left _ _
      have hge := hP3 t
      dsimp only [M₂] at hge
      exact le_trans (min_le_min_left (Uv t) (le_trans hb (le_max_right _ _))) hge
  have hv_w2_dich : (∀ t, v t ≤ max (Lv t) w₂) ∨ (∀ t, min (Uv t) w₂ ≤ v t) := by
    rcases hv_phase with hP1 | hP2 | hP3
    · left; intro t
      have := le_trans (hP1 t) (min_le_right _ _)
      have ha : a ≤ w₂ := min_le_right _ _
      omega
    · by_cases hrw : r₁ ≤ w₂
      · left; intro t
        have hb : b = w₂ := max_eq_right hrw
        have hle := le_trans (hP2 t).2 (min_le_right _ _)
        rw [hb] at hle; exact hle
      · right; intro t
        have ha : a = w₂ := min_eq_right (by omega)
        have hge := (hP2 t).1
        dsimp only [M₁] at hge; rw [ha] at hge
        exact le_trans (min_le_min_left (Uv t) (le_max_right _ _)) hge
    · right; intro t
      have hb : w₂ ≤ b := le_max_right _ _
      have hge := hP3 t
      dsimp only [M₂] at hge
      exact le_trans (min_le_min_left (Uv t) (le_trans hb (le_max_right _ _))) hge
  -- Lemma 2: ∑ (v t - r₁) ≤ r₂ * w₂
  have hv_le_r1_ex : ∑ t : Fin m, (v t - r₁) ≤ r₂ * w₂ := by
    rcases hv_r1_dich with hle | hge
    · calc
        ∑ t : Fin m, (v t - r₁) ≤ ∑ t : Fin m, (d t.val - c₃) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have := hle t; dsimp only [Lv] at this; omega
        _ ≤ r₂ * w₂ := hcut_excess_L5
    · by_cases hr1w : r₁ ≤ w₁ + w₂
      · have hall : ∀ t : Fin m, r₁ ≤ v t := fun t => by
          have := hge t
          have hUv_ge : r₁ ≤ Uv t := le_min hr1w (Nat.le_add_right _ _)
          omega
        have hadd : ∑ t : Fin m, (v t - r₁) + m * r₁ = Sv := by
          have hterm : ∑ t : Fin m, ((v t - r₁) + r₁) = ∑ t : Fin m, v t :=
            Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hall t)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, hv_sum] at hterm
          exact hterm
        have hmr1 : r₁ * (w₁ + w₂) ≤ m * r₁ := by
          rw [mul_comm m r₁]; exact Nat.mul_le_mul_left r₁ (by dsimp only [m]; omega)
        dsimp only [Sv] at hadd; omega
      · have hzero : ∀ t : Fin m, v t - r₁ = 0 := fun t => by
          have := le_trans (hv_box t).2 (min_le_left _ _); omega
        simp [hzero]
  -- Lemma 3: ∑ (v t - w₂) ≤ r₁ * w₁
  have hv_le_w2_ex : ∑ t : Fin m, (v t - w₂) ≤ r₁ * w₁ := by
    rcases hv_w2_dich with hle | hge
    · calc
        ∑ t : Fin m, (v t - w₂) ≤ ∑ t : Fin m, (r₁ + d t.val - c₂) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have := hle t; dsimp only [Lv, c₂] at this ⊢; omega
        _ ≤ r₁ * w₁ := hcut_excess_L3
    · by_cases hw2r1 : w₂ ≤ r₁
      · have hall : ∀ t : Fin m, w₂ ≤ v t := fun t => by
          have := hge t
          have hUv_ge : w₂ ≤ Uv t := le_min (Nat.le_add_left _ _) (le_trans hw2r1 (Nat.le_add_right _ _))
          omega
        have hadd : ∑ t : Fin m, (v t - w₂) + m * w₂ = Sv := by
          have hterm : ∑ t : Fin m, ((v t - w₂) + w₂) = ∑ t : Fin m, v t :=
            Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hall t)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, hv_sum] at hterm
          exact hterm
        have hmw2 : (r₁ + r₂) * w₂ ≤ m * w₂ := Nat.mul_le_mul_right w₂ (by omega)
        have hSv_eq : Sv = r₁ * w₁ + (r₁ + r₂) * w₂ := by dsimp only [Sv]; ring
        omega
      · -- r₁ < w₂, v t ≥ min (Uv t) w₂ = min (r₁ + Uy t) w₂
        set K := (Finset.range m).filter (fun t => w₂ ≤ r₁ + min r₂ (min w₂ (d t)))
        have hKe : K = Finset.range K.card :=
          filter_range_eq_range_card _ fun u t hut htm hPt => by
            have := hd_anti_le u t (by omega) htm; omega
        have hKc : K.card ≤ m := by
          have : K.card ≤ (Finset.range m).card := Finset.card_le_card (Finset.filter_subset _ _)
          simpa using this
        let vf : ℕ → ℕ := fun t => if ht : t < m then v ⟨t, ht⟩ else 0
        have hvf_sum : ∑ t ∈ Finset.range m, vf t = Sv := by
          rw [← Fin.sum_univ_eq_sum_range]; simpa [vf] using hv_sum
        have hfilt_ex : ∑ t : Fin m, (v t - w₂) = ∑ t ∈ Finset.range K.card, (vf t - w₂) := by
          have hcongr : ∑ t : Fin m, (v t - w₂) = ∑ t ∈ Finset.range m, (vf t - w₂) := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun t _ => by simp [vf, t.isLt]
          rw [hcongr, ← Finset.sum_range_add_sum_Ico _ hKc]
          have htail : ∑ t ∈ Finset.Ico K.card m, (vf t - w₂) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hnot : t ∉ K := by rw [hKe, Finset.mem_range]; omega
            simp only [K, Finset.mem_filter, Finset.mem_range] at hnot
            push Not at hnot
            have hlt := hnot hmem.2
            have hvle := le_trans (hv_box ⟨t, hmem.2⟩).2 (min_le_right _ _)
            dsimp only [vf, Uy] at hvle ⊢
            rw [dif_pos hmem.2]; omega
          rw [htail, add_zero]
        have hpref_ge : ∀ t ∈ Finset.range K.card, w₂ ≤ vf t := by
          intro t ht
          have hmem : t ∈ K := by rwa [hKe]
          have hltm : t < m := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
          have hgeK : w₂ ≤ r₁ + min r₂ (min w₂ (d t)) := (Finset.mem_filter.mp hmem).2
          have hgv := hge ⟨t, hltm⟩
          dsimp only [vf, Uv, Uy] at hgv ⊢
          rw [dif_pos hltm]; omega
        have hpref_add : ∑ t ∈ Finset.range K.card, (vf t - w₂) + K.card * w₂ =
            ∑ t ∈ Finset.range K.card, vf t := by
          have hterm : ∑ t ∈ Finset.range K.card, ((vf t - w₂) + w₂) =
              ∑ t ∈ Finset.range K.card, vf t :=
            Finset.sum_congr rfl fun t ht => Nat.sub_add_cancel (hpref_ge t ht)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hterm
          exact hterm
        by_cases hKbig : r₁ + r₂ ≤ K.card
        · have hle_sv : ∑ t ∈ Finset.range K.card, vf t ≤ Sv := by
            rw [← hvf_sum, ← Finset.sum_range_add_sum_Ico vf hKc]; omega
          have hKw2 : (r₁ + r₂) * w₂ ≤ K.card * w₂ := Nat.mul_le_mul_right w₂ hKbig
          have hSv_eq : Sv = r₁ * w₁ + (r₁ + r₂) * w₂ := by dsimp only [Sv]; ring
          rw [hfilt_ex]; omega
        · by_cases hK0 : K.card = 0
          · rw [hfilt_ex, hK0]; simp
          · have h0K : 0 ∈ K := by rw [hKe, Finset.mem_range]; omega
            have h0_ge : w₂ ≤ r₁ + min r₂ (min w₂ (d 0)) := (Finset.mem_filter.mp h0K).2
            have htail_eq : ∑ t ∈ Finset.Ico K.card m, vf t =
                (m - K.card) * r₁ + (D m - D K.card) := by
              have hcongr : ∀ t ∈ Finset.Ico K.card m, vf t = r₁ + d t := by
                intro t ht
                have hmem := Finset.mem_Ico.mp ht
                have hnot : t ∉ K := by rw [hKe, Finset.mem_range]; omega
                simp only [K, Finset.mem_filter, Finset.mem_range] at hnot
                push Not at hnot
                have hlt := hnot hmem.2
                have hgv := hge ⟨t, hmem.2⟩
                have hlv := (hv_box ⟨t, hmem.2⟩).2
                dsimp only [vf, Uv, Uy] at hgv hlv ⊢
                rw [dif_pos hmem.2]; omega
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
                Nat.card_Ico, smul_eq_mul]
              have hadd := Finset.sum_range_add_sum_Ico d hKc
              rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
              omega
            have hsplit_sv := Finset.sum_range_add_sum_Ico vf hKc
            rw [hvf_sum, htail_eq] at hsplit_sv
            have hDKm : D K.card ≤ D m := by
              have hadd := Finset.sum_range_add_sum_Ico d hKc
              rw [hsum_d K.card hKc, hsum_d m le_rfl] at hadd
              omega
            have hFK3 := hF_L3 K.card
            have hDa := hD_add K.card hKc
            have hDm_exp : D m = r₂ * w₂ + (r₂ + r₃) * c₃ := by
              rw [hD_m]; ring
            rw [hfilt_ex]
            dsimp only [Sv, m, c₂] at hsplit_sv hFK3 hKc hDm_exp hDKm ⊢
            zify [hKc, hDKm] at hpref_add hsplit_sv hFK3 hDa hDm_exp hKbig ⊢
            have hpos : (0 : ℤ) ≤ (c₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - K.card) :=
              mul_nonneg (by omega) (by omega)
            have hid : ((r₁ : ℤ) * w₁ + K.card * w₂ + (c₃ + w₂ + w₁ - K.card) * r₁ +
                (r₂ * w₂ + (r₂ + r₃) * c₃)) -
                (r₁ * (w₁ + w₂) + r₂ * w₂ + ((K.card * (c₃ + w₂) + r₁ * w₁) - K.card * r₁)) =
                (c₃ : ℤ) * ((r₁ : ℤ) + r₂ + r₃ - K.card) := by ring
            linarith
  -- Lemma 4: ∑ (v t - Uy t) ≤ r₁ * (w₁ + w₂)
  have hv_le_Uy_ex : ∑ t : Fin m, (v t - Uy t) ≤ r₁ * (w₁ + w₂) := by
    -- Helper: ∑ (v t - Uy t) ≤ r₁ * (w₁ + w₂) ↔ r₂ * w₂ ≤ ∑ min (v t) (Uy t)
    have hmin_add : ∑ t : Fin m, (v t - Uy t) + ∑ t : Fin m, min (v t) (Uy t) = Sv := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, (v t - Uy t) + min (v t) (Uy t) = v t := fun t => by omega
      rw [Finset.sum_congr rfl fun t _ => this t, hv_sum]
    by_cases hr2w2 : r₂ ≤ w₂
    · set E := Finset.univ.filter (fun t : Fin m => Uy t < v t)
      have hEfilt : ∑ t : Fin m, (v t - Uy t) = ∑ t ∈ E, (v t - Uy t) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega
      by_cases hEsmall : E.card ≤ w₁ + w₂
      · rw [hEfilt]
        calc
          ∑ t ∈ E, (v t - Uy t) ≤ ∑ _t ∈ E, r₁ := Finset.sum_le_sum fun t _ => by
            have := le_trans (hv_box t).2 (min_le_right _ _); omega
          _ = E.card * r₁ := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (w₁ + w₂) * r₁ := Nat.mul_le_mul_right r₁ hEsmall
          _ = r₁ * (w₁ + w₂) := mul_comm _ _
      · -- |E^c| ≤ c₃, and ∑ Uy ≥ r₂ * c₂ = r₂ * w₂ + r₂ * c₃
        set Ec := Finset.univ.filter (fun t : Fin m => ¬ Uy t < v t)
        have hcard_sum : E.card + Ec.card = m := by
          have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
            (fun t => Uy t < v t) (fun _ => (1 : ℕ))
          simpa [E, Ec] using h1
        have hEc_le : Ec.card ≤ c₃ := by dsimp only [m] at hcard_sum; omega
        have hUy_loss : ∑ t : Fin m, Uy t ≤ ∑ t : Fin m, min (v t) (Uy t) + Ec.card * r₂ := by
          have h1 : ∑ t : Fin m, Uy t = ∑ t : Fin m, (min (v t) (Uy t) + (Uy t - v t)) :=
            Finset.sum_congr rfl fun t _ => by omega
          rw [h1, Finset.sum_add_distrib]
          have h2 : ∑ t : Fin m, (Uy t - v t) = ∑ t ∈ Ec, (Uy t - v t) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
            simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega
          have h3 : ∑ t ∈ Ec, (Uy t - v t) ≤ Ec.card * r₂ := by
            calc
              ∑ t ∈ Ec, (Uy t - v t) ≤ ∑ _t ∈ Ec, r₂ := Finset.sum_le_sum fun t _ => by
                have := hUy_le_r2 t; omega
              _ = Ec.card * r₂ := by rw [Finset.sum_const, smul_eq_mul]
          omega
        have hUy_big := hsum_Uy_ge_r2c2 hr2w2
        have hEc_r2 : Ec.card * r₂ ≤ c₃ * r₂ := Nat.mul_le_mul_right r₂ hEc_le
        have hr2c2_eq : r₂ * c₂ = r₂ * w₂ + c₃ * r₂ := by dsimp only [c₂]; ring
        dsimp only [Sv] at hmin_add; omega
    · -- w₂ < r₂, so Uy t = min w₂ (d t)
      have hw2_lt_r2 : w₂ < r₂ := by omega
      rcases hv_w2_dich with hv_le_max | hv_ge_min
      · -- Subcase 2b: ∀ t, v t ≤ max (Lv t) w₂
        set K := (Finset.range m).filter (fun t => w₂ ≤ d t)
        have hKe : K = Finset.range K.card :=
          filter_range_eq_range_card _ fun u t hut htm hPt => by
            have := hd_anti_le u t (by omega) htm; omega
        have hKc : K.card ≤ m := by
          have : K.card ≤ (Finset.range m).card := Finset.card_le_card (Finset.filter_subset _ _)
          simpa using this
        -- First prove c₃ ≤ K.card via the 6-cut check at c₃
        have hc3_le_K : c₃ ≤ K.card :=
          lemma4_c3_le_K r₁ r₂ r₃ c₃ w₂ w₁ hr₁ hr₂ hr₃ hc₃ hw₂ hw₁ hRC hw2_lt_r2
            F D d hF hD_add hD_mono hd_def hd_anti_le
        -- Split by j = |{t < K.card | c₂ < r₁ + d t}|
        set J := (Finset.range K.card).filter (fun t => c₂ < r₁ + d t)
        have hJe : J = Finset.range J.card :=
          filter_range_eq_range_card _ fun u t hut htk hPt => by
            have := hd_anti_le u t (by omega) (by omega); omega
        have hJc : J.card ≤ K.card := by
          have : J.card ≤ (Finset.range K.card).card := Finset.card_le_card (Finset.filter_subset _ _)
          simpa using this
        by_cases hJ0 : J.card = 0
        · -- j = 0: for t < K.card, v t ≤ w₂ = Uy t; for t ≥ K.card, v t - Uy t ≤ r₁
          let ex : ℕ → ℕ := fun t => if ht : t < m then v ⟨t, ht⟩ - Uy ⟨t, ht⟩ else 0
          have hsum_ex : ∑ t : Fin m, (v t - Uy t) = ∑ t ∈ Finset.range m, ex t := by
            rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun t _ => by simp [ex, t.isLt]
          rw [hsum_ex, ← Finset.sum_range_add_sum_Ico ex hKc]
          have hleft0 : ∑ t ∈ Finset.range K.card, ex t = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have htk : t < K.card := Finset.mem_range.mp ht
            have htm : t < m := lt_of_lt_of_le htk hKc
            have hnotJ : t ∉ J := by rw [hJe, hJ0]; simp
            simp only [J, Finset.mem_filter, Finset.mem_range] at hnotJ
            push Not at hnotJ
            have hle_c2 : r₁ + d t ≤ c₂ := hnotJ htk
            have hmemK : t ∈ K := by rwa [hKe]
            have hdt_ge : w₂ ≤ d t := (Finset.mem_filter.mp hmemK).2
            have hvle := hv_le_max ⟨t, htm⟩
            dsimp only [ex, Lv, Uy, c₂] at hvle hle_c2 ⊢
            rw [dif_pos htm]; omega
          have hright : ∑ t ∈ Finset.Ico K.card m, ex t ≤ (m - K.card) * r₁ := by
            calc
              ∑ t ∈ Finset.Ico K.card m, ex t ≤ ∑ _t ∈ Finset.Ico K.card m, r₁ := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htm : t < m := (Finset.mem_Ico.mp ht).2
                have hvle := le_trans (hv_box ⟨t, htm⟩).2 (min_le_right _ _)
                dsimp only [ex]; rw [dif_pos htm]; omega
              _ = (m - K.card) * r₁ := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          have hmk_le : m - K.card ≤ w₁ + w₂ := by dsimp only [m]; omega
          have hmul : (m - K.card) * r₁ ≤ r₁ * (w₁ + w₂) := by
            rw [mul_comm r₁]; exact Nat.mul_le_mul_right r₁ hmk_le
          omega
        · -- j ≥ 1: prove r₂ * w₂ ≤ ∑ min (Lv t) (Uy t) ≤ ∑ min (v t) (Uy t)
          have hmin_ge_Lv : ∑ t : Fin m, min (Lv t) (Uy t) ≤ ∑ t : Fin m, min (v t) (Uy t) :=
            Finset.sum_le_sum fun t _ => min_le_min_right (Uy t) (hv_box t).1
          suffices hLv_min_ge : r₂ * w₂ ≤ ∑ t : Fin m, min (Lv t) (Uy t) by
            dsimp only [Sv] at hmin_add; omega
          by_cases hr1c3 : c₃ ≤ r₁
          · have hall : ∀ t : Fin m, Uy t ≤ Lv t := fun t => by
              have := hUy_le_d t; dsimp only [Lv]; omega
            have heq : ∑ t : Fin m, min (Lv t) (Uy t) = ∑ t : Fin m, Uy t :=
              Finset.sum_congr rfl fun t _ => min_eq_right (hall t)
            rw [heq]; exact hsum_Uy_ge
          · by_cases hJr2 : r₂ ≤ J.card
            · let mf : ℕ → ℕ := fun t => if ht : t < m then min (Lv ⟨t, ht⟩) (Uy ⟨t, ht⟩) else 0
              have hsum_mf : ∑ t : Fin m, min (Lv t) (Uy t) = ∑ t ∈ Finset.range m, mf t := by
                rw [← Fin.sum_univ_eq_sum_range]
                exact Finset.sum_congr rfl fun t _ => by simp [mf, t.isLt]
              have hJm : J.card ≤ m := le_trans hJc hKc
              rw [hsum_mf, ← Finset.sum_range_add_sum_Ico mf hJm]
              have hpref : ∑ t ∈ Finset.range J.card, mf t = J.card * w₂ := by
                have hcongr : ∀ t ∈ Finset.range J.card, mf t = w₂ := fun t ht => by
                  have htJ : t ∈ J := by rwa [hJe]
                  have htk : t < K.card := Finset.mem_range.mp (Finset.mem_filter.mp htJ).1
                  have hgt : c₂ < r₁ + d t := (Finset.mem_filter.mp htJ).2
                  have htK : t ∈ K := by rw [hKe, Finset.mem_range]; exact htk
                  have hdw : w₂ ≤ d t := (Finset.mem_filter.mp htK).2
                  have htm : t < m := lt_of_lt_of_le htk hKc
                  dsimp only [mf, Lv, Uy, c₂] at hgt ⊢
                  rw [dif_pos htm]; omega
                rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
              have : r₂ * w₂ ≤ J.card * w₂ := Nat.mul_le_mul_right w₂ hJr2
              omega
            · -- Core subcase: r₁ < c₃, 1 ≤ J.card < r₂, w₂ < r₂
              set P := (Finset.range m).filter (fun t => c₃ < r₁ + d t)
              have hPe : P = Finset.range P.card :=
                filter_range_eq_range_card _ fun u t hut htm hPt => by
                  have := hd_anti_le u t (by omega) htm; omega
              have hPc : P.card ≤ m := by
                have : P.card ≤ (Finset.range m).card := Finset.card_le_card (Finset.filter_subset _ _)
                simpa using this
              have hJP : J.card ≤ P.card := by
                have hsub : J ⊆ P := by
                  intro t ht
                  have htk := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
                  have hgt := (Finset.mem_filter.mp ht).2
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (lt_of_lt_of_le htk hKc), by dsimp only [c₂] at hgt; omega⟩
                exact Finset.card_le_card hsub
              let mf : ℕ → ℕ := fun t => if ht : t < m then min (Lv ⟨t, ht⟩) (Uy ⟨t, ht⟩) else 0
              have hsum_mf : ∑ t : Fin m, min (Lv t) (Uy t) = ∑ t ∈ Finset.range m, mf t := by
                rw [← Fin.sum_univ_eq_sum_range]
                exact Finset.sum_congr rfl fun t _ => by simp [mf, t.isLt]
              have hSmin_ge : J.card * w₂ + ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t - c₃) ≤
                  ∑ t : Fin m, min (Lv t) (Uy t) := by
                rw [hsum_mf, ← Finset.sum_range_add_sum_Ico mf hPc,
                  ← Finset.sum_range_add_sum_Ico mf hJP]
                have h1 : ∑ t ∈ Finset.range J.card, mf t = J.card * w₂ := by
                  have hcongr : ∀ t ∈ Finset.range J.card, mf t = w₂ := fun t ht => by
                    have htJ : t ∈ J := by rwa [hJe]
                    have htk := Finset.mem_range.mp (Finset.mem_filter.mp htJ).1
                    have hgt := (Finset.mem_filter.mp htJ).2
                    have htK : t ∈ K := by rw [hKe, Finset.mem_range]; exact htk
                    have hdw := (Finset.mem_filter.mp htK).2
                    have htm : t < m := lt_of_lt_of_le htk hKc
                    dsimp only [mf, Lv, Uy, c₂] at hgt ⊢
                    rw [dif_pos htm]; omega
                  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
                have h2 : ∑ t ∈ Finset.Ico J.card P.card, mf t =
                    ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t - c₃) := by
                  refine Finset.sum_congr rfl fun t ht => ?_
                  have hmem := Finset.mem_Ico.mp ht
                  have htm : t < m := lt_of_lt_of_le hmem.2 hPc
                  dsimp only [mf, Lv, Uy]
                  rw [dif_pos htm]
                  by_cases htk : t < K.card
                  · have hnotJ : t ∉ J := by rw [hJe, Finset.mem_range]; omega
                    simp only [J, Finset.mem_filter, Finset.mem_range] at hnotJ
                    push Not at hnotJ
                    have hle_c2 : r₁ + d t ≤ c₂ := hnotJ htk
                    have htK : t ∈ K := by rw [hKe, Finset.mem_range]; exact htk
                    have hdw := (Finset.mem_filter.mp htK).2
                    dsimp only [c₂] at hle_c2; omega
                  · have hnotK : t ∉ K := by rw [hKe, Finset.mem_range]; omega
                    simp only [K, Finset.mem_filter, Finset.mem_range] at hnotK
                    push Not at hnotK
                    have hltw : d t < w₂ := hnotK htm
                    omega
                rw [h1, h2]; omega
              -- Eliminate ℕ subtraction via exact telescoping identity:
              -- (J.card * w₂ + ∑_{J..P} (r₁ + d t - c₃)) + P.card * c₃ + F J.card = F P.card + J.card * c₂
              have htele :
                  (J.card * w₂ + ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t - c₃)) +
                    P.card * c₃ + F J.card = F P.card + J.card * c₂ := by
                have hadd_c3 : ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t - c₃) +
                    (P.card - J.card) * c₃ = ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t) := by
                  have hterm : ∑ t ∈ Finset.Ico J.card P.card, ((r₁ + d t - c₃) + c₃) =
                      ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t) := by
                    refine Finset.sum_congr rfl fun t ht => ?_
                    have htP : t ∈ P := by rw [hPe, Finset.mem_range]; exact (Finset.mem_Ico.mp ht).2
                    have hgt := (Finset.mem_filter.mp htP).2
                    omega
                  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hterm
                  exact hterm
                have hsum_Ico : F J.card + ∑ t ∈ Finset.Ico J.card P.card, (r₁ + d t) = F P.card := by
                  rw [← hsum_r1d J.card (le_trans hJP hPc), ← hsum_r1d P.card hPc,
                    Finset.sum_range_add_sum_Ico _ hJP]
                have hmul1 : (P.card - J.card) * c₃ + J.card * c₃ = P.card * c₃ := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hJP]
                have hmul2 : J.card * c₂ = J.card * c₃ + J.card * w₂ := by dsimp only [c₂]; ring
                omega
              -- Optimality of P.card for F q - q * c₃ at q = r₂ + r₃
              let q : ℕ := r₂ + r₃
              have hqm : q ≤ m := by dsimp only [q]; omega
              have hP_opt : F q + P.card * c₃ ≤ F P.card + q * c₃ := by
                by_cases hqP : q ≤ P.card
                · have hsum_ge : (P.card - q) * c₃ ≤ ∑ t ∈ Finset.Ico q P.card, (r₁ + d t) := by
                    calc
                      (P.card - q) * c₃ = ∑ _t ∈ Finset.Ico q P.card, c₃ := by
                        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
                      _ ≤ ∑ t ∈ Finset.Ico q P.card, (r₁ + d t) := by
                        refine Finset.sum_le_sum fun t ht => ?_
                        have htP : t ∈ P := by
                          rw [hPe, Finset.mem_range]; exact (Finset.mem_Ico.mp ht).2
                        have hgt := (Finset.mem_filter.mp htP).2
                        omega
                  have hsplit := Finset.sum_range_add_sum_Ico (fun t => r₁ + d t) hqP
                  rw [hsum_r1d q hqm, hsum_r1d P.card hPc] at hsplit
                  have hmul : (P.card - q) * c₃ + q * c₃ = P.card * c₃ := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hqP]
                  omega
                · have hPq : P.card ≤ q := by omega
                  have hsum_le : ∑ t ∈ Finset.Ico P.card q, (r₁ + d t) ≤ (q - P.card) * c₃ := by
                    calc
                      ∑ t ∈ Finset.Ico P.card q, (r₁ + d t) ≤ ∑ _t ∈ Finset.Ico P.card q, c₃ := by
                        refine Finset.sum_le_sum fun t ht => ?_
                        have hmem := Finset.mem_Ico.mp ht
                        have hnotP : t ∉ P := by rw [hPe, Finset.mem_range]; omega
                        simp only [P, Finset.mem_filter, Finset.mem_range] at hnotP
                        push Not at hnotP
                        exact hnotP (lt_of_lt_of_le hmem.2 hqm)
                      _ = (q - P.card) * c₃ := by
                        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
                  have hsplit := Finset.sum_range_add_sum_Ico (fun t => r₁ + d t) hPq
                  rw [hsum_r1d P.card hPc, hsum_r1d q hqm] at hsplit
                  have hmul : (q - P.card) * c₃ + P.card * c₃ = q * c₃ := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hPq]
                  omega
              -- 6-cut check at q = r₂ + r₃: r₂ * w₂ + F J.card + q * c₃ ≤ F q + J.card * c₂
              have hFq_ge : r₂ * w₂ + F J.card + q * c₃ ≤ F q + J.card * c₂ := by
                have h0J : 0 ∈ J := by rw [hJe, Finset.mem_range]; omega
                have hR_gt_c2 : c₃ + w₂ < r₁ + r₂ + r₃ := by
                  have hgt := (Finset.mem_filter.mp h0J).2
                  have h0 := hd_le_r2r3 0 (by omega)
                  dsimp only [c₂] at hgt; omega
                exact lemma4_Fq_ge r₁ r₂ r₃ c₃ w₂ w₁ J.card hr₁ hr₂ hr₃ hc₃ hw₂ hw₁
                  hw2_lt_r2 (by omega) hR_gt_c2 F hF
              omega
      · -- Subcase 2a: ∀ t, min (Uv t) w₂ ≤ v t, so Uy t ≤ v t for all t
        have hall : ∀ t : Fin m, Uy t ≤ v t := fun t =>
          le_trans (le_min (hUy_le_Uv t) (hUy_le_w2 t)) (hv_ge_min t)
        have heq : ∑ t : Fin m, min (v t) (Uy t) = ∑ t : Fin m, Uy t :=
          Finset.sum_congr rfl fun t _ => min_eq_right (hall t)
        have := hsum_Uy_ge
        dsimp only [Sv] at hmin_add; omega
  exact ⟨v, hv_box, hv_sum, hv_le_r1_ex, hv_le_w2_ex, hv_le_Uy_ex⟩

private theorem exists_3step_allocation
    (r₁ r₂ r₃ c₃ w₂ w₁ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (hw₁ : 1 ≤ w₁)
    (hRC : r₁ + r₂ + r₃ ≤ c₃ + w₂ + w₁)
    (F : ℕ → ℕ)
    (hF : ∀ k, F k =
      min (k * min (r₁ + r₂ + r₃) (min (r₁ + r₂ + c₃) (r₁ + (c₃ + w₂))))
        (min (k * r₁ + r₂ * (c₃ + w₂) + r₃ * c₃)
          (min (k * (r₁ + r₂) + r₃ * c₃)
            (min (k * (c₃ + w₂) + r₁ * w₁)
              (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
                (k * (r₁ + c₃) + r₂ * w₂)))))) :
    let m := c₃ + w₂ + w₁
    ∃ (d : ℕ → ℕ) (x₁ y₁ z₁ y₂ z₂ z₃ : Fin m → ℕ),
      (∀ n, n ≤ m → ∑ t ∈ Finset.range n, (r₁ + d t) = F n) ∧
      (∀ t : Fin m, x₁ t + y₁ t + z₁ t = r₁) ∧
      (∀ t : Fin m, y₂ t + z₂ t ≤ r₂) ∧
      (∀ t : Fin m, z₃ t ≤ r₃) ∧
      (∀ t : Fin m, y₂ t + z₂ t + z₃ t = d t.val) ∧
      (∀ t : Fin m, x₁ t ≤ w₁) ∧
      (∀ t : Fin m, y₁ t + y₂ t ≤ w₂) ∧
      (∀ t : Fin m, z₁ t + z₂ t + z₃ t ≤ c₃) ∧
      (∑ t : Fin m, x₁ t = r₁ * w₁) ∧
      (∑ t : Fin m, y₁ t = r₁ * w₂) ∧
      (∑ t : Fin m, z₁ t = r₁ * c₃) ∧
      (∑ t : Fin m, y₂ t = r₂ * w₂) ∧
      (∑ t : Fin m, z₂ t = r₂ * c₃) ∧
      (∑ t : Fin m, z₃ t = r₃ * c₃) := by
  classical
  let c₂ : ℕ := c₃ + w₂
  let m : ℕ := c₃ + w₂ + w₁
  obtain ⟨D, d, hD_add, hD_mono, hd_def, hd_anti_le, hd_le_pmax, hsum_d, hsum_r1d,
      hD_m, hcut_excess_L2, hcut_excess_L3, hcut_excess_L4, hcut_excess_L5⟩ :=
    cut_env_props r₁ r₂ r₃ c₃ w₂ w₁ hr₁ hr₂ hr₃ hc₃ hw₂ hw₁ hRC F hF
  have hd_le_r2r3 : ∀ t, t < m → d t ≤ r₂ + r₃ := fun t ht => by
    have := le_trans (hd_le_pmax t ht) (min_le_left _ _); omega
  have hsum_d_fin : ∑ t : Fin m, d t.val = r₂ * c₂ + r₃ * c₃ := by
    rw [Fin.sum_univ_eq_sum_range d m, hsum_d m le_rfl, hD_m]
  let Lv : Fin m → ℕ := fun t => r₁ + d t.val - c₃
  let Uy : Fin m → ℕ := fun t => min r₂ (min w₂ (d t.val))
  let Uv : Fin m → ℕ := fun t => min (w₁ + w₂) (r₁ + Uy t)
  let Sv : ℕ := r₁ * (w₁ + w₂) + r₂ * w₂
  have hUy_le_r2 : ∀ t : Fin m, Uy t ≤ r₂ := fun t => min_le_left _ _
  have hUy_le_w2 : ∀ t : Fin m, Uy t ≤ w₂ := fun t => le_trans (min_le_right _ _) (min_le_left _ _)
  have hUy_le_d : ∀ t : Fin m, Uy t ≤ d t.val := fun t => le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨v, hv_box, hv_sum, hv_le_r1_ex, hv_le_w2_ex, hv_le_Uy_ex⟩ :=
    exists_v_stage1 r₁ r₂ r₃ c₃ w₂ w₁ hr₁ hr₂ hr₃ hc₃ hw₂ hw₁ hRC F D d hF
      hD_add hD_mono hd_def hd_anti_le hd_le_pmax hsum_d hsum_r1d hD_m
      hcut_excess_L2 hcut_excess_L3 hcut_excess_L4 hcut_excess_L5
  -- Stage 2: construct u (= x₁ + y₁) and y₂ = v - u
  let Lu : Fin m → ℕ := fun t => v t - Uy t
  let Uu : Fin m → ℕ := fun t => min r₁ (v t)
  have hLu_le_Uu : ∀ t : Fin m, Lu t ≤ Uu t := fun t => by
    have hvle := le_trans (hv_box t).2 (min_le_right _ _)
    dsimp only [Lu, Uu, Uy] at hvle ⊢; omega
  have hUu_ge : r₁ * (w₁ + w₂) ≤ ∑ t : Fin m, Uu t := by
    have hadd : ∑ t : Fin m, Uu t + ∑ t : Fin m, (v t - r₁) = Sv := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, Uu t + (v t - r₁) = v t := fun t => by dsimp only [Uu]; omega
      rw [Finset.sum_congr rfl fun t _ => this t, hv_sum]
    dsimp only [Sv, m] at hadd ⊢; omega
  obtain ⟨u, hu_box, hu_sum⟩ :=
    exists_top_up_between Lu Uu (r₁ * (w₁ + w₂)) hLu_le_Uu hv_le_Uy_ex hUu_ge
  let y₂ : Fin m → ℕ := fun t => v t - u t
  have hu_add_y2 : ∀ t : Fin m, u t + y₂ t = v t := fun t => by
    have := le_trans (hu_box t).2 (min_le_right _ _)
    dsimp only [y₂]; omega
  have hy2_le_Uy : ∀ t : Fin m, y₂ t ≤ Uy t := fun t => by
    have := (hu_box t).1; dsimp only [Lu, y₂] at this ⊢; omega
  have hu_le_r1 : ∀ t : Fin m, u t ≤ r₁ := fun t => le_trans (hu_box t).2 (min_le_left _ _)
  have hu_le_w1w2 : ∀ t : Fin m, u t ≤ w₁ + w₂ := fun t =>
    le_trans (le_trans (hu_box t).2 (min_le_right _ _)) (le_trans (hv_box t).2 (min_le_left _ _))
  have hy2_sum : ∑ t : Fin m, y₂ t = r₂ * w₂ := by
    have hadd : ∑ t : Fin m, u t + ∑ t : Fin m, y₂ t = Sv := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ => hu_add_y2 t, hv_sum]
    rw [hu_sum] at hadd; dsimp only [Sv] at hadd; omega
  -- Lemma 5: ∑ (u t - w₁) ≤ r₁ * w₂ (one-line via sum_sub_le_of_cap)
  have hu_w1_ex : ∑ t : Fin m, (u t - w₁) ≤ r₁ * w₂ :=
    sum_sub_le_of_cap u hu_le_w1w2 hu_sum
  -- Stage 3: construct x₁, y₁ = u - x₁, z₁ = r₁ - u
  let Lx₁ : Fin m → ℕ := fun t => v t - w₂
  let Ux₁ : Fin m → ℕ := fun t => min (u t) w₁
  have hLx1_le_Ux1 : ∀ t : Fin m, Lx₁ t ≤ Ux₁ t := fun t => by
    have h1 := hu_add_y2 t
    have h2 := le_trans (hy2_le_Uy t) (hUy_le_w2 t)
    have h3 := le_trans (hv_box t).2 (min_le_left _ _)
    dsimp only [Lx₁, Ux₁]; omega
  have hUx1_ge : r₁ * w₁ ≤ ∑ t : Fin m, Ux₁ t := by
    have hadd : ∑ t : Fin m, Ux₁ t + ∑ t : Fin m, (u t - w₁) = r₁ * (w₁ + w₂) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, Ux₁ t + (u t - w₁) = u t := fun t => by dsimp only [Ux₁]; omega
      rw [Finset.sum_congr rfl fun t _ => this t, hu_sum]
    have hmul : r₁ * (w₁ + w₂) = r₁ * w₁ + r₁ * w₂ := Nat.mul_add r₁ w₁ w₂
    omega
  obtain ⟨x₁, hx1_box, hx1_sum⟩ :=
    exists_top_up_between Lx₁ Ux₁ (r₁ * w₁) hLx1_le_Ux1 hv_le_w2_ex hUx1_ge
  let y₁ : Fin m → ℕ := fun t => u t - x₁ t
  let z₁ : Fin m → ℕ := fun t => r₁ - u t
  -- Stage 4: construct z₃ and z₂ = d - y₂ - z₃ (I1 via sum_sub_le_of_cap)
  let rem_d : Fin m → ℕ := fun t => d t.val - y₂ t
  have hrem_d_le : ∀ t : Fin m, rem_d t ≤ r₃ + r₂ := fun t => by
    have := hd_le_r2r3 t.val t.isLt; dsimp only [rem_d]; omega
  have hrem_d_sum : ∑ t : Fin m, rem_d t = c₃ * (r₃ + r₂) := by
    have hadd : ∑ t : Fin m, rem_d t + ∑ t : Fin m, y₂ t = ∑ t : Fin m, d t.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have := le_trans (hy2_le_Uy t) (hUy_le_d t)
      dsimp only [rem_d]; omega
    rw [hy2_sum, hsum_d_fin] at hadd
    have hid : r₂ * c₂ + r₃ * c₃ = c₃ * (r₃ + r₂) + r₂ * w₂ := by dsimp only [c₂]; ring
    omega
  have hI1 : ∑ t : Fin m, (rem_d t - r₃) ≤ c₃ * r₂ :=
    sum_sub_le_of_cap rem_d hrem_d_le hrem_d_sum
  let Lz₃ : Fin m → ℕ := fun t => d t.val - r₂
  let Uz₃ : Fin m → ℕ := fun t => min r₃ (rem_d t)
  have hLz3_le_Uz3 : ∀ t : Fin m, Lz₃ t ≤ Uz₃ t := fun t => by
    have h1 := hd_le_r2r3 t.val t.isLt
    have h2 := le_trans (hy2_le_Uy t) (hUy_le_r2 t)
    dsimp only [Lz₃, Uz₃, rem_d]; omega
  have hUz3_ge : r₃ * c₃ ≤ ∑ t : Fin m, Uz₃ t := by
    have hadd : ∑ t : Fin m, Uz₃ t + ∑ t : Fin m, (rem_d t - r₃) = c₃ * (r₃ + r₂) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, Uz₃ t + (rem_d t - r₃) = rem_d t := fun t => by dsimp only [Uz₃]; omega
      rw [Finset.sum_congr rfl fun t _ => this t, hrem_d_sum]
    have hmul : c₃ * (r₃ + r₂) = r₃ * c₃ + c₃ * r₂ := by ring
    omega
  obtain ⟨z₃, hz3_box, hz3_sum⟩ :=
    exists_top_up_between Lz₃ Uz₃ (r₃ * c₃) hLz3_le_Uz3 hcut_excess_L2 hUz3_ge
  let z₂ : Fin m → ℕ := fun t => rem_d t - z₃ t
  -- Verify all 14 conclusions
  refine ⟨d, x₁, y₁, z₁, y₂, z₂, z₃, hsum_r1d, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hx1_sum, ?_, ?_, hy2_sum, ?_, hz3_sum⟩
  · intro t
    have h1 := le_trans (hx1_box t).2 (min_le_left _ _)
    have h2 := hu_le_r1 t
    dsimp only [y₁, z₁]; omega
  · intro t
    have h1 := (hz3_box t).1
    have h2 := le_trans (hz3_box t).2 (min_le_right _ _)
    have h3 := le_trans (hy2_le_Uy t) (hUy_le_d t)
    dsimp only [Lz₃, z₂, rem_d] at h1 h2 ⊢; omega
  · intro t; exact le_trans (hz3_box t).2 (min_le_left _ _)
  · intro t
    have h1 := le_trans (hz3_box t).2 (min_le_right _ _)
    have h2 := le_trans (hy2_le_Uy t) (hUy_le_d t)
    dsimp only [z₂, rem_d] at h1 ⊢; omega
  · intro t; exact le_trans (hx1_box t).2 (min_le_right _ _)
  · intro t
    have h1 := (hx1_box t).1
    have h2 := le_trans (hx1_box t).2 (min_le_left _ _)
    have h3 := hu_add_y2 t
    dsimp only [Lx₁, y₁] at h1 ⊢; omega
  · intro t
    have h1 := (hv_box t).1
    have h2 := hu_add_y2 t
    have h3 := hu_le_r1 t
    have h4 := le_trans (hz3_box t).2 (min_le_right _ _)
    have h5 := le_trans (hy2_le_Uy t) (hUy_le_d t)
    dsimp only [Lv, z₁, z₂, rem_d] at h1 h4 ⊢; omega
  · have hadd : ∑ t : Fin m, x₁ t + ∑ t : Fin m, y₁ t = r₁ * (w₁ + w₂) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, x₁ t + y₁ t = u t := fun t => by
        have := le_trans (hx1_box t).2 (min_le_left _ _); dsimp only [y₁]; omega
      rw [Finset.sum_congr rfl fun t _ => this t, hu_sum]
    rw [hx1_sum] at hadd; have hmul : r₁ * (w₁ + w₂) = r₁ * w₁ + r₁ * w₂ := Nat.mul_add _ _ _
    dsimp only [m] at hadd ⊢; omega
  · have hadd : ∑ t : Fin m, u t + ∑ t : Fin m, z₁ t = m * r₁ := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, u t + z₁ t = r₁ := fun t => by
        have := hu_le_r1 t; dsimp only [z₁]; omega
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hu_sum] at hadd
    have hmul : m * r₁ = r₁ * (w₁ + w₂) + r₁ * c₃ := by dsimp only [m]; ring
    dsimp only [m] at hadd hmul ⊢; omega
  · have hadd : ∑ t : Fin m, z₂ t + ∑ t : Fin m, z₃ t = c₃ * (r₃ + r₂) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin m, z₂ t + z₃ t = rem_d t := fun t => by
        have := le_trans (hz3_box t).2 (min_le_right _ _); dsimp only [z₂]; omega
      rw [Finset.sum_congr rfl fun t _ => this t, hrem_d_sum]
    rw [hz3_sum] at hadd
    have hmul : c₃ * (r₃ + r₂) = r₂ * c₃ + r₃ * c₃ := by ring
    dsimp only [m] at hadd ⊢; omega

/- ### 4. Realizing any 6-block allocation as a CDS-coloring of a normalized 3-step diagram -/

private theorem cdsColorable_of_3step_le (μ : YoungDiagram)
    (r₁ r₂ r₃ c₃ w₂ w₁ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hw₂ : 1 ≤ w₂) (hw₁ : 1 ≤ w₁)
    (hRC : r₁ + r₂ + r₃ ≤ c₃ + w₂ + w₁)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₃ + w₂ + w₁) ∨
      (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₃ + w₂) ∨
      (r₁ + r₂ ≤ p.1 ∧ p.1 < r₁ + r₂ + r₃ ∧ p.2 < c₃)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let R₁₂ : ℕ := r₁ + r₂
  let R : ℕ := r₁ + r₂ + r₃
  let c₂ : ℕ := c₃ + w₂
  let m : ℕ := c₃ + w₂ + w₁
  let F : ℕ → ℕ := fun k =>
    min (k * min R (min (R₁₂ + c₃) (r₁ + c₂)))
      (min (k * r₁ + r₂ * c₂ + r₃ * c₃)
        (min (k * R₁₂ + r₃ * c₃)
          (min (k * c₂ + r₁ * w₁)
            (min (k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂)
              (k * (r₁ + c₃) + r₂ * w₂)))))
  obtain ⟨d, x₁, y₁, z₁, y₂, z₂, z₃, hsum_r1d,
      hband1, hband2, hband3, hdt_eq,
      hcap1, hcap2, hcap3,
      hsx1, hsy1, hsz1, hsy2, hsz2, hsz3⟩ :=
    exists_3step_allocation r₁ r₂ r₃ c₃ w₂ w₁ hr₁ hr₂ hr₃ hc₃ hw₂ hw₁ hRC F (fun _ => rfl)
  -- Band I₁ (height r₁): 3-way partition into Strip 1 (w₁), Strip 2 (w₂), Strip 3 (c₃)
  obtain ⟨B1_1, B1_2, B1_3, hB1_sum1, hB1_r1, hB1_r2, hB1_r3, hB1_c1, hB1_c2, hB1_c3⟩ :=
    exists_three_way_band (by omega : 0 < w₁) (by omega : 0 < w₂) (by omega : 0 < c₃)
      (by dsimp only [m]; omega : w₁ + w₂ + c₃ = m)
      x₁ y₁ z₁ hband1 (by rw [hsx1, mul_comm]) (by rw [hsy1, mul_comm]) (by rw [hsz1, mul_comm])
  -- Band I₂ (height r₂): 3-way partition into Empty (w₁), Strip 2 (w₂), Strip 3 (c₃)
  let e₂ : Fin m → ℕ := fun t => r₂ - (y₂ t + z₂ t)
  have he2_row : ∀ t : Fin m, e₂ t + y₂ t + z₂ t = r₂ := fun t => by
    have := hband2 t; dsimp only [e₂]; omega
  have he2_sum : ∑ t : Fin m, e₂ t = w₁ * r₂ := by
    have htot : ∑ t : Fin m, (e₂ t + y₂ t + z₂ t) = m * r₂ := by
      simp only [he2_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsy2, hsz2] at htot
    have hm_eq : m * r₂ = w₁ * r₂ + r₂ * w₂ + r₂ * c₃ := by dsimp only [m]; ring
    omega
  obtain ⟨B2_0, B2_2, B2_3, hB2_sum1, _, hB2_r2, hB2_r3, _, hB2_c2, hB2_c3⟩ :=
    exists_three_way_band (by omega : 0 < w₁) (by omega : 0 < w₂) (by omega : 0 < c₃)
      (by dsimp only [m]; omega : w₁ + w₂ + c₃ = m)
      e₂ y₂ z₂ he2_row he2_sum (by rw [hsy2, mul_comm]) (by rw [hsz2, mul_comm])
  -- Band I₃ (height r₃): cyclic weights for z₃
  let z3f : ℕ → ℕ := fun t => if ht : t < m then z₃ ⟨t, ht⟩ else 0
  have hz3f_sum : ∑ t ∈ Finset.range m, z3f t = r₃ * c₃ := by
    rw [← Fin.sum_univ_eq_sum_range]; simpa [z3f] using hsz3
  obtain ⟨W_z3, hW_z3_le, hW_z3_row, hW_z3_col⟩ :=
    exists_cyclic_weight r₃ m c₃ (by omega) z3f hz3f_sum
  -- Dummy weights for Strip 1 (m - r₁ > 0), Strip 2 (m - R₁₂ > 0), Strip 3 (m - R ≥ 0)
  let dum1f : ℕ → ℕ := fun t => if ht : t < m then w₁ - x₁ ⟨t, ht⟩ else 0
  have hdum1_sum : ∑ t ∈ Finset.range m, dum1f t = (m - r₁) * w₁ := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ t : Fin m, (w₁ - x₁ t + x₁ t) = m * w₁ := by
      have heq : ∀ t : Fin m, w₁ - x₁ t + x₁ t = w₁ := fun t => Nat.sub_add_cancel (hcap1 t)
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, hsx1] at h1
    have hmul : (m - r₁) * w₁ + r₁ * w₁ = m * w₁ := by
      have : r₁ ≤ m := by omega
      rw [← Nat.add_mul, Nat.sub_add_cancel this]
    have hcongr : ∑ t : Fin m, dum1f t.val = ∑ t : Fin m, (w₁ - x₁ t) :=
      Finset.sum_congr rfl fun t _ => by simp [dum1f, t.isLt]
    rw [hcongr]; omega
  obtain ⟨W_d1, _, hW_d1_row, hW_d1_col⟩ :=
    exists_cyclic_weight (m - r₁) m w₁ (by omega) dum1f hdum1_sum
  let dum2f : ℕ → ℕ := fun t => if ht : t < m then w₂ - (y₁ ⟨t, ht⟩ + y₂ ⟨t, ht⟩) else 0
  have hdum2_sum : ∑ t ∈ Finset.range m, dum2f t = (m - R₁₂) * w₂ := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ t : Fin m, (w₂ - (y₁ t + y₂ t) + (y₁ t + y₂ t)) = m * w₂ := by
      have heq : ∀ t : Fin m, w₂ - (y₁ t + y₂ t) + (y₁ t + y₂ t) = w₂ :=
        fun t => Nat.sub_add_cancel (hcap2 t)
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsy1, hsy2] at h1
    have hmul : (m - R₁₂) * w₂ + (r₁ * w₂ + r₂ * w₂) = m * w₂ := by
      have hle : R₁₂ ≤ m := by dsimp only [R₁₂]; omega
      calc
        (m - R₁₂) * w₂ + (r₁ * w₂ + r₂ * w₂) = (m - R₁₂) * w₂ + R₁₂ * w₂ := by
          dsimp only [R₁₂]; ring
        _ = (m - R₁₂ + R₁₂) * w₂ := (Nat.add_mul _ _ _).symm
        _ = m * w₂ := by rw [Nat.sub_add_cancel hle]
    have hcongr : ∑ t : Fin m, dum2f t.val = ∑ t : Fin m, (w₂ - (y₁ t + y₂ t)) :=
      Finset.sum_congr rfl fun t _ => by simp [dum2f, t.isLt]
    rw [hcongr]; omega
  obtain ⟨W_d2, _, hW_d2_row, hW_d2_col⟩ :=
    exists_cyclic_weight (m - R₁₂) m w₂ (by dsimp only [R₁₂]; omega) dum2f hdum2_sum
  let dum3f : ℕ → ℕ := fun t => if ht : t < m then c₃ - (z₁ ⟨t, ht⟩ + z₂ ⟨t, ht⟩ + z₃ ⟨t, ht⟩) else 0
  have hdum3_sum : ∑ t ∈ Finset.range m, dum3f t = (m - R) * c₃ := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ t : Fin m, (c₃ - (z₁ t + z₂ t + z₃ t) + (z₁ t + z₂ t + z₃ t)) = m * c₃ := by
      have heq : ∀ t : Fin m, c₃ - (z₁ t + z₂ t + z₃ t) + (z₁ t + z₂ t + z₃ t) = c₃ :=
        fun t => Nat.sub_add_cancel (hcap3 t)
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsz1, hsz2, hsz3] at h1
    have hmul : (m - R) * c₃ + (r₁ * c₃ + r₂ * c₃ + r₃ * c₃) = m * c₃ := by
      have hle : R ≤ m := hRC
      calc
        (m - R) * c₃ + (r₁ * c₃ + r₂ * c₃ + r₃ * c₃) = (m - R) * c₃ + R * c₃ := by
          dsimp only [R]; ring
        _ = (m - R + R) * c₃ := (Nat.add_mul _ _ _).symm
        _ = m * c₃ := by rw [Nat.sub_add_cancel hle]
    have hcongr : ∑ t : Fin m, dum3f t.val = ∑ t : Fin m, (c₃ - (z₁ t + z₂ t + z₃ t)) :=
      Finset.sum_congr rfl fun t _ => by simp [dum3f, t.isLt]
    rw [hcongr]; omega
  have hW_d3_ex : ∃ W_d3 : ℕ → ℕ → ℕ,
      (R < m → ∀ t, ∑ r ∈ Finset.range (m - R), W_d3 t r = dum3f t) ∧
      (∀ r, r < m - R → ∑ t ∈ Finset.range m, W_d3 t r = c₃) := by
    by_cases hRm : R < m
    · obtain ⟨W, _, hr, hc⟩ := exists_cyclic_weight (m - R) m c₃ (by omega) dum3f hdum3_sum
      exact ⟨W, fun _ => hr, hc⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hRm, fun _ hr => by omega⟩
  obtain ⟨W_d3, hW_d3_row, hW_d3_col⟩ := hW_d3_ex
  -- Define the three regular matrices M₁ (w₁-reg), M₂ (w₂-reg), M₃ (c₃-reg)
  let M₁ : Fin m → Fin m → ℕ := fun t r =>
    if hr : r.val < r₁ then B1_1 t ⟨r.val, hr⟩ else W_d1 t.val (r.val - r₁)
  let M₂ : Fin m → Fin m → ℕ := fun t r =>
    if h1 : r.val < r₁ then B1_2 t ⟨r.val, h1⟩
    else if h2 : r.val < R₁₂ then B2_2 t ⟨r.val - r₁, by dsimp only [R₁₂] at h2; omega⟩
    else W_d2 t.val (r.val - R₁₂)
  let M₃ : Fin m → Fin m → ℕ := fun t r =>
    if h1 : r.val < r₁ then B1_3 t ⟨r.val, h1⟩
    else if h2 : r.val < R₁₂ then B2_3 t ⟨r.val - r₁, by dsimp only [R₁₂] at h2; omega⟩
    else if h3 : r.val < R then W_z3 t.val (r.val - R₁₂)
    else W_d3 t.val (r.val - R)
  -- Row-band exclusivity (needed for properness in same row)
  have hM_excl1 : ∀ (t r : Fin m), r.val < r₁ → M₁ t r + M₂ t r + M₃ t r = 1 := by
    intro t r hr
    simp only [M₁, M₂, M₃, hr, ↓reduceDIte]
    exact hB1_sum1 t ⟨r.val, hr⟩
  have hM_excl2 : ∀ (t r : Fin m), ¬ r.val < r₁ → r.val < R₁₂ → M₂ t r + M₃ t r ≤ 1 := by
    intro t r h1 h2
    simp only [M₂, M₃, h1, h2, ↓reduceDIte]
    have := hB2_sum1 t ⟨r.val - r₁, by dsimp only [R₁₂] at h2; omega⟩
    omega
  have hM_excl3 : ∀ (t r : Fin m), ¬ r.val < R₁₂ → r.val < R → M₃ t r ≤ 1 := by
    intro t r h2 h3
    have h1 : ¬ r.val < r₁ := by dsimp only [R₁₂] at h2; omega
    simp only [M₃, h1, h2, h3, ↓reduceDIte]
    exact hW_z3_le t.val (r.val - R₁₂) (by simp only [z3f, t.isLt, ↓reduceDIte]; exact hband3 t)
  -- Partial row sums of M₁, M₂, M₃
  have hM1_top : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₁ t r = x₁ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₁ t r =
        ∑ r : Fin r₁, B1_1 t r := by
      refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin r₁)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ hxy; exact Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) hxy)
      · intro r _
        exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      · intro r hr
        have hlt : r.val < r₁ := (Finset.mem_filter.mp hr).2
        simp [M₁, hlt]
    rw [hbi, hB1_r1 t]
  have hM1_bot : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M₁ t r = w₁ - x₁ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M₁ t r =
        ∑ r ∈ Finset.range (m - r₁), W_d1 t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - r₁) ?_ ?_ ?_ ?_
      · intro r hr; have hge := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy; exact Fin.ext (by omega)
      · intro r hr; have hlt := Finset.mem_range.mp hr
        exact ⟨⟨r₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr; have hge := (Finset.mem_filter.mp hr).2; simp [M₁, hge]
    rw [hbi, hW_d1_row t.val]; simp [dum1f, t.isLt]
  have hM1_row : ∀ t : Fin m, ∑ r : Fin m, M₁ t r = w₁ := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < r₁),
      hM1_top t, hM1_bot t, Nat.add_sub_of_le (hcap1 t)]
  have hM1_col : ∀ r : Fin m, ∑ t : Fin m, M₁ t r = w₁ := by
    intro r
    by_cases h1 : r.val < r₁
    · simp only [M₁, h1, ↓reduceDIte]; exact hB1_c1 ⟨r.val, h1⟩
    · have heq : ∑ t : Fin m, M₁ t r = ∑ t ∈ Finset.range m, W_d1 t (r.val - r₁) := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W_d1 t (r.val - r₁)) m]
        exact Finset.sum_congr rfl fun t _ => by simp [M₁, h1]
      rw [heq]; exact hW_d1_col (r.val - r₁) (by omega)
  have hM2_b1 : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₂ t r = y₁ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₂ t r =
        ∑ r : Fin r₁, B1_2 t r := by
      refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin r₁)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ hxy; exact Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) hxy)
      · intro r _
        exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      · intro r hr; have hlt := (Finset.mem_filter.mp hr).2; simp [M₂, hlt]
    rw [hbi, hB1_r2 t]
  have hM2_b2 : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂), M₂ t r = y₂ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂), M₂ t r =
        ∑ r : Fin r₂, B2_2 t r := by
      refine Finset.sum_bij
        (fun r hr => (⟨r.val - r₁, by have h := (Finset.mem_filter.mp hr).2; dsimp only [R₁₂] at h; omega⟩ : Fin r₂))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        have hv := congrArg Fin.val hxy; dsimp only at hv; exact Fin.ext (by omega)
      · intro r _
        exact ⟨⟨r₁ + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [R₁₂]; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro r hr; have h := (Finset.mem_filter.mp hr).2; simp [M₂, h.1, h.2]
    rw [hbi, hB2_r2 t]
  have hM2_real : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R₁₂), M₂ t r = y₁ t + y₂ t := by
    intro t
    have hpart : Finset.univ.filter (fun r : Fin m => r.val < R₁₂) =
        Finset.univ.filter (fun r : Fin m => r.val < r₁) ∪
          Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [R₁₂]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin m => r.val < r₁))
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂)) :=
      Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    rw [hpart, Finset.sum_union hdisj, hM2_b1 t, hM2_b2 t]
  have hM2_bot : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂), M₂ t r = w₂ - (y₁ t + y₂ t) := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂), M₂ t r =
        ∑ r ∈ Finset.range (m - R₁₂), W_d2 t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - R₁₂) ?_ ?_ ?_ ?_
      · intro r hr; have hge := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy; exact Fin.ext (by omega)
      · intro r hr; have hlt := Finset.mem_range.mp hr
        exact ⟨⟨R₁₂ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have hge := (Finset.mem_filter.mp hr).2
        have h1 : ¬ r.val < r₁ := by dsimp only [R₁₂] at hge; omega
        simp [M₂, h1, hge]
    rw [hbi, hW_d2_row t.val]; simp [dum2f, t.isLt]
  have hM2_row : ∀ t : Fin m, ∑ r : Fin m, M₂ t r = w₂ := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < R₁₂),
      hM2_real t, hM2_bot t, Nat.add_sub_of_le (hcap2 t)]
  have hM2_col : ∀ r : Fin m, ∑ t : Fin m, M₂ t r = w₂ := by
    intro r
    by_cases h1 : r.val < r₁
    · simp only [M₂, h1, ↓reduceDIte]; exact hB1_c2 ⟨r.val, h1⟩
    · by_cases h2 : r.val < R₁₂
      · simp only [M₂, h1, h2, ↓reduceDIte]
        exact hB2_c2 ⟨r.val - r₁, by dsimp only [R₁₂] at h2; omega⟩
      · have heq : ∑ t : Fin m, M₂ t r = ∑ t ∈ Finset.range m, W_d2 t (r.val - R₁₂) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W_d2 t (r.val - R₁₂)) m]
          exact Finset.sum_congr rfl fun t _ => by simp [M₂, h1, h2]
        rw [heq]; exact hW_d2_col (r.val - R₁₂) (by omega)
  have hM3_b1 : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₃ t r = z₁ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M₃ t r =
        ∑ r : Fin r₁, B1_3 t r := by
      refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin r₁)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ hxy; exact Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) hxy)
      · intro r _
        exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      · intro r hr; have hlt := (Finset.mem_filter.mp hr).2; simp [M₃, hlt]
    rw [hbi, hB1_r3 t]
  have hM3_b2 : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂), M₃ t r = z₂ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂), M₃ t r =
        ∑ r : Fin r₂, B2_3 t r := by
      refine Finset.sum_bij
        (fun r hr => (⟨r.val - r₁, by have h := (Finset.mem_filter.mp hr).2; dsimp only [R₁₂] at h; omega⟩ : Fin r₂))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        have hv := congrArg Fin.val hxy; dsimp only at hv; exact Fin.ext (by omega)
      · intro r _
        exact ⟨⟨r₁ + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [R₁₂]; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro r hr; have h := (Finset.mem_filter.mp hr).2; simp [M₃, h.1, h.2]
    rw [hbi, hB2_r3 t]
  have hM3_b3 : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂ ∧ r.val < R), M₃ t r = z₃ t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂ ∧ r.val < R), M₃ t r =
        ∑ r ∈ Finset.range r₃, W_z3 t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - R₁₂) ?_ ?_ ?_ ?_
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by dsimp only [R₁₂, R] at h; omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy; exact Fin.ext (by omega)
      · intro r hr; have hlt := Finset.mem_range.mp hr
        exact ⟨⟨R₁₂ + r, by dsimp only [R₁₂, R, m] at hRC ⊢; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [R₁₂, R]; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        have h1 : ¬ r.val < r₁ := by dsimp only [R₁₂] at h; omega
        simp [M₃, h1, h.1, h.2]
    rw [hbi, hW_z3_row t.val]; simp [z3f, t.isLt]
  have hM3_real : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R), M₃ t r = z₁ t + z₂ t + z₃ t := by
    intro t
    have hpart1 : Finset.univ.filter (fun r : Fin m => r.val < R) =
        Finset.univ.filter (fun r : Fin m => r.val < R₁₂) ∪
          Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂ ∧ r.val < R) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [R₁₂, R]; omega
    have hdisj1 : Disjoint (Finset.univ.filter (fun r : Fin m => r.val < R₁₂))
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < R₁₂ ∧ r.val < R)) :=
      Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hpart2 : Finset.univ.filter (fun r : Fin m => r.val < R₁₂) =
        Finset.univ.filter (fun r : Fin m => r.val < r₁) ∪
          Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [R₁₂]; omega
    have hdisj2 : Disjoint (Finset.univ.filter (fun r : Fin m => r.val < r₁))
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R₁₂)) :=
      Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2,
      hM3_b1 t, hM3_b2 t, hM3_b3 t]
  have hM3_bot : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M₃ t r =
        c₃ - (z₁ t + z₂ t + z₃ t) := by
    intro t
    by_cases hRm : R < m
    · have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M₃ t r =
          ∑ r ∈ Finset.range (m - R), W_d3 t.val r := by
        refine Finset.sum_nbij (fun r : Fin m => r.val - R) ?_ ?_ ?_ ?_
        · intro r hr; have hge := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
          dsimp only at hxy; exact Fin.ext (by omega)
        · intro r hr; have hlt := Finset.mem_range.mp hr
          exact ⟨⟨R + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩
        · intro r hr
          have hge := (Finset.mem_filter.mp hr).2
          have h1 : ¬ r.val < r₁ := by dsimp only [R] at hge; omega
          have h2 : ¬ r.val < R₁₂ := by dsimp only [R₁₂, R] at hge; omega
          simp [M₃, h1, h2, hge]
      rw [hbi, hW_d3_row hRm t.val]; simp [dum3f, t.isLt]
    · have hReq : R = m := by omega
      have hempty : Finset.univ.filter (fun r : Fin m => ¬ r.val < R) = ∅ := by
        ext r; simp [hReq]
      have hzero : c₃ - (z₁ t + z₂ t + z₃ t) = 0 := by
        have hsd : ∑ u : Fin m, dum3f u.val = 0 := by
          rw [Fin.sum_univ_eq_sum_range dum3f m, hdum3_sum, hReq]; simp
        have h0 := (Finset.sum_eq_zero_iff.mp hsd) t (Finset.mem_univ t)
        simpa [dum3f, t.isLt] using h0
      rw [hempty, Finset.sum_empty, hzero]
  have hM3_row : ∀ t : Fin m, ∑ r : Fin m, M₃ t r = c₃ := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < R),
      hM3_real t, hM3_bot t, Nat.add_sub_of_le (hcap3 t)]
  have hM3_col : ∀ r : Fin m, ∑ t : Fin m, M₃ t r = c₃ := by
    intro r
    by_cases h1 : r.val < r₁
    · simp only [M₃, h1, ↓reduceDIte]; exact hB1_c3 ⟨r.val, h1⟩
    · by_cases h2 : r.val < R₁₂
      · simp only [M₃, h1, h2, ↓reduceDIte]
        exact hB2_c3 ⟨r.val - r₁, by dsimp only [R₁₂] at h2; omega⟩
      · by_cases h3 : r.val < R
        · have heq : ∑ t : Fin m, M₃ t r = ∑ t ∈ Finset.range m, W_z3 t (r.val - R₁₂) := by
            rw [← Fin.sum_univ_eq_sum_range (fun t => W_z3 t (r.val - R₁₂)) m]
            exact Finset.sum_congr rfl fun t _ => by simp [M₃, h1, h2, h3]
          rw [heq]; exact hW_z3_col (r.val - R₁₂) (by dsimp only [R₁₂, R] at h2 h3; omega)
        · have heq : ∑ t : Fin m, M₃ t r = ∑ t ∈ Finset.range m, W_d3 t (r.val - R) := by
            rw [← Fin.sum_univ_eq_sum_range (fun t => W_d3 t (r.val - R)) m]
            exact Finset.sum_congr rfl fun t _ => by simp [M₃, h1, h2, h3]
          rw [heq]; exact hW_d3_col (r.val - R) (by omega)
  -- Decompose M₁, M₂, M₃ via König/Birkhoff
  obtain ⟨σ₁, hσ₁⟩ := exists_regular_matrix_decomp M₁ hM1_row hM1_col
  obtain ⟨σ₂, hσ₂⟩ := exists_regular_matrix_decomp M₂ hM2_row hM2_col
  obtain ⟨σ₃, hσ₃⟩ := exists_regular_matrix_decomp M₃ hM3_row hM3_col
  -- Helper cell bounds
  have hcell_row : ∀ x : μ.Cell, x.val.1 < R := fun x => by
    have := (hμ x.val).mp x.property; dsimp only [R]; omega
  have hcell_col : ∀ x : μ.Cell, x.val.2 < m := fun x => by
    have := (hμ x.val).mp x.property; dsimp only [m]; omega
  have hcell_s1 : ∀ x : μ.Cell, ¬ x.val.2 < c₂ → x.val.1 < r₁ := fun x hx => by
    have := (hμ x.val).mp x.property; dsimp only [c₂] at hx; omega
  have hcell_s2 : ∀ x : μ.Cell, ¬ x.val.2 < c₃ → x.val.1 < R₁₂ := fun x hx => by
    have := (hμ x.val).mp x.property; dsimp only [R₁₂]; omega
  -- Explicit coloring C : μ.toSimpleGraph.Coloring ℕ
  let colorFn : μ.Cell → ℕ := fun x =>
    if h3 : x.val.2 < c₃ then
      ((σ₃ ⟨x.val.2, h3⟩).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
    else if h2 : x.val.2 < c₂ then
      ((σ₂ ⟨x.val.2 - c₃, by dsimp only [c₂] at h2; omega⟩).symm
        ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
    else
      ((σ₁ ⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩).symm
        ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
  have hcolor_lt : ∀ x : μ.Cell, colorFn x < m := fun x => by
    dsimp only [colorFn]; split_ifs <;> exact Fin.isLt _
  -- Helper: count of cells in same row with same color in each strip
  have hC_s3_eq : ∀ (x : μ.Cell) (h3 : x.val.2 < c₃) (t r : Fin m),
      colorFn x = t.val → x.val.1 = r.val → σ₃ ⟨x.val.2, h3⟩ t = r := by
    intro x h3 t r hct hxr
    have ht : t = (σ₃ ⟨x.val.2, h3⟩).symm r := Fin.ext (by
      have hrf : (⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ : Fin m) = r := Fin.ext hxr
      simpa [colorFn, h3, hrf] using hct.symm)
    rw [ht, Equiv.apply_symm_apply]
  have hC_s2_eq : ∀ (x : μ.Cell) (h3 : ¬ x.val.2 < c₃) (h2 : x.val.2 < c₂) (t r : Fin m),
      colorFn x = t.val → x.val.1 = r.val →
      σ₂ ⟨x.val.2 - c₃, by dsimp only [c₂] at h2; omega⟩ t = r := by
    intro x h3 h2 t r hct hxr
    have ht : t = (σ₂ ⟨x.val.2 - c₃, by dsimp only [c₂] at h2; omega⟩).symm r := Fin.ext (by
      have hrf : (⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ : Fin m) = r := Fin.ext hxr
      simpa [colorFn, h3, h2, hrf] using hct.symm)
    rw [ht, Equiv.apply_symm_apply]
  have hC_s1_eq : ∀ (x : μ.Cell) (h3 : ¬ x.val.2 < c₃) (h2 : ¬ x.val.2 < c₂) (t r : Fin m),
      colorFn x = t.val → x.val.1 = r.val →
      σ₁ ⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩ t = r := by
    intro x h3 h2 t r hct hxr
    have ht : t = (σ₁ ⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩).symm r :=
      Fin.ext (by
        have hrf : (⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ : Fin m) = r := Fin.ext hxr
        simpa [colorFn, h3, h2, hrf] using hct.symm)
    rw [ht, Equiv.apply_symm_apply]
  have hM_sum_le1 : ∀ (t r : Fin m), r.val < R →
      (if r.val < r₁ then M₁ t r else 0) +
      (if r.val < R₁₂ then M₂ t r else 0) + M₃ t r ≤ 1 := by
    intro t r hr
    by_cases h1 : r.val < r₁
    · have h2 : r.val < R₁₂ := by dsimp only [R₁₂]; omega
      simp only [h1, h2, ↓reduceIte]; have := hM_excl1 t r h1; omega
    · by_cases h2 : r.val < R₁₂
      · simp only [h1, h2, ↓reduceIte, zero_add]; exact hM_excl2 t r h1 h2
      · simp only [h1, h2, ↓reduceIte, zero_add]; exact hM_excl3 t r h2 hr
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colorFn (by
    intro x y hadj heq
    rcases (adj_iff μ x y).mp hadj with ⟨hne, hrow_eq | hcol_eq⟩
    · -- Same row
      have hcol_ne : x.val.2 ≠ y.val.2 := fun h => hne (Subtype.ext (Prod.ext hrow_eq h))
      let r : Fin m := ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩
      let t : Fin m := ⟨colorFn x, hcolor_lt x⟩
      have hrx : x.val.1 = r.val := rfl
      have hry : y.val.1 = r.val := hrow_eq.symm
      have hcx : colorFn x = t.val := rfl
      have hcy : colorFn y = t.val := heq.symm
      have hMle := hM_sum_le1 t r (hcell_row x)
      -- Helper to prove M_q t r ≥ 1 or ≥ 2
      have hpos3 : ∀ (j : Fin c₃), σ₃ j t = r → 1 ≤ M₃ t r := fun j hj => by
        rw [← hσ₃ t r]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hpos2 : ∀ (j : Fin w₂), σ₂ j t = r → 1 ≤ M₂ t r := fun j hj => by
        rw [← hσ₂ t r]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hpos1 : ∀ (j : Fin w₁), σ₁ j t = r → 1 ≤ M₁ t r := fun j hj => by
        rw [← hσ₁ t r]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      by_cases hx3 : x.val.2 < c₃
      · have hsx := hC_s3_eq x hx3 t r hcx hrx
        have hp3 := hpos3 _ hsx
        by_cases hy3 : y.val.2 < c₃
        · have hsy := hC_s3_eq y hy3 t r hcy hry
          have hj_ne : (⟨x.val.2, hx3⟩ : Fin c₃) ≠ ⟨y.val.2, hy3⟩ :=
            fun h => hcol_ne (congrArg Fin.val h)
          have hcard : 2 ≤ M₃ t r := by
            rw [← hσ₃ t r]
            have hsub : ({⟨x.val.2, hx3⟩, ⟨y.val.2, hy3⟩} : Finset (Fin c₃)) ⊆
                Finset.univ.filter (fun j => σ₃ j t = r) := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩
            simpa [Finset.card_pair hj_ne] using Finset.card_le_card hsub
          omega
        · by_cases hy2 : y.val.2 < c₂
          · have hp2 := hpos2 _ (hC_s2_eq y hy3 hy2 t r hcy hry)
            have hr12 : r.val < R₁₂ := by simpa [hry] using hcell_s2 y hy3
            simp only [hr12, ↓reduceIte] at hMle; omega
          · have hp1 := hpos1 _ (hC_s1_eq y hy3 hy2 t r hcy hry)
            have hr1 : r.val < r₁ := by simpa [hry] using hcell_s1 y hy2
            simp only [hr1, ↓reduceIte] at hMle; omega
      · by_cases hx2 : x.val.2 < c₂
        · have hsx := hC_s2_eq x hx3 hx2 t r hcx hrx
          have hp2 := hpos2 _ hsx
          have hr12 : r.val < R₁₂ := hcell_s2 x hx3
          simp only [hr12, ↓reduceIte] at hMle
          by_cases hy3 : y.val.2 < c₃
          · have hp3 := hpos3 _ (hC_s3_eq y hy3 t r hcy hry); omega
          · by_cases hy2 : y.val.2 < c₂
            · have hsy := hC_s2_eq y hy3 hy2 t r hcy hry
              have hj_ne : (⟨x.val.2 - c₃, by dsimp only [c₂] at hx2; omega⟩ : Fin w₂) ≠
                  ⟨y.val.2 - c₃, by dsimp only [c₂] at hy2; omega⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              have hcard : 2 ≤ M₂ t r := by
                rw [← hσ₂ t r]
                have hsub : ({⟨x.val.2 - c₃, by dsimp only [c₂] at hx2; omega⟩,
                    ⟨y.val.2 - c₃, by dsimp only [c₂] at hy2; omega⟩} : Finset (Fin w₂)) ⊆
                    Finset.univ.filter (fun j => σ₂ j t = r) := by
                  intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩
                simpa [Finset.card_pair hj_ne] using Finset.card_le_card hsub
              omega
            · have hp1 := hpos1 _ (hC_s1_eq y hy3 hy2 t r hcy hry)
              have hr1 : r.val < r₁ := by simpa [hry] using hcell_s1 y hy2
              simp only [hr1, ↓reduceIte] at hMle; omega
        · have hsx := hC_s1_eq x hx3 hx2 t r hcx hrx
          have hp1 := hpos1 _ hsx
          have hr1 : r.val < r₁ := hcell_s1 x hx2
          have hr12 : r.val < R₁₂ := by dsimp only [R₁₂]; omega
          simp only [hr1, hr12, ↓reduceIte] at hMle
          by_cases hy3 : y.val.2 < c₃
          · have hp3 := hpos3 _ (hC_s3_eq y hy3 t r hcy hry); omega
          · by_cases hy2 : y.val.2 < c₂
            · have hp2 := hpos2 _ (hC_s2_eq y hy3 hy2 t r hcy hry); omega
            · have hsy := hC_s1_eq y hy3 hy2 t r hcy hry
              have hj_ne : (⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩ : Fin w₁) ≠
                  ⟨y.val.2 - c₂, by have := hcell_col y; dsimp only [c₂, m] at *; omega⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              have hcard : 2 ≤ M₁ t r := by
                rw [← hσ₁ t r]
                have hsub : ({⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩,
                    ⟨y.val.2 - c₂, by have := hcell_col y; dsimp only [c₂, m] at *; omega⟩} : Finset (Fin w₁)) ⊆
                    Finset.univ.filter (fun j => σ₁ j t = r) := by
                  intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩
                simpa [Finset.card_pair hj_ne] using Finset.card_le_card hsub
              omega
    · -- Same column
      have hrow_ne : x.val.1 ≠ y.val.1 := fun h => hne (Subtype.ext (Prod.ext h hcol_eq))
      by_cases hx3 : x.val.2 < c₃
      · have hy3 : y.val.2 < c₃ := by omega
        simp only [colorFn, hx3, hy3, ↓reduceDIte] at heq
        have hj_eq : (⟨x.val.2, hx3⟩ : Fin c₃) = ⟨y.val.2, hy3⟩ := Fin.ext hcol_eq
        rw [hj_eq] at heq
        exact hrow_ne (congrArg Fin.val ((σ₃ ⟨y.val.2, hy3⟩).symm.injective (Fin.ext heq)))
      · have hy3 : ¬ y.val.2 < c₃ := by omega
        by_cases hx2 : x.val.2 < c₂
        · have hy2 : y.val.2 < c₂ := by omega
          simp only [colorFn, hx3, hy3, hx2, hy2, ↓reduceDIte] at heq
          have hj_eq : (⟨x.val.2 - c₃, by dsimp only [c₂] at hx2; omega⟩ : Fin w₂) =
              ⟨y.val.2 - c₃, by dsimp only [c₂] at hy2; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq] at heq
          exact hrow_ne (congrArg Fin.val
            ((σ₂ ⟨y.val.2 - c₃, by dsimp only [c₂] at hy2; omega⟩).symm.injective (Fin.ext heq)))
        · have hy2 : ¬ y.val.2 < c₂ := by omega
          simp only [colorFn, hx3, hy3, hx2, hy2, ↓reduceDIte] at heq
          have hj_eq : (⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩ : Fin w₁) =
              ⟨y.val.2 - c₂, by have := hcell_col y; dsimp only [c₂, m] at *; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hj_eq] at heq
          exact hrow_ne (congrArg Fin.val
            ((σ₁ ⟨y.val.2 - c₂, by have := hcell_col y; dsimp only [c₂, m] at *; omega⟩).symm.injective
              (Fin.ext heq))) )
  -- Exact color class cardinality: (C.colorClass t.val).ncard = r₁ + d t.val
  let valFn : μ.Cell → ℕ × ℕ := fun x => x.val
  have hval_inj : Function.Injective valFn := Subtype.val_injective
  have hclass_card : ∀ t : Fin m, (C.colorClass t.val).ncard = r₁ + d t.val := by
    intro t
    let S₃ : Set μ.Cell := {x | C x = t.val ∧ x.val.2 < c₃}
    let S₂ : Set μ.Cell := {x | C x = t.val ∧ ¬ x.val.2 < c₃ ∧ x.val.2 < c₂}
    let S₁ : Set μ.Cell := {x | C x = t.val ∧ ¬ x.val.2 < c₂}
    have hunion : C.colorClass t.val = (S₃ ∪ S₂) ∪ S₁ := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, S₃, S₂, S₁]
      change C x = t.val ↔ _
      by_cases h3 : x.val.2 < c₃
      · exact ⟨fun h => Or.inl (Or.inl ⟨h, h3⟩),
          fun h => h.elim (fun h' => h'.elim And.left And.left) And.left⟩
      · by_cases h2 : x.val.2 < c₂
        · exact ⟨fun h => Or.inl (Or.inr ⟨h, h3, h2⟩),
            fun h => h.elim (fun h' => h'.elim And.left And.left) And.left⟩
        · exact ⟨fun h => Or.inr ⟨h, h2⟩,
            fun h => h.elim (fun h' => h'.elim And.left And.left) And.left⟩
    have hd32 : Disjoint S₃ S₂ := Set.disjoint_left.mpr fun x h1 h2 => h2.2.1 h1.2
    have hd32_1 : Disjoint (S₃ ∪ S₂) S₁ := Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with h3 | h2'
      · have : x.val.2 < c₂ := by have := h3.2; dsimp only [c₂]; omega
        exact h2.2 this
      · exact h2.2 h2'.2.2
    have hcard_S3 : S₃.ncard = z₁ t + z₂ t + z₃ t := by
      let T₃ : Finset (Fin c₃) := Finset.univ.filter (fun j : Fin c₃ => (σ₃ j t).val < R)
      have hcard_T : T₃.card = z₁ t + z₂ t + z₃ t := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin c₃ => σ₃ j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < R))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R),
            (T₃.filter (fun j => σ₃ j t = r)).card = M₃ t r := fun r hr => by
          have hrR : r.val < R := (Finset.mem_filter.mp hr).2
          have hfeq : T₃.filter (fun j => σ₃ j t = r) = Finset.univ.filter (fun j => σ₃ j t = r) := by
            ext j; simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun h => ⟨by rw [h]; exact hrR, h⟩⟩
          rw [hfeq, hσ₃ t r]
        rw [Finset.sum_congr rfl hcongr, hM3_real t]
      rw [← hcard_T, ← Set.ncard_coe_finset T₃]
      let φ : Fin c₃ → ℕ × ℕ := fun j => ((σ₃ j t).val, j.val)
      have himg : valFn '' S₃ = φ '' (T₃ : Set (Fin c₃)) := by
        ext q; constructor
        · rintro ⟨x, ⟨hxC, hx3⟩, rfl⟩
          have hsig := hC_s3_eq x hx3 t ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ hxC rfl
          refine ⟨⟨x.val.2, hx3⟩, ?_, Prod.ext (congrArg Fin.val hsig) rfl⟩
          simp only [Finset.mem_coe, T₃, Finset.mem_filter, Finset.mem_univ, true_and, hsig]
          exact hcell_row x
        · rintro ⟨j, hj, rfl⟩
          have hjR : (σ₃ j t).val < R := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]; dsimp only [φ]
            by_cases h1 : (σ₃ j t).val < r₁
            · exact Or.inl ⟨h1, by omega⟩
            · by_cases h2 : (σ₃ j t).val < R₁₂
              · exact Or.inr (Or.inl ⟨by omega, h2, by omega⟩)
              · exact Or.inr (Or.inr ⟨by dsimp only [R₁₂] at h2; omega, hjR, j.isLt⟩)
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, j.isLt⟩, rfl⟩
          have hfin : (⟨(σ₃ j t).val, lt_of_lt_of_le hjR hRC⟩ : Fin m) = σ₃ j t := Fin.ext rfl
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, j.isLt, ↓reduceDIte]
          rw [show (⟨j.val, j.isLt⟩ : Fin c₃) = j from Fin.ext rfl, hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun _ _ h => Fin.ext (congrArg Prod.snd h)
      rw [← Set.ncard_image_of_injective S₃ hval_inj, himg, Set.ncard_image_of_injective _ hφ_inj]
    have hcard_S2 : S₂.ncard = y₁ t + y₂ t := by
      let T₂ : Finset (Fin w₂) := Finset.univ.filter (fun j : Fin w₂ => (σ₂ j t).val < R₁₂)
      have hcard_T : T₂.card = y₁ t + y₂ t := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin w₂ => σ₂ j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < R₁₂))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R₁₂),
            (T₂.filter (fun j => σ₂ j t = r)).card = M₂ t r := fun r hr => by
          have hr12 : r.val < R₁₂ := (Finset.mem_filter.mp hr).2
          have hfeq : T₂.filter (fun j => σ₂ j t = r) = Finset.univ.filter (fun j => σ₂ j t = r) := by
            ext j; simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun h => ⟨by rw [h]; exact hr12, h⟩⟩
          rw [hfeq, hσ₂ t r]
        rw [Finset.sum_congr rfl hcongr, hM2_real t]
      rw [← hcard_T, ← Set.ncard_coe_finset T₂]
      let φ : Fin w₂ → ℕ × ℕ := fun j => ((σ₂ j t).val, c₃ + j.val)
      have himg : valFn '' S₂ = φ '' (T₂ : Set (Fin w₂)) := by
        ext q; constructor
        · rintro ⟨x, ⟨hxC, hx3, hx2⟩, rfl⟩
          let j : Fin w₂ := ⟨x.val.2 - c₃, by dsimp only [c₂] at hx2; omega⟩
          have hsig : σ₂ j t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            hC_s2_eq x hx3 hx2 t ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ hxC rfl
          refine ⟨j, ?_, Prod.ext (congrArg Fin.val hsig) (by dsimp only [φ, j, valFn]; omega)⟩
          simp only [Finset.mem_coe, T₂, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsig]; exact hcell_s2 x hx3
        · rintro ⟨j, hj, rfl⟩
          have hj12 : (σ₂ j t).val < R₁₂ := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]; dsimp only [φ]
            by_cases h1 : (σ₂ j t).val < r₁
            · exact Or.inl ⟨h1, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, hj12, by omega⟩)
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, by dsimp only [φ]; omega, by dsimp only [φ, c₂]; omega⟩, rfl⟩
          have hfin : (⟨(σ₂ j t).val, lt_of_lt_of_le (lt_of_lt_of_le hj12 (by dsimp only [R₁₂, R]; omega)) hRC⟩ : Fin m) =
              σ₂ j t := Fin.ext rfl
          have hn3 : ¬ (c₃ + j.val < c₃) := by omega
          have hlt2 : c₃ + j.val < c₂ := by dsimp only [c₂]; omega
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, hn3, hlt2, ↓reduceDIte]
          rw [show (⟨c₃ + j.val - c₃, by omega⟩ : Fin w₂) = j from Fin.ext (by dsimp only; omega),
            hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun _ _ h => by
        have h2 := congrArg Prod.snd h; dsimp only [φ] at h2; exact Fin.ext (by omega)
      rw [← Set.ncard_image_of_injective S₂ hval_inj, himg, Set.ncard_image_of_injective _ hφ_inj]
    have hcard_S1 : S₁.ncard = x₁ t := by
      let T₁ : Finset (Fin w₁) := Finset.univ.filter (fun j : Fin w₁ => (σ₁ j t).val < r₁)
      have hcard_T : T₁.card = x₁ t := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin w₁ => σ₁ j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < r₁))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁),
            (T₁.filter (fun j => σ₁ j t = r)).card = M₁ t r := fun r hr => by
          have hrr1 : r.val < r₁ := (Finset.mem_filter.mp hr).2
          have hfeq : T₁.filter (fun j => σ₁ j t = r) = Finset.univ.filter (fun j => σ₁ j t = r) := by
            ext j; simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun h => ⟨by rw [h]; exact hrr1, h⟩⟩
          rw [hfeq, hσ₁ t r]
        rw [Finset.sum_congr rfl hcongr, hM1_top t]
      rw [← hcard_T, ← Set.ncard_coe_finset T₁]
      let φ : Fin w₁ → ℕ × ℕ := fun j => ((σ₁ j t).val, c₂ + j.val)
      have himg : valFn '' S₁ = φ '' (T₁ : Set (Fin w₁)) := by
        ext q; constructor
        · rintro ⟨x, ⟨hxC, hx2⟩, rfl⟩
          have hx3 : ¬ x.val.2 < c₃ := by dsimp only [c₂] at hx2; omega
          let j : Fin w₁ := ⟨x.val.2 - c₂, by have := hcell_col x; dsimp only [c₂, m] at *; omega⟩
          have hsig : σ₁ j t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            hC_s1_eq x hx3 hx2 t ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ hxC rfl
          refine ⟨j, ?_, Prod.ext (congrArg Fin.val hsig) (by dsimp only [φ, j, valFn]; omega)⟩
          simp only [Finset.mem_coe, T₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsig]; exact hcell_s1 x hx2
        · rintro ⟨j, hj, rfl⟩
          have hjr1 : (σ₁ j t).val < r₁ := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]; dsimp only [φ, c₂]; exact Or.inl ⟨hjr1, by omega⟩
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, by dsimp only [φ]; omega⟩, rfl⟩
          have hr1R : r₁ ≤ R := by dsimp only [R]; omega
          have hfin : (⟨(σ₁ j t).val, lt_of_lt_of_le (lt_of_lt_of_le hjr1 hr1R) hRC⟩ : Fin m) =
              σ₁ j t := Fin.ext rfl
          have hn3 : ¬ (c₂ + j.val < c₃) := by dsimp only [c₂]; omega
          have hn2 : ¬ (c₂ + j.val < c₂) := by omega
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, hn3, hn2, ↓reduceDIte]
          rw [show (⟨c₂ + j.val - c₂, by omega⟩ : Fin w₁) = j from Fin.ext (by dsimp only; omega),
            hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun _ _ h => by
        have h2 := congrArg Prod.snd h; dsimp only [φ] at h2; exact Fin.ext (by omega)
      rw [← Set.ncard_image_of_injective S₁ hval_inj, himg, Set.ncard_image_of_injective _ hφ_inj]
    rw [hunion, Set.ncard_union_eq hd32_1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd32 (Set.toFinite _) (Set.toFinite _), hcard_S3, hcard_S2, hcard_S1]
    have h1 := hband1 t; have h2 := hdt_eq t; omega
  -- Cut cardinality helpers for the 9 corners of a 3-step Young diagram
  have hrect_card : ∀ (a₀ b₀ h w : ℕ) (S : Set μ.Cell),
      (∀ x : μ.Cell, x ∈ S ↔ a₀ ≤ x.val.1 ∧ x.val.1 < a₀ + h ∧ b₀ ≤ x.val.2 ∧ x.val.2 < b₀ + w) →
      (∀ i j, i < h → j < w → (a₀ + i, b₀ + j) ∈ μ) →
      S.ncard = h * w := by
    intro a₀ b₀ h w S hS hmem
    let φ : Fin h × Fin w → ℕ × ℕ := fun q => (a₀ + q.1.val, b₀ + q.2.val)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ heq => by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [φ] at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have himg : valFn '' S = φ '' (Set.univ : Set (Fin h × Fin w)) := by
      ext q; constructor
      · rintro ⟨x, hx, rfl⟩
        have hb := (hS x).mp hx
        exact ⟨(⟨x.val.1 - a₀, by omega⟩, ⟨x.val.2 - b₀, by omega⟩), Set.mem_univ _,
          Prod.ext (by dsimp only [φ, valFn]; omega) (by dsimp only [φ, valFn]; omega)⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        have hq : φ (i, j) ∈ μ := hmem i.val j.val i.isLt j.isLt
        exact ⟨⟨φ (i, j), hq⟩, (hS _).mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega,
          by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, rfl⟩
    rw [← Set.ncard_image_of_injective S hval_inj, himg,
      Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcut_empty : ∀ a b : ℕ, (∀ x : μ.Cell, ¬ (a ≤ x.val.1 ∧ b ≤ x.val.2)) →
      ({x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2} : Set μ.Cell).ncard = 0 := by
    intro a b hne
    have hempty : ({x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2} : Set μ.Cell) = ∅ := by
      ext x; simpa using hne x
    rw [hempty, Set.ncard_empty]
  have hcut_R_0 : ({x : μ.Cell | R ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = 0 :=
    hcut_empty R 0 fun x ⟨h1, _⟩ => by have := hcell_row x; omega
  have hcut_R12_c3 : ({x : μ.Cell | R₁₂ ≤ x.val.1 ∧ c₃ ≤ x.val.2} : Set μ.Cell).ncard = 0 :=
    hcut_empty R₁₂ c₃ fun x ⟨h1, h2⟩ => by have := (hμ x.val).mp x.property; dsimp only [R₁₂] at h1; omega
  have hcut_r1_c2 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = 0 :=
    hcut_empty r₁ c₂ fun x ⟨h1, h2⟩ => by have := (hμ x.val).mp x.property; dsimp only [c₂] at h2; omega
  have hcut_R12_0 : ({x : μ.Cell | R₁₂ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = r₃ * c₃ :=
    hrect_card R₁₂ 0 r₃ c₃ _
      (fun x => by
        simp only [Set.mem_ofPred_eq]; have := (hμ x.val).mp x.property; dsimp only [R₁₂]; omega)
      (fun i j hi hj => (hμ _).mpr (Or.inr (Or.inr ⟨by dsimp only [R₁₂]; omega,
        by dsimp only [R₁₂]; omega, by omega⟩)))
  have hcut_0_c2 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = r₁ * w₁ :=
    hrect_card 0 c₂ r₁ w₁ _
      (fun x => by
        simp only [Set.mem_ofPred_eq]; have := (hμ x.val).mp x.property; dsimp only [c₂]; omega)
      (fun i j hi hj => (hμ _).mpr (Or.inl ⟨by omega, by dsimp only [c₂]; omega⟩))
  have hcut_r1_c3 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₃ ≤ x.val.2} : Set μ.Cell).ncard = r₂ * w₂ :=
    hrect_card r₁ c₃ r₂ w₂ _
      (fun x => by
        simp only [Set.mem_ofPred_eq]; have := (hμ x.val).mp x.property; omega)
      (fun i j hi hj => (hμ _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  have hcut_r1_0 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard =
      r₂ * c₂ + r₃ * c₃ := by
    let T2 : Set μ.Cell := {x | r₁ ≤ x.val.1 ∧ x.val.1 < R₁₂}
    let T3 : Set μ.Cell := {x | R₁₂ ≤ x.val.1 ∧ 0 ≤ x.val.2}
    have hunion : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = T2 ∪ T3 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, T2, T3]; dsimp only [R₁₂]; omega
    have hdisj : Disjoint T2 T3 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq, T2, T3] at h1 h2; omega
    have hT2 : T2.ncard = r₂ * c₂ :=
      hrect_card r₁ 0 r₂ c₂ T2
        (fun x => by simp only [Set.mem_ofPred_eq, T2]; have := (hμ x.val).mp x.property
                     dsimp only [R₁₂, c₂]; omega)
        (fun i j hi hj => (hμ _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by dsimp only [c₂] at hj; omega⟩)))
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT2, hcut_R12_0]
  have hcut_0_c3 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₃ ≤ x.val.2} : Set μ.Cell).ncard =
      r₁ * (w₁ + w₂) + r₂ * w₂ := by
    let T1 : Set μ.Cell := {x | x.val.1 < r₁ ∧ c₃ ≤ x.val.2}
    let T2 : Set μ.Cell := {x | r₁ ≤ x.val.1 ∧ c₃ ≤ x.val.2}
    have hunion : ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₃ ≤ x.val.2} : Set μ.Cell) = T1 ∪ T2 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, T1, T2]; omega
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq, T1, T2] at h1 h2; omega
    have hT1 : T1.ncard = r₁ * (w₁ + w₂) :=
      hrect_card 0 c₃ r₁ (w₁ + w₂) T1
        (fun x => by simp only [Set.mem_ofPred_eq, T1]; have := (hμ x.val).mp x.property; omega)
        (fun i j hi hj => (hμ _).mpr (Or.inl ⟨by omega, by omega⟩))
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT1, hcut_r1_c3]
  have hcut_0_0 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard =
      r₁ * m + r₂ * c₂ + r₃ * c₃ := by
    let T1 : Set μ.Cell := {x | x.val.1 < r₁}
    let T2 : Set μ.Cell := {x | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2}
    have hunion : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = T1 ∪ T2 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, T1, T2]; omega
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq, T1, T2] at h1 h2; omega
    have hT1 : T1.ncard = r₁ * m :=
      hrect_card 0 0 r₁ m T1
        (fun x => by simp only [Set.mem_ofPred_eq, T1]; have := (hμ x.val).mp x.property; dsimp only [m]; omega)
        (fun i j hi hj => (hμ _).mpr (Or.inl ⟨by omega, by dsimp only [m] at hj; omega⟩))
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT1, hcut_r1_0, add_assoc]
  -- Apply cdsColorable_of_coloring_bound
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hpref : ∀ n, n ≤ m → ∑ t ∈ Finset.range n, (C.colorClass t).ncard = F n := by
    intro n hn
    have hcongr : ∑ t ∈ Finset.range n, (C.colorClass t).ncard =
        ∑ t ∈ Finset.range n, (r₁ + d t) :=
      Finset.sum_congr rfl fun t ht => hclass_card ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hn⟩
    rw [hcongr, hsum_r1d n hn]
  by_cases hkm : k ≤ m
  · rw [Nat.Iio_eq_range, hpref k hkm]
    have hbR : (⋃ i, f i).ncard ≤ k * R := by
      have := ncard_iUnion_le_cut μ R 0 k f hf; rw [hcut_R_0, add_zero, add_zero] at this; exact this
    have hbR12c3 : (⋃ i, f i).ncard ≤ k * (R₁₂ + c₃) := by
      have := ncard_iUnion_le_cut μ R₁₂ c₃ k f hf; rw [hcut_R12_c3, add_zero] at this; exact this
    have hbr1c2 : (⋃ i, f i).ncard ≤ k * (r₁ + c₂) := by
      have := ncard_iUnion_le_cut μ r₁ c₂ k f hf; rw [hcut_r1_c2, add_zero] at this; exact this
    have hb0 : (⋃ i, f i).ncard ≤ k * min R (min (R₁₂ + c₃) (r₁ + c₂)) :=
      le_mul_min hbR (le_mul_min hbR12c3 hbr1c2)
    have hb1 : (⋃ i, f i).ncard ≤ k * r₁ + r₂ * c₂ + r₃ * c₃ := by
      have := ncard_iUnion_le_cut μ r₁ 0 k f hf; rwa [add_zero, hcut_r1_0, ← add_assoc] at this
    have hb2 : (⋃ i, f i).ncard ≤ k * R₁₂ + r₃ * c₃ := by
      have := ncard_iUnion_le_cut μ R₁₂ 0 k f hf; rw [add_zero, hcut_R12_0] at this; exact this
    have hb3 : (⋃ i, f i).ncard ≤ k * c₂ + r₁ * w₁ := by
      have := ncard_iUnion_le_cut μ 0 c₂ k f hf; rw [zero_add, hcut_0_c2] at this; exact this
    have hb4 : (⋃ i, f i).ncard ≤ k * c₃ + r₁ * (w₁ + w₂) + r₂ * w₂ := by
      have := ncard_iUnion_le_cut μ 0 c₃ k f hf; rwa [zero_add, hcut_0_c3, ← add_assoc] at this
    have hb5 : (⋃ i, f i).ncard ≤ k * (r₁ + c₃) + r₂ * w₂ := by
      have := ncard_iUnion_le_cut μ r₁ c₃ k f hf; rw [hcut_r1_c3] at this; exact this
    exact le_min hb0 (le_min hb1 (le_min hb2 (le_min hb3 (le_min hb4 hb5))))
  · have hmk : m ≤ k := le_of_not_ge hkm
    have hball : (⋃ i, f i).ncard ≤ r₁ * m + r₂ * c₂ + r₃ * c₃ := by
      have := ncard_iUnion_le_cut μ 0 0 k f hf
      rw [add_zero, mul_zero, zero_add, hcut_0_0] at this; exact this
    have hFm : F m = r₁ * m + r₂ * c₂ + r₃ * c₃ := by
      have htot : ∑ t : Fin m, d t.val = r₂ * c₂ + r₃ * c₃ := by
        have hdt_sum : ∑ t : Fin m, (y₂ t + z₂ t + z₃ t) = ∑ t : Fin m, d t.val :=
          Finset.sum_congr rfl fun t _ => hdt_eq t
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsy2, hsz2, hsz3] at hdt_sum
        rw [← hdt_sum]; dsimp only [c₂]; ring
      rw [← hsum_r1d m le_rfl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, ← Fin.sum_univ_eq_sum_range d m, htot, mul_comm m r₁, ← add_assoc]
    calc
      (⋃ i, f i).ncard ≤ F m := hFm ▸ hball
      _ = ∑ t ∈ Finset.range m, (C.colorClass t).ncard := (hpref m le_rfl).symm
      _ ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun _ _ _ => Nat.zero_le _
      _ = ∑ t < k, (C.colorClass t).ncard := by rw [Nat.Iio_eq_range]

/- ### 5. Transpose normalization and main theorem -/

private theorem cdsColorable_of_3step (μ : YoungDiagram)
    (r₁ r₂ r₃ c₁ c₂ c₃ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hc₃ : 1 ≤ c₃) (hc32 : c₃ < c₂) (hc21 : c₂ < c₁)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₁) ∨
      (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂) ∨
      (r₁ + r₂ ≤ p.1 ∧ p.1 < r₁ + r₂ + r₃ ∧ p.2 < c₃)) :
    μ.toSimpleGraph.CDSColorable := by
  by_cases hRC : r₁ + r₂ + r₃ ≤ c₁
  · have hc1_eq : c₃ + (c₂ - c₃) + (c₁ - c₂) = c₁ := by omega
    have hc2_eq : c₃ + (c₂ - c₃) = c₂ := by omega
    refine cdsColorable_of_3step_le μ r₁ r₂ r₃ c₃ (c₂ - c₃) (c₁ - c₂)
      hr₁ hr₂ hr₃ hc₃ (by omega) (by omega) (by omega) ?_
    intro p; rw [hc1_eq, hc2_eq]; exact hμ p
  · apply cdsColorable_of_transpose μ
    refine cdsColorable_of_3step_le μ.transpose c₃ (c₂ - c₃) (c₁ - c₂) r₁ r₂ r₃
      hc₃ (by omega) (by omega) hr₁ hr₂ hr₃ (by omega) ?_
    intro p
    rw [YoungDiagram.mem_transpose, hμ p.swap]
    dsimp only [Prod.swap]
    have hc2_eq : c₃ + (c₂ - c₃) = c₂ := by omega
    have hc1_eq : c₃ + (c₂ - c₃) + (c₁ - c₂) = c₁ := by omega
    rw [hc1_eq, hc2_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp1 : p.1 < c₃
        · exact Or.inl ⟨hp1, by omega⟩
        · by_cases hp2 : p.1 < c₂
          · exact Or.inr (Or.inl ⟨by omega, hp2, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, h2, h1⟩)
      · by_cases hp1 : p.1 < c₃
        · exact Or.inl ⟨hp1, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, h3, h2⟩)
      · exact Or.inl ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp2 : p.2 < r₁
        · exact Or.inl ⟨hp2, by omega⟩
        · by_cases hp2' : p.2 < r₁ + r₂
          · exact Or.inr (Or.inl ⟨by omega, hp2', by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, h2, h1⟩)
      · by_cases hp2 : p.2 < r₁
        · exact Or.inl ⟨hp2, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, h3, h2⟩)
      · exact Or.inl ⟨h3, h2⟩


theorem cdsColorable_of_three_rowLens :
    ∀ (μ : YoungDiagram),
      (∃ i₁ i₂ i₃ : ℕ, 0 < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
      (¬ ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
        μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
      μ.toSimpleGraph.CDSColorable := by
  classical
  rintro μ ⟨j₁, j₂, j₃, hj3_pos, hj32, hj21⟩ hno4
  let R : ℕ := μ.colLen 0
  let c₁ : ℕ := μ.rowLen 0
  have hj2_lt_R : j₂ < R := by
    have hmem : (j₂, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hj3_lt_R : j₃ < R := by
    have hmem : (j₃, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj3_pos
    exact YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hj1_le_c1 : μ.rowLen j₁ ≤ c₁ := μ.rowLen_anti 0 j₁ (Nat.zero_le _)
  have hex1 : ∃ i : ℕ, i < R ∧ μ.rowLen i < c₁ := ⟨j₂, hj2_lt_R, by omega⟩
  let r₁ : ℕ := Nat.find hex1
  have hr1_spec : r₁ < R ∧ μ.rowLen r₁ < c₁ := Nat.find_spec hex1
  have hr1_pos : 1 ≤ r₁ := by
    by_contra h0
    have hr1_eq : r₁ = 0 := by omega
    have := hr1_spec.2
    rw [hr1_eq] at this
    exact lt_irrefl c₁ this
  let c₂ : ℕ := μ.rowLen r₁
  have hc2_lt : c₂ < c₁ := hr1_spec.2
  have hc2_ge_j2 : μ.rowLen j₂ ≤ c₂ := by
    by_cases hle : r₁ ≤ j₂
    · exact μ.rowLen_anti r₁ j₂ hle
    · exfalso
      have hmin := Nat.find_min hex1 (by omega : j₂ < r₁)
      exact hmin ⟨hj2_lt_R, by omega⟩
  have hex2 : ∃ i : ℕ, i < R ∧ μ.rowLen i < c₂ := ⟨j₃, hj3_lt_R, by omega⟩
  let r₁₂ : ℕ := Nat.find hex2
  have hr12_spec : r₁₂ < R ∧ μ.rowLen r₁₂ < c₂ := Nat.find_spec hex2
  have hr1_lt_r12 : r₁ < r₁₂ := by
    by_contra hle
    have hanti : μ.rowLen r₁ ≤ μ.rowLen r₁₂ := μ.rowLen_anti r₁₂ r₁ (by omega)
    have := hr12_spec.2
    dsimp only [c₂] at this
    omega
  let c₃ : ℕ := μ.rowLen r₁₂
  have hc3_lt : c₃ < c₂ := hr12_spec.2
  have hc3_pos : 1 ≤ c₃ := by
    have hmem : (r₁₂, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr12_spec.1
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hno_below_c3 : ∀ i : ℕ, i < R → c₃ ≤ μ.rowLen i := by
    intro i hi
    by_contra hlt
    apply hno4
    have hipos : 0 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    exact ⟨0, r₁, r₁₂, i, hipos, by omega, hc3_lt, hc2_lt⟩
  refine cdsColorable_of_3step
    μ r₁ (r₁₂ - r₁) (R - r₁₂) c₁ c₂ c₃ hr1_pos (by omega) (by omega) hc3_pos hc3_lt hc2_lt ?_
  intro p
  have h12 : r₁ + (r₁₂ - r₁) = r₁₂ := by omega
  have h123 : r₁₂ + (R - r₁₂) = R := by omega
  rw [h12, h123]
  constructor
  · intro hp
    have hpR : p.1 < R :=
      YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
    have hplen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
    by_cases h1 : p.1 < r₁
    · exact Or.inl ⟨h1, lt_of_lt_of_le hplen (μ.rowLen_anti 0 p.1 (Nat.zero_le _))⟩
    · by_cases h2 : p.1 < r₁₂
      · exact Or.inr (Or.inl ⟨by omega, h2, lt_of_lt_of_le hplen (μ.rowLen_anti r₁ p.1 (by omega))⟩)
      · exact Or.inr (Or.inr ⟨by omega, hpR, lt_of_lt_of_le hplen (μ.rowLen_anti r₁₂ p.1 (by omega))⟩)
  · rintro (⟨h1, hj⟩ | ⟨h1, h2, hj⟩ | ⟨h2, hpR, hj⟩)
    · have hnot := Nat.find_min hex1 h1
      have hpR : p.1 < R := by omega
      have hge : c₁ ≤ μ.rowLen p.1 := by
        by_contra hlt; exact hnot ⟨hpR, by omega⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have hnot := Nat.find_min hex2 h2
      have hpR : p.1 < R := by omega
      have hge : c₂ ≤ μ.rowLen p.1 := by
        by_contra hlt; exact hnot ⟨hpR, by omega⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have hge := hno_below_c3 p.1 hpR
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)

end OMA.Proof_LatinTableau_R2_H1.ThreeStep

/- ### Part 4: Main theorem for at most 3 distinct positive row lengths -/

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2.H1 := by
  intro μ hcard
  have hno4 : ¬ ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁ := by
    rintro ⟨i₁, i₂, i₃, i₄, h4pos, h43, h32, h21⟩
    have hmem : ∀ i : ℕ, 0 < μ.rowLen i →
        μ.rowLen i ∈ ((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      refine ⟨⟨i, ?_, rfl⟩, hi⟩
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hi)
    let T : Finset ℕ := {μ.rowLen i₁, μ.rowLen i₂, μ.rowLen i₃, μ.rowLen i₄}
    have hsub : T ⊆ ((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·) := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem i₁ (by omega)
      · exact hmem i₂ (by omega)
      · exact hmem i₃ (by omega)
      · exact hmem i₄ h4pos
    have hTcard : T.card = 4 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
      · simp; omega
    have hle : 4 ≤ (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card := by
      rw [← hTcard]
      exact Finset.card_le_card hsub
    omega
  classical
  by_cases hrect : ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b
  · rcases hrect with ⟨a, b, hab⟩
    exact OMA.Proof_LatinTableau_R2_H1.Rect.cdsColorable_of_rect μ a b hab
  · let R : ℕ := μ.colLen 0
    let c₁ : ℕ := μ.rowLen 0
    have hex : ∃ i : ℕ, i < R ∧ μ.rowLen i < c₁ := by
      by_contra hall
      push Not at hall
      apply hrect
      refine ⟨R, c₁, fun p => ?_⟩
      constructor
      · intro hp
        have hp1 : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
        have hp2 : p.2 < c₁ := by
          have hlen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
          have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
          omega
        exact ⟨hp1, hp2⟩
      · rintro ⟨hp1, hp2⟩
        have hge : c₁ ≤ μ.rowLen p.1 := hall p.1 hp1
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    let r₁ : ℕ := Nat.find hex
    have hr1_spec : r₁ < R ∧ μ.rowLen r₁ < c₁ := Nat.find_spec hex
    have hr1_pos : 1 ≤ r₁ := by
      by_contra h0
      have hr1_eq : r₁ = 0 := by omega
      have := hr1_spec.2
      rw [hr1_eq] at this
      exact lt_irrefl c₁ this
    let c₂ : ℕ := μ.rowLen r₁
    have hc2_pos : 1 ≤ c₂ := by
      have hr1_mem : (r₁, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr1_spec.1
      exact YoungDiagram.mem_iff_lt_rowLen.mp hr1_mem
    have hc2_lt : c₂ < c₁ := hr1_spec.2
    by_cases hex3 : ∃ i₃ : ℕ, i₃ < R ∧ μ.rowLen i₃ < c₂
    · obtain ⟨i₃, hi3_lt, hi3_len⟩ := hex3
      have hi3_pos : 0 < μ.rowLen i₃ := by
        have hmem : (i₃, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi3_lt
        exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have h3len : ∃ j₁ j₂ j₃ : ℕ, 0 < μ.rowLen j₃ ∧ μ.rowLen j₃ < μ.rowLen j₂ ∧ μ.rowLen j₂ < μ.rowLen j₁ :=
        ⟨0, r₁, i₃, hi3_pos, hi3_len, hc2_lt⟩
      exact OMA.Proof_LatinTableau_R2_H1.ThreeStep.cdsColorable_of_three_rowLens μ h3len hno4
    · push Not at hex3
      refine OMA.Proof_LatinTableau_R2_H1.LShape.cdsColorable_of_lshape μ r₁ (R - r₁) c₁ c₂ hr1_pos (by omega) hc2_pos hc2_lt fun p => ?_
      have hr_add : r₁ + (R - r₁) = R := by omega
      rw [hr_add]
      constructor
      · intro hp
        have hpR : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
        have hplen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
        by_cases hlt : p.1 < r₁
        · left
          have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
          exact ⟨hlt, by omega⟩
        · right
          have hle : μ.rowLen p.1 ≤ c₂ := μ.rowLen_anti r₁ p.1 (by omega)
          exact ⟨by omega, hpR, by omega⟩
      · rintro (⟨hlt, hj⟩ | ⟨hge, hpR, hj⟩)
        · have hnot : ¬ (p.1 < R ∧ μ.rowLen p.1 < c₁) := Nat.find_min hex hlt
          have hpR : p.1 < R := by omega
          have hge_c1 : c₁ ≤ μ.rowLen p.1 := by
            by_contra hlt_c1
            exact hnot ⟨hpR, by omega⟩
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · have hge_c2 : c₂ ≤ μ.rowLen p.1 := hex3 p.1 hpR
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
